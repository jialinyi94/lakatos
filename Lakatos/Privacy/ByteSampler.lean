import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

/- A geometric draw counts consecutive successful blocks. Each block contains
d independent bytes. A cutoff of c gives continuation probability (c/256)^d.
One tape per draw keeps the external independence assumption explicit. -/
namespace Lakatos.ByteSampler
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

abbrev Byte := Fin 256
abbrev Block (d : ℕ) := Fin d → Byte
abbrev Tape (d : ℕ) := ℕ → Block d

variable {d : ℕ} (c : Byte)

def keep (u : Block d) : Bool := decide (∀ i, u i < c)

noncomputable def q : ℝ := c.val / 256

theorem q_lt : q c < 1 := by
  rw [q, div_lt_one (by norm_num)]
  exact_mod_cast c.isLt

theorem q_nonneg : 0 ≤ q c := by unfold q; positivity

noncomputable def bytes : Measure Byte := (PMF.uniformOfFintype Byte).toMeasure

instance : IsProbabilityMeasure bytes := by unfold bytes; infer_instance

noncomputable def blocks (d : ℕ) : Measure (Block d) := Measure.pi fun _ => bytes

instance : IsProbabilityMeasure (blocks d) := by unfold blocks; infer_instance

noncomputable def tapes (d : ℕ) : Measure (Tape d) := Measure.infinitePi fun _ => blocks d

instance : IsProbabilityMeasure (tapes d) := by unfold tapes; infer_instance

theorem keep_prob : (blocks d).real {u | keep c u} = q c ^ d := by
  have one : bytes.real (Set.Iio c) = q c := by
    rw [Measure.real_def, bytes, PMF.toMeasure_uniformOfFintype_apply _
      ((Set.to_countable _).measurableSet)]
    simp [q, ENNReal.toReal_div]
  have e : {u : Block d | keep c u} = Set.univ.pi (fun _ => Set.Iio c) := by
    ext; simp [keep, Set.mem_pi]
  rw [e, Measure.real_def, blocks, Measure.pi_pi]
  simp [← Measure.real_def, one]

/-- At least k successful blocks. -/
def survives (k : ℕ) : Set (Tape d) := {w | ∀ j < k, keep c (w j) = true}

private theorem survives_meas (k : ℕ) : MeasurableSet (survives (d := d) c k) := by
  simp only [survives, Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (measurable_pi_apply (X := fun _ : ℕ => Block d) i)
      (Set.to_countable {x | keep c x}).measurableSet

theorem survives_prob (k : ℕ) : (tapes d).real (survives c k) = (q c ^ d) ^ k := by
  have e : survives (d := d) c k =
      (Finset.range k : Set ℕ).pi fun _ => {x | keep c x} := by
    ext; simp [survives, Set.mem_pi]
  rw [e, Measure.real_def, tapes, Measure.infinitePi_pi _ (fun _ _ =>
    (Set.to_countable _).measurableSet)]
  simp [← Measure.real_def, keep_prob]

def Stops (w : Tape d) : Prop := ∃ i, keep c (w i) ≠ true

/-- Almost sure termination, with no truncation of the count. -/
theorem stops (hd : 0 < d) : ∀ᵐ w ∂tapes d, Stops c w := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg (q_nonneg c) d)
      (pow_lt_one₀ (q_nonneg c) (q_lt c) hd.ne')) (.of_forall fun k => ?_)) measureReal_nonneg
  rw [← survives_prob (d := d) c k]
  exact measureReal_mono fun w h i _ => Classical.byContradiction fun e => h ⟨i, e⟩

/-- Totalize the count by zero on the null event of an infinite run. -/
noncomputable def count (w : Tape d) : ℕ := by
  classical
  exact if h : Stops c w then Nat.find h else 0

private theorem eq_count {w : Tape d} (h : Stops c w) (k : ℕ) :
    count c w = k ↔ w ∈ survives c k \ survives c (k+1) := by
  classical
  rw [count, dif_pos h, Nat.find_eq_iff]
  simp only [Set.mem_sdiff, survives, Set.mem_setOf, not_not, Nat.forall_lt_succ_right]
  tauto

/-- On every terminating draw this is exactly the index of the first rejected block. -/
theorem count_eq {w : Tape d} {k : ℕ} (before : ∀ i < k, keep c (w i) = true)
    (stop : keep c (w k) ≠ true) : count c w = k :=
  (eq_count c ⟨k, stop⟩ k).mpr ⟨before, fun h => stop (h k k.lt_succ_self)⟩

theorem count_meas : Measurable (count (d := d) c) := by
  classical
  have endset : MeasurableSet {w : Tape d | Stops c w} := by
    simp only [Stops, Set.setOf_exists]
    exact MeasurableSet.iUnion fun i =>
      (measurable_pi_apply (X := fun _ : ℕ => Block d) i)
        (Set.to_countable {x | keep c x ≠ true}).measurableSet
  apply measurable_to_countable'
  intro k
  have e : count (d := d) c ⁻¹' {k} = ({w | Stops c w} ∩ (survives c k \ survives c (k+1))) ∪
      ({w | Stops c w}ᶜ ∩ (fun _ => 0 : Tape d → ℕ) ⁻¹' {k}) := by
    ext w
    by_cases h : Stops c w
    · simp [h, eq_count c h k]
    · simp [count, h]
  rw [e]
  exact (endset.inter ((survives_meas c _).diff (survives_meas c _))).union
    (endset.compl.inter (measurable_const (measurableSet_singleton k)))

theorem count_prob (hd : 0 < d) (k : ℕ) :
    (tapes d).real (count c ⁻¹' {k}) = (q c ^ d)^k * (1 - q c ^ d) := by
  have e : count (d := d) c ⁻¹' {k} =ᵐ[tapes d] survives c k \ survives c (k+1) := by
    filter_upwards [stops c hd] with w h
    exact propext (eq_count c h k)
  have sub : survives (d := d) c (k+1) ⊆ survives c k := fun _ h i hi => h i (by omega)
  rw [measureReal_congr e]
  change (tapes d).real (survives c k \ survives c (k+1)) = _
  rw [measureReal_sdiff sub
    (survives_meas c _), survives_prob, survives_prob, pow_succ]
  ring

theorem count_law (hd : 0 < d) {p : unitInterval} (hp : 1 - (p : ℝ) = q c ^ d) :
    MeasurePreserving (count c) (tapes d) (geometricMeasure p) := by
  have ne : p ≠ 0 := by
    rintro rfl
    have := pow_lt_one₀ (q_nonneg c) (q_lt c) hd.ne'
    simp at hp
    linarith
  have := Measure.isProbabilityMeasure_map (count_meas c (d := d)).aemeasurable (μ := tapes d)
  refine ⟨count_meas c, Measure.ext_of_measureReal_singleton fun k => ?_⟩
  rw [Measure.real_def, Measure.map_apply (count_meas c) (measurableSet_singleton k),
    ← Measure.real_def, count_prob c hd, geometricMeasure_real_singleton ne, ← hp]
  ring

def difference (a b : ℕ) : ℤ := (a : ℤ) - b

end Lakatos.ByteSampler
