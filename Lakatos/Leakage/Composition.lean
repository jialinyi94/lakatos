import Lakatos.Leakage
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic

/- Leakage over several rounds, where later questions depend on earlier answers.
The factor of each round is taken under the law given what was seen before. -/
namespace Lakatos.Leakage
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω X Y Z U Q : Type*} {D K : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω}

/-- **Two rounds.** If, given each possible first answer, the second leaks at most
`c`, then both together leak at most the first factor times `c`. -/
theorem leakage_pair [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [IsFiniteMeasure P] {y : Ω → Y} (hy : Measurable y) {z : Ω → Z} {c : ℝ≥0∞}
    (next : ∀ v, P (y ⁻¹' {v}) ≠ 0 → leakage P[|y ⁻¹' {v}] D z ≤ c) :
    leakage P D (fun w => (y w, z w)) ≤ leakage P D y * c := by
  rw [leakage, ENNReal.tsum_prod', leakage, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun v => ?_
  by_cases h : P (y ⁻¹' {v}) = 0
  · have zero (a : Z) : peak P D ((fun w => (y w, z w)) ⁻¹' {(v, a)}) = 0 :=
      peak_eq_zero (measure_mono_null (fun w hw => congrArg Prod.fst hw) h)
    simp [zero]
  have hv : MeasurableSet (y ⁻¹' {v}) := hy (measurableSet_singleton v)
  refine le_trans ?_ (mul_le_mul_right (next v h) _)
  rw [leakage, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => peak_le fun B hB => ?_
  calc P (B ∩ (fun w => (y w, z w)) ⁻¹' {(v, a)})
      = P (y ⁻¹' {v} ∩ (B ∩ z ⁻¹' {a})) := by
        congr 1; ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Prod.mk.injEq]; tauto
    _ = P[|y ⁻¹' {v}] (B ∩ z ⁻¹' {a}) * P (y ⁻¹' {v}) := (cond_mul_eq_inter hv _ P).symm
    _ ≤ peak P[|y ⁻¹' {v}] D (z ⁻¹' {a}) * P[|y ⁻¹' {v}] B * P (y ⁻¹' {v}) := by
        gcongr; exact inter_le_peak hB
    _ = peak P[|y ⁻¹' {v}] D (z ⁻¹' {a}) * P (B ∩ y ⁻¹' {v}) := by
        rw [mul_assoc, cond_mul_eq_inter hv, Set.inter_comm]
    _ ≤ peak P[|y ⁻¹' {v}] D (z ⁻¹' {a}) * (peak P D (y ⁻¹' {v}) * P B) := by
        gcongr; exact inter_le_peak hB
    _ = _ := by ring

/-- Signals that agree almost surely have the same leakage. -/
theorem leakage_congr {y z : Ω → Z} (h : y =ᵐ[P] z) : leakage P D y = leakage P D z := by
  refine tsum_congr fun v => iSup_congr fun B => iSup_congr fun _ => ?_
  congr 1
  refine measure_congr (h.mono fun w hw => ?_)
  exact congrArg (fun a => B w ∧ a = v) hw

/-- Writing a signal in another form does not change its leakage. -/
theorem leakage_injective [IsFiniteMeasure P] {y : Ω → Y} {f : Y → Z}
    (hf : Function.Injective f) : leakage P D (fun w => f (y w)) = leakage P D y := by
  have same (v : Y) : (fun w => f (y w)) ⁻¹' {f v} = y ⁻¹' {v} := by ext; simp [hf.eq_iff]
  rw [leakage, ← hf.tsum_eq]
  · simp only [same]; rfl
  · intro z hz
    by_contra no
    refine hz (peak_eq_zero ?_)
    convert measure_empty (μ := P)
    ext w
    simpa using fun e => no ⟨y w, e⟩

/-- **A whole interaction.** Suppose the first signal leaks at most `c 0`, and
each later one leaks at most `c (n+1)` given any history that can occur, for the
actions that follow from that history. Then everything seen through round n
leaks at most the product. -/
theorem leakage_view [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Q] [IsFiniteMeasure P] (G : ResearchGame Ω Q Y) (A : Analyst Q Y)
    (c : ℕ → ℝ≥0∞) (n : ℕ) (first : leakage P D (fun w => (G 0).val (w, Fin.elim0)) ≤ c 0)
    (next : ∀ i < n, ∀ v, P (G.view A i ⁻¹' {v}) ≠ 0 →
      leakage P[|G.view A i ⁻¹' {v}] D
        (fun w => (G (i+1)).val (w, ResearchGame.choices A v)) ≤ c (i+1)) :
    leakage P D (G.view A n) ≤ ∏ i ∈ Finset.range (n+1), c i := by
  induction n with
  | zero =>
    let f : Y → (Fin 1 → Y) := fun a _ => a
    have inj : Function.Injective f := fun a b h => congrFun h 0
    rw [show G.view A 0 = fun w => f ((G 0).val (w, Fin.elim0)) from rfl, leakage_injective inj]
    simpa using first
  | succ n ih =>
    let f : (Fin (n+1) → Y) × Y → (Fin (n+2) → Y) := fun p => Fin.snoc p.1 p.2
    have inj : Function.Injective f := fun p q h => by
      have h1 := congrArg Fin.init h
      have h2 := congrFun h (Fin.last _)
      simp only [f, Fin.init_snoc, Fin.snoc_last] at h1 h2
      exact Prod.ext h1 h2
    have e : G.view A (n+1) = fun w =>
        f (G.view A n w, (G (n+1)).val (w, ResearchGame.choices A (G.view A n w))) := rfl
    rw [e, leakage_injective inj, Finset.prod_range_succ]
    refine (leakage_pair (G.view_measurable A n) fun v hv => ?_).trans
      (mul_le_mul_left (ih fun i hi => next i (hi.trans n.lt_succ_self)) _)
    refine (leakage_congr ?_).trans_le (next n n.lt_succ_self v hv)
    exact ae_cond_of_forall_mem (G.view_measurable A n (measurableSet_singleton v))
      fun w hw => congrArg (fun a => (G (n+1)).val (w, ResearchGame.choices A a)) hw

/-- If `u` is independent of `x`, an event about both that has chance at most `c`
for each fixed value of `x` has chance at most `c` given any event about `x`. -/
private theorem slice_le [MeasurableSpace X] [MeasurableSpace U] [IsProbabilityMeasure P]
    {x : Ω → X} {u : Ω → U} (hx : Measurable x) (hu : Measurable u) (ind : IndepFun x u P)
    {S : Set X} (hS : MeasurableSet S) {R : Set (X × U)} (hR : MeasurableSet R) {c : ℝ≥0∞}
    (h : ∀ a, P.map u (Prod.mk a ⁻¹' R) ≤ c) :
    P (x ⁻¹' S ∩ (fun w => (x w, u w)) ⁻¹' R) ≤ c * P (x ⁻¹' S) := by
  have law := (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hu.aemeasurable).mp ind
  have hSR : MeasurableSet (S ×ˢ Set.univ ∩ R) := (hS.prod .univ).inter hR
  have e : x ⁻¹' S ∩ (fun w => (x w, u w)) ⁻¹' R =
      (fun w => (x w, u w)) ⁻¹' (S ×ˢ Set.univ ∩ R) := by ext; simp
  have := Measure.isProbabilityMeasure_map (μ := P) hu.aemeasurable
  rw [e, ← Measure.map_apply (hx.prodMk hu) hSR, law, Measure.prod_apply hSR,
    ← Measure.map_apply hx hS, ← setLIntegral_const, ← lintegral_indicator hS]
  refine lintegral_mono fun a => ?_
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha]
    exact (measure_mono fun _ hb => hb.2).trans (h a)
  · rw [Set.indicator_of_notMem ha, show Prod.mk a ⁻¹' (S ×ˢ Set.univ ∩ R) = ∅ by ext; simp [ha]]
    simp

/-- **Fresh noise.** Let a signal be computed from what is known in `K` and noise
independent of `K`. Given any event `E` in `K`, it leaks at most the sum over its
values of the greatest chance over all fixed inputs. -/
theorem leakage_fresh [Countable Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace U] [IsProbabilityMeasure P] (data : D ≤ K) (sub : K ≤ m)
    {u : Ω → U} (hu : Measurable u) (ind : Indep K (MeasurableSpace.comap u inferInstance) P)
    {g : Ω → U → Z} (hg : Measurable[K.prod inferInstance] fun p : Ω × U => g p.1 p.2)
    {E : Set Ω} (hE : MeasurableSet[K] E) :
    leakage P[|E] D (fun w => g w (u w)) ≤ ∑' z, ⨆ w, P.map u {a | g w a = z} := by
  have hE' := sub _ hE
  refine ENNReal.tsum_le_tsum fun z => peak_le fun B hB => ?_
  have key (S : Set Ω) (hS : MeasurableSet[K] S) :
      P (S ∩ (fun w => g w (u w)) ⁻¹' {z}) ≤ (⨆ w, P.map u {a | g w a = z}) * P S :=
    @slice_le Ω Ω U m P K _ _ id u (measurable_id'' sub) hu
      ((@IndepFun_iff_Indep Ω Ω U m K _ id u P).mpr (by rwa [MeasurableSpace.comap_id])) S hS
      ((fun p : Ω × U => g p.1 p.2) ⁻¹' {z}) (@hg _ (measurableSet_singleton z)) _
      fun w => le_iSup (fun w => P.map u {a | g w a = z}) w
  rw [cond_apply hE', cond_apply hE', ← Set.inter_assoc, mul_left_comm]
  gcongr
  exact key _ (@MeasurableSet.inter Ω K _ _ hE (data _ hB))

end Lakatos.Leakage
