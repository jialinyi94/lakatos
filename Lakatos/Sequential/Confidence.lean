import Lakatos.Sequential.Evidence

/- Time-uniform coverage. A target may change with the observation index.
The set may also encode a confidence sequence implicitly, by its membership test. -/
namespace Lakatos.Sequential
open MeasureTheory
open scoped ENNReal

variable {Ω Θ : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {target : ℕ → Ω → Θ} {C D : ℕ → Ω → Set Θ} {α β : ℝ≥0∞}

/-- Simultaneous coverage of the entire target path, including time zero.
The bound is on outer probability. Adaptedness is separate, as in `ResearchGame`. -/
def ConfidenceSequence (P : Measure Ω) (target : ℕ → Ω → Θ)
    (C : ℕ → Ω → Set Θ) (α : ℝ≥0∞) : Prop :=
  P {w | ∃ n, target n w ∉ C n w} ≤ α

namespace ConfidenceSequence

theorem at_time (h : ConfidenceSequence P target C α) (t : Ω → ℕ) :
    P {w | target (t w) w ∉ C (t w) w} ≤ α :=
  (measure_mono fun w hw => show ∃ n, target n w ∉ C n w from ⟨t w, hw⟩).trans h

theorem enlarge (h : ConfidenceSequence P target C α)
    (inc : ∀ n w, C n w ⊆ D n w) : ConfidenceSequence P target D α := by
  refine (measure_mono ?_).trans h
  rintro w ⟨n, hn⟩
  exact ⟨n, fun hw => hn (inc n w hw)⟩

theorem inter (h : ConfidenceSequence P target C α) (k : ConfidenceSequence P target D β) :
    ConfidenceSequence P target (fun n w => C n w ∩ D n w) (α + β) := by
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h k))
  rintro w ⟨n, hn⟩
  by_cases a : target n w ∈ C n w
  · exact Or.inr ⟨n, fun b => hn ⟨a, b⟩⟩
  · exact Or.inl ⟨n, a⟩

/-- Countably many tuning choices may be intersected, including after inspection. -/
theorem simultaneous {I : Type*} [Countable I] (sets : I → ℕ → Ω → Set Θ)
    (shares : I → ℝ≥0∞) (valid : ∀ i, ConfidenceSequence P target (sets i) (shares i))
    (budget : ∑' i, shares i ≤ α) :
    ConfidenceSequence P target (fun n w => ⋂ i, sets i n w) α := by
  refine (measure_mono ?_).trans ((measure_iUnion_le fun i =>
    {w | ∃ n, target n w ∉ sets i n w}).trans
      ((ENNReal.tsum_le_tsum fun i => valid i).trans budget))
  rintro w ⟨n, hn⟩
  simp only [Set.mem_iInter, not_forall] at hn
  obtain ⟨i, hi⟩ := hn
  exact Set.mem_iUnion.mpr ⟨i, n, hi⟩

/-- Invert a nonnegative process. It suffices to prove that a miss at any time
forces a crossing at that time. The target need not be constant. -/
theorem of_ville {F : Filtration ℕ m} {M : ℕ → Ω → ℝ≥0∞}
    (ad : ∀ n, Measurable[F n] (M n))
    (step : ∀ n B, MeasurableSet[F n] B →
      ∫⁻ w in B, M (n+1) w ∂P ≤ ∫⁻ w in B, M n w ∂P)
    (init : ∫⁻ w, M 0 w ∂P ≤ α)
    (miss : ∀ n w, target n w ∉ C n w → 1 ≤ M n w) :
    ConfidenceSequence P target C α := by
  refine (measure_mono ?_).trans ((ville ad step).trans init)
  rintro w ⟨n, hn⟩
  exact ⟨n, miss n w hn⟩

/-- A real-valued factor formulation shared by the bounded and Catoni bounds. -/
theorem of_factors [IsProbabilityMeasure P] (F : Filtration ℕ m)
    (g : ℕ → Ω → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hg : ∀ n, Measurable[F (n+1)] (g n)) (pos : ∀ n w, 0 ≤ g n w)
    (safe : ∀ n, Safe P (F n) fun w => ENNReal.ofReal (g n w))
    (miss : ∀ n w, target n w ∉ C n w → 1 ≤ a * ∏ i ∈ Finset.range n, g i w) :
    ConfidenceSequence P target C (ENNReal.ofReal a) := by
  let M := fun n w => ENNReal.ofReal a *
    ∏ i ∈ Finset.range n, ENNReal.ofReal (g i w)
  have ad (n : ℕ) : Measurable[F n] (M n) := by
    refine measurable_const.mul (Finset.measurable_prod _ fun i hi => ?_)
    exact ((hg i).mono (F.mono (Finset.mem_range.mp hi)) le_rfl).ennreal_ofReal
  refine of_ville ad ?_ (by simp [M]) ?_
  · intro n B hB
    have e (w) : M (n+1) w = M n w * ENNReal.ofReal (g n w) := by
      simp only [M, Finset.prod_range_succ, mul_assoc]
    simp only [e]
    exact (safe n).wealth (F.le n) ((hg n).mono (F.le _) le_rfl).ennreal_ofReal (ad n) hB
  · intro n w hn
    have h := ENNReal.one_le_ofReal.mpr (miss n w hn)
    rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_prod_of_nonneg (fun i _ => pos i w)] at h
    exact h

end ConfidenceSequence
end Lakatos.Sequential
