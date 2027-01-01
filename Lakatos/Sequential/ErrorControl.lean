import Lakatos.Information
import Lakatos.Sequential.Evidence

/- Control of false reports over a whole research game. The action space must be
countable here. It may hold any finite text. Worlds and signals need not be. -/
namespace Lakatos.Sequential
open MeasureTheory ResearchGame
open scoped ENNReal

variable {Ω Q Y : Type*} [m : MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace Y]
variable [Countable Q] [MeasurableSingletonClass Q]
variable (G : ResearchGame Ω Q Y) (A : Analyst Q Y)

/-- Evidence for the claim made by action i, after n further observations. It is
the product of the multipliers for rounds i to i + n - 1, so nothing observed
before the claim counts. The multiplier for round k may depend on all actions up
to k, including those made after the claim. -/
noncomputable def evidence (mult : ℕ → (k : ℕ) → (Fin (k+1) → Q) → Ω → ℝ≥0∞)
    (i n : ℕ) (w : Ω) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range n, mult i (i+j) (choices A (view G A (i+j) w)) w

/-- The worlds in which some false claim is ever reported. Action i makes a
false claim if it lies in `wrong`. The claim is reported once its share of the
budget times its evidence reaches one. -/
def falseReport (mult : ℕ → (k : ℕ) → (Fin (k+1) → Q) → Ω → ℝ≥0∞) (wrong : Set Q)
    (share : (i : ℕ) → (Fin (i+1) → Q) → ℝ≥0∞) : Set Ω :=
  {w | ∃ i n, action G A i w ∈ wrong ∧
    1 ≤ share i (choices A (view G A i w)) * evidence G A mult i n w}

/-- The bound for one analyst, when the shares on that analyst's own paths are
within budget. -/
private theorem one_analyst {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration ℕ m)
    (available : ∀ n, Measurable[(F n).prod inferInstance] (G n).val)
    (mult : ℕ → (k : ℕ) → (Fin (k+1) → Q) → Ω → ℝ≥0∞)
    (revealed : ∀ i k u, Measurable[F (k+1)] (mult i k u))
    (wrong : Set Q)
    (safe : ∀ i k (h : i ≤ k) u, u ⟨i, Nat.lt_succ_of_le h⟩ ∈ wrong → Safe P (F k) (mult i k u))
    (share : (i : ℕ) → (Fin (i+1) → Q) → ℝ≥0∞) {α : ℝ≥0∞}
    (budget : ∀ w, ∑' i, share i (choices A (view G A i w)) ≤ α) :
    P (falseReport G A mult wrong share) ≤ α := by
  classical
  let acts (n : ℕ) (w : Ω) : Fin (n+1) → Q := choices A (view G A n w)
  have hacts (n : ℕ) : Measurable[F n] (acts n) :=
    (choices_measurable A n).comp (view_adapted G A F available n)
  have hshare (i : ℕ) : Measurable[F i] fun w => share i (acts i w) :=
    (measurable_of_countable (share i)).comp (hacts i)
  let T i := (action G A i) ⁻¹' wrong
  have hT (i : ℕ) : MeasurableSet[F i] (T i) :=
    ((A i).property.comp (view_adapted G A F available i)) (Set.to_countable _).measurableSet
  let M (i n : ℕ) := (T i).indicator fun w => share i (acts i w) * evidence G A mult i n w
  have hev (i n : ℕ) : Measurable[F (i+n)] (evidence G A mult i n) := by
    refine Finset.measurable_prod _ fun j hj => ?_
    have le : i + j + 1 ≤ i + n := by have := Finset.mem_range.mp hj; omega
    have joint : Measurable[(F (i+j+1)).prod inferInstance]
        (fun p : Ω × (Fin (i+j+1) → Q) => mult i (i+j) p.2 p.1) :=
      @measurable_from_prod_countable_left _ _ _ (F (i+j+1)) _ _ _ _ _ fun u => revealed i (i+j) u
    exact (joint.comp ((@measurable_id Ω (F (i+j+1))).prodMk
      ((hacts (i+j)).mono (F.mono (Nat.le_succ _)) le_rfl))).mono (F.mono le) le_rfl
  have hM (i n : ℕ) : Measurable[F (i+n)] (M i n) :=
    (((hshare i).mono (F.mono (Nat.le_add_right i n)) le_rfl).mul (hev i n)).indicator
      (F.mono (Nat.le_add_right i n) _ (hT i))
  let Fi (i : ℕ) : Filtration ℕ m :=
    ⟨fun n => F (i+n), fun _ _ h => F.mono (Nat.add_le_add_left h i), fun n => F.le _⟩
  have one (i : ℕ) : P {w | ∃ n, 1 ≤ M i n w} ≤ ∫⁻ w, M i 0 w ∂P := by
    refine ville (F := Fi i) (hM i) fun n B hB => ?_
    have next (w : Ω) : M i (n+1) w = M i n w * mult i (i+n) (acts (i+n) w) w := by
      by_cases h : w ∈ T i <;> simp [M, acts, h, evidence, Finset.prod_range_succ, mul_assoc]
    simp only [next]
    refine Safe.choose (F.le _) (fun u => (revealed i (i+n) u).mono (F.le _) le_rfl)
      (N := {u | u ⟨i, Nat.lt_succ_of_le (Nat.le_add_right i n)⟩ ∈ wrong})
      (fun u hu => safe i (i+n) (Nat.le_add_right i n) u hu) (hacts (i+n)) (hM i n) ?_ hB
    intro w hw
    refine Set.indicator_of_notMem (fun h => hw ?_) _
    change choices A (view G A (i+n) w) _ ∈ wrong
    rw [choices_eq_action]; exact h
  have sub : falseReport G A mult wrong share ⊆ ⋃ i, {w | ∃ n, 1 ≤ M i n w} := by
    rintro w ⟨i, n, hi, h⟩
    exact Set.mem_iUnion.mpr ⟨i, n, by simpa [M, T, hi] using h⟩
  calc _ ≤ ∑' i, ∫⁻ w, M i 0 w ∂P :=
        (measure_mono sub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum one))
    _ ≤ ∑' i, ∫⁻ w, share i (acts i w) ∂P := ENNReal.tsum_le_tsum fun i => lintegral_mono fun w => by
        by_cases h : w ∈ T i <;> simp [M, h, evidence]
    _ = ∫⁻ w, ∑' i, share i (acts i w) ∂P :=
        (lintegral_tsum fun i => ((hshare i).mono (F.le i) le_rfl).aemeasurable).symm
    _ ≤ ∫⁻ _, α ∂P := lintegral_mono budget
    _ = α := by simp

/-- **The chance of any false report is at most `α`, for every analyst.**

The analyst may choose each claim after seeing earlier results, make countably
many claims, run them at the same time, change how evidence is collected for a
claim while it runs, and stop or look at any time.

* `available`: no signal reveals more than `F` allows.
* `revealed`: the multiplier for round k is known by round k + 1.
* `safe`: for each fixed sequence of actions in which action i makes a false
  claim, the multipliers from round i on have conditional mean at most one. This
  concerns the data and the test, not how an analyst chooses.
* `budget`: on every sequence of actions, the shares add up to at most `α`. A
  share may depend on the actions so far, and may be zero. -/
theorem all_analysts {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration ℕ m)
    (available : ∀ n, Measurable[(F n).prod inferInstance] (G n).val)
    (mult : ℕ → (k : ℕ) → (Fin (k+1) → Q) → Ω → ℝ≥0∞)
    (revealed : ∀ i k u, Measurable[F (k+1)] (mult i k u))
    (wrong : Set Q)
    (safe : ∀ i k (h : i ≤ k) u, u ⟨i, Nat.lt_succ_of_le h⟩ ∈ wrong → Safe P (F k) (mult i k u))
    (share : (i : ℕ) → (Fin (i+1) → Q) → ℝ≥0∞) {α : ℝ≥0∞}
    (budget : ∀ a : ℕ → Q, ∑' i, share i (fun j => a j.val) ≤ α) :
    ∀ A : Analyst Q Y, P (falseReport G A mult wrong share) ≤ α := by
  intro A
  apply one_analyst G A F available mult revealed wrong safe share
  intro w
  simpa only [funext (choices_eq_action G A _ w)] using budget fun i => action G A i w

end Lakatos.Sequential
