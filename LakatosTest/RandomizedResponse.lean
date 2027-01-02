import Lakatos.Mechanisms.RandomizedResponse
import LakatosTest.ChooseTrial

/- Randomized response over two rounds, where question two depends on reply one,
and an example where the leakage of single replies does not bound that of both. -/
namespace LakatosTest.RandomizedResponse
open Lakatos Leakage Mechanisms MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- A coin that is true with chance `a` and false with chance `b`. -/
noncomputable def coin (a b : ℝ≥0∞) : Measure Bool :=
  a • Measure.dirac true + b • Measure.dirac false

theorem coin_true (a b : ℝ≥0∞) : coin a b {true} = a := by simp [coin]
theorem coin_false (a b : ℝ≥0∞) : coin a b {false} = b := by simp [coin]
theorem coin_law {a b : ℝ≥0∞} (h : a + b = 1) : IsProbabilityMeasure (coin a b) :=
  ⟨by simpa [coin] using h⟩

section Pad

/-- A secret bit and an independent fair coin. -/
noncomputable def pad : Measure (Bool × Bool) := (coin (1/2) (1/2)).prod (coin (1/2) (1/2))

instance : IsProbabilityMeasure (coin (1/2) (1/2)) := coin_law (ENNReal.add_halves 1)
instance : IsProbabilityMeasure pad := by unfold pad; infer_instance

theorem pad_fst (b : Bool) : pad (Prod.fst ⁻¹' {b}) = 1/2 := by
  rw [← Set.prod_univ, pad, Measure.prod_prod, measure_univ, mul_one]
  cases b <;> simp [coin]

theorem pad_snd (b : Bool) : pad (Prod.snd ⁻¹' {b}) = 1/2 := by
  rw [← Set.univ_prod, pad, Measure.prod_prod, measure_univ, one_mul]
  cases b <;> simp [coin]

theorem pad_indep : IndepFun Prod.fst Prod.snd pad := indepFun_prod measurable_id measurable_id

/-- **Single replies do not bound the pair.** The coin alone and the encrypted
secret alone leak nothing. Together they give the secret. The second reply
reuses the coin, so its leakage given the first is 2 and not 1. -/
theorem together :
    leakage pad (MeasurableSpace.comap Prod.fst inferInstance) Prod.snd = 1 ∧
    leakage pad (MeasurableSpace.comap Prod.fst inferInstance) (fun w => respond w.1 w.2) = 1 ∧
    leakage pad (MeasurableSpace.comap Prod.fst inferInstance)
      (fun w => (w.2, respond w.1 w.2)) = 2 := by
  have sub : MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) inferInstance ≤
      (inferInstance : MeasurableSpace (Bool × Bool)) := measurable_fst.comap_le
  have ind : Indep (MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) inferInstance)
      (MeasurableSpace.comap Prod.snd inferInstance) pad :=
    (IndepFun_iff_Indep _ _ _).mp pad_indep
  have alone := leakage_indep measurable_snd ind
  refine ⟨alone, ?_, le_antisymm ?_ ?_⟩
  · rw [leakage_respond sub (comap_measurable _) measurable_snd ind (pad_snd true)
      (pad_snd false).le fun b => by rw [pad_fst]; simp]
    exact ENNReal.mul_div_cancel (by simp) (by simp)
  · have both := leakage_pair (P := pad) (D := MeasurableSpace.comap Prod.fst inferInstance)
      (z := fun w : Bool × Bool => respond w.1 w.2) (c := 2) measurable_snd fun v _ => by
        simpa using leakage_le_card (y := fun w : Bool × Bool => respond w.1 w.2) Finset.univ
          (by simp)
    simpa [alone] using both
  · have read := leakage_process (P := pad) (D := MeasurableSpace.comap Prod.fst inferInstance)
      (y := fun w : Bool × Bool => (w.2, respond w.1 w.2)) (u := fun _ => ()) measurable_const
      (f := fun v _ => respond v.2 v.1) (fun _ => measurable_const)
      (by rw [MeasurableSpace.comap_const]; exact indep_bot_right _)
    have back : (fun w : Bool × Bool => respond (respond w.1 w.2) w.2) = Prod.fst := by
      funext ⟨a, b⟩; cases a <;> cases b <;> rfl
    rw [back, leakage_visible fun v => comap_measurable _ (measurableSet_singleton v), tsum_fintype,
      Fintype.sum_bool, pad_fst, pad_fst] at read
    refine le_trans ?_ read
    norm_num

end Pad

section Adaptive
variable (μ : Measure LakatosExamples.Trials.World) [IsProbabilityMeasure μ]

/-- Two trials and two coins that keep the true answer with chance 3/4. -/
noncomputable def law : Measure ((LakatosExamples.Trials.World × Bool) × Bool) :=
  (μ.prod (coin (3/4) (1/4))).prod (coin (3/4) (1/4))

def coins : ℕ → (LakatosExamples.Trials.World × Bool) × Bool → Bool
  | 0 => fun w => w.1.2
  | _ => fun w => w.2

theorem winner_measurable {X : Type*} (_ : MeasurableSpace X) {f : X → LakatosExamples.Trials.World}
    (hf : Measurable f) : Measurable fun a : X × Bool => LakatosExamples.Trials.winner (f a.1) a.2 :=
  (measurable_of_finite fun q : LakatosExamples.Trials.World × Bool => LakatosExamples.Trials.winner q.1 q.2).comp
    ((hf.comp measurable_fst).prodMk measurable_snd)

/-- **Two adaptive rounds.** The first reply decides which trial is asked about
next. Both replies together leak at most 9/4. Counting the values of two binary
replies gives only the bound 4. -/
theorem two_rounds :
    leakage (law μ) (MeasurableSpace.comap (fun w => w.1.1) inferInstance)
      ((respondGame (fun q (w : (LakatosExamples.Trials.World × Bool) × Bool) => LakatosExamples.Trials.winner w.1.1 q)
        (measurable_of_finite _) coins fun _ => measurable_of_finite _).view
        ChooseTrial.follow 2) ≤ 9/4 := by
  have whole : (3/4 : ℝ≥0∞) + 1/4 = 1 := by
    rw [ENNReal.div_add_div_same]; norm_num [ENNReal.div_self]
  have := coin_law whole
  have : IsProbabilityMeasure (law μ) := by unfold law; infer_instance
  have sub : MeasurableSpace.comap (fun w : (LakatosExamples.Trials.World × Bool) × Bool => w.1.1)
      inferInstance ≤ (inferInstance : MeasurableSpace ((LakatosExamples.Trials.World × Bool) × Bool)) :=
    (measurable_fst.comp measurable_fst).comap_le
  have first (s : Set LakatosExamples.Trials.World) (t : Set Bool) :
      law μ ((fun w => w.1.1) ⁻¹' s ∩ coins 0 ⁻¹' t) = μ s * coin (3/4) (1/4) t := by
    rw [show (fun w : (LakatosExamples.Trials.World × Bool) × Bool => w.1.1) ⁻¹' s ∩ coins 0 ⁻¹' t =
      (s ×ˢ t) ×ˢ Set.univ by ext; simp [coins], law, Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one]
  have data (s : Set LakatosExamples.Trials.World) : law μ ((fun w => w.1.1) ⁻¹' s) = μ s := by
    rw [← Set.inter_univ ((fun w => _) ⁻¹' s), ← Set.preimage_univ (f := coins 0), first,
      measure_univ, mul_one]
  have zero (t : Set Bool) : law μ (coins 0 ⁻¹' t) = coin (3/4) (1/4) t := by
    simpa using first Set.univ t
  have one (t : Set Bool) : law μ (coins 1 ⁻¹' t) = coin (3/4) (1/4) t := by
    rw [show coins 1 ⁻¹' t = Set.univ ×ˢ t by ext; simp [coins], law, Measure.prod_prod,
      measure_univ, one_mul]
  have low : (1/4 : ℝ≥0∞) ≤ 3/4 := ENNReal.div_le_div_right (by norm_num) _
  refine (respond_view (p := 3/4) sub (measurable_of_finite _) ?_ _ _ 2 ?_ ?_ ?_).trans_eq ?_
  · exact winner_measurable _ (comap_measurable _)
  · intro i hi
    interval_cases i
    · rw [show past _ coins 0 = MeasurableSpace.comap (fun w => w.1.1) inferInstance by
        simp [past]]
      refine (IndepFun_iff_Indep _ _ _).mp (indepFun_iff_measure_inter_preimage_eq_mul.mpr
        fun s t _ _ => ?_)
      rw [first, zero, data]
    · refine indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).mp
        (indepFun_prod (μ := μ.prod (coin (3/4) (1/4))) (ν := coin (3/4) (1/4))
          measurable_id measurable_id)) (sup_le ?_ (iSup₂_le fun i hi => ?_))
      · exact (measurable_fst.comp (comap_measurable Prod.fst)).comap_le
      · obtain rfl : i = 0 := by omega
        exact (measurable_snd.comp (comap_measurable Prod.fst)).comap_le
  · intro i hi
    interval_cases i
    exacts [(zero _).trans (coin_true _ _), (one _).trans (coin_true _ _)]
  · intro i hi
    interval_cases i
    exacts [((zero _).trans (coin_false _ _)).trans_le low,
      ((one _).trans (coin_false _ _)).trans_le low]
  · rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num

open LakatosExamples.Trials

/-- **The bound is about the rule that is run.** In every world the record of the
game above is what the rule gives on the trials, the questions and the coins. -/
theorem same_rule (w : (LakatosExamples.Trials.World × Bool) × Bool) (n : ℕ) :
    let G := respondGame (fun q (w : (LakatosExamples.Trials.World × Bool) × Bool) =>
      LakatosExamples.Trials.winner w.1.1 q) (measurable_of_finite _) coins fun _ => measurable_of_finite _
    G.view ChooseTrial.follow n w =
      rule.along (w.1.1, fun i : Fin n =>
        (G.action ChooseTrial.follow i.val w, coins i.val w)) := by
  intro G
  have same : G = rule.withInputs (fun w => w.1.1) (measurable_of_finite _) coins
      fun _ => measurable_of_finite _ :=
    respondGame_data (d := fun w : (LakatosExamples.Trials.World × Bool) × Bool => w.1.1)
      (measurable_of_finite _) (ask := fun q w => LakatosExamples.Trials.winner w q) _ _
  rw [same]
  exact ResearchGame.view_withInputs ..

/-- The rule on recorded values: ask trial one, then trial two twice. -/
def recorded : Fin 4 → Bool :=
  rule.along ((true, false), ![(false, true), (true, true), (true, false)])

/-- The first two coins keep the true answers and the third reverses one. -/
theorem replies : recorded = ![false, true, false, true] := by decide

-- The same check by running the rule instead of proving the equation.
#guard recorded = ![false, true, false, true]

end Adaptive
end LakatosTest.RandomizedResponse
