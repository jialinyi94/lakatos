import Lakatos
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/- Two rounds of questions and one report, under two ways to give feedback.

Exactly one of four candidates is valid. Validation data point to one candidate. The
candidates form two pairs, {0,1} and {2,3}. A question asks whether the candidate that
the data point to is in a given pair, or is a given candidate. After two questions the
analyst reports one candidate. It is published only if the data point to it. One
mechanism answers each question at once. The other gives both answers after the second
question. -/
namespace LakatosTest.TwoRounds
open Lakatos ResearchGame MeasureTheory
open scoped ENNReal

/-- The valid candidate, and the one that the data point to. -/
abbrev World := Fin 4 × Fin 4

/-- `(true, i)` asks about candidate `i`, and `(false, i)` about the pair of `i`. As the
last action, both report candidate `i`. -/
abbrev Question := Bool × Fin 4

def reply (q : Question) (d : Fin 4) : Bool :=
  if q.1 then d = q.2 else d.val / 2 = q.2.val / 2

/-- Each of the first two questions is answered at once. -/
def immediate : ResearchGame World Question Bool
  | 0 => ⟨fun _ => false, measurable_const⟩
  | n+1 => ⟨fun a => if n < 2 then reply (a.2 (Fin.last n)) a.1.2 else false,
      measurable_of_finite _⟩

/-- Say nothing until both answers are there. -/
def wait : Analyst (Bool × Bool) Bool
  | 2 => ⟨fun y => (y 1, y 2), measurable_of_finite _⟩
  | _ => ⟨fun _ => (false, false), measurable_const⟩

def delayed : ResearchGame World Question (Bool × Bool) := immediate.coarsen wait

/-- A candidate that is not valid is published. -/
def falseReport (act : ℕ → World → Question) : Set World := {w | (act 2 w).2 = w.2 ∧ w.2 ≠ w.1}

/-- The valid candidate is published. -/
def found (act : ℕ → World → Question) : Set World := {w | (act 2 w).2 = w.2 ∧ w.2 = w.1}

/-- Ask about the first pair, then about one candidate of the pair that is left. -/
def search : Analyst Question Bool
  | 0 => ⟨fun _ => (false, 0), measurable_const⟩
  | 1 => ⟨fun y => (true, if y 1 then 0 else 2), measurable_of_finite _⟩
  | 2 => ⟨fun y => (true, if y 1 then (if y 2 then 0 else 1) else (if y 2 then 2 else 3)),
      measurable_of_finite _⟩
  | _ => ⟨fun _ => (true, 0), measurable_const⟩

/-- Ask about candidates 0 and 1. If neither, guess 2. -/
def guess : Analyst Question (Bool × Bool)
  | 0 => ⟨fun _ => (true, 0), measurable_const⟩
  | 1 => ⟨fun _ => (true, 1), measurable_const⟩
  | 2 => ⟨fun y => (true, if (y 2).1 then 0 else if (y 2).2 then 1 else 2),
      measurable_of_finite _⟩
  | _ => ⟨fun _ => (true, 0), measurable_const⟩

theorem search_finds (w : World) : (action immediate search 2 w).2 = w.2 := by
  revert w; decide

theorem guess_finds (w : World) : (action delayed guess 2 w).2 = w.2 ↔ w.2 ≠ 3 := by
  revert w; decide

/-- Two questions asked without an answer in between have at most three different pairs of
answers, because a pair and a candidate, or two pairs, are nested or disjoint. -/
theorem three_replies (q r : Question) :
    (Finset.univ.image fun d => (reply q d, reply r d)).card ≤ 3 := by
  revert q r; decide

/-- With delayed feedback the report is right about the data for at most three of the four
candidates. -/
theorem delayed_hits (B : Analyst Question (Bool × Bool)) :
    (Finset.univ.filter fun d => (action delayed B 2 (d, d)).2 = d).card ≤ 3 := by
  have silent (n : ℕ) (hn : n < 2) (w : World) : signal delayed B n w = (false, false) := by
    rw [(equations delayed B w n).1]
    interval_cases n <;> rfl
  let q := (B 0).val fun _ => (false, false)
  let r := (B 1).val fun _ => (false, false)
  have first (w : World) : action delayed B 0 w = q := by
    rw [(equations delayed B w 0).2]
    exact congrArg (B 0).val (funext fun i => silent _ (by omega) w)
  have second (w : World) : action delayed B 1 w = r := by
    rw [(equations delayed B w 1).2]
    exact congrArg (B 1).val (funext fun i => silent _ (by omega) w)
  have last (w : World) : signal delayed B 2 w = (reply q w.2, reply r w.2) := by
    rw [(equations delayed B w 2).1, ← first w, ← second w]
    rfl
  let f (a : Bool × Bool) : Fin 4 := ((B 2).val (Fin.snoc (fun _ => (false, false)) a)).2
  have report (d : Fin 4) : (action delayed B 2 (d, d)).2 = f (reply q d, reply r d) := by
    rw [(equations delayed B (d, d) 2).2]
    refine congrArg (fun y => ((B 2).val y).2) (funext (Fin.lastCases ?_ fun i => ?_))
    · rw [Fin.snoc_last]; exact last (d, d)
    · rw [Fin.snoc_castSucc]; exact silent _ i.isLt _
  refine (Finset.card_le_card_of_injOn (fun d => (reply q d, reply r d))
    (fun d _ => Finset.mem_image_of_mem _ (Finset.mem_univ d)) ?_).trans (three_replies q r)
  intro a ha b hb e
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, report] at ha hb
  rw [← ha, ← hb]
  exact congrArg f e

section Chance
variable {P : Measure World}

/-- The chance to publish the valid candidate is a sum over the candidates for which the
report is right when the data are right. -/
theorem found_chance (act : ℕ → World → Question) :
    P (found act) = ∑ d with (act 2 (d, d)).2 = d, P {(d, d)} := by
  rw [← Finset.sum_image (f := fun w => P {w}) (g := fun d : Fin 4 => ((d, d) : World))
    (fun a _ b _ e => congrArg Prod.fst e), sum_measure_singleton]
  congr 1
  ext ⟨v, d⟩
  simp only [found, Set.mem_setOf_eq, Finset.coe_image, Finset.coe_filter, Finset.mem_univ,
    true_and, Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨d, h, rfl, rfl⟩
  · rintro ⟨_, h, rfl, rfl⟩; exact ⟨h, rfl⟩

/-- For each candidate, the chance that it is valid and the data point to it. Together
this says that the data are right with chance 95%, whichever candidate is valid, if the
valid candidate is equally likely to be any of the four. -/
def Calibrated (P : Measure World) : Prop := ∀ i, P {(i, i)} = 19/80

variable [IsProbabilityMeasure P] (cal : Calibrated P)
include cal

omit [IsProbabilityMeasure P] in
theorem found_le (act : ℕ → World → Question) {k : ℕ}
    (hits : (Finset.univ.filter fun d => (act 2 (d, d)).2 = d).card ≤ k) :
    P (found act) ≤ k * (19/80) := by
  rw [found_chance, Finset.sum_congr rfl fun d _ => cal d, Finset.sum_const, nsmul_eq_mul]
  gcongr

/-- Whatever is done with the feedback, a false report needs data that are wrong. -/
theorem falseReport_le (act : ℕ → World → Question) : P (falseReport act) ≤ 1/20 := by
  have right : P {w : World | w.2 = w.1} = 19/20 := by
    have all := found_chance (P := P) fun _ w => (true, w.2)
    simp only [found, true_and, Finset.filter_true, cal _, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] at all
    rw [all, ← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
      (by simp [ENNReal.div_eq_top])]
    norm_num
  calc P (falseReport act) ≤ P {w : World | w.2 = w.1}ᶜ := measure_mono fun w h => h.2
    _ = 1 - 19/20 := by rw [prob_compl_eq_one_sub (Set.to_countable _).measurableSet, right]
    _ = 1/20 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
        ENNReal.toReal_sub_of_le ?_ (by simp)]
      · norm_num
      · rw [← ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top]) (by simp)]; norm_num

/-- **Answers at once are worth more than answers at the end.** Both mechanisms have the
same world, data, questions, number of questions and number of reports, and for both the
chance of a false report is at most 5%, for every analyst. With answers at once the valid
candidate is published with chance 95%, and no analyst does better. With both answers at
the end, the best chance is 71.25%. -/
theorem comparison :
    ((∀ A, P (falseReport (action immediate A)) ≤ 1/20 ∧
        P (found (action immediate A)) ≤ 19/20) ∧
      P (found (action immediate search)) = 19/20) ∧
    ((∀ B, P (falseReport (action delayed B)) ≤ 1/20 ∧
        P (found (action delayed B)) ≤ 57/80) ∧
      P (found (action delayed guess)) = 57/80) := by
  have four : ((4:ℕ) : ℝ≥0∞) * (19/80) = 19/20 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
      (by simp [ENNReal.div_eq_top])]
    norm_num
  have three : ((3:ℕ) : ℝ≥0∞) * (19/80) = 57/80 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
      (by simp [ENNReal.div_eq_top])]
    norm_num
  have hg (d : Fin 4) : (action delayed guess 2 (d, d)).2 = d ↔ d ≠ 3 := guess_finds (d, d)
  have early (A) : P (falseReport (action immediate A)) ≤ 1/20 := falseReport_le cal _
  refine ⟨⟨fun A => ⟨early A, ?_⟩, ?_⟩, fun B => ⟨?_, ?_⟩, ?_⟩
  · exact (found_le cal _ (Finset.card_filter_le _ _)).trans_eq four
  · rw [found_chance, Finset.sum_congr rfl fun d _ => cal d, Finset.sum_const, nsmul_eq_mul]
    simp only [search_finds]
    exact four
  · exact transfer immediate wait (fun act => P (falseReport act) ≤ 1/20) early B
  · exact (found_le cal _ (delayed_hits B)).trans_eq three
  · rw [found_chance, Finset.sum_congr rfl fun d _ => cal d, Finset.sum_const, nsmul_eq_mul]
    simp only [hg]
    exact three

end Chance

/-- A law on the worlds from whole weights. -/
theorem exists_law (c : World → ℕ) {N : ℕ} (hN : N ≠ 0) (total : ∑ w, c w = N) :
    ∃ P : Measure World, IsProbabilityMeasure P ∧
      ∀ s : Finset World, P s = ((∑ w ∈ s, c w : ℕ) : ℝ≥0∞) / N := by
  have one : ∑ w, (c w : ℝ≥0∞) / N = 1 := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, total]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top N)
  refine ⟨(PMF.ofFintype _ one).toMeasure, inferInstance, fun s => ?_⟩
  rw [PMF.toMeasure_apply_finset, Nat.cast_sum]
  simp only [PMF.ofFintype_apply, div_eq_mul_inv, Finset.sum_mul]

/-- The condition can be met. Here the other 5% are spread evenly. -/
theorem calibrated_exists : ∃ P : Measure World, IsProbabilityMeasure P ∧ Calibrated P := by
  obtain ⟨P, hP, h⟩ := exists_law (fun w => if w.1 = w.2 then 57 else 1) (N := 240) (by simp)
    (by decide)
  refine ⟨P, hP, fun i => ?_⟩
  rw [← Finset.coe_singleton, h, Finset.sum_singleton, if_pos rfl, ENNReal.div_eq_div_iff] <;>
    norm_num

/-- It is not enough that the data are right with chance 95% overall. Here each candidate
is valid with chance 1/4. The data are always right if it is candidate 0, 1 or 2, and right
with chance 80% if it is candidate 3. With delayed answers the same analyst reaches 75%. -/
theorem calibration_matters : ∃ P : Measure World, IsProbabilityMeasure P ∧
    (∀ i, P {w | w.1 = i} = 1/4) ∧ P {w | w.2 = w.1} = 19/20 ∧
    P (found (action delayed guess)) = 3/4 := by
  obtain ⟨P, hP, h⟩ := exists_law
    (fun w => if w.1 = w.2 then (if w.1 = 3 then 4 else 5) else if w = (3, 0) then 1 else 0)
    (N := 20) (by simp) (by decide)
  have count (p : World → Prop) [DecidablePred p] (k : ℕ) (hk : ∑ w with p w, (if w.1 = w.2 then
      (if w.1 = 3 then 4 else 5) else if w = (3, 0) then 1 else 0) = k) :
      P {w | p w} = (k : ℝ≥0∞) / (20 : ℕ) := by
    rw [← hk, ← h]; simp
  refine ⟨P, hP, fun i => ?_, ?_, ?_⟩
  · rw [count (fun w => w.1 = i) 5 (by revert i; decide), ENNReal.div_eq_div_iff] <;> norm_num
  · rw [count (fun w => w.2 = w.1) 19 (by decide)]; norm_num
  · rw [found, count (fun w => (action delayed guess 2 w).2 = w.2 ∧ w.2 = w.1) 15 (by decide),
      ENNReal.div_eq_div_iff] <;> norm_num

end LakatosTest.TwoRounds
