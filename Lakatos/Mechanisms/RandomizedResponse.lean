import Lakatos.Inputs
import Lakatos.Leakage.Composition

/- Randomized response: answer a yes or no question truthfully with chance `p`,
and give the opposite answer otherwise. -/
namespace Lakatos.Mechanisms
open MeasureTheory ProbabilityTheory Leakage
open scoped ENNReal

/-- The true answer `x` is kept if the coin `u` is true, and reversed if not. -/
def respond (x u : Bool) : Bool := if u then x else !x

private theorem respond_measurable {X : Type*} [MeasurableSpace X] {x u : X → Bool}
    (hx : Measurable x) (hu : Measurable u) : Measurable fun w => respond (x w) (u w) :=
  (measurable_of_finite fun q : Bool × Bool => respond q.1 q.2).comp (hx.prodMk hu)

/-- The rule that computes each reply from the data, the questions so far and one
coin for each question. Only the last question and its coin matter. Signal zero
is constant. -/
def respondRule {D Q : Type*} [MeasurableSpace D] [MeasurableSpace Q] (ask : Q → D → Bool)
    (hask : Measurable fun a : D × Q => ask a.2 a.1) : ResearchGame D (Q × Bool) Bool
  | 0 => ⟨fun _ => false, measurable_const⟩
  | n+1 => ⟨fun a => respond (ask (a.2 (Fin.last n)).1 a.1) (a.2 (Fin.last n)).2, by
      have last : Measurable fun a : D × (Fin (n+1) → Q × Bool) => a.2 (Fin.last n) :=
        (measurable_pi_apply _).comp measurable_snd
      exact respond_measurable (hask.comp (measurable_fst.prodMk (measurable_fst.comp last)))
        (measurable_snd.comp last)⟩

section Round
variable {Ω : Type*} {D K : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {x u : Ω → Bool} {p : ℝ≥0∞}

/-- **One round, given the past.** The question may depend on everything in `K`.
If the coin is independent of `K`, the answer leaks at most `2 * p` given any
event in `K`. -/
theorem respond_le (data : D ≤ K) (sub : K ≤ m) (hx : Measurable[K] x) (hu : Measurable u)
    (ind : Indep K (MeasurableSpace.comap u inferInstance) P)
    (keep : P (u ⁻¹' {true}) = p) (flip : P (u ⁻¹' {false}) ≤ p)
    {E : Set Ω} (hE : MeasurableSet[K] E) :
    leakage P[|E] D (fun w => respond (x w) (u w)) ≤ 2 * p := by
  have each (b z : Bool) : P.map u {a | respond b a = z} ≤ p := by
    have coin (c : Bool) : P.map u {c} ≤ p := by
      rw [Measure.map_apply hu (measurableSet_singleton c)]
      cases c
      exacts [flip, keep.le]
    have one : {a | respond b a = z} = {respond b z} := by
      ext a; cases a <;> cases b <;> cases z <;> simp [respond]
    rw [one]; exact coin _
  refine (leakage_fresh data sub hu ind (g := fun w a => respond (x w) a)
    (@respond_measurable (Ω × Bool) (K.prod inferInstance) _ _
      (@Measurable.comp _ _ _ (K.prod inferInstance) K _ _ _ hx (@measurable_fst Ω Bool K _))
      (@measurable_snd Ω Bool K _)) hE).trans ?_
  rw [tsum_fintype, Fintype.sum_bool, two_mul]
  exact add_le_add (iSup_le fun w => each _ _) (iSup_le fun w => each _ _)

/-- **Randomized response leaks exactly `2 * p`**, if the true answer depends on
the data, both true answers are possible, and `p` is at least one half. -/
theorem leakage_respond (sub : D ≤ m) (hx : Measurable[D] x) (hu : Measurable u)
    (ind : Indep D (MeasurableSpace.comap u inferInstance) P)
    (keep : P (u ⁻¹' {true}) = p) (flip : P (u ⁻¹' {false}) ≤ p)
    (both : ∀ b, P (x ⁻¹' {b}) ≠ 0) :
    leakage P D (fun w => respond (x w) (u w)) = 2 * p := by
  apply le_antisymm
  · simpa using respond_le le_rfl sub hx hu ind keep flip (@MeasurableSet.univ _ D)
  have each (z : Bool) : p ≤ peak P D ((fun w => respond (x w) (u w)) ⁻¹' {z}) := by
    have hB : MeasurableSet[D] (x ⁻¹' {z}) := hx (measurableSet_singleton z)
    refine le_iSup₂_of_le _ hB ?_
    have same : x ⁻¹' {z} ∩ (fun w => respond (x w) (u w)) ⁻¹' {z} =
        x ⁻¹' {z} ∩ u ⁻¹' {true} := by
      ext w; cases h : u w <;> cases z <;> simp [respond, h]
    rw [same, (Indep_iff _ _ _).mp ind _ _ hB ⟨{true}, measurableSet_singleton _, rfl⟩, keep,
      mul_comm, ENNReal.mul_div_cancel_right (both z) (measure_ne_top _ _)]
  rw [leakage, tsum_fintype, Fintype.sum_bool, two_mul]
  exact add_le_add (each _) (each _)

end Round

section Rounds
variable {Ω Q : Type*} [MeasurableSpace Q] {ask : Q → Ω → Bool}

/-- One more reply keeps the history measurable. Stated for a single σ-algebra,
which is the past in the proof below. -/
private theorem snoc_measurable (K : MeasurableSpace Ω)
    (h : Measurable fun a : Ω × Q => ask a.2 a.1) {c : Ω → Bool} (hc : Measurable c)
    (A : Analyst Q Bool) {n : ℕ} {y : Ω → Fin (n+1) → Bool} (hy : Measurable y) :
    Measurable fun w => (Fin.snoc (α := fun _ => Bool) (y w)
      (respond (ask (ResearchGame.choices A (y w) (Fin.last n)) w) (c w)) : Fin (n+2) → Bool) := by
  refine measurable_pi_lambda _ (Fin.lastCases ?_ fun i => ?_)
  · simp only [Fin.snoc_last]
    exact respond_measurable (h.comp (measurable_id.prodMk ((measurable_pi_apply (Fin.last n)).comp
      ((ResearchGame.choices_measurable A n).comp hy)))) hc
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp hy

private theorem ask_measurable (K : MeasurableSpace Ω)
    (h : Measurable fun a : Ω × Q => ask a.2 a.1) (q : Q) : Measurable (ask q) :=
  h.comp (measurable_id.prodMk measurable_const)

variable {D : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {u : ℕ → Ω → Bool} {p : ℝ≥0∞}

/-- The analyst names a question after each reply. Coin `n` is used for reply
`n+1`. Signal zero is constant. -/
def respondGame (ask : Q → Ω → Bool) (hask : Measurable fun a : Ω × Q => ask a.2 a.1)
    (u : ℕ → Ω → Bool) (hu : ∀ n, Measurable (u n)) : ResearchGame Ω Q Bool :=
  (respondRule ask hask).withInputs id measurable_id u hu

/-- If the questions concern only the data `d w`, the game is the rule on the
data alone. The rule is then run without the rest of the world. -/
theorem respondGame_data {X : Type*} [MeasurableSpace X] {d : Ω → X} (hd : Measurable d)
    {ask : Q → X → Bool} (hask : Measurable fun a : X × Q => ask a.2 a.1)
    (hu : ∀ n, Measurable (u n)) :
    respondGame (fun q w => ask q (d w))
      (hask.comp ((hd.comp measurable_fst).prodMk measurable_snd)) u hu =
    (respondRule ask hask).withInputs d hd u hu := by
  funext n; cases n <;> rfl

/-- The data and the first `n` coins. -/
abbrev past (D : MeasurableSpace Ω) (u : ℕ → Ω → Bool) (n : ℕ) : MeasurableSpace Ω :=
  D ⊔ ⨆ i < n, MeasurableSpace.comap (u i) inferInstance

/-- **Many adaptive rounds.** Questions concern the data, and each may depend on
all earlier replies. If each coin in use is independent of the data and the
earlier coins, `n` replies leak at most `(2 * p) ^ n`. -/
theorem respond_view (sub : D ≤ m) (hask : Measurable fun a : Ω × Q => ask a.2 a.1)
    (known : Measurable[D.prod inferInstance] fun a : Ω × Q => ask a.2 a.1)
    (hu : ∀ n, Measurable (u n))
    (A : Analyst Q Bool) (n : ℕ)
    (ind : ∀ i < n, Indep (past D u i) (MeasurableSpace.comap (u i) inferInstance) P)
    (keep : ∀ i < n, P (u i ⁻¹' {true}) = p) (flip : ∀ i < n, P (u i ⁻¹' {false}) ≤ p) :
    leakage P D ((respondGame ask hask u hu).view A n) ≤ (2 * p) ^ n := by
  have data (n : ℕ) : D ≤ past D u n := le_sup_left
  have small (n : ℕ) : past D u n ≤ m :=
    sup_le sub (iSup₂_le fun i _ => (hu i).comap_le)
  have mono (n : ℕ) : past D u n ≤ past D u (n+1) :=
    sup_le_sup_left (biSup_mono fun i hi => Nat.lt_succ_of_lt hi) _
  have coin (n : ℕ) : Measurable[past D u (n+1)] (u n) :=
    measurable_iff_comap_le.mpr ((le_iSup₂_of_le (f := fun i (_ : i < n+1) =>
      MeasurableSpace.comap (u i) inferInstance) n n.lt_succ_self le_rfl).trans le_sup_right)
  have fixed (q : Q) : Measurable[D] (ask q) := ask_measurable D known q
  have seen (n : ℕ) : Measurable[past D u n] ((respondGame ask hask u hu).view A n) := by
    induction n with
    | zero => exact @measurable_const _ _ _ (past D u 0) fun _ => false
    | succ n ih =>
      exact snoc_measurable (past D u (n+1))
        (known.mono (sup_le_sup (MeasurableSpace.comap_mono (data (n+1))) le_rfl) le_rfl)
        (coin n) A (ih.mono (mono n) le_rfl)
  have step := leakage_view (P := P) (D := D) (respondGame ask hask u hu) A
    (fun n => if n = 0 then 1 else 2 * p) n ?_ ?_
  · refine step.trans_eq ?_
    simp [Finset.prod_range_succ']
  · refine (leakage_indep (y := fun _ : Ω => false) measurable_const ?_).le
    rw [MeasurableSpace.comap_const]
    exact indep_bot_right _
  · intro n hn v _
    exact respond_le (data n) (small n) ((fixed _).mono (data n) le_rfl) (hu n) (ind n hn)
      (keep n hn) (flip n hn) (seen n (measurableSet_singleton v))

end Rounds

end Lakatos.Mechanisms
