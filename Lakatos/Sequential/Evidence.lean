import Mathlib.Probability.Process.Filtration

/- One step of evidence collected over time. A multiplier is applied to the
evidence after each new observation. Nothing here mentions a research game. -/
namespace Lakatos.Sequential
open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Given the information in `H`, the multiplier `g` has conditional mean at most
one. The statement uses integrals over events known in `H`, so `g` need not be
integrable and may be infinite. -/
def Safe (P : Measure Ω) (H : MeasurableSpace Ω) (g : Ω → ℝ≥0∞) : Prop :=
  ∀ B, MeasurableSet[H] B → ∫⁻ w in B, g w ∂P ≤ P B

/-- Multiplying a known weight by a safe multiplier does not increase its mean on
any known event. -/
theorem Safe.wealth {H : MeasurableSpace Ω} (hH : H ≤ m) {g W : Ω → ℝ≥0∞} (hg : Measurable[m] g)
    (s : Safe P H g) (hW : Measurable[H] W) {B : Set Ω} (hB : MeasurableSet[H] B) :
    ∫⁻ w in B, W w * g w ∂P ≤ ∫⁻ w in B, W w ∂P := by
  have le : (P.withDensity g).trim hH ≤ P.trim hH := Measure.le_iff.mpr fun C hC => by
    rw [trim_measurableSet_eq hH hC, trim_measurableSet_eq hH hC, withDensity_apply _ (hH _ hC)]
    exact s C hC
  have hi : Measurable[H] (B.indicator W) := hW.indicator hB
  calc _ = ∫⁻ w, B.indicator W w ∂(P.withDensity g) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hg (hi.mono hH le_rfl),
          ← lintegral_indicator (hH _ hB)]
        congr 1; ext w; by_cases h : w ∈ B <;> simp [h, mul_comm]
    _ = ∫⁻ w, B.indicator W w ∂((P.withDensity g).trim hH) := (lintegral_trim hH hi).symm
    _ ≤ ∫⁻ w, B.indicator W w ∂(P.trim hH) := lintegral_mono' le le_rfl
    _ = _ := by rw [lintegral_trim hH hi, lintegral_indicator (hH _ hB)]

/-- The adaptive step. If the multiplier is safe for each *fixed* choice in `N`,
it is safe for a choice made from current information. The weight must vanish
when the choice falls outside `N`. Countability of the choices is needed, as
`LakatosTest.Uncountable` shows. -/
theorem Safe.choose {U : Type*} [Countable U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {H : MeasurableSpace Ω} (hH : H ≤ m) {g : U → Ω → ℝ≥0∞} (hg : ∀ u, Measurable[m] (g u))
    {N : Set U} (s : ∀ u ∈ N, Safe P H (g u)) {c : Ω → U} (hc : Measurable[H] c)
    {W : Ω → ℝ≥0∞} (hW : Measurable[H] W) (off : ∀ w, c w ∉ N → W w = 0)
    {B : Set Ω} (hB : MeasurableSet[H] B) :
    ∫⁻ w in B, W w * g (c w) w ∂P ≤ ∫⁻ w in B, W w ∂P := by
  let D u := B ∩ c ⁻¹' {u}
  have hD u : MeasurableSet[H] (D u) := hB.inter (hc (measurableSet_singleton u))
  have cover : B = ⋃ u, D u := by ext; simp [D]
  have disj : Pairwise (Function.onFun Disjoint D) := fun u v h =>
    Set.disjoint_left.mpr fun w a b => h (a.2.symm.trans b.2)
  have split (f : Ω → ℝ≥0∞) : ∫⁻ w in B, f w ∂P = ∑' u, ∫⁻ w in D u, f w ∂P := by
    conv_lhs => rw [cover]
    exact lintegral_iUnion (fun u => hH _ (hD u)) disj f
  rw [split, split]
  refine ENNReal.tsum_le_tsum fun u => ?_
  by_cases h : u ∈ N
  · rw [setLIntegral_congr_fun (hH _ (hD u)) (g := fun w => W w * g u w)
      fun w hw => by simp only [show c w = u from hw.2]]
    exact (s u h).wealth hH (hg u) hW (hD u)
  · rw [setLIntegral_congr_fun (hH _ (hD u)) (g := fun _ => 0)
      fun w hw => by simp [off w (by rw [show c w = u from hw.2]; exact h)]]
    simp

/-- Ville's inequality. If a nonnegative process never grows on average given
what is known, the probability that it ever reaches one is at most its initial
mean. -/
theorem ville {F : Filtration ℕ m} {M : ℕ → Ω → ℝ≥0∞} (ad : ∀ n, Measurable[F n] (M n))
    (step : ∀ n B, MeasurableSet[F n] B →
      ∫⁻ w in B, M (n+1) w ∂P ≤ ∫⁻ w in B, M n w ∂P) :
    P {w | ∃ n, 1 ≤ M n w} ≤ ∫⁻ w, M 0 w ∂P := by
  let C n := {w | ∃ k ≤ n, 1 ≤ M k w}
  have hit (k : ℕ) : MeasurableSet[F k] {w | 1 ≤ M k w} := measurableSet_le measurable_const (ad k)
  have C_eq (n : ℕ) : C n = ⋃ k ∈ Set.Iic n, {w | 1 ≤ M k w} := by ext; simp [C]
  have hC (n : ℕ) : MeasurableSet[F n] (C n) := by
    rw [C_eq]
    exact MeasurableSet.biUnion (Set.to_countable _) fun k hk => F.mono hk _ (hit k)
  have mass (n : ℕ) (A : Set Ω) : P (A ∩ {w | 1 ≤ M n w}) ≤
      ∫⁻ w in A ∩ {w | 1 ≤ M n w}, M n w ∂P := by
    calc _ = ∫⁻ _ in A ∩ {w | 1 ≤ M n w}, 1 ∂P := by simp
      _ ≤ _ := setLIntegral_mono ((ad n).mono (F.le n) le_rfl) fun w hw => hw.2
  have key (n : ℕ) : P (C n) + ∫⁻ w in (C n)ᶜ, M n w ∂P ≤ ∫⁻ w, M 0 w ∂P := by
    induction n with
    | zero =>
      have e : C 0 = Set.univ ∩ {w | 1 ≤ M 0 w} := by ext; simp [C]
      rw [← lintegral_add_compl (μ := P) (M 0) (F.le 0 _ (hC 0))]
      refine add_le_add ?_ le_rfl
      rw [e]; exact mass 0 _
    | succ n ih =>
      have e1 : C (n+1) ⊆ C n ∪ ((C n)ᶜ ∩ {w | 1 ≤ M (n+1) w}) := by
        rintro w ⟨k, hk, h⟩
        by_cases c : w ∈ C n
        · exact .inl c
        · rcases hk.eq_or_lt with rfl | hk
          · exact .inr ⟨c, h⟩
          · exact absurd ⟨k, Nat.le_of_lt_succ hk, h⟩ c
      have e2 : (C (n+1))ᶜ ⊆ (C n)ᶜ \ {w | 1 ≤ M (n+1) w} := fun w hw =>
        ⟨fun ⟨k, hk, h⟩ => hw ⟨k, hk.trans (Nat.le_succ n), h⟩, fun h => hw ⟨n+1, le_rfl, h⟩⟩
      calc _ ≤ (P (C n) + ∫⁻ w in (C n)ᶜ ∩ {w | 1 ≤ M (n+1) w}, M (n+1) w ∂P) +
              ∫⁻ w in (C n)ᶜ \ {w | 1 ≤ M (n+1) w}, M (n+1) w ∂P := by
            gcongr
            exact (measure_mono e1).trans ((measure_union_le _ _).trans (by gcongr; exact mass _ _))
        _ = P (C n) + ∫⁻ w in (C n)ᶜ, M (n+1) w ∂P := by
            rw [add_assoc, lintegral_inter_add_sdiff _ _ (F.le _ _ (hit (n+1)))]
        _ ≤ _ := (add_le_add le_rfl (step n _ (hC n).compl)).trans ih
  have lim : {w | ∃ n, 1 ≤ M n w} = ⋃ n, C n := by
    ext w; simp only [C, Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨fun ⟨n, h⟩ => ⟨n, n, le_rfl, h⟩, fun ⟨_, k, _, h⟩ => ⟨k, h⟩⟩
  have mono : Monotone C := fun a b hab w ⟨k, hk, h⟩ => ⟨k, hk.trans hab, h⟩
  rw [lim, mono.measure_iUnion]
  exact iSup_le fun n => le_self_add.trans (key n)

end Lakatos.Sequential
