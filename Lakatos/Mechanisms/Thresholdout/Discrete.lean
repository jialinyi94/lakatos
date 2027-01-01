import Lakatos.Mechanisms.Thresholdout.Accuracy
import Lakatos.Privacy.Geometric

/- Thresholdout with noise on a grid, for queries with values 0 and 1 on a table of `n`
rows. All noise is a multiple of `1/n`, and is given by integers that can be drawn
exactly. The threshold and the guesses can be any numbers. -/
namespace Lakatos.Mechanisms.Thresholdout
open MeasureTheory ProbabilityTheory ResearchGame

/-- Integer noise for one query: for the comparison, for the answer, and for the next
threshold. The comparison has the widest noise. -/
noncomputable def counts (q : unitInterval) : Measure (ℤ × ℤ × ℤ) :=
  (twoSided q).prod ((twoSided (q ^ 4)).prod (twoSided (q ^ 2)))

/-- Integer noise for the first threshold, and for every query. All of it is independent. -/
noncomputable def allCounts (q : unitInterval) : Measure (ℤ × (ℕ → ℤ × ℤ × ℤ)) :=
  (twoSided (q ^ 2)).prod (Measure.infinitePi fun _ => counts q)

/-- Integer noise read in units of `h`. -/
def toNoise (h : ℝ) (c : ℤ × (ℕ → ℤ × ℤ × ℤ)) : ℝ × (ℕ → Noise) :=
  (h * c.1, fun t => (h * (c.2 t).1, h * (c.2 t).2.1, h * (c.2 t).2.2))

/-- The scale `σ` for which the comparison noise continues with chance `q`. -/
noncomputable def gridScale (h q : ℝ) : ℝ := h / (4 * Real.log (1 / q))

variable {h : ℝ} {q : unitInterval}

private theorem log_pos (h0 : 0 < (q : ℝ)) (h1 : (q : ℝ) < 1) : 0 < Real.log (1 / q) :=
  Real.log_pos (by rwa [lt_div_iff₀ h0, one_mul])

theorem gridScale_pos (hh : 0 < h) (h0 : 0 < (q : ℝ)) (h1 : (q : ℝ) < 1) : 0 < gridScale h q := by
  have := log_pos h0 h1
  unfold gridScale; positivity

/-- **The integers give the noise of the mechanism.** -/
theorem toNoise_law (hh : 0 < h) (h0 : 0 < (q : ℝ)) (h1 : (q : ℝ) < 1) :
    MeasurePreserving (toNoise h) (allCounts q) (coins (gridNoise h) (gridScale h q)) := by
  have hl := log_pos h0 h1
  have scale {b : ℝ} {k : ℕ} (hb : b * k = 4 * gridScale h q) (hk : 0 < k) :
      gridNoise h b = (twoSided (q ^ k)).map fun z : ℤ => h * (z : ℝ) := by
    have hk : (0 : ℝ) < k := by exact_mod_cast hk
    have e : h / b = k * Real.log (1 / q) := by
      have hb' : b = h / (k * Real.log (1 / q)) := by
        rw [eq_div_iff (by positivity), ← mul_assoc, hb, gridScale]; field_simp
      rw [hb']; field_simp
    have : continues h b = q ^ k := Subtype.ext (by
      change Real.exp (-|h / b|) = (q : ℝ) ^ k
      rw [e, abs_of_pos (by positivity), one_div, Real.log_inv, mul_neg, neg_neg,
        Real.exp_nat_mul, Real.exp_log h0])
    rw [gridNoise, this]
  have m : Measurable fun z : ℤ => h * (z : ℝ) := measurable_of_countable _
  have e1 := scale (b := gridScale h q) (k := 4) (by push_cast; ring) (by norm_num)
  have e2 := scale (b := 2 * gridScale h q) (k := 2) (by push_cast; ring) (by norm_num)
  have e4 := scale (b := 4 * gridScale h q) (k := 1) (by push_cast; ring) (by norm_num)
  rw [pow_one] at e4
  have one : (counts q).map (Prod.map (fun z : ℤ => h * (z : ℝ))
      (Prod.map (fun z : ℤ => h * (z : ℝ)) fun z : ℤ => h * (z : ℝ))) =
      noise (gridNoise h) (gridScale h q) := by
    rw [counts, noise, e1, e2, e4, Measure.map_prod_map _ _ m m,
      Measure.map_prod_map _ _ m (m.prodMap m)]
  have : IsProbabilityMeasure (counts q) := by unfold counts; infer_instance
  have hm := m.prodMap (m.prodMap m)
  refine ⟨(m.comp measurable_fst).prodMk (measurable_pi_lambda _ fun t =>
    hm.comp ((measurable_pi_apply t).comp measurable_snd)), ?_⟩
  rw [coins, ← one, ← Measure.infinitePi_map_pi (μ := fun _ : ℕ => counts q) fun _ => hm, e2,
    Measure.map_prod_map _ _ m (by fun_prop), allCounts]
  rfl

section Binary
variable {n : ℕ} {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q] {φ : Q × X → ℝ}
  {guess : Q → ℝ} (hφ : Measurable φ) (hg : Measurable guess) (A : Analyst Q Answer)

omit [MeasurableSpace X] [MeasurableSpace Q] in
/-- A mean of zeros and ones moves on the grid with step `1/n`. -/
theorem mean_grid (binary : ∀ p, φ p = 0 ∨ φ p = 1) (s : Fin n → X) (i : Fin n) (a : X) (x : Q) :
    mean φ s x - mean φ (Function.update s i a) x ∈ AddSubgroup.zmultiples (1 / (n : ℝ)) := by
  rw [mean_update, AddSubgroup.mem_zmultiples_iff]
  rcases binary (x, s i) with h | h <;> rcases binary (x, a) with h' | h' <;> rw [h, h']
  · exact ⟨0, by simp⟩
  · exact ⟨-1, by simp [neg_div]⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

/-- **The record with integer noise is private**, for every analyst and every number of
queries. The factor between the chances of an event is at most `q ^ (-8 B)`. -/
theorem record_private_grid (T : ℝ) (B : ℕ) (hn : 0 < n) (h0 : 0 < (q : ℝ)) (h1 : (q : ℝ) < 1)
    (binary : ∀ p, φ p = 0 ∨ φ p = 1) (t : ℕ) :
    Private (record (n := n) T B hφ hg A (gridNoise (1 / n)) (gridScale (1 / n) q) t)
      (8 * B * Real.log (1 / q)) 0 := by
  have hh : 0 < 1 / (n : ℝ) := by positivity
  have hl := log_pos h0 h1
  have main := record_private_of T B hφ hg A (gridNoise_shifts hh) (gridScale_pos hh h0 h1)
    (fun p => by rcases binary p with h | h <;> simp [h])
    (fun p => by rcases binary p with h | h <;> simp [h])
    (AddSubgroup.mem_zmultiples _) (mean_grid binary) t
  convert main using 1
  unfold gridScale
  field_simp
  ring

/-- **Accuracy with integer noise.** Suppose `24 log (4 m / β) ≤ n τ log (1/q)` and
`64 B log (1/q) ≤ τ`. Then, except with chance `β`, every query is answered within `τ` of
its population mean, until `B` guesses have missed by more than `τ/2`. -/
theorem accurate_grid {β τ : ℝ} {m B : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (hn : 0 < n)
    (h0 : 0 < (q : ℝ)) (h1 : (q : ℝ) < 1) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hm : 0 < m) (hB : 0 < B) (binary : ∀ p, φ p = 0 ∨ φ p = 1)
    (rows : 24 * Real.log (4 * m / β) ≤ n * τ * Real.log (1 / q))
    (budget : 64 * B * Real.log (1 / q) ≤ τ) :
    (law (gridNoise (1 / n)) μ n (gridScale (1 / n) q)).real
      {w | ∃ i < m, misses μ hφ hg A τ B (i+1) w < B ∧
        ¬ ∃ r, signal (game (3*τ/4) B hφ hg) A (i+1) w = .inr r ∧
          |r - population φ μ (action (game (3*τ/4) B hφ hg) A i w)| < τ} ≤ β := by
  have hh : 0 < 1 / (n : ℝ) := by positivity
  have hl := log_pos h0 h1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : 0 < Real.log (4 * m / β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; linarith)
  refine accurate_of μ (gridNoise_shifts hh) (gridNoise_tails hh) le_rfl
    (gridScale_pos hh h0 h1) ?_ hτ hτ' hβ hβ' hm hB hφ hg A
    (fun p => by rcases binary p with h | h <;> simp [h])
    (fun p => by rcases binary p with h | h <;> simp [h])
    (AddSubgroup.mem_zmultiples _) (mean_grid binary) ?_
  · unfold gridScale scale
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have e : 2 * B / (gridScale (1 / n) q * (τ / 8)) = 64 * B * Real.log (1 / q) / τ * n := by
      unfold gridScale; field_simp; norm_num
    rw [e]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hτ).mpr budget)

end Binary
end Lakatos.Mechanisms.Thresholdout
