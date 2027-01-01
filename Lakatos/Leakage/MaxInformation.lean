import Lakatos.Leakage
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ConditionalProbability

/- Approximate max-information, as a pair of a factor and an additive error. The
factor is `2 ^ k` for `k` bits. Everything is stated for one law of the data. -/
namespace Lakatos.Leakage
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω X Y Z U : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace U] {P : Measure Ω} {x : Ω → X} {y : Ω → Y} {C d : ℝ≥0∞}

/-- Every event about data and signal is at most `C` times as likely as it would
be if they were independent, plus `d`. -/
def MaxInfo (P : Measure Ω) (x : Ω → X) (y : Ω → Y) (C d : ℝ≥0∞) : Prop :=
  ∀ R : Set (X × Y), MeasurableSet R →
    P ((fun w => (x w, y w)) ⁻¹' R) ≤ C * ((P.map x).prod (P.map y)) R + d

/-- The bound extends from events to functions with values in [0,1]. -/
theorem MaxInfo.lintegral_le (h : MaxInfo P x y C d) (hx : Measurable x) (hy : Measurable y)
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) (le_one : ∀ a, f a ≤ 1) :
    ∫⁻ w, f (x w, y w) ∂P ≤ C * ∫⁻ a, f a ∂(P.map x).prod (P.map y) + d := by
  have real (a : X × Y) : f a = ENNReal.ofReal (f a).toReal :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (le_one a))).symm
  have cake (μ : Measure (X × Y)) :
      ∫⁻ a, f a ∂μ = ∫⁻ t in Set.Ioi (0:ℝ), μ {a | t < (f a).toReal} := by
    rw [← lintegral_eq_lintegral_meas_lt μ (.of_forall fun _ => ENNReal.toReal_nonneg)
      hf.ennreal_toReal.aemeasurable]
    exact lintegral_congr real
  have anti (μ : Measure (X × Y)) : Measurable fun t : ℝ => μ {a | t < (f a).toReal} :=
    Antitone.measurable fun s t hst => measure_mono fun a ha => hst.trans_lt ha
  have small (t : ℝ) : P.map (fun w => (x w, y w)) {a | t < (f a).toReal} ≤
      C * ((P.map x).prod (P.map y)) {a | t < (f a).toReal} +
        (Set.Iio (1:ℝ)).indicator (fun _ => d) t := by
    have hm : MeasurableSet {a | t < (f a).toReal} :=
      measurableSet_lt measurable_const hf.ennreal_toReal
    by_cases ht : t < 1
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr ht), Measure.map_apply (hx.prodMk hy) hm]
      exact h _ hm
    · rw [show {a | t < (f a).toReal} = ∅ from Set.eq_empty_of_forall_notMem fun a ha =>
        ht (lt_of_lt_of_le ha (ENNReal.toReal_mono ENNReal.one_ne_top (le_one a)))]
      simp
  calc ∫⁻ w, f (x w, y w) ∂P = ∫⁻ a, f a ∂P.map (fun w => (x w, y w)) :=
        (lintegral_map hf (hx.prodMk hy)).symm
    _ ≤ ∫⁻ t in Set.Ioi (0:ℝ), (C * ((P.map x).prod (P.map y)) {a | t < (f a).toReal} +
          (Set.Iio (1:ℝ)).indicator (fun _ => d) t) := by
        rw [cake]; exact lintegral_mono small
    _ = _ := by
        rw [lintegral_add_left ((anti _).const_mul C), lintegral_const_mul C (anti _), ← cake,
          lintegral_indicator measurableSet_Iio, lintegral_const,
          Measure.restrict_restrict measurableSet_Iio, Measure.restrict_apply_univ,
          Set.inter_comm, Set.Ioi_inter_Iio]
        simp

/-- **Risk.** If each fixed signal value makes the data bad with chance at most
`β`, then data and signal together are bad with chance at most `C * β + d`. -/
theorem MaxInfo.risk_le [IsProbabilityMeasure P] (h : MaxInfo P x y C d) (hx : Measurable x)
    (hy : Measurable y) {R : Set (X × Y)} (hR : MeasurableSet R) {β : ℝ≥0∞}
    (fixed : ∀ v, P {w | (x w, v) ∈ R} ≤ β) :
    P {w | (x w, y w) ∈ R} ≤ min 1 (C * β + d) := by
  have := Measure.isProbabilityMeasure_map (μ := P) hy.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := P) hx.aemeasurable
  refine le_min prob_le_one ((h R hR).trans ?_)
  gcongr
  rw [Measure.prod_apply_symm hR]
  refine (lintegral_mono fun v => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  rw [Measure.map_apply hx (measurable_prodMk_right hR)]
  exact fixed v

/-- **Risk of a chosen claim.** Errors depend on the data only, and each fixed
claim is wrong with chance at most `β`. A claim chosen from the signal is wrong
with chance at most `C * β + d`. The signal may take any values. -/
theorem MaxInfo.selectionRisk_le {H : Type*} [MeasurableSpace H] [Countable H] [Nonempty H]
    [MeasurableSingletonClass H] [IsProbabilityMeasure P] (h : MaxInfo P x y C d)
    (hx : Measurable x) (hy : Measurable y) {bad : H → Set X} (hb : ∀ i, MeasurableSet (bad i))
    {β : ℝ≥0∞} (fixed : ∀ i, P (x ⁻¹' bad i) ≤ β) :
    Selection.selectionRisk P (MeasurableSpace.comap y inferInstance) (fun i => x ⁻¹' bad i) ≤
      min 1 (C * β + d) := by
  refine iSup₂_le fun c hc => ?_
  obtain ⟨g, hg, rfl⟩ := hc.exists_eq_measurable_comp
  have e : {a : X × Y | a.1 ∈ bad (g a.2)} = ⋃ i, bad i ×ˢ (g ⁻¹' {i}) := by ext; simp
  exact h.risk_le hx hy (R := {a | a.1 ∈ bad (g a.2)})
    (e ▸ .iUnion fun i => (hb i).prod (hg (measurableSet_singleton i))) fun v => fixed (g v)

/-- A signal independent of the data has factor 1 and no error. -/
theorem maxInfo_indep [IsProbabilityMeasure P] (hx : Measurable x) (hy : Measurable y)
    (ind : IndepFun x y P) : MaxInfo P x y 1 0 := fun R hR => by
  rw [one_mul, add_zero, ← (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable
    hy.aemeasurable).mp ind, Measure.map_apply (hx.prodMk hy) hR]

/-- Almost surely equal signals preserve the bound. -/
theorem MaxInfo.congr (h : MaxInfo P x y C d) {y' : Ω → Y} (e : y =ᵐ[P] y') :
    MaxInfo P x y' C d := fun R hR => by
  rw [← Measure.map_congr e]
  refine (measure_mono_ae ?_).trans (h R hR)
  filter_upwards [e] with w hw hR'
  change (x w, y w) ∈ R
  rw [hw]; exact hR'

/-- **Processing.** The result may use noise that is independent of data and
signal together. -/
theorem MaxInfo.process [IsProbabilityMeasure P] (h : MaxInfo P x y C d) (hx : Measurable x)
    (hy : Measurable y) {u : Ω → U} (hu : Measurable u)
    (ind : IndepFun (fun w => (x w, y w)) u P) {f : Y × U → Z} (hf : Measurable f) :
    MaxInfo P x (fun w => f (y w, u w)) C d := by
  intro R hR
  have := Measure.isProbabilityMeasure_map (μ := P) hy.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := P) hx.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := P) hu.aemeasurable
  have hT : MeasurableSet {a : (X × Y) × U | (a.1.1, f (a.1.2, a.2)) ∈ R} :=
    ((measurable_fst.comp measurable_fst).prodMk
      (hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))) hR
  have law := (indepFun_iff_map_prod_eq_prod_map_map (hx.prodMk hy).aemeasurable
    hu.aemeasurable).mp ind
  have law' := (indepFun_iff_map_prod_eq_prod_map_map hy.aemeasurable hu.aemeasurable).mp
    (ind.comp measurable_snd measurable_id)
  have key := h.lintegral_le hx hy (measurable_measure_prodMk_left (ν := P.map u) hT)
    fun _ => prob_le_one
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · rw [← lintegral_map (measurable_measure_prodMk_left hT) (hx.prodMk hy),
      ← Measure.prod_apply hT, ← law, Measure.map_apply ((hx.prodMk hy).prodMk hu) hT]
    rfl
  · have e : P.map (fun w => f (y w, u w)) = ((P.map y).prod (P.map u)).map f := by
      rw [← law', Measure.map_map hf (hy.prodMk hu)]; rfl
    congr 2
    rw [e, Measure.prod_apply hR, lintegral_prod _ (measurable_measure_prodMk_left hT).aemeasurable]
    refine lintegral_congr fun a => ?_
    rw [Measure.map_apply hf (measurable_prodMk_left hR),
      Measure.prod_apply (hf (measurable_prodMk_left hR))]
    rfl

/-- Where the bound exceeds 1 it can be replaced by 1. -/
private theorem MaxInfo.capped [IsFiniteMeasure P] (h : MaxInfo P x y C d) (hx : Measurable x)
    {R : Set (X × Y)} (hR : MeasurableSet R) :
    P ((fun w => (x w, y w)) ⁻¹' R) ≤
      ∫⁻ w, min 1 (C * P.map y (Prod.mk (x w) ⁻¹' R)) ∂P + d := by
  have hg : Measurable fun a => C * P.map y (Prod.mk a ⁻¹' R) :=
    (measurable_measure_prodMk_left hR).const_mul C
  let S : Set X := {a | C * P.map y (Prod.mk a ⁻¹' R) ≤ 1}
  have hS : MeasurableSet S := hg measurableSet_Iic
  have low : P ((fun w => (x w, y w)) ⁻¹' (R ∩ S ×ˢ Set.univ)) ≤
      ∫⁻ w in x ⁻¹' S, min 1 (C * P.map y (Prod.mk (x w) ⁻¹' R)) ∂P + d := by
    refine (h _ (hR.inter (hS.prod .univ))).trans (add_le_add_left (le_of_eq ?_) d)
    rw [Measure.prod_apply (hR.inter (hS.prod .univ)),
      lintegral_map (measurable_measure_prodMk_left (hR.inter (hS.prod .univ))) hx,
      ← lintegral_const_mul C (f := fun w => P.map y (Prod.mk (x w) ⁻¹' (R ∩ S ×ˢ Set.univ)))
        ((measurable_measure_prodMk_left (hR.inter (hS.prod .univ))).comp hx),
      ← lintegral_indicator (hx hS)]
    refine lintegral_congr fun w => ?_
    by_cases hw : x w ∈ S
    · rw [Set.indicator_of_mem (show w ∈ x ⁻¹' S from hw), min_eq_right hw]
      congr 2; ext; simp [hw]
    · rw [Set.indicator_of_notMem (show w ∉ x ⁻¹' S from hw),
        show Prod.mk (x w) ⁻¹' (R ∩ S ×ˢ Set.univ) = ∅ by ext; simp [hw]]
      simp
  have high : P ((fun w => (x w, y w)) ⁻¹' R ∩ (x ⁻¹' S)ᶜ) ≤
      ∫⁻ w in (x ⁻¹' S)ᶜ, min 1 (C * P.map y (Prod.mk (x w) ⁻¹' R)) ∂P := by
    refine (measure_mono Set.inter_subset_right).trans ?_
    rw [← setLIntegral_one]
    refine setLIntegral_mono' (hx hS).compl fun w hw => ?_
    have hw' : ¬ C * P.map y (Prod.mk (x w) ⁻¹' R) ≤ 1 := hw
    rw [min_eq_left (le_of_lt (not_le.mp hw'))]
  rw [← measure_inter_add_sdiff _ (hx hS), ← lintegral_add_compl _ (hx hS), add_right_comm]
  refine add_le_add (le_trans (le_of_eq ?_) low) high
  congr 1; ext; simp

section Countable
variable [Countable Y] [MeasurableSingletonClass Y]

/-- Split an event by the value of a signal. -/
private theorem split (hy : Measurable y) {E : Set Ω} (hE : MeasurableSet E) :
    P E = ∑' v, P (y ⁻¹' {v} ∩ E) := by
  rw [← measure_iUnion (fun u v ne => Set.disjoint_left.mpr fun _ a b => ne (a.1.symm.trans b.1))
    fun v => (hy (measurableSet_singleton v)).inter hE]
  congr 1; ext; simp

/-- **Leakage gives approximate max-information.** A signal with leakage factor
at most `C` has max-information factor `C / d` with error `d`. -/
theorem leakage_maxInfo [IsProbabilityMeasure P] (hx : Measurable x) (hy : Measurable y)
    (h : leakage P (MeasurableSpace.comap x inferInstance) y ≤ C) (hC : C ≠ ∞)
    (hd : d ≠ 0) (hd' : d ≠ ∞) : MaxInfo P x y (C / d) d := by
  intro R hR
  have := Measure.isProbabilityMeasure_map (μ := P) hx.aemeasurable
  have hC0 : C ≠ 0 := fun h0 => by simpa [h0] using (one_le_leakage hy).trans h
  have h0 : C / d ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hC0, hd'⟩
  have h1 : C / d ≠ ∞ := ENNReal.div_ne_top hC hd
  let k (v : Y) := peak P (MeasurableSpace.comap x inferInstance) (y ⁻¹' {v})
  have cell (v : Y) : P (y ⁻¹' {v} ∩ (fun w => (x w, y w)) ⁻¹' R) ≤
      C / d * (P.map x {a | (a, v) ∈ R} * P (y ⁻¹' {v})) + k v / (C / d) := by
    have hS : MeasurableSet {a | (a, v) ∈ R} := measurable_prodMk_right hR
    have e : y ⁻¹' {v} ∩ (fun w => (x w, y w)) ⁻¹' R = x ⁻¹' {a | (a, v) ∈ R} ∩ y ⁻¹' {v} := by
      ext w; constructor
      · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
      · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
    rw [e, Measure.map_apply hx hS]
    rcases le_total (k v) (C / d * P (y ⁻¹' {v})) with small | large
    · have hB : MeasurableSet[MeasurableSpace.comap x inferInstance] (x ⁻¹' {a | (a, v) ∈ R}) :=
        ⟨_, hS, rfl⟩
      refine le_add_right ((inter_le_peak hB).trans ?_)
      calc _ ≤ C / d * P (y ⁻¹' {v}) * P (x ⁻¹' {a | (a, v) ∈ R}) := by gcongr
        _ = _ := by ring
    · refine le_add_left ((measure_mono Set.inter_subset_right).trans ?_)
      rw [ENNReal.le_div_iff_mul_le (.inl h0) (.inl h1), mul_comm]
      exact large
  rw [split hy ((hx.prodMk hy) hR), Measure.prod_apply_symm hR, lintegral_countable']
  refine (ENNReal.tsum_le_tsum cell).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  refine add_le_add (le_of_eq ?_) ?_
  · congr 1
    exact tsum_congr fun v => by rw [Measure.map_apply hy (measurableSet_singleton v)]; rfl
  · simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    change leakage _ _ _ * _ ≤ _
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    exact (ENNReal.div_le_div_right h _).trans_eq (ENNReal.div_div_cancel hC0 hC)

/-- **Two rounds.** Suppose that, given each possible first signal, the second
has factor `C'` and error `d'` with the data. Then factors multiply and errors
add. -/
theorem MaxInfo.pair [IsProbabilityMeasure P] (h : MaxInfo P x y C d) (hx : Measurable x)
    (hy : Measurable y) {z : Ω → Z} (hz : Measurable z) {C' d' : ℝ≥0∞}
    (next : ∀ v, P (y ⁻¹' {v}) ≠ 0 → MaxInfo P[|y ⁻¹' {v}] x z C' d') :
    MaxInfo P x (fun w => (y w, z w)) (C * C') (d + d') := by
  intro R hR
  have hyz := hy.prodMk hz
  let T (v : Y) : Set (X × Z) := {a | (a.1, (v, a.2)) ∈ R}
  have hT (v : Y) : MeasurableSet (T v) :=
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)) hR
  -- the chance of `R` under the law of the second signal given the first
  let g (a : X × Y) : ℝ≥0∞ := (P[|y ⁻¹' {a.2}]).map z (Prod.mk a.1 ⁻¹' T a.2)
  have hg : Measurable g := measurable_from_prod_countable_left fun v => by
    exact measurable_measure_prodMk_left (ν := (P[|y ⁻¹' {v}]).map z) (hT v)
  have cell (v : Y) : P (y ⁻¹' {v} ∩ (fun w => (x w, (y w, z w))) ⁻¹' R) ≤
      ∫⁻ w in y ⁻¹' {v}, min 1 (C' * g (x w, y w)) ∂P + P (y ⁻¹' {v}) * d' := by
    have hv : MeasurableSet (y ⁻¹' {v}) := hy (measurableSet_singleton v)
    by_cases h0 : P (y ⁻¹' {v}) = 0
    · rw [measure_mono_null Set.inter_subset_left h0]; exact bot_le
    have e : y ⁻¹' {v} ∩ (fun w => (x w, (y w, z w))) ⁻¹' R =
        y ⁻¹' {v} ∩ (fun w => (x w, z w)) ⁻¹' T v := by
      ext w; constructor <;> (rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩)
    rw [e, ← cond_mul_eq_inter hv]
    refine (mul_le_mul_left ((next v h0).capped hx (hT v)) _).trans (le_of_eq ?_)
    rw [add_mul, mul_comm d']
    congr 1
    rw [setLIntegral_congr_fun hv (g := fun w => min 1 (C' * g (x w, v)))
        fun w (hw : y w = v) => by simp only [hw], ProbabilityTheory.cond, lintegral_smul_measure,
      smul_eq_mul, mul_right_comm, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
    rfl
  have whole : ∑' v, P (y ⁻¹' {v}) = 1 := by
    simpa using (split hy (P := P) .univ).symm
  have mean : ∫⁻ a, g a ∂(P.map x).prod (P.map y) =
      ((P.map x).prod (P.map fun w => (y w, z w))) R := by
    have := Measure.isProbabilityMeasure_map (μ := P) hx.aemeasurable
    have := Measure.isProbabilityMeasure_map (μ := P) hyz.aemeasurable
    rw [lintegral_prod _ hg.aemeasurable, Measure.prod_apply hR]
    refine lintegral_congr fun a => ?_
    have ha : MeasurableSet (Prod.mk a ⁻¹' R) := measurable_prodMk_left hR
    rw [lintegral_countable', Measure.map_apply hyz ha, split hy (hyz ha)]
    refine tsum_congr fun v => ?_
    have hv : MeasurableSet (y ⁻¹' {v}) := hy (measurableSet_singleton v)
    rw [Measure.map_apply hy (measurableSet_singleton v)]
    change (P[|y ⁻¹' {v}]).map z (Prod.mk a ⁻¹' T v) * _ = _
    rw [Measure.map_apply hz (measurable_prodMk_left (hT v)), cond_mul_eq_inter hv]
    congr 1
    ext w; constructor <;> (rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩)
  have parts : ∑' v, ∫⁻ w in y ⁻¹' {v}, min 1 (C' * g (x w, y w)) ∂P =
      ∫⁻ w, min 1 (C' * g (x w, y w)) ∂P := by
    rw [← lintegral_iUnion (fun v => hy (measurableSet_singleton v)) fun u v ne =>
      Set.disjoint_left.mpr fun _ a b => ne (a.symm.trans b)]
    congr 1
    rw [show (⋃ v, y ⁻¹' {v}) = Set.univ by ext; simp, Measure.restrict_univ]
  calc P ((fun w => (x w, (y w, z w))) ⁻¹' R)
      = ∑' v, P (y ⁻¹' {v} ∩ (fun w => (x w, (y w, z w))) ⁻¹' R) := split hy ((hx.prodMk hyz) hR)
    _ ≤ ∑' v, (∫⁻ w in y ⁻¹' {v}, min 1 (C' * g (x w, y w)) ∂P + P (y ⁻¹' {v}) * d') :=
        ENNReal.tsum_le_tsum cell
    _ = ∫⁻ w, min 1 (C' * g (x w, y w)) ∂P + d' := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, whole, one_mul, parts]
    _ ≤ C * ∫⁻ a, min 1 (C' * g a) ∂(P.map x).prod (P.map y) + d + d' := by
        gcongr
        exact h.lintegral_le hx hy (f := fun a => min 1 (C' * g a))
          (measurable_const.min (hg.const_mul C')) fun _ => min_le_left _ _
    _ ≤ C * (C' * ∫⁻ a, g a ∂(P.map x).prod (P.map y)) + d + d' := by
        rw [← lintegral_const_mul C' hg]
        gcongr
        exact min_le_right _ _
    _ = _ := by rw [mean]; ring

/-- **A whole interaction.** Each round is bounded given every history that can
occur. Factors multiply and errors add. -/
theorem MaxInfo.view {Q : Type*} [MeasurableSpace Q] [IsProbabilityMeasure P]
    (G : ResearchGame Ω Q Y) (A : Analyst Q Y) (hx : Measurable x) (c e : ℕ → ℝ≥0∞) (n : ℕ)
    (first : MaxInfo P x (fun w => (G 0).val (w, Fin.elim0)) (c 0) (e 0))
    (next : ∀ i < n, ∀ v, P (G.view A i ⁻¹' {v}) ≠ 0 → MaxInfo P[|G.view A i ⁻¹' {v}] x
      (fun w => (G (i+1)).val (w, ResearchGame.choices A v)) (c (i+1)) (e (i+1))) :
    MaxInfo P x (G.view A n) (∏ i ∈ Finset.range (n+1), c i) (∑ i ∈ Finset.range (n+1), e i) := by
  have step {S T : Type _} [MeasurableSpace S] [MeasurableSpace T] {s : Ω → S} {a b : ℝ≥0∞}
      (h : MaxInfo P x s a b) (hs : Measurable s) {f : S → T} (hf : Measurable f) :
      MaxInfo P x (fun w => f (s w)) a b :=
    h.process hx hs (u := fun _ => ()) measurable_const (indepFun_const_right _ _)
      (hf.comp measurable_fst)
  have input (v : Fin 0 → Q) : Measurable fun w => (G 0).val (w, v) :=
    (G 0).property.comp (measurable_id.prodMk measurable_const)
  induction n with
  | zero =>
    rw [show G.view A 0 = fun w _ => (G 0).val (w, Fin.elim0) from rfl]
    simpa using step first (input _) (f := fun a (_ : Fin 1) => a)
      (measurable_pi_lambda _ fun _ => measurable_id)
  | succ n ih =>
    have old := ih fun i hi => next i (hi.trans n.lt_succ_self)
    have hv := G.view_measurable A n
    have hs : Measurable fun w => (G (n+1)).val (w, ResearchGame.choices A (G.view A n w)) :=
      (G (n+1)).property.comp (measurable_id.prodMk ((ResearchGame.choices_measurable A n).comp hv))
    have both := old.pair hx hv hs fun v h0 => (next n n.lt_succ_self v h0).congr
      (ae_cond_of_forall_mem (hv (measurableSet_singleton v)) fun w hw =>
        congrArg (fun a => (G (n+1)).val (w, ResearchGame.choices A a)) (Eq.symm hw))
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    exact step both (hv.prodMk hs) (f := fun p => (Fin.snoc p.1 p.2 : Fin (n+2) → Y))
      (measurable_of_countable _)

end Countable

end Lakatos.Leakage
