import Lakatos.Mechanisms.ForecastComparison
import Lakatos.Mechanisms.CatoniMean
import Lakatos.Mechanisms.PairedComparison
import LakatosExamples.Encoding
import LakatosRuntime
import Mathlib.Data.Rat.Floor
import Lakatos.Mechanisms.BernoulliTesting
import Lakatos.Mechanisms.SequentialMean
import LakatosExamples.Fixtures
import Lakatos.Mechanisms.AlphaSpending

/- Exact rational examples for the same host as the holdout. The byte source
models fresh independent observations. It is an assumption of these demos. -/
namespace LakatosExamples
open Lakatos LakatosRuntime Lean

scoped instance : ToJson Fraction := ⟨fun x => toJson x.val⟩

scoped instance : FromJson Fraction where
  fromJson? j := do
    let x ← fromJson? (α := ℚ) j
    if h : 0 ≤ x ∧ x ≤ 1 then return ⟨x, h⟩ else throw "Expected a share in [0,1]"

scoped instance : ToJson Mechanisms.CatoniMean.Tuning := ⟨fun l => toJson l.val⟩

scoped instance : FromJson Mechanisms.CatoniMean.Tuning where
  fromJson? j := do
    let x ← fromJson? (α := ℚ) j
    if h : 0 ≤ x then return ⟨x, h⟩ else throw "Expected a nonnegative tuning parameter"

private def toss : IO Bool := do
  let bytes ← IO.getRandomBytes 1
  return bytes[0]! < 128

/-- Scale a uniform byte to the closed unit interval. -/
def scaled (x : Fin 256) : Fraction :=
  ⟨x.val / 255, by
    have h : x.val ≤ 255 := Nat.le_of_lt_succ x.isLt
    exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast h)⟩⟩

private def draw : IO Fraction := do
  let bytes ← IO.getRandomBytes 1
  let x := bytes[0]!
  return scaled ⟨x.toNat, x.toNat_lt⟩

def bernoulli (path : System.FilePath) : Env Unit Fraction Bool ℚ where
  path := path
  bundle := "fair-bits/v1"
  initial := ()
  rule := Mechanisms.BernoulliTesting.rule (1/2)
  input _ := toss

def meanTest (path : System.FilePath) : Env Unit Fraction Fraction ℚ where
  path := path
  bundle := "byte-mean/v1"
  initial := ()
  rule := Mechanisms.SequentialMean.rule (1/2)
  input _ := draw

/-- Compare two probability forecasts on the same bit by squared error. -/
def paired (path : System.FilePath) : Env Unit ((Fraction × Fraction) × Fraction) Bool ℚ where
  path := path
  bundle := "paired-brier/v1"
  initial := ()
  rule := Mechanisms.PairedComparison.rule
    brier (measurable_of_countable _)
  input _ := toss

/-- Report the running mean and the time-uniform interval, using the same loss
as the original paired test. The coefficient 5 costs at most 3%. -/
def forecast (path : System.FilePath) :
    Env Unit (Fraction × Fraction) Bool Mechanisms.ForecastComparison.Report where
  path := path
  bundle := "forecast-brier-k5/v1"
  initial := ()
  rule := Mechanisms.ForecastComparison.rule 5 brier (measurable_of_countable _)
  input _ := toss

/-- A fair sign around 3 illustrates a known variance bound of 1.
The theorem also covers unbounded observations under its moment conditions. -/
def catoni (path : System.FilePath) :
    Env Unit Mechanisms.CatoniMean.Question ℚ (Bool × Bool) where
  path := path
  bundle := "catoni-mean-v1-alpha2/v1"
  initial := ()
  rule := Mechanisms.CatoniMean.rule (1/50) 1
  input _ := do return if ← toss then 4 else 2

/-- One-sided exact tail probabilities for a uniform byte. At x = i/255
the lower tail has i+1 outcomes and the upper tail has 256-i outcomes. -/
def byteTail (upper : Bool) (x : Fraction) : Fraction :=
  ⟨(1 + 255 * (if upper then 1 - x.val else x.val)) / 256, by
    have := x.property
    split <;> constructor <;> linarith⟩

/-- For either tail, at most a fraction t of the 256 possible bytes have
p-value at most t. This checks the calculation used by the executable demo. -/
theorem byteTail_valid (upper : Bool) (t : Fraction) :
    ((Finset.univ.filter fun i : Fin 256 => byteTail upper (scaled i) ≤ t).card : ℚ) / 256 ≤
      t.val := by
  let rank := fun i : Fin 256 => if upper then 255 - i.val else i.val
  rw [div_le_iff₀ (by norm_num)]
  refine le_trans ?_ (Nat.floor_le (show 0 ≤ t.val * 256 from
    mul_nonneg t.property.1 (by norm_num)))
  norm_cast
  rw [← Finset.card_range ⌊t.val * 256⌋₊]
  refine Finset.card_le_card_of_injOn rank ?_ ?_
  · intro i hi
    have h : (byteTail upper (scaled i)).val ≤ t.val := (Finset.mem_filter.mp hi).2
    apply Finset.mem_range.mpr
    apply Nat.le_floor
    simp only [byteTail, scaled] at h
    have hle : i.val ≤ 255 := Nat.le_of_lt_succ i.isLt
    cases upper <;> simp [rank, Nat.cast_sub hle] at h ⊢ <;> linarith
  · intro i _ j _ eq
    cases upper <;> simp [rank] at eq <;> omega

def alpha (path : System.FilePath) : Env Unit (Bool × Fraction) Fraction (ℚ × Bool) where
  path := path
  bundle := "byte-tails/v1"
  initial := ()
  rule := Mechanisms.AlphaSpending.rule (1/20) byteTail (measurable_of_countable _)
  input _ := draw

end LakatosExamples
