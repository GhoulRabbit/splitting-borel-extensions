import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The actual convergent series for a bounded symmetric defect on any
abelian group, with arbitrary real Banach codomain. -/
open Filter Topology
namespace TailSplit

variable {P V : Type} [AddCommGroup P] [NormedAddCommGroup V]
variable (d : P → P → V)
    (symm : ∀ x y, d x y = d y x)
    (coc : ∀ x y z, d x y + d (x+y) z = d y z + d x (y+z))

include symm coc in
theorem double_identity (x y : P) :
    d x x + d y y - d (x+y) (x+y) = d x y + d x y - d (x+x) (y+y) := by
  have h₁ := coc (x+y) x y
  rw [show x + y + x = x + x + y by abel] at h₁
  have h₂ := coc y x x
  rw [symm y x, add_comm y x, symm y (x+x)] at h₂
  have h₃ := coc (x+x) y y
  have step : ∀ a b c e : V, a+b=c+e → b=c+e-a :=
    fun a b c e h => by rw [← h]; abel
  rw [show d (x+y) (x+y) = _ from step _ _ _ _ h₁.symm,
    show d (x+y) x = _ from step _ _ _ _ h₂,
    show d (x+x+y) y = _ from step _ _ _ _ h₃]
  abel

variable [NormedSpace ℝ V]
noncomputable def term (x : P) (j : ℕ) : V :=
  (1/2 : ℝ)^(j+1) • d ((2^j : ℕ) • x) ((2^j : ℕ) • x)

include symm coc in
theorem step_difference (x y : P) (j : ℕ) :
    term d x j + term d y j - term d (x+y) j =
      (1/2 : ℝ)^j • d ((2^j : ℕ) • x) ((2^j : ℕ) • y) -
      (1/2 : ℝ)^(j+1) • d ((2^(j+1) : ℕ) • x) ((2^(j+1) : ℕ) • y) := by
  unfold term
  rw [smul_add, ← smul_add, ← smul_sub, double_identity d symm coc,
    pow_succ' (2 : ℕ) j, mul_smul, mul_smul, two_smul ℕ, two_smul ℕ, pow_succ]
  module

include symm coc in
theorem finite_telescope (x y : P) (k : ℕ) :
    (∑ j ∈ Finset.range k, (term d x j + term d y j - term d (x+y) j)) =
      d x y - (1/2 : ℝ)^k • d ((2^k : ℕ) • x) ((2^k : ℕ) • y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, step_difference d symm coc]
    abel

variable [CompleteSpace V] {M : ℝ} (bound : ∀ x y, ‖d x y‖ ≤ M)

include bound in
theorem term_summable (x : P) : Summable (term d x) := by
  have hg := summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded _ (hg.mul_right ((1/2 : ℝ)*M)) ?_
  intro i
  change ‖term d x i‖ ≤ (1/2 : ℝ)^i * ((1/2 : ℝ)*M)
  rw [term, norm_smul, Real.norm_eq_abs, abs_of_nonneg
    (by positivity : 0 ≤ (1/2 : ℝ)^(i+1)), ← mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (bound _ _) (pow_nonneg (by norm_num) _)

include bound symm coc in
theorem dyadic_primitive :
    ∃ f : P → V, ∀ x y, f x + f y - f (x+y) = d x y := by
  refine ⟨fun x => ∑' i, term d x i, fun x y => ?_⟩
  have series := ((term_summable d bound x).hasSum.add
    (term_summable d bound y).hasSum).sub (term_summable d bound (x+y)).hasSum
  have hl := series.tendsto_sum_nat
  simp_rw [finite_telescope d symm coc x y] at hl
  have hr : Tendsto
      (fun i : ℕ => (1/2 : ℝ)^i • d ((2^i : ℕ) • x) ((2^i : ℕ) • y)) atTop (𝓝 0) := by
    have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
        (by norm_num) (by norm_num)
    have hz := hg.mul_const M
    rw [zero_mul] at hz
    refine squeeze_zero_norm (fun i => ?_) hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ)^i)]
    exact mul_le_mul_of_nonneg_left (bound _ _) (by positivity)
  have hd := tendsto_const_nhds (x := d x y) (f := atTop) |>.sub hr
  rw [sub_zero] at hd
  exact tendsto_nhds_unique hl hd

end TailSplit
