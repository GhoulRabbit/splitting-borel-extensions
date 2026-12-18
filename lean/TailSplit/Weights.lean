import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! Interpolation across discrete heights by a continuous cutoff.
The algebraic identity is independent of the sizes of the gaps. -/
namespace TailSplit
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def weight (s : ℕ → ℝ) (i : ℝ) (h : ℕ) : ℝ :=
  if h = 0 then 1 else min 1 (max 0 (i-s h))

theorem cutoff_zero (s : ℕ → ℝ) (i : ℝ) (h : ℕ)
    (pos : 0 < h) (late : i ≤ s h) : weight s i h = 0 := by
  simp [weight,pos.ne',max_eq_left (sub_nonpos.mpr late)]

theorem cutoff_one (s : ℕ → ℝ) (i : ℝ) (h : ℕ) (early : s h+1 ≤ i) :
    weight s i h = 1 := by
  have hle : (1:ℝ) ≤ max 0 (i-s h) := le_trans (by linarith : (1:ℝ) ≤ i-s h) (le_max_right _ _)
  simp [weight,min_eq_left hle]

theorem cutoff_support (s : ℕ → ℝ) (hs : Monotone s) (i : ℝ) {n h : ℕ}
    (early : s n+1 ≤ i) (lt : h < n) :
    weight s i h - weight s i (h+1) = 0 := by
  rw [cutoff_one s i h (le_trans (add_le_add_right (hs lt.le) _) early),
      cutoff_one s i (h+1) (le_trans (add_le_add_right (hs lt) _) early), sub_self]

theorem weighted_agreement (s : ℕ → ℝ) (hs : Monotone s) (i n : ℕ) (x : V) (v : ℕ → V)
    (npos : 0 < n) (nle : n ≤ i) (early : s n+1 ≤ (i:ℝ)) (late : (i:ℝ) ≤ s (i+1))
    (same : ∀ h, n ≤ h → h ≤ i → s h < (i:ℝ) → v h = x) :
    ∑ h ∈ Finset.Ico n (i+1), (weight s i h - weight s i (h+1)) • v h = x := by
  calc
    _ = ∑ h ∈ Finset.Ico n (i+1), (weight s i h - weight s i (h+1)) • x := by
      apply Finset.sum_congr rfl
      intro h hm
      obtain ⟨a,b⟩ := Finset.mem_Ico.mp hm
      by_cases active : s h < i
      · exact congrArg (fun y => (weight s i h - weight s i (h+1)) • y)
          (same h a (Nat.le_of_lt_succ b) active)
      · have na := le_of_not_gt active
        rw [cutoff_zero s i h (lt_of_lt_of_le npos a) na,
          cutoff_zero s i (h+1) (Nat.succ_pos _) (na.trans (hs (Nat.le_succ _))),
          sub_zero,zero_smul,zero_smul]
    _ = x := by
      have tel := Finset.sum_Ico_sub (fun k => -weight s i k) (Nat.le_succ_of_le nle)
      simp only [neg_sub_neg] at tel
      rw [← Finset.sum_smul, tel,
        cutoff_one s i n early, cutoff_zero s i (i+1) (Nat.succ_pos _) late,
        sub_zero,one_smul]

end TailSplit
