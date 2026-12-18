import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.NormNum

/-! Closure bound on the projected dense subspace implies the kernel inclusion
used in excluding the fourth-level difference class. -/
open Set Metric
namespace TailSplit
variable {W X Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem closure_of_ball (D : Set W) (hd : Dense D) (ε : ℝ) (u : W →L[ℝ] X)
    {w : W} (hw : w ∈ ball (0 : W) ε) :
    u w ∈ closure (u '' (D ∩ ball (0 : W) ε)) := by
  apply image_closure_subset_closure_image u.continuous
  refine ⟨w, ?_, rfl⟩
  rw [_root_.mem_closure_iff]
  intro U ho hwu
  obtain ⟨z,⟨hzu,hzb⟩,hzd⟩ := hd.inter_open_nonempty (U ∩ ball 0 ε)
      (ho.inter isOpen_ball) ⟨w,hwu,hw⟩
  exact ⟨z,hzu,hzd,hzb⟩

theorem kernel_inclusion (D : Set W) (hd : Dense D) (ε : ℝ) (hε : 0 < ε)
    (u : W →L[ℝ] X) (v : W →L[ℝ] Y)
    (h : ∀ w ∈ D, u w ∈ closure (u '' (D ∩ ball (0 : W) ε)) → ‖v w‖ ≤ 1)
    (z : W) (hz : u z = 0) : v z = 0 := by
  have hb : ∀ x : W, u x = 0 → ‖v x‖ ≤ 1 := by
    intro x hx
    by_contra! hgt
    let U := {w : W | 1 < ‖v w‖}
    have ho : IsOpen U := isOpen_lt continuous_const v.continuous.norm
    obtain ⟨w,⟨hw,hw'⟩,hdw⟩ := hd.inter_open_nonempty (U ∩ ball x ε)
      (ho.inter isOpen_ball) ⟨x,hgt,mem_ball_self hε⟩
    have hn : w - x ∈ ball (0 : W) ε := by
      simpa [mem_ball, dist_zero_right, ← dist_eq_norm] using hw'
    have hcl := closure_of_ball D hd ε u hn
    rw [map_sub,hx,sub_zero] at hcl
    exact (not_lt.mpr (h w hdw hcl)) hw
  by_contra hne
  have hp : 0 < ‖v z‖ := norm_pos_iff.mpr hne
  have hle := hb ((2 / ‖v z‖ : ℝ) • z) (by rw [map_smul, hz, smul_zero])
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos two_pos hp),
    div_mul_cancel₀ 2 hp.ne'] at hle
  norm_num at hle

end TailSplit
