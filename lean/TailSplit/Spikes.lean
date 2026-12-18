import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.Cofinite

/-! The spike test for the transfinite Banach range example.
The placement map permits any order and arbitrary gaps. -/
open Set Filter Topology
namespace TailSplit

theorem spikes_zero_iff {h s : ℕ → ℝ} (hh : ∀ j, 0 < h j)
    (ht : Tendsto h atTop (𝓝 0))
    (p : ℕ × ℕ → ℕ) (hp : Function.Injective p)
    (bad : ℕ → Set ℕ)
    (read : ∀ j i, i ∈ bad j → s (p (j,i)) = h j)
    (only : ∀ k, s k ≠ 0 → ∃ j i, i ∈ bad j ∧ p (j,i) = k) :
    Tendsto s atTop (𝓝 0) ↔ ∀ j, (bad j).Finite := by
  rw [← Nat.cofinite_eq_atTop]
  constructor
  · intro hs j
    have hf := eventually_cofinite.mp ((Metric.tendsto_nhds.mp hs) (h j) (hh j))
    have hi : Function.Injective (fun i => p (j,i)) := by
      intro i l e
      exact (Prod.mk.inj (hp e)).2
    refine (hf.preimage hi.injOn).subset ?_
    intro i hi'
    change ¬dist (s (p (j,i))) 0 < h j
    rw [read _ _ hi',Real.dist_eq,sub_zero,abs_of_pos (hh j)]
    exact lt_irrefl _
  · intro hb
    refine Metric.tendsto_nhds.mpr (fun ε hε => eventually_cofinite.mpr ?_)
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp ht) ε hε)
    have hf := (finite_lt_nat N).biUnion (fun j _ =>
      (hb j).image (fun i => p (j,i)))
    refine hf.subset ?_
    intro k hk
    change ¬dist (s k) 0 < ε at hk
    obtain ⟨j,i,hb',rfl⟩ := only k (by intro he; rw [he,dist_self] at hk; exact hk hε)
    rw [read _ _ hb'] at hk
    have hj : j < N := lt_of_not_ge (fun e => hk (hN j e))
    exact mem_iUnion₂.mpr ⟨j,hj,i,hb',rfl⟩

theorem spikes_converge_iff {s : ℕ → ℝ}
    (unused : ∀ n, ∃ k ≥ n, s k = 0) :
    (∃ l, Tendsto s atTop (𝓝 l)) ↔ Tendsto s atTop (𝓝 0) := by
  constructor
  · rintro ⟨l,hl⟩
    have he : l = 0 := by
      by_contra hne
      have hd := dist_pos.mpr (Ne.symm hne)
      obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hl _ hd)
      obtain ⟨k,hk,e⟩ := unused N
      have hk' : dist (s k) l < dist 0 l := hN k hk
      rw [e] at hk'
      exact (lt_irrefl _) hk'
    exact he ▸ hl
  · exact fun hs => ⟨0,hs⟩

end TailSplit
