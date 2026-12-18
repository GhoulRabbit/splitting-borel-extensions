import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Choose

/-! Diagonal gluing for arbitrary block sizes. No finiteness hypothesis on
a block and no uniform bound on the exceptional blocks across rows. -/
namespace TailSplit

/-- Simultaneously pass finitely many eventual tests. -/
theorem eventually_prefix (P : ℕ → ℕ → Prop)
    (h : ∀ n, ∃ k, ∀ i ≥ k, P n i) (m : ℕ) :
    ∃ k, ∀ i ≥ k, ∀ n ≤ m, P n i := by
  induction m with
  | zero =>
    obtain ⟨k,hk⟩ := h 0
    exact ⟨k,fun i hi n hn => by
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      exact hn0 ▸ hk i hi⟩
  | succ m ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := h (m+1)
    refine ⟨max k l,fun i hi n hn => ?_⟩
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · exact hl i (le_trans (le_max_right _ _) hi)
    · exact hk i (le_trans (le_max_left _ _) hi) n (Nat.le_of_lt_succ hlt)

/-- The largest successful height below the block number tends to infinity. -/
theorem cofinal_choice (P : ℕ → ℕ → Prop) (h0 : ∀ i, P 0 i)
    (h : ∀ n, ∃ k, ∀ i ≥ k, P n i) :
    ∃ f : ℕ → ℕ, (∀ i, f i ≤ i) ∧ (∀ i, P (f i) i) ∧
      ∀ n, ∃ k, ∀ i ≥ k, n ≤ f i := by
  classical
  refine ⟨fun i => Nat.findGreatest (fun n => P n i) i,
    fun i => Nat.findGreatest_le i,
    fun i => Nat.findGreatest_spec (P := fun n => P n i) (Nat.zero_le i) (h0 i), ?_⟩
  intro n
  obtain ⟨k,hk⟩ := h n
  exact ⟨max n k,fun i hi => Nat.le_findGreatest (P := fun m => P m i) (le_trans (le_max_left _ _) hi)
    (hk i (le_trans (le_max_right _ _) hi))⟩

variable {E : Type} {V B : ℕ → Type}

/-- Rowwise eventual liftability is equivalent to a single lift per basis
element working in the tail of every row, provided the rows are eventually
coherent. The maps 'r' need only commute with the projections on E. -/
theorem glue_iff (π : ∀ n, E → V n) (r : ∀ n m, n ≤ m → V m → V n)
    (bond : ∀ n m (h : n ≤ m) e, r n m h (π m e) = π n e)
    (θ : ∀ n i, B i → V n)
    (zero : ∀ i, ∃ e : B i → E, ∀ b, π 0 (e b) = θ 0 i b)
    (compat : ∀ m n (h : n ≤ m), ∃ k, ∀ i ≥ k, ∀ b,
        r n m h (θ m i b) = θ n i b) :
    (∀ n, ∃ k, ∀ i ≥ k, ∀ b, ∃ e, π n e = θ n i b) ↔
    (∃ e : ∀ i, B i → E, ∀ n, ∃ k, ∀ i ≥ k, ∀ b, π n (e i b) = θ n i b) := by
  classical
  constructor
  · intro rows
    let P := fun m i => ∃ e : B i → E, ∀ n ≤ m, ∀ b, π n (e b) = θ n i b
    have h0 : ∀ i, P 0 i := by
      intro i
      obtain ⟨e,he⟩ := zero i
      refine ⟨e,fun n hn => ?_⟩
      obtain rfl := Nat.eq_zero_of_le_zero hn
      exact he
    have h : ∀ m, ∃ k, ∀ i ≥ k, P m i := by
      intro m
      let Q := fun n i => ∀ hn : n ≤ m, ∀ b, r n m hn (θ m i b) = θ n i b
      have hQ : ∀ n, ∃ k, ∀ i ≥ k, Q n i := by
        intro n
        by_cases hnm : n ≤ m
        · obtain ⟨k,hk⟩ := compat m n hnm
          exact ⟨k,fun i hi _ => hk i hi⟩
        · exact ⟨0,fun _ _ hn => (hnm hn).elim⟩
      obtain ⟨k,hk⟩ := eventually_prefix Q hQ m
      obtain ⟨l,hl⟩ := rows m
      refine ⟨max k l,fun i hi => ?_⟩
      choose e he using hl i (le_trans (le_max_right _ _) hi)
      refine ⟨e,fun n hn b => ?_⟩
      rw [← bond n m hn, he]
      exact hk i (le_trans (le_max_left _ _) hi) n hn hn b
    obtain ⟨f,_,hf,cof⟩ := cofinal_choice P h0 h
    change ∀ i, ∃ e : B i → E, ∀ n ≤ f i, ∀ b, π n (e b) = θ n i b at hf
    choose e he using hf
    refine ⟨e,fun n => ?_⟩
    obtain ⟨k,hk⟩ := cof n
    exact ⟨k,fun i hi => he i n (hk i hi)⟩
  · rintro ⟨e,he⟩ n
    obtain ⟨k,hk⟩ := he n
    exact ⟨k,fun i hi b => ⟨e i b,hk i hi b⟩⟩

end TailSplit
