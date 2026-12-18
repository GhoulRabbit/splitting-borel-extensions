import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Set.Finite.Range

/-! Tail tests used in the sharp upper and lower bounds. -/
open Set Filter
namespace TailSplit

/-- R a means eventual passage of row a.  C a b is the eventual separator
at the later level m a b.  Earlier rows follow by monotonicity. -/
theorem two_level (R : ℕ → Prop) (C : ℕ → ℕ → Prop) (m : ℕ → ℕ → ℕ)
    (init : R 0) (down : ∀ a b, a ≤ b → R b → R a)
    (inside : ∀ a b, a < b → R (m a b) → C a b)
    (step : ∀ a b, a < b → R a → C a b → R b) (a : ℕ) :
    (∀ n, R n) ↔ ((a = 0 ∨ C 0 a) ∧ ∀ b, a < b → C a b) := by
  constructor
  · intro ok
    refine ⟨?_,fun b h => inside a b h (ok _)⟩
    rcases Nat.eq_zero_or_pos a with e|p
    · exact Or.inl e
    · exact Or.inr (inside 0 a p (ok _))
  · rintro ⟨first,rest⟩ b
    have base : R a := by
      rcases Nat.eq_zero_or_pos a with e|p
      · exact e ▸ init
      · exact step 0 a p init (first.resolve_left p.ne')
    rcases le_or_gt b a with h|h
    · exact down b a h base
    · exact step a b h base (rest b h)

/-- Simultaneous lower bounds. good k i means the i-th coordinate passes
row k. used i l assigns that coordinate to test l. Success permits a finite
exceptional set depending on the test and the row. No uniform bound is used. -/
theorem channels_iff (good used : ℕ → ℕ → Prop) (pass : ℕ → Prop)
    (cover : ∀ k i, ¬ good k i → ∃ l, used i l)
    (protect : ∀ l k i, k ≤ l → used i l → good k i)
    (yes : ∀ l, pass l → ∀ k, {i | used i l ∧ ¬good k i}.Finite)
    (no : ∀ l, ¬pass l → ∃ k, {i | used i l ∧ ¬good k i}.Infinite) :
    (∀ k, ∀ᶠ i in cofinite, good k i) ↔ ∀ l, pass l := by
  constructor
  · intro rows l
    by_contra hn
    obtain ⟨k,inf⟩ := no l hn
    exact inf ((eventually_cofinite.mp (rows k)).subset (fun _ h => h.2))
  · intro tests k
    rw [eventually_cofinite]
    have hf := (finite_lt_nat k).biUnion (fun l _ => yes l (tests l) k)
    refine hf.subset ?_
    intro i hi
    obtain ⟨l,hu⟩ := cover k i hi
    have hl : l < k := lt_of_not_ge (fun h => hi (protect l k i h hu))
    exact mem_iUnion₂.mpr ⟨l,hl,hu,hi⟩

/-- The liminf step. Pieces within each row are disjoint, and a point
belongs to either every row or only finitely many rows. -/
theorem disjoint_pieces (piece : ℕ → ℕ → Prop) (row : ℕ → Prop)
    (union : ∀ n, row n ↔ ∃ i, piece n i)
    (disjoint : ∀ n i j, piece n i → piece n j → i = j)
    (decr : ∀ m n, m ≤ n → row n → row m) :
    {p : ℕ × ℕ | piece p.1 p.2}.Finite ↔ ¬ ∀ n, row n := by
  classical
  constructor
  · intro hf hr
    have h : (univ : Set ℕ).Finite := by
      refine (hf.image Prod.fst).subset ?_
      intro n _
      obtain ⟨i,hi⟩ := (union n).mp (hr n)
      exact ⟨(n,i),hi,rfl⟩
    exact infinite_univ h
  · intro hn
    obtain ⟨N,hN⟩ := not_forall.mp hn
    let P := {p : ℕ × ℕ | piece p.1 p.2}
    have inj : InjOn Prod.fst P := by
      rintro ⟨n,i⟩ hi ⟨m,j⟩ hj he
      change n = m at he
      subst m
      exact Prod.ext rfl (disjoint n i j hi hj)
    refine Finite.of_finite_image ((finite_lt_nat N).subset ?_) inj
    rintro n ⟨⟨m,i⟩,hi,rfl⟩
    exact lt_of_not_ge (fun e => hN (decr N m e ((union m).mpr ⟨i,hi⟩)))

end TailSplit
