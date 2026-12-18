import TailSplit.Diagonal
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.Abel

/-! The splitting test as a theorem on measurable primitives. The tower and
the interpolation properties of the rational coordinates are hypotheses. -/
namespace TailSplit

variable {P E : Type} {V B : ℕ → Type} [AddCommGroup P] [MeasurableSpace P]
  [AddCommGroup E] [MeasurableSpace E] [∀ n, AddCommGroup (V n)]
  [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSub₂ (V n)]

def defect {A : Type} [AddCommGroup A] (f : P → A) (x y : P) := f x + f y - f (x+y)

omit [MeasurableSpace P] in
/-- Equal defects imply that the difference is additive. -/
theorem diff_additive {A : Type} [AddCommGroup A] (f g : P → A)
    (same : ∀ x y, defect f x y = defect g x y) (x y : P) :
    f (x+y) - g (x+y) = (f x - g x) + (f y - g y) := by
  have hd := same x y
  unfold defect at hd
  rw [show f (x+y) = f x + f y - (g x + g y - g (x+y)) by rw [← hd]; abel]
  abel

/-- Suppose Borel additive corrections vanish on late blocks, any finite
stretch of blocks admits interpolation by such a correction, and values
on the blocks determine Borel additive maps. Under the stated inverse
limit hypotheses, a measurable primitive exists exactly when each row
individually passes on sufficiently late blocks. -/
theorem splitting_criterion
    (π : ∀ n, E →+ V n) (r : ∀ n m, n ≤ m → V m →+ V n)
    (pm : ∀ n, Measurable (π n)) (rm : ∀ n m h, Measurable (r n m h))
    (bond : ∀ n m h e, r n m h (π m e) = π n e)
    (lim : ∀ v : ∀ n, V n, (∀ n m h, r n m h (v m) = v n) → ∃ e, ∀ n, π n e = v n)
    (sep : ∀ e e', (∀ n, π n e = π n e') → e = e')
    (meas : ∀ f : P → E, (∀ n, Measurable (fun x => π n (f x))) → Measurable f)
    (b : ∀ i, B i → P)
    (tail : ∀ n (g : P → V n), Measurable g → (∀ x y, g (x+y) = g x + g y) →
        ∃ k, ∀ i ≥ k, ∀ u, g (b i u) = 0)
    (unique : ∀ n (g : P → V n), Measurable g → (∀ x y, g (x+y) = g x + g y) →
        (∀ i u, g (b i u) = 0) → ∀ x, g x = 0)
    (extend : ∀ n (v : ∀ i, B i → V n), (∃ k, ∀ i ≥ k, ∀ u, v i u = 0) →
        ∃ g : P → V n, Measurable g ∧ (∀ x y, g (x+y) = g x + g y) ∧
          ∀ i u, g (b i u) = v i u)
    (c : P → P → E) (θ : ∀ n, P → V n) (hm : ∀ n, Measurable (θ n))
    (base : ∀ x, θ 0 x = 0)
    (hd : ∀ n x y, defect (θ n) x y = π n (c x y)) :
    (∃ f : P → E, Measurable f ∧ ∀ x y, defect f x y = c x y) ↔
    (∀ n, ∃ k, ∀ i ≥ k, ∀ u, ∃ e, π n e = θ n (b i u)) := by
  classical
  have cmp (n : ℕ) (g : P → V n) (gm : Measurable g)
      (gd : ∀ x y, defect g x y = π n (c x y)) :
      ∃ k, ∀ i ≥ k, ∀ u, g (b i u) = θ n (b i u) := by
    obtain ⟨k,hk⟩ := tail n (fun x => g x - θ n x) (gm.sub (hm n))
      (diff_additive _ _ (fun x y => (gd x y).trans (hd n x y).symm))
    exact ⟨k,fun i hi u => sub_eq_zero.mp (hk i hi u)⟩
  constructor
  · rintro ⟨f,mf,df⟩ n
    obtain ⟨k,hk⟩ := cmp n (fun x => π n (f x)) ((pm n).comp mf) (by
      intro x y
      rw [← df x y]
      simp [defect])
    exact ⟨k,fun i hi u => ⟨f (b i u),hk i hi u⟩⟩
  · intro rows
    have proj (g : ∀ n, P → V n) (gd : ∀ n x y, defect (g n) x y = π n (c x y))
        (n m : ℕ) (h : n ≤ m) (x y : P) :
        defect (fun t => r n m h (g m t)) x y = π n (c x y) := by
      rw [← bond n m h, ← gd m x y]
      simp [defect]
    have compat := fun m n h => cmp n (fun t => r n m h (θ m t))
      ((rm n m h).comp (hm m)) (proj θ hd n m h)
    obtain ⟨e,he⟩ := (glue_iff (fun n => ⇑(π n)) (fun n m h => ⇑(r n m h)) bond
      (fun n i u => θ n (b i u)) (fun i => ⟨fun _ => 0,fun u => by simp only [map_zero,base]⟩)
      compat).mp rows
    have lifts (n : ℕ) := extend n (fun i u => θ n (b i u) - π n (e i u)) (by
      obtain ⟨k,hk⟩ := he n
      exact ⟨k,fun i hi u => sub_eq_zero.mpr (hk i hi u).symm⟩)
    choose g mg ag bg using lifts
    let f := fun n x => θ n x - g n x
    have mf (n : ℕ) : Measurable (f n) := (hm n).sub (mg n)
    have df (n : ℕ) (x y : P) : defect (f n) x y = π n (c x y) := by
      rw [← hd n x y]
      simp only [defect,f,ag]
      abel
    have bf (n i : ℕ) (u : B i) : f n (b i u) = π n (e i u) := by
      simp [f,bg]
    have ok (n m : ℕ) (h : n ≤ m) (x : P) : r n m h (f m x) = f n x := by
      apply sub_eq_zero.mp
      refine unique n (fun t => r n m h (f m t) - f n t)
        (((rm n m h).comp (mf m)).sub (mf n))
        (diff_additive (fun t => r n m h (f m t)) (f n)
           (fun t u => (proj f df n m h t u).trans (df n t u).symm)) ?_ x
      intro i u
      simp only [bf,bond,sub_self]
    choose F eq using fun x => lim (fun n => f n x) (fun n m h => ok n m h x)
    refine ⟨F,meas F (fun n => ?_),fun x y => sep _ _ (fun n => ?_)⟩
    · simp only [eq]
      exact mf n
    · simp only [defect,map_sub,map_add,eq]
      exact df n x y

end TailSplit
