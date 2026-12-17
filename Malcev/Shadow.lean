module
public import Malcev.Sides

/-! # Controlling a remainder at the limiting degree -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

variable {R S : Type} [Ring R] [Ring S] [Scale R] [Scale S]
variable {x y r s : R}

/-- In the top degree of `x`, there are only two allowed components. -/
def Shadow (x r : R) : Prop := ht r < ht x ∨ Near x r

namespace Shadow

theorem bound [CharP R 2] (h : Shadow x r) : ht r ≤ ht x :=
  h.elim le_of_lt (fun a => a.eq.ge)

theorem pos (h : Shadow x r) : 0 < ht x := h.elim Nat.zero_lt_of_lt Near.pos

theorem turn (m : Mirror R S) {u v : S} (h : Shadow u v) : Shadow (m.f u) (m.f v) :=
  h.imp (fun a => by simpa using a) m.near

theorem mul [CharP R 2] (h : Shadow x r) (g : Shadow y s) : Shadow (x*y) (r*s) := by
  have hx := h.pos
  have hy := g.pos
  have ex := h.bound
  have ey := g.bound
  have := ht_mul_eq hx hy
  have := ht_mul r s
  rcases h with h|h
  · exact .inl (by omega)
  rcases g with g|g
  · exact .inl (by omega)
  exact .inr (h.mul g)

variable [CharP R 2]

theorem scalar (h : 0 < ht x) (a : Scalar r) : Shadow x r := by
  rcases a with rfl | rfl
  · exact .inl (by simpa)
  by_cases k : ht x = 1
  · exact .inr (by rw [ht_one_eq k]; exact Near.refl (by simp))
  · exact .inl (by rw [ht_one]; omega)

theorem add (h : Shadow x r) (g : Shadow x s) : Shadow x (r+s) := by
  rcases h with h|h <;> rcases g with g|g
  · exact .inl (ht_add_lt h g)
  · right
    rw [Near, add_left_comm]
    exact ht_add_lt h g
  · right
    rw [Near, ← add_assoc]
    exact ht_add_lt h g
  · left
    have t := ht_add_lt (show ht (x+r) < ht x from h) (show ht (x+s) < ht x from g)
    rwa [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add] at t

theorem sum {K : Type} {c : K → R} {t : Finset K} (hp : 0 < ht x)
    (hc : ∀ k ∈ t, Shadow x (c k)) : Shadow x (∑ k ∈ t, c k) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact scalar hp scalar_zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hc i (by simp)).add (ih (fun k hk => hc k (by simp [hk])))

theorem span {K : Type} {f : K → R} (hp : 0 < ht x)
    (e : ∀ k, Shadow x (f k)) (g : Span f r) : Shadow x r := by
  induction g with
  | sc h => exact scalar hp h
  | gen k => exact e k
  | add _ _ ih ih' => exact ih.add ih'

theorem divide [Slide R] (hb : 0 < ht x) (ha : 0 < ht y)
    (h : Shadow (x*y) (r*y+x*s)) : ∃ z, ht (r+x*z) < ht x := by
  have := ht_mul_eq hb ha
  rcases h with h|h
  · obtain ⟨z, hz, _⟩ := joint_division (p := r) (q := s) hb ha (by omega)
    exact ⟨z, hz⟩
  have h' : ht (r*y+x*(s+y)) < ht (x*y) := by
    rw [mul_add, ← add_assoc, add_comm]
    exact h
  obtain ⟨z, hz, _⟩ := joint_division (p := r) (q := s+y) hb ha (by omega)
  exact ⟨z, hz⟩

end Shadow

namespace Stage

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {m : Mirror R S} {X : Side R I J} {Y : Side S J I} {d : ℕ} {i : I} {j k : J}
  [CharP R 2] [Slide R]

theorem piece (a : Stage m X Y d) (h : X.tight d i j) :
    ∃ z, Near (X.x i) (X.b i j * z) ∧ Near (m.f (Y.x j)) (z*m.f (Y.b j i)) :=
  (a.tied h).split (X.low i j).le

theorem same (a : Stage m X Y d) (h : X.tight d i j) (g : X.tight d i k) :
    Near (X.b i j) (X.b i k) := by
  obtain ⟨_, hx, _⟩ := a.piece h
  obtain ⟨_, hy, _⟩ := a.piece g
  exact ((hx.symm.trans hy).same_cut (h.size.trans g.size.symm)).1

theorem shadow (a : Stage m X Y d) (h : X.tight d i j) (k : J) :
    Shadow (X.b i j) (X.b i k) := by
  by_cases e : ht (X.b i k) < ht (X.b i j)
  · exact .inl e
  exact .inr (a.same h (a.left.at_top ⟨j, h⟩ (h.size.symm.le.trans (le_of_not_gt e))))

variable [CharP S 2] [Slide S]

omit [Slide R] in
theorem col_shadow (a : Stage m X Y d) (h : X.tight d i j) (l : I) :
    Shadow (Y.b j i) (Y.b j l) := by
  by_cases h' : Y.cut d j
  · exact a.symm.shadow (a.both h h') l
  have he := (a.single h h').1
  have e := (a.across h).2
  rw [he, ht_one] at e
  rw [he]
  exact Shadow.scalar (by simp) (Scale.small ((a.right.bound j l).trans e.ge))

theorem factor (a : Stage m X Y d) (h : X.tight d i j) :
    ∃ z, ht (X.x i + X.b i j*z) < ht (X.b i j) := by
  have hp := Nat.zero_lt_of_lt h.1
  have hq : 0 < ht (Y.b j i) := (Y.cap_pos d j).trans_eq (a.across h).2.symm
  have hq' : 0 < ht (m.f (Y.b j i)) := by rwa [m.height]
  apply Shadow.divide (s := m.f (Y.x j)) hp hq'
  have c := a.link.cell i j
  have ht' := ht_mul_pos hp hq'
  rw [← CharTwo.add_cancel_right (X.x i * m.f (Y.b j i) + _)
    ((X.u * m.turn Y.b) i j + (X.b * m.turn Y.u) i j)]
  refine (Shadow.scalar ht' c).add (Shadow.add ?_ ?_)
  · rw [Matrix.mul_apply]
    exact Shadow.sum ht' fun l _ =>
      (Shadow.span hp (a.shadow h) (X.row i l)).mul ((a.col_shadow h l).turn m)
  · rw [Matrix.mul_apply]
    exact Shadow.sum ht' fun l _ =>
      (a.shadow h l).mul ((Shadow.span hq (a.col_shadow h) (Y.row j l)).turn m)

end Stage
end Malcev
