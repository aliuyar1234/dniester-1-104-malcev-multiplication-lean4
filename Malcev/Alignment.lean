module
public import Malcev.Expansion

/-! # Matching the leading terms at a cut -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open Matrix
open scoped Classical

variable {R S I J : Type} [Ring R] [Ring S] [Scale R] [Scale S] [CharP R 2] [CharP S 2]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {m : Mirror R S} {X : Side R I J} {Y : Side S J I} {d : ℕ}

namespace Stage

variable (a : Stage m X Y d) (p : Pivot X d) (q : Pivot Y d)
include a

omit [CharP S 2] in
theorem meet (i : X.Sel d) (j : J) (e : X.tight d i j) :
    Near (p.h i * m.f (Y.b j i)) (m.f (Y.x j)) := by
  have z := (p.top i).symm.mul (Near.refl ((ht_prod_inputs (a.tied e).pos).2))
  have u := z.trans (a.tied e)
  have w : Near (X.b i j * m.f (Y.x j)) (p.b i * m.f (Y.x j)) :=
    (p.lead i j e).symm.right (ht_prod_inputs u.symm.pos).2
  have g := u.trans w
  rw [mul_assoc] at g
  exact g.cancel_left

omit [CharP S 2] in
theorem meet_single (i : X.Sel d) (j : J) (e : X.tight d i j) (hj : ¬ Y.cut d j) :
    Near (p.h i) (m.f (Y.x j)) := by
  have := a.meet p i j e
  rwa [(a.single e hj).1, m.one, mul_one] at this

omit [CharP S 2] in
theorem meet_double (i : X.Sel d) (j : Y.Sel d) (e : X.tight d i j) :
    Near (p.h i) (m.f (q.h j)) := by
  have g := a.meet p i j e
  have u := m.near (q.top j)
  rw [m.mul] at u
  have v : Near (m.f (q.b j)) (m.f (Y.b j i)) :=
    m.near (q.lead j i (a.both e j.property))
  exact ((g.trans u).trans (v.left (ht_prod_inputs u.symm.pos).1)).cancel_right

theorem meet_terms (i : X.Sel d) (j : Y.Sel d) :
    ht (p.h i * m.f (q.t j i) + p.t i j * m.f (q.h j)) ≤ d := by
  by_cases h : X.tight d i j
  · rw [p.t_on i j h, q.t_on j i (a.both h j.property), m.one, mul_one, one_mul]
    have e := a.meet_double p q i j h
    rw [Near, p.hh] at e
    exact Nat.le_of_lt_succ e
  have k : ¬ Y.tight d j i := by
    intro k
    obtain ⟨eq, he⟩ := a.symm.across k
    exact h ⟨i.property.high.trans_eq he.symm, eq⟩
  simp [p.t_off i j h, q.t_off j i k]

theorem overlap_bound (i : X.Sel d) (j : Y.Sel d) :
    ht (p.overlap m q i j) ≤ d := by
  have h : (p.t * m.turn q.across) i j = p.t i j * m.f (q.h j) := by
    have := congrArg m.f (q.across_mul (m.symm.turn p.t) j i)
    change m.turn _ i j = _ at this
    rw [Mirror.turn_mul, Mirror.turn_turn, m.mul, Mirror.turn_apply, Mirror.apply_back] at this
    exact this
  unfold Pivot.overlap Pivot.H
  rw [Matrix.add_mul, Mirror.turn_add, Matrix.mul_add, add_add_add_comm, Matrix.add_apply,
    Matrix.add_apply, p.across_mul, h, Mirror.turn_apply]
  refine ht_add (a.meet_terms p q i j) ?_
  exact (((p.cs.mul (m.constant q.ts)).add (p.ts.mul (m.constant q.cs))) i j).le.trans a.pos

end Stage
end Malcev
