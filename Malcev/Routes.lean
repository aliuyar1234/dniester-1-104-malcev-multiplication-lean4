module
public import Malcev.Remainders

/-! # Placing the new entries on the diagonal -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open Matrix
open scoped Classical

variable {R S I J : Type} [Ring R] [Ring S] [Scale R] [Scale S]
  {X : Side R I J} {Y : Side S J I} {d : ℕ}

namespace Pivot

def routeFun (_ : Pivot X d) : (I ⊕ X.Sel d) → (I ⊕ X.Sel d)
  | .inl i => if hi : X.cut d i then .inr ⟨i, hi⟩ else .inl i
  | .inr k => .inl k

variable (p : Pivot X d)

theorem routeFun_inv : Function.Involutive p.routeFun := by
  rintro (i|k)
  · by_cases h : X.cut d i <;> simp [routeFun, h]
  · simp [routeFun, k.property]

def route : Equiv.Perm (I ⊕ X.Sel d) := p.routeFun_inv.toPerm

@[simp] theorem route_in (k : X.Sel d) : p.route (.inl k) = .inr k := by
  change p.routeFun (.inl k) = _
  simp [routeFun, k.property]

theorem route_out {i : I} (hi : ¬ X.cut d i) : p.route (.inl i) = .inl i := by
  change p.routeFun (.inl i) = _
  simp [routeFun, hi]

@[simp] theorem route_new (k : X.Sel d) : p.route (.inr k) = .inl k := rfl

@[simp] theorem label_in (k : X.Sel d) : p.label (.inl k) = p.b k := by
  simp [label, k.property]

theorem label_out {i : I} (hi : ¬ X.cut d i) : p.label (.inl i) = X.x i := by
  simp [label, hi]

@[simp] theorem label_new (k : X.Sel d) : p.label (.inr k) = p.h k := rfl

theorem label_high [CharP R 2] (i : I ⊕ X.Sel d) : 1 < ht (p.label i) := by
  cases i with
  | inr k => exact p.h_high k
  | inl i =>
    by_cases h : X.cut d i
    · rw [p.label_in ⟨i,h⟩]
      exact p.b_high _
    rw [p.label_out h]
    exact X.high _

end Pivot

variable [CharP R 2] [CharP S 2]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {m : Mirror R S} {p : Pivot X d} {q : Pivot Y d}

namespace Match

variable (c : Match m p q)
include c

theorem low (i : I ⊕ X.Sel d) (j : J ⊕ Y.Sel d) :
    ht (c.table i j) < ht (p.label i) := by
  rcases i with i | i
  · by_cases h : X.cut d i
    · let k : X.Sel d := ⟨i,h⟩
      change ht (c.table (.inl k) j) < ht (p.label (.inl k))
      rw [p.label_in]
      rcases j with j | j
      · exact p.rest_lt k j
      exact c.left k j
    rw [p.label_out h]
    rcases j with j | j
    · change ht (p.rest i j) < _
      rw [p.rest_out h]
      exact X.low i j
    change ht (p.column m q (m.turn c.v) i j) < _
    rw [Pivot.column, Matrix.add_apply, p.down_out _ h, add_zero]
    exact c.stage.extra_out p q h j
  rw [p.label_new, p.hh]
  rcases j with j | j
  · exact Nat.lt_succ_of_le ((p.ts i j).le.trans p.pos)
  exact Nat.lt_succ_of_le (c.zb i j)

theorem embeds (i : I) {v : R} (h : Span (p.rest i) v) :
    Span (c.table (.inl i)) v :=
  h.lift fun j => Span.gen (f := c.table (.inl i)) (.inl j)

theorem slots (i k : I ⊕ X.Sel d) :
    Span (c.table i) (p.block i k + if k = p.route i then p.label i else 0) := by
  rcases i with i | i
  · by_cases h : X.cut d i
    · let l : X.Sel d := ⟨i,h⟩
      change Span (c.table (.inl l)) (p.block (.inl l) k +
        if k = p.route (.inl l) then p.label (.inl l) else 0)
      rw [p.route_in, p.label_in]
      rcases k with k|k
      · rw [ite_eq_right (by simp), add_zero]
        exact p.base_span_all l (fun _ h => c.embeds _ h) (fun _ _ => Span.add)
          (c.remainder l) k
      · by_cases e : k = l
        · rw [e, ite_eq_left rfl]
          change Span _ (p.down l l + p.b l)
          rw [p.down_at, CharTwo.add_self_eq_zero]
          exact Span.zero _
        have e' : l.val ≠ k.val := fun he => e (Subtype.ext he.symm)
        rw [ite_eq_right (by simpa), add_zero]
        change Span _ (p.down l k)
        simp only [Pivot.down, of_apply, ite_eq_right e']
        exact Span.zero _
    rw [p.route_out h, p.label_out h]
    rcases k with k|k
    · change Span _ (p.base i k + _)
      rw [p.base_out h, Side.full, Matrix.add_apply, diagonal_apply]
      have e : Span (p.rest i) (X.u i k) :=
        (X.row i k).lift fun j => by rw [← p.rest_out h j]; exact .gen j
      by_cases ek : i = k
      · subst k
        simp only [ite_true, add_right_comm (X.x i), CharTwo.add_self_eq_zero, zero_add]
        exact c.embeds _ e
      simp only [ite_eq_right ek, Sum.inl.injEq, ite_eq_right (Ne.symm ek), add_zero, zero_add]
      exact c.embeds _ e
    · rw [ite_eq_right (by simp), add_zero]
      have e : i ≠ k.val := fun he => h (he.symm ▸ k.property)
      change Span _ (p.down i k)
      simp only [Pivot.down, of_apply, ite_eq_right e]
      exact Span.zero _
  rw [p.route_new, p.label_new]
  rcases k with k|k
  · change Span _ (p.H i k + _)
    simp only [Pivot.H, Matrix.add_apply, Pivot.across, of_apply, Sum.inl.injEq]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    exact .sc (p.cs i k)
  rw [ite_eq_right (by simp), add_zero]
  change Span _ ((1 : Matrix (X.Sel d) (X.Sel d) R) i k)
  apply Span.sc
  rw [Matrix.one_apply]
  split <;> simp

end Match
end Malcev
