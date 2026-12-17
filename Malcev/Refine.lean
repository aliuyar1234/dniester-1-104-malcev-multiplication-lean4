module
public import Malcev.Routes

/-! # Refinement preserves the equation and decreases the total excess -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open Matrix
open scoped Classical

variable {R S I J : Type} [Ring R] [Ring S] [Scale R] [Scale S]
  {X : Side R I J} {Y : Side S J I} {d : ℕ}

def Side.weight [Fintype I] (X : Side R I J) : ℕ := ∑ i, (ht (X.x i)-2)

theorem Pivot.weight [Fintype I] [CharP R 2] (p : Pivot X d) :
    (∑ i, (ht (p.label i)-2)) + Fintype.card (X.Sel d) = X.weight := by
  have u : (∑ i : X.Sel d, 1) = Fintype.card (X.Sel d) := by simp
  rw [Fintype.sum_sum_type, ← u, Side.weight,
    ← Fintype.sum_subtype_add_sum_subtype (X.cut d) (fun i => ht (p.label (.inl i))-2),
    ← Fintype.sum_subtype_add_sum_subtype (X.cut d) (fun i => ht (X.x i)-2),
    add_right_comm, add_right_comm _ _ (∑ _ : X.Sel d, 1), add_right_comm,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · apply Fintype.sum_congr
    intro i
    rw [p.label_in, p.label_new, p.hh]
    have := p.lay i
    have := p.b_high i
    have := p.pos
    omega
  · apply Fintype.sum_congr
    intro i
    rw [p.label_out i.property]

theorem Mirror.turn_permute (m : Mirror R S) (A : Matrix I J S) (e : Equiv.Perm J) :
    m.turn (A.submatrix id e) = (m.turn A).submatrix e id := rfl

variable [CharP R 2] [CharP S 2]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {m : Mirror R S} {p : Pivot X d} {q : Pivot Y d}

namespace Match

variable (c : Match m p q)

def next : Side R (I ⊕ X.Sel d) (J ⊕ Y.Sel d) where
  x := p.label
  u := p.block.submatrix id p.route + diagonal p.label
  b := c.table.submatrix id q.route
  high := p.label_high
  low i j := c.low i (q.route j)
  row := by
    intro i k
    have s := c.slots i (p.route k)
    simp only [Equiv.apply_eq_iff_eq, eq_comm (a := k)] at s
    rw [Matrix.add_apply, submatrix_apply, id_eq, diagonal_apply]
    refine s.lift fun j => ?_
    obtain ⟨j, rfl⟩ := q.route.surjective j
    exact Span.gen (f := (c.table.submatrix id q.route) i) j

theorem next_full : c.next.full = p.block.submatrix id p.route := by
  change diagonal p.label + (_ + diagonal p.label) = _
  rw [add_comm, mat_cancel']

theorem next_link : Link m c.next c.symm.next := by
  unfold Link
  rw [c.next_full, c.symm.next_full]
  change Constant (_ * m.turn (c.symm.table.submatrix id p.route) +
    c.table.submatrix id q.route * m.turn (q.block.submatrix id q.route))
  rw [Mirror.turn_permute, Mirror.turn_permute, submatrix_mul_equiv, submatrix_mul_equiv,
    submatrix_id_id, submatrix_id_id]
  exact c.linked

theorem weight : c.next.weight + Fintype.card (X.Sel d) = X.weight := p.weight

theorem table_span (i : I ⊕ X.Sel d) {v : R} (h : Span (c.table i) v) :
    Span (c.next.b i) v := by
  refine h.lift fun j => ?_
  obtain ⟨k, rfl⟩ := q.route.surjective j
  exact Span.gen (f := c.next.b i) k

theorem rest_span (i : I) {v : R} (h : Span (p.rest i) v) :
    Span (c.next.b (.inl i)) v := c.table_span _ (c.embeds i h)

theorem coefficient (i : X.Sel d) {v : R} (h : Span (X.b i) v) :
    ∃ u w, Span (c.next.b (.inl i)) u ∧ Span (c.next.b (.inr i)) w ∧ v = u+p.b i*w := by
  have hs : ∀ j, ∃ t, Scalar t ∧ Span (p.rest i) (X.b i j+p.b i*t) :=
    fun j => ⟨p.t i j, p.ts i j, by rw [← p.rest_in]; exact .gen j⟩
  obtain ⟨w, hw, he⟩ := h.split hs
  exact ⟨_, w, c.rest_span _ he, .sc hw, (CharTwo.add_cancel_right _ _).symm⟩

end Match
end Malcev
