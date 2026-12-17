module
public import Malcev.Matching

/-!
# Recovering every new remainder

The use of the actual pivot, instead of a representative of its leading
form, gives an exact zero in the corresponding entry of the reduced row.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open Matrix
open scoped Classical

variable {R S I J : Type} [Ring R] [Ring S] [Scale R] [Scale S] [CharP R 2] [CharP S 2]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {m : Mirror R S} {X : Side R I J} {Y : Side S J I} {d : ℕ}
  {p : Pivot X d} {q : Pivot Y d}

namespace Pivot

omit [Fintype J] [DecidableEq J] in
theorem discard (p : Pivot X d) (i : X.Sel d) {P z : R}
    (e : Span (p.rest i) (P+p.r i)) (u : ht (P+p.b i*z) < ht (p.b i)) :
    P+p.b i*z = P := by
  have hP := ht_rev_lt (by rw [add_comm]; exact p.span_lt i e) (p.rh i)
  have hz := ht_left (Nat.zero_lt_of_lt (p.b_high i)) (ht_rev_lt u hP)
  rw [hz, mul_zero, add_zero]

omit [CharP S 2] [DecidableEq J] in
theorem restore_col (p : Pivot X d) (A : Matrix I J R) (Y : Matrix J J R) :
    X.full*A + X.b*Y = (p.base*A + p.down*(p.H*A+p.t*Y)) + p.rest*Y := by
  conv_lhs => rw [← p.restore, ← p.recover]
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
  abel

end Pivot

namespace Match

variable (c : Match m p q)
include c

theorem double_rem (i : X.Sel d) (j : Y.Sel d) (e : j.val = p.pick i) :
    p.column m q (m.turn c.v) i j = p.extra m q i j ∧
    Span (p.rest i) (p.extra m q i j + p.r i) := by
  have h : X.tight d i j := e.symm ▸ p.hit i
  have ht' : m.turn q.t i j = 1 := by
    rw [Mirror.turn_apply, q.t_on j i (c.stage.both h j.property), m.one]
  have a : Span (p.rest i) ((p.rest * m.turn q.H) i j) := by
    have g := p.rest_error m q i j
    rw [e, p.rest_pick, zero_mul, add_zero] at g
    exact g
  have b := p.base_span i (fun k => m.turn q.t k j) (fun k => m.constant q.ts k j) ht'
  have h' : Span (p.rest i) (p.extra m q i j + p.r i) := by
    rw [Pivot.extra, Matrix.add_apply, add_assoc]
    exact a.add b
  have u := c.left i j
  rw [p.column_at] at u ⊢
  exact ⟨p.discard i h' u, h'⟩

theorem single_rem (i : X.Sel d) (j : J) (e : j = p.pick i) (hj : ¬ Y.cut d j) :
    Span (p.rest i) (p.r i) := by
  have g : X.tight d i j := e.symm ▸ p.hit i
  obtain ⟨h₁, h₂⟩ := c.stage.single g hj
  have cap : Y.cap d j = 1 := by unfold Side.cap; omega
  have hs : ∀ k, Scalar (m.turn Y.b k j) := fun k =>
    m.scalar (Scale.small ((q.gap.bound j k).trans cap.le))
  have ht' : m.turn Y.b i j = 1 := by rw [Mirror.turn_apply, h₁, m.one]
  have hP : Span (p.rest i) ((p.base * m.turn Y.b) i j + p.r i) := by
    rw [Matrix.mul_apply]
    exact p.base_span i (fun k => m.turn Y.b k j) hs ht'
  have hY : Span (p.rest i) ((p.rest * m.turn Y.full) i j) := by
    rw [Side.full, Mirror.turn_add, Mirror.turn_diag, Matrix.mul_add, Matrix.add_apply,
      mul_diagonal, e, p.rest_pick, zero_mul, zero_add, ← e, Matrix.mul_apply]
    exact Span.sum fun k _ => (Span.gen (f := p.rest i) k).mul_sc
      (m.scalar (Scale.small ((q.gap.ub j k).trans cap.le)))
  have h := c.stage.link i.val j
  rw [p.restore_col, Matrix.add_apply, Matrix.add_apply, p.down_mul] at h
  have hh := (Span.sc (f := p.rest i) h).add hY
  rw [CharTwo.add_cancel_right] at hh
  rw [p.discard i hP (p.span_lt i hh)] at hh
  have := hh.add hP
  rwa [CharTwo.add_cancel_left] at this

theorem remainder (i : X.Sel d) : Span (c.table (.inl i)) (p.r i) := by
  have embed : ∀ u, Span (p.rest i) u → Span (c.table (.inl i)) u :=
    fun _ h => h.lift fun j => Span.gen (f := c.table (.inl i)) (.inl j)
  by_cases h : Y.cut d (p.pick i)
  · let j : Y.Sel d := ⟨p.pick i, h⟩
    obtain ⟨he, hu⟩ := c.double_rem i j rfl
    have s : Span (c.table (.inl i)) (p.column m q (m.turn c.v) i j) :=
      Span.gen (f := c.table (.inl i)) (.inr j)
    rw [he] at s
    have := s.add (embed _ hu)
    rwa [CharTwo.add_cancel_left] at this
  exact embed _ (c.single_rem i _ rfl h)

end Match
end Malcev
