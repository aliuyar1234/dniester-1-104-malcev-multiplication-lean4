module
public import Malcev.Projection

/-! # Equality in one projection forces equality before projection -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open Matrix
variable {T R I J : Type} [Ring T] [Ring R] {A : T → Prop} {r s : T}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

namespace Circuit

variable (B : Circuit A r I) (F : Circuit A s J)

theorem detect [CharP T 2] {C D : Matrix I J T}
    (link : B.X*C + D*F.X = 0) (left : B.v*C = F.v) (right : D*F.u = B.u) :
    r = s := by
  have e := congrArg (fun Z => B.P * Z * F.Q) link
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul,
    ← Matrix.mul_assoc B.P B.X, B.px, Matrix.mul_assoc (box r), left,
    Matrix.mul_assoc (box r), F.vq, Matrix.mul_one, Matrix.mul_assoc B.P,
    Matrix.mul_assoc D, F.xq, ← Matrix.mul_assoc D F.u, right,
    ← Matrix.mul_assoc B.P, B.pu, Matrix.one_mul] at e
  exact box_injective (by
    ext i j
    exact CharTwo.add_eq_zero.mp (congrFun (congrFun e i) j))

theorem link_map [CharP R 2] (φ : T →+* R) (h : φ r = φ s) :
    B.X.map φ * (B.Q*F.v).map φ + (B.u*F.P).map φ * F.X.map φ = 0 := by
  have e : (box r).map φ = (box s).map φ := congrArg box h
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.mul_assoc, B.xq,
    Matrix.mul_assoc B.u F.P, F.px, ← Matrix.mul_assoc B.u]
  simp only [Matrix.map_mul, e, mat_double]

end Circuit

variable [Scale R] [Nontrivial R] [CharP R 2] [CharP T 2] {φ : T →+* R}

namespace Alphabet

variable (H : Alphabet A φ)
include H

omit [CharP T 2] in
theorem nonscalar (B : Circuit A r I) : ¬ Scalar (φ r) := by
  intro h
  have e : B.P.map φ = 0 := by
    apply (H.frame B.toBoard).row_zero
    intro k i
    rw [frame_full, ← Matrix.map_mul, B.px, Matrix.map_mul]
    exact (((h.boxed.mul (B.outBit.map φ)) k i).le.trans_lt (H.letters (B.allowed i)).1)
  have contra := congrArg (fun Z => Z.map φ) B.pu
  rw [Matrix.map_mul, e, Matrix.zero_mul, Matrix.map_one _ (map_zero φ) (map_one φ)] at contra
  exact zero_ne_one (α := R) (congrFun (congrFun contra ()) ())

variable [Slide R]

theorem equal (B : Circuit A r I) (F : Circuit A s J) (h : φ r = φ s) : r = s := by
  have link := B.link_map F φ h
  rw [← H.frame_full, ← H.frame_full] at link
  have l : B.v.map φ * (B.Q*F.v).map φ = F.v.map φ := by
    rw [← Matrix.map_mul, ← Matrix.mul_assoc, B.vq, Matrix.one_mul]
  have g : (B.u*F.P).map φ * F.u.map φ = B.u.map φ := by
    rw [← Matrix.map_mul, Matrix.mul_assoc, F.pu, Matrix.mul_one]
  obtain ⟨C,D,hc,hd,e,a,b⟩ := Frame.compare (B.outBit.map φ) (F.inBit.map φ)
    (F.outBit.map φ) (B.inBit.map φ) link l g
  obtain ⟨C',hc',rfl⟩ := hc.preimage φ
  obtain ⟨D',hd',rfl⟩ := hd.preimage φ
  rw [← Matrix.map_mul] at a b
  exact B.detect F (H.lift_link _ _ hc' hd' e)
    ((B.outBit.mul hc').reflect φ F.outBit a) ((hd'.mul F.inBit).reflect φ B.inBit b)

end Alphabet

/-- The relation includes the two scalars as well as all realizations. -/
def Related (A : T → Prop) (r : T) : Prop := Scalar r ∨ Realized A r

omit [CharP R 2] [Scale R] [Nontrivial R] [CharP T 2] in
theorem Related.zero : Related A 0 := .inl scalar_zero

omit [CharP R 2] [Scale R] [Nontrivial R] [CharP T 2] in
theorem Related.one : Related A 1 := .inl scalar_one

theorem Related.reflect [Slide R] (H : Alphabet A φ) (hr : Related A r) (hs : Related A s)
    (h : φ r = φ s) : r = s := by
  rcases hr with a | ⟨I,_,_,⟨B⟩⟩ <;> rcases hs with b | ⟨J,_,_,⟨F⟩⟩
  · exact a.reflect φ b h
  · exact False.elim (H.nonscalar F (h ▸ a.map φ))
  · exact False.elim (H.nonscalar B (h.symm ▸ b.map φ))
  · exact H.equal B F h

section
omit [CharP R 2] [Scale R] [Nontrivial R]

theorem Related.shift (hr : Related A r) (hs : Scalar s) : Related A (r+s) := by
  rcases hr with a | ⟨I,_,_,⟨B⟩⟩
  · exact .inl (a.add hs)
  · exact .inr (B.shift hs).realized

theorem Related.mul (hr : Related A r) (hs : Related A s) : Related A (r*s) := by
  rcases hr with (rfl|rfl) | ⟨I,_,_,⟨B⟩⟩
  · rw [zero_mul]; exact .zero
  · rwa [one_mul]
  rcases hs with (rfl|rfl) | ⟨J,_,_,⟨F⟩⟩
  · rw [mul_zero]; exact .zero
  · rw [mul_one]; exact .inr B.realized
  · right
    have := (B.splice F .zero).realized
    simpa only [Circuit.val, Matrix.mul_zero, Matrix.zero_mul,
      show entry (0 : Matrix Unit Unit T) = 0 from rfl, add_zero] using this

end
end Malcev
