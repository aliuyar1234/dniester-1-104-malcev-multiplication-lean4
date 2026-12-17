module
public import Malcev.Shadow

/-! # Choosing a pivot on each selected row -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open Matrix
open scoped Classical

variable {R S I J K : Type} [Ring R] [Ring S] [Scale R] [Scale S]

abbrev Side.Sel (X : Side R I J) (d : ℕ) := {i : I // X.cut d i}

/-- The selected entry itself is used, including its lower coefficients. -/
structure Pivot (X : Side R I J) (d : ℕ) where
  pos : 0 < d
  gap : X.gap d
  pick : X.Sel d → J
  hit : ∀ i : X.Sel d, X.tight d i (pick i)
  h : X.Sel d → R
  div : ∀ i : X.Sel d, ht (X.x i + X.b i (pick i) * h i) < X.cap d i
  lead : ∀ (i : X.Sel d) j, X.tight d i j → Near (X.b i (pick i)) (X.b i j)

variable {m : Mirror R S} {X : Side R I J} {Y : Side S J I} {d : ℕ}

theorem Stage.pivot [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [CharP R 2] [CharP S 2] [Slide R] [Slide S] (a : Stage m X Y d) :
    Nonempty (Pivot X d) := by
  have sel : ∀ i : X.Sel d, ∃ j, X.tight d i j := fun i => i.property
  choose f hf using sel
  choose h hh using fun i => a.factor (hf i)
  exact ⟨a.pos, a.left, f, hf, h, fun i => (hh i).trans_eq (hf i).size,
    fun i _ e => a.same (hf i) e⟩

namespace Pivot

variable (p : Pivot X d)

def b (i : X.Sel d) : R := X.b i (p.pick i)

def r (i : X.Sel d) : R := X.x i + p.b i*p.h i

theorem bh (i : X.Sel d) : ht (p.b i) = X.cap d i := (p.hit i).size

theorem rh (i : X.Sel d) : ht (p.r i) < ht (p.b i) := by
  rw [p.bh]
  exact p.div i

theorem b_high (i : X.Sel d) : 1 < ht (p.b i) := (p.hit i).1

theorem lay (i : X.Sel d) : ht (p.b i)+d = ht (X.x i) := (p.hit i).2

/-- The indicator of the tight cells. -/
def t (_ : Pivot X d) : Matrix (X.Sel d) J R :=
  Matrix.of fun i j => if X.tight d i j then 1 else 0

theorem t_on (i : X.Sel d) (j : J) (h : X.tight d i j) : p.t i j = 1 := by
  simp [t, h]

theorem t_off (i : X.Sel d) (j : J) (h : ¬ X.tight d i j) : p.t i j = 0 := by
  simp [t, h]

theorem ts : Constant p.t := by
  intro i j
  simp only [t, of_apply]
  split <;> simp

variable [DecidableEq I]

def down : Matrix I (X.Sel d) R :=
  Matrix.of fun i k => if i = k.val then p.b k else 0

def across : Matrix (X.Sel d) I R :=
  Matrix.of fun k i => if i = k.val then p.h k else 0

theorem down_at (i : X.Sel d) : p.down i i = p.b i := by simp [down]
theorem across_at (i : X.Sel d) : p.across i i = p.h i := by simp [across]

theorem down_mul [Fintype I] (W : Matrix (X.Sel d) K R) (i : X.Sel d) (j : K) :
    (p.down * W) i j = p.b i * W i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i, p.down_at]
  · intro k _ h
    have : i.val ≠ k.val := fun e => h (Subtype.ext e.symm)
    simp [down, this]
  · simp

theorem down_out [Fintype I] (W : Matrix (X.Sel d) K R) {i : I}
    (hi : ¬ X.cut d i) (j : K) : (p.down * W) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  have : i ≠ k.val := fun e => hi (e.symm ▸ k.property)
  simp [down, this]

theorem across_mul [Fintype I] (W : Matrix I K R) (i : X.Sel d) (j : K) :
    (p.across * W) i j = p.h i * W i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.val, p.across_at]
  · intro k _ h
    simp [across, h]
  · simp

variable [Fintype I]

def rest : Matrix I J R := X.b + p.down * p.t

theorem rest_in (i : X.Sel d) (j : J) :
    p.rest i j = X.b i j + p.b i * p.t i j := by rw [rest, Matrix.add_apply, p.down_mul]

theorem rest_out {i : I} (hi : ¬ X.cut d i) (j : J) :
    p.rest i j = X.b i j := by rw [rest, Matrix.add_apply, p.down_out _ hi, add_zero]

theorem rest_lt (i : X.Sel d) (j : J) : ht (p.rest i j) < ht (p.b i) := by
  rw [p.rest_in]
  by_cases e : X.tight d i j
  · rw [p.t_on i j e, mul_one, add_comm]
    exact p.lead i j e
  rw [p.t_off i j e, mul_zero, add_zero, p.bh]
  exact lt_of_not_ge fun le => e (p.gap.at_top i.property le)

variable [CharP R 2]

theorem rest_pick (i : X.Sel d) : p.rest i (p.pick i) = 0 := by
  rw [p.rest_in, p.t_on i _ (p.hit i), mul_one, b, CharTwo.add_self_eq_zero]

theorem coeff (i : X.Sel d) (k : I) :
    ∃ c, Scalar c ∧ Span (p.rest i) (X.u i k + p.b i*c) :=
  (X.row i k).split fun j => ⟨p.t i j, p.ts i j, by rw [← p.rest_in]; exact .gen j⟩

def C : Matrix (X.Sel d) I R :=
  Matrix.of fun i k => (p.coeff i k).choose

theorem cs : Constant p.C := fun i k => (p.coeff i k).choose_spec.1

theorem residual (i : X.Sel d) (k : I) :
    Span (p.rest i) (X.u i k + p.b i * p.C i k) :=
  (p.coeff i k).choose_spec.2

end Pivot
end Malcev
