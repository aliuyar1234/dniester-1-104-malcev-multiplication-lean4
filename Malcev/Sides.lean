module
public import Malcev.Mirror

/-!
# Two filtered matrices

The row data are stored on the left. A second copy over the opposite ring
records the columns. The off-diagonal corrections are controlled by the
span of the corresponding row of coefficients.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open Matrix

structure Side (R I J : Type) [Ring R] [Scale R] where
  x : I → R
  u : Matrix I I R
  b : Matrix I J R
  high : ∀ i, 1 < ht (x i)
  low : ∀ i j, ht (b i j) < ht (x i)
  row : ∀ i k, Span (b i) (u i k)

variable {R S : Type} [Ring R] [Ring S] [Scale R] [Scale S] {I J : Type}

namespace Side

variable (X : Side R I J)

def full [DecidableEq I] : Matrix I I R := diagonal X.x + X.u

def gap (d : ℕ) : Prop :=
  ∀ i j, 1 < ht (X.b i j) → ht (X.b i j) + d ≤ ht (X.x i)

def tight (d : ℕ) (i : I) (j : J) : Prop :=
  1 < ht (X.b i j) ∧ ht (X.b i j) + d = ht (X.x i)

def cut (d : ℕ) (i : I) : Prop := ∃ j, X.tight d i j

def cap (d : ℕ) (i : I) : ℕ := max 1 (ht (X.x i) - d)

theorem cap_pos (d : ℕ) (i : I) : 1 ≤ X.cap d i := le_max_left _ _

theorem cap_lt {d : ℕ} (hd : 0 < d) (i : I) : X.cap d i < ht (X.x i) := by
  have := X.high i
  unfold cap
  omega

theorem gap.one : X.gap 1 := fun i j _ => X.low i j

variable {X} {d : ℕ} {i : I} {j : J}

theorem gap.bound (g : X.gap d) (i : I) (j : J) : ht (X.b i j) ≤ X.cap d i := by
  have := g i j
  unfold cap
  omega

theorem gap.ub (g : X.gap d) (i k : I) : ht (X.u i k) ≤ X.cap d i :=
  (X.row i k).bound (X.cap_pos d i) (g.bound i)

theorem tight.size (h : X.tight d i j) : ht (X.b i j) = X.cap d i := by
  unfold tight at h
  unfold cap
  omega

theorem cut.high (h : X.cut d i) : 1 < X.cap d i := by
  obtain ⟨j, hj⟩ := h
  exact hj.1.trans_eq hj.size

theorem cut.size (h : X.cut d i) : X.cap d i + d = ht (X.x i) := by
  obtain ⟨j, hj⟩ := h
  rw [← hj.size]
  exact hj.2

theorem gap.at_top (g : X.gap d) (h : X.cut d i)
    (e : X.cap d i ≤ ht (X.b i j)) : X.tight d i j := by
  have := g.bound i j
  have := h.high
  have := h.size
  exact ⟨by omega, by omega⟩

theorem gap.no_cut (g : X.gap d) (h : ¬ X.cut d i) (j : J)
    (e : d+1 < ht (X.x i)) : ht (X.b i j) + d < ht (X.x i) := by
  by_contra! a
  have b : 1 < ht (X.b i j) := by omega
  exact h ⟨j, b, le_antisymm (g i j b) a⟩

end Side

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def Link (m : Mirror R S) (X : Side R I J) (Y : Side S J I) : Prop :=
  Constant (X.full * m.turn Y.b + X.b * m.turn Y.full)

structure Stage (m : Mirror R S) (X : Side R I J) (Y : Side S J I) (d : ℕ) : Prop where
  link : Link m X Y
  pos : 0 < d
  left : X.gap d
  right : Y.gap d

variable {m : Mirror R S} {X : Side R I J} {Y : Side S J I} {d : ℕ}

theorem Link.symm (h : Link m X Y) : Link m.symm Y X := by
  unfold Link at *
  have := m.symm.constant h
  rwa [Mirror.turn_add, Mirror.turn_mul, Mirror.turn_mul, Mirror.turn_turn',
    Mirror.turn_turn', add_comm] at this

theorem Stage.symm (s : Stage m X Y d) : Stage m.symm Y X d :=
  ⟨s.link.symm, s.pos, s.right, s.left⟩

omit [Fintype I] in
theorem Mirror.turn_diag (m : Mirror R S) (y : I → S) :
    m.turn (diagonal y) = diagonal (fun i => m.f (y i)) := by
  ext i k
  by_cases e : i = k <;> simp [e, eq_comm]

theorem Link.cell (h : Link m X Y) (i : I) (j : J) :
    Scalar (X.x i * m.f (Y.b j i) + X.b i j * m.f (Y.x j) +
      ((X.u * m.turn Y.b) i j + (X.b * m.turn Y.u) i j)) := by
  have := h i j
  rw [Side.full, Side.full, Mirror.turn_add, Mirror.turn_diag, Matrix.add_mul, Matrix.mul_add,
    Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, diagonal_mul, mul_diagonal,
    Mirror.turn_apply, add_add_add_comm] at this
  exact this

variable [CharP R 2]

theorem Stage.drop (s : Stage m X Y d) (i : I) (j : J) :
    ht (X.x i * m.f (Y.b j i) + X.b i j * m.f (Y.x j)) ≤ X.cap d i + Y.cap d j - 1 := by
  have h := (s.link.cell i j).le
  rw [add_comm _ ((X.u * m.turn Y.b) i j + _)] at h
  refine ht_rev (h.trans ?_) (ht_add ?_ ?_)
  · have := X.cap_pos d i
    have := Y.cap_pos d j
    omega
  · rw [Matrix.mul_apply]
    exact ht_sum fun k _ => ht_mul_of_le (s.left.ub i k) (by simpa using s.right.bound j k)
  · rw [Matrix.mul_apply]
    exact ht_sum fun k _ => ht_mul_of_le (s.left.bound i k) (by simpa using s.right.ub j k)

theorem Stage.tied (s : Stage m X Y d) {i : I} {j : J} (h : X.tight d i j) :
    Near (X.x i * m.f (Y.b j i)) (X.b i j * m.f (Y.x j)) := by
  apply Near.symm
  rw [Near, add_comm]
  apply (s.drop i j).trans_lt
  have hy := Y.cap_lt s.pos j
  have he := ht_mul_eq (Nat.zero_lt_of_lt h.1)
    (show 0 < ht (m.f (Y.x j)) by rw [m.height]; exact Nat.zero_lt_of_lt (Y.high j))
  rw [m.height] at he
  have := h.size
  have := h.1
  omega

theorem Stage.across (s : Stage m X Y d) {i : I} {j : J} (h : X.tight d i j) :
    ht (Y.b j i) + d = ht (Y.x j) ∧ ht (Y.b j i) = Y.cap d j := by
  have ⟨eq, _, hp, _, _⟩ := ht_tie (s.tied h)
  rw [m.height, m.height] at eq
  rw [m.height] at hp
  have := h.2
  unfold Side.cap
  omega

theorem Stage.both (s : Stage m X Y d) {i : I} {j : J}
    (h : X.tight d i j) (k : Y.cut d j) : Y.tight d j i := by
  have e := s.across h
  exact ⟨k.high.trans_eq e.2.symm, e.1⟩

theorem Stage.single (s : Stage m X Y d) {i : I} {j : J}
    (h : X.tight d i j) (k : ¬ Y.cut d j) :
    Y.b j i = 1 ∧ ht (Y.x j) = d+1 := by
  obtain ⟨e, a⟩ := s.across h
  have ne : ¬1 < ht (Y.b j i) := fun g => k ⟨i, g, e⟩
  have := Y.cap_pos d j
  exact ⟨ht_one_eq (by omega), by omega⟩

end Malcev
