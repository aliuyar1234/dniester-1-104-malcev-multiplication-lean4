module
public import Malcev.Generators
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A full diagonal through a narrower rectangle

This obstruction applies to nonunital maps into arbitrary domains
satisfying the strong rank condition.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words.Poly
open Matrix

def leftMatrix : Matrix Tag (Fin 3) (Poly true) :=
  Matrix.of (variableAt true true)

def rightMatrix : Matrix (Fin 3) Tag (Poly true) :=
  Matrix.of (fun k j => variableAt true false j k)

def diagValue (i : Tag) := (leftMatrix * rightMatrix) i i

def coeffAt {t : Bool} (a : Word) : Poly t →+ F where
  toFun f := f.cf a
  map_zero' := rfl
  map_add' _ _ := rfl

theorem matrix_cf (i j : Tag) (a : Word) : ((leftMatrix * rightMatrix) i j).cf a =
    ∑ k : Fin 3, (variableAt true true i k * variableAt true false j k).cf a := by
  rw [Matrix.mul_apply]
  exact map_sum (coeffAt (t := true) a) (fun k => leftMatrix i k * rightMatrix k j) Finset.univ

theorem matrix_pair (i j : Tag) (v w : V) (h : Legal true [U i v, W j w]) :
    ((leftMatrix * rightMatrix) i j).cf [U i v, W j w] = v ⬝ᵥ w := by
  rw [matrix_cf, dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  have e := cut (a := [U i v]) (b := [W j w]) h
    (variableAt_bound true true i k) (variableAt_bound true false j k)
  simpa only [List.singleton_append, variableAt_cf, U, W, coordinate, and_self, ite_true] using e

theorem diagonal_entry (i : Tag) : diagValue i ≠ 0 := by
  let v : V := Pi.single 0 1
  have h : Legal true [U i v,W i v] :=
    List.isChain_cons_cons.mpr ⟨fun _ ne => (ne rfl).elim,.singleton _⟩
  intro e
  have a := matrix_pair i i v v h
  unfold diagValue at e
  rw [e,zero_cf] at a
  have b : v ⬝ᵥ v = 1 := by simp [v]
  exact zero_ne_one (a.trans b)

theorem off_diagonal {i j : Tag} (hne : i ≠ j) : (leftMatrix * rightMatrix) i j = 0 := by
  apply ext_legal
  intro a ha
  rw [zero_cf]
  by_contra hn
  have nz := hn
  rw [matrix_cf] at nz
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨u,w,rfl,hu,hw⟩ := split hk
  obtain ⟨x,rfl⟩ := variableAt_ne hu
  obtain ⟨y,rfl⟩ := variableAt_ne hw
  exact hn ((matrix_pair i j x y ha).trans ((List.isChain_cons_cons.mp ha).1 rfl hne))

theorem factorization : leftMatrix * rightMatrix = diagonal diagValue := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq]
    rfl
  rw [diagonal_apply_ne _ h, off_diagonal h]

universe u

theorem rectangular {R : Type} [Ring R] (X : Matrix Tag (Fin 3) R)
    (Y : Matrix (Fin 3) Tag R) (d : Tag → R) (eqd : X * Y = diagonal d)
    (hd : ∀ i, d i ≠ 0) {K : Type u} [Ring K] [IsDomain K] [StrongRankCondition K]
    (φ : R →ₙ+* K) : ¬ Function.Injective φ := by
  intro hφ
  let A := X.map φ
  let B := Y.map φ
  have eq : A*B = diagonal (fun i => φ (d i)) := by
    rw [← Matrix.diagonal_map (map_zero φ), ← eqd, Matrix.map_mul]
  have inj : Function.Injective A.vecMulLinear := by
    intro x y h
    have h' : x ᵥ* A ᵥ* B = y ᵥ* A ᵥ* B := congrArg (fun v => v ᵥ* B) h
    rw [vecMul_vecMul,vecMul_vecMul,eq] at h'
    funext i
    have e := congrFun h' i
    rw [vecMul_diagonal,vecMul_diagonal] at e
    exact mul_right_cancel₀ (fun h => hd i (hφ (h.trans (map_zero φ).symm))) e
  have card := card_le_of_injective K A.vecMulLinear inj
  simp [Tag] at card

theorem obstruction {K : Type u} [Ring K] [IsDomain K] [StrongRankCondition K]
    (φ : Poly true →ₙ+* K) : ¬ Function.Injective φ :=
  rectangular leftMatrix rightMatrix diagValue factorization diagonal_entry φ

theorem no_embedding {K : Type u} [DivisionRing K] (φ : Poly true →ₙ+* K) :
    ¬ Function.Injective φ := obstruction φ

end Malcev.Words.Poly
