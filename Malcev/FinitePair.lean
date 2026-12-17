module
public import Malcev.ManyLetters
public import Malcev.Obstruction
public import Malcev.Positive

/-!
# The finite generating sets and a visible failure of addition

For the positive ring choose letter representatives by a nonlinear
rule on the two initial coefficients. On the negative side choose
representatives with zero constant term.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words.Model

open Token Poly Matrix
universe u

theorem coordinates (s : Bool) (i : Tag) (k : Fin 3) :
    variableAt true s i k ∈ base true := by
  apply Subring.subset_closure
  intro a ha
  obtain ⟨v,rfl⟩ := variableAt_ne ha
  exact ⟨_,.inr (.inr ⟨rfl,s,i,v,rfl⟩),rfl⟩

def leftBlock : Matrix Tag (Fin 3) (Model true) :=
  Matrix.of (fun i k => ⟨_,coordinates true i k⟩)

def rightBlock : Matrix (Fin 3) Tag (Model true) :=
  Matrix.of (fun k j => ⟨_,coordinates false j k⟩)

def entries (i : Tag) := (leftBlock * rightBlock) i i

theorem entries_eq (i j : Tag) :
    ((leftBlock * rightBlock) i j).val = (leftMatrix * rightMatrix) i j := by
  have h := Matrix.map_mul (f := (base true).subtype) (L := leftBlock) (M := rightBlock)
  exact congrFun (congrFun h i) j

theorem entries_ne (i : Tag) : entries i ≠ 0 := by
  intro h
  exact diagonal_entry i ((entries_eq i i).symm.trans (congrArg Subtype.val h))

theorem equation : leftBlock * rightBlock = diagonal entries := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq]
    rfl
  · rw [diagonal_apply_ne _ h]
    apply Subtype.ext
    exact (entries_eq i j).trans (off_diagonal h)

theorem no_embedding {K : Type u} [Ring K] [IsDomain K] [StrongRankCondition K]
    (f : Model true →ₙ+* K) : ¬ Function.Injective f :=
  rectangular leftBlock rightBlock entries equation entries_ne f

theorem embedding :
    ∃ (D : Type) (_ : DivisionRing D) (f : Model false →+* D), Function.Injective f := by
  obtain ⟨D,_,f,h⟩ := Code.embedding
  exact ⟨D,inferInstance,f.comp (base false).subtype,h.comp (base false).subtype_injective⟩

def aug (t : Bool) : Model t →+* F where
  toFun p := p.val.cf []
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' p q := (product p.val q.val List.IsChain.nil).trans (conv_nil _ _)

def profile (p : Model false) : F :=
  p.val.cf [] + p.val.cf [free 0] * p.val.cf [free 1]

theorem toggle (x : F) : x + 1 = 0 ↔ ¬ x = 0 := by
  rw [CharTwo.add_eq_zero]
  rcases bit x with e|e <;> simp [e]

def source : Marking (Model false) where
  marked x := profile x = 0
  flip x := by
    have h : profile (x+1) = profile x + 1 := by
      simp [profile,add_right_comm]
    rw [h,toggle]

def target : Marking (Model true) where
  marked x := aug true x = 0
  flip x := by rw [map_add,map_one,toggle]

theorem gen_marked (i : Bool) : source.marked (gen false i) := by
  change profile (gen false i) = 0
  have e : (gen false i).val = letter false i.toNat := rfl
  have h : (letter false i.toNat).cf [] = 0 := rfl
  cases i <;> simp_all [profile,letter_cf]

theorem sum_marked : source.marked (gen false false + gen false true + 1) := by
  change profile (gen false false + gen false true + 1) = 0
  simp [profile, gen, letter_cf, CharTwo.add_self_eq_zero,
    show (letter false 0).cf [] = 0 from rfl,
    show (letter false 1).cf [] = 0 from rfl]

theorem matched :
    ∃ e : Model false ≃* Model true, (∀ p, e (p+1) = e p+1) ∧
      (∀ i, aug true (e (gen false i)) = 0) ∧
      aug true (e (gen false false + gen false true)) = 1 := by
  obtain ⟨a⟩ := Marking.number source
  obtain ⟨b⟩ := Marking.number target
  let g := a.trans b.symm
  obtain ⟨e,h,e'⟩ := Marking.extend g
  have z (x : Model false) (hx : Letter x) (hm : source.marked x) :
      aug true (e x) = 0 := by
    let y : source.Basis := ⟨x,hx,hm⟩
    change aug true (e y.val) = 0
    rw [e' y]
    exact (g y).property.2
  refine ⟨e,h,fun i => z _ (gen_letter _ i) (gen_marked i),?_⟩
  have L : Letter (gen false false + gen false true + 1) := by
    simpa only [sequence, Nat.zero_add,pow_one] using (sequence_letter false 0).shift
  have eq := z _ L sum_marked
  rwa [h,map_add,map_one,CharTwo.add_eq_zero] at eq

end Malcev.Words.Model
