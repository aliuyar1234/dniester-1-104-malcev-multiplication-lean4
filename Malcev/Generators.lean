module
public import Malcev.WordDivision
public import Malcev.Correspondence

/-! # The alphabets have countably infinite bases -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words

open Token
open scoped Classical

def degreeOne (f : Token → F) : Series
  | [x] => f x
  | _ => 0

theorem degreeOne_ne {f : Token → F} {a : Word} (h : degreeOne f a ≠ 0) :
    ∃ x, a = [x] ∧ f x ≠ 0 := by
  rcases a with _|⟨x,_|⟨y,d⟩⟩ <;> simp_all [degreeOne]

def linear (t : Bool) (f : Token → F) (hf : (Function.support f).Finite)
    (hl : ∀ s i, AdditiveOn (fun v => f (vec s i v))) : Poly t where
  cf := degreeOne f
  finite := by
    apply (hf.image (fun x => [x])).subset
    intro w hw
    obtain ⟨x,rfl,hx⟩ := degreeOne_ne hw
    exact ⟨x,hx,rfl⟩
  valid := by
    intro w hw
    obtain ⟨x,rfl,_⟩ := degreeOne_ne hw
    exact .singleton _
  lin := by
    intro a b s i v w _ _ _
    rcases a with _|⟨x,_|⟨y,d⟩⟩ <;> cases b <;> first | exact hl s i v w | simp [degreeOne]

variable {t : Bool}

namespace Poly

def letter (t : Bool) (n : ℕ) : Poly t :=
  linear t (fun x => if x = free n then 1 else 0)
    ((Set.finite_singleton (free n)).subset (by intro x; simp))
    (by intro s i v w; simp)

theorem letter_cf (n : ℕ) (x : Token) :
    (letter t n).cf [x] = if x = free n then 1 else 0 := rfl

theorem letter_inj (t : Bool) : Function.Injective (letter t) := by
  intro n m h
  have e := congrArg (fun p => p.cf [free n]) h
  simpa [letter_cf] using e

theorem letter_height (t : Bool) (n : ℕ) : ht (letter t n) = 2 := by
  apply Nat.le_antisymm
  · apply mass_bound
    intro a ha
    obtain ⟨x,rfl,_⟩ := degreeOne_ne ha
    exact Nat.le_refl _
  · exact mass_of (a := [free n]) (by simp [letter_cf])

def mark (t : Bool) : Marking (Poly t) where
  marked f := f.cf [] = 0
  flip f := by
    rw [add_cf, one_nil, CharTwo.add_eq_zero]
    rcases bit (f.cf []) with e|e <;> simp [e]

instance : Infinite (Poly t) := Infinite.of_injective (letter t) (letter_inj t)

instance : Infinite (mark t).Basis :=
  (mark t).infinite (letter t) (letter_inj t) (letter_height t) (fun _ => rfl)

theorem same_multiplication :
    ∃ f : Poly false ≃* Poly true, ∀ x, f (x+1) = f x + 1 :=
  Marking.correspond (mark false) (mark true)

/-- The coordinates used in the rectangular factorization. -/
def coordinate (s : Bool) (i : Tag) (k : Fin 3) : Token → F
  | .free _ => 0
  | .vec r j v => if r = s ∧ j = i then v k else 0

def variableAt (t s : Bool) (i : Tag) (k : Fin 3) : Poly t :=
  linear t (coordinate s i k)
    (by
      apply (Set.finite_range (vec s i)).subset
      rintro (n|⟨r,j,v⟩) h
      · exact (h rfl).elim
      · change coordinate s i k (vec r j v) ≠ 0 at h
        rw [coordinate] at h
        split at h
        · next e => exact ⟨v, by rw [e.1,e.2]⟩
        · exact (h rfl).elim)
    (by
      intro r j v w
      by_cases e : r = s ∧ j = i <;> simp [coordinate,e])

theorem variableAt_cf (s : Bool) (i : Tag) (k : Fin 3) (x : Token) :
    (variableAt t s i k).cf [x] = coordinate s i k x := rfl

theorem variableAt_ne {a : Word} {s : Bool} {i : Tag} {k : Fin 3}
    (h : (variableAt t s i k).cf a ≠ 0) :
    ∃ v, a = [vec s i v] := by
  obtain ⟨x,rfl,hx⟩ := degreeOne_ne (f := coordinate s i k) h
  rcases x with n|⟨r,j,v⟩
  · exact (hx rfl).elim
  · rw [coordinate] at hx
    split at hx
    · next e => exact ⟨v, by rw [e.1,e.2]⟩
    · exact (hx rfl).elim

theorem variableAt_bound (t s : Bool) (i : Tag) (k : Fin 3) :
    (variableAt t s i k).Bounded 1 := by
  intro a ha
  obtain ⟨_,rfl⟩ := variableAt_ne ha
  exact Nat.le_refl _

end Poly
end Malcev.Words
