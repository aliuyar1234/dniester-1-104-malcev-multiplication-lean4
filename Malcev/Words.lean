module
public import Malcev.Height
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Chain
public import Mathlib.Data.ZMod.Basic

/-!
# A language with a local orthogonality rule

With the rule off we obtain an algebra of ordinary word polynomials.
With the rule on we retain only certain words. Every factor of a legal
word is legal, so restriction respects the convolution identities.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words

abbrev F := ZMod 2
abbrev V := Fin 3 → F
abbrev Tag := Fin 4

theorem bit (x : F) : x = 0 ∨ x = 1 := by
  exact (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) x

theorem bit_one {x : F} (h : x ≠ 0) : x = 1 := (bit x).resolve_left h

abbrev Token := ℕ ⊕ (Bool × Tag × V)

namespace Token

@[match_pattern, simp] abbrev free (n : ℕ) : Token := .inl n
@[match_pattern, simp] abbrev vec (side : Bool) (i : Tag) (v : V) : Token :=
  .inr (side,i,v)

end Token

open Token

abbrev U := vec true
abbrev W := vec false
abbrev Word := List Token
abbrev Series := Word → F

def join (t : Bool) : Token → Token → Prop
  | .vec true i v, .vec false j w => t = true → i ≠ j → v ⬝ᵥ w = 0
  | _, _ => True

abbrev Legal (t : Bool) (a : Word) := List.IsChain (join t) a

variable {t : Bool} {a b c : Word} {i j : Tag} {v w : V}

theorem join_U (t : Bool) (x : Token) (i : Tag) (v : V) : join t x (U i v) := by
  rcases x with n|⟨(_|_),j,w⟩ <;> trivial

theorem join_W (t : Bool) (j : Tag) (w : V) (x : Token) : join t (W j w) x := by
  rcases x with n|⟨(_|_),i,v⟩ <;> trivial

theorem end_U (h : Legal t a) (i : Tag) (v : V) : Legal t (a ++ [U i v]) := by
  apply h.append (.singleton _)
  intro x _ y hy
  have : U i v = y := by simpa using hy
  exact this ▸ join_U t x i v

theorem start_W (h : Legal t b) (j : Tag) (w : V) : Legal t (W j w :: b) :=
  List.isChain_cons.mpr ⟨fun _ _ => join_W _ _ _ _,h⟩

theorem bridge (ha : Legal t a) (hb : Legal t b) (h : v ⬝ᵥ w = 0) :
    Legal t ((a ++ [U i v]) ++ W j w :: b) := by
  rw [List.append_assoc, List.singleton_append]
  exact List.isChain_append_cons_cons.mpr ⟨end_U ha i v, fun _ _ => h, start_W hb j w⟩

theorem legal_false (a : Word) : Legal false a := by
  induction a with
  | nil => exact .nil
  | cons x a ih =>
    refine List.isChain_cons.mpr ⟨?_,ih⟩
    intro y _
    rcases x with n|⟨(_|_),i,v⟩ <;> rcases y with m|⟨(_|_),j,w⟩ <;> simp [join]

theorem boundary (ha : Legal t a) (hb : Legal t b) (h : ¬ Legal t (a ++ b)) :
    ∃ d e i j v w, a = d ++ [U i v] ∧ b = W j w :: e := by
  rcases List.eq_nil_or_concat a with rfl|⟨d,x,rfl⟩
  · exact (h hb).elim
  rw [List.concat_eq_append] at *
  cases b with
  | nil => exact (h (by simpa using ha)).elim
  | cons y e =>
    rw [List.append_assoc, List.singleton_append, Legal,
      List.isChain_append_cons_cons] at h
    have hn : ¬ join t x y := fun he => h ⟨ha,he,hb⟩
    rcases x with n|⟨(_|_),i,v⟩ <;> rcases y with m|⟨(_|_),j,w⟩ <;>
      first | exact (hn trivial).elim | exact ⟨d,e,i,j,v,w,rfl,rfl⟩

theorem legal_chain (ha : Legal t (a++b)) (hb : Legal t (b++c)) (hn : b ≠ []) :
    Legal t ((a++b)++c) := by
  cases b with
  | nil => exact (hn rfl).elim
  | cons x b =>
    rw [List.append_assoc, List.cons_append, Legal, List.isChain_split]
    exact ⟨(List.isChain_split.mp ha).1,hb⟩

/-- Restricted linearity holds for every internal variation for which
all three words are legal. -/
def LinearOn (t : Bool) (f : Series) : Prop :=
  ∀ (a b : Word) (s : Bool) (i : Tag) (v w : V),
    Legal t (a ++ vec s i v :: b) →
    Legal t (a ++ vec s i w :: b) →
    Legal t (a ++ vec s i (v+w) :: b) →
    f (a ++ vec s i (v+w) :: b) = f (a ++ vec s i v :: b) + f (a ++ vec s i w :: b)

end Malcev.Words
