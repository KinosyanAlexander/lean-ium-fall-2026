import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Order


abbrev LSet (L X : Type*) [Order.Frame L] := X → L
abbrev OrdinarySet := LSet Prop
abbrev LFamily (L X : Type*) [Order.Frame L] := LSet L (LSet L X)

namespace LSet
variable {X L : Type*} [Order.Frame L]

@[simp]
def ι (α : L) : LSet L X := λ _ ↦ α
theorem ι_inf {α β : L} :
  (ι (α ⊓ β) : LSet L X) = (ι α) ⊓ (ι β) := rfl

-- scoped instance : SMul L (LSet L X) where
--   smul α A := ι α ⊓ A
-- не стал так делать, так как могут пойти конфликты,
-- если на конкретном L уже есть скалярное произведение.
@[simp]
def Lsmul (α : L) (A : LSet L X) := ι α ⊓ A
scoped infixr:73 " •ᴸ " => Lsmul
-- #check False •ᴸ (λ _ ↦ True)

section Family
variable {ϕ ψ : LFamily L X}

-- Объединение L-семейства естественно продолжает классическое определение.
def familyUnion (ϕ : LFamily L X) : LSet L X :=
  λ x ↦ ⨆ A : LSet L X, (ϕ A) ⊓ (A x)
scoped prefix:75 "⋃ᶠ " => familyUnion

theorem union_of_meet (h : ∀ A B : LSet L X, ϕ A ⊓ ψ B ≤ (ϕ ⊓ ψ) (A ⊓ B)) :
    ⋃ᶠ (ϕ ⊓ ψ) = (⋃ᶠ ϕ) ⊓ (⋃ᶠ ψ) := by
  funext x
  apply ge_antisymm <;> simp only [familyUnion, Pi.inf_apply, inf_iSup_eq, iSup_inf_eq]
  · simp only [iSup_le_iff]; intro B A
    calc
      _ ≤ ((ϕ ⊓ ψ) (A ⊓ B)) ⊓ (A x ⊓ B x) := by order [h A B]
      _ ≤ _ := le_iSup_of_le (A ⊓ B) (by simp)
  · apply iSup_mono; intro A
    -- have h' : ϕ A ⊓ ψ A ⊓ A x ≤ ϕ A ⊓ A x ⊓ (ψ A ⊓ A x) := by
      -- rw [←inf_comm (A x) (ψ A), ←inf_assoc, inf_assoc (ϕ A) (A x), inf_idem]
      -- rw [inf_assoc, inf_comm (ψ A), ←inf_assoc] -- а потом я узнал о тактике order...
    exact le_iSup_of_le A (by order)

theorem familyUnion_mono (h : ϕ ≤ ψ) : ⋃ᶠ ϕ ≤ ⋃ᶠ ψ := by
  intro x; apply iSup_mono
  intro A; order [h A]

theorem familyUnion_as_iSup : ⋃ᶠ ϕ = ⨆ A, ϕ A •ᴸ A := by
  unfold familyUnion; funext x; unfold Lsmul
  simp

-- Useful examples of LFamilies
variable {A B : LSet L X}

@[simp]
def infOf (A : LSet L X) := ⨅ x : X, A x
scoped prefix:75 "⋀ " => infOf
theorem infOf_inf  : ⋀ A ⊓ ⋀ B = ⋀ (A ⊓ B) := by simp [Pi.inf_apply, iInf_inf_eq]
theorem infOf_mono : A ≤ B → ⋀ A ≤ ⋀ B      := by intro h; simp [iInf_mono h]
theorem infOf_le x : ⋀ A ≤ A x              := by simp [iInf_le]

@[simp]
def supOf (A : LSet L X) := ⨆ x : X, A x
scoped prefix:75 "⋁ " => supOf
theorem supOf_sup  : ⋁ A ⊔ ⋁ B = ⋁ (A ⊔ B) := by simp [Pi.sup_apply, iSup_sup_eq]
theorem supOf_mono (h : A ≤ B) : ⋁ A ≤ ⋁ B  := by simp [iSup_mono h]
theorem supOf_le x : A x ≤ ⋁ A              := by simp [le_iSup]

end Family

-- Нечеткое отношение включения S.
@[simp]
def S (A B : LSet L X) := ⋀ (A ⇨ B)

section S
variable {A B C D: LSet L X} {α : L} {x : X}

theorem S_refl : S A A = ⊤ := by apply ge_antisymm <;> simp [S]

theorem S_trans : S A B ⊓ S B C ≤ S A C := by
  unfold S; rw [infOf_inf]; apply infOf_mono
  exact himp_triangle A B C

theorem S_right_mono (h : B ≤ C) : S A B ≤ S A C := by
  unfold S; apply infOf_mono; gcongr

theorem S_le_right_iSup {ι : Type*} (f : ι → LSet L X) (i : ι):
  S B (f i) ≤ S B (⨆ i, f i) := S_right_mono (le_iSup f i)

theorem S_right_inf : S A (B ⊓ C) = S A B ⊓ S A C := by
  unfold S; rw [infOf_inf, himp_inf_distrib]

theorem S_left_antimono (h : C ≤ B) : S B A ≤ S C A := by
  unfold S; apply infOf_mono; gcongr

theorem S_inf_le : S C A ⊓ S D B ≤ S (C ⊓ D) (A ⊓ B) := by
  rw [S_right_inf]
  gcongr <;> (apply S_left_antimono; order)

theorem S_le : ι (S B A) ≤ (B ⇨ A) := by
  intro x; exact infOf_le x

theorem S_mp : S B A •ᴸ B ≤ A := by
  simp only [Lsmul, ←le_himp_iff, S_le]

theorem S_mp_apply : S B A ⊓ B x ≤ A x := by
  simp only [←le_himp_iff, S, ←Pi.himp_apply, infOf_le]

theorem scalar_le_S_right_scalar : α ≤ S A (ι α) := by simp [S]

theorem S_top_right : S A ⊤ = ⊤ := by simp [S]

end S

end LSet
