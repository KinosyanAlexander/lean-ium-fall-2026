import Fuzzy.LSet

open LSet

structure LTopology (L X : Type*) [Order.Frame L] where
  toFun : LFamily L X

  map_top' : toFun ⊤ = ⊤
  map_bot' : toFun ⊥ = ⊤
  map_inf' : ∀ A B, toFun A ⊓ toFun B ≤ toFun (A ⊓ B)
  map_sup' : ∀ s, ⨅ A ∈ s, toFun A ≤ toFun (sSup s)

instance {X L : Type*} [Order.Frame L] : FunLike (LTopology L X) (LSet L X) L where
  coe := λ τ ↦ τ.toFun
  coe_injective := by
    intro τ₁ τ₂ h
    induction τ₁; induction τ₂
    simp only at h
    simp [h]


namespace LTopology
variable {L X : Type*} [Order.Frame L] (τ : LTopology L X) (A B : LSet L X)

theorem map_top : τ ⊤ = ⊤                := τ.map_top'
theorem map_bot : τ ⊥ = ⊤                := τ.map_bot'
theorem map_inf : τ A ⊓ τ B ≤ τ (A ⊓ B)  := τ.map_inf' A B
theorem map_sup : ∀ s, ⨅ A ∈ s, τ A ≤ τ (sSup s) := τ.map_sup'


-- @[scoped simp]
def inner := λ B ↦ τ B ⊓ S B A
scoped infixr:75 "ⁱ " => inner

@[simp] theorem inner_apply : (τⁱ A) B = τ B ⊓ S B A := rfl
theorem inner_top_top : (τⁱ ⊤) ⊤ = ⊤ := by simp [map_top]
theorem inner_inf : τⁱ (A ⊓ B) = τⁱ A ⊓ τⁱ B := by
  funext
  simp only [Pi.inf_apply, inner_apply, S_right_inf]
  order


@[scoped simp]
def interior := ⋃ᶠ τⁱ A
scoped infixr:75 " ↓ⁱ " => interior

-- Аксиомы внутренности S4:

-- Дает правило Nec: ⊢ ϕ => ⊢ □ ϕ
theorem interior_top : τ ↓ⁱ ⊤ = ⊤ := by
  rw [interior]; unfold familyUnion; funext x
  apply le_antisymm
  · simp
  · rw [Pi.top_apply]
    apply le_iSup_of_le ⊤
    simp [map_top]

-- Нормальность: □(p ∧ q) ↔ □p ∧ □q
theorem interior_inf : τ ↓ⁱ (A ⊓ B) = τ ↓ⁱ A ⊓ τ ↓ⁱ B := by
  simp only [interior]
  have h C D := calc
    (τⁱ A) C ⊓ (τⁱ B) D = (τ C ⊓ τ D) ⊓ (S C A ⊓ S D B) := by
      simp only [inner]; order
    _ ≤ τ (C ⊓ D) ⊓ S (C ⊓ D) (A ⊓ B) := by
      gcongr
      · exact τ.map_inf C D
      · exact S_inf_le
    _ = (τⁱ A ⊓ τⁱ B) (C ⊓ D) := by
      simp only [Pi.inf_apply, inner_apply, S_right_inf]; order
  rw [inner_inf, union_of_meet h]

-- T : □p → p
theorem interior_le : τ ↓ⁱ A ≤ A := by
  unfold interior inner familyUnion; intro x
  simp only [iSup_le_iff]; intro B
  rw [inf_assoc, ←inf_top_eq (A x), inf_comm (A x)]
  gcongr
  · order
  · exact S_mp_apply

-- 4 : □p → □□p
theorem interior_le_double_interior : τ ↓ⁱ A ≤ τ ↓ⁱ (τ ↓ⁱ A) := by
  unfold interior
  apply familyUnion_mono
  unfold inner; intro B; simp only
  rw [familyUnion_as_iSup]; simp only [Lsmul]
  apply le_trans
  · calc
      _ ≤ τ B ⊓ τ B ⊓ B.S A ⊓ B.S B := by rw [S_refl]; order
      _ ≤ τ B ⊓ B.S (ι (τ B)) ⊓ B.S (ι (B.S A)) ⊓ B.S B := by
        gcongr <;> exact scalar_le_S_right_scalar
  · calc
      _ = τ B ⊓ (B.S (ι (τ B ⊓ B.S A) ⊓ B)) := by
        simp only [ι_inf, S_right_inf]; order
      _ ≤ _ := by
        gcongr
        exact S_le_right_iSup (λ C ↦ ι (τ C ⊓ C.S A) ⊓ C) B

theorem interior_idemp : τ ↓ⁱ (τ ↓ⁱ A) = τ ↓ⁱ A := by
  apply le_antisymm
  · exact τ.interior_le (τ ↓ⁱ A)
  · exact τ.interior_le_double_interior A

theorem interior_mono (h : A ≤ B) : τ ↓ⁱ A ≤ τ ↓ⁱ B := by
  rw [le_iff_exists_inf]; exists (τ ↓ⁱ A)
  rw [←interior_inf, inf_comm, inf_of_le_left h]

-- K: □(p → q) → (□p → □q)
theorem interior_K : τ ↓ⁱ (A ⇨ B) ≤ τ ↓ⁱ A ⇨ τ ↓ⁱ B := by
  rw [le_himp_iff, ←interior_inf]
  apply interior_mono
  exact himp_inf_le

end LTopology
