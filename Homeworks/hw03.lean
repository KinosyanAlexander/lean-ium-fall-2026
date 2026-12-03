section hw
  example : ∀ p q : Prop, p ∧ q ↔ ∀ r : Prop, (p → q → r) → r := by
    intro p q
    constructor
    · intro ⟨hp, hq⟩ r pqr
      exact pqr hp hq
    · intro Qr
      constructor
      · apply Qr p
        exact λ x _ ↦ x
      · apply Qr q
        exact λ _ x ↦ x


  example : ∀ p q : Prop, p ∨ q ↔ ∀ r : Prop, (p → r) → (q → r) → r := by
    intro p q
    constructor
    · intro h r hpr hpq
      cases h
      case inl => apply hpr; assumption
      case inr => apply hpq; assumption
    · intro Qr
      have h := Qr (p ∨ q)
      exact h Or.inl Or.inr

  example {α : Type} {P : α → Prop} :
  (∃ x : α, P x) ↔ ∀ r : Prop, (∀ x : α, P x → r) → r := by
    constructor
    · intro ⟨x, hP⟩ r Q
      exact Q x hP
    · intro Q; apply Q
      intro x hP
      exists x

  theorem knaster_tarski {α}
    (R : α → α → Prop)
    (trans : ∀ x y z : α, R x y → R y z → R x z)
    (inf : ∀ P : α → Prop, ∃ m : α,
      (∀ x : α, P x → R m x) ∧
      (∀ z : α, (∀ x : α, P x → R z x) → R z m))
    (f : α → α)
    (mono : ∀ x y : α, R x y → R (f x) (f y)) :
    ∃ p : α, R (f p) p ∧ R p (f p) := by
    let P x := R (f x) x
    have ⟨p, hPlb, hPinf⟩ := inf P
    have h x hPx := trans (f p) (f x) x (mono p x (hPlb x hPx)) hPx
    have fple : R (f p) p := hPinf (f p) h
    have fpgt : R p (f p) := hPlb (f p) (mono (f p) p fple)
    exists p


  /-- Explain what this theorem means --/
  theorem girard
    (π : (Type → Type) → Type)
    (Λ : ∀ {X : Type → Type}, ((α : Type) → X α) → π X)
    (ε : ∀ {X : Type → Type}, π X → (α : Type) → X α)
    (β : ∀ {X : Type → Type} (f : (α : Type) → X α) (α : Type),
      ∀ (P : X α → Prop), P (ε (Λ f) α) ↔ P (f α))
    : False :=
    sorry
end hw
