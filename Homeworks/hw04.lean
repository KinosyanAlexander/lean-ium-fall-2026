section hw
  abbrev Var := Nat

  /- Define the type of propositional formulas:
    if φ and ψ are formulas, so are φ → ψ -/
  inductive Form : Type where
  | p : Var → Form
  | imp : Form → Form → Form
  -- | neg : Form → Form

  /- Define a boolean evaluation of a formula -/
  def eval (v : Var → Bool) (φ : Form) : Bool :=
    match φ with
    | Form.p n => v n
    | Form.imp ψ₁ ψ₂ => !(eval v ψ₁) || (eval v ψ₂)

  /- Define an interpretation of a formula as Prop -/
  def interp (v : Var → Prop) (φ : Form) : Prop :=
    match φ with
    | Form.p n => v n
    | Form.imp ψ₁ ψ₂ => (interp v ψ₁) → (interp v ψ₂)

  /- Вспомогательная лемма: связь interp и eval. -/
  theorem transition v φ : interp (λ n ↦ v n = true) φ ↔ (eval v φ = true) := by
    induction φ
    case p n => rfl
    case imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [interp, eval]
      rw [ih₁, ih₂]
      cases eval v ψ₁ <;> cases eval v ψ₂ <;> simp

  /- If every interpretation of a formula is provable,
    than formula is tautological -/
  theorem correct (φ : Form) :
    (∀ (v : Var → Prop), interp v φ) →
    (∀ (v : Var → Bool), eval v φ = true) := by
    intro h v
    apply (transition v φ).1
    exact h (λ n ↦ v n = true)

  /- Аналогичная вспомогательная лемма. -/
  theorem transition'
    (φ : Form) (v : Var → Prop)
    (decide : Prop → Bool)
    (h : ∀ p : Prop, p ↔ decide p = true) :
      interp v φ ↔ eval (λ n ↦ decide (v n)) φ := by
    induction φ
    case p n =>
      simp only [eval, interp]
      rw [←h (v n)]
    case imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [interp, eval]
      rw [ih₁, ih₂]
      let v' := λ n ↦ decide (v n)
      cases eval v' ψ₁ <;> cases eval v' ψ₂ <;> simp

  /- Prove the other direction in classical logic -/
  theorem complete
    (φ : Form)
    (decide : Prop → Bool)
    (h : ∀ p : Prop, p ↔ decide p = true) :
      (∀ (v : Var → Bool), eval v φ = true) →
      (∀ (v : Var → Prop), interp v φ) := by
    intro h' v
    apply (transition' φ v decide h).2
    let v' := λ n ↦ decide (v n)
    exact h' v'

end hw
