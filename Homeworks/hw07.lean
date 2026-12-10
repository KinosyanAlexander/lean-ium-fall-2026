section hw
  #print Function.LeftInverse
  #print Function.Surjective
  noncomputable example {f : α → β} (hf : Function.Surjective f) :
      {g : β → α // Function.RightInverse g f} := by
      let g b : {a // f a = b} := Classical.choice (let ⟨a, pa⟩ := hf b; ⟨⟨a, pa⟩⟩)
      exists λ b ↦ (g b).val
      intro b; simp only
      exact (g b).property

  -- вспомогательное
  theorem nonempty_equiv (α : Type) : Nonempty α ↔ ∃ _ : α, True :=
  ⟨λ ⟨x⟩ ↦ ⟨x, trivial⟩, λ ⟨x, _⟩ ↦ ⟨x⟩⟩

  def choice_from_surjective_right_inverse {α : Type}
      (h : ∀ {α β : Type}  {f : α → β}, Function.Surjective f →
          {g : β → α // Function.RightInverse g f}) :
      Nonempty α → α :=

    let f : α → { x : Unit // Nonempty α} := λ x ↦ ⟨(), ⟨x⟩⟩
    have hf : Function.Surjective f := λ ⟨(), ⟨x⟩⟩ ↦ ⟨x, by rfl⟩ -- более наглядно: by intro ⟨(), _⟩; simp only; rwa [←nonempty_equiv], но в rwa используется [propext]
    have ⟨g, _⟩ := h hf
    let choice : Nonempty α → α := λ hn ↦ g ⟨(), hn⟩
    choice

  /--
  info: 'choice_from_surjective_right_inverse' does not depend on any axioms
  -/
  #guard_msgs in
  #print axioms choice_from_surjective_right_inverse


  inductive step : List Bool → List Bool → Prop where
  | cancel (u v : List Bool) : step (u ++ false :: true :: v) (u ++ v)

  def B : Type := Quot step
  def mkB (a : List Bool) : B := Quot.mk step a

  -- Equivalence class of empty list is 1
  instance : OfNat B 1 where
    ofNat := mkB []

  theorem oneB_eq : 1 = mkB [] := rfl

  -- Lift list contactenation to B
  instance : Mul B where
    mul :=
      let aux u := Quot.lift (r := step) (λ v ↦ Quot.mk step (u ++ v)) (by
        intro a b hab
        induction hab
        case cancel u' v' =>
          apply Quot.sound
          rw [←List.append_assoc, ←List.append_assoc]
          exact step.cancel (u ++ u') (v')
      )
      Quot.lift (r := step) aux (by
      intro a b hab
      apply funext
      apply Quot.ind; intro
      simp only [aux]
      apply Quot.sound
      induction hab
      case cancel => simp [step.cancel]
      )

  theorem mk_simp a : Quot.mk step a = mkB a := rfl
  theorem mul_simp : mkB a * mkB b = mkB (a ++ b) := rfl
  attribute [local simp] mk_simp
  attribute [local simp] mul_simp
  attribute [local simp] oneB_eq

  theorem mulB_assoc (x y z : B) : (x * y) * z = x * (y * z) := by
    revert z; apply Quot.ind
    revert y; apply Quot.ind
    revert x; apply Quot.ind
    simp

  theorem one_mul_right (x : B) : x * 1 = x := by
    revert x; apply Quot.ind; simp

  theorem one_mul_left (x : B) : 1 * x = x := by
    revert x; apply Quot.ind; simp

  def L : B := mkB [false]
  def R : B := mkB [true]

  theorem LR_cancel : L * R = 1 := by
    have ft_cancel : mkB [false, true] = 1 := by
      apply Quot.sound
      exact step.cancel [] []
    simp [L, R, ft_cancel]

  def actListBool (a : List Bool) (n : Nat) : Nat :=
    match a with
    | .nil => n
    | x :: xs =>
      match x with
      | true => actListBool xs n.pred
      | false => actListBool xs n.succ

  theorem concat_act u v : actListBool (u ++ v) = actListBool v ∘ actListBool u := by
    induction u
    case nil => rfl
    case cons x xs ih =>
      simp only [List.cons_append, actListBool]
      cases x <;> simp only [ih] <;> funext <;> simp

  def actB : B → Nat → Nat := Quot.lift actListBool (by
    intro _ _ h
    induction h
    case cancel u v =>
    have ft_act_cancel (a : List Bool) : actListBool (false :: true :: a) = actListBool a := by simp [actListBool]
    simp [ft_act_cancel, concat_act]
    )

  theorem actB_lift (a : List Bool) : actB (mkB a) = actListBool a := rfl

  theorem mulB_act : ∀ (a b : B), actB (a * b) = actB b ∘ actB a := by
    apply Quot.ind; intro a
    apply Quot.ind; intro b
    simp [actB_lift, concat_act]

  example : R * L ≠ 1 := by
    rw [R, L, mul_simp]
    intro h
    have h := congrArg actB h
    have h_one : actB 1 = id := by simp [actB_lift, actListBool, funext_iff]
    rw [actB_lift, h_one, concat_act] at h
    simp [actListBool, funext_iff] at h
    have h' := h 0; revert h'
    simp

  instance : Pow B Nat where
    pow :=
      let rec pow' b
        | 0     => 1
        | n + 1 => (pow' b n) * b
      pow'

  theorem pow_succ (b : B) (n : Nat) : b ^ (n + 1) = b ^ n * b := rfl
  theorem pow_zero (b : B) : b ^ 0 = 1 := rfl
  theorem pow_self_com (b : B) (k : Nat) : b ^ k * b = b * b ^ k := by
          induction k
          case zero => simp only [pow_zero, one_mul_left, one_mul_right]
          case succ k ihk => rw [pow_succ, ihk, mulB_assoc, ←ihk, ←pow_succ]

  example : ∀ (x : B), ∃ m n : Nat, x = R ^ m * L ^ n := by
    apply Quot.ind
    intro a; induction a
    case nil => exists 0, 0
    case cons x xs ih =>
      have ⟨m, n, ih⟩ := ih
      rw [mk_simp] at ih
      cases x
      case true =>
        exists (m + 1), n
        have true_mul a : mkB (true :: a) = R * mkB a := by simp [R, mul_simp]
        rw [mk_simp, true_mul, ih, ←mulB_assoc]
        rw [←pow_self_com, pow_succ]
      case false =>
        have false_mul a : mkB (false :: a) = L * mkB a := by simp [L, mul_simp]
        rw [mk_simp, false_mul, ih, ←mulB_assoc]
        cases m
        case zero =>
          exists 0, n + 1
          rw [pow_zero, one_mul_right, one_mul_left, pow_succ, pow_self_com]
        case succ m =>
          exists m, n
          rw [pow_succ, pow_self_com, ←mulB_assoc, LR_cancel, one_mul_left]

  theorem r_pow_act (k : Nat) : actB (R ^ k) = (λ x ↦ x - k) := by
    induction k
    case zero => rfl
    case succ k ih =>
      have hR : actB R = (λ x ↦ x - 1) := rfl
      rw [pow_succ, mulB_act, ih, hR]
      rfl

  theorem l_pow_act (k : Nat) : actB (L ^ k) = (λ x ↦ x + k) := by
    induction k
    case zero => rfl
    case succ k ih =>
      have hL : actB L = (λ x ↦ x + 1) := rfl
      rw [pow_succ, mulB_act, ih, hL]
      rfl

  example (m n m' n' : Nat) :
      R ^ m * L ^ n = R ^ m' * L ^ n' →
      m = m' ∧ n = n' := by
    intro h
    have nform_act m n : actB (R^m * L^n) = (λ x ↦ x - m + n) := by
      rw [mulB_act, r_pow_act, l_pow_act]
      rfl
    have h := congrArg actB h
    simp only [nform_act] at h
    let ev {α β} (x : α) (f : α → β) := f x
    have ev_val {α β} (x : α) (f : α → β) : (ev x f) = (f x) := rfl
    have hn := congrArg (ev 0) h
    simp only [ev_val, Nat.zero_le, Nat.sub_eq_zero_of_le, Nat.zero_add] at hn
    have hm₀ := congrArg (ev m) h
    have hm₁ := congrArg (ev m') h
    simp only [ev_val, hn, Nat.sub_self, Nat.zero_add, Nat.right_eq_add, Nat.add_eq_right] at hm₀ hm₁
    have hm : m = m' := by omega
    exact ⟨hm, hn⟩

end hw
