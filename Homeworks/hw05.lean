section hw
  -- Define sumTo n k := 1 + ... + n
  def sumTo (n : Nat) : Nat :=
    match n with
    | Nat.zero    => 0
    | Nat.succ n' => (sumTo n') + n

  theorem gauss :
      ∀ n : Nat, 2 * sumTo n = n * (n + 1) := by
    intro n
    induction n
    case zero => rw [sumTo]
    case succ a ih =>
      rw [sumTo]
      rw [Nat.left_distrib, ih]
      rw [Nat.add_assoc]
      rw [← Nat.right_distrib]
      rw [Nat.mul_comm]


  /- Вспомогательные леммы. -/
  theorem dn_le_exp n : 2 * n ≤ 2^n := by
    induction n
    case zero => simp
    case succ n' ih =>
      rw [Nat.pow_add, Nat.pow_one, Nat.mul_two]
      cases n'
      case zero => simp
      case succ n'' =>
        have h1 : 2 ≤ 2^(n'' + 1) := by omega
        exact Nat.add_le_add ih h1

  theorem n_le_exp n : n ≤ 2^n :=
    calc
      n ≤ 2 * n := by omega
      _ ≤ 2 ^ n := dn_le_exp n

  theorem lin_le_exp :
    ∀ C, ∃ M, ∀ m, M ≤ m → C * m ≤ 2^m := by
    intro C
    let M := 2 * C
    exists M; intro m hm
    induction m
    case zero => simp
    case succ m ih =>
      if h : M ≤ m then
        have h₁ := ih h
        rw [Nat.pow_add, Nat.mul_two, Nat.left_distrib, Nat.mul_one]
        have h₂ : C ≤ 2^m :=
          calc
            C ≤ M := by omega
            M ≤ m := h
            m ≤ 2^m := n_le_exp m
        exact Nat.add_le_add h₁ h₂
      else
        have hm₂ : m + 1 = M := by omega
        rw [hm₂]
        have h₁ : C ≤ 2^C := n_le_exp C
        have h₂ : M ≤ 2^C := dn_le_exp C
        have h := Nat.mul_le_mul h₁ h₂
        rw [←Nat.pow_add, ←Nat.mul_two, Nat.mul_comm C 2] at h
        exact h

  /- Конец вспомогательных лемм. -/

  theorem exp_growth :
      ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → n^k ≤ 2^n := by
    intro k
    induction k
    case zero =>
      exists 0
      intro n _
      rw [Nat.pow_zero, @Nat.succ_le_iff, @Nat.pow_pos_iff]
      simp
    case succ k ih =>
      have ⟨Nₖ, ih⟩ := ih
      let ⟨M, hM⟩ := lin_le_exp (2^(k+3))
      let N := 2 * Nₖ + 2 * M + 2
      exists N
      intro n hn
      let m := n / 2
      have hm₀ : (M ≤ m) ∧ (Nₖ ≤ m) := by omega
      have hm₁ : (2 * m ≤ n) ∧ (n ≤ 2 * (m + 1)) := by omega
      calc
        n ^ (k+1) ≤ (2 * (m + 1)) ^ (k+1) :=
          Nat.pow_le_pow_left hm₁.2 (k+1)
        _ = 2 ^ (k + 1) * (m + 1) * (m + 1)^k := by
          rw [Nat.mul_pow, Nat.pow_add (m+1), Nat.mul_assoc, Nat.mul_comm (m+1)]; simp
        _ ≤ 2 ^ (m - 1) * 2 ^ (m + 1) := by
          apply Nat.mul_le_mul
          case h₁ =>
            apply Nat.le_of_mul_le_mul_left (c := 2^2)
            case hc => simp
            case h =>
              rw [←Nat.mul_assoc, ←Nat.pow_add, ←Nat.add_assoc, Nat.add_comm 2]
              rw [←Nat.pow_add, Nat.add_assoc]; simp only [Nat.reduceAdd];
              have h' : 2 + (m - 1) = m + 1 := by
                rw [Nat.add_comm, ←Nat.pred_eq_succ_iff.1]
                simp only [Nat.add_one_sub_one]
                rw [Nat.sub_one_add_one]
                omega
              rw [h']
              have h'' : M ≤ (m + 1) := by omega
              exact hM (m + 1) h''
          case h₂ =>
            have h'' : Nₖ ≤ (m + 1) := by omega
            exact ih (m + 1) h''
        _ = 2 ^ (2 * m) := by
          rw [←Nat.pow_add, ←Nat.add_assoc, Nat.add_comm (m - 1)]
          rw [Nat.add_assoc, Nat.sub_one_add_one, ←Nat.two_mul]
          omega
        _ ≤ 2 ^ n := by
          apply Nat.pow_le_pow_right
          case hx => simp
          exact hm₁.1 -- всё!!!!!

  -- Might be useful:
  #check Nat.mul_mod_right
  #check Nat.mul_mod
  #check Nat.dvd_of_mod_eq_zero
  #check Nat.mod_two_eq_zero_or_one
  #check Nat.strongRecOn

  theorem sqrtTwoStep :
      ∀ a b : Nat,
      a ^ 2 = 2 * b ^ 2 →
      ∃ c : Nat, a = 2 * c ∧ b ^ 2 = 2 * c ^ 2 := by
    intro a b h_ab
    have ha_mod : a % 2 = 0 :=
      calc
        a % 2 = a ^ 2 % 2 := by
          rw [Nat.pow_two, Nat.mul_mod]
          cases Nat.mod_two_eq_zero_or_one a
          case inl h => rw [h]
          case inr h => rw [h]
        _ = 2 * b ^ 2 % 2 := by rw [h_ab]
        _ = 0 := by rw [Nat.mul_mod_right 2]
    have ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero ha_mod
    exists c
    constructor
    case left => exact hc
    case right =>
      apply Nat.eq_of_mul_eq_mul_left (n := 2) (by decide)
      rw [←h_ab, hc, ←Nat.mul_assoc, Nat.pow_two, Nat.pow_two]
      rw [Nat.mul_left_comm]
      simp only [Nat.mul_assoc]


  theorem sqrtTwoIrrational: ∀ a b : Nat, 0 < b → a^2 ≠ 2 * b^2 := by
    let motive a := ∀ b, 0 < b → a^2 ≠ 2 * b^2

    let ind a : (∀ b, b < a → motive b) → motive a := by
      intro h b hb₀ hab
      have h_ba : b < a := by
        rw [@Nat.lt_iff_le_and_ne]
        constructor
        case left =>
          rw [←Nat.pow_le_pow_iff_left (n := 2) (by decide)]
          calc
            _ ≤ 2 * b ^ 2 := by omega
            _ = a ^ 2 := by rw [←hab]
        case right =>
          intro h_eq_ab
          rw [←h_eq_ab, Nat.pow_two, ←Nat.mul_assoc] at hab
          rw [Nat.mul_left_inj (by omega), Nat.mul_comm, Nat.mul_two] at hab
          omega
      have h₁ : ∀ c, 0 < c → b^2 ≠ 2 * c^2 := h b h_ba
      have ⟨c, _, h₂⟩ := sqrtTwoStep a b hab
      revert h₂
      apply h₁ c
      omega

    intro a
    exact Nat.strongRecOn a ind

end hw
