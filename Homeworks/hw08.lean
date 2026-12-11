import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
-- добавил импорт ниже, чтобы знать, что π > 3 для последенй задачи
import Mathlib.Analysis.Real.Pi.Bounds

open Filter Topology MeasureTheory

section hw
  -- F(x, y) := x²y / (x⁴ + y²)
  noncomputable def F (p : ℝ × ℝ) : ℝ :=
    p.1 ^ 2 * p.2 / (p.1 ^ 4 + p.2 ^ 2)

  example (a b : ℝ) :
      Tendsto (λ t ↦ F (a * t, b * t)) (𝓝 0) (𝓝 0) := by
    let g t := (a^2 * b / (a^4 * t^2 + b^2)) * t
    have h : (λ t ↦ F (a * t, b * t)) = g := by funext; unfold F; field
    rw [h]
    rcases eq_or_ne b 0 with rfl | hb
    · have h : g = (λ t ↦ 0) := by funext; field
      simp [h]
    · have hc : ContinuousAt g 0 := by
        fun_prop (disch := norm_num [hb])
      have hc := hc.tendsto
      have hg₀ : (g 0) = 0 := by unfold g; simp
      rw [hg₀] at hc
      exact hc


  example : ¬ContinuousAt F (0, 0) := by
    intro hFc

    let f := (λ t : ℝ ↦ (t, t^2))
    have hfc : ContinuousAt f 0 := by fun_prop

    let g := F ∘ f
    have hgc : ContinuousAt g 0 := by
      have h : (f 0) = (0, 0) := by unfold f; norm_num
      rw [←h] at hFc
      exact ContinuousAt.comp hFc hfc

    have hg : g = (λ t ↦ if t = 0 then 0 else 1/2) := by
      funext t; unfold g F f; field
      rcases eq_or_ne t 0 with ht | ht <;> (simp [ht]; try field)
    have hg₀ : g 0 = 0 := by simp [hg]

    unfold ContinuousAt at hgc
    rw [hg₀, Metric.tendsto_nhds_nhds] at hgc
    have ⟨d, hd₀, h⟩ := hgc (1/2) (by norm_num)
    simp only [dist_zero_right, hg, Real.norm_eq_abs] at h
    have hd₁ : |d / 2| < d := by
      rw [abs_lt]; constructor <;> (field [hd₀]; norm_num)
    specialize h hd₁
    have hd₂ : d / 2 ≠ 0 := by linarith
    simp [hd₂] at h

  open Real

  example :
      ¬ ∃ a : ℝ, Tendsto (λ n : ℕ ↦ sin n) atTop (𝓝 a) := by
    intro ⟨a, ha⟩
    rw [Metric.tendsto_atTop] at ha

    have nexists_lemma (x y : ℝ) (hy : 0 ≤ y) (h : 1 ≤ y - x) :
        ∃ n : ℕ, x < n ∧ n ≤ y := by
      exists (Nat.floor y)
      constructor
      · have hlt : y < Nat.floor y + 1 := Nat.lt_floor_add_one y
        linarith
      · exact Nat.floor_le hy

    let kth_arg (θ : ℝ) (k : Nat) := θ + 2 * π * k
    have nexists_lemma₂ k : ∀ θ ≥ 0, ∃ (n : Nat), dist ↑n (kth_arg θ k) ≤ (π / 3) := by
      intro θ ht
      simp only [Real.dist_eq, abs_le]
      let x := -π / 3 + kth_arg θ k
      let y := π / 3 + kth_arg θ k
      have hy : 0 ≤ y := by unfold y kth_arg; nlinarith [Real.pi_pos]
      have h : 1 ≤ y - x :=  by
        unfold x y kth_arg
        nlinarith [Real.pi_gt_three]
      have ⟨n, hxn, hyn⟩ := nexists_lemma x y hy h
      unfold x at hxn; unfold y at hyn
      exists n
      constructor
      · nlinarith [hxn]
      · nlinarith [hyn]

    have hcos (t : ℝ) (ht : |t| ≤ π / 3) : 1 / 2 ≤ cos t := by
      rw [←Real.cos_abs, ←Real.cos_pi_div_three]
      apply Real.antitoneOn_cos
      · exact ⟨by positivity, by linarith [pi_pos]⟩
      · exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      · exact ht

    have nexists_lemma₃ (N : Nat) :  (∃ n ≥ N, sin n ≥ 1/2) ∧ (∃ n ≥ N, sin n ≤ (-1/2)) := by
      have hN₀ : (0 : ℝ) ≤ N := by linarith
      constructor
      · have ⟨n, hn⟩ := nexists_lemma₂ N (π/2) (by linarith [pi_pos])
        simp only [Real.dist_eq, abs_le, kth_arg] at hn
        have hn₀ : n ≥ N := by
          have h : (n : ℝ) ≥ N := by nlinarith [hn.1, pi_gt_three]
          exact_mod_cast h
        refine ⟨n, hn₀, ?_⟩
        rw [←Real.cos_sub_pi_div_two]
        let t := (n - π/2) - N * (2 * π)
        have h : cos (n - π/2) = cos t := by
          unfold t; simp [Real.cos_sub_nat_mul_two_pi (n - π/2) N]
        rw [h]
        apply hcos
        rw [abs_le]; constructor <;> (unfold t; linarith)
      · have ⟨n, hn⟩ := nexists_lemma₂ N (3 * π / 2) (by linarith [pi_pos])
        simp only [Real.dist_eq, abs_le, kth_arg] at hn
        have hn₀ : n ≥ N := by
          have h : (n : ℝ) ≥ N := by nlinarith [hn.1, pi_gt_three]
          exact_mod_cast h
        refine ⟨n, hn₀, ?_⟩
        let t := (n - 3 * π / 2) - N * (2 * π)
        have h : sin n = -cos t := by
          unfold t
          have h' : (n : ℝ) - 3 * π / 2 = (n : ℝ) - π / 2 - π := by ring
          rw [Real.cos_sub_nat_mul_two_pi, h', Real.cos_sub_pi, Real.cos_sub_pi_div_two, neg_neg]
        rw [h]
        have ht : 1 / 2 ≤ cos t := hcos t (by rw [abs_le]; constructor <;> (unfold t; linarith))
        linarith

    -- Собственно, теперь уже само доказательство через эти леммы:
    have ⟨N, hN⟩ := ha (1 / 2) (by norm_num)
    have ⟨⟨n₁, hn₁, hsin₁⟩, ⟨n₂, hn₂, hsin₂⟩⟩ := nexists_lemma₃ N
    have h₁ := hN n₁ hn₁
    have h₂ := hN n₂ hn₂
    rw [Real.dist_eq, abs_lt] at h₁ h₂
    linarith [hsin₁, hsin₂]
end hw
