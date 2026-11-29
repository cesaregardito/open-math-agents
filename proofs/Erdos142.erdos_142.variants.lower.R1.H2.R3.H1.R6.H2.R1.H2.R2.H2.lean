import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Taking differences congruent to one modulo four yields many three-term progressions
but no four-term progressions among numbers avoiding the fourth residue class. -/

open Finset Filter
open scoped Topology

theorem OMA.disproof : ¬ OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R2.H2 := by
  intro step
  obtain ⟨β, hβ, M, hM⟩ := step 3 (by decide) 1 (by norm_num)
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) ^ β)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (hlim.eventually_lt_const (show (0 : ℝ) < 1 / 32 by norm_num))
  let n := max M B
  let K : ℕ := 2 ^ n
  have hN : 2 ^ (n + 5) = 32 * K := by dsimp [K]; rw [pow_add]; omega
  have hhalf : 2 ^ (n + 5 - 1) = 16 * K := by
    rw [show n + 5 - 1 = n + 4 by omega, pow_add]
    dsimp [K]
    omega
  have hNr : (2 : ℝ) ^ (n + 5) = 32 * (K : ℝ) := by exact_mod_cast hN
  have hexp := hB (n + 5) (by dsimp [n]; omega)
  have hweight : (2 : ℝ) ^ (n + 5) * Real.exp (-((n + 5 : ℕ) : ℝ)^β) ≤ K := by
    rw [hNr]
    calc 32 * (K : ℝ) * _ ≤ 32 * (K : ℝ) * (1 / 32) :=
           mul_le_mul_of_nonneg_left hexp.le (by positivity)
         _ = _ := by ring
  let S := (Icc 1 (32 * K)).filter fun x => x % 4 ≠ 3
  let D := (range K).image fun t => 4*t+1
  let A := (range K).image fun t => 4*(t+1)
  have hDcard : D.card = K := by
    dsimp only [D]
    rw [card_image_of_injective _ (fun x y h => by omega), card_range]
  have hAcard : A.card = K := by
    dsimp only [A]
    rw [card_image_of_injective _ (fun x y h => by omega), card_range]
  have hdinfo {d : ℕ} (hd : d ∈ D) : 1 ≤ d ∧ d ≤ 4*K ∧ d % 4 = 1 := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    have := mem_range.mp ht
    exact ⟨by omega, by omega, by omega⟩
  have hthree (d : ℕ) (hd : d ∈ D) :
      K ≤ (S.filter fun a => ∀ i ∈ range 3, a + i*d ∈ S).card := by
    obtain ⟨_, hdle, hdmod⟩ := hdinfo hd
    rw [← hAcard]
    apply card_le_card
    intro a ha
    obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
    have ht' := mem_range.mp ht
    have starts (i : ℕ) (hi : i < 3) : 4*(t+1) + i*d ∈ S := by
      apply mem_filter.mpr
      constructor
      · have hprod := Nat.mul_le_mul_right d (show i ≤ 2 by omega)
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · have hi4 : i < 4 := by omega
        rw [Nat.add_mod, Nat.mul_mod i d, hdmod, Nat.mod_eq_of_lt hi4, Nat.mul_one,
          Nat.mod_eq_of_lt hi4, show 4*(t+1) % 4 = 0 by omega, zero_add, Nat.mod_eq_of_lt hi4]
        omega
    exact mem_filter.mpr ⟨by simpa using starts 0 (by decide), fun i hi => starts i (mem_range.mp hi)⟩
  have hfour (d : ℕ) (hd : d ∈ D) :
      (S.filter fun a => ∀ i ∈ range (3+1), a + i*d ∈ S) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    let i := 3 - a % 4
    have hi : i < 4 := by dsimp [i]; omega
    have hres : a % 4 + i = 3 := by dsimp [i]; omega
    have hhit := (mem_filter.mp ((mem_filter.mp ha).2 i (mem_range.mpr hi))).2
    apply hhit
    rw [Nat.add_mod, Nat.mul_mod i d, (hdinfo hd).2.2, Nat.mod_eq_of_lt hi, Nat.mul_one,
      Nat.mod_eq_of_lt hi, hres]
  have hS : S ⊆ Icc 1 (2^(n+5)) := by rw [hN]; exact filter_subset _ _
  have hD : D ⊆ Icc 1 (2^(n+5-1)) := by
    intro d hd
    rw [hhalf]
    obtain ⟨hl, hu, _⟩ := hdinfo hd
    exact mem_Icc.mpr ⟨hl, by omega⟩
  have hDlo : (1 / 2 : ℝ) * 2^(n+5) * Real.exp (-((n+5 : ℕ) : ℝ)^β) ≤ D.card := by
    rw [hDcard]
    linarith only [hweight, show (0 : ℝ) ≤ K by positivity]
  have h := hM (n+5) (by dsimp [n]; omega) S hS D hD hDlo
    (fun d hd => hweight.trans (by exact_mod_cast hthree d hd))
  have hzero : (∑ d ∈ D, (S.filter fun a => ∀ i ∈ range (3+1), a + i*d ∈ S).card) = 0 :=
    sum_eq_zero fun d hd => by rw [hfour d hd, card_empty]
  rw [hzero, Nat.cast_zero] at h
  exact (not_le_of_gt (by positivity)) h
