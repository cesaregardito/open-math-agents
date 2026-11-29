import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Factorization.Basic

namespace Residual

open scoped BigOperators

set_option maxRecDepth 10000

def fixed : Finset ℕ := {3, 5, 7, 13, 103, 367, 733, 823, 4231, 8191, 8461, 16927}

def core : Finset ℕ := insert 2 (insert 23 fixed)

def fixedProd : ℕ := ∏ r ∈ fixed, r

def fixedSumProd : ℕ := ∏ r ∈ fixed, (r + 1)

def residualVal (R : Finset ℕ) (p : ℕ) : ℕ := ∑ r ∈ R, (r + 1).factorization p

def twoExp (R : Finset ℕ) : ℕ := 40 + residualVal R 2

def oddExp (R : Finset ℕ) : ℕ := 5 + residualVal R 23

def Admissible (R : Finset ℕ) : Prop :=
  (∀ r ∈ R, r.Prime ∧ r ∉ core ∧ r % 3 = 1 ∧ r % 5 ≠ 4) ∧
  oddExp R % 4096 = 2048 ∧ twoExp R % 20 ≠ 10 ∧ twoExp R % 28 ≠ 14 ∧
  twoExp R % 4 = 2 ∧ ¬ 3 ∣ twoExp R ∧
  (2 ^ twoExp R + 1) * (23 ^ oddExp R + 1) * fixedSumProd * (∏ r ∈ R, (r + 1)) =
    2 * (2 ^ twoExp R * 23 ^ oddExp R * fixedProd * (∏ r ∈ R, r))


end Residual
namespace Residual

open scoped BigOperators

private theorem pow_even_mod_three {b k : ℕ} (hb : b^2 ≡ 1 [MOD 3]) (hk : k % 2 = 0) :
    b^k ≡ 1 [MOD 3] := by
  have h : k = 2 * (k / 2) := by omega
  rw [h, pow_mul]
  simpa using hb.pow (k / 2)

/-- Dividing the balance equation by 3 forces an odd number of residual factors. -/
theorem residual_card_mod_two {R : Finset ℕ} (had : Admissible R) : R.card % 2 = 1 := by
  obtain ⟨hprime, he, _, _, ha, _, hbal⟩ := had
  by_contra hn
  have hcard : R.card % 2 = 0 := by omega
  have ha' : 2 ^ twoExp R ≡ 1 [MOD 3] := pow_even_mod_three (by decide) (by omega)
  have he' : 23 ^ oddExp R ≡ 1 [MOD 3] := pow_even_mod_three (by decide) (by omega)
  have hres (r : ℕ) (hr : r ∈ R) : r ≡ 1 [MOD 3] := (hprime r hr).2.2.1
  have hprod : (∏ r ∈ R, r) ≡ 1 [MOD 3] := Nat.ModEq.prod_one hres
  have hsucc : (∏ r ∈ R, (r + 1)) ≡ 2 ^ R.card [MOD 3] := by
    simpa using (Nat.ModEq.prod (g := fun _ : ℕ => 2)
      (fun r hr => (hres r hr).add (Nat.ModEq.refl 1)))
  let X := (2 ^ twoExp R + 1) * (23 ^ oddExp R + 1) * (∏ r ∈ R, (r + 1))
  let Y := 2 * (2 ^ twoExp R * 23 ^ oddExp R * (∏ r ∈ R, r))
  have hbal' : X * 308992521207713736920383094784 = Y * 154497476670865730957225625045 := by
    have hS : fixedSumProd = 308992521207713736920383094784 := by decide
    have hF : fixedProd = 154497476670865730957225625045 := by decide
    rw [hS, hF] at hbal
    simpa only [X, Y, mul_comm, mul_left_comm, mul_assoc] using hbal
  have hcancel : X * 102997507069237912306794364928 = Y * 51499158890288576985741875015 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
    calc
      3 * (X * 102997507069237912306794364928) = X * (3 * 102997507069237912306794364928) := by ac_rfl
      _ = Y * (3 * 51499158890288576985741875015) := hbal'
      _ = 3 * (Y * 51499158890288576985741875015) := by ac_rfl
  have hX : X ≡ (1 + 1) * (1 + 1) * 1 [MOD 3] :=
    ((ha'.add (Nat.ModEq.refl 1)).mul (he'.add (Nat.ModEq.refl 1))).mul
      (hsucc.trans (pow_even_mod_three (by decide) hcard))
  have hY : Y ≡ 2 * (1 * 1 * 1) [MOD 3] := (Nat.ModEq.refl 2).mul ((ha'.mul he').mul hprod)
  have hL := hX.mul (show 102997507069237912306794364928 ≡ 2 [MOD 3] by decide)
  have hR := hY.mul (show 51499158890288576985741875015 ≡ 2 [MOD 3] by decide)
  rw [hcancel] at hL
  exact (by decide : ¬ ((1 + 1) * (1 + 1) * 1 * 2 ≡ 2 * (1 * 1 * 1) * 2 [MOD 3]))
    (hL.symm.trans hR)

end Residual

#print axioms Residual.residual_card_mod_two
