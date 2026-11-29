import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R3
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Erdos101LineCoefficients

open scoped Classical Finset

private abbrev Point := Fin 2 → ℝ
private abbrev Coeff := Fin 3 → ℝ

private def point (ik : ℕ × Fin 4) : Point :=
  ![(ik.1 : ℝ), 10 * (ik.1 : ℝ)^2 + (ik.2.val : ℝ)]

private def coeff (it : ℕ × ℕ) : Coeff :=
  ![(it.2 : ℝ) + 1, 0, -((it.2 : ℝ) + 1) * (it.1 : ℝ)]

private noncomputable def points (m : ℕ) : Finset Point :=
  ((Finset.range m) ×ˢ (Finset.univ : Finset (Fin 4))).image point

private noncomputable def color (m : ℕ) (k : Fin 4) : Finset Point :=
  (Finset.range m).image (fun i => point (i, k))

private noncomputable def lines (m : ℕ) : Finset Coeff :=
  ((Finset.range m) ×ˢ (Finset.range (4 * m))).image coeff

private def incident (w : Coeff) (p : Point) : Prop :=
  w 0 * p 0 + w 1 * p 1 + w 2 = 0

private theorem point_injective : Function.Injective point := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  have h₀ : (i : ℝ) = j := congrArg (fun p : Point => p 0) h
  have hij : i = j := by exact_mod_cast h₀
  subst j
  have h₁ : 10 * (i : ℝ)^2 + (k.val : ℝ) = 10 * (i : ℝ)^2 + (l.val : ℝ) :=
    congrArg (fun p : Point => p 1) h
  have hkl : k = l := Fin.ext (by exact_mod_cast (add_left_cancel h₁))
  rw [hkl]

private theorem coeff_injective : Function.Injective coeff := by
  rintro ⟨i, t⟩ ⟨j, u⟩ h
  have h₀ : (t : ℝ) + 1 = (u : ℝ) + 1 := congrArg (fun w : Coeff => w 0) h
  have htu : t = u := by exact_mod_cast (add_right_cancel h₀)
  subst u
  have h₂ : -((t : ℝ) + 1) * (i : ℝ) = -((t : ℝ) + 1) * (j : ℝ) :=
    congrArg (fun w : Coeff => w 2) h
  have hne : -((t : ℝ) + 1) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hij : i = j := by exact_mod_cast (mul_left_cancel₀ hne h₂)
  rw [hij]

private theorem mem_points {m : ℕ} {p : Point} :
    p ∈ points m ↔ ∃ (i : ℕ) (k : Fin 4), i < m ∧ p = point (i, k) := by
  constructor
  · intro h
    obtain ⟨⟨i, k⟩, hik, rfl⟩ := Finset.mem_image.mp h
    exact ⟨i, k, Finset.mem_range.mp (Finset.mem_product.mp hik).1, rfl⟩
  · rintro ⟨i, k, hi, rfl⟩
    exact Finset.mem_image.mpr ⟨(i, k), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi, Finset.mem_univ _⟩, rfl⟩

private theorem mem_color {m : ℕ} {k : Fin 4} {p : Point} :
    p ∈ color m k ↔ ∃ i : ℕ, i < m ∧ p = point (i, k) := by
  simp only [color, Finset.mem_image, Finset.mem_range, eq_comm]

private theorem mem_lines {m : ℕ} {w : Coeff} :
    w ∈ lines m ↔ ∃ i t : ℕ, i < m ∧ t < 4 * m ∧ w = coeff (i, t) := by
  constructor
  · intro h
    obtain ⟨⟨i, t⟩, hit, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hi, ht⟩ := Finset.mem_product.mp hit
    exact ⟨i, t, Finset.mem_range.mp hi, Finset.mem_range.mp ht, rfl⟩
  · rintro ⟨i, t, hi, ht, rfl⟩
    exact Finset.mem_image.mpr ⟨(i, t), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr ht⟩, rfl⟩

private theorem card_points (m : ℕ) : (points m).card = 4 * m := by
  rw [points, Finset.card_image_of_injective _ point_injective, Finset.card_product]
  simp [Nat.mul_comm]

private theorem card_color (m : ℕ) (k : Fin 4) : (color m k).card = m := by
  have hi : Function.Injective (fun i : ℕ => point (i,k)) :=
    fun i j h => congrArg Prod.fst (point_injective h)
  rw [color, Finset.card_image_of_injective _ hi, Finset.card_range]

private theorem card_lines (m : ℕ) : (lines m).card = m * (4 * m) := by
  rw [lines, Finset.card_image_of_injective _ coeff_injective, Finset.card_product,
    Finset.card_range, Finset.card_range]

private theorem color_subset (m : ℕ) (k : Fin 4) : color m k ⊆ points m := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_color.mp hp
  exact mem_points.mpr ⟨i, k, hi, rfl⟩

private theorem color_disjoint (m : ℕ) {k l : Fin 4} (hkl : k ≠ l) :
    Disjoint (color m k) (color m l) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨i, _, hi⟩ := mem_color.mp hp
  obtain ⟨j, _, hj⟩ := mem_color.mp hq
  exact hkl (congrArg Prod.snd (point_injective (hi.symm.trans hj)))

private theorem incident_iff_column (i t : ℕ) (p : Point) :
    incident (coeff (i,t)) p ↔ p 0 = (i : ℝ) := by
  change ((t : ℝ) + 1) * p 0 + 0 * p 1 + -((t : ℝ) + 1) * (i : ℝ) = 0 ↔ _
  rw [zero_mul, add_zero, neg_mul, ← sub_eq_add_neg, ← mul_sub]
  have ht : (t : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right ht, sub_eq_zero]

private noncomputable def column (i : ℕ) : Finset Point :=
  Finset.univ.image (fun k : Fin 4 => point (i, k))

private theorem card_column (i : ℕ) : (column i).card = 4 := by
  have hi : Function.Injective (fun k : Fin 4 => point (i, k)) :=
    fun _ _ h => congrArg Prod.snd (point_injective h)
  rw [column, Finset.card_image_of_injective _ hi]
  simp

private theorem selected_column {m i : ℕ} (hi : i < m) (t : ℕ) :
    (points m).filter (incident (coeff (i,t))) = column i := by
  ext p
  constructor
  · intro hp
    obtain ⟨hS, hI⟩ := Finset.mem_filter.mp hp
    obtain ⟨j, k, _, rfl⟩ := mem_points.mp hS
    have hji : j = i := by
      have he : (j : ℝ) = (i : ℝ) := (incident_iff_column i t (point (j,k))).mp hI
      exact_mod_cast he
    subst j
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  · intro hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨mem_points.mpr ⟨i, k, hi, rfl⟩,
      (incident_iff_column i t _).mpr rfl⟩

private theorem selected_color {m i : ℕ} (hi : i < m) (t : ℕ) (k : Fin 4) :
    ((color m k).filter (incident (coeff (i,t)))).card = 1 := by
  have he : (color m k).filter (incident (coeff (i,t))) = {point (i,k)} := by
    ext p
    constructor
    · intro hp
      obtain ⟨hS, hI⟩ := Finset.mem_filter.mp hp
      obtain ⟨j, _, rfl⟩ := mem_color.mp hS
      have hji : j = i := by
        have he : (j : ℝ) = (i : ℝ) := (incident_iff_column i t (point (j,k))).mp hI
        exact_mod_cast he
      subst j
      exact Finset.mem_singleton_self _
    · intro hp
      rw [Finset.mem_singleton] at hp
      subst p
      exact Finset.mem_filter.mpr ⟨mem_color.mpr ⟨i, hi, rfl⟩,
        (incident_iff_column i t _).mpr rfl⟩
  rw [he, Finset.card_singleton]

private theorem nat_abs_ge_one {i j : ℕ} (h : i ≠ j) : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
  rcases lt_or_gt_of_ne h with hij | hji
  · have hR : (i : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast (show i + 1 ≤ j from hij)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hR : (j : ℝ) + 1 ≤ (i : ℝ) := by
      exact_mod_cast (show j + 1 ≤ i from hji)
    rw [abs_of_nonneg (by linarith)]
    linarith

private theorem slope_close {i j : ℕ} (hij : i ≠ j) (k l : Fin 4) (M : ℝ)
    (hM : 10 * (j : ℝ)^2 + (l.val : ℝ) - (10 * (i : ℝ)^2 + (k.val : ℝ)) =
      M * ((j : ℝ) - (i : ℝ))) : |M - 10 * ((i : ℝ) + (j : ℝ))| ≤ 3 := by
  have hprod : (M - 10 * ((i : ℝ) + (j : ℝ))) * ((j : ℝ) - (i : ℝ)) =
      (l.val : ℝ) - (k.val : ℝ) := by linear_combination -hM
  have hij' := nat_abs_ge_one hij.symm
  have hk : (k.val : ℝ) ≤ 3 := by exact_mod_cast (show k.val ≤ 3 by omega)
  have hl : (l.val : ℝ) ≤ 3 := by exact_mod_cast (show l.val ≤ 3 by omega)
  have hk' : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  have hl' : (0 : ℝ) ≤ l.val := Nat.cast_nonneg _
  calc
    |M - 10 * ((i : ℝ) + (j : ℝ))| ≤
        |M - 10 * ((i : ℝ) + (j : ℝ))| * |(j : ℝ) - (i : ℝ)| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hij' (abs_nonneg (M - 10 * ((i : ℝ) + (j : ℝ))))
    _ = |(l.val : ℝ) - (k.val : ℝ)| := by rw [← abs_mul, hprod]
    _ ≤ 3 := by rw [abs_le]; constructor <;> linarith

private theorem slope_equation {w : Coeff} (hw : w 1 ≠ 0) {p q : Point}
    (hp : incident w p) (hq : incident w q) :
    q 1 - p 1 = (-w 0 / w 1) * (q 0 - p 0) := by
  unfold incident at hp hq
  field_simp [hw]
  linear_combination hq - hp

private theorem distinct_column {w : Coeff} (hw : w 1 ≠ 0)
    {p q : Point} (hp : incident w p) (hq : incident w q) (hpq : p ≠ q) : p 0 ≠ q 0 := by
  intro h
  have hs := slope_equation hw hp hq
  rw [h, sub_self, mul_zero] at hs
  apply hpq
  funext i
  fin_cases i <;> [exact h; exact (sub_eq_zero.mp hs).symm]

private theorem universal_cap {m : ℕ} (w : Coeff) (hw : w 0 ≠ 0 ∨ w 1 ≠ 0) :
    ((points m).filter (incident w)).card ≤ 4 := by
  let F := (points m).filter (incident w)
  change F.card ≤ 4
  by_cases hz : w 1 = 0
  · have hn : w 0 ≠ 0 := hw.resolve_right (fun h => h hz)
    by_cases hempty : F.Nonempty
    · obtain ⟨p, hp⟩ := hempty
      obtain ⟨hP, hI⟩ := Finset.mem_filter.mp hp
      obtain ⟨i, _, _, rfl⟩ := mem_points.mp hP
      have hcol : F ⊆ column i := by
        intro q hq
        obtain ⟨hQ, hJ⟩ := Finset.mem_filter.mp hq
        obtain ⟨j, l, _, rfl⟩ := mem_points.mp hQ
        unfold incident at hI hJ
        rw [hz, zero_mul, add_zero] at hI hJ
        change w 0 * (i : ℝ) + w 2 = 0 at hI
        change w 0 * (j : ℝ) + w 2 = 0 at hJ
        have he : w 0 * ((j : ℝ) - (i : ℝ)) = 0 := by linear_combination hJ - hI
        have hji : j = i := by exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn))
        subst j
        exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
      exact (Finset.card_le_card hcol).trans (card_column i).le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]
      simp
  · by_contra! hcard
    have h3 : 2 < F.card := by omega
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp h3
    obtain ⟨hP, hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hQ, hq'⟩ := Finset.mem_filter.mp hq
    obtain ⟨hR, hr'⟩ := Finset.mem_filter.mp hr
    obtain ⟨i, k, _, rfl⟩ := mem_points.mp hP
    obtain ⟨j, l, _, rfl⟩ := mem_points.mp hQ
    obtain ⟨a, b, _, rfl⟩ := mem_points.mp hR
    have hij : i ≠ j := by
      have he : (i : ℝ) ≠ (j : ℝ) := distinct_column hz hp' hq' hpq
      exact_mod_cast he
    have hia : i ≠ a := by
      have he : (i : ℝ) ≠ (a : ℝ) := distinct_column hz hp' hr' hpr
      exact_mod_cast he
    have hja : j ≠ a := by
      have he : (j : ℝ) ≠ (a : ℝ) := distinct_column hz hq' hr' hqr
      exact_mod_cast he
    let M := -w 0 / w 1
    have h₁ := abs_le.mp (slope_close hij k l M (slope_equation hz hp' hq'))
    have h₂ := abs_le.mp (slope_close hia k b M (slope_equation hz hp' hr'))
    have hbig := nat_abs_ge_one hja
    have hx : |(j : ℝ) - (a : ℝ)| ≤ 6 / 10 := by
      rw [abs_le]
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    linarith

private theorem degree_lower {m : ℕ} {k : Fin 4} {p : Point} (hp : p ∈ color m k) :
    4 * m ≤ ((lines m).filter (fun w => incident w p)).card := by
  obtain ⟨i, hi, rfl⟩ := mem_color.mp hp
  let T := (Finset.range (4 * m)).image (fun t => coeff (i,t))
  have hinj : Function.Injective (fun t : ℕ => coeff (i,t)) :=
    fun _ _ h => congrArg Prod.snd (coeff_injective h)
  have hc : T.card = 4 * m := by
    dsimp only [T]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hs : T ⊆ (lines m).filter (fun w => incident w (point (i,k))) := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_filter.mpr ⟨mem_lines.mpr ⟨i, t, hi, Finset.mem_range.mp ht, rfl⟩,
      (incident_iff_column i t _).mpr rfl⟩
  exact hc ▸ Finset.card_le_card hs

theorem refute : ¬ OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R3.H2 := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 16) (by norm_num) (by norm_num)
  let m := N + 1
  have hsize : N ≤ (points m).card := by rw [card_points]; dsimp [m]; omega
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hcolor (k : Fin 4) : (1/16 : ℝ) * (points m).card ≤ (color m k).card := by
    rw [card_points, card_color]
    push_cast
    linarith
  have hl (L : Coeff) (hL : L ∈ lines m) : (L 0 ≠ 0 ∨ L 1 ≠ 0) ∧
      ((points m).filter (incident L)).card = 4 ∧
      ∀ i : Fin 4, ((color m i).filter (incident L)).card = 1 := by
    obtain ⟨i, t, hi, _, rfl⟩ := mem_lines.mp hL
    refine ⟨Or.inl ?_, ?_, selected_color hi t⟩
    · change (t : ℝ) + 1 ≠ 0
      positivity
    · rw [selected_column hi t, card_column]
  have hdeg (k : Fin 4) (p : Point) (hp : p ∈ color m k) :
      (1/16 : ℝ) * (points m).card ≤ ((lines m).filter (fun w => incident w p)).card := by
    have hd : ((4 * m : ℕ) : ℝ) ≤ ((lines m).filter (fun w => incident w p)).card :=
      Nat.cast_le.mpr (degree_lower hp)
    rw [card_points]
    push_cast at hd ⊢
    linarith
  have hlt := hN (points m) hsize (universal_cap (m := m)) (color m)
    (color_subset m) (fun _ _ hij => color_disjoint m hij) hcolor (lines m) hl hdeg
  rw [card_points, card_lines] at hlt
  push_cast at hlt
  nlinarith [sq_nonneg (m : ℝ)]

end Erdos101LineCoefficients

theorem OMA.disproof : ¬ OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R3.H2 :=
  Erdos101LineCoefficients.refute
