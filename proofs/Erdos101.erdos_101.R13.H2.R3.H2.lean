import OMAReductions.R_Erdos101_erdos_101_R13_H2_R3
import Mathlib.Tactic.NormNum

namespace Erdos101PolarRays

open scoped Classical Finset

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def base (m k : ℕ) : ℝ := 100 * (m : ℝ) + (k : ℝ)

private noncomputable def ray (m : ℕ) (i : Fin 4) (k : ℕ) : Plane :=
  WithLp.toLp 2 ![((i.val : ℝ) + 1) / base m k, ((i.val : ℝ) + 2) / base m k]

private def dual (m : ℕ) (ab : ℕ × ℕ) : Plane :=
  WithLp.toLp 2 ![2 * (ab.2 : ℝ) - base m ab.1, base m ab.1 - (ab.2 : ℝ)]

private noncomputable def part (m : ℕ) (i : Fin 4) : Finset Plane :=
  (Finset.range (4 * m)).image (ray m i)

private noncomputable def queries (m : ℕ) : Finset Plane :=
  ((Finset.range m) ×ˢ (Finset.range m)).image (dual m)

private def incident (q p : Plane) : Prop := p 0 * q 0 + p 1 * q 1 = 1

private theorem base_pos {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < base m k := by
  unfold base
  positivity

private theorem coord_inj {m : ℕ} (hm : 0 < m) (i : Fin 4) {c : ℝ} (hc : 0 < c) :
    Function.Injective (fun k : ℕ => ((i.val : ℝ) + c) / base m k) := by
  intro k l h
  have hic : 0 < (i.val : ℝ) + c := by positivity
  have he := (div_eq_div_iff (base_pos hm k).ne' (base_pos hm l).ne').mp h
  have hb := mul_left_cancel₀ hic.ne' he
  unfold base at hb
  exact_mod_cast (add_left_cancel hb).symm

private theorem coord_lt {m : ℕ} (hm : 0 < m) {i j : Fin 4} (hij : i < j)
    {k l : ℕ} (hl : l < 4 * m) {c : ℝ} (hc : 0 < c) (hc₂ : c ≤ 2) :
    ((i.val : ℝ) + c) / base m k < ((j.val : ℝ) + c) / base m l := by
  apply (div_lt_div_iff₀ (base_pos hm k) (base_pos hm l)).mpr
  have hi : (i.val : ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
  have hji : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hl' : (l : ℝ) < 4 * (m : ℝ) := by exact_mod_cast hl
  have hi' : 0 < (i.val : ℝ) + c := by positivity
  have hj' : 0 ≤ (j.val : ℝ) + c := by positivity
  have hdiff : 104 * ((i.val : ℝ) + c) < 100 * ((j.val : ℝ) + c) := by linarith
  have hlb : base m l < 104 * (m : ℝ) := by unfold base; linarith
  have hkb : 100 * (m : ℝ) ≤ base m k := by unfold base; linarith
  calc
    ((i.val : ℝ) + c) * base m l < ((i.val : ℝ) + c) * (104 * (m : ℝ)) :=
      mul_lt_mul_of_pos_left hlb hi'
    _ = (104 * ((i.val : ℝ) + c)) * m := by ring
    _ < (100 * ((j.val : ℝ) + c)) * m := mul_lt_mul_of_pos_right hdiff hmp
    _ = ((j.val : ℝ) + c) * (100 * (m : ℝ)) := by ring
    _ ≤ ((j.val : ℝ) + c) * base m k := mul_le_mul_of_nonneg_left hkb hj'

private theorem ray_inj {m : ℕ} (hm : 0 < m) (i : Fin 4) : Function.Injective (ray m i) := by
  intro k l h
  apply coord_inj hm i (c := 1) one_pos
  exact congrArg (fun p : Plane => p 0) h

private theorem card_part {m : ℕ} (hm : 0 < m) (i : Fin 4) : (part m i).card = 4 * m := by
  rw [part, Finset.card_image_of_injective _ (ray_inj hm i), Finset.card_range]

private theorem expr_neq {m : ℕ} (hm : 0 < m) {i j : Fin 4} {k l : ℕ}
    (hk : k < 4 * m) (hl : l < 4 * m) (hd : i ≠ j ∨ k ≠ l)
    {c : ℝ} (hc : 0 < c) (hc₂ : c ≤ 2) :
    ((i.val : ℝ) + c) / base m k ≠ ((j.val : ℝ) + c) / base m l := by
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (coord_lt hm hij hl hc hc₂).ne
  · subst j
    exact fun he => hd.elim (fun h => h rfl) (fun h => h (coord_inj hm i hc he))
  · exact (coord_lt hm hji hk hc hc₂).ne'

private theorem part_disjoint {m : ℕ} (hm : 0 < m) {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (part m i) (part m j) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hpi hpj
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hpi
  obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hpj
  have h := expr_neq hm (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)
    (Or.inl hij) (c := 1) one_pos (by norm_num)
  exact h (congrArg (fun p : Plane => p 0) he.symm)

private theorem nonzero_coords {m : ℕ} (hm : 0 < m) {i : Fin 4} {p : Plane}
    (hp : p ∈ part m i) : p 0 ≠ 0 ∧ p 1 ≠ 0 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
  change ((i.val : ℝ) + 1) / base m k ≠ 0 ∧ ((i.val : ℝ) + 2) / base m k ≠ 0
  constructor <;> exact ne_of_gt (by have := base_pos hm k; positivity)

private theorem neq_coords {m : ℕ} (hm : 0 < m) {i j : Fin 4} {p q : Plane}
    (hp : p ∈ part m i) (hq : q ∈ part m j) (hne : p ≠ q) :
    p 0 ≠ q 0 ∧ p 1 ≠ q 1 := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hq
  have hd : i ≠ j ∨ k ≠ l := by
    by_contra! h
    exact hne (by rw [h.1, h.2])
  exact ⟨expr_neq hm (Finset.mem_range.mp hk) (Finset.mem_range.mp hl) hd
      (c := 1) one_pos (by norm_num),
    expr_neq hm (Finset.mem_range.mp hk) (Finset.mem_range.mp hl) hd
      (c := 2) (by norm_num) (by norm_num)⟩

private theorem dual_inj (m : ℕ) : Function.Injective (dual m) := by
  intro a b h
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  change 2 * (a.2 : ℝ) - base m a.1 = 2 * (b.2 : ℝ) - base m b.1 at h0
  change base m a.1 - (a.2 : ℝ) = base m b.1 - (b.2 : ℝ) at h1
  unfold base at h0 h1
  apply Prod.ext
  · exact_mod_cast (show (a.1 : ℝ) = (b.1 : ℝ) by linarith)
  · exact_mod_cast (show (a.2 : ℝ) = (b.2 : ℝ) by linarith)

private theorem card_queries (m : ℕ) : (queries m).card = m * m := by
  rw [queries, Finset.card_image_of_injective _ (dual_inj m), Finset.card_product, Finset.card_range]

private theorem incident_iff {m : ℕ} (hm : 0 < m) (i : Fin 4) (q : Plane) (k : ℕ) :
    incident q (ray m i k) ↔
      ((i.val : ℝ) + 1) * q 0 + ((i.val : ℝ) + 2) * q 1 = base m k := by
  unfold incident
  change (((i.val : ℝ) + 1) / base m k) * q 0 + (((i.val : ℝ) + 2) / base m k) * q 1 = 1 ↔ _
  have he : (((i.val : ℝ) + 1) / base m k) * q 0 + (((i.val : ℝ) + 2) / base m k) * q 1 =
      (((i.val : ℝ) + 1) * q 0 + ((i.val : ℝ) + 2) * q 1) / base m k := by ring
  rw [he, div_eq_iff (base_pos hm k).ne', one_mul]

private theorem ray_incident_unique {m : ℕ} (hm : 0 < m) (i : Fin 4) {q p r : Plane}
    (hp : p ∈ (part m i).filter (incident q)) (hr : r ∈ (part m i).filter (incident q)) : p = r := by
  obtain ⟨hp, hpi⟩ := Finset.mem_filter.mp hp
  obtain ⟨hr, hri⟩ := Finset.mem_filter.mp hr
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hr
  have he := ((incident_iff hm i q k).mp hpi).symm.trans ((incident_iff hm i q l).mp hri)
  unfold base at he
  have hkl : k = l := by exact_mod_cast (add_left_cancel he)
  rw [hkl]

private theorem card_incident_le {m : ℕ} (hm : 0 < m) (i : Fin 4) (q : Plane) :
    ((part m i).filter (incident q)).card ≤ 1 := by
  exact Finset.card_le_one.mpr (fun _ hp _ hr => ray_incident_unique hm i hp hr)

private theorem card_incident_eq {m : ℕ} (hm : 0 < m) (i : Fin 4) {q : Plane}
    (hq : q ∈ queries m) : ((part m i).filter (incident q)).card = 1 := by
  apply le_antisymm (card_incident_le hm i q)
  apply Nat.succ_le_of_lt
  apply Finset.card_pos.mpr
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  let k := a + i.val * b
  have hb' : b < m := Finset.mem_range.mp hb
  have ha' : a < m := Finset.mem_range.mp ha
  have hi : i.val ≤ 3 := by omega
  have hk : k < 4 * m := by
    have hb₀ : i.val * b ≤ 3 * b := Nat.mul_le_mul_right b hi
    dsimp [k]
    omega
  refine ⟨ray m i k, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨k, Finset.mem_range.mpr hk, rfl⟩, (incident_iff hm i _ k).mpr ?_⟩⟩
  change ((i.val : ℝ) + 1) * (2 * (b : ℝ) - base m a) +
    ((i.val : ℝ) + 2) * (base m a - (b : ℝ)) = base m k
  unfold base k
  push_cast
  ring

private theorem union_witness {m : ℕ} {p : Plane}
    (h : p ∈ part m 0 ∪ part m 1 ∪ part m 2 ∪ part m 3) : ∃ i : Fin 4, p ∈ part m i := by
  simp only [Finset.mem_union] at h
  rcases h with (((h | h) | h) | h)
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

private theorem all_incident_le {m : ℕ} (hm : 0 < m) (q : Plane) :
    ((part m 0 ∪ part m 1 ∪ part m 2 ∪ part m 3).filter (incident q)).card ≤ 4 := by
  simp only [Finset.filter_union]
  have h01 := Finset.card_union_le ((part m 0).filter (incident q)) ((part m 1).filter (incident q))
  have h012 := Finset.card_union_le (((part m 0).filter (incident q)) ∪ ((part m 1).filter (incident q)))
    ((part m 2).filter (incident q))
  have h0123 := Finset.card_union_le
    (((part m 0).filter (incident q)) ∪ ((part m 1).filter (incident q)) ∪ ((part m 2).filter (incident q)))
    ((part m 3).filter (incident q))
  have h0 := card_incident_le hm 0 q
  have h1 := card_incident_le hm 1 q
  have h2 := card_incident_le hm 2 q
  have h3 := card_incident_le hm 3 q
  omega

theorem refute : ¬ OMA.R_Erdos101_erdos_101_R13_H2_R3.H2 := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 1000) (by norm_num) (by norm_num)
  let m := N + 1
  have hm : 0 < m := by dsimp [m]; omega
  have ht : N ≤ (part m 0).card + (part m 1).card + (part m 2).card + (part m 3).card := by
    rw [card_part hm, card_part hm, card_part hm, card_part hm]
    dsimp [m]
    omega
  have hd (i j : Fin 4) (he : i ≠ j) := part_disjoint hm he
  have hp (p : Plane) (hp : p ∈ part m 0 ∪ part m 1 ∪ part m 2 ∪ part m 3) :=
    let ⟨_, hi⟩ := union_witness hp
    nonzero_coords hm hi
  have hne (p : Plane) (hp : p ∈ part m 0 ∪ part m 1 ∪ part m 2 ∪ part m 3)
      (q : Plane) (hq : q ∈ part m 0 ∪ part m 1 ∪ part m 2 ∪ part m 3) (hne : p ≠ q) :=
    let ⟨_, hi⟩ := union_witness hp
    let ⟨_, hj⟩ := union_witness hq
    neq_coords hm hi hj hne
  have hfour (q : Plane) (hq : q ∈ queries m) :=
    And.intro (card_incident_eq hm 0 hq) (And.intro (card_incident_eq hm 1 hq)
      (And.intro (card_incident_eq hm 2 hq) (card_incident_eq hm 3 hq)))
  have hlt := hN (part m 0) (part m 1) (part m 2) (part m 3) (queries m) ht
    (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 0 3 (by decide))
    (hd 1 2 (by decide)) (hd 1 3 (by decide)) (hd 2 3 (by decide)) hp hne
    (all_incident_le hm) hfour
  rw [card_queries, card_part hm, card_part hm, card_part hm, card_part hm] at hlt
  push_cast at hlt
  nlinarith [sq_nonneg (m : ℝ)]

end Erdos101PolarRays

/-- The four origin rays remain possible under both coordinate injectivity conditions. -/
theorem OMA.disproof : ¬ OMA.R_Erdos101_erdos_101_R13_H2_R3.H2 :=
  Erdos101PolarRays.refute
