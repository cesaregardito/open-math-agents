import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1

/-! Deleting a point can destroy only the four-point lines incident to it. -/

open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1
open scoped Classical

private def pencil (V : Finset ℝ²) (p : ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  {L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}

private lemma richFinite (U : Finset ℝ²) : (linesWithPointsFor 4 (U : Set ℝ²)).Finite := by
  apply (U.finite_toSet.image2 (fun a b => line[ℝ,a,b]) U.finite_toSet).subset
  rintro L ⟨⟨a, ha, b, hb, _, he⟩, _⟩
  exact ⟨a, ha, b, hb, he⟩

private lemma eraseLoss (U : Finset ℝ²) (p : ℝ²) :
    (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 (↑(U.erase p) : Set ℝ²)).ncard + (pencil U p).ncard := by
  let A := linesWithPointsFor 4 (↑(U.erase p) : Set ℝ²)
  let B := pencil U p
  have hb : B.Finite := (richFinite U).subset fun _ h => h.1
  refine (Set.ncard_le_ncard (t := A ∪ B) ?_ ((richFinite _).union hb)).trans (Set.ncard_union_le A B)
  intro L hL
  by_cases hp : p ∈ L
  · exact Or.inr ⟨hL, hp⟩
  · apply Or.inl
    obtain ⟨⟨a, ha, b, hb', hab, he⟩, hc⟩ := hL
    have haL : a ∈ L := he ▸ left_mem_affineSpan_pair ℝ a b
    have hbL : b ∈ L := he ▸ right_mem_affineSpan_pair ℝ a b
    refine ⟨⟨a, Finset.mem_erase.mpr ⟨fun h => hp (h ▸ haL), ha⟩,
      b, Finset.mem_erase.mpr ⟨fun h => hp (h ▸ hbL), hb'⟩, hab, he⟩, ?_⟩
    have eq : (L : Set ℝ²) ∩ ↑(U.erase p) = (L : Set ℝ²) ∩ ↑U := by
      ext x
      exact ⟨fun h => ⟨h.1, Finset.mem_of_mem_erase h.2⟩,
        fun h => ⟨h.1, Finset.mem_erase.mpr ⟨fun e => hp (e ▸ h.1), h.2⟩⟩⟩
    rwa [eq]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro U d
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hcount
    have hn : U.Nonempty := by
      by_contra! h
      subst U
      have he : linesWithPointsFor 4 (↑(∅ : Finset ℝ²) : Set ℝ²) = ∅ := by
        ext L
        simp [linesWithPointsFor]
      rw [he] at hcount
      simp at hcount
    by_cases hall : ∀ p ∈ U, d ≤ (pencil U p).ncard
    · exact ⟨U, Finset.Subset.rfl, hn, hall⟩
    · push Not at hall
      obtain ⟨p, hp, hlow⟩ := hall
      have hdel := eraseLoss U p
      rw [← Finset.card_erase_add_one hp, Nat.mul_add, Nat.mul_one] at hcount
      obtain ⟨V, hV, hpos, hmin⟩ := ih (U.erase p) (Finset.erase_ssubset hp) (by omega)
      exact ⟨V, hV.trans (Finset.erase_subset ..), hpos, hmin⟩
