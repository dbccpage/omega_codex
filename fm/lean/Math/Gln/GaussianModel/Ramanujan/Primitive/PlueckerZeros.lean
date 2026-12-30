import Gln.GaussianModel.Ramanujan.Lattice.Pairs

namespace RamanujanBound.Pair

open RamanujanBound.Lat

variable {F : Local} {k : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n : ℕ} {z : Pair F k n} {A W : Lat F.O F.K n} {M : F.WLat k n}

theorem inf_or_sup (z : Pair F k n) (W : Lat F.O F.K n) : ∃ S : Lat F.O F.K n,
    z.upper ⊓ W.extend k = S.extend k ∧ S.extend k ≤ z.lower ∨ z.lower ⊔ W.extend k = S.extend k ∧ z.upper ≤ S.extend k := by
  by_cases h : z.upper ⊓ W.extend k ≤ z.lower
  · obtain ⟨S, e⟩ := exists_extend (L := z.upper ⊓ W.extend k) <|
      le_inf (((map_le_map _).2 h).trans z.frob_le) (((map_le_map _).2 inf_le_right).trans (frob_extend W).le)
    exact ⟨S, .inl ⟨e.symm, e.trans_le h⟩⟩
  have h : z.upper ≤ z.lower ⊔ W.extend k :=
    (sup_eq_of_level z.le inf_le_left (by simp [z.level_lower, z.level_upper]) h).ge.trans (sup_le_sup_left inf_le_right _)
  obtain ⟨S, e⟩ := exists_extend (L := z.lower ⊔ W.extend k) <| by
    rw [frob, Lat.map_sup]; exact sup_le (z.frob_le.trans h) ((frob_extend W).trans_le le_sup_right)
  exact ⟨S, .inr ⟨e.symm, h.trans e.ge⟩⟩

theorem LiesOnComponent₂.meets_iff (h : z.LiesOnComponent₂ A) (s : A.scale 1 ≤ W) (l : W ≤ A) (lo : z.lower ≤ M) (hi : M ≤ z.upper)
    (e : M.level + W.level + n = 2 * A.level) : (M ⊔ W.extend k).level < A.level ↔
      (∃ B, B.level + 1 = A.level ∧ W ≤ B ∧ B ≤ A ∧ z.Between (A.scale 1) B) ∨
        ∃ B, B.level + n = A.level + 1 ∧ B ≤ W ∧ A.scale 1 ≤ B ∧ z.Between B A := by
  have key : (A.scale 1).extend k < M ⊓ W.extend k ↔ (M ⊔ W.extend k).level < A.level := by
    have m := level_sup_add_inf M (W.extend k)
    rw [level_map] at m
    refine ⟨fun lt => ?_, fun lt => (le_inf (h.1.trans lo) ((map_le_map _).2 s)).lt_of_ne fun e => ?_⟩
    · have := level_strictMono lt
      rw [level_map, level_scale] at this; omega
    · rw [← e, level_map, level_scale] at m; omega
  refine key.symm.trans ⟨fun lt => ?_, ?_⟩
  · obtain ⟨S, ⟨e, le⟩ | ⟨e, le⟩⟩ := z.inf_or_sup W
    · have lt := (lt.trans_le (inf_le_inf_right _ hi)).trans_eq e
      obtain ⟨B, a, b, -, c⟩ := exists_step (A := A.scale 1) (B := S) (by simpa only [lt_iff_le_not_ge, map_le_map] using lt)
      exact .inr ⟨B, by simp [c]; omega, b.trans ((map_le_map _).1 (e.ge.trans inf_le_right)), a, ((map_le_map _).2 b).trans le, h.2⟩
    · have := (level_mono (e.ge.trans (sup_le_sup_right lo _))).trans_lt (key.1 lt)
      rw [level_map] at this
      obtain ⟨B, a, b, c⟩ := exists_level ((map_le_map _).1 (e.ge.trans (sup_le (z.le.trans h.2) ((map_le_map _).2 l))))
        (l := A.level - 1) (by omega) (by omega)
      exact .inl ⟨B, by omega, ((map_le_map _).1 (le_sup_right.trans e.le)).trans a, b, h.1, le.trans ((map_le_map _).2 a)⟩
  · rintro (⟨B, c, a, -, b⟩ | ⟨B, c, a, s, b⟩)
    · exact key.2 ((level_mono (sup_le (hi.trans b.2) ((map_le_map _).2 a))).trans_lt (by rw [level_map]; omega))
    · refine (((map_le_map _).2 s).lt_of_ne fun e => ?_).trans_le (le_inf (b.1.trans lo) ((map_le_map _).2 a))
      rw [← (map_inj _).1 e, level_scale] at c; omega

end RamanujanBound.Pair
