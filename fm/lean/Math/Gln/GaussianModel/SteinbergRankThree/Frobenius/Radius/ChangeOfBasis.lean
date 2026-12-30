import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge

variable {F : Lin} [Tensor F] {k : SubField F} {R : F.Sub (Unit ⊕ Unit)} {E N A A' : F.Sub Unit}

theorem covers_of_rel (m : k R) (l : E ≤ R.relImage N) (a : R.relImage A ≤ A') (r : exc E A' = exc N A) : Sys.Covers k 0 (sys N A) (sys E A') := by
  intro X _ Λ p
  obtain ⟨S, s, _, n, e, c, c'⟩ := Site.exists_large ((eventually_on R).and <| (eventually_on N).and <| (eventually_on E).and <|
    (eventually_on A).and (eventually_on A'))
  obtain ⟨M, B, T, -, d, o, b, rfl⟩ := X.exists_off s
  have rank : (sys E A' * sys M B).rank = (sys N A * sys M B).rank := by simp [r]
  rw [sys_mul_of_disjoint d e c' o b, sys_mul_of_disjoint d n c o b] at rank ⊢
  simp only [Sys.hull_sys, Sys.rank_sys] at rank ⊢; rw [rank, zero_mul, add_zero]
  refine div_le_div_of_nonneg_right (le_rawHull fun C h => (rawHull_le p (k.relImage m h)).trans ?_) (exc_nonneg ..)
  have le (X Y : F.Sub Unit) : exc (R.relImage X) (R.relImage Y) ≤ exc X Y :=
    (excess_map_le₃ ..).trans ((excess_inf_right_le (X.comap .fst) (Y.comap .fst) R).trans (excess_comap_le₄ ..))
  grw [← le (N ⊓ M), ← le C]; gcongr exc ?_ _ + _ * exc _ ?_
  · grw [l]
    refine le_trans (le_of_eq_of_le (by simp [relImage]) (map_inf_pow (X := N.comap .fst ⊓ R) (Q := M) (by sites) .snd).ge) (Lin.Sub.map_mono _ fun v => ?_)
    simp; exact fun a b c _ => ⟨⟨a, c ()⟩, b⟩
  · grw [← a]
    refine map_le_iff.2 (le_trans (le_trans ?_ (inf_sup_pow (X := A.comap .fst) (X' := R) (Q := B) (by sites) (by sites)).ge)
      (sup_le (map_le_iff.1 le_sup_left) fun v h => (le_sup_right : B ≤ _) (by simp at h ⊢; exact h.2 ())))
    exact inf_le_inf (by simpa using (comap_sup_pow (X := A) (Q := B) (by sites) (.fst : Mat (Unit ⊕ Unit) Unit)).le) le_sup_left

theorem cls_iso [Complete F] {V : Variety F} (m : V.const R) (h : GraphIso R ⊥ N ⊥ E) (x : V.Finite (sys N A)) :
    V.Finite (sys E (R.relImage A)) ∧ V.cls (sys E (R.relImage A)) = V.cls (sys N A) := by
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x.over
  have r : exc E (R.relImage A) = exc N A := h.relImage_source ▸ h.excess_relImage le_rfl bot_le
  have c := covers_of_rel m h.relImage_source.ge le_rfl r
  have y := x.of_covers (Sys.over_sys.2 ⟨h.relImage_source ▸ V.const.relImage m n, V.field.relImage (V.le m) a, r ▸ p⟩) c
  exact ⟨y, (Variety.cls_le_of_covers x c).antisymm (Variety.cls_le_of_covers y (covers_of_rel (V.const.relSymm m) h.symm.relImage_source.ge
    (by simp [h.relPreimage_relImage]) r.symm))⟩

end SteinbergRankThree.Frobenius.Radius
