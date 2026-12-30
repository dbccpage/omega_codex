import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.VarietyAxioms

noncomputable section

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hall RankTwoForms Filling Lin.Sub Lengths

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {P : Type} {G : DimGroup} [MulAction G P] {Y : Fibre n K} {V : Variety K G P}
  {pt : Y.Pt → P} {D : Filling.Divisor n} {N U : Frame K G P} {ψ : Cell G} {A B : K.Sub Unit}

theorem Framed.rk_mix (F : Framed Y V pt) (m : U ∈ V.frames) (w : U.width = F.width (Divisor.deg D)) (f : F.Fits D ψ) (f' : V.Fits N ψ)
    (d : Disjoint (Y.sites ∪ U.sites) N.sites) (a : On (Y.sites ∪ U.sites)ᶜ A) (b : On (Y.sites ∪ U.sites)ᶜ B) (g : G) :
    rk (Y.frame D ⊓ A.pow _ ⊔ mixed Y pt D N (ψ.about g) ⊓ B.pow _) * U.unit = F.degree * rk (U.space ⊓ A ⊔ U.D N (ψ.about g) ⊓ B) := by
  obtain ⟨S, c, ⟨dY, dU⟩, sub, a, b⟩ : ∃ S : Set Site, S.Countable ∧ (Disjoint Y.sites S ∧ Disjoint U.sites S) ∧ N.sites ⊆ S ∧ On S A ∧ On S B := by
    obtain ⟨S, l, s, a⟩ := On.exists_countable a
    obtain ⟨T, k, t, b⟩ := On.exists_countable b
    exact ⟨_, (s.union t).union N.countable, ⟨by venn l k d, by venn l k d⟩, by simp, On.inl (On.inl a), On.inl (On.inr b)⟩
  obtain ⟨σ, fix, off⟩ := exists_perm_disjoint c U.countable Y.countable dY
  have apart : Disjoint (U.move σ).sites S := Site.image_of_fix fix ▸ (Set.disjoint_image_iff σ.injective).2 dU
  rw [← (perm σ).rk_eq (U.space ⊓ A ⊔ _), Hom.map_sup, Hom.map_inf, Hom.map_inf, ← Frame.D_move, N.move_eq_self fun s m => fix s (sub m), On.fixed a fix, On.fixed b fix,
    ← eq_div_iff U.unit_pos.ne']
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨h, k, near⟩ := F.near_mixed (M := U.move σ) g f.ample c dY (off.symm.union_right apart) w sub (F.algebraic f'.mem) ⟨V.move_mem m σ, f.small, f.wide.trans w.ge⟩
    (fits_full f') ε p
  have x : On (S ∪ (U.move σ).sites) ((U.move σ).space ⊓ A) := Class.inf _ (On.inr (Frame.on_space _)) (On.inl a)
  have y : On (S ∪ (U.move σ).sites) ((U.move σ).D N (ψ.about g) ⊓ B) := Class.inf _ (On.mono (Frame.on_D ..) (by grw [sub, Set.union_comm])) (On.inl b)
  have e := k.rk_eq (sup_le inf_le_left (inf_le_of_left_le (Frame.D_le_left ..))) (Class.sup _ x y)
  rw [k.sup inf_le_left x y, k.inf_pow a, k.inf_pow b, k.space, F.rk_frame f.ample, Frame.rk_space, ← w,
    show F.degree * G.vol U.width / ((U.move σ).unit * G.vol (U.move σ).width) = F.degree / U.unit from mul_div_mul_right _ _ (G.vol_pos U.width_pos).ne',
    ← mul_div_assoc, mul_comm] at e
  refine (congrArg (dist _) e).ge.trans ((abs_rk_sub_le ..).trans ?_)
  grw [dist_sup_sup, dist_self, dist_inf_inf, dist_comm, near]; simp

end SteinbergForms.Cover
