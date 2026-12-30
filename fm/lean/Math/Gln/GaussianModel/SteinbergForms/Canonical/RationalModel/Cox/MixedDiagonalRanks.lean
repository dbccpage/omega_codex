import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Paths

namespace SteinbergForms.Cover

open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hall RankTwoForms Filling Lin.Sub Lengths

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {P : Type} {G : DimGroup} [MulAction G P] {Y : Fibre n K}
  {V : Variety K G P} {pt : Y.Pt → P} {D : Filling.Divisor n} {N U : Frame K G P} {ψ : Cell G} {A B : K'.Sub Unit} (u : SitedFieldEmbedding K K')

omit [SteinbergRankThree.Datum] in
theorem Carries.exists_map {κ : Type} [Finite κ] {S} {R : K.Sub κ} {f} (h : Carries S R U f) : ∃ g, Carries S (u R) (U.map u) g ∧ ∀ X, g (u X) = u (f X) := by
  obtain ⟨d, ι, _, W, Θ, w, o, k, rfl⟩ := h
  exact ⟨_, ⟨d, ι, ‹_›, _, _, u.on w, u.on o, ⟨by simpa using congr(u $(k.1)), by simpa using congr(u $(k.2)), by simpa using congr(u $(k.3)),
    by simpa using congr(u $(k.4))⟩, rfl⟩, by simp⟩

theorem Framed.rk_mix_map (F : Framed Y V pt) (m : U ∈ V.frames) (w : U.width = F.width (Divisor.deg D)) (f : F.Fits D ψ) (f' : V.Fits N ψ)
    (d : Disjoint (Y.sites ∪ U.sites) N.sites) (a : On (Y.sites ∪ U.sites)ᶜ A) (b : On (Y.sites ∪ U.sites)ᶜ B) :
    rk (u (Y.frame D) ⊓ A.pow _ ⊔ u (mixed Y pt D N ψ) ⊓ B.pow _) = F.degree / U.unit * rk (u U.space ⊓ A ⊔ u (U.D N ψ) ⊓ B) := by
  obtain ⟨S, c, ⟨dY, dU⟩, sub, a, b⟩ : ∃ S : Set Site, S.Countable ∧ (Disjoint Y.sites S ∧ Disjoint U.sites S) ∧ N.sites ⊆ S ∧ On S A ∧ On S B := by
    obtain ⟨S, l, s, a⟩ := On.exists_countable a
    obtain ⟨T, k, t, b⟩ := On.exists_countable b
    exact ⟨_, (s.union t).union N.countable, ⟨by venn l k d, by venn l k d⟩, by simp, On.inl (On.inl a), On.inl (On.inr b)⟩
  obtain ⟨σ, fix, off⟩ := exists_perm_disjoint c U.countable Y.countable dY
  have apart : Disjoint (U.move σ).sites S := Site.image_of_fix fix ▸ (Set.disjoint_image_iff σ.injective).2 dU
  rw [← (perm σ).rk_eq (u U.space ⊓ A ⊔ _), Hom.map_sup, Hom.map_inf, Hom.map_inf, ← u.map_perm, ← u.map_perm, ← Frame.D_move, N.move_eq_self fun s m => fix s (sub m),
    On.fixed a fix, On.fixed b fix]
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨h, k, near⟩ := F.near_mixed (M := U.move σ) 1 f.ample c dY (off.symm.union_right apart) w sub (F.algebraic f'.mem) ⟨V.move_mem m σ, f.small, f.wide.trans w.ge⟩
    (fits_full f') ε p
  obtain ⟨g, k, same⟩ := k.exists_map u
  have x : On (S ∪ (U.move σ).sites) (((U.move σ).map u).space ⊓ A) := Class.inf _ (On.inr ((U.move σ).map u).on_space) (On.inl a)
  have y : On (S ∪ (U.move σ).sites) (u ((U.move σ).D N ψ) ⊓ B) := Class.inf _ (u.on (On.mono (Frame.on_D ..) (by grw [sub, Set.union_comm]))) (On.inl b)
  have e := k.rk_eq (sup_le inf_le_left (inf_le_of_left_le (u.mono (Frame.D_le_left ..)))) (Class.sup _ x y)
  rw [k.sup inf_le_left x y, k.inf_pow a, k.inf_pow b, k.space, same, Frame.map_space, u.rk_eq, u.rk_eq, F.rk_frame f.ample, Frame.rk_space, ← w,
    show F.degree * G.vol U.width / ((U.move σ).unit * G.vol (U.move σ).width) = F.degree / U.unit from mul_div_mul_right _ _ (G.vol_pos U.width_pos).ne', mul_comm] at e
  refine (congrArg (dist _) e).ge.trans ((abs_rk_sub_le ..).trans ?_)
  rw [Cell.about_one] at near
  grw [dist_sup_sup, dist_self, dist_inf_inf, dist_comm, u.dist_eq, near]; simp

end SteinbergForms.Cover

namespace SteinbergForms.Sections

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filling Cover Lifting _root_.SteinbergForms.Cycle
open Filling.Divisor (hodge)

variable [SteinbergRankThree.Datum] {G : DimGroup} {K Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {V : Variety Ω G P} {F : V.Ground} {S U W : Set Site} {β : ℕ → Cell G}
  [Tensor K] [ValuedField K] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {Y : Fibre n K} {Z : Y.Pt → Bool} {D : Filling.Divisor n} {j : PartialFieldEmb F.const K}

structure Acting.IsMixed (A : Acting S q Y Z) {ample : D.Ample} (p : (A.frames ample).Path U j) : Prop where
  reads : ∃ B, Lengths.Reads Y B (Lengths.value Y B) ∧ (∀ y, On p.stop.sites (B y)) ∧ p.rel = fun a => Lengths.sections Y (D + hodge n a) B
  ranks {K' : Lin} [Tensor K'] [ValuedField K'] (u : SitedFieldEmbedding K K') (a) : ∃ (T : Stop Ω G P Unit) (v c : ℝ), T.IsSlim F v ∧ T.sites ⊆ U ∧ ∀ X B : K'.Sub Unit, On Uᶜ X → On Uᶜ B →
    rk (u ((A.frames ample).frame a) ⊓ X.pow _ ⊔ u (p.rel a) ⊓ B.pow _) = c * rk (u (j T.space) ⊓ X ⊔ u (j (T.edgeDiagonal p.stop.toTuple id 1)) ⊓ B)

theorem Mapping.Over.isMixed [HasRationals K] {μ : Mapping G Y} (o : μ.Over F) (A : Acting S q Y Z) (ℓ : Line F W) (room : Room S U W Y) (three : 2 < n) (wide : μ.Wide D) {L}
    (long : max n (2 * G.m) < L) (slim : ∀ t, Cyc.FitsUnitWidthFrames V (β t) ∧ Cyc.FitsUnitWidthFrames V (β t).star) : A.IsMixed (o.path A ℓ room three wide long slim) := by
  refine ⟨⟨_, ((o.row ℓ room.inside).reads L _).1, fun _ => On.mono (Frame.on_K ..) ((o.sites_eq (ℓ.mem L)).trans (sites_alone _).symm).le, rfl⟩, fun u a => ?_⟩
  have one := wide.one.trans (μ.width_mono (b := Divisor.deg (D + hodge n a)) fun _ => by simp [hodge])
  obtain ⟨T, m, w, sub⟩ := exists_inside (F := F) room.spare fun k => one_pos.trans_le (one k)
  have s {α} := isSlim_alone (α := α) m fun k => ⟨w ▸ one k, le_ciSup (Set.finite_range _).bddAbove k⟩
  have f := o.fits m ((s (slim (L + 1)).1).fits (s (slim (L + 1)).1) ())
  have t := isSlim_alone (ℓ.mem L) (ℓ.width_mem L) (slim (L + 1)).1
  have le : Y.sites ∪ (o.frame T).sites ⊆ U := by rw [o.sites_eq m]; have := room.sub; grind
  refine ⟨_, _, μ.framed.degree / (o.frame T).unit, s (slim (L + 1)).2, (sites_alone T).trans_subset (sub.trans Set.sdiff_subset), fun X B x b => ?_⟩
  erw [A.frame_eq, space_alone, o.map_space m, o.emb_relations_alone m (ℓ.mem L) (w ▸ one) (ℓ.one_le L) (room.off.mono (sub.trans Set.sdiff_subset) (ℓ.sub L)) (slim _).1]
  exact μ.framed.rk_mix_map (D := D + hodge n a) u f.mem ((o.width m).trans w) ⟨fun k => (wide.ample k).trans_le (by simp [hodge]), f.small, f.wide.trans ((o.width m).trans w).le⟩
    (o.fits (ℓ.mem L) (t.fits t ())) (room.off.mono le ((o.sites_eq (ℓ.mem L)).trans_subset (ℓ.sub L))) (On.mono x (Set.compl_subset_compl.2 le)) (On.mono b (Set.compl_subset_compl.2 le))

end SteinbergForms.Sections
