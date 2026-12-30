import Gln.GaussianModel.QuaternionForms.Disc.Equation.Origin

noncomputable section
namespace QuaternionForms.Equations
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open PowerSeries (X C)
open Series (inVar)
open scoped ENNReal PowerSeries Pointwise

variable {F D : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} {A B P : Profile D}
  {T : SeriesSpace F} {K K' : RIdeal (𝒪 F)⟦X⟧} {q : Const F} {b : (Const F)⟦X⟧} {a : Pair F} {i j : Fin 2}

abbrev ConstBlock (K : RIdeal (𝒪 F)⟦X⟧) (q : Const F) (b : (Const F)⟦X⟧) : Prop := IsConstBasis K (fun _ : Unit => q) fun _ => b

theorem inVar_comp (j : Fin 2) : (inVar j).comp (C (R := 𝒪 F)) = MvPowerSeries.C := RingHom.ext (by simp)

theorem len_back {I J : RIdeal (MvPowerSeries (Fin 2) (𝒪 F))} {q b} (h : IsBlock (inVar j) I q b) (l : I ≤ J) :
    SLen ⊤ J = SLen ⊤ (back (inVar j) b J) := by
  rw [← along_back h l, SLen, ← inVar_comp j]; rfl

theorem measurable_len_move (S : Scaling F D) (a : Pair F) : Measurable fun σ => len ((S.move σ (.id F)).pair (.id F) a : F) := by
  have := (S.continuousOn_move fun _ : Fin 2 => Point.id F).comp_continuous (f := fun σ => (![σ, 1], (NHom.id (𝒪 F)).pt)) (by fun_prop)
    (by simp [Point.depth])
  convert (Pt.measurable_len a).comp this.measurable with σ
  simp only [comp_apply, Pt.len_comap, NHom.len_pt, NHom.id_apply, Point.pair]
  congr; ext1 i; fin_cases i <;> simp

variable [VComplete F]

theorem exists_block (Δ : PreDisc S) (l : P.mass ≤ 1) : ∃ q b, ConstBlock (Δ.K P) q b ∧ Lies (range (Δ.frames 0)) (q, b) ∧ ‖q‖ = P.mass := by
  obtain ⟨n, p, b, H, -, r⟩ := exists_basis Δ P
  obtain ⟨e, o, k⟩ := exists_orthogonal_ranks p (r ▸ l)
  choose x y xy yx ex xp py ye using fun i => exists_equivalent (o.idem i) (Const.ext (congrArg 𝒪.val (H.idem i))) (k i)
  have m (i j) : y i * e j = if i = j then y i else 0 := by rw [← ye i, mul_assoc, o.mul_eq]; simp
  have m' (i j) : y i * x j = if i = j then p i else 0 := by rw [← ex, ← mul_assoc, m]; split <;> simp [*]
  have s (t : 𝒪 F) : (𝒪.ofConst F).series (∑ i, b i * C (y i)) * C t = ∑ i, (𝒪.ofConst F).series (b i) * C (𝒪.ofConst F (y i) * t) := by
    simp [Finset.sum_mul, mul_assoc]
  have G : ConstBlock (Δ.K P) (∑ i, e i) (∑ i, b i * C (y i)) := by
    refine ⟨fun _ => by rw [← map_mul, o.isIdempotentElem_sum.eq], fun _ => ?_, fun f => ⟨fun _ => ∑ j, 𝒪.ofConst F (x j) * H.rem f j, ?_⟩, fun t h _ => ?_⟩
    · simp only [s, ← map_mul, Finset.mul_sum, m]; simp
    · simp only [Fintype.sum_unique, s, Finset.mul_sum, ← mul_assoc, ← map_mul (𝒪.ofConst F), m']
      simpa [apply_ite (𝒪.ofConst F), H.idem_rem] using H.sub_rem f
    · rw [Fintype.sum_unique, s] at h
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => by rw [← xy, ← xp, map_mul, map_mul, mul_assoc, mul_assoc, H.free _ h, mul_zero]
  obtain ⟨g, f, l⟩ := exists_lies_zero Δ (∑ i, e i, ∑ i, b i * C (y i))
  exact ⟨_, _, f P ▸ basis_smul G g, l, by
    rw [rank_smul, ← (Const.incl F).rank_map, map_sum]
    exact (Valued.Residue.rank_sum (o.map (Const.incl F).toRingHom) .univ).trans (by simp [k, r])⟩

omit [VComplete F] in
theorem lies_unit {U} (l : Lies U (q, b)) : Lies U (fun _ : Unit => q, fun _ : Unit => b) := by simpa [lies_pi] using l

theorem block_two (k : T.IsKernel K) (n : i ≠ j) (l : Lies (range (T.frames 0)) (q, b)) (H : ConstBlock K q b) :
    IsBlock (inVar j) (T.ideal K i (.var j : Arg 2 (𝒪.ofConst F))) (C (𝒪.ofConst F (T.perm i • q))) (vec T i b) := k.basis_ideal n (lies_unit l) H

theorem exists_jet (k : T.IsKernel K) (l : Lies (range (T.frames 0)) (q, b)) (H : ConstBlock K q b) (h : a ⫫ T.frames) :
    ∃ r, r ⫫ T.others ∧ r ∣ 1 - ConfigurationRing.base F _ q ∧ IsJet K (fun _ : Unit => b) (T.pair a * (𝒪.ofConst F).series b) fun _ => r := by
  obtain ⟨f, rfl, lf⟩ := k.exists_img
  obtain ⟨lq, lb⟩ := lies_prod.1 l
  simp only [IsJet, Fintype.sum_unique, map_mul, NHom.series_series, Point.hom_comp, RIdeal.push_img]
  obtain ⟨-, e⟩ : (ConfigurationRing.var F (1 : Fin 2)).hom.series (T.pair a) ∈ RIdeal.stab (img ((ConfigurationRing.var F 0).hom.series f)) ∧ ∃ r : Pair F,
      (ConfigurationRing.var F 1).hom.series (T.pair a) * (ConfigurationRing.base F _).series b - (ConfigurationRing.base F _).series b * C r ∈ img ((ConfigurationRing.var F 0).hom.series f) := by
    refine pair_induction (T.apart_frames h 0) (Fin.forall_fin_two.2 ⟨fun a h => ?_, fun a h => ?_⟩) ?_ ?_
    · have s := RIdeal.mem_stab_img.1 (k.stable (T.frames_zero_fst ▸ Frame.apart_fst h))
      simp only [T.pair_fst h, RIdeal.mem_stab_img, mem_img]
      exact ⟨by simpa [T.actOver_apply] using map_dvd (ConfigurationRing.var F (0 : Fin 2)).hom.series s,
        _, by simpa [T.actOver_apply] using map_dvd (ConfigurationRing.var F (0 : Fin 2)).hom.series (mem_img.1 (H.sub_rem ((𝒪.ofConst F).series (T.act a * b))))⟩
    · have := lf.of_frame h; have := lb.of_frame h
      rw [T.pair_snd h, NHom.series_C₁]
      exact ⟨(Apart.comm (by apart)).mem_stab, ConfigurationRing.var F 1 a, by rw [sub_eq_zero.2 (Apart.comm (by apart)).eq]; simp⟩
    · rintro a a' ⟨s, r, m⟩ ⟨s', r', m'⟩
      exact ⟨by simpa using add_mem s s', r + r', by simpa [add_mul, mul_add, sub_add_sub_comm] using add_mem m m'⟩
    · rintro a a' - ⟨s, r, m⟩ ⟨s', r', m'⟩
      exact ⟨by simpa using mul_mem s s', r * r', by simpa [mul_sub, sub_mul, mul_assoc] using add_mem (s _ m') (RIdeal.mul_mem m (C r'))⟩
  obtain ⟨r, m, p⟩ := ((T.pair_apart_others h).prod (T.apart_others_of_lies (lies_pair lb lf))).exists_fresh e fun g e r m => by
    simp only [Prod.smul_mk, Prod.mk.injEq] at e
    simpa only [RIdeal.copy_img, smul_sub, smul_mul', ← map_smul, e, Series.copy_C₁] using (RIdeal.smul_mem_copy (g := g)).2 m
  have i := congrArg (ConfigurationRing.var F (0 : Fin 2)).hom (H.idem ())
  have j := congrArg (ConfigurationRing.var F (0 : Fin 2)).hom.series (H.mul ())
  simp only [map_mul, NHom.series_series, Point.hom_comp, NHom.series_C₁, Point.const] at i j
  have := T.apart_others_of_lies lq
  exact ⟨ConfigurationRing.base F _ q * r * ConfigurationRing.base F _ q + (1 - ConfigurationRing.base F _ q), by apart, ⟨1 - ConfigurationRing.base F _ q, by simp [mul_sub, add_mul, sub_mul, mul_assoc, i]⟩,
    by simpa [mul_add, mul_sub, sub_mul, ← mul_assoc, j, mul_assoc _ ((ConfigurationRing.base F (Fin 2)).series b)] using RIdeal.mul_mem m (C (ConfigurationRing.base F _ q))⟩

theorem len_tower (Δ : PreDisc S) (small : B.mass ≤ 1) (h : a ⫫ Δ.frames) : SLen ⊤ (tower Δ.1 (Δ.K B) (Δ.K A) 0 1 ⊔ img (inVar 0 (Δ.pair a))) =
    ∫⁻ σ, len ((S.move σ (.id F)).pair (.id F) a : F) ∂(B.conv A).measure := by
  obtain ⟨q, b, H, l, -⟩ := exists_block Δ small
  have k := Δ.isKernel B
  obtain ⟨r, p, d, J⟩ := exists_jet k l H h
  have G := block_two k zero_ne_one l H
  have o := Δ.apart_others_of_lies l
  have two := J.two k zero_ne_one (lies_prod.1 (lies_unit l)).2 (mul_apart (Δ.pair_apart_others h) (by apart!))
  have st := k.arg₂_mem_stab (i := 0) (.var 1 : Arg 2 _) (.var 0) (.pt (.id F)) (by simp) h
  rw [← Δ.subst_pair (by simp) h, Δ.subst_pt] at st
  have e : back (inVar 1) (vec Δ.1 0 b) (tower Δ.1 (Δ.K B) (Δ.K A) 0 1) ⊔ img (Δ.perm 1 • Δ.pair (Δ.perm 1 • r)) =
      Δ.perm 1 • Δ.K A ⊔ img (Δ.perm 1 • Δ.pair (Δ.perm 1 • r)) := by
    refine le_antisymm (sup_le (fun u m => ?_) le_sup_right) (sup_le_sup_right (fun u m => Submodule.mem_sup_right (S := Δ.ideal _ _ _) ?_) _)
    · have m := (mem_tower k (Δ.isKernel A) zero_ne_one (lies_unit l) H fun _ => u).1 (by simpa using m) ()
      obtain ⟨w, d⟩ := d
      have := congrArg (fun a => Δ.perm 1 • Δ.pair (Δ.perm 1 • a)) d
      simp only [smul_sub, smul_one, map_sub, ← map_smul (ConfigurationRing.base F _), pair_base _ (Δ.perm_apart (prod_apart.1 o).1 one_ne_zero)] at this
      refine Submodule.mem_sup.2 ⟨_, m, (1 - C (𝒪.ofConst F q)) * u, RIdeal.mul_mem (mem_img.2 ⟨_, by simpa using this⟩) _, by simp [sub_mul]⟩
    · simpa [vec] using mul_inVar_mem (Δ.isKernel A) zero_ne_one ((𝒪.ofConst F).series.lies (lies_prod.1 l).2) m
  obtain ⟨f, i, -⟩ := (Δ.isKernel A).exists_img
  have M := measurable_len_move S a
  rw [tower, len_back G (le_sup_of_le_left le_sup_left), back_sup G le_sup_left (r := Δ.perm 1 • Δ.pair (Δ.perm 1 • r)) (by simpa using st)
    (by simpa [vec, Act.smul_apply] using two), ← tower, e, ← i, RIdeal.copy_img, gauge_copy, i, len_eq₀ (Δ.perm_apart p one_ne_zero),
    Profile.lintegral_measure_conv _ _ M, lintegral_lintegral_swap (by exact (M.comp measurable_mul).aemeasurable)]
  refine lintegral_congr fun τ => ?_
  have move (σ : D) (a : Pair F) : len ((S.move (σ * τ) (.id F)).pair (.id F) a : F) =
      .ofReal (expo τ) * len ((S.move σ (.id F)).pair (S.move τ⁻¹ (.id F)) a : F) := by
    rw [← S.len_apply, ← S.coe_int, ← NHom.comp_apply]; congr 3
    exact ConfigurationRing.hom_ext (by simp) (by simp [Fin.forall_fin_two, ← S.int_mul])
  have h₀ := ((ConfigurationRing.var F 0).pair (S.move τ⁻¹ (ConfigurationRing.var F (1 : Fin 2)))).apart h
  have one := Δ.len_eq B h₀
  have fix : (S.int τ⁻¹).comp (𝒪.ofConst F) = 𝒪.ofConst F := by ext1; simp
  rw [show SLen ⊤ _ = _ from along_back H le_sup_left Len, back_sup H le_rfl (r := (Point.id F).pair (S.move τ⁻¹ (.id F)) r)
    (pair_mem_stab k (Δ.apart_frames h₀ 0)) (by simpa [pair_move _ (Δ.apart_frames h 0), fix] using Δ.ker_id.le (J.pair (.id F) (S.move τ⁻¹ (.id F)))), back_self H,
    sup_eq_right.2 (img_le_img.2 (by simpa using map_dvd ((Point.id F).pair (S.move τ⁻¹ (.id F))) d)), Len_top_img] at one
  have := move 1 r
  simp only [one_mul, S.move_one] at this
  simp only [map_smul, 𝒪.coe_smul, len_smul, this, one, move, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← NHom.comp_apply]
  congr! 6
  exact ConfigurationRing.hom_ext (by simp) (by simp [Fin.forall_fin_two])

end QuaternionForms.Equations
