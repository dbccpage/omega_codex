import Gln.GaussianModel.QuaternionForms.Disc.ChangeOfGroup.Transfer
import Gln.GaussianModel.QuaternionForms.Disc.Equation.TheoremsPart02
import Gln.GaussianModel.QuaternionForms.Zeros.Lattice.Resultant

noncomputable section
namespace QuaternionForms.Change
open GaussianFoundations.Laurent Set Function Filter MeasureTheory Green
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries

variable {F F' E D D' R κ : Type} [VField F] [VField F'] [VField E] [NRing R]
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling F' D'} {φ : 𝒪 F →ᵣ 𝒪 F'} {π : ScaledHom D' D} {e : Const F' →ᵣ 𝒪 E} {P Q A : Profile D} {f g : Pair F}

theorem jets_rk [Fintype κ] {ρ : Act R (𝒪 E)⟦X⟧} [ρ.Unital] {I τ J} (h : Jets (κ := κ) ρ I τ J) :
    SRk ⊤ I = Fintype.card κ * .ofReal ‖(τ 1 : E)‖ := by
  have k : Green.sub I = J.ker := Submodule.ext fun f => (h.eq_zero f).symm
  have r : J.range = .pi univ fun _ => img (τ 1) := by
    refine le_antisymm (fun _ ⟨f, e⟩ l _ => mem_img.2 ⟨_, e ▸ (h.one_mul f l).symm⟩) fun r m => ?_
    choose c e using fun l => mem_img.1 (m l trivial)
    exact (h.onto c).imp fun f k => funext fun l => (k l).trans (e l).symm
  rw [Green.along_eq, sub_top, k, ← Rk.map_bot, Submodule.map_top, r, ← Submodule.pi_univ_bot, Rk.pi]; simp

theorem exists_measure (ρ : Act R (𝒪 E)⟦X⟧) [ρ.Unital] (b : R) (c : Colattice (img (ρ b))) (j : 𝒪 E →ᵣ R) (s : ∀ᶠ c in far, ρ (j c) = C c) :
    ∃ μ : Measure (Pt R), μ univ = SRk ⊤ (img (ρ b)) ∧ (∀ᵐ p ∂μ, p ∈ Pt.above j) ∧
      ∀ᶠ a in far, SLen ⊤ (img (ρ b) ⊔ img (ρ a)) = ∫⁻ p, p.len a ∂μ ∧ (ρ b ∣ ρ a → ∀ᵐ p : Pt R ∂μ, p.hom a = 0) := by
  obtain ⟨m, p, u, B⟩ := c
  obtain ⟨w, U, a⟩ := exists_units (Const E) m (ρ, b, (Fin.cons 0 p : _ → 𝒪 E), (Fin.cons 0 u : _ → (𝒪 E)⟦X⟧))
  obtain ⟨τ, -, J⟩ := exists_jets (basis_cons B) (U.map (𝒪.ofConst E)) ρ ((far_apart b).mono fun _ p => (p.comm.map ρ).mem_stab)
    ((a.of (by simp +contextual [funext_iff, ← map_smul])).symm.of fun g e => by
      simp only [Prod.smul_mk, Prod.mk.injEq] at e; simp [← Act.smul_apply_smul, e])
  obtain ⟨z, s⟩ := J.scalar j s
  refine ⟨(m + 1 : ℝ≥0∞) • τ.measure, by simp [jets_rk J, Act.measure_univ], Measure.ae_smul_measure (Act.ae_mem_above s) _, ?_⟩
  filter_upwards [J.len_eq, far_apart τ, J.act] with a l p k
  refine ⟨by simp [l, Act.len_pad p], fun d => Measure.ae_smul_measure (τ.ae_mem_support.mono fun x m => ?_) _⟩
  simpa using Act.eq_of_support m p zero_apart (by simpa using (jets_dvd_iff J (a := 0) (by simp) k).2 (Submodule.mem_sup_right (mem_img.2 d)))

section
variable (h : S'.Above S φ π)

theorem pair_up {c : Const F' →ᵣ R} (x y : Point c) (a) : x.pair y (up h a) = (down h x).pair (down h y) a := by
  rw [← NHom.comp_apply]; congr 1; exact ConfigurationRing.hom_ext (by simp) (by simp)

theorem depth_down (x : Point e) : (down h x).depth = x.depth * φ.depth := φ.depth_comp _ (.inl h.depth_ne_top)
theorem down_ne_zero {x : Point e} (d : x.depth ≠ 0) : (down h x).depth ≠ 0 := depth_down h x ▸ mul_ne_zero d h.depth_ne_zero
theorem down_move (x : Point e) (σ) : down h (S'.move σ x) = S.move (π σ) (down h x) := Point.ext (by simp [h.comm])

variable [VComplete F] [VComplete F'] (Δ : Disc S) (T : SeriesSpace F')

theorem dvd_up (s : Δ.Spans P f) (u : Δ.Vanishes P g) (p : f ⫫ T.pair) (q : g ⫫ T.pair) :
    IsLeftRegular (T.pair (up h f)) ∧ T.pair (up h f) ∣ T.pair (up h g) := by
  refine dvd_series Δ (y := down h (.id F')) h.depth_ne_zero h.depth_ne_top s u (α := T.pair.comp (up h).toAct)
    ((far_apart _).mono fun a p => by simpa using T.pair_snd (φ.apart p)) (fun N => ?_) (by apart)
  obtain ⟨M, m, k⟩ := T.exists_cofinal
  have l := ENNReal.toReal_pos h.depth_ne_zero h.depth_ne_top
  obtain ⟨a, w⟩ := Valued.Depth.exists_int F (s := M * (N + 1 : ℕ) / φ.depth.toReal) (by positivity) (lt_add_one _)
  obtain ⟨g, p⟩ := exists_apart_copy a T.frames
  have := T.lies_pair.of_frame (T.apart_frames p 0)
  refine ⟨g • a, fun z => (w.smul g).unit.ne_zero (congrArg 𝒪.val z), .symm (by apart), ?_⟩
  have v := φ.le_v_depth (a := g • a) ENNReal.ofReal_toReal_le l.le (w.smul g).le
  rw [mul_div_cancel₀ _ l.ne'] at v
  rw [Act.comp_apply, NHom.coe_toAct, up_var, T.pair_fst (φ.apart (T.apart_frames p 0)), ← (𝒪.ofConst F').series_X₁, ← map_pow]
  exact map_dvd _ ((k _ _ (φ.apart (T.apart_frame p))).1 v)

theorem exists_monic (P) {p : Pair F → Prop} (k : ∀ᶠ g in far, p g) (z : Frame) : ∃ (ξ w : 𝒪 F) (a : Pair F) (s t : ℝ),
    ξ ⫫ z ∧ w ⫫ z ∧ Within 0 s (ξ : F) ∧ 0 < t ∧ t ≤ v (w : F) ∧ ∃ g, g = ConfigurationRing.var F 0 ξ + ConfigurationRing.var F 1 w * a ∧ Δ.Vanishes P g ∧ p g := by
  obtain ⟨Q, l⟩ := P.exists_inside
  obtain ⟨A, n⟩ := (Profile.thin_ne_zero (1 : D)).exists
  obtain ⟨B, f⟩ := Q.exists_fitsInside A
  rw [← Profile.mass_pos] at n
  have c := Δ.covering (x := .id F) (y := Δ.residue.origin _) (s := A.mass) f.fits (by rw [Δ.G_origin_right Δ.residue.depth_origin]; simp [Point.depth])
  rw [Δ.ker_origin, Δ.ker_id] at c
  obtain ⟨ξ, u⟩ := Valued.Depth.exists_int F (s := B.mass + 1) (by linarith [B.mass_nonneg]) (lt_add_one _)
  obtain ⟨w, a, -, i, v⟩ := Δ.exists_vanishes_monic l B.mass_nonneg c ((EReal.coe_lt_coe (lt_add_one _)).trans_le u.le) (half_pos n).le (half_lt_self n)
  obtain ⟨z', k⟩ := k
  obtain ⟨g, q⟩ := exists_apart_copy (ξ, w, a) (z, z')
  simp only [Prod.smul_mk] at q
  exact ⟨g • ξ, g • w, g • a, _, _, by apart!, by apart!, ⟨(u.smul g).unit, 𝒪.v_nonneg _, (u.smul g).inv⟩, half_pos n, (i.smul g).le, _, rfl,
    by simpa using (PreDisc.vanishes_smul (g := g)).2 v, k _ (by apart!)⟩

theorem colattice_up (s : Δ.Spans P f) (p : f ⫫ T.pair) : Colattice (img (T.pair (up h f))) := by
  obtain ⟨ξ, w, a, r, t, i, j, u, pos, l, g, o, v, q⟩ := exists_monic Δ P (far_apart (T.pair, f)) (T.frames 0)
  have d := ENNReal.toReal_pos h.depth_ne_zero h.depth_ne_top
  obtain ⟨n, k⟩ := (act_dvd T (T.lies_frames_zero (Frame.lies _) |>.of_frame (φ.apart i))
    (φ.within_depth (ENNReal.ofReal_toReal h.depth_ne_top).symm d.le u)).exists
  obtain ⟨b, -, -, B⟩ := exists_division k apart_unit
  obtain ⟨M, m⟩ := (Resultant.eventually_le ((EReal.coe_pos.2 (mul_pos d pos)).trans_le (φ.le_v_depth ENNReal.ofReal_toReal_le d.le l))).exists
  replace B := (B.map_of_dvd (𝒪.ofConst F').toRingHom k).perturb (b := T.pair (up h g)) (m := n)
    (by simpa using map_dvd (PowerSeries.map (𝒪.ofConst F').toRingHom) k) (Resultant.complete_levels M) fun n => by
      simpa [o, T.pair_fst (φ.apart i), T.pair_snd (φ.apart j), T.actOver_apply] using (Resultant.levels F' M).mul_right m _
  obtain ⟨left, c, e⟩ := dvd_up h Δ T s v p (by apart!)
  have reg {x} (z : c * x = 0) : x = 0 := B.regular (by rw [e, mul_assoc, z, mul_zero])
  have e' : c * T.pair (up h f) = T.pair (up h g) := left (by simpa only [← mul_assoc, ← e] using (((apart_prod.1 q).2.comm.map (up h)).map T.pair).eq)
  convert Colattice.colon ⟨_, _, _, B.toIsBasisMod⟩ c
  ext x
  simp only [RIdeal.mem_colon, mem_img, ← e']
  exact ⟨mul_dvd_mul_left c, fun ⟨y, k⟩ => ⟨y, sub_eq_zero.1 (reg (by rw [mul_sub, k, mul_assoc, sub_self]))⟩⟩

theorem rk_up [VComplete E] (res : ConstResidue F') {x : Point e} (d : x.depth ≠ 0) (s : Δ.IsEqn P Q f) (l : Q ⋐ A) (p : f ⫫ T.frames) :
    Colattice (img (x.hom.series (T.pair (up h f)))) ∧
      SRk ⊤ (img (x.hom.series (T.pair (up h f)))) ∈ Icc (φ.depth * .ofReal P.mass) (φ.depth * .ofReal A.mass) := by
  obtain ⟨_, m, q, b, i, -, B, -⟩ := (colattice_up h Δ T s.spans (T.lies_pair.of_frame (T.apart_frames p 0))).exists_division
  rw [i] at B
  have r {E : Type} [VField E] (e : Const F' →ᵣ 𝒪 E) a : ‖(e a : E)‖ = ‖a‖ := ((𝒪.incl E).comp e).rank_map a
  have k {E : Type} [VField E] [VComplete E] {e : Const F' →ᵣ 𝒪 E} (x : Point e) (d : x.depth ≠ 0) :
      SRk ⊤ (img (x.hom.series (T.pair (up h f)))) = ∑ i, .ofReal ‖q i‖ := (rk_basis (B.division_at x.hom d).toIsBasisMod).trans (by simp [r])
  let a := (Point.id F).pair (Δ.residue.origin _) f
  have G P : Δ.G P (.id F) (Δ.residue.origin _) = .ofReal P.mass := by rw [Δ.G_origin_right Δ.residue.depth_origin]; simp [Point.depth]
  have w := φ.within_depth (ENNReal.ofReal_toReal h.depth_ne_top).symm ENNReal.toReal_nonneg
    (Δ.within_of_spans s.spans l (by simp [Point.depth]) (by simp) ((G A).trans_ne (by simp)))
  have p' : φ a ⫫ T.frame := φ.apart (NHom.apart _ (T.apart_frame p))
  have o : (res.origin (𝒪.ofConst F')).hom.series (T.pair (up h f)) = T.actOver (𝒪.ofConst F') (φ a) := by
    refine ConfigurationRing.eq_of_apart ((res.origin (𝒪.ofConst F')).hom.series.toAct.comp (T.pair.comp (up h).toAct))
      ((T.actOver (𝒪.ofConst F')).comp (φ.comp ((Point.id F).pair (Δ.residue.origin _))).toAct)
      (Fin.forall_fin_two.2 ⟨fun a p => ?_, fun a p => ?_⟩) p
    · ext1; simp [T.pair_fst (φ.apart (T.apart_frames p 0)), T.actOver_apply]
    have : res.red (φ a) = forth h (Δ.residue.red a) := res.red_eq_iff.2 <| by
      simpa [map_const h] using (φ.rks_zero_depth h.depth_ne_zero (a - 𝒪.ofConst F (Δ.residue.red a))).trans (Δ.residue.red_eq_iff.1 rfl)
    simp [T.pair_snd (φ.apart (T.apart_frames p 0)), T.actOver_apply, map_const h, this, T.const ((forth h).apart (NHom.apart _ (T.apart_frame p)))]
  obtain ⟨n, v⟩ := (act_dvd T p' w).exists
  obtain ⟨_, -, -, u⟩ := exists_division v apart_unit
  have : SRk ⊤ (img (T.actOver (𝒪.ofConst F') (φ a))) = SRk ⊤ (img (T.act (φ a))) :=
    (rk_basis (u.map_of_dvd (𝒪.ofConst F').toRingHom v).toIsBasisMod).trans (rk_basis u.toIsBasisMod).symm
  rw [k x d, ← k (res.origin (𝒪.ofConst F')) (by simp), o, this, T.rk_eq p' ⟨_, by simpa using w⟩, φ.len_depth (.inl h.depth_ne_zero), ← G, ← G]
  exact ⟨⟨_, _, _, (B.division_at x.hom d).toIsBasisMod⟩, mul_le_mul_right (Δ.G_le_len s.vanishes) _,
    mul_le_mul_right (Δ.len_le_G s.spans l (by simp [Point.depth]) (by simp)) _⟩

end

variable [VComplete F] [VComplete F'] [VComplete E] (h : S'.NearQuot S φ π) (Δ : Disc S) (Δ' : Disc S')

theorem eventually_zeros {x : Point e} (d : x.depth ≠ 0) (l : Q ⋐ A) : ∀ᶠ f in far, Δ.IsEqn P Q f → ∃ μ : Measure (Pt (Ext e)),
    μ univ ∈ Icc (φ.depth * .ofReal P.mass) (φ.depth * .ofReal A.mass) ∧ (∀ᵐ p ∂μ, ∃ σ, π σ ∈ tsupport A ∧ p = (ev (S'.move σ x)).pt) ∧
      ∀ᶠ a in far, SLen ⊤ (img (action e Δ'.toSeriesSpace (snd x (up h.toAbove f))) ⊔ img (action e Δ'.toSeriesSpace a)) = ∫⁻ p, p.len a ∂μ := by
  have fa := (far_hom (action_snd Δ'.toSeriesSpace x) (up h.toAbove)).and (far_apart Δ'.pair)
  filter_upwards [fa, far_apart Δ'.frames] with f k p s
  obtain ⟨c, r⟩ := k.1 ▸ rk_up h.toAbove Δ Δ'.toSeriesSpace Δ'.residue d s l p
  obtain ⟨μ, m, ab, H⟩ := exists_measure _ _ c (inl e) (action_inl _)
  refine ⟨μ, m ▸ r, ?_, H.mono fun _ => And.left⟩
  have z : ∀ᶠ g in far, Δ.Vanishes Q g → ∀ᵐ p : Pt (Ext e) ∂μ, p.hom (snd x (up h.toAbove g)) = 0 := by
    filter_upwards [fa, far_hom H ((snd x).comp (up h.toAbove))] with g k' H v
    exact H.2 (by simpa only [NHom.comp_apply, k, k'] using map_dvd x.hom.series (dvd_up h.toAbove Δ _ s.spans v k.2 k'.2).2)
  obtain ⟨B, l₁, l₂⟩ := l.exists_between
  obtain ⟨g, -, v⟩ := Δ.exists_eqn l₁ ()
  obtain ⟨j, z₁⟩ := far_copy z g
  replace v := (PreDisc.isEqn_smul (g := j)).2 v
  obtain ⟨ξ, w, a, _, t, -, -, u, pos, le, _, rfl, v', z₂⟩ := exists_monic Δ Q z default
  filter_upwards [ab, z₁ v.vanishes, z₂ v'] with p ab z₁ z₂
  let y i := (ConfigurationRing.var F' i).map (p.hom.comp (snd x))
  obtain ⟨i, gr⟩ := Pt.exists_ground ab
  have y₁ : (y 1).hom = i.int.comp x.hom := NHom.ext (by simp [← gr, y, snd])
  have d₁ : (y 1).depth ≠ 0 := by simpa [Point.depth, y₁, NHom.depth_comp] using d
  have d₀ : (down h.toAbove (y 0)).depth ≠ 0 := fun o => by
    have a₀ := NHom.rks_depth_zero _ o le_rfl ξ
    have a₁ := (NHom.rks_zero_depth _ (down_ne_zero h.toAbove d₁) w).trans (rks_eq_zero ((EReal.coe_pos.2 pos).trans_le le))
    have : down h.toAbove (y 0) ξ = down h.toAbove (y 1) w * -p.hom (snd x (up h.toAbove a)) := by simpa [y, eq_neg_iff_add_eq_zero] using z₂
    rw [isUnit_iff_rank.1 u.unit, this, 𝒪.coe_mul] at a₀
    linarith [a₀.ge.trans (rks_mul_int_le (𝒪.v_nonneg _) _ _)]
  have top := Δ.len_le_G v.spans l₂ d₀ (down_ne_zero h.toAbove d₁)
  rw [← pair_up, show (y 0).pair (y 1) = p.hom.comp (snd x) from ConfigurationRing.hom_ext (by simp) (by simp [y]), NHom.comp_apply, z₁] at top
  obtain ⟨σ, m, o⟩ : ∃ σ ∈ tsupport A, down h.toAbove (y 0) = S.move σ (down h.toAbove (y 1)) := by
    by_contra! n; simpa using top.trans_lt (Δ.G_lt_top n)
  obtain ⟨σ, rfl⟩ := h.surjective σ
  rw [← down_move] at o
  obtain ⟨τ, n, o⟩ := Δ'.exists_move h (x := y 0) (y := S'.move σ (y 1)) (by simpa using d₁) fun a => congr($o a)
  refine ⟨τ * σ, by simpa [n], p.pt_hom.symm.trans (.trans (congrArg _ ?_) (Pt.pt_int_comp _ i))⟩
  refine RTensor₂.hom_ext (by simp [← gr]) fun a => .trans (by simp [y, snd]) (congr($o a).trans ?_)
  simp [y₁]

end QuaternionForms.Change
