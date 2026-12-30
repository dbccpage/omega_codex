import Gln.GaussianModel.QuaternionForms.Disc.ChangeOfGroup.LiftingPoints

noncomputable section
namespace QuaternionForms.Change
open GaussianFoundations.Laurent Set Function Filter MeasureTheory Green
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries

variable {F E D R κ : Type} [VField F] [VField E] [NRing R] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  {S : Scaling F D} {e : Const F →ᵣ 𝒪 E} {P : Profile D} {f g : Pair F} {ξ : 𝒪 F}

@[simp] theorem ev_inl (x : Point e) (a) : ev x (inl e a) = a := RTensor₂.lift_inl ..
@[simp] theorem ev_inr (x : Point e) (a) : ev x (inr e a) = x a := RTensor₂.lift_inr ..

theorem jets_dvd_iff [Nonempty κ] [Fintype κ] {ρ : Act R (𝒪 E)⟦X⟧} [ρ.Unital] {I τ J} (h : Jets (κ := κ) ρ I τ J) {a b}
    (p : ∀ f l, J (ρ a * f) l = τ a * J f l) (q : ∀ f l, J (ρ b * f) l = τ b * J f l) : τ a ∣ τ b ↔ ρ b ∈ img (ρ a) ⊔ I := by
  simp only [mem_img_sup, ← h.eq_zero]
  refine ⟨fun ⟨c, k⟩ => (h.onto fun l => c * J 1 l).imp fun u m => funext fun l => ?_, fun ⟨u, k⟩ => ?_⟩
  · rw [← mul_one (ρ b), map_sub, Pi.sub_apply, p, q, m, k]; simp [← mul_assoc]
  obtain ⟨w, o, -⟩ := h.exists_vector
  have := congrFun ((h.eq_zero _).2 (RIdeal.mul_mem ((h.eq_zero _).1 k) w)) Classical.ofNonempty
  rw [sub_mul, map_sub, Pi.sub_apply, mul_assoc, p, q, o, Act.apply_mul_one] at this
  exact ⟨_, sub_eq_zero.1 this⟩

theorem isUnit_pad {τ : Act R (𝒪 E)} {a : R} (p : a ⫫ τ) (h : ∀ᵐ x : Pt R ∂τ.measure, ‖x a‖ = 1) : IsUnit (τ.pad a : E) := by
  have := Act.integral_rank_le p
  rw [integral_congr_ae h] at this
  refine isUnit_iff_rank.2 ((GaussianFoundations.Laurent.rank_le_one _).antisymm ?_)
  simp [measureReal_def, Act.measure_univ] at this
  rw [Act.rank_pad]; linarith

theorem smul_snd {ρ : Act (Pair F) R} (y : 𝒪 F →ᵣ R) (h : ∀ a, a ⫫ ρ → ρ (ConfigurationRing.var F 1 a) = y a) (k : 𝔖) (a) (p : a ⫫ k • ρ) :
    (k • ρ) (ConfigurationRing.var F 1 a) = y a := by
  rw [Act.smul_apply, ← map_smul (ConfigurationRing.var F 1).hom, h _ (by simpa using p.smul k⁻¹)]; simp

variable [VComplete F] (Δ : Disc S) {y : Point e} (d : y.depth ≠ 0) (t : y.depth ≠ ∞) (s : Δ.Spans P f)
include d t s

theorem isUnit_origin {ρ : Act (Pair F) (𝒪 E)} [ρ.Unital] (h : ∀ᶠ a in far, ρ (ConfigurationRing.var F 1 a) = y a) (n : ξ ≠ 0) (o : ρ (ConfigurationRing.var F 0 ξ) = 0)
    (p : (f, ξ) ⫫ ρ) : IsUnit (ρ f : E) := by
  obtain ⟨z, h⟩ := h
  refine ρ.pad_eq (a := f) ▸ isUnit_pad (by apart!) (ρ.ae_mem_support.mono fun x m => ?_)
  have a : ((ConfigurationRing.var F 0).map x.hom).depth = ∞ := by
    by_contra i
    exact n ((NHom.depth_ne_top_iff _).1 i (by simpa using Act.eq_of_support (a := ConfigurationRing.var F 0 ξ) (b := 0) m (by apart!) (by apart) (by simpa)))
  have b : ((ConfigurationRing.var F 1).map x.hom).depth = y.depth :=
    (NHom.pt_eq_iff_depth ..).1 ((x.comap_eq _).symm.trans (Act.comap_of_support (z := z) m (by simpa using h)))
  obtain ⟨Q, l⟩ := P.exists_inside
  have := (Δ.within_of_spans s l (a.trans_ne (by simp)) (b.trans_ne d) (by rw [Δ.G_origin_left a, b]; finiteness)).unit
  rwa [show Point.pair _ _ = x.hom from ConfigurationRing.hom_ext (by simp) (by simp), isUnit_iff_rank] at this

variable [VComplete E] (u : Δ.Vanishes P g)
include u

theorem dvd_origin {ρ : Act (Pair F) (𝒪 E)} (h : ∀ a, a ⫫ ρ → ρ (ConfigurationRing.var F 1 a) = y a) (n : ξ ≠ 0) (o : ρ (ConfigurationRing.var F 0 ξ) = 0)
    (p : (f, g, ξ) ⫫ ρ) : ρ f ∣ ρ g := by
  obtain ⟨Q, pos⟩ := (Profile.frequently_thin_pos (1 : D)).exists
  obtain ⟨m, τ, J, j, μ⟩ := exists_lattice Δ.toPreDisc Q d t
  obtain ⟨z, k⟩ : ∃ z : Frame, (∀ a : Ext e, a ⫫ z → a ⫫ τ ∧ ∀ f l, J (action e Δ.toSeriesSpace a * f) l = τ a * J f l) ∧
      (∀ a, a ⫫ z → action e Δ.toSeriesSpace (inl e a) = C a) ∧ ∀ a, a ⫫ z → action e Δ.toSeriesSpace (inr e a) = Δ.actOver e a := by
    obtain ⟨z₁, a⟩ := (far_apart τ).and j.act
    obtain ⟨z₂, b⟩ := action_inl (e := e) Δ.toSeriesSpace
    obtain ⟨z₃, c⟩ := action_inr (e := e) Δ.toSeriesSpace
    obtain ⟨z, l⟩ := exists_frame (z₁, z₂, z₃)
    simp only [lies_prod] at l
    exact ⟨z, fun _ p => a _ (l.1.of_frame p), fun _ p => b _ (l.2.1.of_frame p), fun _ p => c _ (l.2.2.of_frame p)⟩
  wlog q : (ρ, f, g) ⫫ (z, Δ.frames) generalizing ρ f g ξ
  · obtain ⟨w, q⟩ := exists_apart_copy (ρ, f, g) (z, Δ.frames)
    simpa using map_dvd (MulSemiringAction.toRingHom 𝔖 _ w⁻¹) (this (ξ := w • ξ) (PreDisc.spans_smul.2 s) (PreDisc.vanishes_smul.2 u)
      (smul_snd _ h w) (by rwa [smul_ne_zero_iff_ne]) (by rw [map_smul, Act.smul_apply_smul, o, smul_zero]) (p.smul w) q)
  let ν := ρ.comp (ConfigurationRing.var F 0).hom.toAct
  have c a (p : a ⫫ ρ) : ν (𝒪.ofConst F a) = e a := by simpa [ν] using h _ ((𝒪.ofConst F).apart p)
  obtain ⟨θ, _, r, i⟩ := exists_pair_act (z := (z, f, g, ξ)) (c := (inl e).comp e) ((inl e).toAct.comp ν) ⟨inr e, by simp⟩
    ((far_apart ρ).mono fun a p => congrArg (inl e) (c a p)) (by unfold ν; apart!)
  replace i a (p : a ⫫ θ) (q : a ⫫ ρ) := i a p (by unfold ν; apart)
  have E₁ a (p : a ⫫ (θ, ρ)) : ev y (θ a) = ρ a := by
    refine ConfigurationRing.eq_of_apart ((ev y).toAct.comp θ) ρ (Fin.forall_fin_two.2 ⟨?_, ?_⟩) p <;> intro a p <;> rw [apart_prod] at p <;>
      simp [i a p.1 p.2, ν, h a p.2]
  let sw := (ConfigurationRing.var F (1 : Fin 2)).pair (ConfigurationRing.var F 0)
  have E₂ a (p : a ⫫ (θ, ρ, z, Δ.frames)) : action e Δ.toSeriesSpace (θ a) = ν.series (Δ.pair (sw a)) := by
    refine ConfigurationRing.eq_of_apart ((action e _).comp θ) (ν.series.comp (Δ.pair.comp sw.toAct)) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) p <;> intro a p <;>
      simp only [apart_prod, prod_apart] at p q
    · simpa [i a p.1 p.2.1, sw, Δ.pair_snd (Δ.apart_frames p.2.2.2 0)] using k.2.1 (ν a) (by unfold ν; apart!)
    · have : Δ.act a ⫫ ρ := Act.apply_apart (Δ.act_apart (Δ.apart_frame (by apart!)).symm) p.2.1
      ext1
      simp [i a p.1 p.2.1, sw, Δ.pair_fst (Δ.apart_frames p.2.2.2 0), k.2.2 a p.2.2.1, Δ.actOver_apply, c _ (Series.coeff_apart₁ this)]
  have kf := k.1 (θ f) (by apart!)
  have kg := k.1 (θ g) (by apart!)
  have := hasConst_ext e
  have ce := continuous_ev S d
  rw [← E₁ f (by apart!), ← E₁ g (by apart!), ← Pt.hom_pt_dvd]
  refine Act.dvd_of_support ?_ kg.1 kf.1 (isUnit_pad kf.1 ?_) ((jets_dvd_iff j kf.2 kg.2).2 (Submodule.mem_sup_left (mem_img.2 ?_)))
  · have o := Q.support_measure ▸ Q.mem_tsupport pos
    rw [Measure.mem_support_iff_forall] at o ⊢
    exact fun U u => μ ▸ lt_of_lt_of_le (by simpa using o _ (ce.continuousAt.preimage_mem_nhds (by simpa))) (Measure.le_map_apply ce.aemeasurable U)
  · rw [μ, ae_map_iff ce.aemeasurable (measurableSet_eq_fun (Pt.lowerSemicontinuous_rank _).measurable measurable_const)]
    refine .of_forall fun σ => (Pt.rank_pt _).trans (isUnit_iff_rank.1 ?_)
    refine isUnit_origin Δ (y := S.move σ y) (by simpa using d) (by rw [S.depth_move]; finiteness) s (ρ := (ev _).toAct.comp θ) ?_ n
      (by simp [i ξ (by apart!) (by apart!), ν, o]) (by apart!)
    filter_upwards [far_apart θ, far_apart ρ] with a p q using by simp [i a p q]
  rw [E₂ f (by apart!), E₂ g (by apart!)]
  exact map_dvd _ (mem_img.1 ((PreDisc.spans_iff (by apart!)).1 (Δ.spans_swap s) ((PreDisc.vanishes_iff (by apart!)).1 u.swap)))

theorem dvd_mod {α : Act (Pair F) (𝒪 E)⟦X⟧} (h : ∀ a, a ⫫ α → α (ConfigurationRing.var F 1 a) = C (y a)) (n : ξ ≠ 0) {N} (o : X ^ (N + 1) ∣ α (ConfigurationRing.var F 0 ξ))
    (p : (f, g, ξ) ⫫ α) : (∃ q, X ^ (N + 1) ∣ α g - α f * q) ∧ ∀ q, X ^ (N + 1) ∣ α f * q → X ^ (N + 1) ∣ q := by
  have co (r : Fin (N + 1) → 𝒪 E) (j : Fin (N + 1)) : coeff j (∑ i, X ^ i.1 * C (r i)) = r j := by
    simp [PowerSeries.X_pow_mul, PowerSeries.coeff_X_pow, Fin.val_inj]
  have B : IsBasisMod C (img (X ^ (N + 1) : (𝒪 E)⟦X⟧)) (fun _ : Fin (N + 1) => 1) fun i => X ^ i.1 := by
    refine ⟨by simp, by simp, fun f => ⟨fun i => coeff i f, ?_⟩, fun r => ?_⟩ <;> rw [mem_img, PowerSeries.X_pow_dvd_iff]
    · exact fun m l => by rw [map_sub, co _ ⟨m, l⟩, sub_self]
    · exact fun k i => by rw [one_mul, ← co r, k _ i.2]
  obtain ⟨w, U, -⟩ := exists_units (Const E) N ()
  replace U := U.map (𝒪.ofConst E)
  obtain ⟨τ, one, j⟩ := exists_jets B U (NHom.id _).toAct (.of_forall fun a => (PowerSeries.commute_X_pow _ _).mem_stab)
    (.of_fixed (by simp [funext_iff]))
  simp only [mul_one, U.sum] at one
  obtain ⟨z, k⟩ := j.act
  obtain ⟨z', c⟩ := j.scalar (Series.constHom _ _) (.of_forall fun _ => rfl)
  wlog q : (α, f, g, ξ) ⫫ (z, τ) generalizing α f g ξ
  · obtain ⟨w, q⟩ := exists_apart_copy (α, f, g, ξ) (z, τ)
    have m (w : 𝔖) {a : (𝒪 E)⟦X⟧} (l : X ^ (N + 1) ∣ a) : X ^ (N + 1) ∣ w • a := by simpa using map_dvd (MulSemiringAction.toRingHom 𝔖 _ w) l
    obtain ⟨⟨r, a⟩, b⟩ := this (ξ := w • ξ) (PreDisc.spans_smul.2 s) (PreDisc.vanishes_smul.2 u)
      (smul_snd ((Series.constHom Unit _).comp y.hom) h w) (by rwa [smul_ne_zero_iff_ne])
      (by rw [map_smul, Act.smul_apply_smul]; exact m w o) (p.smul w) q
    exact ⟨⟨w⁻¹ • r, by simpa [smul_sub] using m w⁻¹ a⟩, fun r l => by simpa using m w⁻¹ (b (w • r) (by simpa using m w l))⟩
  have h' a (p : a ⫫ τ.comp α) : τ.comp α (ConfigurationRing.var F 1 a) = y a :=
    (Act.agrees_of_apart (τ := y.hom.toAct) (α, z') fun a p => by
      exact (congrArg τ (h a (apart_prod.1 p).1)).trans ((c (y a) (y.hom.apart (apart_prod.1 p).2)).trans (by simp [one]))).apply_hom p NHom.toAct_apart.symm
  have : (τ.comp α).Unital := ⟨by simpa using h' 1 one_apart⟩
  have o' : τ.comp α (ConfigurationRing.var F 0 ξ) = 0 := by
    simpa using (jets_dvd_iff j (k 0 zero_apart) (k (α (ConfigurationRing.var F 0 ξ)) (by apart!))).2 (Submodule.mem_sup_right (mem_img.2 o))
  have kf := k (α f) (by apart!)
  have p' : (f, g, ξ) ⫫ τ.comp α := (Act.comp_apart (prod_apart.1 (apart_prod.1 q).2).2.symm p.symm).symm
  simp only [← mem_img]
  refine ⟨mem_img_sup.1 ((jets_dvd_iff j kf (k (α g) (by apart!))).1 (dvd_origin Δ d t s u h' n o' (by apart!))), fun r m => ?_⟩
  rw [← j.eq_zero] at m ⊢
  exact funext fun l => 𝒪.ext ((isUnit_origin Δ d t s ((far_apart _).mono h') n o' (by apart!)).mul_right_eq_zero.1
    (congrArg 𝒪.val ((kf r l).symm.trans (congrFun m l))))

theorem dvd_series {α : Act (Pair F) (𝒪 E)⟦X⟧} (h : ∀ᶠ a in far, α (ConfigurationRing.var F 1 a) = C (y a))
    (o : ∀ N, ∃ ξ ≠ 0, ξ ⫫ α ∧ X ^ (N + 1) ∣ α (ConfigurationRing.var F 0 ξ)) (p : (f, g) ⫫ α) : IsLeftRegular (α f) ∧ α f ∣ α g := by
  obtain ⟨z, h⟩ := h
  have k N := (o N).elim fun ξ ⟨n, q, o⟩ => dvd_mod Δ d t s u (fun a p =>
    (Act.agrees_of_apart (ρ := α.comp (ConfigurationRing.var F 1).hom.toAct) (τ := ((Series.constHom Unit _).comp y.hom).toAct) z h).apply_hom p NHom.toAct_apart.symm) n o (by apart!)
  choose q l using fun N => (k N).1
  have x {a b : (𝒪 E)⟦X⟧} (h : ∀ n, X ^ (n + 1) ∣ a - b) : a = b :=
    sub_eq_zero.1 (PowerSeries.ext fun n => PowerSeries.X_pow_dvd_iff.1 (h n) n n.lt_add_one)
  refine ⟨fun a b (h : _ * _ = _ * _) => x fun n => (k n).2 _ (by simp [mul_sub, h]), .mk fun n => coeff n (q n), x fun n => ?_⟩
  rw [← sub_add_sub_cancel _ (α f * q n), ← mul_sub]
  refine dvd_add (l n) (((PowerSeries.commute_X_pow _ _).mem_stab (b := X ^ (n + 1))) _ (mem_img.2 (PowerSeries.X_pow_dvd_iff.2 fun m i => ?_)) |> mem_img.1)
  simpa using PowerSeries.X_pow_dvd_iff.1 ((k m).2 (q n - q m) (by simpa [mul_sub] using dvd_sub (l m) ((pow_dvd_pow X i).trans (l n)))) m m.lt_add_one

end QuaternionForms.Change
