import Gln.GaussianModel.QuaternionForms.Disc.ChangeOfGroup.Quotient

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter MeasureTheory Green
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries

variable {F F' E E' D D' B ι : Type} [VField F] [VField F'] [VField E] [VField E'] [NRing B]
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling F' D'} {φ : 𝒪 F →ᵣ 𝒪 F'} {π : ScaledHom D' D}

namespace Change

theorem exists_pair_act {c : Const F →ᵣ B} {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ} (ρ : Act (𝒪 F) B) (y : Point c)
    (h : ∀ᶠ a in far, ρ (𝒪.ofConst F a) = c a) (p : ρ ⫫ z) :
    ∃ τ : Act (Pair F) B, τ.Unital ∧ τ ⫫ z ∧ ∀ a, a ⫫ τ → a ⫫ ρ → τ (ConfigurationRing.var F 0 a) = ρ a ∧ τ (ConfigurationRing.var F 1 a) = y a := by
  obtain ⟨w, h⟩ := h
  obtain ⟨τ, q, o, -, k⟩ := RTensor.exists_act (fun _ : Fin 2 => 𝒪.ofConst F) c.toAct ![ρ, y.hom.toAct]
    (Fin.forall_fin_two.2 ⟨Act.agrees_of_apart w h, fun _ _ _ => y.const _⟩)
    (by simp [Pairwise, Apart.commutes NHom.toAct_apart, Apart.commutes NHom.toAct_apart.symm]) NHom.toAct_apart
    (p.of fun g e => funext (by simpa))
  exact ⟨τ, ⟨o.trans (map_one c)⟩, q, fun a l m => ⟨(k 0).apply_hom l m, (k 1).apply_hom l NHom.toAct_apart.symm⟩⟩

theorem measure_eq_map {ρ : Act (Pair F) (𝒪 E)} {τ : Act B (𝒪 E)} {χ : Pair F →ᵣ B}
    (h : ∀ᶠ a in far, ∀ i, ρ (ConfigurationRing.var F i a) = τ (χ (ConfigurationRing.var F i a))) : ρ.measure = τ.measure.map (Pt.comap χ) :=
  let ⟨z, h⟩ := h; Act.measure_eq_map (z := z) fun _ => ConfigurationRing.eq_of_apart ρ (τ.comp χ.toAct) fun i a p => h a p i

theorem scale_pt (x : 𝒪 F →ᵣ 𝒪 E) (y : 𝒪 F →ᵣ 𝒪 E') (a : x.depth ≠ 0) (b : x.depth ≠ ∞) (c : y.depth ≠ 0) (d : y.depth ≠ ∞) :
    x.pt.scale (y.depth.toReal / x.depth.toReal) = y.pt := Pt.ext_rks fun s u _ => by
  have p := ENNReal.toReal_pos a b
  have q := ENNReal.toReal_pos c d
  rw [Pt.rks_scale (div_pos q p), Pt.rks_pt, Pt.rks_pt, x.rks_depth (ENNReal.ofReal_toReal b).symm p, y.rks_depth (ENNReal.ofReal_toReal d).symm q]
  congr 1; field_simp

variable [VComplete F'] (Δ' : Disc S') (h : S'.IsQuot S φ π)
include Δ' h

theorem exists_fixed_jets : ∃ (P : Profile D') (τ : Act (Pair F') (𝒪 F')) (ρ : Act (𝒪 F') (𝒪 F)),
    τ.measure = P.measure.map (fun σ => ((S'.move σ (.id F')).pair (.id F')).pt) ∧
      ∀ᶠ a in far, φ (ρ a) = τ (ConfigurationRing.var F' 0 a) ∧ τ (ConfigurationRing.var F' 1 a) = a := by
  obtain ⟨P, m⟩ : ∃ P : Profile D, (P.comap π).mass = 1 :=
    let ⟨P, n⟩ := (Profile.thin_ne_zero (1 : D)).exists; ⟨P.mass⁻¹ • P, by simp [P.mass_comap h.surjective, n]⟩
  obtain ⟨u, p, -, -, k⟩ := Δ'.exists_complements
  obtain ⟨r, B⟩ := k 1 (by simp)
  have o : p 1 = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit (isUnit_iff_rank.2 r)).1 (B.idem ())
  replace B := Δ'.isBasisMod_ker (P := P.comap π) (x := .id F') (p := fun _ : Fin 1 => 1) (b := fun _ => u)
    (by simpa [m, o] using B.reindex finOneEquiv) (by simp [Point.depth])
  rw [Δ'.ker_id] at B
  obtain ⟨τ, o, J⟩ := exists_jets B (u := fun _ _ => 1) ⟨by simp, by simp⟩ Δ'.pair ((far_apart _).mono fun _ => pair_mem_stab (Δ'.isKernel _))
    ⟨univ, lies_pair (Nominal.lies _) (lies_pair ((Δ'.isKernel _).lies.mono (subset_univ _)) (Nominal.lies _)), .of_fixed (by simp [funext_iff])⟩
  replace o : τ 1 = 1 := by simpa using o
  have e : ∀ᶠ a in far, τ a = B.rem (Δ'.pair a * (𝒪.ofConst F').series u) 0 := J.act.mono fun a k => by
    have := k ((𝒪.ofConst F').series u) 0
    rwa [jet_apply, jet_apply, Fin.sum_univ_one, Fin.sum_univ_one, B.rem_basis 0 0, one_mul, one_mul, eq_comm, show ite _ _ _ = (1 : 𝒪 F') from rfl, mul_one] at this
  obtain ⟨z, k⟩ : ∀ᶠ a in far, φ (invFun φ (τ (ConfigurationRing.var F' 0 a))) = τ (ConfigurationRing.var F' 0 a) ∧ τ (ConfigurationRing.var F' 1 a) = a := by
    filter_upwards [far_hom e (ConfigurationRing.var F' 0).hom, far_apart (Δ'.frames 0), J.scalar (ConfigurationRing.var F' 1).hom ((far_apart _).mono fun _ => Δ'.pair_snd)]
      with a e p s
    refine ⟨invFun_eq (h.fixed fun σ o => e ▸ rem_fixed Δ' B o ?_ 0), by simpa [o] using s⟩
    rw [Δ'.pair_fst p, SeriesSpace.actOver_apply, ← map_mul]; ext1; simp only [NHom.coeff_series₁, S'.int_const]
  have i := φ.depth_ne_top_iff.1 h.depth_ne_top
  have f a (p : a ⫫ (z, τ)) := (k a (apart_prod.1 p).1).1
  obtain ⟨ρ, -, -, e, -⟩ := Act.exists_of_partial (w := (z, τ)) (fun a => invFun φ (τ (ConfigurationRing.var F' 0 a))) apart_unit
    (fun g e a p => i (by rw [f _ (e ▸ p.smul g), map_smul φ, f _ p, map_smul, Act.smul_eq_iff.1 (congrArg Prod.snd e)]))
    (fun a b p q => i (by rw [f _ (add_apart p q), map_add φ, f _ p, f _ q]; simp))
    (fun a b p q => i (by rw [f _ (mul_apart p q), map_mul φ, f _ p, f _ q]; simp))
  refine ⟨P.comap π, τ, ρ, by simpa using measure_pair Δ'.toPreDisc (m := 0) J, ?_⟩
  filter_upwards [far_apart (z, τ), far_apart ρ] with a p q using e a p q ▸ k a (apart_prod.1 p).1

theorem exists_fixed_lattice : ∃ ρ : Act (𝒪 F') (𝒪 F), (∀ᶠ a in far, φ (ρ (𝒪.ofConst F' a)) = 𝒪.ofConst F' a) ∧
    ∃ τ : Act (Pair F) (𝒪 F), (∀ᶠ a in far, τ (ConfigurationRing.var F 0 a) = ρ (φ a) ∧ τ (ConfigurationRing.var F 1 a) = a) ∧
      ∀ t > 0, ∀ᵐ p ∂τ.measureAt (φ.pt.scale t), ∃ σ, (ConfigurationRing.var F 0).EqAt (S.move (π σ) (ConfigurationRing.var F 1)) p := by
  obtain ⟨P, τ', ρ, m, k⟩ := exists_fixed_jets Δ' h
  have c : ∀ᶠ a in far, φ (ρ (𝒪.ofConst F' a)) = 𝒪.ofConst F' a := (far_hom k (𝒪.ofConst F')).mono fun a k => by rw [k.1]; simpa using k.2
  obtain ⟨τ, -, -, e⟩ := exists_pair_act (ρ.comp φ.toAct) (.id F)
    ((far_hom c (forth h.toAbove)).mono fun a k => φ.depth_ne_top_iff.1 h.depth_ne_top (by simpa [map_const h.toAbove] using k)) apart_unit
  replace e := (far_apart _).mp ((far_apart _).mono e)
  refine ⟨ρ, c, τ, e, fun t p => ?_⟩
  have c := continuous_pair S' (x := .id F') (by simp [Point.depth]) (.id F')
  have u := Pt.continuous_scale (R := Pair F) p
  rw [τ.measureAt_scale p, Act.measureAt_pt, measure_eq_map (τ := τ') (χ := up h.toAbove) (by
    filter_upwards [e, far_hom k φ] with a e k using by simp [e, k]), m, Measure.map_map (by fun_prop) c.measurable,
    Measure.map_map u.measurable ((Pt.measurable_comap _).comp c.measurable)]
  have c := u.comp ((Pt.continuous_comap (up h.toAbove)).comp c)
  filter_upwards [(ae_map_iff c.aemeasurable (P.isCompact_tsupport.image c).isClosed.measurableSet).2
    (P.ae_pos.mono fun σ l => ⟨σ, P.mem_tsupport l, rfl⟩)]
  rintro _ ⟨σ, -, rfl⟩
  exact ⟨σ, (Point.eqAt_scale _ _ p).2 ((Point.eqAt_pt _ _ (NHom.comp _ _)).2 (Point.ext (by simp [h.comm])))⟩

variable [VComplete F] [HasConst B] {c : Const F' →ᵣ B} (z : 𝒪 F →ᵣ B) (k : ∀ a b, φ b = 𝒪.ofConst F' a → z b = c a) (y : B →ᵣ 𝒪 E) (d : (y.comp z).depth ≠ 0)
include k d

omit [VComplete F] in
theorem exists_amalgam : ∃ p : Pt (RTensor₂ c (𝒪.ofConst F')), ∀ {E : Type} [VField E] (β : B →ᵣ 𝒪 E), β.pt = y.pt →
    ∃ (E' : Type) (_ : VField E') (j : E →ᵥ E') (χ : RTensor₂ c (𝒪.ofConst F') →ᵣ 𝒪 E'), χ.pt = p ∧
      (∀ b, χ (RTensor₂.inl _ _ b) = j.int (β b)) ∧ ∀ a, χ (RTensor₂.inr _ _ (φ a)) = χ (RTensor₂.inl _ _ (z a)) := by
  by_cases t : (y.comp z).depth = ∞
  · have o a : NHom.id B (c a) = c.comp Δ'.residue.red (𝒪.ofConst F' a) := by simp
    refine ⟨_, fun {E} _ β e => ⟨E, _, .id E, β.comp _, congrArg (Pt.comap _) e, fun b => congrArg β (RTensor₂.lift_inl _ _ o b), fun a => ?_⟩⟩
    obtain ⟨b, f⟩ := h.fixed (a := 𝒪.ofConst F' (Δ'.residue.red (φ a))) (by simp)
    have := (β.comp z).depth_eq_top_iff.1 (((β.comp z).pt_eq_iff_depth (y.comp z)).1 (congrArg (Pt.comap z) e) ▸ t) (a - b)
      (by rw [← φ.rks_zero_depth h.depth_ne_zero, map_sub, f]; exact Δ'.residue.red_eq_iff.1 rfl)
    exact .symm (by simpa [k _ _ f, sub_eq_zero] using this)
  obtain ⟨ρ, s, τ₂, e, m⟩ := exists_fixed_lattice Δ' h
  obtain ⟨w, s⟩ := s
  obtain ⟨τ, -, o, l, r⟩ := RTensor₂.exists_act c (𝒪.ofConst F') (NHom.id B).toAct (z.toAct.comp ρ)
    (Act.agrees_of_apart w fun a p => (k _ _ (s a p)).symm) NHom.toAct_apart.commutes apart_unit apart_unit
  have : τ.Unital := ⟨o⟩
  have := (RTensor₂.serves_inl c (VField.serves (E := F'))).hasConst
  have pos := div_pos (ENNReal.toReal_pos d t) (ENNReal.toReal_pos h.depth_ne_zero h.depth_ne_top)
  let x : Point (((RTensor₂.inl c (𝒪.ofConst F')).comp c).comp (forth h.toAbove)) := down h.toAbove ⟨RTensor₂.inr _ _, by simp⟩
  specialize m _ pos
  rw [scale_pt φ (y.comp z) h.depth_ne_zero h.depth_ne_top d t, Act.measureAt_pt,
    measure_eq_map (τ := y.toAct.comp τ) (χ := x.pair ⟨(RTensor₂.inl _ _).comp z, by simp [k _ _ (map_const h.toAbove _)]⟩) (by
      filter_upwards [e, far_apart τ, far_apart (z.toAct.comp ρ)] with a e p q
      simp [x, e, l.apply_hom (z.apart p) NHom.toAct_apart.symm, r.apply_hom (φ.apart p) (φ.apart q)])] at m
  obtain ⟨p, ⟨σ, f⟩, m⟩ := ((ae_of_ae_map (by fun_prop) m).and (Act.ae_mem_support _)).exists
  have n a : RTensor₂.inl c (𝒪.ofConst F') (c a) = (RTensor₂.inr _ _).comp (S'.int σ⁻¹) (𝒪.ofConst F' a) := by simp
  let u := RTensor₂.lift _ _ n
  refine ⟨p.comap u, fun β e => ?_⟩
  rw [← Act.measureAt_pt, ← e, Act.measureAt_pt] at m
  have H := (β.toAct.comp τ).envelope
  obtain ⟨q, m', rfl⟩ := H.agrees.exists_support m
  obtain ⟨j, g⟩ := Pt.exists_ground (Act.support_subset_above H.base m')
  have i := H.hom_eq (z := τ) (φ := RTensor₂.inl _ _) (y := β) fun b p => by simp [l.apply_hom p NHom.toAct_apart.symm]
  refine ⟨_, _, j, (q.hom.comp H.φ).comp u, by simp only [← Pt.comap_pt, Pt.pt_hom], fun b => ?_, fun a => ?_⟩
  · simpa [u, ← g] using congr(q.hom ($i b))
  · rw [Point.eqAt_comap, Point.eqAt_comap] at f
    simpa [u, x, h.comm, ← S.int_mul] using congr($f (S.int (π σ)⁻¹ a))

theorem exists_orbit : ∃ p : Pt (RTensor₂ c (𝒪.ofConst F')), ∀ {E : Type} [VField E] {e : Const F' →ᵣ 𝒪 E} (β : B →ᵣ 𝒪 E) (x : Point e),
    β.pt = y.pt → (∀ a, x (φ a) = β (z a)) → ∃ (σ : D') (χ : RTensor₂ c (𝒪.ofConst F') →ᵣ 𝒪 E), π σ = 1 ∧ χ.pt = p ∧
      (∀ b, χ (RTensor₂.inl _ _ b) = β b) ∧ ∀ a, χ (RTensor₂.inr _ _ a) = x (S'.int σ a) := by
  refine (exists_amalgam Δ' h z k y d).imp fun p H E _ e β x l m => ?_
  obtain ⟨E', _, j, χ, rfl, f, g⟩ := H β l
  have o a : β (c a) = e a := let ⟨b, f⟩ := h.fixed (a := 𝒪.ofConst F' a) (by simp); by rw [← k _ _ f, ← m, f, x.const]
  rw [← ((β.comp z).pt_eq_iff_depth (y.comp z)).1 (congrArg (Pt.comap z) l), ← show x.hom.comp φ = β.comp z from NHom.ext m,
    φ.depth_comp _ (.inl h.depth_ne_top)] at d
  obtain ⟨σ, n, s⟩ := Δ'.exists_move h.nearQuot (x := ⟨χ.comp (RTensor₂.inr _ _), by simp [f, o]⟩) (y := x.map j.int)
    (by simpa [Point.depth, NHom.depth_comp] using left_ne_zero_of_mul d) (by simp [f, g, m])
  replace o a : β (c a) = (S'.move σ x).hom (𝒪.ofConst F' a) := by simp [o]
  refine ⟨σ, RTensor₂.lift _ _ o, n, ?_, by simp, by simp⟩
  rw [← Pt.pt_int_comp _ j]; congr 1
  exact RTensor₂.hom_ext (by simp [f]) fun a => by simpa using congr($s a).symm

omit Δ' h k d [HasConst B]

@[instance_reducible] def pairs : NRing (𝒪 E × 𝒪 E') where
  smul_one := smul_one
  smul_mul := smul_mul'
  lies := Nominal.lies
  commute h := Prod.ext (apart_prod.1 (prod_apart.1 h).1).1.comm (apart_prod.1 (prod_apart.1 h).2).2.comm

attribute [local instance] pairs

def both (f : B →ᵣ 𝒪 E) (g : B →ᵣ 𝒪 E') : B →ᵣ 𝒪 E × 𝒪 E' := ⟨f.toRingHom.prod g.toRingHom, by simp⟩

@[simp] theorem both_apply (f : B →ᵣ 𝒪 E) (g : B →ᵣ 𝒪 E') (a) : both f g a = (f a, g a) := rfl

def IsGraph (k : Const F' →ᵣ 𝒪 E × 𝒪 E') (Γ : NSubring (𝒪 E × 𝒪 E')) : Prop := ∀ a ∈ Γ, k.Moves a ∧ ∀ s, lenTo s (a.1 : E) = lenTo s (a.2 : E')

omit [VComplete F'] in
theorem IsGraph.exists_maximal {k : Const F' →ᵣ 𝒪 E × 𝒪 E'} {Γ} (g : IsGraph k Γ) : ∃ M, Γ ≤ M ∧ Maximal (IsGraph k) M :=
  zorn_le_nonempty₀ {Γ | IsGraph k Γ} (fun c s l Γ m => by
    have : Nonempty c := ⟨⟨Γ, m⟩⟩
    have k {a} := Subring.mem_iSup_of_directed (S := fun Γ : c => Γ.1.toSubring) (x := a) l.directedOn.directed_val
    exact ⟨⟨_, fun g _ m => k.2 ((k.1 m).imp fun Γ => Γ.1.smul_mem' g)⟩, fun a m => (k.1 m).elim fun Γ => s Γ.2 a, fun Γ m _ n => k.2 ⟨⟨Γ, m⟩, n⟩⟩) Γ g

include Δ' h in
theorem mem_maximal {e : Const F' →ᵣ 𝒪 E} {e' : Const F' →ᵣ 𝒪 E'} {Γ} (g : Maximal (IsGraph (both e e')) Γ) (x : Point e) (x' : Point e')
    (d : x.depth ≠ 0) (m : ∀ a, (x (φ a), x' (φ a)) ∈ Γ) : ∃ σ, π σ = 1 ∧ ∀ a, (S'.move σ x a, x' a) ∈ Γ := by
  let c := (both e e').codRestrict Γ fun a => let ⟨b, f⟩ := h.fixed (a := 𝒪.ofConst F' a) (by simp); by simpa [f] using m b
  have v : c.Serves := NHom.serves_iff.2 fun a f => by
    obtain ⟨_, b, ⟨θ, rfl⟩, p, k⟩ := (g.1 _ a.2).1 f
    refine ⟨θ, c θ * a * c ↑θ⁻¹, θ.isUnit, (NHom.apart_iff (φ := Γ.incl) Subtype.val_injective).1 ?_, by simp [mul_assoc, ← map_mul]⟩
    change both e e' θ * a * both e e' ↑θ⁻¹ ⫫ f
    rwa [k, mul_assoc, ← map_mul, θ.mul_inv, map_one, mul_one]
  have := v.hasConst
  let β : Γ →ᵣ 𝒪 E := NHom.comp ⟨.fst _ _, fun _ _ => rfl⟩ Γ.incl
  let β' : Γ →ᵣ 𝒪 E' := NHom.comp ⟨.snd _ _, fun _ _ => rfl⟩ Γ.incl
  obtain ⟨p, H⟩ := exists_orbit Δ' h (c := c) (((both x.hom x'.hom).comp φ).codRestrict Γ m)
    (fun a b f => Subtype.ext (show (x (φ b), x' (φ b)) = (e a, e' a) by simp [f])) β
    ((φ.depth_comp x.hom (.inl h.depth_ne_top)).trans_ne (mul_ne_zero d h.depth_ne_zero))
  obtain ⟨σ, χ, n, rfl, l, r⟩ := H β x rfl fun _ => rfl
  obtain ⟨σ', χ', n', s, l', r'⟩ := H β' x' (Pt.ext (funext₂ fun s a => ((g.1 _ a.2).2 s).symm)) fun _ => rfl
  have G : IsGraph (both e e') (both χ χ').range := by
    rintro _ ⟨a, rfl⟩
    refine ⟨?_, fun r => congr(($s).lenTo r a).symm⟩
    convert ((v.trans (RTensor₂.serves_inl c (VField.serves (E := F')))).moves a).map (both χ χ')
    exact NHom.ext fun b => (Prod.ext (l _) (l' _)).symm
  exact ⟨σ'⁻¹ * σ, by simp [n, n'], fun a => g.2 G (fun b m => ⟨RTensor₂.inl _ _ ⟨b, m⟩, Prod.ext (l _) (l' _)⟩)
    ⟨RTensor₂.inr _ _ (S'.int σ'⁻¹ a), by simp [r, r', ← S'.int_mul]⟩⟩

end Change

namespace Disc
open Change
set_option linter.unusedSectionVars false
variable [VComplete F] [VComplete F'] {e : Const F →ᵣ 𝒪 E}

theorem exists_lift (Δ' : Disc S') (h : S'.IsQuot S φ π) (r : ConstResidue F) (x : ι → Point e) (d : ∀ i, (x i).depth ≠ 0) :
    ∃ (E' : Type) (_ : VField E') (_ : VComplete E') (j : E →ᵥ E') (e' : Const F' →ᵣ 𝒪 E') (x' : ι → Point e'), ∀ i a, x' i (φ a) = j.int (x i a) := by
  classical
  obtain ⟨b, k⟩ := exists_back h r
  have fin (s : Finset ι) : ∃ (E' : Type) (_ : VField E') (j : E →ᵥ E') (x' : ι → Point (j.int.comp (e.comp b))), ∀ i ∈ s, ∀ a, x' i (φ a) = j.int (x i a) := by
    induction s using Finset.induction with
    | empty => exact ⟨E, _, .id E, fun _ => Δ'.residue.origin _, by simp⟩
    | insert i s n H =>
      obtain ⟨E₁, _, j, y, H⟩ := H
      have := (VField.serves (E := E₁)).hasConst
      obtain ⟨p, A⟩ := exists_amalgam Δ' h (c := j.int.comp (e.comp b)) (j.int.comp (x i).hom)
        (fun a c f => by simp [φ.depth_ne_top_iff.1 h.depth_ne_top (f.trans (k a).symm)]) (.id _) (by simpa [NHom.depth_comp] using d i)
      obtain ⟨E₂, _, j', χ, -, f, g⟩ := A _ rfl
      refine ⟨E₂, _, j'.comp j, update (fun l => ⟨j'.int.comp (y l).hom, fun a => congrArg j'.int ((y l).const a)⟩) i
        ⟨χ.comp (RTensor₂.inr _ _), fun a => by simp [f]; rfl⟩, ?_⟩
      refine (Finset.forall_mem_insert ..).2 ⟨fun a => ?_, fun l m a => ?_⟩
      · rw [update_self]; exact (g a).trans (f _)
      · rw [update_of_ne (ne_of_mem_of_not_mem m n)]; exact congrArg j'.int (H l m a)
  let l := RTensor₂.inl (e.comp b) (ConfigurationRing.base F' ι)
  let u := RTensor₂.inr (e.comp b) (ConfigurationRing.base F' ι)
  obtain ⟨p, a, m⟩ := (Pt.isClosed_above l).isCompact.inter_iInter_nonempty (fun i => ⋂ a, {p | p.hom (u (ConfigurationRing.var F' i (φ a))) = p.hom (l (x i a))})
    (fun i => isClosed_iInter fun a => Pt.isClosed_hom_eq ..) fun s => by
      obtain ⟨E', _, j, y, H⟩ := fin s
      have o a : j.int (e.comp b a) = ConfigurationRing.lift y (ConfigurationRing.base F' ι a) := by simp
      exact ⟨(RTensor₂.lift _ _ o).pt, Pt.pt_mem_above.2 ⟨j, by simp [l]⟩, by simpa [l, u] using H⟩
  obtain ⟨j, g⟩ := Pt.exists_ground a
  exact ⟨_, _, inferInstance, j, _, fun i => (ConfigurationRing.var F' i).map (p.hom.comp u), by simpa [← g] using m⟩

attribute [local instance] pairs in
theorem lift_unique (Δ' : Disc S') (h : S'.IsQuot S φ π) (χ : ConfigurationRing F ι →ᵣ ConfigurationRing F' ι) (k : ∀ i a, χ (ConfigurationRing.var F i a) = ConfigurationRing.var F' i (φ a))
    {p q : Pt (ConfigurationRing F' ι)} (d : ∀ i, (ConfigurationRing.var F' i).depthAt p ≠ 0) (l : p.comap χ = q.comap χ) :
    ∃ σ : ι → D', (∀ i, π (σ i) = 1) ∧ q = p.comap (ConfigurationRing.lift fun i => S'.move (σ i) (ConfigurationRing.var F' i)) := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨1, by simp, ConfigurationRing.eq_of_depth (by simp)⟩
  rw [Pt.comap_eq, Pt.comap_eq] at l
  obtain ⟨Γ, s, g⟩ := IsGraph.exists_maximal (k := both (p.hom.comp (ConfigurationRing.base F' ι)) (q.hom.comp (ConfigurationRing.base F' ι)))
      (Γ := ((both p.hom q.hom).comp χ).range) <| by
    rintro _ ⟨a, rfl⟩
    exact ⟨(ConfigurationRing.serves_base.moves (χ a)).map (both p.hom q.hom), fun s => congr(($l).lenTo s a)⟩
  choose σ n m using fun i => mem_maximal Δ' h g ((ConfigurationRing.var F' i).map p.hom) ((ConfigurationRing.var F' i).map q.hom) (d i) fun a => s ⟨ConfigurationRing.var F i a, by simp [k]⟩
  let Q := Γ.toSubring.comap (both (p.hom.comp (ConfigurationRing.lift fun i => S'.move (σ i) (ConfigurationRing.var F' i))) q.hom).toRingHom
  replace m i a : ConfigurationRing.var F' i a ∈ Q := by simpa [Q] using m i a
  have all a : a ∈ Q := RTensor.mem (c := fun _ : ι => 𝒪.ofConst F') (fun a => show ConfigurationRing.base F' ι a ∈ Q from (ConfigurationRing.var F' i).const a ▸ m i _) m a
  exact ⟨σ, n, Pt.ext (funext₂ fun s a => by simpa using ((g.1 _ (all a)).2 s).symm)⟩

end Disc
end QuaternionForms
