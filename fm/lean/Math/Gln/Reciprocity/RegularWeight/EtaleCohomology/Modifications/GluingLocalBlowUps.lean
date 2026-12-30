import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.OpenSubmodels
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace LocalBlowupGluing
open OpenSubmodelDivisibility LocalModelGluing
section
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O}
  {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (μ : ModelModification Λ A) (j : J) (r : ℚ)
def Gd : ∀ ⦃T : SmallScheme₂⦄, (T ⟶ μ.B.M) → Prop := fun _ q => Flat (q ≫ μ.B.f) ∧ DegreeFunctionLocallyComparable ν Δ (q ≫ μ.a) j r
theorem hGd : ∀ ⦃T T' : SmallScheme₂⦄ (g : T' ⟶ T) [IsOpenImmersion g] (q : T ⟶ μ.B.M), Gd Δ μ j r q → Gd Δ μ j r (g ≫ q) := by
  intro T T' g _ q h
  refine ⟨?_, ?_⟩
  · have := h.1; rw [Category.assoc]; infer_instance
  · rw [Category.assoc]; exact degreeDivisible_precomp _ g j r h.2
def bas : Set μ.B.M.Opens := {V | IsAffineOpen V ∧ ∃ a, V ≤ μ.a ⁻¹ᵁ Δ.U a}
theorem isBasis : TopologicalSpace.Opens.IsBasis (bas Δ μ) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro U x hx
  obtain ⟨a, ha⟩ := Δ.cov (μ.a x)
  obtain ⟨V, hV, hxV, hle⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp μ.B.M.isBasis_affineOpens)
    (show x ∈ U ⊓ μ.a ⁻¹ᵁ Δ.U a from ⟨hx, ha⟩)
  exact ⟨V, ⟨hV, a, hle.trans inf_le_right⟩, hxV, hle.trans inf_le_left⟩
theorem appTop_eq {X Y : SmallScheme₂} (f : X ⟶ Y) (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) : f.appLE ⊤ ⊤ h = f.appTop :=
  Scheme.Hom.appLE_eq_app f
theorem appLE_top_of_eq {X Y : SmallScheme₂} {f g : X ⟶ Y} (e : f = g) (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ h = g.appTop := by subst e; exact appTop_eq f h
theorem exists_sgV_dvd_cstT (V : μ.B.M.Opens) (a : Δ.I) (hVa : V ≤ μ.a ⁻¹ᵁ Δ.U a) :
    ∃ t₀ : O, t₀ ≠ 0 ∧ sgV μ.a Δ j V a hVa ∣ globalConstant (V.ι ≫ μ.B.f) t₀ := by
  obtain ⟨t₀, ht₀, hd⟩ := Δ.dv a j
  refine ⟨t₀, ht₀, ?_⟩
  have := map_dvd ((V.ι ≫ μ.a).appLE (Δ.U a) ⊤ (top_le μ.a Δ hVa)).hom hd
  have e : (V.ι ≫ μ.a) ≫ A.f = V.ι ≫ μ.B.f := by rw [Category.assoc, μ.ov]
  have key : ((V.ι ≫ μ.a).appLE (Δ.U a) ⊤ (top_le μ.a Δ hVa)) (A.cst (Δ.U a) t₀) = globalConstant (V.ι ≫ μ.B.f) t₀ := by
    show ((V.ι ≫ μ.a).appLE (Δ.U a) ⊤ (top_le μ.a Δ hVa)) (A.f.appLE ⊤ (Δ.U a) (show Δ.U a ≤ A.f ⁻¹ᵁ ⊤ from le_top) _) = _
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, appLE_top_of_eq e]
    rfl
  rw [← key]; exact this
theorem basis_isAffineOpen (V : bas Δ μ) : IsAffineOpen V.1 := V.2.1
def va (V : bas Δ μ) : Δ.I := V.2.2.choose
theorem vle (V : bas Δ μ) : V.1 ≤ μ.a ⁻¹ᵁ Δ.U (va Δ μ V) := V.2.2.choose_spec
variable (Λ O K) in
def HBl (_ν : TraitValuation O) : Prop := ∀ (U : IntegralModel₂ O K) [IsAffine U.M] (σ : Γ(U.M, ⊤)) (t t₀ : O), t ≠ 0 → t₀ ≠ 0 →
  σ ∣ globalConstant U.f t₀ → ∃ β : ModelModification Λ U, LocallyDvdComparable β.B.f (β.a.appTop σ) t ∧
  (∀ (T : SmallScheme₂) (q : T ⟶ U.M), Flat (q ≫ U.f) → LocallyDvdComparable (q ≫ U.f) (q.appTop σ) t → ∃! q' : T ⟶ β.B.M, q' ≫ β.a = q) ∧
  Flat β.B.f
def localBlowUp (HB : HBl Λ O K ν) (t : O) (ht : t ≠ 0) (V : bas Δ μ) : ModelModification Λ (sub μ.B V.1 (basis_isAffineOpen Δ μ V)) :=
  haveI : IsAffine (sub μ.B V.1 (basis_isAffineOpen Δ μ V)).M := basis_isAffineOpen Δ μ V
  (HB (sub μ.B V.1 (basis_isAffineOpen Δ μ V)) (sgV μ.a Δ j V.1 (va Δ μ V) (vle Δ μ V)) t
    (exists_sgV_dvd_cstT Δ μ j V.1 (va Δ μ V) (vle Δ μ V)).choose ht
    (exists_sgV_dvd_cstT Δ μ j V.1 (va Δ μ V) (vle Δ μ V)).choose_spec.1
    (exists_sgV_dvd_cstT Δ μ j V.1 (va Δ μ V) (vle Δ μ V)).choose_spec.2).choose
theorem localBlowUp_spec (HB : HBl Λ O K ν) (t : O) (ht : t ≠ 0) (V : bas Δ μ) :
    LocallyDvdComparable (localBlowUp Δ μ j HB t ht V).B.f ((localBlowUp Δ μ j HB t ht V).a.appTop (sgV μ.a Δ j V.1 (va Δ μ V) (vle Δ μ V))) t ∧
    (∀ (T : SmallScheme₂) (q : T ⟶ (sub μ.B V.1 (basis_isAffineOpen Δ μ V)).M), Flat (q ≫ (sub μ.B V.1 (basis_isAffineOpen Δ μ V)).f) →
      LocallyDvdComparable (q ≫ (sub μ.B V.1 (basis_isAffineOpen Δ μ V)).f) (q.appTop (sgV μ.a Δ j V.1 (va Δ μ V) (vle Δ μ V))) t →
      ∃! q' : T ⟶ (localBlowUp Δ μ j HB t ht V).B.M, q' ≫ (localBlowUp Δ μ j HB t ht V).a = q) ∧
    Flat (localBlowUp Δ μ j HB t ht V).B.f :=
  haveI : IsAffine (sub μ.B V.1 (basis_isAffineOpen Δ μ V)).M := basis_isAffineOpen Δ μ V
  (HB (sub μ.B V.1 (basis_isAffineOpen Δ μ V)) (sgV μ.a Δ j V.1 (va Δ μ V) (vle Δ μ V)) t
    (exists_sgV_dvd_cstT Δ μ j V.1 (va Δ μ V) (vle Δ μ V)).choose ht
    (exists_sgV_dvd_cstT Δ μ j V.1 (va Δ μ V) (vle Δ μ V)).choose_spec.1
    (exists_sgV_dvd_cstT Δ μ j V.1 (va Δ μ V) (vle Δ μ V)).choose_spec.2).choose_spec
def locO (HB : HBl Λ O K ν) (t : O) (ht : t ≠ 0) (hv : ν.v t = r) (V : (cov (bas Δ μ) (isBasis Δ μ)).I₀) :
    Loc (Gd Δ μ j r) V.1 where
  P := (localBlowUp Δ μ j HB t ht V).B.M
  p := (localBlowUp Δ μ j HB t ht V).a
  gd := by
    have e : ((localBlowUp Δ μ j HB t ht V).a ≫ V.1.ι) ≫ μ.B.f = (localBlowUp Δ μ j HB t ht V).B.f :=
      (Category.assoc _ _ _).trans (localBlowUp Δ μ j HB t ht V).ov
    refine ⟨(congrArg (fun f => Flat f) e).mpr (localBlowUp_spec Δ μ j HB t ht V).2.2, ?_⟩
    refine (congrArg (fun f => DegreeFunctionLocallyComparable ν Δ f j r) (Category.assoc _ _ _)).mpr ?_
    exact degreeDivisible_of_locallyComparable μ.a Δ j μ.ov V.1 _ (vle Δ μ V) (localBlowUp Δ μ j HB t ht V).a t ht r hv
      ((congrArg (fun f => LocallyDvdComparable f _ t) (localBlowUp Δ μ j HB t ht V).ov).mpr (localBlowUp_spec Δ μ j HB t ht V).1)
  up := by
    intro T q hq hG
    let q' := IsOpenImmersion.lift V.1.ι q (by rwa [Scheme.Opens.range_ι])
    have hq' : q' ≫ V.1.ι = q := IsOpenImmersion.lift_fac _ _ _
    have hf : Flat (q' ≫ (sub μ.B V.1 (basis_isAffineOpen Δ μ V)).f) := by
      show Flat (q' ≫ V.1.ι ≫ μ.B.f); rw [← Category.assoc, hq']; exact hG.1
    have hd := locallyComparable_of_degreeDivisible μ.a Δ j μ.ov V.1 _ (vle Δ μ V) q' t ht r hv
      (by rw [← Category.assoc, hq']; exact hG.2)
    obtain ⟨q'', h1, h2⟩ := (localBlowUp_spec Δ μ j HB t ht V).2.1 T q' hf hd
    refine ⟨q'', ?_, fun y hy => h2 y ?_⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.1.ι) h1).trans hq')
    · exact (cancel_mono V.1.ι).mp ((Category.assoc _ _ _).trans (hy.trans hq'.symm))
end
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem flat_K {T : SmallScheme₂} (v : T ⟶ Sp K) : Flat v := by
  have : Subsingleton (Sp K) := inferInstance
  infer_instance
theorem flat_spm_algebraMap : Flat (specMapOfRingHom₂ (algebraMap O K)) := by
  haveI := (inferInstance : Trait O K).fr
  rw [Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors O))
theorem quasiSeparated_of_isProper {X Y : SmallScheme₂} (f : X ⟶ Y) [IsProper f] [IsQuasiCompactSeparated Y] : IsQuasiCompactSeparated X := by
  haveI := QuasiCompact.compactSpace_of_compactSpace f
  refine ⟨inferInstance, ⟨?_⟩⟩
  rw [show terminal.from X = f ≫ terminal.from Y from terminal.hom_ext _ _]
  infer_instance
theorem unit_cst {T : SmallScheme₂} (w : T ⟶ Sp K) (t : O) (ht : t ≠ 0) : IsUnit (globalConstant (w ≫ specMapOfRingHom₂ (algebraMap O K)) t) := by
  haveI := (inferInstance : Trait O K).fr
  have h1 : (specMapOfRingHom₂ (algebraMap O K)).appTop ((Scheme.ΓSpecIso (.of O)).inv t) =
      (Scheme.ΓSpecIso (.of K)).inv (algebraMap O K t) := by
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]; rfl
  have h2 : globalConstant (w ≫ specMapOfRingHom₂ (algebraMap O K)) t = w.appTop ((specMapOfRingHom₂ (algebraMap O K)).appTop ((Scheme.ΓSpecIso (.of O)).inv t)) := by
    simp only [globalConstant, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rw [h2, h1]
  refine (IsUnit.map _ (IsUnit.map _ (IsUnit.mk0 _ ?_)))
  exact (IsFractionRing.injective O K).ne ht |>.trans_eq (map_zero _)
variable {Λ : Type} [CommRing Λ] {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (μ : ModelModification Λ A) (j : J) (r : ℚ)
theorem good_comp_genericIncl (t : O) (ht : t ≠ 0) (hv : ν.v t = r) {T : SmallScheme₂} (v : T ⟶ μ.B.G) : Gd Δ μ j r (v ≫ μ.B.g) := by
  have e : (v ≫ μ.B.g) ≫ μ.B.f = (v ≫ μ.B.fG) ≫ specMapOfRingHom₂ (algebraMap O K) := by
    rw [Category.assoc, μ.B.sq.w, ← Category.assoc]
  refine ⟨?_, ?_⟩
  · haveI := flat_K (v ≫ μ.B.fG); haveI := flat_spm_algebraMap (O := O) (K := K)
    exact (congrArg (fun f => Flat f) e).mpr inferInstance
  · intro x
    obtain ⟨a, ha⟩ := Δ.cov (((v ≫ μ.B.g) ≫ μ.a) x)
    refine ⟨((v ≫ μ.B.g) ≫ μ.a) ⁻¹ᵁ Δ.U a, a, le_rfl, t, ha, ht, hv, Or.inl ?_⟩
    have e' : ((v ≫ μ.B.g) ≫ μ.a) ≫ A.f = (v ≫ μ.B.fG) ≫ specMapOfRingHom₂ (algebraMap O K) := by
      rw [Category.assoc, μ.ov, e]
    have hu := (congrArg (fun f => IsUnit (globalConstant f t)) e').mpr (unit_cst _ t ht)
    exact (hu.map _).dvd
end
section
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O}
  {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (μ : ModelModification Λ A) (j : J) (r : ℚ)
  (HB : HBl Λ O K ν) (t : O) (ht : t ≠ 0) (hv : ν.v t = r)
abbrev PP : SmallScheme₂ := GluedScheme₂ (hGd Δ μ j r) (locO Δ μ j r HB t ht hv)
abbrev tt : PP Δ μ j r HB t ht hv ⟶ μ.B.M := tb (hGd Δ μ j r) (locO Δ μ j r HB t ht hv)
set_option backward.isDefEq.respectTransparency false in
theorem good_gluedBlowUp : Gd Δ μ j r (tt Δ μ j r HB t ht hv) := by
  refine ⟨?_, ?_⟩
  · refine IsZariskiLocalAtSource.of_openCover (glD (hGd Δ μ j r) (locO Δ μ j r HB t ht hv)).cover fun V => ?_
    have e : (glD (hGd Δ μ j r) (locO Δ μ j r HB t ht hv)).cover.f V ≫ tt Δ μ j r HB t ht hv ≫ μ.B.f =
        ((locO Δ μ j r HB t ht hv V).p ≫ V.1.ι) ≫ μ.B.f :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ μ.B.f) (glueInclusion_comp_toBase (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) V))
    exact (congrArg (fun f => Flat f) e).mpr (locO Δ μ j r HB t ht hv V).gd.1
  · intro x
    obtain ⟨V, y, rfl⟩ := ex_pt (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) x
    haveI : IsOpenImmersion (ιg (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) V) :=
      (glD (hGd Δ μ j r) (locO Δ μ j r HB t ht hv)).cover.map_prop V
    refine dAt_img _ (ιg (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) V) j r y ?_
    have e : ιg (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) V ≫ tt Δ μ j r HB t ht hv ≫ μ.a =
        ((locO Δ μ j r HB t ht hv V).p ≫ V.1.ι) ≫ μ.a :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ μ.a) (glueInclusion_comp_toBase (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) V))
    exact (congrArg (fun f => DAt ν Δ f j r y) e).mpr ((locO Δ μ j r HB t ht hv V).gd.2 y)
theorem isProper_gluedBlowUp : IsProper (tt Δ μ j r HB t ht hv) :=
  loc_tgt (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) @IsProper fun V => by unfold locO; exact ModelModification.pr _
theorem properBaseChange_tt : UniversalPushforwardBaseChange Λ (tt Δ μ j r HB t ht hv) :=
  pbc (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) Λ (fun V => by unfold locO; exact ModelModification.pr _)
    fun V => by unfold locO; exact ModelModification.pbc _
omit HB in
include ht hv in
theorem good_genericIncl : Gd Δ μ j r μ.B.g :=
  (congrArg (fun f => Gd Δ μ j r f) (Category.id_comp μ.B.g)).mp (good_comp_genericIncl Δ μ j r t ht hv (𝟙 _))
def gs : μ.B.G ⟶ PP Δ μ j r HB t ht hv :=
  (exist (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) μ.B.g (good_genericIncl Δ μ j r t ht hv)).choose
theorem gs_comp_tt : gs Δ μ j r HB t ht hv ≫ tt Δ μ j r HB t ht hv = μ.B.g :=
  (exist (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) μ.B.g (good_genericIncl Δ μ j r t ht hv)).choose_spec
theorem isPullback_genericFibre_square : IsPullback (gs Δ μ j r HB t ht hv) (𝟙 μ.B.G) (tt Δ μ j r HB t ht hv) μ.B.g := by
  refine ⟨⟨(gs_comp_tt Δ μ j r HB t ht hv).trans (Category.id_comp _).symm⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun c => c.snd) (fun c => ?_) (fun c => Category.comp_id _)
      (fun c m _ h2 => (Category.comp_id m).symm.trans h2)⟩⟩
  refine uniq (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) _ _ ?_ ?_
  · exact (congrArg (fun f => Gd Δ μ j r f) ((Category.assoc _ _ _).trans
      (congrArg (c.snd ≫ ·) (gs_comp_tt Δ μ j r HB t ht hv)))).mpr (good_comp_genericIncl Δ μ j r t ht hv c.snd)
  · exact (Category.assoc _ _ _).trans ((congrArg (c.snd ≫ ·) (gs_comp_tt Δ μ j r HB t ht hv)).trans c.condition.symm)
theorem sqM : IsPullback (gs Δ μ j r HB t ht hv) μ.B.fG (tt Δ μ j r HB t ht hv ≫ μ.B.f) (specMapOfRingHom₂ (algebraMap O K)) := by
  have := (isPullback_genericFibre_square Δ μ j r HB t ht hv).paste_vert μ.B.sq
  rwa [Category.id_comp] at this
end
section
theorem range_fst_of {P X Y Z : SmallScheme₂} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) : Set.range fst = f ⁻¹' Set.range g := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨snd y, by rw [← Scheme.Hom.comp_apply, ← h.w, Scheme.Hom.comp_apply]⟩
  · intro hx
    have : x ∈ Set.range (pullback.fst f g) := by rw [Scheme.Pullback.range_fst]; exact hx
    obtain ⟨z, rfl⟩ := this
    exact ⟨h.isoPullback.inv z, by rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]⟩
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O}
  {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (μ : ModelModification Λ A) (j : J) (r : ℚ)
  (HB : HBl Λ O K ν) (t : O) (ht : t ≠ 0) (hv : ν.v t = r)
theorem dense_range_gluedGenericSection : Dense (Set.range (gs Δ μ j r HB t ht hv)) := by
  rw [range_fst_of (sqM Δ μ j r HB t ht hv)]
  intro x
  obtain ⟨V, y, rfl⟩ := ex_pt (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) x
  have hd : Dense (Set.range (localBlowUp Δ μ j HB t ht V).B.g) := (localBlowUp Δ μ j HB t ht V).B.dense
  have e : (localBlowUp Δ μ j HB t ht V).B.fG ≫ specMapOfRingHom₂ (algebraMap O K) =
      (localBlowUp Δ μ j HB t ht V).B.g ≫ ιg (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) V ≫ tt Δ μ j r HB t ht hv ≫ μ.B.f := by
    have h2 : (localBlowUp Δ μ j HB t ht V).B.f =
        ιg (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) V ≫ tt Δ μ j r HB t ht hv ≫ μ.B.f :=
      (localBlowUp Δ μ j HB t ht V).ov.symm.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ μ.B.f) (glueInclusion_comp_toBase (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) V)).symm.trans (Category.assoc _ _ _)))
    exact (localBlowUp Δ μ j HB t ht V).B.sq.w.symm.trans (congrArg ((localBlowUp Δ μ j HB t ht V).B.g ≫ ·) h2)
  have hmaps : Set.MapsTo (ιg (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) V) (Set.range (localBlowUp Δ μ j HB t ht V).B.g)
      ((tt Δ μ j r HB t ht hv ≫ μ.B.f) ⁻¹' Set.range (specMapOfRingHom₂ (algebraMap O K))) := by
    rintro _ ⟨z, rfl⟩
    refine ⟨(localBlowUp Δ μ j HB t ht V).B.fG z, ?_⟩
    rw [← Scheme.Hom.comp_apply, e]
    rfl
  exact map_mem_closure (ιg (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) V).base.hom.continuous (hd y) hmaps
end
section
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O}
  {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (μ : ModelModification Λ A) (j : J) (r : ℚ)
  (HB : HBl Λ O K ν) (t : O) (ht : t ≠ 0) (hv : ν.v t = r)
def GluedModel : IntegralModel₂ O K where
  M := PP Δ μ j r HB t ht hv
  f := tt Δ μ j r HB t ht hv ≫ μ.B.f
  qs := by
    haveI := isProper_gluedBlowUp Δ μ j r HB t ht hv
    exact quasiSeparated_of_isProper (tt Δ μ j r HB t ht hv)
  lft := by
    haveI := isProper_gluedBlowUp Δ μ j r HB t ht hv
    infer_instance
  G := μ.B.G
  g := gs Δ μ j r HB t ht hv
  fG := μ.B.fG
  sq := sqM Δ μ j r HB t ht hv
  dense := dense_range_gluedGenericSection Δ μ j r HB t ht hv
def GluedModification : ModelModification Λ A where
  B := GluedModel Δ μ j r HB t ht hv
  a := tt Δ μ j r HB t ht hv ≫ μ.a
  ov := (Category.assoc _ _ _).trans (congrArg (tt Δ μ j r HB t ht hv ≫ ·) μ.ov)
  pr := MorphismProperty.comp_mem @IsProper _ _ (isProper_gluedBlowUp Δ μ j r HB t ht hv) μ.pr
  pbc := UniversalPushforwardBaseChange.comp (properBaseChange_tt Δ μ j r HB t ht hv) μ.pbc
  d := μ.d
  w := μ.w.trans ((congrArg (· ≫ μ.a) (gs_comp_tt Δ μ j r HB t ht hv)).symm.trans (Category.assoc _ _ _))
  iso := μ.iso
def GluedModificationOver : (GluedModification Δ μ j r HB t ht hv).Over μ where
  r := tt Δ μ j r HB t ht hv
  w := rfl
  pbc := properBaseChange_tt Δ μ j r HB t ht hv
  d := 𝟙 _
  wd := (Category.id_comp _).trans (gs_comp_tt Δ μ j r HB t ht hv).symm
theorem cut : (GluedModification Δ μ j r HB t ht hv).Cut Δ j r := by
  intro x
  obtain ⟨V, a, h, t', hx, ht', hv', hc⟩ := (good_gluedBlowUp Δ μ j r HB t ht hv).2 x
  have e : (tt Δ μ j r HB t ht hv ≫ μ.a) ≫ A.f = tt Δ μ j r HB t ht hv ≫ μ.B.f :=
    (Category.assoc _ _ _).trans (congrArg (tt Δ μ j r HB t ht hv ≫ ·) μ.ov)
  rw [e] at hc
  exact ⟨V, a, h, t', hx, ht', hv', hc⟩
end
end LocalBlowupGluing
open LocalModelGluing LocalBlowupGluing in
theorem blowupModificationExistsUniversal_of (Λ : Type) [CommRing Λ] (l : ℕ) (h : AffineBlowupFlatPartUniversal Λ l) : BlowupModificationExistsUniversal Λ l := by
  intro O K _ _ _ _ _ hl hlift ν A J Δ μ j r hr
  obtain ⟨t, ht, hv⟩ := ν.sur r hr
  have HB : HBl Λ O K ν := fun U _ σ t t₀ h1 h2 h3 => h O K hl hlift ν U σ t t₀ h1 h2 h3
  refine ⟨GluedModification Δ μ j r HB t ht hv, GluedModificationOver Δ μ j r HB t ht hv, cut Δ μ j r HB t ht hv, (good_gluedBlowUp Δ μ j r HB t ht hv).1, ?_⟩
  intro T q hf hd
  obtain ⟨l₀, hl₀⟩ := exist (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) q ⟨hf, hd⟩
  refine ⟨l₀, hl₀, fun y hy => uniq (hGd Δ μ j r) (locO Δ μ j r HB t ht hv) y l₀ ?_ (hy.trans hl₀.symm)⟩
  exact (congrArg (fun f => Gd Δ μ j r f) hy).mpr ⟨hf, hd⟩
end NearbyCycles
