import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Rate.Roof
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large GenericFibreTheory.Rational
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R]

local notation "𝒬" => Serre.Quot (BigLength.null R)

section
variable {W X Y Z : Serre.Quot (BigLength.null R)}

def serreQuotientRank (f : X ⟶ Y) : ℝ≥0∞ := serreQuotientLength (image f)

theorem serreQuotientLength_le_of_mono (f : X ⟶ Y) [Mono f] : serreQuotientLength X ≤ serreQuotientLength Y := le_self_add.trans (serreQuotientLength_add (shortExact_cokernel f)).ge

theorem serreQuotientLength_le_of_epi (f : X ⟶ Y) [Epi f] : serreQuotientLength Y ≤ serreQuotientLength X := le_add_self.trans (serreQuotientLength_add (shortExact_kernel f)).ge

theorem serreQuotientRank_eq {f : X ⟶ Z} (e : X ⟶ Y) (m : Y ⟶ Z) [Epi e] [Mono m] (w : e ≫ m = f) : serreQuotientRank f = serreQuotientLength Y :=
  have := strongEpi_of_epi e
  serreQuotientLength_congr (image.isoStrongEpiMono e m w).symm

@[simp] theorem serreQuotientRank_epi_comp (e : X ⟶ Y) [Epi e] (f : Y ⟶ Z) : serreQuotientRank (e ≫ f) = serreQuotientRank f := serreQuotientRank_eq (e ≫ factorThruImage f) (image.ι f) (by simp)

@[simp] theorem serreQuotientRank_comp_mono (f : X ⟶ Y) (m : Y ⟶ Z) [Mono m] : serreQuotientRank (f ≫ m) = serreQuotientRank f := serreQuotientRank_eq (factorThruImage f) (image.ι f ≫ m) (by simp)

theorem serreQuotientRank_le_src (f : X ⟶ Y) : serreQuotientRank f ≤ serreQuotientLength X := serreQuotientLength_le_of_epi (factorThruImage f)

theorem serreQuotientRank_le_tgt (f : X ⟶ Y) : serreQuotientRank f ≤ serreQuotientLength Y := serreQuotientLength_le_of_mono (image.ι f)

theorem serreQuotientRank_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) : serreQuotientRank (f ≫ g) ≤ serreQuotientRank g := serreQuotientLength_le_of_mono (image.preComp f g)

theorem ofReal_len (X : Spaces R) : .ofReal (len X) = serreQuotientLength X.obj := ENNReal.ofReal_toReal X.2

theorem ofReal_rank {X Y : Spaces R} (f : X ⟶ Y) : .ofReal (rank f) = serreQuotientRank f.hom := by
  rw [← len_image, ofReal_len]
  exact (serreQuotientRank_eq ((isFinite R).ι.map (factorThruImage f)) ((isFinite R).ι.map (image.ι f)) (by rw [← Functor.map_comp, image.fac]; rfl)).symm

theorem serreQuotientRank_map {M N : ModuleCat.{0} R} (f : M ⟶ N) : serreQuotientRank ((toQuot R).map f) = erank f := by
  rw [serreQuotientRank_eq ((toQuot R).map (factorThruImage f)) ((toQuot R).map (image.ι f)) (by rw [← Functor.map_comp, image.fac])]
  conv_rhs => rw [← image.fac f, imageLength_epi_comp, ← Category.id_comp (image.ι f), imageLength_comp_mono]
  simp

theorem serreQuotientRank_natIso {C : Type*} [Category C] {F F' : C ⥤ 𝒬} (e : F ≅ F') {K L} (f : K ⟶ L) : serreQuotientRank (F.map f) = serreQuotientRank (F'.map f) := by
  rw [← serreQuotientRank_comp_mono _ (e.hom.app L), e.hom.naturality, serreQuotientRank_epi_comp]

end

variable (𝔸 R) in
abbrev Rows (j : ℤ) : 𝔸.Large R ⥤ GrMod 𝒜 𝒬 := (Ordinary.operation 𝔸 R []).rows j

variable (𝔸 R) in
abbrev Row (a : G) (j : ℤ) : 𝔸.Large R ⥤ 𝒬 := Rows 𝔸 R j ⋙ GrMod.eval 𝒜 _ a

variable (𝔸 R) in
def rowIso (a : G) (j : ℤ) : 𝔸.ComplexHypercohomology R a j ⋙ toQuot R ≅ 𝔸.Q R ⋙ Row 𝔸 R a j := (Ordinary.operation 𝔸 R []).rowsIso j a

variable {X Y Z : 𝔸.Large R} {a g : G} {j : ℤ}

theorem hrank_eq (f : X ⟶ Y) (a j) : hrank f a j = serreQuotientRank ((Row 𝔸 R a j).map f) := by
  obtain ⟨⟨K, rfl⟩, L, rfl⟩ := And.intro X.exists_Q Y.exists_Q
  obtain ⟨P, u, s, _, e⟩ := exists_right_fraction f
  rw [← hrank_iso_comp ((𝔸.Q R).map s), ← serreQuotientRank_epi_comp ((Row 𝔸 R a j).map ((𝔸.Q R).map s)), ← Functor.map_comp, e]
  exact ((hrank_largeLocalisation_map ..).trans (serreQuotientRank_map _).symm).trans (serreQuotientRank_natIso (rowIso 𝔸 R a j) u)

theorem hl_eq_serreQuotientLength (X : 𝔸.Large R) (a j) : X.hl a j = serreQuotientLength ((Row 𝔸 R a j).obj X) := (hrank_eq ..).trans (serreQuotientRank_eq (𝟙 _) (𝟙 _) (by simp))

theorem hl_eq_len_rows (X : 𝔸.Mod R) (a j) : X.obj.hl a j = .ofReal (len ((rows j X).obj a)) := (hl_eq_serreQuotientLength ..).trans (ofReal_len ((rows j X).obj a)).symm

theorem hrank_comp_of_mono {K L : GradedComplex 𝒜 R} (u : X ⟶ (𝔸.Q R).obj K) (f : K ⟶ L) (h : Function.Injective ((𝔸.ComplexHypercohomology R a j).map f)) :
    hrank (u ≫ (𝔸.Q R).map f) a j = hrank u a j := by
  have := (ModuleCat.mono_iff_injective _).2 h
  have : Mono ((𝔸.ComplexHypercohomology R a j ⋙ toQuot R).map f) := (toQuot R).map_mono _
  have : Mono ((Row 𝔸 R a j).map ((𝔸.Q R).map f)) := by
    rw [← Functor.comp_map, ← NatIso.naturality_1 (rowIso 𝔸 R a j) f]; infer_instance
  rw [hrank_eq, hrank_eq, Functor.map_comp, serreQuotientRank_comp_mono]

variable (𝔸 R) in
def toRows (j : ℤ) : HomologicalComplex.homologyFunctor _ _ j ⋙ GrMod.mapCoefficientsFunctor 𝒜 (toQuot R) ⟶ 𝔸.Q R ⋙ Rows 𝔸 R j :=
  Functor.whiskerRight (𝔸.toCech R) (HomologicalComplex.homologyFunctor _ _ j ⋙ GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)) ≫
    (Localization.fac (W := weak 𝔸 R) ((Ordinary.operation 𝔸 R []).F ⋙ sections 𝔸 R j)
      (fun _ _ f h => isIso_sections j _ ((Ordinary.operation 𝔸 R []).weak f h)) (𝔸.Q R)).inv

theorem isIso_toRows {K : GradedComplex 𝒜 R} (h : 𝔸.Saturated K a) (j) : IsIso (((toRows 𝔸 R j).app K).app a) := by
  have := (NatIso.isIso_map_iff (Serre.homologyIso (GrMod.eval 𝒜 (ModuleCat.{0} R) a) j) _).1 (h.isIso_HP (𝔸.saturated_cech K a) ((𝔸.toCech R).app K) j)
  exact IsIso.comp_isIso' ((toQuot R).map_isIso ((HomologicalComplex.homologyFunctor _ _ j ⋙ GrMod.eval 𝒜 _ a).map ((𝔸.toCech R).app K)))
    ((GrMod.eval 𝒜 _ a).map_isIso _)

theorem exists_row_twist (X : 𝔸.Large R) (a g j) : ∃ e : (Row 𝔸 R a j).obj ((𝔸.twist R g).obj X) ≅ (Row 𝔸 R (a + g) j).obj X,
    ∀ z, (Row 𝔸 R a j).map (X.times z g) ≫ e.hom = ((Rows 𝔸 R j).obj X).act a (a + g) z := by
  obtain ⟨K, h, ⟨i⟩⟩ := X.exists_saturated
  have := isIso_toRows (h a) j; have := isIso_toRows (h (a + g)) j; have := isIso_toRows (saturated_twist.2 (h (a + g))) j
  let θ := toRows 𝔸 R j
  let k : (((twistComplex 𝒜 R g).obj K).homology j).obj a ≅ (K.homology j).obj (a + g) := (GrMod.eval 𝒜 _ a).mapIso ((K.sc j).mapHomologyIso (GrMod.twistF 𝒜 _ g))
  refine ⟨(Row 𝔸 R a j).mapIso ((Model.twist g).on i) ≪≫ (asIso ((θ.app _).app a)).symm ≪≫ (toQuot R).mapIso k ≪≫ asIso ((θ.app K).app (a + g)) ≪≫
    (Row 𝔸 R (a + g) j).mapIso i.symm, fun z => ?_⟩
  let f := ((toTwistF 𝒜 (ModuleCat.{0} R) z g).mapHomologicalComplex _).app K
  have e₁ : (Row 𝔸 R a j).map (X.times z g) ≫ (Row 𝔸 R a j).map ((Model.twist g).on i).hom = (Row 𝔸 R a j).map i.hom ≫ (Row 𝔸 R a j).map ((𝔸.Q R).map f) := by
    rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg _ (Strict.toTwist i)
  have e₂ : (Row 𝔸 R a j).map ((𝔸.Q R).map f) ≫ inv ((θ.app ((twistComplex 𝒜 R g).obj K)).app a) =
      inv ((θ.app K).app a) ≫ (toQuot R).map ((HomologicalComplex.homologyMap f j).app a) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]; exact (GrMod.congr_app (θ.naturality f) a).symm
  have e₃ : (HomologicalComplex.homologyMap f j).app a ≫ k.hom = (K.homology j).act a (a + g) z := by
    let d := (K.sc j).leftHomologyData
    let d' : ShortComplex.LeftHomologyMapData ((K.sc j).mapNatTrans (toTwistF 𝒜 _ z g)) d (d.map (GrMod.twistF 𝒜 _ g)) :=
      ⟨(toTwistF 𝒜 _ z g).app d.K, (toTwistF 𝒜 _ z g).app d.H, ((toTwistF 𝒜 _ z g).naturality d.i).symm,
        by rw [d.map_f']; exact (toTwistF 𝒜 _ z g).naturality d.f', (toTwistF 𝒜 _ z g).naturality d.π⟩
    have : HomologicalComplex.homologyMap f j ≫ ((K.sc j).mapHomologyIso (GrMod.twistF 𝒜 _ g)).hom = (toTwistF 𝒜 _ z g).app (K.homology j) := by
      rw [d.mapHomologyIso_eq, Iso.trans_hom, Functor.mapIso_symm, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq]
      exact d'.homologyMap_comm.trans ((toTwistF 𝒜 _ z g).naturality d.homologyIso.hom)
    exact GrMod.congr_app this a
  have e₄ : (toQuot R).map ((K.homology j).act a (a + g) z) ≫ (θ.app K).app (a + g) = (θ.app K).app a ≫ ((Rows 𝔸 R j).obj _).act a (a + g) z := (θ.app K).comm ..
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [← Category.assoc, e₁, Category.assoc, ← Category.assoc _ (inv _), e₂, Category.assoc, ← Functor.map_comp_assoc (toQuot R), e₃, reassoc_of% e₄, IsIso.inv_hom_id_assoc]
  exact (_ ≫= ((Rows 𝔸 R j).map i.inv).comm ..).trans (((Row 𝔸 R a j).mapIso i).hom_inv_id_assoc _)

end FormsAsCovers.Rate.Roof
