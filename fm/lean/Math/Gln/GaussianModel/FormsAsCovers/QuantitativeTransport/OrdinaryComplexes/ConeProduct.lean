import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.OrdinaryComplexes.ApproximateModules
import Mathlib.Algebra.Homology.Embedding.CochainComplex

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real Filter Topology Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing GenericFibreTheory.Rational ZeroObject
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp nine coneCongr coneMap)
open FormsAsCovers.Shear (tw twAdd twZero sec move IsTest)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {W : GrMod 𝒜 (Spaces R)} {φ ψ : G → NNReal} {K L : GradedComplex 𝒜 R}
  {T : ShortComplex (GradedComplex 𝒜 R)} {X Y Z : 𝔸.Mod R}
open CochainComplex (mappingCone)
open HomologicalComplex (homologyMap homologyFunctor)

def CohomologyBoundedBy (φ : G → NNReal) (K : GradedComplex 𝒜 R) : Prop := ∀ j a, elen ((K.homology j).obj a) ≤ φ a

theorem CohomologyBoundedBy.mono (h : CohomologyBoundedBy φ K) (l : ∀ a, φ a ≤ ψ a) : CohomologyBoundedBy ψ K := fun j a => (h j a).trans (mod_cast l a)

theorem elen_eq_erank_add_of_exact {T : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (h : T.Exact) (a) : elen (T.X₂.obj a) = erank (T.f.app a) + erank (T.g.app a) :=
  objectLength_of_exact ((GrMod.exact_iff _).1 h a)

theorem shortExact_of_splits (h : Splits T) : T.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => (h n).some.shortExact

theorem splits_cone (f : K ⟶ L) : Splits (mappingCone.triangleRotateShortComplex f) := fun n => ⟨mappingCone.triangleRotateShortComplexSplitting f n⟩

variable (𝒜 R) in
abbrev naive := HomotopyCategory.homologyFunctor (GrMod 𝒜 (ModuleCat.{0} R)) (.up ℤ)

theorem elen_naive_eq_elen_homology (K : GradedComplex 𝒜 R) (j a) : elen (((naive 𝒜 R j).obj ((HomotopyCategory.quotient _ _).obj K)).obj a) = elen ((K.homology j).obj a) :=
  objectLength_congr ((GrMod.eval 𝒜 _ a).mapIso ((HomotopyCategory.homologyFunctorFactors _ _ j).app K))

theorem extendedLength_homology_mappingCone_le (f : K ⟶ L) (j a) : elen (((mappingCone f).homology j).obj a) ≤
    (open Classical in if Epi (homologyMap f j) then 0 else elen ((L.homology j).obj a)) +
      open Classical in if Mono (homologyMap f (j + 1)) then 0 else elen ((K.homology (j + 1)).obj a) := by
  have t := HomotopyCategory.mappingCone_triangleh_distinguished f
  have e j := NatIso.naturality_2 (HomotopyCategory.homologyFunctorFactors _ (.up ℤ) j) f
  simp only [← elen_naive_eq_elen_homology]
  refine (elen_eq_erank_add_of_exact ((naive 𝒜 R 0).homologySequence_exact₃ _ t j _ rfl) a).trans_le (add_le_add ?_ ?_) <;> split_ifs with h
  · exact (congrArg erank (GrMod.congr_app (((naive 𝒜 R 0).homologySequence_exact₂ _ t j).epi_f_iff.1
      ((congrArg Epi (e j)).mp (epi_comp' inferInstance (epi_comp' h inferInstance)))) a)).trans_le imageLength_zero.le
  · exact imageLength_le_src _
  · exact (congrArg erank (GrMod.congr_app (((naive 𝒜 R 0).homologySequence_exact₁ _ t j _ rfl).mono_g_iff.1
      ((congrArg Mono (e _)).mp (mono_comp' inferInstance (mono_comp' h inferInstance)))) a)).trans_le imageLength_zero.le
  · exact imageLength_le_tgt _

theorem CohomologyBoundedBy.cone (h : CohomologyBoundedBy φ K) (k : CohomologyBoundedBy ψ L) (f : K ⟶ L) : CohomologyBoundedBy (φ + ψ) (mappingCone f) := fun j a =>
  (extendedLength_homology_mappingCone_le f j a).trans <| by rw [add_comm, Pi.add_apply, ENNReal.coe_add]; gcongr <;> split_ifs <;> simp [h _ a, k _ a]

variable (W) in
def NearlyQuasiIsoOver (φ : G → NNReal) (K : GradedComplex 𝒜 R) : Prop := ∃ T T' : ShortComplex (GradedComplex 𝒜 R), Splits T ∧ Splits T' ∧ T.X₁ = K ∧ T.X₃ = T'.X₃ ∧
  CohomologyBoundedBy φ T.X₂ ∧ CohomologyBoundedBy φ T'.X₂ ∧ ∀ n, Close W φ (T'.X₁.X n)

theorem NearlyQuasiIsoOver.close (h : NearlyQuasiIsoOver W φ K) (j) : Close W (φ + φ + φ) (K.homology j) := by
  obtain ⟨T, T', s, s', rfl, e, l, l', c⟩ := h
  replace s := shortExact_of_splits s; replace s' := shortExact_of_splits s'
  have rel : (ComplexShape.up ℤ).Rel (j - 1) j := by simp
  have := (((c j).sub (T'.X₁.iCycles j)).quot (T'.X₁.homologyπ j)).pull (ψ := φ) (s'.δ _ _ rel) fun a =>
    ((elen_eq_erank_add_of_exact (s'.homology_exact₃ _ _ rel) a).trans (add_comm ..)).trans_le (add_le_add le_rfl ((imageLength_le_src _).trans (l' _ a)))
  rw [← e] at this
  exact this.push (s.δ _ _ rel) fun a => (elen_eq_erank_add_of_exact (s.homology_exact₁ _ _ rel) a).trans_le (add_le_add le_rfl ((imageLength_le_tgt _).trans (l _ a)))

theorem exists_total (K : GradedComplex 𝒜 R) (A : Mat_ (Deg 𝒜)) : ∃ (p : ∀ i, (onComplex K).obj A ⟶ (twistComplex 𝒜 R (A.X i).g).obj K) (q : ∀ i, _ ⟶ _), ∑ i, p i ≫ q i = 𝟙 _ := by
  have := Abelian.hasFiniteBiproducts (C := GradedComplex 𝒜 R)
  have e := matSum (onComplex K) A ≪≫ biproduct.mapIso fun i => onComplexIso K (A.X i)
  exact ⟨fun i => e.hom ≫ biproduct.π _ i, fun i => biproduct.ι (fun i => (twistComplex 𝒜 R (A.X i).g).obj K) i ≫ e.inv, by
    simpa only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.id_comp, e.hom_inv_id] using e.hom ≫= biproduct.total =≫ e.inv⟩

def homologyTwist (K : GradedComplex 𝒜 R) (g j) : ((twistComplex 𝒜 R g).obj K).homology j ≅ (K.homology j).twist g := (K.sc j).mapHomologyIso (GrMod.twistF 𝒜 _ g)

theorem CohomologyBoundedBy.on (h : CohomologyBoundedBy φ K) (A) : CohomologyBoundedBy (fun a => ∑ i, φ (a + (A.X i).g)) ((onComplex K).obj A) := fun j a => by
  obtain ⟨p, q, e⟩ := exists_total K A
  push_cast
  exact (elen_le_sum_of_sum_comp_eq_id (homologyFunctor _ _ j ⋙ GrMod.eval 𝒜 _ a) e).trans <| sum_le_sum fun i _ =>
    (objectLength_congr ((GrMod.eval 𝒜 _ a).mapIso (homologyTwist K _ j))).trans_le (h j _)

theorem close_on (h : ∀ n, Close W φ (K.X n)) (A n) : Close W (fun a => ∑ i, φ (a + (A.X i).g)) (((onComplex K).obj A).X n) := by
  obtain ⟨p, q, e⟩ := exists_total K A
  obtain ⟨f, k⟩ := h n
  exact .of_total (X := fun i => ((twistComplex 𝒜 R (A.X i).g).obj K).X n) (φ := fun i a => φ (a + (A.X i).g)) (p := fun i => (p i).f n) (q := fun i => (q i).f n) (fun i => ⟨fun a => f _, k.twist _⟩)
    (((HomologicalComplex.eval _ _ n).map_sum (fun i => p i ≫ q i) _).symm.trans (HomologicalComplex.congr_hom e n))

theorem saturated_on (h : ∀ a, 𝔸.Saturated K a) (A a) : 𝔸.Saturated ((onComplex K).obj A) a := fun j => by
  obtain ⟨p, q, e⟩ := exists_total K A
  have k (i) : IsIso ((𝔸.toH R a j).app ((twistComplex 𝒜 R (A.X i).g).obj K)) := saturated_twist.2 (h (a + (A.X i).g)) j
  refine ⟨∑ i, (𝔸.ComplexHypercohomology R a j).map (p i) ≫ inv ((𝔸.toH R a j).app _) ≫ (PartCohomology 𝒜 R a j).map (q i), ?_, ?_⟩
  · simp only [Preadditive.comp_sum, ← NatTrans.naturality_assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_sum, e, CategoryTheory.Functor.map_id]
  · simp only [Preadditive.sum_comp, Category.assoc, NatTrans.naturality, IsIso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_sum, e, CategoryTheory.Functor.map_id]

theorem saturated_mapping {a} (f : K ⟶ L) : 𝔸.Saturated K a → 𝔸.Saturated L a → 𝔸.Saturated (mappingCone f) a :=
  letI := HasDerivedCategory.standard (GrMod 𝒜 (ModuleCat.{0} R))
  (saturated_three (isTri_of_mem (DerivedCategory.mappingCone_triangle_distinguished f))).2.2

theorem saturated_apply (V : Ordinary 𝒜) (h : ∀ a, 𝔸.Saturated K a) : ∀ a, 𝔸.Saturated ((V.operation 𝔸 R).F.obj K) a := by
  induction V generalizing K with
  | nil => exact h
  | cons x V ih => exact ih (K := mappingCone ((onComplex K).map x.hom)) fun a => saturated_mapping _ (saturated_on h _ a) (saturated_on h _ a)

def spread : Ordinary 𝒜 → (G → NNReal) → G → NNReal
  | [], φ => φ
  | x :: V, φ => spread V fun a => ∑ i, φ (a + (x.left.X i).g) + ∑ i, φ (a + (x.right.X i).g)

theorem NearlyQuasiIsoOver.apply (h : NearlyQuasiIsoOver W φ K) (V : Ordinary 𝒜) : NearlyQuasiIsoOver W (spread V φ) ((V.operation 𝔸 R).F.obj K) := by
  induction V generalizing K φ with
  | nil => exact h
  | cons x V ih =>
    obtain ⟨T, T', s, s', rfl, e, l, l', c⟩ := h
    let τ := (onModules 𝒜 R).map x.hom
    exact ih ⟨_, _, s.cone τ, s'.cone τ, rfl, congrArg (naturalConeFunctor τ).obj e, (l.on _).cone (l.on _) _, (l'.on _).cone (l'.on _) _, fun n =>
      ((close_on c _ _).sum (close_on c _ _)).sub (HomologicalComplex.homotopyCofiber.XIsoBiprod ((onComplex T'.X₁).map x.hom) n _ rfl).hom⟩

theorem CohomologyBoundedBy.ext {K L M : HomotopyCategory (GrMod 𝒜 (ModuleCat.{0} R)) (.up ℤ)} (h : CohomologyBoundedBy φ K.as) (k : CohomologyBoundedBy ψ L.as) : IsExt K L M → CohomologyBoundedBy (φ + ψ) M.as := by
  rintro ⟨f, _, t⟩ j a
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective (X := K.as) (Y := L.as) f
  obtain ⟨e, -⟩ := t.cone_unique (isTri_of_mem (HomotopyCategory.mappingCone_triangleh_distinguished f))
  exact (elen_naive_eq_elen_homology M.as j a).ge.trans ((objectLength_congr ((naive 𝒜 R j ⋙ GrMod.eval 𝒜 _ a).mapIso e)).trans_le ((elen_naive_eq_elen_homology ..).trans_le (h.cone k f j a)))

theorem exists_cohomologyBoundedBy_mappingCone {K' L' : GradedComplex 𝒜 R} {f : K ⟶ L} {f' : K' ⟶ L'} {a b} (e : f ≫ b = a ≫ f') (h : CohomologyBoundedBy φ (mappingCone a)) (k : CohomologyBoundedBy ψ (mappingCone b)) :
    ∃ c : mappingCone f ⟶ mappingCone f', CohomologyBoundedBy (φ + ψ) (mappingCone c) := by
  let q := HomotopyCategory.quotient (GrMod 𝒜 (ModuleCat.{0} R)) (.up ℤ)
  have t {K L : GradedComplex 𝒜 R} (f : K ⟶ L) : IsTri (q.map f) (q.map (mappingCone.inr f)) := isTri_of_mem (HomotopyCategory.mappingCone_triangleh_distinguished f)
  obtain ⟨c, -, x⟩ := nine (t f) (t f') (a := q.map a) (b := q.map b) (by rw [← q.map_comp, e, q.map_comp])
  obtain ⟨c, rfl⟩ := q.map_surjective c
  exact ⟨c, CohomologyBoundedBy.ext (K := q.obj _) (L := q.obj _) h k (x.of_iso (t a).coneIso (t b).coneIso (t c).coneIso)⟩

def Flat (φ : G → NNReal) (K : GradedComplex 𝒜 R) : Prop := ∀ j ≠ 0, ∀ a, elen ((K.homology j).obj a) ≤ φ a

theorem Flat.cohomologyBoundedBy_mappingCone (h : Flat φ K) (k : Flat φ L) (f : K ⟶ L) [QuasiIsoAt f 0] : CohomologyBoundedBy (φ + φ) (mappingCone f) := fun j a => (extendedLength_homology_mappingCone_le f j a).trans <| by
  rw [Pi.add_apply, ENNReal.coe_add]; generalize j + 1 = i
  gcongr <;> split_ifs with n
  exacts [by simp, k _ (by rintro rfl; exact n inferInstance) a, by simp, h _ (by rintro rfl; exact n inferInstance) a]

theorem Flat.of (h : Flat φ K) (k : ∀ j, Nonempty (L.homology j ≅ K.homology j) ∨ IsZero (L.homology j)) : Flat φ L := fun j n a => by
  obtain ⟨⟨e⟩⟩ | z := k j
  · exact (objectLength_congr ((GrMod.eval 𝒜 _ a).mapIso e)).trans_le (h j n a)
  · exact (imageLength_id _).ge.trans (by rw [show 𝟙 ((L.homology j).obj a) = 0 from ((GrMod.eval 𝒜 _ a).map_isZero z).eq_of_src ..]; simp)

open CochainComplex in
theorem honest_mappingCone_of_flat_of_close (h : Flat φ K) (k : Flat φ L) (c : Close W φ (K.homology 0)) (c' : Close W φ (L.homology 0)) (f : K ⟶ L) :
    NearlyQuasiIsoOver W (φ + φ + (φ + φ)) (mappingCone f) := by
  have le {K : GradedComplex 𝒜 R} (h : Flat φ K) : Flat φ (truncLE K 0) := h.of fun j => (le_or_gt j 0).imp
    (fun l => have := quasiIsoAt_ιTruncLE K 0 j l; ⟨isoOfQuasiIsoAt (ιTruncLE K 0) j⟩) fun l => isZero_of_isLE _ 0 j l
  have ge {K : GradedComplex 𝒜 R} (h : Flat φ K) : Flat φ (truncGE K 0) := h.of fun j => (le_or_gt 0 j).imp
    (fun l => have := quasiIsoAt_πTruncGE K 0 j l; ⟨(isoOfQuasiIsoAt (πTruncGE K 0) j).symm⟩) fun l => isZero_of_isGE _ 0 j l
  have (K : GradedComplex 𝒜 R) := quasiIsoAt_ιTruncLE K 0 0 le_rfl
  have (K : GradedComplex 𝒜 R) := quasiIsoAt_πTruncGE K 0 0 le_rfl
  have term {K : GradedComplex 𝒜 R} (c : Close W φ (K.homology 0)) (n) : Close W φ ((truncGE (truncLE K 0) 0).X n) := by
    have s : IsStrictlyLE (truncGE (truncLE K 0) 0) 0 := by unfold CochainComplex.truncGE; infer_instance
    obtain l | rfl | l := lt_trichotomy n 0
    · exact .zero (isZero_of_isStrictlyGE _ 0 n l)
    · exact c.sub (((truncGE (truncLE K 0) 0).iCyclesIso 0 1 (by simp) ((isZero_of_isStrictlyLE _ 0 1 one_pos).eq_of_tgt ..)).symm ≪≫
        HomologicalComplex.isoHomologyπ _ (-1) 0 (by simp) ((isZero_of_isStrictlyGE _ 0 (-1) (by simp)).eq_of_src ..) ≪≫
        (isoOfQuasiIsoAt (πTruncGE _ 0) 0).symm ≪≫ isoOfQuasiIsoAt (ιTruncLE K 0) 0).hom
    · exact .zero (isZero_of_isStrictlyLE _ 0 n l)
  obtain ⟨u, p⟩ := exists_cohomologyBoundedBy_mappingCone (ιTruncLE_naturality f 0) ((le h).cohomologyBoundedBy_mappingCone h _) ((le k).cohomologyBoundedBy_mappingCone k _)
  obtain ⟨v, q⟩ := exists_cohomologyBoundedBy_mappingCone (πTruncGE_naturality (truncLEMap f 0) 0).symm ((le h).cohomologyBoundedBy_mappingCone (ge (le h)) _) ((le k).cohomologyBoundedBy_mappingCone (ge (le k)) _)
  exact ⟨_, _, splits_cone u, splits_cone v, rfl, rfl, p, q, fun n =>
    (((term c _).sum (term c' _)).sub (HomologicalComplex.homotopyCofiber.XIsoBiprod (truncGEMap (truncLEMap f 0) 0) n _ rfl).hom).mono fun _ => le_self_add⟩

theorem apply_model (V : Ordinary 𝒜) (e : X.obj ≅ (𝔸.Q R).obj K) : Nonempty ((V.apply X).obj ≅ (𝔸.Q R).obj ((V.operation 𝔸 R).F.obj K)) := by
  induction V generalizing X K with
  | nil => exact ⟨e⟩
  | cons x V ih => exact ih (coneModel x.hom e)

variable (𝔸) in
structure Models (K : GradedComplex 𝒜 R) (X : 𝔸.Mod R) : Prop where
  iso : Nonempty (X.obj ≅ (𝔸.Q R).obj K)
  saturated (a) : 𝔸.Saturated K a

theorem exists_models (X : 𝔸.Mod R) : ∃ K, Models 𝔸 K X := ⟨_, ⟨X.obj.complexIso ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app _))⟩, 𝔸.saturated_cech _⟩

theorem Models.rows (h : Models 𝔸 K X) (j) : ∃ f, Nonempty (rows j X ≅ toSpaces.obj ⟨K.homology j, f⟩) := by
  let V := Ordinary.operation 𝔸 R []
  have i a : IsIso ((homologyMap ((𝔸.toCech R).app K) j).app a) :=
    (NatIso.isIso_map_iff (Serre.homologyIso (GrMod.eval 𝒜 _ a) j) _).1 ((h.saturated a).isIso_HP (𝔸.saturated_cech K a) ((𝔸.toCech R).app K) j)
  have e : (V.rows j).obj X.obj ≅ (K.homology j).map (toQuot R) := (V.rows j).mapIso h.iso.some ≪≫
    (Localization.fac (W := GenericFibreTheory.Rational.weak 𝔸 R) (V.F ⋙ sections 𝔸 R j) (fun _ _ f h => isIso_sections j _ (V.weak f h)) (𝔸.Q R)).app K ≪≫
    (GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)).mapIso (Hom.isoMk' (fun a => asIso ((homologyMap ((𝔸.toCech R).app K) j).app a)) fun _ _ _ _ => GrMod.Hom.comm ..).symm
  refine ⟨fun a => serreQuotientLength_obj.symm.trans_ne ((serreQuotientLength_congr ((GrMod.eval 𝒜 _ a).mapIso e)).symm.trans_ne ((Rate.rows j X).obj a).2), ⟨?_⟩⟩
  exact ⟨⟨fun a => ⟨e.hom.app a⟩, fun _ _ _ => ObjectProperty.hom_ext _ (e.hom.comm ..)⟩, ⟨fun a => ⟨e.inv.app a⟩, fun _ _ _ => ObjectProperty.hom_ext _ (e.inv.comm ..)⟩,
    GrMod.hom_ext fun a => ObjectProperty.hom_ext _ (GrMod.congr_app e.hom_inv_id a), GrMod.hom_ext fun a => ObjectProperty.hom_ext _ (GrMod.congr_app e.inv_hom_id a)⟩

theorem Models.tw (h : Models 𝔸 K X) (g) : Models 𝔸 ((twistComplex 𝒜 R g).obj K) ((tw 𝔸 R g).obj X) :=
  ⟨⟨(Model.twist g).on h.iso.some⟩, fun _ => saturated_twist.2 (h.saturated _)⟩

theorem rows_tw (j g) (X : 𝔸.Mod R) : Nonempty (rows j ((tw 𝔸 R g).obj X) ≅ (rows j X).twist g) := by
  obtain ⟨K, h⟩ := exists_models X
  obtain ⟨⟨f, ⟨e⟩⟩, f', ⟨e'⟩⟩ := And.intro (h.rows j) ((h.tw g).rows j)
  exact ⟨e' ≪≫ toSpaces.mapIso (Y := ⟨(K.homology j).twist g, fun _ => f _⟩) (ObjectProperty.isoMk _ (homologyTwist K g j)) ≪≫ (GrMod.twistF 𝒜 _ g).mapIso e.symm⟩

theorem Models.shift (h : Models 𝔸 K X) : Models 𝔸 (K⟦(1 : ℤ)⟧) (X⟦(1 : ℤ)⟧) := by
  refine ⟨⟨FinPart.shiftIso .. ≪≫ Functor.mapIso _ h.iso.some ≪≫ (((𝔸.Q R).commShiftIso (1 : ℤ)).app K).symm⟩, fun a => ?_⟩
  exact saturated₃ (shortExact_of_splits (splits_cone (𝟙 K))) (h.saturated a)
    (saturated_mapping _ (h.saturated a) (h.saturated a))

theorem rows_shift (n : ℤ) (X : 𝔸.Mod R) : Nonempty (rows 0 (X⟦n⟧) ≅ rows n X) := by
  have one {i j : ℤ} (e : 1 + i = j) (X : 𝔸.Mod R) : Nonempty (rows i (X⟦(1 : ℤ)⟧) ≅ rows j X) := by
    obtain ⟨K, h⟩ := exists_models X
    obtain ⟨⟨f, ⟨a⟩⟩, f', ⟨b⟩⟩ := And.intro (h.rows j) (h.shift.rows i)
    exact ⟨b ≪≫ toSpaces.mapIso (ObjectProperty.isoMk _ (by exact ((homologyFunctor _ (.up ℤ) 0).shiftIso 1 i j e).app K)) ≪≫ a.symm⟩
  induction n generalizing X with
  | zero => exact ⟨Functor.mapIso _ (shiftZero ℤ X)⟩
  | succ n ih => exact ⟨Functor.mapIso _ ((shiftFunctorAdd' _ 1 (n : ℤ) _ (add_comm ..)).app X) ≪≫ (ih _).some ≪≫ (one (add_comm ..) X).some⟩
  | pred n ih => exact ⟨Functor.mapIso _ ((shiftFunctorAdd' _ (-1) (-n : ℤ) _ (by ring)).app X) ≪≫ (ih _).some ≪≫ (one (by ring) _).some.symm ≪≫
    Functor.mapIso _ (shiftNegShift X (1 : ℤ))⟩

theorem Models.elen_homology_eq_len_rows (h : Models 𝔸 K X) (j a) : elen ((K.homology j).obj a) = .ofReal (len ((Rate.rows j X).obj a)) := by
  obtain ⟨f, ⟨e⟩⟩ := h.rows j
  rw [show len ((Rate.rows j X).obj a) = _ from (len_congr ((GrMod.eval 𝒜 _ a).mapIso e)).trans (len_toSpaces f a), ENNReal.ofReal_toReal (f a)]

variable (W) in
structure IsFineUpToError (φ : G → NNReal) (X : 𝔸.Mod R) : Prop where
  regular : ∀ j ≠ 0, ∀ a, len ((rows j X).obj a) ≤ φ a
  near : Within W (φ ·) (rows 0 X)

theorem IsFineUpToError.within (x : IsFineUpToError W φ X) (y : IsFineUpToError W φ Y) (t : IsExt X Y Z) (V : Ordinary 𝒜) (j) :
    Within W (fun a => 3 * spread V (φ + φ + (φ + φ)) a) (rows j (V.apply Z)) := by
  obtain ⟨u, _, t⟩ := t
  replace t := FinPart.isTri_iff.1 t
  obtain ⟨T, -, ⟨e⟩⟩ := exists_splits t
  let a := ShortComplex.π₁.mapIso e ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app T.X₁))
  let b := ShortComplex.π₂.mapIso e ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app T.X₂))
  have sq : u.hom ≫ b.hom = a.hom ≫ (𝔸.Q R).map ((𝔸.cech R).map T.f) := (e.hom.comm₁₂_assoc _).symm.trans <| by
    simp only [a, Iso.trans_hom, Category.assoc]; exact _ ≫= (Functor.whiskerRight (𝔸.toCech R) (𝔸.Q R)).naturality T.f
  have of {X K} (x : IsFineUpToError W φ X) (m : Models 𝔸 K X) : Flat φ K ∧ Close W φ (K.homology 0) :=
    ⟨fun j n a => by grw [m.elen_homology_eq_len_rows, x.regular j n, ENNReal.ofReal_coe_nnreal], (m.rows 0).imp fun _ e => x.near.sub e.some.inv⟩
  have p := of x ⟨⟨a⟩, 𝔸.saturated_cech _⟩; have q := of y ⟨⟨b⟩, 𝔸.saturated_cech _⟩
  obtain ⟨_, c⟩ := ((honest_mappingCone_of_flat_of_close p.1 q.1 p.2 q.2 ((𝔸.cech R).map T.f)).apply (𝔸 := 𝔸) V).close j
  obtain ⟨_, ⟨i⟩⟩ := Models.rows (X := V.apply Z) ⟨apply_model V (t.coneIso.symm ≪≫ (coneCongr a b sq).symm ≪≫ (𝔸.isTri_cone _).coneIso), saturated_apply V fun a =>
    saturated_mapping _ (𝔸.saturated_cech _ a) (𝔸.saturated_cech _ a)⟩ j
  exact (c.sub i.hom).mono fun a => by simp; linarith

end FormsAsCovers.Rate.Fast
