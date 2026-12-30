import Gln.GaussianModel.Ramanujan.Pairing.ColourAction
import Gln.GaussianModel.Ramanujan.Pairing.HomologicalRankFunction

noncomputable section
namespace RamanujanBound.Axes.Base.ColourSections
open CategoryTheory Limits Pairing CochainComplex

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {k : Type} [CommRing k] {X : Variety k} [Algebra X.A B] {β : 𝔸.Base X} {J J' : Ideal X.A}
  {𝔅 : Type} [BooleanAlgebra 𝔅] {K L : GradedComplex 𝒜 R}

variable (𝔸) in
structure _root_.RamanujanBound.Axes.FinOn (J : Ideal X.A) (K : GradedComplex 𝒜 R) : Prop where
  kills (n) : Kills J (K.X n)
  fin : isFin _ ((𝔸.Q R).obj K)

variable (𝔸 R J) in
abbrev sat := Fracs.functor 𝔸 R J ⋙ 𝔸.toSpace.res R

variable (e : β.ColourSections J 𝔅)

section
variable (F : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod (spaceDeg r) (ModuleCat.{0} R)) [F.Additive] (η : 𝔅 → (F ⟶ F))

def cohOf : GradedHomotopyCategory 𝒜 R ⥤ Ops 𝔅 (ModuleCat.{0} R) :=
  Ops.lift (F.mapHomotopyCategory _ ⋙ (space r).H R 0 0) fun c => Functor.whiskerRight ((η c).mapHomotopyCategory _) _

instance : (cohOf F η).IsHomological :=
  have : (cohOf F η).Additive := by unfold cohOf; infer_instance
  ⟨fun T t => (Ops.exact_iff _).2 ((F.mapHomotopyCategory _ ⋙ (space r).H R 0 0).map_distinguished_exact T t)⟩

theorem objectLength_cohOf (K : GradedComplex 𝒜 R) (j : ℤ) :
    elen ((cohOf F η).obj (((HomotopyCategory.quotient _ _).obj K)⟦j⟧)).obj = (((space r).Q R).obj ((F.mapHomologicalComplex _).obj K)).hl 0 (0 + j) :=
  (Large.cohomologyLength_Qh_obj ..).symm.trans <| (Large.cohomologyLength_congr₂ (((F.mapHomotopyCategory _ ⋙ (space r).LargeLocalisation R).commShiftIso j).app _) 0 0).trans (Large.cohomologyLength_shift₂ ..)

variable {F η} in
theorem bigChi_cohOf {F' : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod (spaceDeg r) (ModuleCat.{0} R)} [F'.Additive]
    {η' : 𝔅 → (F' ⟶ F')} (γ : 𝔅 ≃o 𝔅) (f : F' ⟶ F) (w : ∀ c, η' c ≫ f = f ≫ η (γ c))
    (iso : ∀ n, IsIso (f.app (K.X n))) (c) :
    bigChi (cohOf F η) ((HomotopyCategory.quotient _ _).obj K) (γ c) = bigChi (cohOf F' η') ((HomotopyCategory.quotient _ _).obj K) c := by
  refine congrArg RamanujanBound.altSum (funext fun j => ?_)
  have i := ((HomotopyCategory.quotient _ _).commShiftIso j).app K
  refine (bigRank_congr ((cohOf F η).mapIso i)).symm.trans (.trans ?_ (bigRank_congr ((cohOf F' η').mapIso i)))
  let g := (f.mapHomologicalComplex _).app (K⟦j⟧)
  have := @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ g fun n => iso (n + j)
  have z c : ((η' c).mapHomologicalComplex _).app _ ≫ g = g ≫ ((η (γ c)).mapHomologicalComplex _).app _ :=
    HomologicalComplex.hom_ext _ _ fun n => congr_app (w c) _
  exact bigRank_rename γ (((space r).ComplexHypercohomology R 0 0).mapIso (asIso g)) fun c =>
    (((space r).ComplexHypercohomology R 0 0).map_comp ..).symm.trans ((Functor.congr_map _ (z c)).trans (Functor.map_comp ..))

end

variable (R) in
abbrev coh := cohOf (sat 𝔸 R J) (e.op R)

def chi (K : GradedComplex 𝒜 R) : 𝔅 → ℝ := bigChi (e.coh R) ((HomotopyCategory.quotient _ _).obj K)

theorem objectLength_coh (h : ∀ n, Kills J (K.X n)) (j : ℤ) :
    elen ((e.coh R).obj (((HomotopyCategory.quotient _ _).obj K)⟦j⟧)).obj = ((𝔸.Q R).obj K).hl 0 j := by
  let u : K ⟶ ((Fracs.functor 𝔸 R J).mapHomologicalComplex _).obj K := ⟨fun n => Fracs.unit (h n), fun _ _ _ => Fracs.unit_natural ..⟩
  have := isIso_Q (𝔸 := 𝔸) u fun n => Fracs.isoModSerre_unit (h n)
  refine (objectLength_cohOf ..).trans <| (Large.cohomologyLength_congr₂ ((𝔸.toSpace.push R).mapIso (asIso ((𝔸.Q R).map u)) ≪≫ (𝔸.toSpace.localisationCompPushIso R).app _) _ _).symm.trans ?_
  rw [Hom.cohomologyLength_push₂, map_zero, zero_add]

theorem hasChi (h : 𝔸.FinOn J K) : HasChi (e.coh R) ((HomotopyCategory.quotient _ _).obj K) :=
  have ⟨N, z⟩ := Large.exists_degrees h.fin 0
  ⟨fun j => (e.objectLength_coh h.kills j).trans_lt (Large.cohomologyLength_ne_top₂ h.fin 0 j).lt_top,
    (Set.finite_Icc (-N : ℤ) N).subset fun j n => abs_le.1 (not_lt.1 fun l => n ((e.objectLength_coh h.kills j).trans (z j l)))⟩

theorem chi_sup (h : 𝔸.FinOn J K) {c d : 𝔅} (x : Disjoint c d) : e.chi K (c ⊔ d) = e.chi K c + e.chi K d := (e.hasChi h).sup x

theorem abs_chi_le (h : 𝔸.FinOn J K) (c) : |e.chi K c| ≤ (esize ((𝔸.Q R).obj K)).toReal := by
  refine (ENNReal.ofReal_le_iff_le_toReal h.fin.ne).1 ((e.hasChi h).abs_le.trans ((tsum_congr (e.objectLength_coh h.kills)).trans_le ?_))
  dsimp only [esize]
  split
  exacts [.trans (by rw [zero_smul]) (Finset.single_le_sum_of_canonicallyOrdered (i := 0) (by simp)), le_top]

theorem _root_.RamanujanBound.Axes.FinOn.cone (h : 𝔸.FinOn J K) (h' : 𝔸.FinOn J L) (f : K ⟶ L) : 𝔸.FinOn J (mappingCone f) where
  fin := (𝔸.isTri_cone f).isExt.fin₃ h.fin h'.fin
  kills n a m t := by
    have z {M} (k : Kills J M) (p : (mappingCone f).X n ⟶ M) : Tot.map p (a • t) = 0 := ((lin X p).map_smul a t).trans (k a m _)
    simpa [z (h.kills _), z (h'.kills _)] using congr(Tot.map $(mappingCone.id_X f n _ rfl) (a • t)).symm

theorem chi_cone (h : 𝔸.FinOn J K) (h' : 𝔸.FinOn J L) (f : K ⟶ L) : e.chi L = e.chi K + e.chi (mappingCone f) :=
  bigChi_add (isTri_of_mem (HomotopyCategory.mappingCone_triangleh_distinguished f)).isExt (e.hasChi h) (e.hasChi h') (e.hasChi (h.cone h' f))

theorem chi_of_isZero (h : ∀ n, Kills J (K.X n)) (z : IsZero ((𝔸.Q R).obj K)) : e.chi K = 0 :=
  funext fun c => abs_nonpos_iff.1 ((e.abs_chi_le ⟨h, .of_isZero z⟩ c).trans (by rw [esize_eq_zero.2 z]; rfl))

theorem chi_of_isIso (h : 𝔸.FinOn J K) (h' : 𝔸.FinOn J L) (f : K ⟶ L) (i : IsIso ((𝔸.Q R).map f)) : e.chi K = e.chi L := by
  rw [e.chi_cone h h' f, e.chi_of_isZero (h.cone h' f).kills ((𝔸.isTri_cone f).isIso_left.1 i), add_zero]

theorem chi_iso (i : K ≅ L) : e.chi K = e.chi L := bigChi_congr _ ((HomotopyCategory.quotient _ _).mapIso i)

theorem chi_shift (K : GradedComplex 𝒜 R) (n : ℤ) : e.chi (K⟦n⟧) = (-1 : ℝ) ^ n • e.chi K :=
  (bigChi_congr _ (((HomotopyCategory.quotient _ _).commShiftIso n).app K)).trans (bigChi_shift _ n)

theorem chi_short {S : ShortComplex (GradedComplex 𝒜 R)} (s : ∀ n, 𝔸.Short (S.map (HomologicalComplex.eval _ _ n))) (h₁ : 𝔸.FinOn J S.X₁)
    (h₂ : 𝔸.FinOn J S.X₂) (h₃ : 𝔸.FinOn J S.X₃) : e.chi S.X₂ = e.chi S.X₁ + e.chi S.X₃ := by
  rw [e.chi_cone h₁ h₂ S.f, e.chi_of_isIso (h₁.cone h₂ _) h₃ (mappingCone.descShortComplex S) ((isIso_Q_iff _).2 fun j => ?_)]
  have := mappingCone.quasiIso_descShortComplex <|
    HomologicalComplex.shortExact_of_degreewise_shortExact (S.map ((Serre.q (𝔸.negligible R)).mapHomologicalComplex _)) fun n => (s n).shortExact
  refine (Serre.isIso_q ..).1 ((NatIso.isIso_map_iff (Serre.homologyIso (Serre.q (𝔸.negligible R)) j) _).1 ?_)
  rw [Functor.comp_map, ← mappingCone.mapHomologicalComplexIso_hom_descShortComplex]
  exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap _ j))

theorem chi_congr (e' : β.ColourSections J' 𝔅) (le : J ≤ J') (γ : 𝔅 ≃o 𝔅) (h : 𝔸.FinOn J' K)
    (agree : ∀ {c s t a b}, e.Rep (γ c) s a → e'.Rep c t b → 𝔸.Vanishes J' (t.val • a - s.val • b)) (c) : e.chi K (γ c) = e'.chi K c := by
  have mono (M : GrMod 𝒜 (ModuleCat.{0} R)) g : (Fracs.graded 𝔸 M J').deg g ≤ (Fracs.graded 𝔸 M J).deg g := fun _ m => ⟨m.1, fun a z => m.2.1 a (le z), m.2.2⟩
  let η : Fracs.functor 𝔸 R J' ⟶ Fracs.functor 𝔸 R J := ⟨fun M => Graded.hom _ _ .id (fun _ _ => rfl) (mono M), fun _ _ _ => rfl⟩
  have iso {M} (k : Kills J' M) : IsIso (η.app M) := (GrMod.isIso_iff _).2 fun g => (ConcreteCategory.isIso_iff_bijective _).2
    ⟨Submodule.inclusion_injective (mono M g), fun u => ⟨⟨u.1, u.2.1, fun a m => funext fun i => by
      obtain ⟨n, t, z⟩ := u.2.2.2 i
      have : 𝔸.x i ^ n • a • u.1 = 0 := by rw [smul_comm, ← z, ← algebraMap_smul B a, ← Fracs.of_smul, algebraMap_smul, k a m, map_zero]
      exact (𝔸.form i).away_cancel n ((congrFun this i).trans (smul_zero _).symm), u.2.2.2⟩, rfl⟩⟩
  refine bigChi_cohOf γ (Functor.whiskerRight η _) (fun c => NatTrans.ext <| funext fun M => GrMod.hom_ext fun g => ModuleCat.hom_ext <|
    LinearMap.ext fun u => e.eq_of_rep (γ c) fun {s a} p => .trans (Fracs.eq_of_forms β fun y => ?_) (smul_act p _).symm)
    (fun n => have := iso (h.kills n); (𝔸.toSpace.res R).map_isIso (η.app (K.X n))) c
  obtain ⟨t, b, n, q⟩ := e'.exists_rep c y
  have key {g} (u : (Fracs.graded 𝔸 M J').deg g) : t.val • s.val • (e'.act M g c u).1 = t.val • a • u.1 := by
    rw [smul_comm, smul_act q]
    simpa [sub_smul, sub_eq_zero, eq_comm] using Fracs.smul_eq_zero u.2.2.1 (agree p q)
  exact ⟨t, n, key u⟩

open HomologicalComplex in
private theorem exists_single (F : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod (spaceDeg r) (ModuleCat.{0} R)) [F.Additive] {M N} (u : N ⟶ F.obj M)
    (good : (space r).Good N 0) [IsIso (((space r).of R).map u)] :
    ∃ w : (F.obj M).obj 0 ⟶ ((space r).ComplexHypercohomology R 0 0).obj ((F.mapHomologicalComplex _).obj ((single _ _ 0).obj M)), erank (u.app 0 ≫ w) = elen (N.obj 0) ∧
      ∀ (η : F ⟶ F) ε, ε ≫ u.app 0 = u.app 0 ≫ (η.app M).app 0 →
        ε ≫ u.app 0 ≫ w = (u.app 0 ≫ w) ≫ ((space r).ComplexHypercohomology R 0 0).map ((η.mapHomologicalComplex _).app _) := by
  obtain ⟨w, hw⟩ : ∃ w : (single _ (.up ℤ) 0).obj (F.obj M) ≅ (F.mapHomologicalComplex _).obj ((single _ _ 0).obj M),
      ∀ η : F ⟶ F, (single _ _ 0).map (η.app M) ≫ w.hom = w.hom ≫ (η.mapHomologicalComplex _).app _ :=
    ⟨((singleMapHomologicalComplex F _ 0).app M).symm, fun η => from_single_hom_ext (by simp [single_map_f_self])⟩
  have := (good_iff.1 good).1
  have paste {A B D : ModuleCat.{0} R} {f : A ⟶ B} {g : B ⟶ D} {a b d} (h : a ≫ f = f ≫ b) (h' : b ≫ g = g ≫ d) : a ≫ f ≫ g = (f ≫ g) ≫ d := by
    simp [reassoc_of% h, h']
  refine ⟨((space r).toH₀ R 0).app (F.obj M) ≫ ((space r).ComplexHypercohomology R 0 0).map w.hom, ?_, fun η ε h => paste h ?_⟩
  · exact (congrArg erank (((space r).toH₀ R 0).naturality_assoc u _)).trans <| (imageLength_epi_comp ..).trans <| (imageLength_comp_mono ..).trans <|
      (Large.hrank_largeLocalisation_map ..).symm.trans <| (Large.hrank_congr (f := ((space r).of R).map u) (g := 𝟙 _) (.refl _) (asIso (((space r).of R).map u)).symm
        ((IsIso.hom_inv_id _).trans (Category.id_comp _).symm) 0 0).trans (Large.cohomologyLength_of_zero_eq_elen N 0)
  · exact (paste (((space r).toH₀ R 0).naturality (η.app M)) (((space r).ComplexHypercohomology R 0 0).map_commSq ⟨hw η⟩).w :)

private theorem bigRank_single (F : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod (spaceDeg r) (ModuleCat.{0} R)) [F.Additive] (η : 𝔅 → (F ⟶ F)) {M N}
    (u : N ⟶ F.obj M) (good : (space r).Good N 0) (_ : IsIso (((space r).of R).map u)) (fin : elen (N.obj 0) ≠ ⊤) (ε : 𝔅 → (N.obj 0 ⟶ N.obj 0))
    (comm : ∀ c, ε c ≫ u.app 0 = u.app 0 ≫ ((η c).app M).app 0) :
    letI W := (cohOf F η).obj ((HomotopyCategory.quotient _ _).obj ((HomologicalComplex.single _ _ 0).obj M))
    elen W.obj = elen (N.obj 0) → ∀ c, bigRank W c = bigRank ⟨N.obj 0, ε⟩ c := fun len c => by
  obtain ⟨w, rk, hw⟩ := exists_single F u good
  exact (bigRank_of_imageLength (U := ⟨_, ε⟩) (V := (cohOf F η).obj ((HomotopyCategory.quotient _ _).obj ((HomologicalComplex.single _ _ 0).obj M)))
    ⟨(u.app 0 ≫ w :), fun c => hw (η c) _ (comm c)⟩ fin.lt_top rk len).symm

theorem chi_single {M : GrMod 𝒜 (ModuleCat.{0} R)} (kills : Kills J M) (good : 𝔸.Good M 0) (fin : elen (M.obj 0) ≠ ⊤) {ε : 𝔅 → (M.obj 0 ⟶ M.obj 0)}
    (rules : SetRules ε) (acts : ∀ c (y : X.Point), ∃ s a, s.val ∉ y.ideal ∧ e.Rep c s a ∧ ∀ m, 𝔸.Irrelevant (a • Tot.of M 0 m - s.val • Tot.of M 0 (ε c m)))
    (c) : e.chi ((HomologicalComplex.single _ (.up ℤ) 0).obj M) c = (erank (ε c)).toReal := by
  let K := (HomologicalComplex.single _ (.up ℤ) 0).obj M
  have len j := (e.objectLength_coh (K := K) (fun n a m t => by
    obtain rfl | z := eq_or_ne n 0
    · exact Tot.map_injective (HomologicalComplex.singleObjXSelf _ _ M).hom (((lin X _).map_smul a t).trans ((kills a m _).trans (map_zero _).symm))
    · exact isZero_iff_tot.1 (HomologicalComplex.isZero_single_obj_X _ _ _ _ z) _) j).trans (Large.cohomologyLength_of_good₂ good j)
  have i := (e.coh R).mapIso ((shiftFunctorZero _ ℤ).app ((HomotopyCategory.quotient _ _).obj K))
  rw [chi, bigChi, RamanujanBound.altSum_eq_sum (s := {0}) fun j n => bigRank_of_null ((len j).trans (by simp_all)), Finset.sum_singleton, zpow_zero, one_mul,
    bigRank_congr i]
  have honest : bigRank ⟨M.obj 0, ε⟩ c = (erank (ε c)).toReal := (bigRank_eq fin.lt_top).trans <| .trans (Ops.ObeysSetRulesModuloNull.supAttainedRank_eq (Ops.honest_of_setRules
    ⟨ObjectProperty.hom_ext _ rules.top, fun _ _ => ObjectProperty.hom_ext _ (rules.inf ..), fun d => ObjectProperty.hom_ext _ (rules.sup d)⟩) c)
    (BigLength.rank_eq _)
  replace len := ((objectLength_congr ((Ops.forget ..).mapIso i)).symm.trans (len 0)).trans (ite_eq_left rfl)
  rw [← honest]
  clear honest rules
  revert ε good fin len
  rw [← map_zero 𝔸.toSpace.deg]
  intro good fin ε acts len
  let u := (𝔸.toSpace.res R).map (Fracs.unit (𝔸 := 𝔸) kills)
  have comm c : ε c ≫ u.app 0 = u.app 0 ≫ ((e.op R c).app M).app 0 := ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <|
    Fracs.eq_of_forms β fun y => by
      obtain ⟨s, a, n, p, z⟩ := acts c y
      have : Fracs.of 𝔸 M _ = 0 := funext fun i => (𝔸.form i).toAway_eq_zero.2 (z m i)
      rw [map_sub, sub_eq_zero, ← algebraMap_smul B s.val, Fracs.of_smul, Fracs.of_smul] at this
      exact ⟨s, n, this.symm.trans (smul_act p ⟨_, Fracs.of_mem kills m⟩).symm⟩
  have := (isIso_of_iff (𝔸 := 𝔸) _).2 (Fracs.isoModSerre_unit (𝔸 := 𝔸) kills)
  have : IsIso (((space r).of R).map u) := (NatIso.isIso_map_iff (𝔸.toSpace.pushOf R) (Fracs.unit kills)).1 ((𝔸.toSpace.push R).map_isIso _)
  exact bigRank_single (sat 𝔸 R J) (e.op R) (M := M) u (𝔸.toSpace.good_res_iff.2 good) this fin ε comm len c

end RamanujanBound.Axes.Base.ColourSections
