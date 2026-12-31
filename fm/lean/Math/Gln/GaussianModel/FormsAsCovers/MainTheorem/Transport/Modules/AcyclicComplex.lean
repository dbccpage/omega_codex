import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Roof.Free

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Serre DerivedCategory
open RamanujanBound.Descent (cone tri_cone ext_cone nine coneCongr)
open HomologicalComplex (single)

attribute [local instance] HasDerivedCategory.standard

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {K : GradedComplex 𝒜 R} {a : G} {X Y Z : GrD 𝒜 R}

theorem isZero_derived (X : DerivedCategory (ModuleCat.{0} R)) : IsZero X ↔ ∀ j, IsZero ((homologyFunctor _ j).obj X) :=
  ⟨fun z _ => Functor.map_isZero _ z, fun z => ((isIsoZero_iff_source_target_isZero X X).1 ((isIso_iff _ _).2 fun j => (z j).isIso (z j) _)).1⟩

theorem ext_local : IsExt X Y Z → IsExt (cone ((𝔸.sat R).η.app X)) (cone ((𝔸.sat R).η.app Y)) (cone ((𝔸.sat R).η.app Z)) := by
  rintro ⟨f, g, t⟩
  obtain ⟨c, -, e⟩ := nine t (t.map (𝔸.sat R).F) ((𝔸.sat R).η.naturality f)
  have k X := ((tri_cone _).trW_iff _).1 ((𝔸.sat R).trW X)
  have l := 𝔸.isLocal_of_trW (((tri_cone c).trW_iff _).2 (e.rot.prop₂ _ (k Y) ((derived _).le_shift (1 : ℤ) _ (k X))))
  have m := 𝔸.isLocal_of_trW ((𝔸.sat R).trW Z)
  obtain ⟨u, rfl⟩ := (m _ ((𝔸.sat R).loc Z)).2 c
  have := ((𝔸.loc R).isLocal_iff_isIso u ((𝔸.sat R).loc _) ((𝔸.sat R).loc _)).1 ((𝔸.loc R).isLocal.of_precomp _ _ m l)
  exact e.iso₃ (coneCongr (.refl _) (asIso u) (Category.id_comp _).symm)

theorem saturated_single {M : GrMod 𝒜 (ModuleCat.{0} R)} (h : 𝔸.Good M a) (n : ℤ) : 𝔸.Saturated ((single _ (.up ℤ) n).obj M) a := by
  have := 𝔸.saturated_iff.1 h
  have e : (Q.obj ((single _ (.up ℤ) 0).obj M))⟦-n⟧ ≅ Q.obj ((single _ (.up ℤ) n).obj M) := ((singleFunctors _).shiftIso (-n) n 0 (by simp)).app M
  have : IsIso ((derivedGradedPart 𝒜 R a).map (((𝔸.sat R).η.app (Q.obj ((single _ (.up ℤ) 0).obj M)))⟦-n⟧')) :=
    (NatIso.isIso_map_iff ((derivedGradedPart 𝒜 R a).commShiftIso (-n)) _).2 ((shiftFunctor _ (-n)).map_isIso ((derivedGradedPart 𝒜 R a).map _))
  rw [𝔸.saturated_iff, ← NatTrans.naturality_1 _ e, NatTrans.app_shift]
  simp only [Functor.map_comp]; infer_instance

theorem saturated_of_good {n : ℤ} (good : ∀ i, 𝔸.Good (K.X i) a) (zero : ∀ i > n, IsZero (K.X i)) : 𝔸.Saturated K a := by
  have sat {K} : 𝔸.Saturated K a ↔ ∀ j, IsZero ((DerivedPartHomology 𝒜 R a j).obj (cone ((𝔸.sat R).η.app (Q.obj K)))) :=
    𝔸.saturated_iff.trans (((tri_cone _).map (derivedGradedPart 𝒜 R a)).isIso_left.trans (isZero_derived _))
  refine sat.2 fun j => ?_
  obtain ⟨k, l⟩ : ∃ k : ℕ, n + r < j + k := ⟨(n + r - j + 1).toNat, by omega⟩
  induction k generalizing K n with
  | zero =>
    have z i (l : n < i) := (HomologicalComplex.ExactAt.of_isZero (zero i l)).isZero_homology
    refine prop_of_isExt (P := IsZero) ((ext_cone _).rot.map (derivedGradedPart 𝒜 R a)) ((𝔸.isZero_H_of_degrees a fun i _ _ =>
      ObjectProperty.prop_of_isZero _ (z i (by omega))).of_iso ((𝔸.HypercohomologyIso R a j).app K).symm) (IsZero.of_iso ?_ (Functor.mapIso _ (((derivedGradedPart 𝒜 R a).commShiftIso _).app _)))
    exact (prop_shift (P := IsZero)).2 ((HomologicalComplex.ExactAt.of_isZero (K := (part 𝒜 R a).obj K)
      ((GrMod.eval 𝒜 _ a).map_isZero (zero (1 + j) (by omega)))).isZero_homology.of_iso ((PartHomologyIso 𝒜 R a (1 + j)).app K).symm)
  | succ k ih =>
    let f : (single _ (.up ℤ) n).obj (K.X n) ⟶ K := HomologicalComplex.mkHomFromSingle (𝟙 _) fun i (e : n + 1 = i) => (zero i (by omega)).eq_of_tgt ..
    have top : IsIso (f.f n) := by rw [HomologicalComplex.mkHomFromSingle_f]; infer_instance
    have off i := HomologicalComplex.isZero_single_obj_X (.up ℤ) n (K.X n) i
    have : Mono f := HomologicalComplex.mono_of_mono_f _ fun i => (eq_or_ne i n).elim (fun e => by subst e; infer_instance) fun e => (off i e).mono _
    have e i := (shortExact_cokernel f).map_of_exact (HomologicalComplex.eval _ _ i)
    have same i : ∃ m, (i > n - 1 → m > n) ∧ Nonempty (K.X m ≅ (cokernel f).X i) := by
      obtain rfl | ne := eq_or_ne i n
      · exact ⟨i + 1, by omega, ⟨(zero _ (by omega)).iso ((e i).isIso_f_iff.1 top)⟩⟩
      · exact ⟨i, by omega, ⟨@asIso _ _ _ _ _ ((e i).isIso_g_iff.2 (off i ne))⟩⟩
    choose m big i using same
    exact prop_of_isExt (P := IsZero) ((ext_local (Serre.isTri_Q (shortExact_cokernel f)).isExt).map (derivedGradedPart 𝒜 R a)) (sat.1 (saturated_single (good n) n) j)
      (ih (n := n - 1) (fun x => (good (m x)).of_iso (Functor.mapIso _ (i x).some)) (fun x l => (zero _ (big x l)).of_iso (i x).some.symm) (by omega))

end FormsAsCovers.Summit.Transport
