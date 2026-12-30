import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.SchemeStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Specialisation.Localisation
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.TorsionSpecialisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Torsion.JacobianTorsionFiniteEtaleSubscheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianRelativeDimensionOverLocalRing

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory AlgebraicGeometry MonObj
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange specAlongRingHom law homAsPoint)
open MainClauses.AbelianCuspForms.PointSpecialisation (pointsAlong)
open VersalFamily (sp)

namespace Red

theorem lift {L : Type} [Field L] (O : Subring L) (hO : ∀ x : L, IsIntegral O x → x ∈ O) (𝒜 : AbelianScheme O) (g : ℕ)
    (hg : SmoothOfRelativeDimension g 𝒜.X.hom) (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : O)) (x : specAlongRingHom O.subtype ⟶ 𝒜.X) (hx : x ^ n = 1) :
    ∃ y : Spec (.of O) ⟶ 𝒜.X.left, y ≫ 𝒜.X.hom = 𝟙 _ ∧ sp O.subtype ≫ y = x.left := by
  have hA := MainClauses.AbelianCuspForms.bundle_of 𝒜.X
  obtain ⟨B, _, _, _, _, em, hι, _, h⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_finite_etale_isClosedImmersion_nsmul_eq_one_iff_of_isUnit (law 𝒜.X)
      ((MainClauses.AbelianCuspForms.law_spec O 𝒜.X).2.1 (MainClauses.AbelianCuspForms.PModel.isCommMonObj 𝒜)) hA g
      (fun s => SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq 𝒜.X.hom g s (hA.connectedFibres s).nonempty) n hn hu
  obtain ⟨z, hz⟩ : ∃ z : Spec (.of L) ⟶ Spec (.of B), z ≫ em = x.left :=
    (h _ _ (homAsPoint x)).1 (by rw [← MainClauses.AbelianCuspForms.toPt_pow, hx, MainClauses.AbelianCuspForms.toPt_one])
  obtain ⟨a, rfl⟩ := Spec.map_surjective z
  have ha : CommRingCat.ofHom (algebraMap O B) ≫ a = CommRingCat.ofHom O.subtype := Spec.map_injective (by
    rw [Spec.map_comp, ← hι, ← Category.assoc, hz]
    exact Over.w x)
  have ha' (r : O) : a.hom (algebraMap O B r) = r.1 := congrArg (fun z : CommRingCat.of O ⟶ .of L => z.hom r) ha
  let a' : B →ₐ[O] L := ⟨a.hom, ha'⟩
  let b : B →+* O := a.hom.codRestrict O fun t => hO _ ((Algebra.IsIntegral.isIntegral (R := O) t).map a')
  refine ⟨sp b ≫ em, ?_, ?_⟩
  · rw [Category.assoc, hι, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext r
    exact ha' r
  · rw [← hz, ← Category.assoc, ← Spec.map_comp]
    rfl

theorem card {S O k : Type} [CommRing S] [CommRing O] [Field k] [IsAlgClosed k] {f : S →+* O} {𝒴 : AbelianScheme S} {𝒜 : AbelianScheme O}
    {p : 𝒜.X.left ⟶ 𝒴.X.left} (hp : IsBaseChange f 𝒴.X 𝒜.X p) {g : ℕ} (hg : SmoothOfRelativeDimension g 𝒜.X.hom) (h : O →+* k)
    (h2 : IsUnit ((2 : ℕ) : O)) : Nat.card {y : specAlongRingHom (h.comp f) ⟶ 𝒴.X // y ^ 2 = 1} = 2 ^ (2 * g) := by
  obtain ⟨B, pr, hB, hd⟩ := MainClauses.AbelianCuspForms.base_change.1 O k h 𝒜.X
  obtain ⟨e, -⟩ := VersalFamily.LSpecialAux.points (𝒳 := 𝒴) ⟨B, _, MainClauses.AbelianCuspForms.base_change.2 _ _ _ f h _ _ _ _ _ hp hB⟩
  have hk : ((2 : ℕ) : k) ≠ 0 := by
    have := (h2.map h).ne_zero
    rwa [map_natCast] at this
  rw [← MainClauses.AbelianCuspForms.count k k (algebraMap k k) B g 2 (hd g hg) hk]
  exact (Nat.card_congr (e.toEquiv.subtypeEquiv fun y => by
    change _ ↔ e y ^ 2 = 1
    rw [← map_pow, e.map_eq_one_iff])).symm

end Red

theorem stRed : StRed := by
  intro S k _ _ _ O _ f h 𝒴 n C hc h2 hO
  have h2' : IsUnit ((2 : ℕ) : O) := by exact_mod_cast h2
  have hd : IsDominant (sp O.subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical O.subtype).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 O.subtype_injective]; exact bot_le)⟩
  have hi (y y' : specAlongRingHom f ⟶ 𝒴.X) (e : sp O.subtype ≫ y.left = sp O.subtype ≫ y'.left) : y = y' :=
    Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of O)) 𝒴.X.hom ((Over.w y).trans (Over.w y').symm) _ e)
  refine ⟨hi, ?_⟩
  obtain ⟨𝒜, p, hp⟩ := MainClauses.AbelianCuspForms.PModel.exists_baseChange f 𝒴
  obtain ⟨g, hg⟩ := (law 𝒜.X).exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  obtain ⟨e, he⟩ := (MainClauses.AbelianCuspForms.base_hom _ _ f _ _ _ _ p p hp hp).1 ℂ O.subtype
  have hm (m : ℕ) : IsUnit ((2 ^ m : ℕ) : O) := by rw [Nat.cast_pow]; exact h2'.pow m
  obtain ⟨C₀, hC⟩ := Desc.exists_comap C (pointsAlong 𝒴.X f O.subtype _ rfl)
    (fun y y' e => hi y y' (congrArg (fun z : specAlongRingHom _ ⟶ 𝒴.X => z.left) e)) fun x => by
      obtain ⟨m, hx⟩ := (C.range _).1 ⟨x, rfl⟩
      obtain ⟨x', hx'⟩ := e.surjective (C.p x)
      rw [← hx'] at hx ⊢
      obtain ⟨y, hy, e'⟩ := Red.lift O hO 𝒜 g hg (2 ^ m) (by positivity) (hm m) x' (e.map_eq_one_iff.1 (by rw [map_pow, hx]))
      refine ⟨Over.homMk (y ≫ p) ?_, Over.OverMorphism.ext ?_⟩
      · change (y ≫ p) ≫ 𝒴.X.hom = sp f
        rw [Category.assoc, hp.isPullback.w, ← Category.assoc, hy, Category.id_comp]
      · rw [he, ← e']
        exact (Category.assoc _ _ _).symm
  obtain ⟨C', hC'⟩ := VersalFamily.LSpecialAux.exists_coord (fun a b => mul_comm a b) (fun a b => mul_comm a b) C₀ (pointsAlong 𝒴.X f h _ rfl)
    (fun m y hy e => VersalFamily.LSpecialAux.rigid 𝒴 f h _ (hm m) y hy e)
    ((Red.card hp hg h h2').trans ((Red.card hp hg O.subtype h2').symm.trans (MainClauses.AbelianCuspForms.TateLatticeCoordinates.card_torsion C)))
  exact ⟨C', fun x => ⟨C₀.p x, congrArg (fun z : specAlongRingHom _ ⟶ 𝒴.X => z.left) (hC x),
    (congrArg (fun z : specAlongRingHom _ ⟶ 𝒴.X => z.left) (hC' x)).symm⟩⟩

end AbelianMotives.ClassicalResults₂.HalfTwist₂
