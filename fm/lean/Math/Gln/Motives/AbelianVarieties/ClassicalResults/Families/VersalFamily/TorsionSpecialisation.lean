import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.Specialisation
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GoodReductionLemmas
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LatticeCoordinates
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.NeronModel

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory AlgebraicGeometry MonObj Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange specAlongRingHom specAlong)
open MainClauses.AbelianCuspForms.PointSpecialisation (specHom pointsAlong)

namespace LSpecialAux

theorem exists_coord {ℓ n : ℕ} [Fact ℓ.Prime] {M M' : Type} [Group M] [Group M'] (hc : ∀ a b : M, a * b = b * a)
    (hc' : ∀ a b : M', a * b = b * a) (S : Coord ℓ n M) (r : M →* M') (hi : ∀ (m : ℕ) y, y ^ ℓ ^ m = 1 → r y = 1 → y = 1)
    (hn : Nat.card {y : M' // y ^ ℓ = 1} = ℓ ^ n) : ∃ S' : Coord ℓ n M', ∀ x, S'.p x = r (S.p x) := by
  have hp : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  have key : ∀ (m : ℕ) (z : M'), z ^ ℓ ^ m = 1 → ∃ x, r (S.p x) = z := by
    intro m
    induction m with
    | zero =>
      intro z hz
      rw [pow_zero, pow_one] at hz
      exact ⟨1, by rw [map_one, map_one, hz]⟩
    | succ m ih =>
      intro z hz
      obtain ⟨x, hx⟩ := ih (z ^ ℓ) (by rw [← pow_mul, ← pow_succ', hz])
      obtain ⟨x', rfl⟩ : ∃ x', x' ^ ℓ = x := ⟨.ofAdd ((ℓ : ℚ_[ℓ])⁻¹ • x.toAdd), by
        rw [← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_inv_smul₀ (Nat.cast_ne_zero.2 hp), ofAdd_toAdd]⟩
      rw [map_pow, map_pow] at hx
      obtain ⟨y, hy, e⟩ := MainClauses.AbelianCuspForms.GoodReductionLemmas.torsion_surjective hc r ℓ (ℓ ^ n) (pow_ne_zero _ hp)
        (fun y h => hi 1 y (by rwa [pow_one])) (MainClauses.AbelianCuspForms.TateLatticeCoordinates.card_torsion S) hn (z * (r (S.p x'))⁻¹)
        (by rw [Commute.mul_pow (hc' _ _), inv_pow, hx, mul_inv_cancel])
      obtain ⟨w, rfl⟩ := (S.range y).2 ⟨1, by rwa [pow_one]⟩
      exact ⟨w * x', by rw [map_mul, map_mul, e, inv_mul_cancel_right]⟩
  refine ⟨⟨r.comp S.p, fun x => ?_, fun z => ⟨?_, fun ⟨m, hm⟩ => key m z hm⟩⟩, fun _ => rfl⟩
  · rw [← S.ker, MonoidHom.comp_apply]
    obtain ⟨m, hm⟩ := (S.range _).1 ⟨Multiplicative.ofAdd x, rfl⟩
    exact ⟨hi m _ hm, fun h => by rw [h, map_one]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨m, hm⟩ := (S.range _).1 ⟨x, rfl⟩
    exact ⟨m, by rw [MonoidHom.comp_apply, ← map_pow, hm, map_one]⟩

theorem bijective {R O k : Type} [CommRing R] [CommRing O] [IsDomain O] [ValuationRing O] [Field k] [Algebra O k] [IsFractionRing O k]
    (X : Over (Spec (.of R))) [GrpObj X] [hX : IsProper X.hom] (f : R →+* O) (g : R →+* k) (hg : (algebraMap O k).comp f = g) :
    Function.Bijective (pointsAlong X f (algebraMap O k) g hg) := by
  rw [IsProper.eq_valuativeCriterion] at hX
  have key : ∀ y : specAlongRingHom g ⟶ X, ∃! x, pointsAlong X f (algebraMap O k) g hg x = y := fun y => by
    obtain ⟨u⟩ := hX.1.1.1 { R := O, K := k, i₁ := y.left, i₂ := (specAlongRingHom f).hom, commSq := ⟨(Over.w y).trans (Over.w (specHom f (algebraMap O k) g hg)).symm⟩ }
    refine ⟨Over.homMk u.default.l u.default.fac_right, Over.OverMorphism.ext u.default.fac_left, fun x hx => Over.OverMorphism.ext ?_⟩
    exact congrArg CommSq.LiftStruct.l (u.uniq ⟨x.left, congrArg (fun z : specAlongRingHom g ⟶ X => z.left) hx, Over.w x⟩)
  exact (Function.bijective_iff_existsUnique _).2 key

theorem rigid {R O U : Type} [CommRing R] [CommRing O] [IsDomain O] [IsLocalRing O] [CommRing U] [Nontrivial U] (𝒳 : AbelianScheme R)
    (φ : R →+* O) (h : O →+* U) (n : ℕ) (hn : IsUnit (n : O)) (x : specAlongRingHom φ ⟶ 𝒳.X) (hx : x ^ n = 1)
    (h1 : pointsAlong 𝒳.X φ h _ rfl x = 1) : x = 1 := by
  obtain ⟨𝒜, p, hp⟩ := MainClauses.AbelianCuspForms.PModel.exists_baseChange φ 𝒳
  obtain ⟨e, he⟩ : ∃ e : (specAlongRingHom (RingHom.id O) ⟶ 𝒜.X) ≃* (specAlongRingHom φ ⟶ 𝒳.X), ∀ y, (e y).left = y.left ≫ p :=
    (MainClauses.AbelianCuspForms.base_hom _ _ φ _ _ _ _ p p hp hp).1 O (RingHom.id O)
  obtain ⟨e', he'⟩ : ∃ e : (specAlongRingHom (h.comp (RingHom.id O)) ⟶ 𝒜.X) ≃* (specAlongRingHom (h.comp φ) ⟶ 𝒳.X), ∀ y, (e y).left = y.left ≫ p :=
    (MainClauses.AbelianCuspForms.base_hom _ _ φ _ _ _ _ p p hp hp).1 U (h.comp (RingHom.id O))
  obtain ⟨y, rfl⟩ := e.surjective x
  have h2 : e' (pointsAlong 𝒜.X (RingHom.id O) h _ rfl y) = pointsAlong 𝒳.X φ h _ rfl (e y) := Over.OverMorphism.ext (by
    rw [he']
    change (sp h ≫ y.left) ≫ p = sp h ≫ (e y).left
    rw [he]
    exact Category.assoc _ _ _)
  have h3 := e'.map_eq_one_iff.1 (h2.trans h1)
  rw [← map_pow] at hx
  exact e.map_eq_one_iff.2 (MainClauses.AbelianCuspForms.torsion_rigid O O U (RingHom.id O) h 𝒜 n (MainClauses.AbelianCuspForms.PModel.isCommMonObj 𝒜) hn y
    (e.map_eq_one_iff.1 hx) (congrArg (fun z : specAlongRingHom _ ⟶ 𝒜.X => z.left) h3))

theorem points {R k : Type} [CommRing R] [Field k] {𝒳 : AbelianScheme R} {ψ : R →+* k} (F : Fibre 𝒳 ψ) :
    ∃ e : F.B.Pt ≃* (specAlongRingHom ψ ⟶ 𝒳.X), ∀ y, (e y).left = F.pt y :=
  (MainClauses.AbelianCuspForms.base_hom _ _ ψ _ _ _ _ _ _ F.isBase F.isBase).1 k (RingHom.id k)

theorem comm {k : Type} [Field k] (B : AV k) (x y : B.Pt) : x * y = y * x := by
  have := isCommMonObj_of_isProper_of_geometricallyIntegral B.X
  exact mul_comm x y

end LSpecialAux

open LSpecialAux in
theorem special (ℓ : ℕ) [Fact ℓ.Prime] (_h : HomomorphismMatrix ℓ) : LSpecial ℓ := by
  intro g R O k k' _ _ _ _ _ _ _ _ _ 𝒳 φ h' ψ ψ' F F' S _ hg hℓ hψ hψ'
  subst hψ hψ'
  obtain ⟨e, he⟩ := points F
  obtain ⟨e', he'⟩ := points F'
  have hb := bijective (k := k) 𝒳.X φ _ rfl
  let E : F.B.Pt ≃* (specAlongRingHom φ ⟶ 𝒳.X) := e.trans (MulEquiv.ofBijective _ hb).symm
  have hE : ∀ y, F.pt y = sp (algebraMap O k) ≫ (E y).left := fun y => by
    rw [← he]
    exact (congrArg (fun z : specAlongRingHom _ ⟶ 𝒳.X => z.left) ((MulEquiv.ofBijective _ hb).apply_symm_apply (e y))).symm
  let r : F.B.Pt →* F'.B.Pt := e'.symm.toMonoidHom.comp ((pointsAlong 𝒳.X φ h' _ rfl).comp E.toMonoidHom)
  have hr : ∀ y, F'.pt (r y) = sp h' ≫ (E y).left := fun y => by
    rw [← he']
    exact congrArg (fun z : specAlongRingHom _ ⟶ 𝒳.X => z.left) (e'.apply_symm_apply (pointsAlong 𝒳.X φ h' _ rfl (E y)))
  have hk : (ℓ : k') ≠ 0 := by
    have := (hℓ.map h').ne_zero
    rwa [map_natCast] at this
  obtain ⟨S', hS⟩ := exists_coord (comm F.B) (comm F'.B) S r
    (fun m y hy h => E.map_eq_one_iff.1 (rigid 𝒳 φ h' (ℓ ^ m) (by rw [Nat.cast_pow]; exact hℓ.pow m) (E y)
      (by rw [← map_pow, hy, map_one]) (e'.symm.map_eq_one_iff.1 h)))
    (by rw [← two_mul]; exact MainClauses.AbelianCuspForms.count k' k' _ F'.B g ℓ hg hk)
  refine ⟨S', fun a => ⟨(E (cpt S a)).left, Over.w _, hE _, ?_⟩⟩
  rw [← hr]
  exact congrArg F'.pt (hS _)

end AbelianMotives.ClassicalResults₂.VersalFamily
