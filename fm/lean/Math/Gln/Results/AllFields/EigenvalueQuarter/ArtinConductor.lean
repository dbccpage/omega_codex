import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.EigenvalueQuarter.LevelStatement
import Gln.Results.AllFields.AdelicFamilies.CentralIdeles
import Gln.Results.AllFields.ClassicalForms.CuspidalVectors
import Gln.Results.Clauses.AutomorphicForms.MaassForms.Inflation
import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilConjectures

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Lev
open RamanujanSelberg (G Pl Ad blockScalarDiagonal finitePlaceEmbedding KO Unif q Sat)
open AutomorphicRepresentation (Rep InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion rt)
open FlathDecomposition (RealPlace realPlaceEmbedding₂)
open GeneralLinearForms.MainStatements₂ (HasLevel)
open GeneralLinearForms.MainStatements₂.Classical2 (two)
open GeneralLinearForms.Examples₂ (opU opV)
open Fam
open GeneralLinearForms.MainStatements₂ (CuspidalRep GaloisRep GaloisGroup HasPolynomial monic Isobaric)
open GeneralLinearForms.MainStatements₂.Newforms2 (heckeAtLevel corner column pad)
open scoped Topology

variable {F : Type} [Field F] [NumberField F]

theorem corner_eq {A : Type} [CommRing A] (g : GL (Fin (2 - 1)) A) : (corner g : GL (Fin 2) A) = blockScalarDiagonal 1 (GeneralLinearGroup.det g) := by
  have e : pad 2 g.val = (blockScalarDiagonal 1 (GeneralLinearGroup.det g) : GL (Fin 2) A).val := by
    rw [diagonal_one_val, show (GeneralLinearGroup.det g).val = g.val (0 : Fin 1) (0 : Fin 1) from det_fin_one g.val]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [corner, dite_eq_left (e ▸ Units.isUnit _)]
  exact Units.ext e

theorem orbit_eq {Γ : Type} [Group Γ] (comm : ∀ x y : Γ, x * y = y * x) (H : Subgroup Γ) (x : Γ) : MulAction.orbit H (x : Γ ⧸ H) = {(x : Γ ⧸ H)} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, by
    rintro _ ⟨κ, rfl⟩
    show ((κ.1 * x : Γ) : Γ ⧸ H) = _
    rw [comm, QuotientGroup.mk_mul_of_mem _ κ.2]⟩
theorem continuous_of_near {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group H] [TopologicalSpace H] (f : Γ →* H) (h : ∀ᶠ g in 𝓝 1, f g = 1) :
    Continuous f := continuous_iff_continuousAt.2 fun x => (continuousAt_const (y := f x)).congr (by
  filter_upwards [((continuous_const_mul x⁻¹).tendsto' x 1 (inv_mul_cancel x)).eventually h] with y e
  rwa [map_mul, map_inv, inv_mul_eq_one] at e)

theorem level_eq {v : Pl F} (ϖ : (v.adicCompletion F)ˣ) {l : ℕ} {φ : G F 2 → ℂ} (h : HasLevel v l φ) (g) : heckeAtLevel v ϖ 1 φ g = opU v ϖ φ g := by
  have comm (x y : GL (Fin (2 - 1)) (v.adicCompletion F)) : x * y = y * x := Units.ext (Matrix.ext fun i j => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (Fin.sum_univ_one fun a => x.val (0 : Fin 1) a * y.val a (0 : Fin 1)).trans ((mul_comm (x.val (0 : Fin 1) (0 : Fin 1)) _).trans (Fin.sum_univ_one fun a => y.val (0 : Fin 1) a * x.val a (0 : Fin 1)).symm))
  obtain ⟨⟨_, κ, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (KO v (2 - 1)) (blockScalarDiagonal 1 ϖ)
  have d : GeneralLinearGroup.det (blockScalarDiagonal 1 ϖ * GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype κ) =
      ϖ * Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom (GeneralLinearGroup.det κ) := by
    rw [map_mul]
    exact congrArg₂ (· * ·) (Units.ext (det_fin_one _)) (Units.ext (RingHom.map_det _ κ.val).symm)
  rw [GeneralLinearForms.Examples₂.RankTwoSatakeParameters.heckeOperatorU_eq_finsum, ← finsum_comp_equiv (Equiv.funUnique (Fin 1) _), heckeAtLevel]
  refine finsum_congr fun c => ?_
  rw [orbit_eq comm, finsum_mem_singleton, e, corner_eq, d, diagonalUnit_mul₇, ← mul_assoc, map_mul, ← mul_assoc, h _ ⟨_, generalLinearGroup_map_diagonalUnit _ 1 _⟩, GeneralLinearForms.Examples₂.RankTwoSatakeParameters.dia_one_eq_diagonalGL]
  · exact congrArg (fun x => φ (g * finitePlaceEmbedding v (x * _))) (GeneralLinearForms.Examples₂.RankTwoSatakeParameters.uni_eq _)
  · refine (row_iff (fun x => ‖x‖ ≤ (q v)⁻¹ ^ l) _).2 ?_
    have : 0 ≤ (q v)⁻¹ ^ l := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) l
    rw [diagonal_one_val]
    simpa using this

theorem exists_level (c : Pl F → ℕ) (h : ∀ᶠ v in cofinite, c v = 0) : ∃ 𝔫 : Ideal (𝓞 F), 𝔫 ≠ ⊥ ∧ ∀ v, c v = multiplicity v.asIdeal 𝔫 := by
  let 𝔠 : Ideals F := Units.mk0 (∏ᶠ v : Pl F, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (c v : ℤ))
    (finprod_ne_zero fun v => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot))
  have e (v) : ct v 𝔠 = c v := FractionalIdeal.count_finprod F v _ (h.mono fun v e => congrArg Nat.cast e)
  have i : Integral 𝔠 := fun v => (e v).symm ▸ Nat.cast_nonneg _
  exact ⟨num 𝔠, FractionalIdeal.coeIdeal_ne_zero.1 (i.val ▸ 𝔠.ne_zero), fun v => Nat.cast_injective ((e v).symm.trans (idealCount_eq_multiplicity i.val v))⟩

theorem finite_translates {n : ℕ} (φ : G F n → ℂ) : Submodule.span ℂ (Set.range fun y => rt (finiteAdelicInclusion y) φ) ≤ GeneralLinearForms.MainStatements₂.Newforms2.finiteTranslates φ :=
  Submodule.span_mono fun _ ⟨y, e⟩ => ⟨⟨finiteAdelicInclusion y, Units.ext (add_eq_left.2 (Matrix.ext fun a c =>
    Prod.ext ((Eigen.Level.map_eq_one Eigen.Level.infiniteComponent _).1 (prI_jAf y) a c) rfl))⟩, e⟩

theorem same (A : Galois F 2) {π π' : Rep F 2} {r} (u : AuxiliaryRepCondition π) (u' : AuxiliaryRepCondition π') (x : Belongs π r) (x' : Belongs π' r) : π' = π :=
  VectorsAux.rep_ext u'.1 u.1 (Model.inputs.checks.2.2.1 F 2 π' π u'.1 u.1 ((((A.almost π r u).1 x).and ((A.almost π' r u').1 x')).mono fun v ⟨⟨a, s, p⟩, a', s', p'⟩ => by
    obtain ⟨𝔓, σ, max, lies, frob⟩ := Etale.exists_frobenius (AlgebraicClosure F) v
    have z := congrArg Polynomial.roots (((p 𝔓 max.isPrime lies σ).2 frob).symm.trans ((p' 𝔓 max.isPrime lies σ).2 frob))
    rw [monic, monic, Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at z
    exact ⟨a, z ▸ s', s⟩))

theorem inflate (ξ : CuspidalRep F) (rank : ξ.n = 2) (zero : ∀ τ, ξ.exponents τ = Multiset.replicate ξ.n 0) : ∃ r : GaloisRep F ℂ 2,
    (∀ v, ξ.conductor v = 0 → HasPolynomial r v (monic (ξ.roots v))) ∧ ∀ (r' : GaloisRep F ℂ 2) A, (∀ σ, r' σ = A * r σ * A⁻¹) → HasFactors r' ξ.conductor ξ.roots := by
  have L := ((GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2.fields F).least
  obtain ⟨ρ, gal, gives⟩ := L.toArtin ξ zero
  have art := L.conductor ρ _ gal gives
  have ec : Isobaric.conductor {ξ} = ξ.conductor := funext fun v => by simp [Isobaric.conductor]
  have er : Isobaric.roots {ξ} = ξ.roots := funext fun v => by simp [Isobaric.roots]
  have two : ρ.d = 2 := gives.rank.symm.trans (by simpa [Isobaric.rank] using rank)
  have un (Q : Pl ρ.N) (z : ξ.conductor (Q.under (𝓞 F)) = 0) (s) : ((∀ x : 𝓞 ρ.N, s • x - x ∈ Q.asIdeal) → ρ.ρ s = 1) ∧
      ((∀ x : 𝓞 ρ.N, s • x - x ^ (Q.under (𝓞 F)).asIdeal.absNorm ∈ Q.asIdeal) → (ρ.ρ s).val.charpoly = monic (ξ.roots (Q.under (𝓞 F)))) := by
    obtain ⟨a, c⟩ := (gives.unramified Q _).1 ⟨(congrFun ec _).trans z, congrFun er _⟩
    refine ⟨fun m => a s (by simpa [GeneralLinearForms.MainStatements₂.Artin.frobenius] using m), fun m => ?_⟩
    rw [← c s (by simpa [GeneralLinearForms.MainStatements₂.Artin.frobenius] using m)]
    exact (IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _)
  rw [ec, er] at art
  clear gal gives
  obtain @⟨E, _, _, _, _, d, R⟩ := ρ
  obtain rfl : d = 2 := two
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  let ι : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  obtain ⟨res, -, c, near⟩ := MaassFormsAdelic.Inflation.exists_res ι.toRingHom ι.comp_algebraMap.symm
  let S : Gal(E/F) →* GL (Fin 2) ℂ := Unitary.toUnits.comp R
  refine ⟨⟨S.comp res, continuous_of_near _ (near.mono fun g e => (congrArg S e).trans S.map_one)⟩, fun v z 𝔓 pr lies σ => ?_,
    fun r' A h => ⟨E, _, ‹_›, _, ‹_›, ι, S, A, fun σ s e => (h σ).trans ?_, art⟩⟩
  · let j := RingOfIntegers.mapRingHom ι.toRingHom
    have i (x : 𝓞 E) : j (res σ • x) = σ • j x := Subtype.ext (c σ x.1)
    have t : j.comp (algebraMap (𝓞 F) (𝓞 E)) = algebraMap (𝓞 F) _ := RingHom.ext fun x => Subtype.ext (ι.commutes x.1)
    have w : (𝔓.comap j).under (𝓞 F) = v.asIdeal := by rw [Ideal.under, Ideal.comap_comap, t]; exact lies.over.symm
    obtain ⟨Q, hQ⟩ : ∃ Q : Pl E, Q.asIdeal = 𝔓.comap j := ⟨⟨_, Ideal.comap_isPrime j 𝔓, fun n => v.ne_bot (by rw [← w, n, Ideal.under_bot])⟩, rfl⟩
    obtain rfl : Q.under (𝓞 F) = v := HeightOneSpectrum.ext ((congrArg (Ideal.under (𝓞 F)) hQ).trans w)
    refine ⟨fun e => (congrArg Unitary.toUnits ((un Q z (res σ)).1 fun x => hQ.ge ?_)).trans (map_one _), fun e => (un Q z (res σ)).2 fun x => hQ.ge ?_⟩
    · show j _ ∈ 𝔓
      rw [map_sub, i]
      exact e _
    · show j _ ∈ 𝔓
      rw [map_sub, map_pow, i]
      exact e _
  · exact congrArg (fun x => A * S x * A⁻¹) (AlgEquiv.ext fun x => ι.injective ((c σ x).trans (e x).symm))

end MainClauses.ArithmeticGeometry.Congruence.Lev
