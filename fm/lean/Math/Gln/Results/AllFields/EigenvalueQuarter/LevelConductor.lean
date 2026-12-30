import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.EigenvalueQuarter.ArtinConductor
import Gln.Results.AllFields.AdelicFamilies.HeckeOperators
import Gln.Results.AllFields.EigenvalueQuarter.Main
import Gln.Results.AllFields.ArchimedeanWeights.MultiplicityOneStatement

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G Pl Ad blockScalarDiagonal finitePlaceEmbedding KO Unif q Sat)
open AutomorphicRepresentation (Rep InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion rt)
open FlathDecomposition (RealPlace realPlaceEmbedding₂)
open GeneralLinearForms.MainStatements₂ (HasLevel)
open GeneralLinearForms.MainStatements₂.Classical2 (two)
open GeneralLinearForms.Examples₂ (opU opV)
open Fam
open GeneralLinearForms.MainStatements₂ (CuspidalRep)
open Join Lev VectorsAux

theorem conductor (b : St_basic) (p : St_spectral) (v : St_vectors) (o : St_bounds) (e : St_weights) (y : St_types) (l : St_galois) (s : St_signs) (d : St_dihedral)
    (g : St_geometry) (c : St_cosets) (a : AdelisationStatement) (line : St_line) : Conductor := fun F _ _ r irr => by
  have t := s_operators b g c
  have B := b F 2 two_pos
  have S := p F 2 two_pos
  have V := v F 2 two_pos
  have A := l F 2 two_pos
  have C := c F
  have N := (GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers).2.free.newforms
  obtain ⟨π, u, x⟩ := A.back r irr
  obtain ⟨fin, -, fl, cj, un, -⟩ := A.every π r u x
  obtain ⟨X, h₁, h₂, T⟩ := (S.nine two_pos).1 π u
  have I := N.invariants F (CuspidalRep.mk 2 two_pos X h₁ h₂)
  have form {ψ} (m : ψ ∈ π.V) (z : ψ ≠ 0) := (((T ψ).1 m).resolve_left z).1
  obtain ⟨r₀, pol, fac⟩ := inflate (CuspidalRep.mk 2 two_pos X h₁ h₂) rfl fun τ => by
    obtain ⟨ψ, m, z⟩ := exists_ne u.1
    exact ((I.infinite τ _).1 ⟨ψ, form m z, (o F 2 two_pos π u).2.1.1 fl τ ψ m⟩).symm
  have x₀ : Belongs π r₀ := (A.almost π r₀ u).2 ((V.satake π u).1.mono fun w ⟨α, j⟩ => by
    obtain ⟨ψ, m, z, i⟩ := (sat_iff u.1).1 j
    obtain ⟨n, rfl⟩ := (I.satake w α).1 ⟨ψ, form m z, i⟩
    exact ⟨_, j, pol w n⟩)
  obtain ⟨M, hM⟩ := ((A.every π r₀ u x₀).2.2.2.1 r).1 x
  refine ⟨_, _, fac r M hM, fun k => ⟨fun 𝔫 χ f β h art w => ?_, fun j => ?_⟩⟩
  · obtain ⟨π', φ, η, x', -, m, z, au, ch, ce, ad, -⟩ := represent S V (g F k) C a t h
    obtain rfl := same A u ⟨x'.1, x'.2.1⟩ x (art.everywhere π' x')
    have P := N.place F (CuspidalRep.mk 2 two_pos X h₁ h₂) w
    have zero (𝔞) := (h.maass 𝔞).zero
    refine ⟨P.bound _ φ (form m z).1 (form m z).2.1 (ad.1 w), fun i => ?_⟩
    obtain ⟨good, bad⟩ := P.hecke φ (form m z) (level_mono i.ge (ad.1 w))
    by_cases n : w.asIdeal ∣ 𝔫
    · obtain ⟨ϖ, unif⟩ := exists_unif w
      have U := (bad ((multiplicity_pos_of_dvd n (.of_prime_left w.prime ch.2.1)).trans_eq i.symm)).2 ϖ unif 1 one_lt_two
      refine Op.hecke_of (g F k) ad zero fun τ s pos => ?_
      rw [← Op.read_U B ch.2.1 au.inv au.finite.level ad unif χ τ pos, h.level.2 w n, zero_mul, add_zero, ← level_eq ϖ (ad.1 w)]
      refine (congrFun U _).trans ?_
      simp [Multiset.esymm, Multiset.powersetCard_one]
    · have O := ((t F).2 𝔫 χ k η f φ ch au.inv au.finite.level ce ad zero).1 w
      have st := good (i.trans (multiplicity_eq_zero_of_not_dvd n))
      exact (O _ n).1.2 ((O 0 n).2 _ z st ▸ st)
  · obtain ⟨ψ, m, z, W⟩ := y F π u fl k fun w ψ m => by
      obtain ⟨c, i⟩ := (d F).2.1 w
      exact j w c i ▸ (s F π r w c u x i ψ m).1
    have ae := I.unramified.mono fun _ x => x.1
    obtain ⟨φ, ⟨m, W⟩, z, lev⟩ := ((N.global F (CuspidalRep.mk 2 two_pos X h₁ h₂)).least (π.V ⊓ weightSpace k) (fun w ψ m => ⟨((T ψ).1 m.1).imp_right And.left, fun x =>
      translate_mem B (U := π.V ⊓ weightSpace k) (fun ψ m y => ⟨(π.irr.2.1 ψ m.1).2.2 y, weight_stable B m.2 y⟩) w x ψ m⟩)
      ((Submodule.ne_bot_iff _).2 ⟨ψ, ⟨m, W⟩, z⟩) (Finsupp.ofSupportFinite (CuspidalRep.mk 2 two_pos X h₁ h₂).conductor ae)).2 fun _ => le_rfl
    obtain ⟨𝔫, ne, eq⟩ := exists_level _ ae
    have lev (w) : HasLevel w (multiplicity w.asIdeal 𝔫) φ := level_mono (eq w).le (lev w)
    obtain ⟨η, ue, au⟩ := S.member π u
    obtain ⟨au, ce, -⟩ := au φ m
    obtain ⟨χ, ch⟩ := C.character 𝔫 η φ ne ue ce z lev
    obtain ⟨μ, E⟩ := (o F 2 two_pos π u).1
    obtain rfl := (e F π u φ m z k μ W (E φ m)).1.1 fl
    obtain ⟨f, h, ad⟩ := C.descend 𝔫 χ k _ η φ ch au ce lev W (E φ m)
    obtain ⟨β, h, at'⟩ := eigenform S V C t u m z ch ce h ad
    have pol (w i) := (un w).2 _ (at'.2.2.1 w i)
    refine ⟨𝔫, χ, f, β, h, ⟨fin, irr, pol, fun r' => (belongs_iff V A ne at' r').symm.trans (cj r'),
      fun π' x' => (belongs_iff V A ne x' r).2 ((off_level ne).mono pol), j, fun w c i k0 => ?_⟩, eq, fun χ' f' β' h' art => ?_⟩
    · obtain ⟨ε, p, q⟩ := (s F π r w c u x i φ m).2 z (k0 ▸ W.1 w)
      exact ⟨ε, p, fun τ => ((t F).2 𝔫 χ k η f φ ch au.inv au.finite.level ce ad fun 𝔞 => (h.maass 𝔞).zero).2 w ε τ k0 q⟩
    · obtain ⟨π', φ', -, x', -, m', -, -, -, -, ad', W', -⟩ := represent S V (g F k) C a t h'
      obtain rfl := same A u ⟨x'.1, x'.2.1⟩ x (art.everywhere π' x')
      have above {ψ : G F 2 → ℂ} (j : ∀ w, HasLevel w (multiplicity w.asIdeal 𝔫) ψ) : GeneralLinearForms.MainStatements₂.Newforms2.Above (CuspidalRep.mk 2 two_pos X h₁ h₂) 0 ψ :=
        fun w => level_mono ((eq w).ge.trans (Nat.le_add_right _ _)) (j w)
      have dim := (((N.global F (CuspidalRep.mk 2 two_pos X h₁ h₂)).dimension φ (form m z) (above lev)).2 0).trans Finsupp.prod_zero_index
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨φ, Submodule.subset_span ⟨finite_translates φ (line F _ u k φ m φ m z W W), above lev⟩⟩
        fun n => z (congrArg Subtype.val n)).1 dim ⟨φ', Submodule.subset_span ⟨finite_translates φ (line F _ u k φ m φ' m' z W W'), above ad'.1⟩⟩
      obtain ⟨D, hD⟩ := exists_down (g F k) C
      refine ⟨c, ?_⟩
      rw [← hD 𝔫 f' φ' (fun 𝔞 => (h'.maass 𝔞).zero) ad', ← hD 𝔫 f φ (fun 𝔞 => (h.maass 𝔞).zero) ad, ← map_smul]
      exact congrArg D (congrArg Subtype.val hc).symm

end MainClauses.ArithmeticGeometry.Congruence
