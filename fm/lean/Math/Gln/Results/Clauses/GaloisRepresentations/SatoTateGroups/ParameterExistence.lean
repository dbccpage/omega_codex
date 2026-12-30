import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.GeometricRepresentations
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.RealExponents
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField Filter Matrix
open GeneralLinearForms.MainStatements₂ (unitaryMatrixEigenvalues)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob satI)
open Lift (U)

namespace Exists

theorem schur {G : Type} [Group G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℂ} (h : WeilDeligneTheory.Irred ρ) (M : Matrix (Fin n) (Fin n) ℂ) (c : ∀ g, Commute M (ρ g)) : ∃ a : ℂ, M = a • 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (toLin' M)
  have mem (v) : v ∈ Module.End.eigenspace (toLin' M) a ↔ M *ᵥ v = a • v := Module.End.mem_eigenspace_iff.trans (by rw [toLin'_apply])
  have top := (h.2 _ fun g v hv => (mem _).2 (by rw [mulVec_mulVec, (c g).eq, ← mulVec_mulVec, (mem v).1 hv, mulVec_smul])).resolve_left
    (Module.End.hasEigenvalue_iff.1 ha)
  refine ⟨a, toLin'.injective (LinearMap.ext fun v => ?_)⟩
  rw [toLin'_apply, toLin'_apply, smul_mulVec, one_mulVec]
  exact (mem v).1 (top ▸ Submodule.mem_top)

open scoped Matrix.Norms.L2Operator in
theorem norm_eig {n : ℕ} (u : U n) {z : ℂ} (h : z ∈ unitaryMatrixEigenvalues u) : ‖z‖ = 1 :=
  spectrum.norm_eq_one_of_unitary u.2 (mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots h))

variable {D : Datum} {k : Fld} [NumberField k] {n ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : AdicGaloisHom k ℓ n}

theorem semisimplification (g : IsGeometric R) : ∃ R' : AdicGaloisHom k ℓ n, IsGeometric R' ∧ MainClauses.ArithmeticGeometry.IsSemisimple R' ∧ ∀ x, (R' x).val.charpoly = (R x).val.charpoly := by
  obtain ⟨P, lam, R', -, -, graded, ss⟩ := ReciprocityAllWeights.EtaleCohomologyOfVarieties.exists_graded g.1
  have im : PureGeometricRepresentations.IsImage R' R := ⟨ReciprocityAllWeights.EtaleCohomologyOfVarieties.grade lam lam ∘ₗ LinearMap.mulRight _ (P⁻¹).val ∘ₗ LinearMap.mulLeft _ P.val, graded⟩
  exact ⟨R', ⟨ss.1, g.2.subset fun 𝔭 ⟨𝔓, a, b, x, c, ne⟩ => ⟨𝔓, a, b, x, c, mt im.eq_one ne⟩,
    im.isDeRham ((FontaineMazurTheory.Checks.DeRhamExamples.geometric_iff _).2 ⟨g.1, g.2, g.3⟩)⟩, ss.2.2, ss.2.1⟩

theorem tied (S : Sums D k) {A B : Isob k} {ρ : Rep D k n} {c γ} (m : MainClauses.ArithmeticGeometry.Matches σ R A) (part : IsUnitaryPart (satI A) B) (par : IsParameter B ρ) (gal : IsGal c γ) :
    Tied σ R γ ρ := by
  filter_upwards [m, part.2, (S.satake n B ρ par).1] with v m e s z hz
  obtain ⟨𝔓, max, lies, acts⟩ := gal.frob v z hz
  have f := m.2 𝔓 max lies _ acts
  rw [inv_inv] at f
  rw [(S.satake n B ρ par).2 v z s hz, e, phases, f]

end Exists

theorem s_exists : St_exists := fun k _ n ℓ _ σ R D I g => by
  refine ⟨?_, fun A B ρ c γ => Exists.tied I.sums⟩
  have : IsAlgClosure k CharactersWithLocalConditions.Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  obtain ⟨i⟩ := SatoTateMaximalCompact.GeometricRepresentations₃.nonempty_algEquiv k CharactersWithLocalConditions.Qb
  have H := I.reciprocity.2 k i ℓ σ
  obtain ⟨R', g', ss, e⟩ := Exists.semisimplification g
  obtain ⟨A, alg, m⟩ := H.automorphic n R' g' ss
  obtain ⟨B, part, -, rank, -⟩ := I.algebraic A alg
  have p := (part B).2 rfl
  obtain ⟨b, hb⟩ := (I.par.bijection n).sums
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep (b ⟨B, p.1, rank.trans (H.rank n R' A m)⟩)
  exact ⟨A, B, ρ, alg, m.mono fun v h => ⟨h.1, fun 𝔓 x y s z => by rw [← e]; exact h.2 𝔓 x y s z⟩, p, (hb _ ρ).1 hρ.symm⟩

theorem s_form : St_form := fun k _ n ℓ _ σ R D c γ I gal g irr => by
  have H := I.reciprocity.2 k c ℓ σ
  have ss : MainClauses.ArithmeticGeometry.IsSemisimple R := fun W h => (irr.2 W h).elim (fun e => ⟨⊤, fun _ _ _ => trivial, e ▸ isCompl_bot_top⟩)
    fun e => ⟨⊥, fun _ v hv => by rw [(Submodule.mem_bot _).1 hv, mulVec_zero]; exact zero_mem _, e ▸ isCompl_top_bot⟩
  obtain ⟨A, -, m⟩ := H.automorphic n R g ss
  obtain ⟨⟨⟨d, π⟩, pos⟩, rfl⟩ := Multiset.card_eq_one.1 ((H.compatible n R A g ss m).2.1.1 irr)
  obtain rfl : n = d := (H.rank n R _ m).symm.trans (by simp [AutomorphicTensorProduct.rank])
  obtain ⟨π₀, x, u, rfl⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary (r := n) pos π
  obtain ⟨b, hb⟩ := (I.par.bijection n).cuspidal pos
  obtain ⟨τ, hτ⟩ := Quot.exists_rep (b ⟨π₀, u⟩).1
  have par := (hb _ τ).1 hτ.symm
  have i := (b ⟨π₀, u⟩).2 τ hτ.symm
  refine ⟨τ, ⟨pos, fun M h => Exists.schur i M fun z => h z trivial⟩, Exists.tied I.sums m ⟨par.unitary, ?_⟩ par gal⟩
  filter_upwards [(I.sums.satake n _ τ par).1, LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob {AutomorphicTensorProduct.cf (n := n) (π₀.twAbs x) pos}] with v s s'
  obtain ⟨z, hz⟩ := I.sums.frobenius v
  have e := (I.sums.satake n _ τ par).2 v z s hz
  have t := AutomorphicTensorProduct.sat_twAbs (n := n) (π := π₀) compatibilityPrerequisites_holds.inn pos (x : ℂ) (s _ (Multiset.mem_singleton_self _)) (s' _ (Multiset.mem_singleton_self _))
  rw [satI, Multiset.singleton_bind] at e
  rw [satI, satI, Multiset.singleton_bind, Multiset.singleton_bind]
  refine .trans ?_ (congrArg (Multiset.map _) t).symm
  rw [Multiset.map_map, Dict.cpow_neg_eq]
  refine (Multiset.map_id _).symm.trans (Multiset.map_congr rfl fun a ha => ?_)
  have q : 0 < RamanujanSelberg.q v ^ (-x) := Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) _
  have n1 := Exists.norm_eig (τ z) (e.symm ▸ ha)
  show a = _ * a / (‖_ * a‖ : ℝ)
  rw [norm_mul, n1, mul_one, Complex.norm_real, Real.norm_of_nonneg q.le, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 q.ne')]

end MainClauses.ArithmeticGeometry.Name
