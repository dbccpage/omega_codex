import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.PurityInvariance

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Loc.Jannsen

open Matrix TensorProduct PadicHodge

variable {p r : ℕ} [Fact p.Prime]

theorem nonempty_embedding (p : ℕ) [Fact p.Prime] : Nonempty (AlgebraicClosure ℚ →+* PadicAlgCl p) :=
  haveI : @Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) _ _ DivisionRing.toRatAlgebra := AlgebraicClosure.isAlgebraic ℚ
  ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := PadicAlgCl p)).toRingHom⟩

theorem σS_C (g : Γ p) (z : Bcris p) : σS g (Polynomial.C z) = Polynomial.C (σB g z) := Polynomial.eval₂_C _ _

theorem φS_C (z : Bcris p) : φS (Polynomial.C z) = Polynomial.C (φB z) := Polynomial.eval₂_C _ _

theorem NS_C_eq_zero (z : Bcris p) : BstMonodromy (Polynomial.C z) = 0 := neg_eq_zero.2 Polynomial.derivative_C

theorem isWeilDeligne_iff_of_crystalline_iso {H : Subgroup (Γ p)} {L L' : LRep p r} (τ : GL (Fin r) (Bcris p)) (frob : τ.val.map φB = τ.val)
    (comm : ∀ g ∈ H, (L g).val.map (· ⊗ₜ[ℤ_[p]] (1 : Bcris p)) * τ.val.map (fun z => (1 : Qp p) ⊗ₜ[ℤ_[p]] σB g z) =
      τ.val.map (fun z => (1 : Qp p) ⊗ₜ[ℤ_[p]] z) * (L' g).val.map (· ⊗ₜ[ℤ_[p]] (1 : Bcris p)))
    (hL : IsRepL H L) (hL' : IsRepL H L') (D : Γ p → Matrix (Fin r) (Fin r) (Qp p)) (N : Matrix (Fin r) (Fin r) (Qp p)) :
    IsWeilDeligneRepOf H L D N ↔ IsWeilDeligneRepOf H L' D N := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Qp p ⊗[ℤ_[p]] Bcris p →+* Qp p ⊗[ℤ_[p]] Bst p, ∀ c z, μ (c ⊗ₜ z) = c ⊗ₜ Polynomial.C z :=
    ⟨(Algebra.TensorProduct.map (AlgHom.id ℤ_[p] (Qp p)) (Polynomial.CAlgHom (R := ℤ_[p]) (A := Bcris p))).toRingHom, fun _ _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : GL (Fin r) (Qp p ⊗[ℤ_[p]] Bst p), ∀ a b, T.val a b = (1 : Qp p) ⊗ₜ Polynomial.C (τ.val a b) :=
    ⟨GeneralLinearGroup.map (μ.comp (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p) (B := Bcris p)).toRingHom) τ,
      fun a b => hμ 1 _⟩
  have tmul : ∀ (f : Bst p →ₐ[ℤ_[p]] Bst p) (z : Bst p), algClosureTensorMap f ((1 : Qp p) ⊗ₜ z) = (1 : Qp p) ⊗ₜ f z := fun _ _ => rfl
  refine isWeilDeligne_iff_of_period_matrix T (Matrix.ext fun a b => ?_) (Matrix.ext fun a b => ?_) (fun g hg => ?_) hL hL'
  · have entry : φB (τ.val a b) = τ.val a b := congrFun (congrFun frob a) b
    rw [Matrix.map_apply, hT, tmul, φS_C, entry]
  · rw [Matrix.map_apply, hT, LinearMap.baseChange_tmul, NS_C_eq_zero, tmul_zero, Matrix.zero_apply]
  · have const : ∀ P : Matrix (Fin r) (Fin r) (Qp p), P.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) =
        (P.map (· ⊗ₜ[ℤ_[p]] (1 : Bcris p))).map μ := fun P => Matrix.ext fun a b => by
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, hμ, Polynomial.C_1]
      rfl
    have left : T.val.map (algClosureTensorMap (σS g)) = (τ.val.map fun z => (1 : Qp p) ⊗ₜ[ℤ_[p]] σB g z).map μ := Matrix.ext fun a b => by
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, hT, tmul, σS_C, hμ]
    have right : T.val = (τ.val.map fun z => (1 : Qp p) ⊗ₜ[ℤ_[p]] z).map μ := Matrix.ext fun a b => by
      rw [Matrix.map_apply, Matrix.map_apply, hT, hμ]
    rw [act, left, right, const, const, ← Matrix.map_mul, ← Matrix.map_mul, comm g hg]

variable {k : CharactersWithLocalConditions.Fld} {ε : CharactersWithLocalConditions.Qb →+* PadicAlgCl p}

theorem mem_comap {g : Γ p} : g ∈ (CharactersWithLocalConditions.Gal k).comap (res ε) ↔ ∀ x ∈ k, g (ε x) = ε x := by
  refine (IntermediateField.mem_fixingSubgroup_iff k (res ε g)).trans (forall₂_congr fun x _ => ?_)
  rw [← res_spec, ε.injective.eq_iff]

theorem exists_localRep (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl p)) {g : Γ p} (mem : g ∈ (CharactersWithLocalConditions.Gal k).comap (res ε)) :
    ∃ σ : Gal(CharactersWithLocalConditions.Qb/k), (∀ x, ε (σ x) = g (ε x)) ∧ LocalGlobalCompatibility.localRep ρ ε g = ρ σ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(CharactersWithLocalConditions.Qb/k), σ.restrictScalars ℚ = res ε g := ⟨{ (res ε g).toRingEquiv with commutes' := mem }, rfl⟩
  refine ⟨σ, fun x => (congrArg ε (AlgEquiv.congr_fun hσ x)).trans (res_spec ε g x), ?_⟩
  rw [LocalGlobalCompatibility.localRep, ← hσ, (AlgEquiv.restrictScalars_injective ℚ).extend_apply]

end Loc.Jannsen

open Loc.Jannsen in
theorem jannsenOverPAdicFields_of (constancy : LocalConstancyAtP) (deRham : DeRhamOverPAdicFields) (pure : PureAlongEmbeddings) :
    JannsenOverPAdicFields := by
  intro p _ F _ X f d hf i
  refine ⟨(deRham p F X f d hf i).1, fun r ρ L coh hL => ?_⟩
  have dR := (deRham p F X f d hf i).2 r ρ L coh hL
  obtain ⟨ε⟩ := nonempty_embedding p
  obtain ⟨k, nf, X₀, f₀, ρ₀, τ, dense, h₀, coh₀, frob, comm⟩ := (constancy p F X f d hf i ε).2 r ρ coh
  have same : (CharactersWithLocalConditions.Gal k).comap (PadicHodge.res ε) = F.fixingSubgroup := Subgroup.ext fun g => mem_comap.trans (dense g).symm
  have pure₀ := pure k X₀ f₀ d h₀ p i r ρ₀ coh₀ ε
  rw [same] at pure₀
  refine pure₀.of_iff dR (isWeilDeligne_iff_of_crystalline_iso τ frob (fun g hg => ?_) dR.1 pure₀.1.1)
  obtain ⟨σ, hσ, value⟩ := exists_localRep (ε := ε) ρ₀ (same.ge hg)
  obtain ⟨g', rfl⟩ : ∃ g' : Gal(PadicAlgCl p/F), g'.restrictScalars ℚ_[p] = g := ⟨{ g.toRingEquiv with commutes' := hg }, rfl⟩
  rw [hL, value]
  exact comm g' σ hσ

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
