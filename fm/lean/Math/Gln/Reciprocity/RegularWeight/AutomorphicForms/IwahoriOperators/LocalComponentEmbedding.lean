import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.BaseLevelMatrices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.SemilinearIntertwiners
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LocalFactor
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.GoodPlaces
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.SphericalEigenvalues
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.LevelAwayFromPlace
def awayLev {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (Q : Finset (TameTaylorWilesSystems.Pl K))
    (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)) (w : TameTaylorWilesSystems.Pl K) : Subgroup 𝒢.Γ :=
  𝒢.D.levelAtPlaces Q J ⊓ (𝒢.D.p w).ker
namespace T
def Emb : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (wt : (K →+* ℂ) → Fin a → ℤ) (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) (x₀ : 𝒟.X)
  (Q : Finset (TameTaylorWilesSystems.Pl K)) (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)) (w : TameTaylorWilesSystems.Pl K)
  (τ' : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (Ql l)),
  (∀ g ∈ 𝒢.U, τ' g = 𝒢.τ 𝒟.ξ g) → 𝒟.gd x₀ → TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) → w ∈ Q →
  J w = TameTaylorWilesSystems.IwahoriSubgroup₃ w a → (l : 𝓞 K) ∉ w.asIdeal →
  (∀ w' ∈ Q, TameTaylorWilesSystems.Iso ((𝒟.π x₀).loc w').π (J w') (fun _ => ι 1) ≠ ⊥) →
  (∀ w', TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w' → (∀ w'' ∈ Q, TameTaylorWilesSystems.Apart (PolarisedDeformation.kp K) w' w'') → ((𝒟.π x₀).loc w').Sph) →
  ∃ ψ : ((𝒟.π x₀).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l),
    Function.Injective ψ ∧ (∀ y, ψ y ∈ 𝒟.V x₀ ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (awayLev 𝒢 Q J w) τ') ∧
    ∀ h y, ψ (((𝒟.π x₀).loc w).π h y) = 𝒢.D.act 𝒟.ξ w h (ψ y)
def Dec : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (wt : (K →+* ℂ) → Fin a → ℤ) (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt)
  (Q : Finset (TameTaylorWilesSystems.Pl K)) (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)) (w : TameTaylorWilesSystems.Pl K)
  (τ' : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (Ql l)),
  (∀ g ∈ 𝒢.U, τ' g = 𝒢.τ 𝒟.ξ g) → TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) → w ∈ Q →
  J w = TameTaylorWilesSystems.IwahoriSubgroup₃ w a → (l : 𝓞 K) ∉ w.asIdeal →
  ∀ f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (awayLev 𝒢 Q J w) τ', (∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w a, 𝒢.D.act 𝒟.ξ w h f = f) →
    f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) τ'
def IwahoriHeckeEquivariance : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (wt : (K →+* ℂ) → Fin a → ℤ) (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) (x₀ : 𝒟.X)
  (Q : Finset (TameTaylorWilesSystems.Pl K)) (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)) (w : TameTaylorWilesSystems.Pl K)
  (τ' : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (Ql l))
  (ψ : ((𝒟.π x₀).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l)) (t : TameTaylorWilesSystems.Gv w a),
  (∀ g ∈ 𝒢.U, τ' g = 𝒢.τ 𝒟.ξ g) → TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) → w ∈ Q →
  J w = TameTaylorWilesSystems.IwahoriSubgroup₃ w a → (l : 𝓞 K) ∉ w.asIdeal →
  (∀ y, ψ y ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (awayLev 𝒢 Q J w) τ') →
  (∀ h y, ψ (((𝒟.π x₀).loc w).π h y) = 𝒢.D.act 𝒟.ξ w h (ψ y)) →
  ∀ y ∈ TameTaylorWilesSystems.Iso ((𝒟.π x₀).loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w a) 1,
    TameTaylorWilesSystems.hk (𝒢.D.levelAtPlaces Q J) (𝒢.D.levelAtPlaces Q J) τ' (𝒢.D.i w t) (ψ y) =
      ψ (TameTaylorWilesSystems.hkR ((𝒟.π x₀).loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w a) (TameTaylorWilesSystems.IwahoriSubgroup₃ w a) 1 t y)
def AwayLevelSubspaceNonzeroStable : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (wt : (K →+* ℂ) → Fin a → ℤ) (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) (x₀ : 𝒟.X)
  (Q : Finset (TameTaylorWilesSystems.Pl K)) (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)) (w : TameTaylorWilesSystems.Pl K)
  (τ' : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (Ql l)),
  (∀ g ∈ 𝒢.U, τ' g = 𝒢.τ 𝒟.ξ g) → 𝒟.gd x₀ → TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) → w ∈ Q →
  J w = TameTaylorWilesSystems.IwahoriSubgroup₃ w a → (l : 𝓞 K) ∉ w.asIdeal →
  (∀ w' ∈ Q, TameTaylorWilesSystems.Iso ((𝒟.π x₀).loc w').π (J w') (fun _ => ι 1) ≠ ⊥) →
  (∀ w', TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w' → (∀ w'' ∈ Q, TameTaylorWilesSystems.Apart (PolarisedDeformation.kp K) w' w'') → ((𝒟.π x₀).loc w').Sph) →
  𝒟.V x₀ ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (awayLev 𝒢 Q J w) τ' ≠ ⊥ ∧
    ∀ h, ∀ f ∈ 𝒟.V x₀ ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (awayLev 𝒢 Q J w) τ',
      𝒢.D.act 𝒟.ξ w h f ∈ 𝒟.V x₀ ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (awayLev 𝒢 Q J w) τ'
def StableSubspaceContainsEmbedding : Prop := ∀ (F : Type) [Field F] (σ : ℂ ≃+* F) (H : Type) [Group H] (Y : Type) [AddCommGroup Y]
  [Module ℂ Y] (ρ : Representation ℂ H Y) (M : Type) [AddCommGroup M] [Module F M] (A : H → Module.End F M)
  (V S : Submodule F M), SymplecticTransfer.Irred ρ → S ≤ V → S ≠ ⊥ → (∀ h, ∀ f ∈ S, A h f ∈ S) →
  V ≤ Submodule.span F {f | ∃ φ : Y →ₛₗ[σ.toRingHom] M, (∀ y, φ y ∈ V) ∧
    (∀ h y, φ (ρ h y) = A h (φ y)) ∧ ∃ y, f = φ y} →
  ∃ ψ : Y →ₛₗ[σ.toRingHom] M, Function.Injective ψ ∧ (∀ y, ψ y ∈ S) ∧ ∀ h y, ψ (ρ h y) = A h (ψ y)
end T
end FramedDeformation.LevelAwayFromPlace
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriSeedAssembly
theorem iwahoriJointEigenformExists_of_embedding (hE : FramedDeformation.LevelAwayFromPlace.T.Emb) (hD : FramedDeformation.LevelAwayFromPlace.T.Dec) (hH : FramedDeformation.LevelAwayFromPlace.T.IwahoriHeckeEquivariance) :
    FramedDeformation.IwahoriPlaceInputs.T.IwahoriJointEigenformExists := by
  intro l a _ K _ ι wt 𝒢 𝒟 x₀ Q J w ϖ u τ' hτ hgd hadm hwQ hJw hl hu hiso hsph heig
  obtain ⟨y, hy, hy0, hyu⟩ := heig
  obtain ⟨ψ, hinj, hmem, heq⟩ := hE l a K ι wt 𝒢 𝒟 x₀ Q J w τ' hτ hgd hadm hwQ hJw hl hiso hsph
  have hfix : ∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w a, ((𝒟.π x₀).loc w).π h y = y := by
    intro h hh
    have h1 := (Submodule.mem_iInf _).1 hy h
    have h2 := (Submodule.mem_iInf _).1 h1 hh
    rw [LinearMap.mem_ker] at h2
    simpa [sub_eq_zero] using h2
  refine ⟨ψ y, ⟨(hmem y).1, hD l a K ι wt 𝒢 𝒟 Q J w τ' hτ hadm hwQ hJw hl (ψ y) (hmem y).2 ?_⟩, ?_, ?_⟩
  · intro h hh
    rw [← heq, hfix h hh]
  · intro h
    exact hy0 (hinj (by rw [h, map_zero]))
  · intro j hj
    rw [hH l a K ι wt 𝒢 𝒟 x₀ Q J w τ' ψ (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a j)) hτ hadm hwQ hJw hl
      (fun y => (hmem y).2) heq y hy, (hyu j hj).2, LinearMap.map_smulₛₗ]
    simp
end FramedDeformation.IwahoriSeedAssembly
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.LocalEmbeddingAssembly
theorem emb_asm (hA : FramedDeformation.LevelAwayFromPlace.T.AwayLevelSubspaceNonzeroStable) (hB : FramedDeformation.LevelAwayFromPlace.T.StableSubspaceContainsEmbedding) : FramedDeformation.LevelAwayFromPlace.T.Emb := by
  intro l a _ K _ ι wt 𝒢 𝒟 x₀ Q J w τ' hτ hgd hadm hwQ hJw hl hiso hsph
  obtain ⟨hne, hst⟩ := hA l a K ι wt 𝒢 𝒟 x₀ Q J w τ' hτ hgd hadm hwQ hJw hl hiso hsph
  have hG : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w := (hadm.1 w hwQ).1
  have hirr := (LocalCoefficients.locF_holds K a (𝒟.π x₀) w).1.1.2
  exact hB (Ql l) ι.symm (TameTaylorWilesSystems.Gv w a) _ _ _ (fun h => 𝒢.D.act 𝒟.ξ w h) (𝒟.V x₀) _ hirr inf_le_left hne hst
    (𝒟.loc x₀ w hgd hG)
end FramedDeformation.LocalEmbeddingAssembly
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.FormSubspaceEmbedding
theorem forms_antitone_level {Γ : Type} [Group Γ] {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Δ U₁ U₂ : Subgroup Γ) (τ₁ τ₂ : Γ → Matrix ι ι A) (hU : U₁ ≤ U₂) (hτ : ∀ u ∈ U₁, τ₁ u = τ₂ u) :
    TameTaylorWilesSystems.AlgebraicForms₃ Δ U₂ τ₂ ≤ TameTaylorWilesSystems.AlgebraicForms₃ Δ U₁ τ₁ := by
  intro f hf
  refine ⟨hf.1, fun u hu x => ?_⟩
  rw [hτ u hu]
  exact hf.2 u (hU hu) x

theorem awayLevelSubspaceNonzeroStable_holds : FramedDeformation.LevelAwayFromPlace.T.AwayLevelSubspaceNonzeroStable := by
  intro l a _ K _ ι wt 𝒢 𝒟 x₀ Q J w τ' hτ hgd hadm hwQ hJw hl hiso hsph
  have hG : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w := (hadm.1 w hwQ).1
  have hsub : FramedDeformation.LevelAwayFromPlace.awayLev 𝒢 Q J w ≤ 𝒢.D.levelAtPlaces Q J := inf_le_left
  have hlevU : 𝒢.D.levelAtPlaces Q J ≤ 𝒢.U := inf_le_left
  refine ⟨?_, ?_⟩
  · have h0 := 𝒟.glob x₀ Q J (fun _ _ => (1 : Ql l)) hgd hadm hiso hsph
    intro hb
    apply h0
    rw [eq_bot_iff] at hb ⊢
    refine le_trans (inf_le_inf_left _ ?_) hb
    refine forms_antitone_level _ _ _ _ _ (le_trans hsub le_rfl) ?_
    intro u hu
    simp [hτ u (hlevU (hsub hu))]
  · intro h f hf
    have hξ : 𝒟.ξ (𝒢.D.i w h) = 1 := 𝒟.ξ1 w hG hl h
    have hact : 𝒢.D.act 𝒟.ξ w h f = fun x => f (x * 𝒢.D.i w h) := by
      funext x
      simp [TameTaylorWilesSystems.Fac.act, TameTaylorWilesSystems.sh, hξ]
    refine ⟨𝒟.stab x₀ w hG h f hf.1, ?_⟩
    rw [hact]
    refine ⟨fun δ hδ x => ?_, fun u hu x => ?_⟩
    · simpa [mul_assoc] using hf.2.1 δ hδ (x * 𝒢.D.i w h)
    · have hp : 𝒢.D.p w u = 1 := hu.2
      have hc := 𝒢.D.cm w hG u h hp
      have : x * u * 𝒢.D.i w h = x * 𝒢.D.i w h * u := by
        rw [mul_assoc, hc.eq, mul_assoc]
      simp only
      rw [this]
      exact hf.2.2 u hu (x * 𝒢.D.i w h)
end FramedDeformation.FormSubspaceEmbedding
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.LevelDecomposition
theorem dec_holds : FramedDeformation.LevelAwayFromPlace.T.Dec := by
  intro l a _ K _ ι wt 𝒢 𝒟 Q J w τ' hτ hadm hwQ hJw hl f hf hinv
  have hG : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w := (hadm.1 w hwQ).1
  have hfix : ∀ h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w a, ∀ y, f (y * 𝒢.D.i w h) = f y := by
    intro h hh y
    have e := congrFun (hinv h hh) y
    have hξ : 𝒟.ξ (𝒢.D.i w h) = 1 := 𝒟.ξ1 w hG hl h
    simpa [TameTaylorWilesSystems.Fac.act, TameTaylorWilesSystems.sh, hξ] using e
  refine ⟨hf.1, fun u hu x => ?_⟩
  have hu' : u ∈ 𝒢.U ⊓ ⨅ w ∈ Q, (J w).comap (𝒢.D.p w) := hu
  rw [Subgroup.mem_inf] at hu'
  have huU : u ∈ 𝒢.U := hu'.1
  have huQ : ∀ w' ∈ Q, 𝒢.D.p w' u ∈ J w' := by
    intro w' hw'
    have := hu'.2
    rw [Subgroup.mem_iInf] at this
    have := this w'
    rw [Subgroup.mem_iInf] at this
    exact Subgroup.mem_comap.1 (this hw')
  set h := 𝒢.D.p w u with hh
  have hIw : h ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w a := hJw ▸ huQ w hwQ
  have hKx : h ∈ TameTaylorWilesSystems.Kx w a := (hadm.1 w hwQ).2.1 (hJw ▸ hIw)
  set g := u * (𝒢.D.i w h)⁻¹ with hg
  have hpg : 𝒢.D.p w g = 1 := by
    rw [hg, map_mul, map_inv, 𝒢.D.pi w hG, ← hh, mul_inv_cancel]
  have hgU : g ∈ 𝒢.U := 𝒢.U.mul_mem huU (𝒢.U.inv_mem (𝒢.D.iU w hG h hKx))
  have hgL : g ∈ 𝒢.D.levelAtPlaces Q J := by
    show g ∈ 𝒢.U ⊓ ⨅ w ∈ Q, (J w).comap (𝒢.D.p w)
    rw [Subgroup.mem_inf]
    refine ⟨hgU, ?_⟩
    rw [Subgroup.mem_iInf]
    intro w'
    rw [Subgroup.mem_iInf]
    intro hw'
    rw [Subgroup.mem_comap]
    by_cases e : w' = w
    · subst e
      rw [hpg]
      exact (J w').one_mem
    · have hG' : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w' := (hadm.1 w' hw').1
      have hap := hadm.2 w hwQ w' hw' (Ne.symm e)
      have h1 : 𝒢.D.p w' (𝒢.D.i w h) = 1 := 𝒢.D.po w w' hG hG' hap h
      rw [hg, map_mul, map_inv, h1, inv_one, mul_one]
      exact huQ w' hw'
  have hgA : g ∈ FramedDeformation.LevelAwayFromPlace.awayLev 𝒢 Q J w := ⟨hgL, hpg⟩
  have hug : u = g * 𝒢.D.i w h := by rw [hg, inv_mul_cancel_right]
  have hτu : τ' u = τ' g := by
    rw [hτ u huU, hτ g hgU, hug]
    simp only [TameTaylorWilesSystems.DefiniteUnitaryGroupDatum.τ]
    rw [𝒢.inv w hG g h, map_mul, 𝒟.ξ1 w hG hl h, mul_one]
  rw [hτu, hug, ← mul_assoc, hfix h hIw]
  exact hf.2 g hgA x
end FramedDeformation.LevelDecomposition
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.LevelDecompositionMembership
variable {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} (D : TameTaylorWilesSystems.Fac F L T a Γ U) (Q : Finset (TameTaylorWilesSystems.Pl L))
  (J : ∀ w : TameTaylorWilesSystems.Pl L, Subgroup (TameTaylorWilesSystems.Gv w a)) (w : TameTaylorWilesSystems.Pl L)

theorem mem_level_iff_local {g : Γ} : g ∈ D.levelAtPlaces Q J ↔ g ∈ U ∧ ∀ w' ∈ Q, D.p w' g ∈ J w' := by
  simp [TameTaylorWilesSystems.Fac.levelAtPlaces, Subgroup.mem_inf, Subgroup.mem_iInf]

theorem mem_cap {G : Type} [Group G] (U V : Subgroup G) (g : G) (x : U) :
    x ∈ TameTaylorWilesSystems.cap U V g ↔ g⁻¹ * (x : G) * g ∈ V := by
  simp only [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨v, hv, e⟩
    rw [← e]; simpa [mul_assoc] using hv
  · intro h
    exact ⟨_, h, by group⟩

variable {Q J w}
structure Hyp (D : TameTaylorWilesSystems.Fac F L T a Γ U) (Q : Finset (TameTaylorWilesSystems.Pl L))
    (J : ∀ w : TameTaylorWilesSystems.Pl L, Subgroup (TameTaylorWilesSystems.Gv w a)) (w : TameTaylorWilesSystems.Pl L) : Prop where
  gd : TameTaylorWilesSystems.Gd F T w
  hw : w ∈ Q
  kx : J w ≤ TameTaylorWilesSystems.Kx w a
  ap : ∀ w' ∈ Q, w' ≠ w → TameTaylorWilesSystems.Gd F T w' ∧ TameTaylorWilesSystems.Apart F w w'

theorem i_mem (H : Hyp D Q J w) {k : TameTaylorWilesSystems.Gv w a} (hk : k ∈ J w) : D.i w k ∈ D.levelAtPlaces Q J := by
  rw [mem_level_iff_local]
  refine ⟨D.iU w H.gd k (H.kx hk), fun w' hw' => ?_⟩
  by_cases h : w' = w
  · subst h; rw [D.pi w' H.gd]; exact hk
  · rw [D.po w w' H.gd (H.ap w' hw' h).1 (H.ap w' hw' h).2]; exact one_mem _

theorem p_mem {u : Γ} (hu : u ∈ D.levelAtPlaces Q J) (hw : w ∈ Q) : D.p w u ∈ J w :=
  ((mem_level_iff_local D Q J).1 hu).2 w hw

theorem dec_mem (H : Hyp D Q J w) {u : Γ} (hu : u ∈ D.levelAtPlaces Q J) :
    u * (D.i w (D.p w u))⁻¹ ∈ D.levelAtPlaces Q J ∧ D.p w (u * (D.i w (D.p w u))⁻¹) = 1 := by
  refine ⟨mul_mem hu (inv_mem (i_mem D H (p_mem D hu H.hw))), ?_⟩
  rw [map_mul, map_inv, D.pi w H.gd, mul_inv_cancel]

theorem conj_mem (H : Hyp D Q J w) (t : TameTaylorWilesSystems.Gv w a) {v : Γ} (hv : v ∈ D.levelAtPlaces Q J)
    (ht : t⁻¹ * D.p w v * t ∈ J w) : (D.i w t)⁻¹ * v * D.i w t ∈ D.levelAtPlaces Q J := by
  obtain ⟨h1, h2⟩ := dec_mem D H hv
  have hc : Commute (v * (D.i w (D.p w v))⁻¹) (D.i w t) := D.cm w H.gd _ _ h2
  have e : (D.i w t)⁻¹ * v * D.i w t =
      v * (D.i w (D.p w v))⁻¹ * D.i w (t⁻¹ * D.p w v * t) := by
    rw [map_mul, map_mul, map_inv]
    calc (D.i w t)⁻¹ * v * D.i w t
        = (D.i w t)⁻¹ * (v * (D.i w (D.p w v))⁻¹) * (D.i w (D.p w v) * D.i w t) := by
          simp only [mul_assoc, inv_mul_cancel_left]
      _ = v * (D.i w (D.p w v))⁻¹ * (D.i w t)⁻¹ * (D.i w (D.p w v) * D.i w t) := by
          rw [(hc.inv_right).eq.symm]
      _ = _ := by simp only [mul_assoc]
  rw [e]
  exact mul_mem h1 (i_mem D H ht)

end FramedDeformation.LevelDecompositionMembership
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.CosetQuotientEquivalence
open FramedDeformation.LevelDecompositionMembership
variable {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} (D : TameTaylorWilesSystems.Fac F L T a Γ U) {Q : Finset (TameTaylorWilesSystems.Pl L)}
  {J : ∀ w : TameTaylorWilesSystems.Pl L, Subgroup (TameTaylorWilesSystems.Gv w a)} {w : TameTaylorWilesSystems.Pl L} {I : Subgroup (TameTaylorWilesSystems.Gv w a)}

def phi (hJ : J w = I) (hw : w ∈ Q) (u : D.levelAtPlaces Q J) : I :=
  ⟨D.p w u, hJ ▸ p_mem D u.2 hw⟩

theorem phi_rel (H : Hyp D Q J w) (hJ : J w = I) (t : TameTaylorWilesSystems.Gv w a) (u1 u2 : D.levelAtPlaces Q J)
    (h : u1⁻¹ * u2 ∈ TameTaylorWilesSystems.cap (D.levelAtPlaces Q J) (D.levelAtPlaces Q J) (D.i w t)) :
    (phi D hJ H.hw u1)⁻¹ * phi D hJ H.hw u2 ∈ TameTaylorWilesSystems.cap I I t := by
  rw [mem_cap] at h ⊢
  have := p_mem D h H.hw
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, D.pi w H.gd] at this
  rw [hJ] at this
  simpa [phi] using this

def iwahoriCosetMap₂ (H : Hyp D Q J w) (hJ : J w = I) (t : TameTaylorWilesSystems.Gv w a) :
    D.levelAtPlaces Q J ⧸ TameTaylorWilesSystems.cap (D.levelAtPlaces Q J) (D.levelAtPlaces Q J) (D.i w t) → I ⧸ TameTaylorWilesSystems.cap I I t :=
  Quotient.map' (phi D hJ H.hw) fun u1 u2 h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢; exact phi_rel D H hJ t u1 u2 h

theorem iwahoriCosetMap_mk₂ (H : Hyp D Q J w) (hJ : J w = I) (t : TameTaylorWilesSystems.Gv w a) (u : D.levelAtPlaces Q J) :
    iwahoriCosetMap₂ D H hJ t (u : D.levelAtPlaces Q J ⧸ TameTaylorWilesSystems.cap (D.levelAtPlaces Q J) (D.levelAtPlaces Q J) (D.i w t)) =
      ((phi D hJ H.hw u : I) : I ⧸ TameTaylorWilesSystems.cap I I t) := rfl

theorem qmap_injective₂ (H : Hyp D Q J w) (hJ : J w = I) (t : TameTaylorWilesSystems.Gv w a) :
    Function.Injective (iwahoriCosetMap₂ D H hJ t) := by
  intro c1 c2 h
  induction c1 using QuotientGroup.induction_on with | H u1 => ?_
  induction c2 using QuotientGroup.induction_on with | H u2 => ?_
  rw [iwahoriCosetMap_mk₂, iwahoriCosetMap_mk₂, QuotientGroup.eq, mem_cap] at h
  rw [QuotientGroup.eq, mem_cap]
  refine conj_mem D H t (u1⁻¹ * u2).2 ?_
  rw [hJ]
  simpa [phi] using h

theorem qmap_surjective (H : Hyp D Q J w) (hJ : J w = I) (t : TameTaylorWilesSystems.Gv w a) :
    Function.Surjective (iwahoriCosetMap₂ D H hJ t) := by
  intro d
  induction d using QuotientGroup.induction_on with | H k => ?_
  have hk : (k : TameTaylorWilesSystems.Gv w a) ∈ J w := by rw [hJ]; exact k.2
  refine ⟨((⟨D.i w k, i_mem D H hk⟩ : D.levelAtPlaces Q J) : D.levelAtPlaces Q J ⧸ _), ?_⟩
  rw [iwahoriCosetMap_mk₂]
  congr 1
  ext
  simp [phi, D.pi w H.gd]

def eqv (H : Hyp D Q J w) (hJ : J w = I) (t : TameTaylorWilesSystems.Gv w a) :
    D.levelAtPlaces Q J ⧸ TameTaylorWilesSystems.cap (D.levelAtPlaces Q J) (D.levelAtPlaces Q J) (D.i w t) ≃ I ⧸ TameTaylorWilesSystems.cap I I t :=
  Equiv.ofBijective (iwahoriCosetMap₂ D H hJ t) ⟨qmap_injective₂ D H hJ t, qmap_surjective D H hJ t⟩

end FramedDeformation.CosetQuotientEquivalence
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.GlobalHeckeTranslation
open FramedDeformation.LevelDecompositionMembership FramedDeformation.CosetQuotientEquivalence
variable {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} (D : TameTaylorWilesSystems.Fac F L T a Γ U) {Q : Finset (TameTaylorWilesSystems.Pl L)}
  {J : ∀ w : TameTaylorWilesSystems.Pl L, Subgroup (TameTaylorWilesSystems.Gv w a)} {w : TameTaylorWilesSystems.Pl L} {I : Subgroup (TameTaylorWilesSystems.Gv w a)}
  {Δ : Subgroup Γ} {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {τ' : Γ → Matrix ι ι R}
  {f : Γ → ι → R}

theorem term (H : Hyp D Q J w) (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ (D.levelAtPlaces Q J ⊓ (D.p w).ker) τ')
    (htau : ∀ u ∈ D.levelAtPlaces Q J, τ' u = τ' (u * (D.i w (D.p w u))⁻¹)) (t : TameTaylorWilesSystems.Gv w a)
    {u : Γ} (hu : u ∈ D.levelAtPlaces Q J) (x : Γ) :
    τ' u *ᵥ f (x * u * D.i w t) = f (x * D.i w (D.p w u) * D.i w t) := by
  obtain ⟨h1, h2⟩ := dec_mem D H hu
  have hc1 : Commute (u * (D.i w (D.p w u))⁻¹) (D.i w (D.p w u)) := D.cm w H.gd _ _ h2
  have hc2 : Commute (u * (D.i w (D.p w u))⁻¹) (D.i w t) := D.cm w H.gd _ _ h2
  have e : x * u * D.i w t = x * D.i w (D.p w u) * D.i w t * (u * (D.i w (D.p w u))⁻¹) := by
    calc x * u * D.i w t = x * ((u * (D.i w (D.p w u))⁻¹) * D.i w (D.p w u)) * D.i w t := by
          rw [inv_mul_cancel_right]
      _ = x * D.i w (D.p w u) * ((u * (D.i w (D.p w u))⁻¹) * D.i w t) := by
          rw [hc1.eq]; simp only [mul_assoc]
      _ = _ := by rw [hc2.eq]; simp only [mul_assoc]
  rw [e, htau u hu]
  exact hf.2 _ (Subgroup.mem_inf.2 ⟨h1, (D.p w).mem_ker.2 h2⟩) _

theorem transl_eq (t : TameTaylorWilesSystems.Gv w a) (hinv : ∀ k ∈ I, ∀ x, f (x * D.i w k) = f x) (k1 k2 : I)
    (h : k1⁻¹ * k2 ∈ TameTaylorWilesSystems.cap I I t) (x : Γ) :
    f (x * D.i w k1 * D.i w t) = f (x * D.i w k2 * D.i w t) := by
  rw [mem_cap] at h
  rw [← hinv _ h (x * D.i w k1 * D.i w t)]
  congr 1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_assoc, mul_inv_cancel_left]

theorem hk_levJ_eq_finsum (H : Hyp D Q J w) (hJ : J w = I) (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ (D.levelAtPlaces Q J ⊓ (D.p w).ker) τ')
    (htau : ∀ u ∈ D.levelAtPlaces Q J, τ' u = τ' (u * (D.i w (D.p w u))⁻¹)) (t : TameTaylorWilesSystems.Gv w a)
    (hinv : ∀ k ∈ I, ∀ x, f (x * D.i w k) = f x) [Finite (I ⧸ TameTaylorWilesSystems.cap I I t)] :
    TameTaylorWilesSystems.hk (D.levelAtPlaces Q J) (D.levelAtPlaces Q J) τ' (D.i w t) f =
      ∑ᶠ c : I ⧸ TameTaylorWilesSystems.cap I I t, fun x => f (x * D.i w ((c.out : I) * t)) := by
  have : Finite (D.levelAtPlaces Q J ⧸ TameTaylorWilesSystems.cap (D.levelAtPlaces Q J) (D.levelAtPlaces Q J) (D.i w t)) :=
    Finite.of_equiv _ (eqv D H hJ t).symm
  have : Fintype (D.levelAtPlaces Q J ⧸ TameTaylorWilesSystems.cap (D.levelAtPlaces Q J) (D.levelAtPlaces Q J) (D.i w t)) := Fintype.ofFinite _
  rw [TameTaylorWilesSystems.hk, finsum_eq_sum_of_fintype, LinearMap.sum_apply, ← finsum_eq_sum_of_fintype,
    ← finsum_comp_equiv (eqv D H hJ t)]
  refine finsum_congr fun c => ?_
  funext x
  change τ' (c.out : Γ) *ᵥ f (x * (c.out : Γ) * D.i w t) = _
  rw [term D H hf htau t c.out.2 x, map_mul, ← mul_assoc]
  have hm : ((phi D hJ H.hw c.out : I) : I ⧸ TameTaylorWilesSystems.cap I I t) = eqv D H hJ t c := by
    change _ = iwahoriCosetMap₂ D H hJ t c
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rfl
  exact transl_eq D t hinv _ _ (QuotientGroup.eq.1 (hm.trans (QuotientGroup.out_eq' _).symm)) x

end FramedDeformation.GlobalHeckeTranslation
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain

noncomputable section
namespace FramedDeformation.IwahoriNilpotenceConditions
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData

theorem levStab_holds : T.LevStab := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ 𝒜 hW hD q Q n hQ j f hf
  unfold iwahoriOperatorU
  split_ifs with hj
  · have hL : FramedDeformation.LocalFactorTranslation.LocalLevelFactor (𝒜.Fc.i w) (𝒜.Fc.p w) (KlQ 𝒜 Q (l ^ n)) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) :=
      { pi := hW.pi
        cm := hW.cm
        iK := fun k hk => ⟨hW.iU k hk, Subgroup.mem_iInf.2 fun k' => Subgroup.mem_comap.2 (by
          rw [(hW.po _ (FramedDeformation.LevelPlacesApart.goodPlace_wQ hD hQ k')).1 k]; exact Subgroup.one_mem _)⟩
        pK := fun g hg => hW.projMemIwahoriOfMem g hg.1 }
    have hrep : TameTaylorWilesSystems.RepOn (KlQ 𝒜 Q (l ^ n)) (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) :=
      ⟨by simp [𝒜.A.rep.1], fun a ha b hb => by
        simp only [𝒜.A.rep.2 a ha.1 b hb.1]
        exact Matrix.map_mul (f := (OE E).subtype)⟩
    have : Finite (TameTaylorWilesSystems.IwahoriSubgroup₃ w m ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j))) :=
      (TameTaylorWilesSystems.finIdx _ w m (fun i => i.val) (fun i => i.val) _).1
    have hfin : Finite (KlQ 𝒜 Q (l ^ n) ⧸ TameTaylorWilesSystems.cap (KlQ 𝒜 Q (l ^ n)) (KlQ 𝒜 Q (l ^ n)) (gam 𝒜 w ϖ j)) :=
      Finite.of_surjective _ (FramedDeformation.LocalFactorHecke.localToGlobalCosetMap_bijective hL (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j))).2
    refine FramedDeformation.HeckeOperatorCosetSum.hk_mem hrep (fun v hv hv' => ?_) hf
    obtain ⟨d, hd⟩ : ∃ d, d = TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j) := ⟨_, rfl⟩
    have hg : gam 𝒜 w ϖ j = 𝒜.Fc.i w d := by rw [hd]; rfl
    obtain ⟨a, ha⟩ : ∃ a, a = 𝒜.Fc.p w v := ⟨_, rfl⟩
    have haI : a ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m := ha ▸ hW.projMemIwahoriOfMem v hv.1
    obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ = v * (𝒜.Fc.i w a)⁻¹ := ⟨_, rfl⟩
    have hv₀U : v₀ ∈ 𝒜.U := hv₀ ▸ 𝒜.U.mul_mem hv.1 (𝒜.U.inv_mem (hW.iU a haI))
    have hp₀ : 𝒜.Fc.p w v₀ = 1 := by rw [hv₀, map_mul, map_inv, hW.pi, ha, mul_inv_cancel]
    have e1 : v = v₀ * 𝒜.Fc.i w a := by rw [hv₀]; group
    have hcm : Commute v₀ (𝒜.Fc.i w d) := hW.cm v₀ d hp₀
    have e2 : (gam 𝒜 w ϖ j)⁻¹ * v * gam 𝒜 w ϖ j = v₀ * 𝒜.Fc.i w (d⁻¹ * a * d) := by
      rw [hg, map_mul, map_mul, map_inv, e1]
      calc (𝒜.Fc.i w d)⁻¹ * (v₀ * 𝒜.Fc.i w a) * 𝒜.Fc.i w d
          = ((𝒜.Fc.i w d)⁻¹ * v₀) * (𝒜.Fc.i w a * 𝒜.Fc.i w d) := by group
        _ = (v₀ * (𝒜.Fc.i w d)⁻¹) * (𝒜.Fc.i w a * 𝒜.Fc.i w d) := by rw [hcm.inv_right.eq]
        _ = _ := by group
    have hdI : d⁻¹ * a * d ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m := by
      have := hW.projMemIwahoriOfMem _ hv'.1
      rwa [e2, map_mul, hW.pi, hp₀, one_mul] at this
    show (𝒜.τ _).map _ = (𝒜.τ _).map _
    rw [e2]
    conv_rhs => rw [e1]
    rw [hW.iwahori_invariant _ hv₀U _ hdI, hW.iwahori_invariant _ hv₀U _ haI]
  · exact hf
end FramedDeformation.IwahoriNilpotenceConditions

end
end
section

open scoped Matrix Classical NumberField

noncomputable section
namespace FramedDeformation.LocalHeckeTransport
theorem map_localHecke_eq_finsum {K : Type} [Field K] [NumberField K] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    {a : ℕ} {Y : Type} [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ (TameTaylorWilesSystems.Gv v a) Y)
    {F : Type} [Field F] {σ : ℂ →+* F} {M : Type} [AddCommGroup M] [Module F M]
    (A : TameTaylorWilesSystems.Gv v a → Module.End F M) (ψ : Y →ₛₗ[σ] M) (hψ : ∀ h y, ψ (ρ h y) = A h (ψ y))
    (U : Subgroup (TameTaylorWilesSystems.Gv v a)) (t : TameTaylorWilesSystems.Gv v a) [Finite (U ⧸ TameTaylorWilesSystems.cap U U t)] (y : Y) :
    ψ (TameTaylorWilesSystems.hkR ρ U U 1 t y) = ∑ᶠ c : U ⧸ TameTaylorWilesSystems.cap U U t, A ((c.out : U) * t) (ψ y) := by
  have : Fintype (U ⧸ TameTaylorWilesSystems.cap U U t) := Fintype.ofFinite _
  rw [TameTaylorWilesSystems.hkR, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.smul_apply, Pi.one_apply, one_smul]
  exact hψ _ y
end FramedDeformation.LocalHeckeTransport
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.LocalActionRightTranslation
theorem act_eq {l : ℕ} [Fact l.Prime] {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)}
    {Γ : Type} [Group Γ] {U : Subgroup Γ} (D : TameTaylorWilesSystems.Fac F L T a Γ U) {m d : ℕ}
    (ξ : Γ →* Matrix (Fin d) (Fin d) (Ql l)) (w : TameTaylorWilesSystems.Pl L) (hξ : ∀ h, ξ (D.i w h) = 1)
    (h : TameTaylorWilesSystems.Gv w a) (f : Γ → Fin m × Fin d → Ql l) :
    D.act ξ w h f = fun x => f (x * D.i w h) := by
  funext x
  change Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) (Ql l)) (ξ (D.i w h)) *ᵥ
    f (x * D.i w h * 1) = _
  rw [hξ, mul_one]
  have : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) (Ql l))
      (1 : Matrix (Fin d) (Fin d) (Ql l)) = 1 := Matrix.one_kronecker_one
  rw [this, Matrix.one_mulVec]
end FramedDeformation.LocalActionRightTranslation

namespace FramedDeformation.LevelAwayFromPlace
open FramedDeformation.LevelDecompositionMembership FramedDeformation.LocalActionRightTranslation

theorem hecke_statement_holds : T.IwahoriHeckeEquivariance := by
  intro l a _ K _ ι wt 𝒢 𝒟 x₀ Q J w τ' ψ t hτ hadm hw hJ hl hψF hψact y hy
  have hGd : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w := (hadm.1 w hw).1
  have H : Hyp 𝒢.D Q J w := ⟨hGd, hw, (hadm.1 w hw).2.1,
    fun w' hw' hne => ⟨(hadm.1 w' hw').1, hadm.2 w hw w' hw' (Ne.symm hne)⟩⟩
  have hξ : ∀ h, 𝒟.ξ (𝒢.D.i w h) = 1 := 𝒟.ξ1 w hGd hl
  have hact : ∀ h (f : 𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l), 𝒢.D.act 𝒟.ξ w h f = fun x => f (x * 𝒢.D.i w h) :=
    fun h f => act_eq 𝒢.D 𝒟.ξ w hξ h f
  have hinv : ∀ k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w a, ∀ x, ψ y (x * 𝒢.D.i w k) = ψ y x := by
    intro k hk x
    have hk' : ((𝒟.π x₀).loc w).π k y = y := by
      have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hy k) hk
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
      simpa using this
    have := congrFun (hψact k y) x
    rw [hk', hact] at this
    exact this.symm
  have htau : ∀ u ∈ 𝒢.D.levelAtPlaces Q J, τ' u = τ' (u * (𝒢.D.i w (𝒢.D.p w u))⁻¹) := by
    intro u hu
    have hU : u ∈ 𝒢.U := ((mem_level_iff_local 𝒢.D Q J).1 hu).1
    have hU' := ((mem_level_iff_local 𝒢.D Q J).1 (dec_mem 𝒢.D H hu).1).1
    calc τ' u = 𝒢.τ 𝒟.ξ u := hτ u hU
      _ = 𝒢.τ 𝒟.ξ (u * (𝒢.D.i w (𝒢.D.p w u))⁻¹ * 𝒢.D.i w (𝒢.D.p w u)) := by
          rw [inv_mul_cancel_right]
      _ = 𝒢.τ 𝒟.ξ (u * (𝒢.D.i w (𝒢.D.p w u))⁻¹) := by
          simp only [TameTaylorWilesSystems.DefiniteUnitaryGroupDatum.τ, 𝒢.inv w hGd, map_mul, hξ, mul_one]
      _ = _ := (hτ _ hU').symm
  have : Finite (TameTaylorWilesSystems.IwahoriSubgroup₃ w a ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.IwahoriSubgroup₃ w a) (TameTaylorWilesSystems.IwahoriSubgroup₃ w a) t) :=
    (TameTaylorWilesSystems.finIdx K w a (fun i => i.val) (fun i => i.val) t).1
  rw [FramedDeformation.GlobalHeckeTranslation.hk_levJ_eq_finsum 𝒢.D H hJ (hψF y) htau t hinv,
    FramedDeformation.LocalHeckeTransport.map_localHecke_eq_finsum _ (fun h => 𝒢.D.act 𝒟.ξ w h) ψ hψact (TameTaylorWilesSystems.IwahoriSubgroup₃ w a) t y]
  refine finsum_congr fun c => ?_
  rw [hact]

end FramedDeformation.LevelAwayFromPlace

end
end
section

noncomputable section
namespace FramedDeformation.GeneratedOperatorAlgebra

variable {F : Type} [Field F] {M : Type} [AddCommGroup M] [Module F M] {H : Type}

abbrev GenAlg (A : H → Module.End F M) : Subalgebra F (Module.End F M) := Algebra.adjoin F (Set.range A)


theorem gen_mem (A : H → Module.End F M) (N : Submodule F M) (hN : ∀ h, ∀ x ∈ N, A h x ∈ N)
    {r : Module.End F M} (hr : r ∈ GenAlg A) : ∀ x ∈ N, r x ∈ N := by
  induction hr using Algebra.adjoin_induction with
  | mem r hr => obtain ⟨h, rfl⟩ := hr; exact hN h
  | algebraMap c => intro x hx; simpa using N.smul_mem c hx
  | add r s _ _ h1 h2 => intro x hx; exact N.add_mem (h1 x hx) (h2 x hx)
  | mul r s _ _ h1 h2 => intro x hx; exact h1 _ (h2 x hx)

def upMod (A : H → Module.End F M) (N : Submodule F M) (hN : ∀ h, ∀ x ∈ N, A h x ∈ N) :
    Submodule (GenAlg A) M where
  carrier := N
  add_mem' := N.add_mem
  zero_mem' := N.zero_mem
  smul_mem' r x hx := gen_mem A N hN r.2 x hx

theorem mem_upMod (A : H → Module.End F M) (N : Submodule F M) (hN : ∀ h, ∀ x ∈ N, A h x ∈ N) (x : M) :
    x ∈ upMod A N hN ↔ x ∈ N := Iff.rfl

end FramedDeformation.GeneratedOperatorAlgebra

namespace FramedDeformation.GeneratedOperatorAlgebra
variable {F : Type} [Field F] {M : Type} [AddCommGroup M] [Module F M] {H : Type} [Group H]
  {σ : ℂ ≃+* F} {Y : Type} [AddCommGroup Y] [Module ℂ Y]

def rngSub (φ : Y →ₛₗ[σ.toRingHom] M) : Submodule F M where
  carrier := Set.range φ
  add_mem' := by rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩; exact ⟨y + z, φ.map_add y z⟩
  zero_mem' := ⟨0, φ.map_zero⟩
  smul_mem' c := by
    rintro _ ⟨y, rfl⟩
    refine ⟨σ.symm c • y, ?_⟩
    rw [φ.map_smulₛₗ]; simp

theorem range_stable_of_intertwining (ρ : Representation ℂ H Y) (A : H → Module.End F M) (φ : Y →ₛₗ[σ.toRingHom] M)
    (he : ∀ h y, φ (ρ h y) = A h (φ y)) : ∀ h, ∀ x ∈ rngSub φ, A h x ∈ rngSub φ := by
  rintro h _ ⟨y, rfl⟩; exact ⟨ρ h y, he h y⟩

def preSub (φ : Y →ₛₗ[σ.toRingHom] M) (P : Submodule F M) : Submodule ℂ Y where
  carrier := {y | φ y ∈ P}
  add_mem' := by intro y z hy hz; simp only [Set.mem_ofPred_eq, map_add] at *; exact P.add_mem hy hz
  zero_mem' := by show φ 0 ∈ P; rw [map_zero]; exact P.zero_mem
  smul_mem' c y hy := by simp only [Set.mem_ofPred_eq, φ.map_smulₛₗ] at *; exact P.smul_mem _ hy

theorem inj_of_ne (ρ : Representation ℂ H Y) (A : H → Module.End F M) (φ : Y →ₛₗ[σ.toRingHom] M)
    (he : ∀ h y, φ (ρ h y) = A h (φ y)) (hI : SymplecticTransfer.Irred ρ) (h0 : φ ≠ 0) : Function.Injective φ := by
  have hs : ∀ h, ∀ y ∈ preSub φ ⊥, ρ h y ∈ preSub φ ⊥ := by
    intro h y hy
    simp only [preSub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
      Submodule.mem_bot] at hy ⊢
    rw [he, hy, map_zero]
  rcases hI.2 _ hs with hb | ht
  · intro y z hyz
    have : y - z ∈ preSub φ ⊥ := by
      show φ (y - z) ∈ (⊥ : Submodule F M)
      rw [map_sub, hyz, sub_self]; exact Submodule.zero_mem _
    rw [hb, Submodule.mem_bot] at this; exact sub_eq_zero.1 this
  · exfalso; apply h0; ext y
    have : y ∈ preSub φ ⊥ := by rw [ht]; trivial
    exact (Submodule.mem_bot F).1 this

end FramedDeformation.GeneratedOperatorAlgebra

namespace FramedDeformation.GeneratedOperatorAlgebra
variable {F : Type} [Field F] {M : Type} [AddCommGroup M] [Module F M] {H : Type} [Group H]
  {σ : ℂ ≃+* F} {Y : Type} [AddCommGroup Y] [Module ℂ Y]

omit [Group H] in
theorem mem_generatedAlgebra (A : H → Module.End F M) (h : H) : A h ∈ GenAlg A := Algebra.subset_adjoin ⟨h, rfl⟩

theorem atom (ρ : Representation ℂ H Y) (A : H → Module.End F M) (φ : Y →ₛₗ[σ.toRingHom] M)
    (he : ∀ h y, φ (ρ h y) = A h (φ y)) (hI : SymplecticTransfer.Irred ρ) (h0 : φ ≠ 0) :
    IsAtom (upMod A (rngSub φ) (range_stable_of_intertwining ρ A φ he)) := by
  refine ⟨?_, fun P hP => ?_⟩
  · intro hb
    apply h0; ext y
    have : φ y ∈ upMod A (rngSub φ) (range_stable_of_intertwining ρ A φ he) := ⟨y, rfl⟩
    rw [hb] at this; exact (Submodule.mem_bot _).1 this
  · have hs : ∀ h, ∀ y ∈ preSub φ (P.restrictScalars F), ρ h y ∈ preSub φ (P.restrictScalars F) := by
      intro h y hy
      show φ (ρ h y) ∈ P
      rw [he]
      exact P.smul_mem (⟨A h, mem_generatedAlgebra A h⟩ : GenAlg A) hy
    rcases hI.2 _ hs with hb | ht
    · rw [eq_bot_iff]; intro x hx
      obtain ⟨y, rfl⟩ : x ∈ Set.range φ := hP.le hx
      have : y ∈ preSub φ (P.restrictScalars F) := hx
      rw [hb, Submodule.mem_bot] at this; subst this; rw [map_zero]; exact Submodule.zero_mem _
    · exfalso; apply hP.not_ge
      rintro _ ⟨y, rfl⟩
      have : y ∈ preSub φ (P.restrictScalars F) := by rw [ht]; trivial
      exact this

end FramedDeformation.GeneratedOperatorAlgebra

namespace FramedDeformation.GeneratedOperatorAlgebra
variable {F : Type} [Field F] {M : Type} [AddCommGroup M] [Module F M] {H : Type} [Group H]
  {σ : ℂ ≃+* F} {Y : Type} [AddCommGroup Y] [Module ℂ Y]

set_option synthInstance.maxHeartbeats 200000 in
theorem compose (ρ : Representation ℂ H Y) (A : H → Module.End F M) (N : Submodule (GenAlg A) M)
    (L : N →ₗ[GenAlg A] M) (φ : Y →ₛₗ[σ.toRingHom] M) (hφN : ∀ y, φ y ∈ N)
    (he : ∀ h y, φ (ρ h y) = A h (φ y)) :
    ∃ ψ : Y →ₛₗ[σ.toRingHom] M, (∀ y, ψ y = L ⟨φ y, hφN y⟩) ∧ ∀ h y, ψ (ρ h y) = A h (ψ y) := by
  refine ⟨{ toFun := fun y => L ⟨φ y, hφN y⟩, map_add' := ?_, map_smul' := ?_ }, fun y => rfl, ?_⟩
  · intro y z
    show L ⟨φ (y + z), _⟩ = L ⟨φ y, _⟩ + L ⟨φ z, _⟩
    rw [show (⟨φ (y + z), hφN _⟩ : N) = ⟨φ y, hφN y⟩ + ⟨φ z, hφN z⟩ from Subtype.ext (map_add φ y z),
      map_add]
  · intro c y
    show L ⟨φ (c • y), _⟩ = σ.toRingHom c • L ⟨φ y, _⟩
    let r : GenAlg A := ⟨algebraMap F (Module.End F M) (σ c), Subalgebra.algebraMap_mem _ _⟩
    have key : (⟨φ (c • y), hφN _⟩ : N) = r • (⟨φ y, hφN y⟩ : N) :=
      Subtype.ext (by
        show φ (c • y) = (algebraMap F (Module.End F M) (σ c)) (φ y)
        rw [φ.map_smulₛₗ, Module.algebraMap_end_apply]; rfl)
    rw [key, L.map_smul]
    show (algebraMap F (Module.End F M) (σ c)) (L _) = _
    rw [Module.algebraMap_end_apply]; rfl
  · intro h y
    show L ⟨φ (ρ h y), _⟩ = A h (L ⟨φ y, _⟩)
    rw [show (⟨φ (ρ h y), hφN _⟩ : N) = (⟨A h, mem_generatedAlgebra A h⟩ : GenAlg A) • ⟨φ y, hφN y⟩ from
      Subtype.ext (by exact he h y), L.map_smul]
    rfl

end FramedDeformation.GeneratedOperatorAlgebra
end
end
section

noncomputable section
namespace FramedDeformation.SemilinearEquivariantEmbedding
open FramedDeformation.GeneratedOperatorAlgebra

set_option synthInstance.maxHeartbeats 200000 in
theorem exists_injective_semilinear_intertwiner {F : Type} [Field F] (σ : ℂ ≃+* F) {H : Type} [Group H] {Y : Type} [AddCommGroup Y]
    [Module ℂ Y] (ρ : Representation ℂ H Y) {M : Type} [AddCommGroup M] [Module F M]
    (A : H → Module.End F M) (V S : Submodule F M) (hI : SymplecticTransfer.Irred ρ) (hSV : S ≤ V) (hS0 : S ≠ ⊥)
    (hSs : ∀ h, ∀ f ∈ S, A h f ∈ S)
    (hV : V ≤ Submodule.span F {f | ∃ φ : Y →ₛₗ[σ.toRingHom] M, (∀ y, φ y ∈ V) ∧
      (∀ h y, φ (ρ h y) = A h (φ y)) ∧ ∃ y, f = φ y}) :
    ∃ ψ : Y →ₛₗ[σ.toRingHom] M, Function.Injective ψ ∧ (∀ y, ψ y ∈ S) ∧
      ∀ h y, ψ (ρ h y) = A h (ψ y) := by
  classical
  let E := {φ : Y →ₛₗ[σ.toRingHom] M // (∀ h y, φ (ρ h y) = A h (φ y)) ∧ φ ≠ 0}
  let N : E → Submodule (GenAlg A) M := fun e => upMod A (rngSub e.1) (range_stable_of_intertwining ρ A e.1 e.2.1)
  have hN : ∀ e, IsSimpleModule (GenAlg A) (N e) := fun e =>
    isSimpleModule_iff_isAtom.2 (atom ρ A e.1 e.2.1 hI e.2.2)
  let W := ⨆ e ∈ (Set.univ : Set E), N e
  have hNW : ∀ e, N e ≤ W := fun e => le_biSup N (Set.mem_univ e)
  have hWs : IsSemisimpleModule (GenAlg A) W :=
    isSemisimpleModule_biSup_of_isSemisimpleModule_submodule (fun e _ => inferInstance)
  let S' := upMod A S hSs
  have hSW : S' ≤ W := by
    intro x hx
    have h1 := hV (hSV hx)
    have h2 : Submodule.span F {f | ∃ φ : Y →ₛₗ[σ.toRingHom] M, (∀ y, φ y ∈ V) ∧
        (∀ h y, φ (ρ h y) = A h (φ y)) ∧ ∃ y, f = φ y} ≤ W.restrictScalars F := by
      rw [Submodule.span_le]
      rintro _ ⟨φ, -, he, y, rfl⟩
      by_cases h0 : φ = 0
      · subst h0; exact Submodule.zero_mem _
      · exact hNW ⟨φ, he, h0⟩ ⟨y, rfl⟩
    exact h2 h1
  let S'' := S'.comap W.subtype
  obtain ⟨C, hC⟩ := hWs.toComplementedLattice.exists_isCompl S''
  obtain ⟨p, hp⟩ : ∃ p : W →ₗ[GenAlg A] S'', ∀ s : S'', p s = s :=
    ⟨_, Submodule.projectionOnto_apply_left (R := GenAlg A) (E := W) hC⟩
  have hex : ∃ e, p ∘ₗ Submodule.inclusion (hNW e) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff S).1 hS0
    have hWk : W ≤ (LinearMap.ker p).map W.subtype := by
      refine iSup₂_le fun e _ => ?_
      intro z hz
      refine ⟨⟨z, hNW e hz⟩, ?_, rfl⟩
      have := LinearMap.congr_fun (hall e) ⟨z, hz⟩
      exact this
    have hx' : x ∈ S' := hx
    have hxW : x ∈ W := hSW hx'
    have hxS : (⟨x, hxW⟩ : W) ∈ S'' := hx'
    have hp1 : p ⟨x, hxW⟩ = ⟨⟨x, hxW⟩, hxS⟩ := hp ⟨_, hxS⟩
    obtain ⟨w, hw, hw'⟩ := hWk hxW
    have hw0 : p w = 0 := hw
    have : w = ⟨x, hxW⟩ := Subtype.ext hw'
    rw [this, hp1] at hw0
    exact hx0 (congrArg (fun s : S'' => ((s : W) : M)) hw0)
  obtain ⟨e, he⟩ := hex
  let L := p ∘ₗ Submodule.inclusion (hNW e)
  have := hN e
  have hker : LinearMap.ker L = ⊥ := by
    rcases (hN e).toIsSimpleOrder.eq_bot_or_eq_top (LinearMap.ker L) with h | h
    · exact h
    · exact absurd (LinearMap.ext fun a => LinearMap.mem_ker.1 (by rw [h]; trivial)) he
  have hφ := inj_of_ne ρ A e.1 e.2.1 hI e.2.2
  let L' : N e →ₗ[GenAlg A] M := W.subtype ∘ₗ S''.subtype ∘ₗ L
  obtain ⟨ψ, hψ, hψe⟩ := compose ρ A (N e) L' e.1 (fun y => ⟨y, rfl⟩) e.2.1
  refine ⟨ψ, ?_, ?_, hψe⟩
  · intro y z hyz
    have h0 : ψ (y - z) = 0 := by rw [map_sub, hyz, sub_self]
    rw [hψ] at h0
    have h1 : L ⟨e.1 (y - z), ⟨y - z, rfl⟩⟩ = 0 := Subtype.ext (Subtype.ext h0)
    have h2 : (⟨e.1 (y - z), ⟨y - z, rfl⟩⟩ : N e) ∈ LinearMap.ker L := h1
    rw [hker, Submodule.mem_bot] at h2
    have h3 : e.1 (y - z) = e.1 0 := by rw [map_zero]; exact congrArg Subtype.val h2
    exact sub_eq_zero.1 (hφ h3)
  · intro y
    rw [hψ]
    exact (L ⟨e.1 y, ⟨y, rfl⟩⟩).2

theorem _root_.FramedDeformation.LevelAwayFromPlace.stableSubspaceContainsEmbedding_holds : FramedDeformation.LevelAwayFromPlace.T.StableSubspaceContainsEmbedding := by
  intro F _ σ H _ Y _ _ ρ M _ _ A V S hI hSV hS0 hSs hV
  exact exists_injective_semilinear_intertwiner σ ρ A V S hI hSV hS0 hSs hV

end FramedDeformation.SemilinearEquivariantEmbedding

end
end
section

theorem FramedDeformation.IwahoriPlaceInputs.iwahoriJointEigenformExists_holds : FramedDeformation.IwahoriPlaceInputs.T.IwahoriJointEigenformExists :=
  FramedDeformation.IwahoriSeedAssembly.iwahoriJointEigenformExists_of_embedding (FramedDeformation.LocalEmbeddingAssembly.emb_asm FramedDeformation.FormSubspaceEmbedding.awayLevelSubspaceNonzeroStable_holds FramedDeformation.LevelAwayFromPlace.stableSubspaceContainsEmbedding_holds)
    FramedDeformation.LevelDecomposition.dec_holds FramedDeformation.LevelAwayFromPlace.hecke_statement_holds

end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriLevelAdmissibility
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData FramedDeformation.LocalFactorTranslation
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  {U₀ : Set (Ideal Zb)} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {u : ℕ → Ql l} {φ : G} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'}
  (hR : IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ)
include hR

theorem doubleCoset_admissible_of_iwahori_factor {V : Subgroup 𝒜.Γ} (hVU : V ≤ 𝒜.U) (hL : LocalLevelFactor (𝒜.Fc.i w) (𝒜.Fc.p w) V (TameTaylorWilesSystems.IwahoriSubgroup₃ w m))
    (d : TameTaylorWilesSystems.Gv w m) : TameTaylorWilesSystems.Ok V V 𝒜.τ (𝒜.Fc.i w d) := by
  refine ⟨?_, fun t ht h2 => hR.conjInvariantOfMem t (hVU ht) d (hVU h2)⟩
  have : Finite (TameTaylorWilesSystems.IwahoriSubgroup₃ w m ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) d) :=
    (TameTaylorWilesSystems.finIdx _ w m (fun i => i.val) (fun i => i.val) d).1
  exact Finite.of_surjective _ (FramedDeformation.LocalFactorHecke.localToGlobalCosetMap_bijective hL d).2

theorem locU : LocalLevelFactor (𝒜.Fc.i w) (𝒜.Fc.p w) 𝒜.U (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) := ⟨hR.pi, hR.cm, hR.iU, hR.projMemIwahoriOfMem⟩

theorem localFactor_iwahori_taylorWilesLevel (hD : D.Ok) {q n : ℕ} {Q : TaylorWilesPrimes q} (hQ : Q.Ok l n D.F D.L D.T) (M : ℕ) :
    LocalLevelFactor (𝒜.Fc.i w) (𝒜.Fc.p w) (KlQ 𝒜 Q M) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) where
  pi := hR.pi
  cm := hR.cm
  iK k hk := FramedDeformation.TWLevelLocalFactors.mem_twLevel.2 ⟨hR.iU k hk, fun j => by
    rw [(hR.po _ (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j)).1 k]; exact Subgroup.one_mem _⟩
  pK x hx := hR.projMemIwahoriOfMem x (FramedDeformation.TWLevelLocalFactors.mem_twLevel.1 hx).1

theorem localFactor_iwahori_auxiliaryLevel (hD : D.Ok) {q n : ℕ} {Q : TaylorWilesPrimes q} (hQ : Q.Ok l n D.F D.L D.T) :
    LocalLevelFactor (𝒜.Fc.i w) (𝒜.Fc.p w) (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (TameTaylorWilesSystems.IwahoriSubgroup₃ w m) where
  pi := hR.pi
  cm := hR.cm
  iK k hk := Subgroup.mem_inf.2 ⟨hR.iU k hk, Subgroup.mem_iInf.2 fun j =>
    MonoidHom.mem_ker.2 ((hR.po _ (FramedDeformation.TWPlacesDistinct.goodPlace_wQ hD hQ j)).1 k)⟩
  pK x hx := hR.projMemIwahoriOfMem x (Subgroup.mem_inf.1 hx).1

end FramedDeformation.IwahoriLevelAdmissibility

theorem FramedDeformation.IwahoriPlaceData.wOk_holds : FramedDeformation.IwahoriPlaceData.T.DoubleCosetsAdmissible := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ 𝒜 hR hD
  refine ⟨fun j _ => FramedDeformation.IwahoriLevelAdmissibility.doubleCoset_admissible_of_iwahori_factor hR le_rfl (FramedDeformation.IwahoriLevelAdmissibility.locU hR) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)),
    fun q Q n hQ j _ => FramedDeformation.IwahoriLevelAdmissibility.doubleCoset_admissible_of_iwahori_factor hR inf_le_left (FramedDeformation.IwahoriLevelAdmissibility.localFactor_iwahori_taylorWilesLevel hR hD hQ _) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j)),
    fun q Q n hQ j _ => FramedDeformation.IwahoriLevelAdmissibility.doubleCoset_admissible_of_iwahori_factor hR inf_le_left (FramedDeformation.IwahoriLevelAdmissibility.localFactor_iwahori_auxiliaryLevel hR hD hQ) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m j))⟩

end
end
