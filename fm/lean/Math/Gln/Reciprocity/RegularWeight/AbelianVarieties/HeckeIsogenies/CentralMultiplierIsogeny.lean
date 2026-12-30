import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IwahoriMatrices
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open NumberField IsDedekindDomain
noncomputable section
namespace NonPolarizableAndCovers
open UnitaryShimuraModels UnitaryShimuraModels.AbS IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors

def ArithPi : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (δ : D.G)
  (cc : Kw w) (n : ℤ), l.cw δ⁻¹ = cc • (1 : Matrix (Fin D.N) (Fin D.N) (Kw w)) → Valued.v cc = WithZero.exp (-n) →
  ∃ (z : D.Z) (M : ℕ) (e : ℤ), 0 < M ∧ Valued.v (integersToCompletion w (M : 𝓞 k)) = WithZero.exp (-e) ∧
    Valued.v (integersToCompletion w (D.τ z)) = WithZero.exp (-(e - n)) ∧
    ∀ v ∈ D.Λ, (z : D.O) • δ⁻¹ • ((M : ℚ)⁻¹ • v) ∈ D.Λ

def HomPi : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (p p' : InfiniteLevelPoint₂ D s) (F : LieFr D s p.X p.i) (F' : LieFr D s p'.X p'.i) (δ : D.G)
  (z : D.Z) (M : ℕ), Rel δ p p' → 0 < M → (∀ v ∈ D.Λ, (z : D.O) • δ⁻¹ • ((M : ℚ)⁻¹ • v) ∈ D.Λ) →
  ∃ (θ : Hom p.X p'.X) (h : IsOrderLinearHom p.i p'.i θ),
    isogenyFactor F F' δ * s (D.τ z) ^ D.N = (M : Ω) ^ D.N * detF F F' θ h
end NonPolarizableAndCovers
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open NumberField
noncomputable section
namespace NonPolarizableAndCovers.CentralEndomorphismHom
open UnitaryShimuraModels UnitaryShimuraModels.AbS IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem cancel_n {g g' : ℕ} {X : AbS Ω g} {Y : AbS Ω g'} (θ θ' : Hom X Y) (n : ℕ) (hn : 0 < n)
    (h : Hom.comp θ (n • Hom.id X) = Hom.comp θ' (n • Hom.id X)) : θ = θ' := by
  obtain ⟨t, -, ht⟩ := HeckeRelationCalculus.hfac isogOf_holds factor_holds (Hom.comp θ (n • Hom.id X)) n hn fun x hx => by
    rw [Hom.comp_app, Hom.app_nsmul_id, hx, map_zero]
  exact (ht θ rfl).trans (ht θ' h.symm).symm

theorem orderLinear_central {g : ℕ} {X : AbS Ω g} (i : D.O →+* End X) (z : D.Z) : IsOrderLinearHom i i (End.h (i z)) := fun b => by
  show i z * i b = i b * i z
  rw [← map_mul, ← map_mul, Subring.mem_center_iff.1 z.2 b]

theorem detIn_ext {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Submodule R V} (e : Module.Basis ι R P) {f f' : V →ₗ[R] V} (h : ∀ x ∈ P, f x ∈ P)
    (h' : ∀ x ∈ P, f' x ∈ P) (hf : ∀ x ∈ P, f x = f' x) : detIn e e f h = detIn e e f' h' := by
  have : f.restrict h = f'.restrict h' := by
    ext x; simp [LinearMap.restrict_apply, hf x x.2]
  rw [detIn, detIn, this]

theorem lieDet_central (p : InfiniteLevelPoint₂ D s) (F : LieFr D s p.X p.i) (z : D.Z) :
    detF F F (End.h (p.i z)) (orderLinear_central p.i z) = s (D.τ z) ^ D.N := by
  have hk := (Obj.kottwitz_condition_any_base lieD_holds D s p.kott F.d F.Dv F.hD).1 z
  have e := isDifferential_unique₂ (dOf_spec F F (End.h (p.i z))) (F.hD z)
  unfold detF
  rw [detIn_ext F.e _ (f' := s (D.τ z) • LinearMap.id) (fun x hx => Submodule.smul_mem _ _ hx) (fun x hx => ?_), detIn_smul, Fintype.card_fin]
  rw [e]
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at hx
  simpa using hk x hx

theorem exists_hom_comp_nsmul_eq {p p' : InfiniteLevelPoint₂ D s} {δ : D.G} {m : ℕ} {φ₀ : Hom p.X p'.X} (hm : 0 < m)
    (hη : ∀ y, Hom.app φ₀ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) (z : D.Z) (M : ℕ) (hM : 0 < M)
    (hz : ∀ v ∈ D.Λ, (z : D.O) • δ⁻¹ • ((M : ℚ)⁻¹ • v) ∈ D.Λ) :
    ∃ θ : Hom p.X p'.X, Hom.comp θ ((m * M) • Hom.id p.X) = Hom.comp φ₀ (End.h (p.i z)) := by
  have hmM : 0 < m * M := Nat.mul_pos hm hM
  obtain ⟨θ, hθ, -⟩ := HeckeRelationCalculus.hfac isogOf_holds factor_holds (Hom.comp φ₀ (End.h (p.i z))) (m * M) hmM fun x hx => by
    obtain ⟨u, rfl⟩ := p.μ.surj x (m * M) hmM hx
    rw [← map_nsmul, p.μ.ker] at hx
    have e : Hom.app (End.h (p.i (z : D.O))) _ (p.μ.η u) = p.μ.η ((z : D.O) • u) := (p.μ.lin _ _).symm
    have e3 : (M : ℚ)⁻¹ • ((m * M) • u) = m • u := by
      rw [mul_comm m M, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ M (m • u), smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast hM.ne'), one_smul]
    have e2 : m • δ⁻¹ • (z : D.O) • u = (z : D.O) • δ⁻¹ • ((M : ℚ)⁻¹ • ((m * M) • u)) := by
      rw [e3, LocalAnnihilatorLattice.G_z, smul_comm δ⁻¹ m u, smul_comm m (z : D.O)]
    rw [Hom.comp_app, e, ← smul_inv_smul δ ((z : D.O) • u), hη, (p'.μ.ker _).2]
    rw [e2]; exact hz _ hx
  exact ⟨θ, hθ⟩
end NonPolarizableAndCovers.CentralEndomorphismHom

namespace NonPolarizableAndCovers
open UnitaryShimuraModels UnitaryShimuraModels.AbS IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors

theorem homPi_holds : HomPi := by
  intro k _ _ D Ω _ _ _ s p p' F F' δ z M h hM hz
  obtain ⟨m, c₁, c₂, φ₀, hm, -, -, hl, -, hη⟩ := h
  obtain ⟨θ, hθ⟩ := CentralEndomorphismHom.exists_hom_comp_nsmul_eq hm hη z M hM hz
  have hlz := orderLinear_comp₂ (CentralEndomorphismHom.orderLinear_central p.i z) hl
  have hn := oLin_nsmul (orderLinear_id₂ p.i) (m * M)
  have hθl : IsOrderLinearHom p.i p'.i θ := fun b => CentralEndomorphismHom.cancel_n _ _ (m * M) (Nat.mul_pos hm hM) (by
    rw [Hom.comp_assoc, ← hn b, ← Hom.comp_assoc, hθ, hlz b, Hom.comp_assoc, hθ])
  refine ⟨θ, hθl, ?_⟩
  have d1 := frameDet_comp F F F' hn hθl
  have d2 := frameDet_comp F F F' (CentralEndomorphismHom.orderLinear_central p.i z) hl
  have d3 := frameDet_congr F F' hθ (orderLinear_comp₂ hn hθl) hlz
  rw [frameDet_nsmul F F (orderLinear_id₂ p.i), frameDet_id, mul_one] at d1
  rw [CentralEndomorphismHom.lieDet_central] at d2
  rw [isogenyFactor_eq F F' (⟨hm, hl, hη⟩ : RelBy δ p p' φ₀ m)]
  have hm0 : (m : Ω) ≠ 0 := by exact_mod_cast hm.ne'
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hm0)]
  rw [d1, d2] at d3
  push_cast at d3
  linear_combination -d3
end NonPolarizableAndCovers
end
end
