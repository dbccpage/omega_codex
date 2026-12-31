import Gln.Results.Clauses.AutomorphicForms.Transfer.CharacterMultiplicity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles
open Lift Transfer.Global
open WeilDeligneTheory (Irred trc IrreducibleCharacters)
variable {G K ι : Type} [Group G] [Group K] [Fintype ι] {m : ℕ} {d : ι → ℕ}

theorem multiplicity_sum (ρ : G →* U m) (τ : ∀ j, G →* U (d j)) (e : ∀ g, (ρ g).val.trace = ∑ j, (τ j g).val.trace) (ν : G →* ℂ) (hν : ∀ g, ‖ν g‖ = 1) :
    Transfer.multiplicity ρ ν = ∑ j, Transfer.multiplicity (τ j) ν := by
  let σ : G →* WeilDeligneTheory.Mat 1 ℂ := (algebraMap ℂ (WeilDeligneTheory.Mat 1 ℂ)).toMonoidHom.comp ν
  have := is_simple_module_of_finrank_eq_one (K := ℂ) (A := ℂ) (V := Fin 1 → ℂ) (by simp)
  let θ : IrreducibleCharacters ℂ G := ⟨trc σ, 1, σ, ⟨one_pos, fun V _ => eq_bot_or_eq_top V⟩, rfl⟩
  have hθ : θ.1 = ν := funext fun g => by
    show (algebraMap ℂ (WeilDeligneTheory.Mat 1 ℂ) (ν g)).trace = _
    simp [Algebra.algebraMap_eq_smul_one]
  choose M hM _ using fun j => UnitaryBrauerNesbitt.dec _ _ (isU (τ j))
  rw [multiplicity_eq ρ ν hν θ hθ (∑ j, M j) ?_, Multiset.count_sum']
  · exact Finset.sum_congr rfl fun j _ => (multiplicity_eq _ ν hν θ hθ _ (hM j)).symm
  · rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.sum_sum]
    simp only [Multiset.coe_mapAddMonoidHom, hM]
    exact funext fun g => (Finset.sum_apply ..).trans (e g).symm

def twist (χ : G →* ℂ) (h : ∀ g, ‖χ g‖ = 1) (ρ : G →* U m) : G →* U m := MonoidHom.mk' (fun g => ⟨χ g • (ρ g).val, mem_unitaryGroup_iff.2 (by
    rw [star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.1 (ρ g).2, star_def, mul_conj', h]
    simp)⟩) fun a b => Subtype.ext (by
  show χ (a * b) • (ρ (a * b)).val = (χ a • (ρ a).val) * (χ b • (ρ b).val)
  rw [smul_mul_smul_comm, map_mul, map_mul]
  rfl)

def imaginaryExpCharacter (y : ℝ) : G × Multiplicative ℝ →* ℂ where
  toFun g := exp (g.2.toAdd * I * y)
  map_one' := by simp
  map_mul' a b := by simp [add_mul, Complex.exp_add]

theorem norm_imaginaryExpCharacter (y : ℝ) (g : G × Multiplicative ℝ) : ‖imaginaryExpCharacter y g‖ = 1 := by simp [imaginaryExpCharacter, norm_exp]

theorem mem_ker {X : Type} {A : X → Matrix (Fin m) (Fin m) ℂ} {c : X → ℂ} {v} : v ∈ (⨅ g, LinearMap.ker (A g - c g • 1).mulVecLin : Submodule ℂ (Fin m → ℂ)) ↔ ∀ g, A g *ᵥ v = c g • v := by
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

theorem multiplicity_twist (ρ : G →* U m) (ν : G →* ℂ) (y y' : ℝ) :
    Transfer.multiplicity (twist (imaginaryExpCharacter y') (norm_imaginaryExpCharacter y') (ρ.comp (MonoidHom.fst _ _))) (imaginaryExpCharacter y * ν.comp (MonoidHom.fst _ _) :) = if y' = y then Transfer.multiplicity ρ ν else 0 := by
  have val (g : G × Multiplicative ℝ) (v) : (twist (imaginaryExpCharacter y') (norm_imaginaryExpCharacter y') (ρ.comp (MonoidHom.fst _ _)) g).val *ᵥ v = imaginaryExpCharacter y' g • ((ρ g.1).val *ᵥ v) := smul_mulVec ..
  split_ifs with h
  · subst h
    refine congrArg (fun V : Submodule ℂ (Fin m → ℂ) => Module.finrank ℂ V) (Submodule.ext fun v => ?_)
    simp only [mem_ker, val]
    exact ⟨fun a g => by simpa [imaginaryExpCharacter] using a (g, 1), fun a g => by rw [a, smul_smul]; rfl⟩
  · refine Submodule.finrank_eq_zero.2 ((Submodule.eq_bot_iff _).2 fun v a => ?_)
    have n : (y' - y : ℝ) ≠ 0 := sub_ne_zero.2 h
    have := (val _ v).symm.trans (mem_ker.1 a (1, .ofAdd (Real.pi / (y' - y))))
    have e : imaginaryExpCharacter (G := G) y' (1, .ofAdd (Real.pi / (y' - y))) = -imaginaryExpCharacter (G := G) y (1, .ofAdd (Real.pi / (y' - y))) := by
      show exp (((Real.pi / (y' - y) : ℝ) : ℂ) * I * y') = -exp (((Real.pi / (y' - y) : ℝ) : ℂ) * I * y)
      have n' : (y' - y : ℂ) ≠ 0 := by exact_mod_cast n
      rw [← exp_add_pi_mul_I]
      congr 1
      push_cast
      field_simp
      ring
    have w : imaginaryExpCharacter (G := G) y (1, .ofAdd (Real.pi / (y' - y))) ≠ 0 := exp_ne_zero _
    rw [e] at this
    simp only [map_one, OneMemClass.coe_one, one_mulVec, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.coe_fst, mul_one, neg_smul, neg_eq_self] at this
    exact (smul_eq_zero.1 this).resolve_left w

theorem finrank_weight {R : K → GL (Fin m) ℂ} {r : K →* U m} {M : GL (Fin m) ℂ} (c : ∀ a, R a = M * Unitary.toUnits (r a) * M⁻¹) {γ : ℝ → K} (add : ∀ t t', γ (t + t') = γ t * γ t')
    (cen : ∀ t a, γ t * a = a * γ t) {y : ι → ℝ} {T : ∀ j, K →* U (d j)} (e : ∀ a t, (R (a * γ t)).val.trace = ∑ j, exp (t * I * y j) * (T j a).val.trace)
    (ψ : G →* K) (ν : G →* ℂ) (hν : ∀ g, ‖ν g‖ = 1) (x : ℝ) (V : Submodule ℂ (Fin m → ℂ)) (hV : ∀ v, v ∈ V ↔ ∀ g t, (R (ψ g * γ t)).val *ᵥ v = (exp (t * I * x) * ν g) • v) :
    Module.finrank ℂ V = ∑ j, if y j = x then Transfer.multiplicity ((T j).comp ψ) ν else 0 := by
  let φ : G × Multiplicative ℝ →* K := MonoidHom.mk' (fun g => ψ g.1 * γ g.2.toAdd) fun a b => by
    rw [Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_mul, add, mul_assoc, mul_assoc, ← mul_assoc (γ _), cen _ (ψ _), mul_assoc]
  simp only [← multiplicity_twist]
  rw [← multiplicity_sum (r.comp φ) _ (fun g => ?_) _ fun g => by rw [MonoidHom.mul_apply, norm_mul, norm_imaginaryExpCharacter, one_mul]; exact hν _]
  · refine (LinearEquiv.ofSubmodules (GeneralLinearGroup.toLin M⁻¹).toLinearEquiv _ _ (Submodule.ext fun v => ?_)).finrank_eq
    rw [Submodule.mem_map_equiv, hV, mem_ker, Prod.forall]
    refine forall₂_congr fun g t => ?_
    show _ *ᵥ (M.val *ᵥ v) = _ • (M.val *ᵥ v) ↔ (r (ψ g * γ t)).val *ᵥ v = (exp (t * I * x) * ν g) • v
    rw [c, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, ← mulVec_mulVec, ← mulVec_smul]
    exact (mulVec_injective_of_isUnit M.isUnit).eq_iff
  · have := e (ψ g.1) g.2.toAdd
    rw [c, Units.val_mul, Units.val_mul, trace_units_conj] at this
    exact this.trans (Finset.sum_congr rfl fun j _ => (trace_smul (imaginaryExpCharacter (y j) g) (T j (ψ g.1)).val).symm)

end MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles
