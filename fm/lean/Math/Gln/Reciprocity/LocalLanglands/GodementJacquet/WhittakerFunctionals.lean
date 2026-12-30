import Gln.Reciprocity.LocalLanglands.GodementJacquet.Propositions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral

set_option maxHeartbeats 400000

open NumberField Filter Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

namespace JModel

variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}

theorem unipotent_iff (u : GLv (Fin n) v) : WeightedShifting.Unipotent (of.symm u.val) ↔ SymplecticTransfer.UniT u :=
  forall_congr' fun i => forall_congr' fun k => forall_congr' fun _ => by
    rw [Matrix.one_apply]
    by_cases h : i = k
    · rw [if_pos h]; exact Iff.rfl
    · rw [if_neg h]; exact Iff.rfl

theorem above_eq (u : Matrix (Fin n) (Fin n) (AdelicSymplecticBasics.Fv F v)) : WeightedShifting.above (of.symm u) = SymplecticTransfer.supA u := by
  rw [SymplecticTransfer.superdiagonalSum_fin, WeightedShifting.above]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases h : i.val + 1 = k.val
  · rw [if_pos h, if_pos h.symm]; rfl
  · rw [if_neg h, if_neg fun e => h e.symm]

theorem entry_le (g : Matrix (Fin n) (Fin n) (AdelicSymplecticBasics.Fv F v)) (i k : Fin n) : ‖g i k‖ ≤ ‖(of.symm g : WeightedShifting.Mx n (AdelicSymplecticBasics.Fv F v))‖ :=
  (norm_le_pi_norm ((of.symm g : WeightedShifting.Mx n (AdelicSymplecticBasics.Fv F v)) i) k).trans (norm_le_pi_norm (of.symm g : WeightedShifting.Mx n (AdelicSymplecticBasics.Fv F v)) i)

theorem torus_le {u k : GLv (Fin n) v} {μ : Fin n → ℤ} (hu : SymplecticTransfer.UniT u) (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) {g : GLv (Fin n) v}
    (e : g = u * SymplecticTransfer.tμ n v μ * k) (i : Fin n) : SymplecticTransfer.qv v ^ (μ i).natAbs ≤
      max ‖(of.symm g.val : WeightedShifting.Mx n (AdelicSymplecticBasics.Fv F v))‖ ‖(of.symm g⁻¹.val : WeightedShifting.Mx n (AdelicSymplecticBasics.Fv F v))‖ := by
  obtain ⟨k1, k2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hk
  have a : SymplecticTransfer.qv v ^ (-μ i) ≤ ‖(of.symm g.val : WeightedShifting.Mx n (AdelicSymplecticBasics.Fv F v))‖ := by
    have e' : u * SymplecticTransfer.tμ n v μ = g * k⁻¹ := by rw [e, mul_inv_cancel_right]
    have d : (u * SymplecticTransfer.tμ n v μ).val i i = (SymplecticTransfer.unif v ^ μ i).val := by
      rw [Units.val_mul, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val, Matrix.mul_diagonal, hu i i le_rfl, Matrix.one_apply_eq, one_mul]
    rw [← SymplecticTransfer.norm_unif_zpow, ← d, e', Units.val_mul, Matrix.mul_apply]
    refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (norm_nonneg _) fun j _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (k2 j i)).trans (entry_le _ i j)
  have b : SymplecticTransfer.qv v ^ (μ i) ≤ ‖(of.symm g⁻¹.val : WeightedShifting.Mx n (AdelicSymplecticBasics.Fv F v))‖ := by
    have e' : SymplecticTransfer.tμ n v (-μ) * u⁻¹ = k * g⁻¹ := by rw [e, SymplecticTransfer.tμ_neg]; group
    have d : (SymplecticTransfer.tμ n v (-μ) * u⁻¹).val i i = (SymplecticTransfer.unif v ^ (-μ i)).val := by
      rw [Units.val_mul, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val, Matrix.diagonal_mul, hu.inv i i le_rfl, Matrix.one_apply_eq, mul_one]; rfl
    rw [← neg_neg (μ i), ← SymplecticTransfer.norm_unif_zpow, ← d, e', Units.val_mul, Matrix.mul_apply]
    refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (norm_nonneg _) fun j _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (k1 i j)).trans (entry_le _ j i)
  rw [← zpow_natCast]
  rcases Int.natAbs_eq (μ i) with h | h
  · rw [← h]; exact b.trans (le_max_right _ _)
  · have h' : ((μ i).natAbs : ℤ) = -μ i := by omega
    rw [h']; exact a.trans (le_max_left _ _)

theorem moderate {W : GLv (Fin n) v → ℂ} (left : ∀ u, SymplecticTransfer.UniT u → ∀ g, ‖W (u * g)‖ = ‖W g‖) (h : LocalHarmonicAnalysis.MirabolicRankinSelberg.Gauge W) : WeightedShifting.Moderate W := by
  obtain ⟨_, C, A, hA, h⟩ := h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt A (SymplecticTransfer.one_lt_residueCard₇ v)
  have q0 : 0 ≤ SymplecticTransfer.qv v := zero_le_one.trans (SymplecticTransfer.one_lt_residueCard₇ v).le
  refine ⟨|C|, n * m, fun g => ?_⟩
  obtain ⟨u, μ, k, hk, hu, e⟩ := SymplecticTransfer.iwasawa_GL g
  have bound := torus_le hu hk e
  generalize max ‖(of.symm g.val : WeightedShifting.Mx n (AdelicSymplecticBasics.Fv F v))‖ ‖(of.symm g⁻¹.val : WeightedShifting.Mx n (AdelicSymplecticBasics.Fv F v))‖ = M at bound ⊢
  rw [e, mul_assoc, left u hu]
  refine (h μ k hk).2.trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
  calc A ^ ∑ i, (μ i).natAbs ≤ (SymplecticTransfer.qv v ^ m) ^ ∑ i, (μ i).natAbs := pow_le_pow_left₀ (by positivity) hm.le _
    _ = (∏ i, SymplecticTransfer.qv v ^ (μ i).natAbs) ^ m := by rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (∏ _i : Fin n, M) ^ m :=
      pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => pow_nonneg q0 _) (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg q0 _) fun i _ => bound i) _
    _ = M ^ (n * m) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv (Fin n) v) V} {ψ : AddChar (AdelicSymplecticBasics.Fv F v) Circle} {Λ : V →ₗ[ℂ] ℂ}

theorem isModel (S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData π ψ Λ) : WeightedShifting.IsModel π (Circle.coeHom.compAddChar ψ) Λ where
  smooth := S.s
  finite U := by
    obtain ⟨W, _, h⟩ := (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v π S.s S.i).2 U.toSubgroup U.isOpen
    exact Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 fun y hy => h y hy)
  whittaker u y hu := by
    rw [above_eq]
    exact S.w u ((unipotent_iff u).1 hu) y
  inj y hy := by
    let K : Submodule ℂ V := ⨅ g, LinearMap.ker (Λ ∘ₗ π g)
    have mem (z : V) : z ∈ K ↔ ∀ g, Λ (π g z) = 0 := (Submodule.mem_iInf _).trans (forall_congr' fun _ => LinearMap.mem_ker)
    rcases S.i.2 K (fun h z hz => (mem _).2 fun g => by
      have := (mem z).1 hz (g * h)
      rwa [map_mul] at this) with e | e
    · exact (Submodule.eq_bot_iff K).1 e y ((mem y).2 (congrFun hy))
    · refine absurd (LinearMap.ext fun z => ?_) S.ne
      have := (mem z).1 (e ▸ Submodule.mem_top) 1
      rwa [map_one] at this
  moderate y := moderate (W := LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf π Λ y) (fun u hu g => by rw [S.uni hu, norm_mul, Circle.norm_coe, one_mul]) (S.gauge y)

theorem mem_whittaker_iff {ρ : Rp (GLv (Fin n) v)} (good : ρ.Good) (c : Continuous ψ) (ne : ψ ≠ 1) (W : GLv (Fin n) v → ℂ) :
    W ∈ Wh ρ ψ ↔ W = 0 ∨ ∃ Λ y, WeightedShifting.IsModel ρ.π (Circle.coeHom.compAddChar ψ) Λ ∧ W = WeightedShifting.coef ρ.π Λ y := by
  constructor
  · rintro ⟨Λ, h, y, rfl⟩
    by_cases z : Λ = 0
    · exact .inl (by subst z; rfl)
    · exact .inr ⟨Λ, y, isModel ⟨c, ne, good.1, good.2, h, z⟩, rfl⟩
  · rintro (rfl | ⟨Λ, y, h, rfl⟩)
    · exact ⟨0, fun _ _ _ => (mul_zero _).symm, 0, rfl⟩
    · refine ⟨Λ, fun u hu z => ?_, y, rfl⟩
      have := h.whittaker u z ((unipotent_iff u).2 hu)
      rwa [above_eq] at this

theorem mem_whittaker_triv_iff (W : GLv (Fin 1) v → ℂ) : W ∈ Wh (AutomorphicRepresentationsGL.triv (GLv (Fin 1) v)) ψ ↔ ∃ b : ℂ, W = fun _ => b := by
  constructor
  · rintro ⟨Λ, -, y, rfl⟩
    exact ⟨Λ y, rfl⟩
  · rintro ⟨b, rfl⟩
    refine ⟨LinearMap.id (R := ℂ) (M := ℂ), fun u _ y => ?_, b, rfl⟩
    have : SymplecticTransfer.supA u.val = 0 := by rw [SymplecticTransfer.superdiagonalSum_fin]; simp
    rw [this, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]
    rfl

theorem sgnC_triv : centralCharacterNegOne (AutomorphicRepresentationsGL.triv (GLv (Fin 1) v)) = 1 := by
  have h := Classical.epsilon_spec (p := fun c : ℂ => (AutomorphicRepresentationsGL.triv (GLv (Fin 1) v)).π (GeneralLinearGroup.scalar (Fin 1) (-1)) = c • 1) ⟨1, (one_smul _ _).symm⟩
  have e : (1 : ℂ) = centralCharacterNegOne (AutomorphicRepresentationsGL.triv (GLv (Fin 1) v)) * 1 := LinearMap.congr_fun h (1 : ℂ)
  rw [mul_one] at e
  exact e.symm

end JModel

theorem j_model : J_model := fun _ _ _ _ _ good psi => ⟨JModel.mem_whittaker_iff good psi.1 psi.2, JModel.mem_whittaker_triv_iff, JModel.sgnC_triv⟩

end LocalLanglandsTheory
