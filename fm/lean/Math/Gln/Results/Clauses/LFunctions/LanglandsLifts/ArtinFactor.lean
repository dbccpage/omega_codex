import Gln.Results.Clauses.LFunctions.LanglandsLifts.Steps
import Gln.Reciprocity.LocalLanglands.EulerFactors.InertiaInvariants
import Gln.Reciprocity.LocalLanglands.Consequences.GlobalCorrespondence
import Gln.Reciprocity.LocalLanglands.Weights.CircleInSU2
import Gln.Reciprocity.LocalLanglands.EulerFactors.Segments
import Gln.Reciprocity.LocalLanglands.Weights.SymmetricPowerTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise ComplexOrder

noncomputable section
namespace MainClauses.ArithmeticGeometry.Lift
open LocalLanglandsTheory WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)

namespace Artin
variable {m : ℕ} {x : Pt} {ρ : WW x.k x.P × SU2 →* U m}

theorem eq_one (a : U m) (h : a.val.trace = m) : a.val = 1 := by
  have u : a.valᴴ * a.val = 1 := a.2.1
  rw [← sub_eq_zero, ← trace_conjTranspose_mul_self_eq_zero_iff]
  simp [conjTranspose_sub, sub_mul, mul_sub, u, h]

theorem mem_inv {v : Fin m → ℂ} : v ∈ invariants x ρ ↔ ∀ σ : WW x.k x.P, (σ : GQ) ∈ LocalInertiaGroup x.k x.P → (ρ (σ, 1)).val *ᵥ v = v := by
  simp only [invariants, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]

theorem val_mul (g h : WW x.k x.P × SU2) : (ρ (g * h)).val = (ρ g).val * (ρ h).val := by rw [map_mul]; rfl

theorem stable (g : WW x.k x.P × SU2) : ∀ v ∈ invariants x ρ, (ρ g).val.mulVecLin v ∈ invariants x ρ := fun v hv => mem_inv.2 fun σ hσ => by
  have e : (σ, (1 : SU2)) * g = g * (g.1⁻¹ * σ * g.1, 1) := Prod.ext (by simp [mul_assoc]) (by simp)
  have i : ((g.1⁻¹ * σ * g.1 : WW x.k x.P) : GQ) ∈ LocalInertiaGroup x.k x.P := by
    refine (weil.ker x _ (g.1⁻¹ * σ * g.1).2).1.1 ?_
    show deg x.k x.P ((g.1 : GQ)⁻¹ * σ * g.1) = 0
    rw [weil.mul x _ (mul_mem (inv_mem g.1.2) σ.2) _ g.1.2, weil.mul x _ (inv_mem g.1.2) _ σ.2, weil_deg_inv₂ weil x g.1.2, (weil.ker x _ σ.2).1.2 hσ]
    ring
  rw [mulVecLin_apply, mulVec_mulVec, ← val_mul, e, val_mul, ← mulVec_mulVec, mem_inv.1 hv _ i]

theorem mean {V : Subgroup GQ} (hV : ∀ σ : WW x.k x.P, (σ : GQ) ∈ LocalInertiaGroup x.k x.P → (σ : GQ) ∈ V → (ρ (σ, 1)).val = 1)
    {T : Type} [Fintype T] {r : T → GQ} (hr : Reps (LocalInertiaGroup x.k x.P) V r) (g : WW x.k x.P × SU2) {z : ℂ}
    (hz : ∑ τ, (ρ (g * (⟨r τ, (weil.le x).1 (hr.mem τ)⟩, 1))).val.trace = Fintype.card T * z) : trOn (ρ g).val (invariants x ρ) = z := by
  have hT : (Fintype.card T : ℂ) ≠ 0 := by
    obtain ⟨t, -⟩ := hr.ex 1 (one_mem _)
    have : Nonempty T := ⟨t⟩
    simp
  obtain ⟨F, hF⟩ : ∃ F : GQ → Matrix (Fin m) (Fin m) ℂ, ∀ s hs, F s = (ρ (⟨s, hs⟩, 1)).val :=
    ⟨subgroupExtendByZero₃ fun σ : WW x.k x.P => (ρ (σ, 1)).val, fun s hs => dif_pos hs⟩
  have le := (weil.le x).1
  have mul : ∀ s ∈ LocalInertiaGroup x.k x.P, ∀ u ∈ LocalInertiaGroup x.k x.P, F (s * u) = F s * F u := fun s hs u hu => by
    rw [hF s (le hs), hF u (le hu), hF _ (le (mul_mem hs hu)), ← val_mul, Prod.mk_mul_mk, mul_one]
    rfl
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin m) (Fin m) ℂ, E = (Fintype.card T : ℂ)⁻¹ • ∑ τ, F (r τ) := ⟨_, rfl⟩
  have h1 : ∀ s ∈ LocalInertiaGroup x.k x.P, F s * E = E := fun s hs => by
    have := hr.sum_eq (hr.mul_left hs) F fun s hs u hu hu' => by
      rw [mul s hs u hu, hF u (le hu), hV ⟨u, le hu⟩ hu hu', mul_one]
    simp only [fun τ => mul s hs (r τ) (hr.mem τ), ← Finset.mul_sum] at this
    rw [hE, Matrix.mul_smul, ← this]
  have key := P.traceOn_eq_trace_mul_proj (π := E.mulVecLin) (stable (ρ := ρ) g)
    (fun v => mem_inv.2 fun σ hσ => by rw [mulVecLin_apply, mulVec_mulVec, ← hF σ.1 σ.2, h1 _ hσ]) fun v hv => by
      have : ∀ τ, F (r τ) *ᵥ v = v := fun τ => by
        rw [hF _ (le (hr.mem τ))]; exact mem_inv.1 hv _ (hr.mem τ)
      rw [mulVecLin_apply, hE, smul_mulVec, sum_mulVec]
      simp only [this]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hT, one_smul]
  refine Eq.trans key ?_
  simp only [val_mul, ← hF] at hz
  rw [Module.End.mul_eq_comp, ← mulVecLin_mul, ← toLin'_apply', trace_toLin'_eq, hE, Matrix.mul_smul, Finset.mul_sum, trace_smul, trace_sum, hz,
    smul_eq_mul, inv_mul_cancel_left₀ hT]

theorem exists_factor {φ : Par x} (h : IsSum x ρ φ) :
    IsArtinFactor x ρ ((φ.filter fun a => IsUnramifiedIrreducible a.1.1).map fun a => (a.1.1.1 (Phi x.k x.P), a.1.2)) := by
  refine ⟨fun y hy => ?_, fun g => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    exact (Multiset.mem_filter.1 ha).2.norm weil x
  choose N₀ k1 k2 using fun a : BoundedIrreducibleWeilCharacter x.k x.P => a.avg weil
  obtain ⟨N, hN, hn, hle⟩ := exists_big (fun a : φ.toFinset => N₀ a.1.1.1) fun a => k1 _
  have := gal_fi hN
  obtain ⟨T, _, r, hr⟩ := exists_reps (LocalInertiaGroup x.k x.P) (Gal N) inferInstance
  have k := fun a (ha : a ∈ φ) => k2 a.1.1 N hn (hle ⟨a, Multiset.mem_toFinset.2 ha⟩)
  refine mean (fun σ h1 h2 => eq_one _ ?_) hr g ?_
  · have e := h.2 1
    rw [map_one] at e
    have e' : (m : ℂ) = boundedParameterCharacter x φ 1 1 := by
      refine Eq.trans ?_ e
      simp
    rw [h.2, e', boundedParameterCharacter, boundedParameterCharacter]
    refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
    have := (k a ha).1 1 σ h1 h2
    rw [one_mul] at this
    exact congrArg (· * _) this
  · have : ∀ τ, (ρ (g * (⟨r τ, (weil.le x).1 (hr.mem τ)⟩, 1))).val.trace =
        (φ.map fun a => a.1.1.1 (g.1 * r τ) * (TotallyRealAndCMFunctoriality.symPowerMatrix a.1.2 g.2.val).trace).sum := fun τ =>
      (h.2 _).trans (congrArg (boundedParameterCharacter x φ _) (mul_one g.2))
    simp only [this]
    rw [← Multiset.sum_map_sum, Multiset.map_map, InertiaInvariants₂.sum_filter, ← Multiset.sum_map_mul_left]
    refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
    rw [← Finset.sum_mul, (k a ha).2 T r hr _ g.1.2]
    by_cases u : IsUnramifiedIrreducible a.1.1
    · rw [if_pos u, if_pos u, u.val weil x g.1.2, mul_assoc]; rfl
    · simp [u]

theorem unique_factor {b b' : Multiset (ℂ × ℕ)} (h : IsArtinFactor x ρ b) (h' : IsArtinFactor x ρ b') : b = b' := by
  have hw : ∀ y ∈ EulerFactorSegments.symPowerWeights₂ b, y.1 ≠ 0 := fun y hy => by
    simp only [EulerFactorSegments.symPowerWeights₂, Multiset.mem_bind, Multiset.mem_map] at hy
    obtain ⟨z, hz, i, -, rfl⟩ := hy
    exact norm_ne_zero_iff.1 ((h.1 z hz).trans_ne one_ne_zero)
  have key : ∀ d, IsArtinFactor x ρ d → ∀ s, segmentPointCount 2 d s = ((EulerFactorSegments.symPowerWeights₂ b).filter fun y => ((2 : ℝ) : ℂ) ^ s = y.1 * ((2 : ℝ) : ℂ) ^ (-(y.2 : ℂ) / 2)).card := fun d hd => by
    refine ((s_seg 2 d one_lt_two hd.1).2.2.2.2 _ hw fun j t ht => ?_).1
    obtain ⟨c, hc⟩ := (s_circle.1 t).1 ht
    have ph := weil.phi x
    have hd' : -deg x.k x.P (Phi x.k x.P ^ ((j + 1 : ℕ) : ℤ)) = (j + 1 : ℕ) := by rw [weil_deg_zpow₃ weil x ph.1, ph.2.1]; ring
    have e := (h.2 (⟨_, zpow_mem ph.1 ((j + 1 : ℕ) : ℤ)⟩, c)).symm.trans (hd.2 _)
    simp only [hd'] at e
    simp only [zpow_natCast] at e
    rw [EulerFactorSegments.sum_map_symPowerWeights]
    refine (congrArg _ (Multiset.map_congr rfl fun y _ => ?_)).trans (e.trans (congrArg _ (Multiset.map_congr rfl fun y _ => ?_)))
    · rw [CircleWeights₂.tr_diag _ c t hc ht, Finset.mul_sum]
    · rw [GlobalCorrespondence₂.tr_sym _ hc, ← Finset.sum_flip fun i => t ^ i * conj t ^ (y.2 - i)]
      refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
      rw [Nat.sub_sub_self (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  exact (s_seg 2 b one_lt_two h.1).2.2.2.1 b' h'.1 (funext fun s => (key b h s).trans (key b' h' s).symm)

theorem unique_sum {φ φ' : Par x} (h : IsSum x ρ φ) (h' : IsSum x ρ φ') : φ' = φ := by
  refine LocalLanglandsCorrespondence.exP x _ _ (fun a ha => by rw [h'.1 a ha]; norm_num) (fun a ha => by rw [h.1 a ha]; norm_num)
    ((LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq _ _).1 (GlobalCorrespondence₂.chP_eq_of_boundedParameterCharacter_eq s_circle x (q_ne weil x) h'.1 h.1 ?_))
  funext σ c
  by_cases k : σ ∈ WW x.k x.P
  · exact (h'.2 (⟨σ, k⟩, c)).symm.trans (h.2 (⟨σ, k⟩, c))
  · simp [boundedParameterCharacter, fun a : BoundedIrreducibleWeilCharacter x.k x.P => BoundedIrreducibleWeilCharacter.not_mem a k]

end Artin

theorem s_artin : St_artin := fun m x ρ φ h => by
  refine ⟨fun φ' h' => Artin.unique_sum h h', fun b => ⟨fun hb => Artin.unique_factor hb (Artin.exists_factor h), fun e => e ▸ Artin.exists_factor h⟩, fun z => ?_⟩
  rw [euler, Multiset.map_map, InertiaInvariants₂.prod_filter, ParameterLFactorInv]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  simp [locOf, h.1 a ha]

end MainClauses.ArithmeticGeometry.Lift
