import Mathlib
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CharacterLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GaussIntegral
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.RankTwoSystems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.Statements
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.ImaginaryQuadraticFields
section

open Polynomial

noncomputable section
namespace SemistableCompatibility.LinearFormPowerExponents

variable {F : Type*} [Field F] {T : Type*} [Fintype T]

def prodLinearPow (f : T → F) (m : T → ℕ) : F[X] := ∏ t, (1 + C (f t) * X) ^ m t

theorem eval_prodLinearPow (f : T → F) (m : T → ℕ) (z : F) : (prodLinearPow f m).eval z = ∏ t, (1 + f t * z) ^ m t := by
  simp [prodLinearPow, eval_prod]

theorem zpow_split (x : F) (e : ℤ) : x ^ e = x ^ e.toNat / x ^ (-e).toNat := by
  rcases e with n | n
  · simp
  · show x ^ Int.negSucc n = x ^ (0 : ℕ) / x ^ (n + 1)
    rw [zpow_negSucc, pow_zero, one_div]

theorem prodLinearPow_zero_iff (f : T → F) (hf : Function.Injective f) (h0 : ∀ t, f t ≠ 0) (m : T → ℕ) (t0 : T) :
    (prodLinearPow f m).eval (-(f t0)⁻¹) = 0 ↔ m t0 ≠ 0 := by
  classical
  rw [eval_prodLinearPow, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨t, -, ht⟩
    obtain ⟨h1, h2⟩ := pow_eq_zero_iff'.mp ht
    rw [mul_neg, ← sub_eq_add_neg, sub_eq_zero, eq_comm, mul_inv_eq_one₀ (h0 t0)] at h1
    rwa [hf h1] at h2
  · intro hm
    exact ⟨t0, Finset.mem_univ _, by
      rw [mul_neg, mul_inv_cancel₀ (h0 t0), add_neg_cancel, zero_pow hm]⟩

theorem exps_zero (f : T → F) (hf : Function.Injective f) (h0 : ∀ t, f t ≠ 0) (e : T → ℤ) (S : Set F)
    (hS : S.Infinite) (h : ∀ z ∈ S, ∏ t, (1 + f t * z) ^ e t = 1) (t0 : T) : e t0 = 0 := by
  have key : prodLinearPow f (fun t => (e t).toNat) = prodLinearPow f (fun t => (-e t).toNat) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hS.mono fun z hz => ?_)
    have hz' := h z hz
    simp only [zpow_split _ (e _), Finset.prod_div_distrib] at hz'
    simp only [Set.mem_ofPred_eq, eval_prodLinearPow]
    by_cases hb : ∏ t, (1 + f t * z) ^ (-e t).toNat = 0
    · rw [hb, div_zero] at hz'
      exact absurd hz' zero_ne_one
    · exact (div_eq_one_iff_eq hb).1 hz'
  have a := prodLinearPow_zero_iff f hf h0 (fun t => (e t).toNat) t0
  have b := prodLinearPow_zero_iff f hf h0 (fun t => (-e t).toNat) t0
  rw [key, b] at a
  simp only [ne_eq, Int.toNat_eq_zero] at a
  omega

end SemistableCompatibility.LinearFormPowerExponents

end
end
section

open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SemistableCompatibility.CharacterWeightZero
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La LocalCoefficients.Lift

theorem pow_close {F : Type*} [NormedField F] [IsUltrametricDist F] {u : F} (h : ‖u - 1‖ < 1) (n : ℕ) :
    ‖u ^ n - 1‖ ≤ ‖u - 1‖ := by
  have hu : ‖u‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by simpa using h.ne)
    rw [sub_add_cancel] at this
    rw [this, norm_one, max_eq_right (by simpa using h.le)]
  induction n with
  | zero => simp
  | succ n ih =>
    have e : u ^ (n + 1) - 1 = u ^ n * (u - 1) + (u ^ n - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
    rw [norm_mul, norm_pow, hu, one_pow, one_mul]

theorem char_near {F : Type*} [NormedField F] [IsUltrametricDist F] (c : Fˣ →* ℂˣ) (hc : Continuous c) :
    ∃ δ > 0, ∀ u : Fˣ, ‖(u : F) - 1‖ < δ → c u = 1 := by
  have hU : c ⁻¹' {z | ‖(z : ℂ) - 1‖ < 1} ∈ 𝓝 (1 : Fˣ) :=
    (isOpen_lt (by fun_prop) continuous_const |>.preimage hc).mem_nhds (by simp)
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨min δ 1, lt_min δ0 one_pos, fun u hu => ?_⟩
  have near : ∀ v : Fˣ, ‖(v : F) - 1‖ < min δ 1 → ‖(c v : ℂ) - 1‖ < 1 := fun v hv =>
    hVU (hδ (by rw [Metric.mem_ball, dist_eq_norm]; exact hv.trans_le (min_le_left _ _)))
  have pw : ∀ v : Fˣ, ‖(v : F) - 1‖ < min δ 1 → ∀ n : ℕ, ‖(v ^ n : Fˣ) - (1 : F)‖ < min δ 1 := fun v hv n => by
    rw [Units.val_pow_eq_pow_val]
    exact (pow_close (hv.trans_le (min_le_right _ _)) n).trans_lt hv
  have le1 : ∀ v : Fˣ, ‖(v : F) - 1‖ < min δ 1 → ‖(c v : ℂ)‖ ≤ 1 := fun v hv => by
    by_contra! h
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h).eventually_gt_atTop 2).exists
    have h1 := near _ (pw v hv n)
    have h2 := norm_add_le ((c (v ^ n) : ℂ) - 1) 1
    rw [map_pow, Units.val_pow_eq_pow_val] at h1 h2
    simp only [sub_add_cancel, norm_one, norm_pow] at h2
    linarith
  have hinv : ‖((u⁻¹ : Fˣ) : F) - 1‖ < min δ 1 := by
    have e : ((u⁻¹ : Fˣ) : F) - 1 = -((u⁻¹ : Fˣ) : F) * ((u : F) - 1) := by
      rw [mul_sub, mul_one, neg_mul, Units.inv_mul]; ring
    have hu1 : ‖(u : F)‖ = 1 := by
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (u : F) - 1) (y := 1)
        (by simpa using (hu.trans_le (min_le_right _ _)).ne)
      rw [sub_add_cancel] at this
      rw [this, norm_one, max_eq_right (by simpa using (hu.trans_le (min_le_right _ _)).le)]
    rw [e, norm_mul, norm_neg, Units.val_inv_eq_inv_val, norm_inv, hu1, inv_one, one_mul]
    exact hu
  have n1 : ‖(c u : ℂ)‖ = 1 := by
    refine le_antisymm (le1 u hu) ?_
    have := le1 _ hinv
    rwa [map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (by simp)] at this
  exact Units.ext (AdelicSymplecticBasics.no_small n1 fun n => by
    simpa [map_pow] using near _ (pw u hu n))

theorem norm_one_of_close {F : Type*} [NormedField F] [IsUltrametricDist F] {u : F} (h : ‖u - 1‖ < 1) :
    ‖u‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by simpa using h.ne)
  rw [sub_add_cancel] at this
  rw [this, norm_one, max_eq_right (by simpa using h.le)]

variable {l : ℕ} [Fact l.Prime]

theorem prim (k : Fld) [NumberField k] : ∃ y : k, y ≠ 0 ∧ ∀ σ σ' : k →+* Ql l, σ y = σ' y → σ = σ' := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ k
  have inj := (Field.primitive_element_iff_algHom_eq_of_eval' ℚ (Ql l) (fun x => IsAlgClosed.splits _) α).1 hα
  have key : ∀ σ σ' : k →+* Ql l, σ α = σ' α → σ = σ' := fun σ σ' h => by
    have := @inj σ.toRatAlgHom σ'.toRatAlgHom h
    ext z
    exact congrArg (fun f : k →ₐ[ℚ] Ql l => f z) this
  by_cases h0 : α = 0
  · exact ⟨1, one_ne_zero, fun σ σ' _ => key σ σ' (by simp [h0])⟩
  · exact ⟨α, h0, key⟩

theorem wt_zero_aux (ι : Ql l ≃+* ℂ) (x : Pt) [Fintype (ContinuousLocalEmbedding x l)] (hl : (l : 𝓞 x.k) ∈ x.v.asIdeal)
    (c : x.Kˣ →* ℂˣ) (hc : Continuous c) (e : ContinuousLocalEmbedding x l → ℤ)
    (hi : ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → (c u : ℂ) = ι (∏ τ : ContinuousLocalEmbedding x l, τ.1 u ^ e τ)) (τ : ContinuousLocalEmbedding x l) : e τ = 0 := by
  obtain ⟨δ, δ0, hδ⟩ := char_near c hc
  obtain ⟨y, y0, hy⟩ := prim (l := l) x.k
  have hl' : ‖algebraMap x.k x.K (l : x.k)‖ < 1 := by
    have := Valued.toNormedField.norm_lt_one_iff.2
      ((WeilDeligneTheory.F.val_alg x.v _).trans_lt ((x.v.valuation_lt_one_iff_mem (l : 𝓞 x.k)).2 hl))
    simpa using this
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, ∀ n ≥ N0, ‖algebraMap x.k x.K ((l : x.k) ^ n * y)‖ < min δ 1 := by
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hl').mul_const ‖algebraMap x.k x.K y‖
    rw [zero_mul] at t
    obtain ⟨N0, h⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (lt_min δ0 one_pos)))
    exact ⟨N0, fun n hn => by rw [map_mul, map_pow, norm_mul, norm_pow]; exact h n hn⟩
  let f : ContinuousLocalEmbedding x l → Ql l := fun τ => τ.1 (algebraMap x.k x.K y)
  have finj : Function.Injective f := fun τ τ' h =>
    LB.continuousLocalEmbedding_restrict_injective x (hy (τ.1.comp (algebraMap x.k x.K)) (τ'.1.comp (algebraMap x.k x.K)) h)
  have f0 : ∀ τ, f τ ≠ 0 := fun τ => by
    simp only [f, ne_eq, map_eq_zero]
    exact y0
  have hS : ((fun n : ℕ => (l : Ql l) ^ n) '' Set.Ici N0).Infinite := by
    refine (Set.Ici_infinite N0).image fun m _ n _ h => ?_
    have h' : ((l ^ m : ℕ) : Ql l) = ((l ^ n : ℕ) : Ql l) := by push_cast; exact h
    exact Nat.pow_right_injective (Fact.out : l.Prime).two_le (Nat.cast_injective h')
  refine SemistableCompatibility.LinearFormPowerExponents.exps_zero f finj f0 e _ hS (fun z hz => ?_) τ
  obtain ⟨n, hn, rfl⟩ := hz
  have hc := hN0 n hn
  have close : ‖algebraMap x.k x.K (1 + (l : x.k) ^ n * y) - 1‖ < min δ 1 := by
    rwa [map_add, map_one, add_sub_cancel_left]
  have n1 := norm_one_of_close (close.trans_le (min_le_right _ _))
  let u : x.Kˣ := Units.mk0 _ (norm_ne_zero_iff.1 (n1.symm ▸ one_ne_zero))
  have h1 := hi u n1
  rw [hδ u (close.trans_le (min_le_left _ _))] at h1
  have h2 : (∏ τ : ContinuousLocalEmbedding x l, τ.1 (u : x.K) ^ e τ) = 1 := ι.injective (by rw [← h1, map_one]; rfl)
  refine Eq.trans (Finset.prod_congr rfl fun τ _ => ?_) h2
  congr 1
  simp only [u, Units.val_mk0, map_add, map_one, map_mul, map_pow, map_natCast, f]
  ring

theorem wt_zero {ι : Ql l ≃+* ℂ} {k : Fld} [NumberField k] {ν : G → Ql l} {η : Hecke k} {a : (k →+* ℂ) → ℤ}
    (A : IsAlgebraicHeckeCharOf ι ν η a) (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (hu : ∀ g ∈ Ine P ⊓ Gal k, ν g = 1) (τ : ContinuousLocalEmbedding (ptk k P hP) l) :
    a (ι.toRingHom.comp (τ.1.comp (algebraMap (ptk k P hP).k (ptk k P hP).K))) = 0 := by
  have := Fintype.ofFinite (ContinuousLocalEmbedding (ptk k P hP) l)
  refine wt_zero_aux ι (ptk k P hP) ((WeilDeligneTheory.R.mem_over (ptk k P hP).ov).1 hl) (η.loc _)
    (((heckeAbs k).2 η).2 _).1 (fun τ => a (ι.toRingHom.comp (τ.1.comp (algebraMap (ptk k P hP).k (ptk k P hP).K)))) (fun u hu1 => ?_) τ
  obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj (ptk k P hP) u
  have hw : ν w = 1 := hu _ (mem_inertia_of_norm_recL_eq_one (ptk k P hP) hu1)
  refine (A.lp P hP w).trans ?_
  rw [hw, one_mul]
  exact congrArg ι ((prod_zpow_embeddings_eq_finprod_local_embeddings ι (ptk k P hP) _ a).trans (finprod_eq_prod_of_fintype _))

end SemistableCompatibility.CharacterWeightZero

end
end
section

open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SemistableCompatibility.FrobeniusAbsoluteValue
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La LocalCoefficients.Lift
variable {l : ℕ} [Fact l.Prime]

theorem loc_norm {k : Fld} [NumberField k] (η : Hecke k) {r : ℝ} (hr : ∀ y, ‖(η.χ y : ℂ)‖ = abI y ^ r)
    (P : Ideal Zb) (hP : P.IsMaximal) (w : (ptk k P hP).W) :
    ‖(η.loc (ptk k P hP).v (weilReciprocityMap (ptk k P hP) w) : ℂ)‖ = ((GaloisComparison.qq k P : ℝ) ^ deg k P w) ^ r := by
  rw [(((heckeAbs k).2 η).2 _).2, hr, abs_W LocalCoefficients.wlf.rc]
  rfl

theorem frob_abs {ι : Ql l ≃+* ℂ} {k : Fld} [NumberField k] {ν : G → Ql l} {η : Hecke k} {a : (k →+* ℂ) → ℤ}
    (A : IsAlgebraicHeckeCharOf ι ν η a) {r : ℝ} (hr : ∀ y, ‖(η.χ y : ℂ)‖ = abI y ^ r) (P : Ideal Zb) (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) (hu : ∀ g ∈ Ine P ⊓ Gal k, ν g = 1) (φ : G) (hφ : IsFrob k P φ) :
    ‖ι (ν φ)‖ = (GaloisComparison.qq k P : ℝ) ^ r := by
  have := Fintype.ofFinite (ContinuousLocalEmbedding (ptk k P hP) l)
  let w : (ptk k P hP).W := ⟨φ, mem_weilGroup_of_isFrob hφ⟩
  have hd : deg k P φ = 1 := (weil.ker (ptk k P hP) φ w.2).2.2 hφ
  have e1 : ∏ τ : ContinuousLocalEmbedding (ptk k P hP) l, τ.1 (weilReciprocityMap (ptk k P hP) w) ^
      a (ι.toRingHom.comp (τ.1.comp (algebraMap (ptk k P hP).k (ptk k P hP).K))) = 1 :=
    Finset.prod_eq_one fun τ _ => by rw [SemistableCompatibility.CharacterWeightZero.wt_zero A P hP hl hu τ, zpow_zero]
  have e3 := (prod_zpow_embeddings_eq_finprod_local_embeddings ι (ptk k P hP) (weilReciprocityMap (ptk k P hP) w) a).trans ((finprod_eq_prod_of_fintype _).trans e1)
  have e := (A.lp P hP w).trans (congrArg (fun z => ι (ν w * z)) e3)
  simp only [mul_one] at e
  have := loc_norm η hr P hP w
  rw [e] at this
  rw [this]
  change ((GaloisComparison.qq k P : ℝ) ^ deg k P φ) ^ r = _
  rw [hd, zpow_one]

theorem frob_abs_off {ι : Ql l ≃+* ℂ} {k : Fld} [NumberField k] {ν : G → Ql l} {η : Hecke k} (h : IsGaloisCharacterOfHecke ι η ν)
    {r : ℝ} (hr : ∀ y, ‖(η.χ y : ℂ)‖ = abI y ^ r) (P : Ideal Zb) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (φ : G) (hφ : IsFrob k P φ) : ‖ι (ν φ)‖ = (GaloisComparison.qq k P : ℝ) ^ r := by
  let w : (ptk k P hP).W := ⟨φ, mem_weilGroup_of_isFrob hφ⟩
  have hd : deg k P φ = 1 := (weil.ker (ptk k P hP) φ w.2).2.2 hφ
  have e := h.2 P hP hl w
  have := loc_norm η hr P hP w
  rw [← e] at this
  rw [this]
  change ((GaloisComparison.qq k P : ℝ) ^ deg k P φ) ^ r = _
  rw [hd, zpow_one]

end SemistableCompatibility.FrobeniusAbsoluteValue

end
end
section

open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SemistableCompatibility.MultiplierCharacterPower
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La LocalCoefficients.Lift
variable {p : ℕ} [Fact p.Prime]

def nuPsi (ψ : G → (Ol p)ˣ) (g : G) : Ql p := ((ψ g : Ol p) : Ql p)

theorem c1_nu (ψ : G → (Ol p)ˣ) (g : G) : LocalCoefficients.Lift.c1 (gen (PolarisedDeformation.c1 ψ)) g = nuPsi ψ g := by
  simp [LocalCoefficients.Lift.c1, gen, TensorProductLifting.diagonalCharacters_val₂, nuPsi]

theorem unr_nu {k : Fld} {Q : Ideal Zb} {ψ : G → (Ol p)ˣ} (h : Unram k Q (PolarisedDeformation.c1 ψ)) :
    ∀ g ∈ Ine Q ⊓ Gal k, nuPsi ψ g = 1 := fun g hg => by
  have := congrArg (fun X : GL (Fin 1) (Ol p) => (((X : Matrix (Fin 1) (Fin 1) (Ol p)) 0 0 : Ol p) : Ql p)) (h g hg)
  simpa [TensorProductLifting.diagonalCharacters_val₂, nuPsi] using this

theorem ht_N {K N : Fld} [FiniteDimensional ℚ N] (hKN : K ≤ N) {ψ : G → (Ol p)ˣ}
    (hHT : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∀ j, PadicHodge.Ind j Q →
      PadicHodge.IsHodgeTateLocal (PadicHodge.localGaloisComap j K Q) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 ψ))) : HodgeTateCharacter N (nuPsi ψ) := by
  refine ⟨gen (PolarisedDeformation.c1 ψ), fun g _ => c1_nu ψ g, fun j => ?_⟩
  obtain ⟨Q, hQ⟩ := PadicHodge.exists_P j
  have h := hHT Q (PadicHodge.Ind.max hQ) (LarsenPink.Ind.mem hQ) j hQ
  have e : ∀ k : Fld, PadicHodge.localGaloisComap j k Q = (Gal k).comap (PadicHodge.res j) := fun k =>
    Subgroup.ext fun _ => LarsenPink.mem_localGaloisSubgroup_iff hQ
  have le : PadicHodge.localGaloisComap j N Q ≤ PadicHodge.localGaloisComap j K Q := by
    rw [e N, e K]
    exact fun g hg => Gal_anti hKN hg
  have r := (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws p) (LarsenPink.isOpen_localGaloisSubgroup hQ N) le (X := 1) (ρ := PadicHodge.localPullbackRep j (PolarisedDeformation.c1 ψ))
    (ρ' := PadicHodge.localPullbackRep j (PolarisedDeformation.c1 ψ)) (fun g _ => by simp)).2.2.2.1 h
  rw [e N] at r
  exact r.1

theorem nu_pow {k : Fld} {ν : G → Ql p} (h : IsChr (Gal k) ν) {g : G} (hg : g ∈ Gal k) (n : ℕ) :
    ν (g ^ n) = ν g ^ n := by
  induction n with
  | zero => simpa using h.2.1
  | succ n ih => rw [pow_succ, h.1 _ ((Gal k).pow_mem hg n) _ hg, ih, pow_succ]

theorem core (ι : Ql p ≃+* ℂ) (K N : Fld) (ψ : G → (Ol p)ˣ) (B : Finset ℕ) (P : Ideal Zb)
    (hK : FiniteDimensional ℚ K) (hrep : IsRep (Gal K) (PolarisedDeformation.c1 ψ))
    (hHT : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∀ j, PadicHodge.Ind j Q →
      PadicHodge.IsHodgeTateLocal (PadicHodge.localGaloisComap j K Q) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 ψ)))
    (hUnr : ∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → Unram K Q (PolarisedDeformation.c1 ψ))
    (hP : P.IsMaximal) (hpP : (p : Zb) ∈ P) (hKN : K ≤ N) (hN : FiniteDimensional ℚ N)
    (hUN : Unram N P (PolarisedDeformation.c1 ψ)) (φ : G) (hφ : IsFrob N P φ) :
    ∃ r : ℝ, (∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → (p : Zb) ∉ Q → ∀ φK, IsFrob K Q φK →
      ‖ι (nuPsi ψ φK)‖ = (GaloisComparison.qq K Q : ℝ) ^ r) ∧ ‖ι (nuPsi ψ φ)‖ = (GaloisComparison.qq N P : ℝ) ^ r := by
  have : NumberField N := { to_finiteDimensional := hN }
  have : NumberField K := { to_finiteDimensional := hK }
  have hK' : IsChr (Gal K) (nuPsi ψ) := by
    have := c1_chr hrep
    rwa [show LocalCoefficients.Lift.c1 (gen (PolarisedDeformation.c1 ψ)) = nuPsi ψ from funext (c1_nu ψ)] at this
  have hN' : IsChr (Gal N) (nuPsi ψ) := ⟨fun a ha b hb => hK'.1 a (Gal_anti hKN ha) b (Gal_anti hKN hb), hK'.2.1,
    hK'.2.2.mono (Gal_anti hKN)⟩
  obtain ⟨η, a, A⟩ := exists_algebraicHeckeChar ι hN' (HodgeTateCharacter.la hN' (ht_N hKN hHT))
  obtain ⟨r, hr⟩ := ((heckeAbs N).2 η).1
  refine ⟨r, fun Q hQ hB hpQ φK hφK => ?_, FrobeniusAbsoluteValue.frob_abs A hr P hP hpP (unr_nu hUN) φ hφ⟩
  have := hQ
  obtain ⟨φN, hφN⟩ := WeilDeligneTheory.ex_frob N Q
  have e1 := FrobeniusAbsoluteValue.frob_abs_off A.rc hr Q hQ hpQ φN hφN
  have i := AbelianSurfaceModularity.RankTwoSystemDeterminantField.fr_pow hKN hQ hφK hφN
  have q : GaloisComparison.qq N Q = GaloisComparison.qq K Q ^ AbelianSurfaceModularity.RankTwoSystemDeterminantField.fe K N Q := AbelianSurfaceModularity.RankTwoSystemDeterminantField.qP_eq_qP_pow_fe hKN hQ
  set f := AbelianSurfaceModularity.RankTwoSystemDeterminantField.fe K N Q
  have f0 : f ≠ 0 := by
    intro h0
    have := WeilDeligneTheory.one_lt_residueCard₁₃ N Q
    rw [q, h0, pow_zero] at this
    exact lt_irrefl _ this
  have hpow : nuPsi ψ φN = nuPsi ψ φK ^ f := by
    have m1 : φK ^ f ∈ Gal K := (Gal K).pow_mem hφK.1 f
    have e : φN = φK ^ f * ((φK ^ f)⁻¹ * φN) := by group
    rw [e, hK'.1 _ m1 _ (Subgroup.mem_inf.1 i).2, unr_nu (hUnr Q hQ hB) _ i, mul_one, nu_pow hK' hφK.1]
  have h0 : (0 : ℝ) ≤ GaloisComparison.qq K Q := by positivity
  have key : ((GaloisComparison.qq K Q : ℝ) ^ f) ^ r = ((GaloisComparison.qq K Q : ℝ) ^ r) ^ f := by
    rw [← Real.rpow_natCast ((GaloisComparison.qq K Q : ℝ) ^ r) f, ← Real.rpow_mul h0, ← Real.rpow_natCast,
      ← Real.rpow_mul h0, mul_comm]
  rw [hpow, map_pow, norm_pow, q, Nat.cast_pow, key] at e1
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) f0).1 e1

end SemistableCompatibility.MultiplierCharacterPower

end
end
section

open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SemistableCompatibility.SplitPlaceExistence
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La LocalCoefficients.Lift

theorem ex_spl (k : Fld) (hk : PolarisedDeformation.Fd k) (B : Finset ℕ) (p : ℕ) (hp : p.Prime) :
    ∃ Q : Ideal Zb, Q.IsMaximal ∧ Off B Q ∧ (p : Zb) ∉ Q ∧ PolarisedDeformation.Spl k Q := by
  have cm := hk.1
  have fd : FiniteDimensional ℚ k := cm.fd
  have : FiniteDimensional ℚ (PolarisedDeformation.kp k) :=
    Module.Finite.of_injective (IntermediateField.inclusion cm.le).toLinearMap
      (IntermediateField.inclusion_injective cm.le)
  have : NumberField (PolarisedDeformation.kp k) := { to_finiteDimensional := this }
  have gal : GalOver (PolarisedDeformation.kp k) k := ⟨cm.le, fun g hg h hh => by
    by_cases m : g ∈ Gal k
    · exact (Gal k).mul_mem ((Gal k).mul_mem m hh) ((Gal k).inv_mem m)
    · have m1 : g * h ∉ Gal k := fun e => m (by simpa using (Gal k).mul_mem e ((Gal k).inv_mem hh))
      have m2 : g⁻¹ ∉ Gal k := fun e => m (by simpa using (Gal k).inv_mem e)
      exact cm.two _ ((Gal (PolarisedDeformation.kp k)).mul_mem hg (Gal_anti cm.le hh)) _ ((Gal (PolarisedDeformation.kp k)).inv_mem hg) m1 m2⟩
  obtain ⟨Q, hQ, hQB, -, φ0, hφ0, hφk⟩ := LocalCoefficients.wlf.cheb (PolarisedDeformation.kp k) k fd gal 1 (one_mem _)
    (insert p (B.filter Nat.Prime)) (fun q hq => by
      rcases Finset.mem_insert.1 hq with rfl | h
      · exact hp
      · exact (Finset.mem_filter.1 h).2)
  have := hQ
  have hφ : φ0 ∈ Gal k := by simpa using (Gal k).inv_mem hφk
  refine ⟨Q, hQ, fun q hq hq' => hQB q (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hq, hq'⟩)),
    hQB p (Finset.mem_insert_self _ _), ?_⟩
  exact SolubleTowers.ImaginaryQuadraticFields.cof_good cm.le ⟨φ0, hφ0.1⟩ hφ0 (cm.unr Q hQ) (F := 1) (D := 1) (by simpa using hφ)
    (by simpa using hφ) (Nat.coprime_one_left 1) gal

theorem ex_off (K : Fld) (hK : FiniteDimensional ℚ K) (B : Finset ℕ) (p : ℕ) (hp : p.Prime) :
    ∃ Q : Ideal Zb, Q.IsMaximal ∧ Off B Q ∧ (p : Zb) ∉ Q := by
  have gal : GalOver K K := ⟨le_rfl, fun g hg h hh =>
    (Gal K).mul_mem ((Gal K).mul_mem hg hh) ((Gal K).inv_mem hg)⟩
  obtain ⟨Q, hQ, hQB, -⟩ := LocalCoefficients.wlf.cheb K K hK gal 1 (one_mem _)
    (insert p (B.filter Nat.Prime)) (fun q hq => by
      rcases Finset.mem_insert.1 hq with rfl | h
      · exact hp
      · exact (Finset.mem_filter.1 h).2)
  exact ⟨Q, hQ, fun q hq hq' => hQB q (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hq, hq'⟩)),
    hQB p (Finset.mem_insert_self _ _)⟩

theorem rpow_inj {q : ℝ} (hq : 1 < q) {r t : ℝ} (h : q ^ r = q ^ t) : r = t :=
  le_antisymm ((Real.rpow_le_rpow_left_iff hq).1 h.le) ((Real.rpow_le_rpow_left_iff hq).1 h.ge)

end SemistableCompatibility.SplitPlaceExistence

namespace SemistableCompatibility
open CharactersWithLocalConditions AutomorphyLiftingStatement SemistableCompatibility.MultiplierCharacterPower SemistableCompatibility.SplitPlaceExistence

theorem characterStatementSplitPlaces_of : SemistableCompatibility.T.CharacterStatementSplitPlaces := by
  intro p _ ι k K N ψ t B P hK hkK hk hrep hHT hUnr hFr hP hpP hKN hN hUN φ hφ
  obtain ⟨r, hgood, hfin⟩ := core ι K N ψ B P hK hrep hHT hUnr hP hpP hKN hN hUN φ hφ
  obtain ⟨Q, hQ, hQB, hpQ, hs⟩ := ex_spl k hk B p Fact.out
  have := hQ
  obtain ⟨φK, hφK⟩ := WeilDeligneTheory.ex_frob K Q
  have e := (hgood Q hQ hQB hpQ φK hφK).symm.trans (hFr Q hQ hQB hs φK hφK)
  rw [← rpow_inj (by exact_mod_cast WeilDeligneTheory.one_lt_residueCard₁₃ K Q) e]
  exact hfin

theorem characterStatementSplitPlacesSign_of : SemistableCompatibility.T.CharacterStatementSplitPlacesSign := by
  intro p _ ι k K N ψ t B P hK hkK hk hrep hHT hUnr hFr hP hpP hKN hN hUN φ hφ
  obtain ⟨r, hgood, hfin⟩ := core ι K N ψ B P hK hrep hHT hUnr hP hpP hKN hN hUN φ hφ
  obtain ⟨Q, hQ, hQB, hpQ, hs⟩ := ex_spl k hk B p Fact.out
  have := hQ
  obtain ⟨φK, hφK⟩ := WeilDeligneTheory.ex_frob K Q
  have q1 : 1 < (GaloisComparison.qq K Q : ℝ) := by exact_mod_cast WeilDeligneTheory.one_lt_residueCard₁₃ K Q
  rcases hFr Q hQ hQB hs φK hφK with e | e
  · left
    rw [← rpow_inj q1 ((hgood Q hQ hQB hpQ φK hφK).symm.trans e)]
    exact hfin
  · right
    rw [← rpow_inj q1 ((hgood Q hQ hQB hpQ φK hφK).symm.trans e)]
    exact hfin

theorem gLu_of : SemistableCompatibility.T.GLu := by
  intro p _ ι K N ψ t B P hK hrep hHT hFr hP hpP hKN hN hUN φ hφ
  obtain ⟨r, hgood, hfin⟩ := core ι K N ψ B P hK hrep hHT (fun Q hQ hB => (hFr Q hQ hB).1) hP hpP hKN hN hUN φ hφ
  obtain ⟨Q, hQ, hQB, hpQ⟩ := ex_off K hK B p Fact.out
  have := hQ
  obtain ⟨φK, hφK⟩ := WeilDeligneTheory.ex_frob K Q
  have e := (hgood Q hQ hQB hpQ φK hφK).symm.trans ((hFr Q hQ hQB).2 φK hφK)
  rw [← rpow_inj (by exact_mod_cast WeilDeligneTheory.one_lt_residueCard₁₃ K Q) e]
  exact hfin

end SemistableCompatibility

end
end
