import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.TangentInjectivity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.DualModulePairing
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.LinearFactorResultants
import Gln.Reciprocity.RegularWeight.GaloisCohomology.CentralExtensions.GaloisFixedElement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.RepeatedRootDiscriminant
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.RealPlaceTangentBound
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.TangentBound
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.AntidiagonalInvolutions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.TangentDimensionBound
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.TangentVectorBounded
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A : CompleteNoetherianLocalAlgebra E} {I : Ideal A.R} {y : Pt A}
  {δ : A.R →ₗ[OE E] Ql l}

theorem norm_coe_integer_le_one₉ (y : Pt A) (o : OE E) : ‖(o : Ql l)‖ ≤ 1 := by
  have := LocalLiftingRing.pt_le A y (algebraMap (OE E) A.R o)
  rwa [y.commutes] at this

theorem d_one (h : δ ∈ Tan A I y) : δ 1 = 0 := by
  have e := h.1 1 1
  simp only [mul_one, map_one, one_mul] at e
  linear_combination -e

theorem d_alg (h : δ ∈ Tan A I y) (o : OE E) : δ (algebraMap (OE E) A.R o) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, d_one h, smul_zero]

theorem d_span (h : δ ∈ Tan A I y) (s : Set A.R) (C : ℝ) (hs : ∀ g ∈ s, ‖δ g‖ ≤ C)
    (hy : ∀ g ∈ s, y g = 0) (hC : 0 ≤ C) : ∀ x ∈ Ideal.span s, ‖δ x‖ ≤ C ∧ y x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨hs x hx, hy x hx⟩
  | zero => simp [hC]
  | add x z _ _ h1 h2 =>
    refine ⟨?_, by simp [h1.2, h2.2]⟩
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.1 h2.1)
  | smul a x _ hx =>
    refine ⟨?_, by simp [hx.2]⟩
    rw [smul_eq_mul, h.1, hx.2, zero_mul, add_zero, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (LocalLiftingRing.pt_le A y a)).trans hx.1

theorem d_bdd (fd : FiniteDimensional ℚ_[l] E) (h : δ ∈ Tan A I y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖δ x‖ ≤ C := by
  obtain ⟨s, hs⟩ := (RingHom.ker (y : A.R →+* Ql l)).fg_of_isNoetherianRing
  have := PolarisedDeformation.ca1.fin_pt fd A y
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := OE E) (M := y.range)
  choose b hb using fun u : y.range => (AlgHom.mem_range y).1 u.2
  set C0 := 1 + ∑ g ∈ s, ‖δ g‖ with hC0
  have hC0p : 0 < C0 := by positivity
  set C := C0 + ∑ u ∈ t, ‖δ (b u)‖ with hCd
  have hC1 : C0 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, by positivity, fun x => ?_⟩
  have hC : ∀ g ∈ (s : Set A.R), ‖δ g‖ ≤ C0 := fun g hg => by
    have : ‖δ g‖ ≤ ∑ g ∈ s, ‖δ g‖ :=
      Finset.single_le_sum (f := fun g => ‖δ g‖) (fun _ _ => norm_nonneg _) hg
    linarith
  have hy : ∀ g ∈ (s : Set A.R), y g = 0 := fun g hg => by
    have : g ∈ Ideal.span (s : Set A.R) := Ideal.subset_span hg
    rw [hs] at this; exact this
  have hxm : (⟨y x, x, rfl⟩ : y.range) ∈ Submodule.span (OE E) (t : Set y.range) := by
    rw [ht]; trivial
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hxm
  set z := ∑ u ∈ t, c u • b u with hz
  have hyz : y z = y x := by
    have e := congrArg Subtype.val hc
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at e
    rw [hz, map_sum, ← e]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, hb u]
  have hr : x - z ∈ Ideal.span (s : Set A.R) := by
    rw [hs, RingHom.mem_ker]; simp [hyz]
  have h1 := (d_span h _ _ hC hy hC0p.le _ hr).1
  have h2 : ‖δ z‖ ≤ C := by
    rw [hz, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun u hu => ?_
    rw [map_smul, Subring.smul_def, smul_eq_mul, norm_mul]
    have : ‖δ (b u)‖ ≤ ∑ u ∈ t, ‖δ (b u)‖ :=
      Finset.single_le_sum (f := fun u => ‖δ (b u)‖) (fun _ _ => norm_nonneg _) hu
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_coe_integer_le_one₉ y _)).trans (by linarith)
  have e : x = (x - z) + z := by ring
  rw [e, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans hC1) h2)

theorem d_pow (fd : FiniteDimensional ℚ_[l] E) (h : δ ∈ Tan A I y) : ∃ C : ℝ, 0 < C ∧ ∃ c < (1 : ℝ),
    0 ≤ c ∧ ∀ K : ℕ, ∀ x ∈ maximalIdeal A.R ^ (K + 1), ‖δ x‖ ≤ C * c ^ K := by
  obtain ⟨C, hC, hB⟩ := d_bdd fd h
  obtain ⟨c, h1, h0, hc⟩ := LocalLiftingRing.pt_pow A y
  refine ⟨C, hC, c, h1, h0, fun K => ?_⟩
  induction K with
  | zero => intro x _; simpa using hB x
  | succ K ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [h.1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        calc ‖y a‖ * ‖δ b‖ ≤ c ^ (K + 1) * C :=
              mul_le_mul (hc (K + 1) a ha) (hB b) (norm_nonneg _) (by positivity)
          _ = C * c ^ (K + 1) := by ring
      · rw [norm_mul]
        have e1 : ‖y b‖ ≤ c := by simpa using hc 1 b (by simpa using hb)
        calc ‖y b‖ * ‖δ a‖ ≤ c * (C * c ^ K) := mul_le_mul e1 (ih a ha) (norm_nonneg _) h0
          _ = C * c ^ (K + 1) := by ring
    · rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

theorem d_mul {n : Type} [Fintype n] (h : δ ∈ Tan A I y) (M N : Matrix n n A.R) :
    (M * N).map δ = M.map δ * N.map y + M.map y * N.map δ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, h.1,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem p_mul {n : Type} [Fintype n] (y : Pt A) (M N : Matrix n n A.R) :
    (M * N).map y = M.map y * N.map y := by
  ext i j; simp [Matrix.mul_apply, map_sum]

theorem one_map_eq_zero_of_mem_tangent {n : Type} [DecidableEq n] (h : δ ∈ Tan A I y) : (1 : Matrix n n A.R).map δ = 0 := by
  ext i j; by_cases e : i = j <;> simp [e, d_one h]

theorem map_point_one_matrix {n : Type} [DecidableEq n] (y : Pt A) : (1 : Matrix n n A.R).map y = 1 :=
  Matrix.map_one _ (map_zero y) (map_one y)

end FramedDeformation.TangentVectorBounded
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.TameDerivationVanishing
open FramedDeformation.MatrixReductionEllPower FramedDeformation.InertiaDecompositionReduction FramedDeformation.TangentVectorBounded
variable {l n : ℕ} [Fact l.Prime] {E : Cf l} {R : CompleteNoetherianLocalAlgebra E} {k : Fld} {P : Ideal Zb} {ρ : Rep n R.R}
  {𝔭 : Ideal R.R} {y : Pt R} {δ : R.R →ₗ[OE E] Ql l}

theorem small_zero {x : Ql l} {C c : ℝ} (hC : 0 < C) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (h : ∀ K : ℕ, ‖x‖ ≤ C * c ^ K) : x = 0 := by
  by_contra hx
  have hx' : 0 < ‖x‖ / C := div_pos (norm_pos_iff.2 hx) hC
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hx' hc1
  have := h K
  rw [lt_div_iff₀ hC] at hK
  linarith

def TangentVanishingSubgroup (hh : IsHom (AutomorphyLiftingStatement.loc k P) ρ) (hδ : δ ∈ Tan R 𝔭 y) : Subgroup G where
  carrier := {g | g ∈ AutomorphyLiftingStatement.loc k P ∧ (ρ g).val.map δ = 0}
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [hh a ha.1 b hb.1, Units.val_mul, d_mul hδ, ha.2, hb.2, zero_mul, mul_zero, add_zero]⟩
  one_mem' := ⟨one_mem _, by rw [hh.one, Units.val_one, one_map_eq_zero_of_mem_tangent hδ]⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    rw [hh.inv ha.1]
    have e1 := d_mul hδ ((ρ a)⁻¹).val (ρ a).val
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_map_eq_zero_of_mem_tangent hδ, ha.2, mul_zero, add_zero] at e1
    have e2 : (ρ a).val.map y * ((ρ a)⁻¹).val.map y = 1 := by
      rw [← p_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_point_one_matrix]
    calc ((ρ a)⁻¹).val.map δ = ((ρ a)⁻¹).val.map δ * ((ρ a).val.map y * ((ρ a)⁻¹).val.map y) := by
          rw [e2, mul_one]
      _ = 0 := by rw [← mul_assoc, ← e1, zero_mul]⟩

theorem ent_zero (fd : FiniteDimensional ℚ_[l] E) (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal)
    (h : Hy k P ρ 𝔭) (hδ : δ ∈ Tan R 𝔭 y) {τ φ : G} (hτ : TameGen l k P τ) (hφ : IsFrob k P φ)
    (h0 : ∀ i j, δ ((ρ φ).val i j) = 0 ∧ δ ((ρ τ).val i j) = 0) {g : G} (hg : g ∈ AutomorphyLiftingStatement.loc k P)
    (i j : Fin n) : δ ((ρ g).val i j) = 0 := by
  obtain ⟨C, hC, c, hc1, hc0, hb⟩ := d_pow fd hδ
  have hφZ : φ ∈ TangentVanishingSubgroup h.hom hδ := ⟨frob_loc hP hφ, by ext a b; exact (h0 a b).1⟩
  have hτZ : τ ∈ TangentVanishingSubgroup h.hom hδ := ⟨FramedDeformation.InertiaDecompositionReduction.inertia_inf_gal_le_decomposition₂ hτ.1, by ext a b; exact (h0 a b).2⟩
  refine small_zero hC hc0 hc1 fun K => ?_
  obtain ⟨z, a, e⟩ := exists_reductionModIdeal_eq_tameGen_zpow_mul_frob_pow hk hP h hτ hφ (K + 1) hg
  have hZ : τ ^ z * φ ^ a ∈ TangentVanishingSubgroup h.hom hδ := mul_mem (zpow_mem hτZ z) (pow_mem hφZ a)
  obtain ⟨p, hp, e', he, hs⟩ := Submodule.mem_sup.1 (sub_mem_of_reductionModIdeal_eq e i j)
  have key : (ρ g).val i j = (ρ (τ ^ z * φ ^ a)).val i j + p + e' := by
    rw [add_assoc, hs]; ring
  have h1 : δ ((ρ (τ ^ z * φ ^ a)).val i j) = 0 := by
    have := congrFun (congrFun hZ.2 i) j
    simpa using this
  rw [key, map_add, map_add, h1, hδ.2 p hp, zero_add, zero_add]
  exact hb K e' he

theorem adj_zero (fd : FiniteDimensional ℚ_[l] E) (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal)
    (h : Hy k P ρ 𝔭) (hδ : δ ∈ Tan R 𝔭 y) {τ φ : G} (hτ : TameGen l k P τ) (hφ : IsFrob k P φ)
    (h0 : ∀ i j, δ ((ρ φ).val i j) = 0 ∧ δ ((ρ τ).val i j) = 0) :
    ∀ a ∈ Algebra.adjoin (OE E) {e : R.R | ∃ g ∈ AutomorphyLiftingStatement.loc k P, ∃ i j, e = (ρ g).val i j}, δ a = 0 := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, hg, i, j, rfl⟩ := hx
    exact ent_zero fd hk hP h hδ hτ hφ h0 hg i j
  | algebraMap o => exact d_alg hδ o
  | add x z _ _ hx hz => rw [map_add, hx, hz, add_zero]
  | mul x z _ _ hx hz => rw [hδ.1, hx, hz, mul_zero, mul_zero, add_zero]

theorem unipotentLiftsAreTame₂ : FramedDeformation.IwahoriSelfPatching.T.UnipotentLiftsAreTame := by
  intro l n _ E k P ρb R ρ 𝔭 φ hk hP hl fd hU h𝔭 huni hφ
  have h : Hy k P ρ 𝔭 := ⟨hU.1.hom, hU.1.cont, huni⟩
  obtain ⟨τ, hτ⟩ := FramedDeformation.tameEx_holds l k P Fact.out hk hP hl
  refine ⟨τ, Nat.card (𝓞 k ⧸ P.under (𝓞 k)), hτ.1, two_le_q hk hP, fun i j => ?_, ?_⟩
  · refine FramedDeformation.UnipotentEllPowerOrder.krull 𝔭 h𝔭 _ fun K => ?_
    have e := reductionModIdeal_frob_mul_tameGen hP hl h hτ.1 hφ K
    have hφH := frob_loc hP hφ
    have hτH : τ ∈ AutomorphyLiftingStatement.loc k P := FramedDeformation.InertiaDecompositionReduction.inertia_inf_gal_le_decomposition₂ hτ.1
    have hf := isHom_reductionModIdeal (I := SupMaximalIdealPow 𝔭 K) h.hom
    rw [← hf _ hφH _ hτH, ← hf.pow hτH, ← hf _ (pow_mem hτH _) _ hφH] at e
    have := sub_mem_of_reductionModIdeal_eq e i j
    rw [h.hom _ hφH _ hτH, h.hom _ (pow_mem hτH _) _ hφH, h.hom.pow hτH] at this
    rw [Matrix.sub_apply]; exact this
  · intro y hy δ hδ h0
    have hcl : IsClosed (AutomorphyLiftingStatement.loc k P : Set G) := (LocalLiftingRing.goodLoc l k P Fact.out hk hP).1
    have hA := adj_zero fd hk hP h hδ hτ hφ h0
    obtain ⟨C, hC, c, hc1, hc0, hb⟩ := d_pow fd hδ
    refine LinearMap.ext fun r => small_zero hC hc0 hc1 fun K => ?_
    obtain ⟨a, ha, hr⟩ := (LocalLiftingRing.extendedUniversalProperty_holds l n E (AutomorphyLiftingStatement.loc k P) ρb R ρ fd hcl hU).1 r (K + 1)
    have e : r = a + (r - a) := by ring
    rw [e, map_add, hA a ha, zero_add]
    simpa using hb K _ hr

end FramedDeformation.TameDerivationVanishing
end
end
section

open Polynomial
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation.SeparableOfDiscriminant

theorem sep_of_discr {F : Type} [Field F] {f : F[X]} (hm : f.Monic) (hd : f.discr ≠ 0) :
    f.Separable := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
  · rw [hm.natDegree_eq_zero] at h0
    rw [h0]; exact Polynomial.separable_one
  have hdeg : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.1 h0
  have hr := Polynomial.resultant_deriv hdeg
  have hr0 : f.resultant (Polynomial.derivative f) f.natDegree (f.natDegree - 1) ≠ 0 := by
    rw [hr, hm.leadingCoeff, mul_one]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hd
  obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f (Polynomial.derivative f)
    (m := f.natDegree) (n := f.natDegree - 1) le_rfl (Polynomial.natDegree_derivative_le f)
    (Or.inl h0.ne')
  refine ⟨C (f.resultant (Polynomial.derivative f) f.natDegree (f.natDegree - 1))⁻¹ * p,
    C (f.resultant (Polynomial.derivative f) f.natDegree (f.natDegree - 1))⁻¹ * q, ?_⟩
  calc _ = C (f.resultant (Polynomial.derivative f) f.natDegree (f.natDegree - 1))⁻¹ *
        (f * p + Polynomial.derivative f * q) := by ring
    _ = 1 := by rw [e, ← C_mul, inv_mul_cancel₀ hr0, C_1]

theorem sep_inv {K : Type} [Field K] [IsAlgClosed K] {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (hM : IsUnit M) (h : M.charpoly.Separable) : M⁻¹.charpoly.Separable := by
  rw [FramedDeformation.CharpolyInverseLinearFactors.charpoly_inv_lin M hM]
  have h1 : (M.charpoly.roots.map fun a => a⁻¹).Nodup :=
    (nodup_roots h).map inv_injective
  have hne : FramedDeformation.LinearFactorReversal.lin (M.charpoly.roots.map fun a => a⁻¹) ≠ 0 :=
    (monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a).ne_zero
  have hr : (FramedDeformation.LinearFactorReversal.lin (M.charpoly.roots.map fun a => a⁻¹)).roots =
      M.charpoly.roots.map fun a => a⁻¹ := roots_multiset_prod_X_sub_C _
  rw [← hr] at h1
  exact (nodup_roots_iff_of_splits hne (IsAlgClosed.splits _)).1 h1

theorem disc_inv {A : Type} [CommRing A] [IsDomain A] [CharZero A] {m : ℕ} (hm : 0 < m)
    (M N : Matrix (Fin m) (Fin m) A) (hMN : M * N = 1) (h : M.charpoly.discr = 0) :
    N.charpoly.discr = 0 := by
  by_contra hN
  let K := AlgebraicClosure (FractionRing A)
  let f : A →+* K := algebraMap A K
  have hf : Function.Injective f := by
    change Function.Injective ((algebraMap (FractionRing A) K).comp (algebraMap A (FractionRing A)))
    exact (algebraMap (FractionRing A) K).injective.comp (IsFractionRing.injective A (FractionRing A))
  have : CharZero K := charZero_of_injective_algebraMap hf
  have hMN' : M.map f * N.map f = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, hMN, map_one]
  have hdeg : ∀ X : Matrix (Fin m) (Fin m) A, 0 < X.charpoly.natDegree := fun X => by
    rw [Matrix.charpoly_natDegree_eq_dim]; simpa using hm
  have dK : ∀ X : Matrix (Fin m) (Fin m) A, (X.map f).charpoly.discr = f X.charpoly.discr := fun X => by
    rw [Matrix.charpoly_map, NormFunctor.RepeatedRootDiscriminant.discr_map f _ (Matrix.charpoly_monic X) (hdeg X)]
  have hNK : (N.map f).charpoly.discr ≠ 0 := by
    rw [dK]; exact fun e => hN (hf (by rw [e, map_zero]))
  have hu : IsUnit (N.map f) := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse hMN')
  have hinv : (N.map f)⁻¹ = M.map f := Matrix.inv_eq_left_inv hMN'
  have s1 := sep_inv (N.map f) hu (sep_of_discr (Matrix.charpoly_monic _) hNK)
  rw [hinv] at s1
  have := FramedDeformation.LpPiA.discr_ne hm (M.map f) s1
  rw [dK, h, map_zero] at this
  exact this rfl

theorem cz {l : ℕ} [Fact l.Prime] {E : Cf l} (R : CompleteNoetherianLocalAlgebra E) (𝔭 : Ideal R.R) [h𝔭 : 𝔭.IsPrime]
    (hl : (l : R.R) ∉ 𝔭) : CharZero (R.R ⧸ 𝔭) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra hn0
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 l (Fact.out : l.Prime).ne_one
  have hn' : (l : R.R) ^ a * u ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa using hn
  rcases h𝔭.mem_or_mem hn' with h1 | h1
  · exact hl (h𝔭.mem_of_pow_mem a h1)
  · have hn1 : ‖((u : ℕ) : Ql l)‖ = 1 := FramedDeformation.LocalTameRelation.norm_nat_one hu
    have h0 : ((u : ℕ) : Ql l) ≠ 0 := fun e => by rw [e, norm_zero] at hn1; exact zero_ne_one hn1
    have hE : ((u : ℕ) : Ql l)⁻¹ ∈ E := inv_mem (natCast_mem E u)
    have hO : ((u : ℕ) : Ql l)⁻¹ ∈ Ol l := (FramedDeformation.IntegralIdealReduction.mem_integers_iff_norm _).2 (by rw [norm_inv, hn1, inv_one])
    let v : OE E := ⟨((u : ℕ) : Ql l)⁻¹, hE, hO⟩
    have hv : (u : OE E) * v = 1 := Subtype.ext (by simp [v, mul_inv_cancel₀ h0])
    have hunit : IsUnit (u : R.R) := by
      have := (IsUnit.of_mul_eq_one _ hv).map (algebraMap (OE E) R.R)
      simpa using this
    exact h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 hunit)

end FramedDeformation.SeparableOfDiscriminant
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.DerivationQuotientDescent
variable {l n : ℕ} [Fact l.Prime] {E : Cf l} {R : CompleteNoetherianLocalAlgebra E} {𝔭 : Ideal R.R}

def tangentVectorOnQuotient (𝔭 : Ideal R.R) (δ : R.R →ₗ[OE E] Ql l) (a : R.R ⧸ 𝔭) : Ql l :=
  δ (Function.surjInv Ideal.Quotient.mk_surjective a)

theorem tangentVectorOnQuotient_mk {δ : R.R →ₗ[OE E] Ql l} (h : ∀ a ∈ 𝔭, δ a = 0) (r : R.R) :
    tangentVectorOnQuotient 𝔭 δ (Ideal.Quotient.mk 𝔭 r) = δ r := by
  have e : Ideal.Quotient.mk 𝔭 (Function.surjInv Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk 𝔭 r)) = Ideal.Quotient.mk 𝔭 r :=
    Function.surjInv_eq (f := Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective _
  have h1 := h _ (Ideal.Quotient.eq.1 e)
  rw [map_sub, sub_eq_zero] at h1
  exact h1

def dq (𝔭 : Ideal R.R) (δ : R.R →ₗ[OE E] Ql l) (h : ∀ a ∈ 𝔭, δ a = 0) : (R.R ⧸ 𝔭) →ₗ[OE E] Ql l where
  toFun := tangentVectorOnQuotient 𝔭 δ
  map_add' a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, tangentVectorOnQuotient_mk h, tangentVectorOnQuotient_mk h, tangentVectorOnQuotient_mk h, map_add]
  map_smul' o a := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have e : o • Ideal.Quotient.mk 𝔭 a = Ideal.Quotient.mk 𝔭 (o • a) := by
      rw [← Ideal.Quotient.mkₐ_eq_mk (OE E), map_smul]
    rw [e, tangentVectorOnQuotient_mk h, tangentVectorOnQuotient_mk h, map_smul, RingHom.id_apply]

theorem quotientLinearMap_mk {δ : R.R →ₗ[OE E] Ql l} (h : ∀ a ∈ 𝔭, δ a = 0) (r : R.R) :
    dq 𝔭 δ h (Ideal.Quotient.mk 𝔭 r) = δ r := tangentVectorOnQuotient_mk h r

theorem der_dq {y : Pt R} (hy : 𝔭 ≤ RingHom.ker y) {δ : R.R →ₗ[OE E] Ql l} (hδ : δ ∈ Tan R 𝔭 y) :
    FramedDeformation.IwahoriSelfPatching.T.Der (Ideal.Quotient.liftₐ 𝔭 y fun a ha => RingHom.mem_ker.1 (hy ha)) (dq 𝔭 δ hδ.2) := fun a b => by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, quotientLinearMap_mk, quotientLinearMap_mk, quotientLinearMap_mk, hδ.1]
  rfl

theorem mat_zero {M : Matrix (Fin n) (Fin n) R.R} (h : ∀ i j, M i j ∈ 𝔭) :
    RingHom.mapMatrix (Ideal.Quotient.mk 𝔭) M = 0 := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact h i j

theorem dsc {M : Matrix (Fin n) (Fin n) R.R} (hn : 0 < n) [𝔭.IsPrime] :
    (M.map (Ideal.Quotient.mk 𝔭)).charpoly.discr = Ideal.Quotient.mk 𝔭 M.charpoly.discr := by
  rw [Matrix.charpoly_map, NormFunctor.RepeatedRootDiscriminant.discr_map _ _ (Matrix.charpoly_monic M)
    (by rw [Matrix.charpoly_natDegree_eq_dim]; simpa using hn)]

end FramedDeformation.DerivationQuotientDescent
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.IwahoriTangentDimension
open FramedDeformation.DerivationQuotientDescent
variable {l n : ℕ} [Fact l.Prime] {E : Cf l} {R : CompleteNoetherianLocalAlgebra E} {𝔭 : Ideal R.R}

theorem core (hA : FramedDeformation.IwahoriSelfPatching.T.AlgTan) (hT : FramedDeformation.IwahoriSelfPatching.T.UnipotentLiftsAreTame) {k : Fld} {P : Ideal Zb} {ρb : Rep n (kl l)}
    {ρ : Rep n R.R} (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (fd : FiniteDimensional ℚ_[l] E) (hn : 0 < n) (hU : IsUniv E (AutomorphyLiftingStatement.loc k P) ρb R ρ)
    (h𝔭 : 𝔭.IsPrime) (hl𝔭 : (l : R.R) ∉ 𝔭)
    (huni : ∀ s ∈ Ine P ⊓ Gal k, ∀ i j, (((ρ s).val - 1) ^ n) i j ∈ 𝔭) {ψ : G} (hψ : IsFrob k P ψ)
    (e : ℕ) (he : n ^ 2 ≤ e ∨ ((ρ ψ).val.charpoly.discr ∈ 𝔭 ∧ n ^ 2 - 1 ≤ e)) :
    quotientKrullDim R (𝔭 ⊔ lam R) ≤ e := by
  obtain ⟨τ, q, hτ, hq, hrel, hinj⟩ := hT l n E k P ρb R ρ 𝔭 ψ hk hP hl fd hU h𝔭.ne_top huni hψ
  set U := RingHom.mapMatrix (Ideal.Quotient.mk 𝔭) (ρ τ).val with hUd
  set Φ := RingHom.mapMatrix (Ideal.Quotient.mk 𝔭) (ρ ψ).val with hΦd
  have hU1 : (U - 1) ^ n = 0 := by
    rw [hUd, ← map_one (RingHom.mapMatrix (Ideal.Quotient.mk 𝔭)), ← map_sub, ← map_pow]
    exact mat_zero (huni τ hτ)
  have hrelA : Φ * U = U ^ q * Φ := by
    have := mat_zero hrel
    rw [map_sub, map_mul, map_mul, map_pow, sub_eq_zero] at this
    exact this
  have hdet : Φ.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 ((ρ ψ).isUnit.map (RingHom.mapMatrix (Ideal.Quotient.mk 𝔭)))).ne_zero
  have hlA : ((l : ℕ) : R.R ⧸ 𝔭) ≠ 0 := by
    rw [← map_natCast (Ideal.Quotient.mk 𝔭)]
    exact fun e => hl𝔭 (Ideal.Quotient.eq_zero_iff_mem.1 e)
  obtain ⟨s, hs0, hs⟩ := hA l E (R.R ⧸ 𝔭) n q U Φ hlA fd hn hq hU1 hrelA hdet
  obtain ⟨s₀, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hs₀ : s₀ ∉ 𝔭 := fun h => hs0 (Ideal.Quotient.eq_zero_iff_mem.2 h)
  obtain ⟨y, hy, hys⟩ := (LocalLiftingRing.dens l E R fd).1 𝔭 h𝔭 hl𝔭 s₀ hs₀
  obtain ⟨W, hW, hW1, hW2⟩ := hs (Ideal.Quotient.liftₐ 𝔭 y fun a ha => RingHom.mem_ker.1 (hy ha)) hys
  let L : Tan R 𝔭 y →ₗ[Ql l] Matrix (Fin n) (Fin n) (Ql l) × Matrix (Fin n) (Fin n) (Ql l) :=
    { toFun := fun δ => ((ρ τ).val.map δ.1, (ρ ψ).val.map δ.1)
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun c a => by ext <;> simp }
  have hLW : ∀ δ, L δ ∈ W := fun δ => by
    have := hW (dq 𝔭 δ.1 δ.2.2) (der_dq hy δ.2)
    convert this using 2 <;> ext i j <;> simp [L, hUd, hΦd, quotientLinearMap_mk]
  have hLinj : Function.Injective (L.codRestrict W hLW) := by
    intro a b hab
    have h1 := congrArg Subtype.val hab
    simp only [LinearMap.codRestrict_apply] at h1
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    have hz := hinj y hy (a.1 - b.1) (sub_mem a.2 b.2) fun i j => by
      have e2 := congrFun (congrFun h2 i) j
      have e3 := congrFun (congrFun h3 i) j
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply] at e2 e3
      simp [e2, e3]
    exact Subtype.ext (sub_eq_zero.1 hz)
  have hfin := (PolarisedDeformation.C.tanDim l E R 𝔭 y e fd hy).1
  have hle := LinearMap.finrank_le_finrank_of_injective hLinj
  have hTe : Module.finrank (Ql l) (Tan R 𝔭 y) ≤ e := by
    rcases he with he | ⟨hd, he⟩
    · exact hle.trans (hW1.trans he)
    · refine hle.trans ((hW2 ?_).trans he)
      rw [hΦd, RingHom.mapMatrix_apply, dsc hn, Ideal.Quotient.eq_zero_iff_mem]
      exact hd
  exact ((PolarisedDeformation.C.tanDim l E R 𝔭 y e fd hy).2.1 hTe 𝔭 h𝔭 le_rfl hy).2

theorem unipotentLiftDimensionBound_of_tame (hA : FramedDeformation.IwahoriSelfPatching.T.AlgTan) (hT : FramedDeformation.IwahoriSelfPatching.T.UnipotentLiftsAreTame) : FramedDeformation.IwahoriSelfPatching.T.UnipotentLiftDimensionBound := by
  intro l n _ E k P ρb R ρ 𝔭 hk hP hl fd hn hU h𝔭 hl𝔭 huni
  have := hP
  have := CharactersWithLocalConditions.nf k
  obtain ⟨φ₀, hφ₀⟩ := CharactersWithLocalConditions.exists_frob k P
  refine ⟨core hA hT hk hP hl fd hn hU h𝔭 hl𝔭 huni hφ₀ _ (Or.inl le_rfl), fun φ hφ hd => ?_⟩
  rcases hφ with hφ | hφ
  · exact core hA hT hk hP hl fd hn hU h𝔭 hl𝔭 huni hφ _ (Or.inr ⟨hd, le_rfl⟩)
  · refine core hA hT hk hP hl fd hn hU h𝔭 hl𝔭 huni hφ _ (Or.inr ⟨?_, le_rfl⟩)
    have hφH : φ⁻¹ ∈ AutomorphyLiftingStatement.loc k P := FramedDeformation.InertiaDecompositionReduction.frob_loc hP hφ
    have hφH' : φ ∈ AutomorphyLiftingStatement.loc k P := by simpa using inv_mem hφH
    rw [hU.1.hom.inv hφH']
    have := FramedDeformation.SeparableOfDiscriminant.cz R 𝔭 hl𝔭
    have hMN : (ρ φ).val.map (Ideal.Quotient.mk 𝔭) * ((ρ φ)⁻¹).val.map (Ideal.Quotient.mk 𝔭) = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, map_one]
    have h1 := FramedDeformation.SeparableOfDiscriminant.disc_inv hn _ _ hMN (by rw [dsc hn, Ideal.Quotient.eq_zero_iff_mem]; exact hd)
    rw [dsc hn, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact h1

end FramedDeformation.IwahoriTangentDimension
end
end
section

theorem FramedDeformation.IwahoriSelfPatching.unipotentLiftsAreTame_holds : FramedDeformation.IwahoriSelfPatching.T.UnipotentLiftsAreTame := FramedDeformation.TameDerivationVanishing.unipotentLiftsAreTame₂

theorem FramedDeformation.IwahoriSelfPatching.unipotentLiftDimensionBound_of_algTan (hA : FramedDeformation.IwahoriSelfPatching.T.AlgTan) : FramedDeformation.IwahoriSelfPatching.T.UnipotentLiftDimensionBound :=
  FramedDeformation.IwahoriTangentDimension.unipotentLiftDimensionBound_of_tame hA FramedDeformation.IwahoriSelfPatching.unipotentLiftsAreTame_holds

end
section

theorem FramedDeformation.IwahoriSelfPatching.autEndU_of_relU (hR : FramedDeformation.HeckeGeneratorFamilies.IwahoriGeneratorRelations) (hD : FramedDeformation.IwahoriSelfPatching.T.DefSysU) (hM : NormFunctor.C.MidA) (hG : NormFunctor.C.GalOf)
    (hL : FramedDeformation.DefiniteSystemTruncation.T.LG0) (hC : FramedDeformation.DefiniteSystemTruncation.T.TorsionConditionClosed) (hN : NormFunctor.C.FiniteDomainCompleteLocal) : FramedDeformation.IwahoriSelfPatching.T.AutEndU :=
  FramedDeformation.IwahoriAutomorphicEnd.autEndU_asm FramedDeformation.IwahoriGaloisRepresentation.galoisRepExtendedIndex_holds hR hD hM hG hL hC hN

end
