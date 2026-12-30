import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AnisotropicGroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.DihedralCase
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.AdjointGramMatrix
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.CrystallineTensorChain
section

open AutomorphyLiftingStatement (Ql Ol)

noncomputable section
namespace Classicality
namespace UltrametricLipschitzBound
variable {l : ℕ} [Fact l.Prime]

theorem le_max_sub (a b : Ql l) : ‖a‖ ≤ max ‖b‖ ‖a - b‖ := by
  have := IsUltrametricDist.norm_add_le_max b (a - b)
  simpa using this

theorem norm_eq_of_sub_lt {x z : Ql l} (h : ‖x - z‖ < ‖z‖) : ‖x‖ = ‖z‖ := by
  have h1 := le_max_sub x z
  have h2 := le_max_sub z x
  rw [norm_sub_rev] at h2
  apply le_antisymm
  · exact h1.trans (max_le le_rfl h.le)
  · rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 h)

theorem lip {σ : Type} (ε : ℝ) (hε : 0 ≤ ε) (f g : σ → Ql l) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1)
    (hd : ∀ i, ‖f i - g i‖ ≤ ε) (Q : MvPolynomial σ (Ol l)) :
    ‖MvPolynomial.aeval f Q‖ ≤ 1 ∧ ‖MvPolynomial.aeval g Q‖ ≤ 1 ∧ ‖MvPolynomial.aeval f Q - MvPolynomial.aeval g Q‖ ≤ ε := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have ha : ‖((a : Ol l) : Ql l)‖ ≤ 1 := (AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 a.2)
    simp only [MvPolynomial.aeval_C, sub_self, norm_zero]
    exact ⟨ha, ha, hε⟩
  | add p p' hp hp' =>
    simp only [map_add]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.1 hp'.1),
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.2.1 hp'.2.1), ?_⟩
    have e : MvPolynomial.aeval f p + MvPolynomial.aeval f p' - (MvPolynomial.aeval g p + MvPolynomial.aeval g p') =
      (MvPolynomial.aeval f p - MvPolynomial.aeval g p) + (MvPolynomial.aeval f p' - MvPolynomial.aeval g p') := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.2.2 hp'.2.2)
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_mul]; exact mul_le_one₀ hp.1 (norm_nonneg _) (hf i)
    · rw [norm_mul]; exact mul_le_one₀ hp.2.1 (norm_nonneg _) (hg i)
    · have e : MvPolynomial.aeval f p * f i - MvPolynomial.aeval g p * g i =
        (MvPolynomial.aeval f p - MvPolynomial.aeval g p) * f i + MvPolynomial.aeval g p * (f i - g i) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        calc _ ≤ ε * 1 := mul_le_mul hp.2.2 (hf i) (norm_nonneg _) hε
          _ = ε := mul_one ε
      · rw [norm_mul]
        calc _ ≤ 1 * ε := mul_le_mul hp.2.1 (hd i) (norm_nonneg _) zero_le_one
          _ = ε := one_mul ε

end UltrametricLipschitzBound
end Classicality
end
end
section

open AutomorphyLiftingStatement (Ql Ol)

noncomputable section
namespace Classicality
namespace MvPolynomialTruncation
open UltrametricLipschitzBound
variable {l : ℕ} [Fact l.Prime]

def trc (I : Type) (M : ℕ) : I ⊕ ℕ → MvPolynomial (I ⊕ ℕ) (Ol l) :=
  Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) fun k => if k ≤ M then MvPolynomial.X (Sum.inr k) else 0

theorem aeval_bind_truncation {I : Type} (M : ℕ) (g : I ⊕ ℕ → Ql l) (Q : MvPolynomial (I ⊕ ℕ) (Ol l)) :
    MvPolynomial.aeval g (MvPolynomial.bind₁ (trc I M) Q) =
      MvPolynomial.aeval (Sum.elim (fun i => g (Sum.inl i)) fun k => if k ≤ M then g (Sum.inr k) else 0) Q := by
  rw [MvPolynomial.aeval_bind₁]
  refine congrArg (fun φ => MvPolynomial.aeval φ Q) (funext fun i => ?_)
  cases i with
  | inl i => simp [trc]
  | inr k =>
    simp only [trc, Sum.elim_inr]
    split_ifs <;> simp

theorem van {I : Type} (M : ℕ) (g : I ⊕ ℕ → Ql l) (h : ∀ k, M < k → g (Sum.inr k) = 0) (Q : MvPolynomial (I ⊕ ℕ) (Ol l)) :
    MvPolynomial.aeval g (MvPolynomial.bind₁ (trc I M) Q) = MvPolynomial.aeval g Q := by
  rw [aeval_bind_truncation]
  refine congrArg (fun φ => MvPolynomial.aeval φ Q) (funext fun i => ?_)
  cases i with
  | inl i => rfl
  | inr k =>
    simp only [Sum.elim_inr]
    split_ifs with hk
    · rfl
    · exact (h k (not_le.1 hk)).symm

theorem cut {I : Type} (M : ℕ) (Q : MvPolynomial (I ⊕ ℕ) (Ol l)) (f : I → Ql l) (xs a : ℕ → Ql l) (ε δ : ℝ) (C0 : Ql l)
    (hC : C0 ≠ 0) (hf : ∀ i, ‖f i‖ ≤ 1) (hx : ∀ k, ‖xs k‖ ≤ 1) (ha : ∀ k, ‖a k‖ ≤ 1) (ha0 : ∀ k, M < k → a k = 0)
    (hxa : ∀ k ≤ M, ‖xs k - a k‖ ≤ ε) (hε : 0 ≤ ε)
    (hb : ‖C0 * MvPolynomial.aeval (Sum.elim f xs) (MvPolynomial.bind₁ (trc I M) Q)‖ ≤ δ) :
    ‖MvPolynomial.aeval (Sum.elim f a) Q‖ ≤ max (δ / ‖C0‖) ε := by
  rw [aeval_bind_truncation] at hb
  set g : I ⊕ ℕ → Ql l := Sum.elim (fun i => Sum.elim f xs (Sum.inl i)) fun k => if k ≤ M then Sum.elim f xs (Sum.inr k) else 0
    with hg
  have hC' : 0 < ‖C0‖ := norm_pos_iff.2 hC
  have hA : ‖MvPolynomial.aeval g Q‖ ≤ δ / ‖C0‖ := by
    rw [norm_mul] at hb
    rw [le_div_iff₀ hC', mul_comm]
    exact hb
  have hg1 : ∀ i, ‖g i‖ ≤ 1 := fun i => by
    cases i with
    | inl i => exact hf i
    | inr k =>
      simp only [hg, Sum.elim_inr]
      split_ifs
      · exact hx k
      · simp
  have ha1 : ∀ i, ‖Sum.elim f a i‖ ≤ 1 := fun i => by
    cases i with
    | inl i => exact hf i
    | inr k => exact ha k
  have hd : ∀ i, ‖g i - Sum.elim f a i‖ ≤ ε := fun i => by
    cases i with
    | inl i => simpa [hg] using hε
    | inr k =>
      simp only [hg, Sum.elim_inr]
      split_ifs with hk
      · exact hxa k hk
      · rw [ha0 k (not_le.1 hk)]; simpa using hε
  have hL := (lip ε hε g (Sum.elim f a) hg1 ha1 hd Q).2.2
  refine (le_max_sub _ (MvPolynomial.aeval g Q)).trans (max_le_max hA ?_)
  rw [norm_sub_rev]
  exact hL

end MvPolynomialTruncation
end Classicality
end
end
section

open AutomorphyLiftingStatement (Ql Ol)
open Polynomial

noncomputable section
namespace Classicality
namespace PolynomialIdentityCoefficients
variable {l : ℕ} [Fact l.Prime]

theorem poly_id {N : ℕ} (κ : Ql l) (α : Fin N → Ql l) (a : ℕ → Ql l)
    (ha : ∀ e, a e = κ * (∏ i : Fin N, (X - C (α i))).coeff e) :
    ∑ e ∈ Finset.range (N + 1), C (a e) * X ^ e = C κ * ∏ i : Fin N, (X - C (α i)) := by
  have hd : (∏ i : Fin N, (X - C (α i))).natDegree < N + 1 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_self N
  conv_rhs => rw [as_sum_range_C_mul_X_pow' _ hd]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ha e, C_mul, mul_assoc]

theorem hp_coeff {k : CharactersWithLocalConditions.Fld} [NumberField k] (N : ℕ) (w : AdelicSymplecticBasics.Pl k) (s : Multiset ℂ) (hs : Multiset.card s = N)
    (e : ℕ) (he : N < e) : (UnitaryTraceFormula.NormalizedHeckePolynomial N w s).coeff e = 0 := by
  have h1 : UnitaryTraceFormula.NormalizedHeckePolynomial N w s = ((s.map ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * ·)).map fun a => X - C a).prod := by
    simp [UnitaryTraceFormula.NormalizedHeckePolynomial, Multiset.map_map]
  apply coeff_eq_zero_of_natDegree_lt
  rw [h1, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hs]
  exact he

end PolynomialIdentityCoefficients
end Classicality
end
end
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace ChangeOfWeight.EmbeddingExtensionDegree
variable {l : ℕ} [Fact l.Prime]

theorem exists_algHom_extend_algClosure {F : Fld} (φ : F →ₐ[ℚ] Ql l) : ∃ j : Qb →ₐ[ℚ] Ql l, ∀ a : F, j a = φ a := by
  obtain ⟨j, hj⟩ := IntermediateField.exists_algHom_of_splits (K := Ql l) (L := F)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) φ
  exact ⟨j, fun a => DFunLike.congr_fun hj a⟩

open Classical in
theorem degEq {K : Fld} (hK : FiniteDimensional ℚ K) {T : Finset (Ideal Zb)}
    (hT : PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T) (hs : ∀ P ∈ T, (l : Zb) ∈ P → PolarisedDeformation.Spl K P)
    (ho : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → (l : Zb) ∉ P) :
    ∑ P ∈ T with (l : Zb) ∈ P, PerfectRingCohomology.deg l K P = Module.finrank ℚ (PolarisedDeformation.kp K) := by
  refine le_antisymm (PolarisedDeformation.th2.degSum hK hT hs) ?_
  have := PolarisedDeformation.th2.finiteDimensional_kp₂ hK
  have hFK : PolarisedDeformation.kp K ≤ K := inf_le_left
  let S := T.filter fun P => (l : Zb) ∈ P
  let Φ : (Σ P : S, PerfectRingCohomology.Emb l K P.1) → (PolarisedDeformation.kp K →ₐ[ℚ] Ql l) := fun p =>
    ((p.2.1).comp (IntermediateField.inclusion hFK).toRingHom).toRatAlgHom
  have surj : Function.Surjective Φ := by
    intro φ
    obtain ⟨j, hj⟩ := exists_algHom_extend_algClosure φ
    obtain ⟨P₀, hmax, hl, hind⟩ := EllipticTateModule.DihedralCaseInduction.exists_P (l := l) (j : Qb →+* Ql l)
    have hno : ¬ PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P₀ := fun h => ho P₀ hmax h hl
    simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hno
    obtain ⟨P, hPT, g, hg, hP⟩ := hno
    let j' : Qb →+* Ql l := (j : Qb →+* Ql l).comp (g : Qb →+* Qb)
    have e : ∀ x, (j : Qb →+* Ql l) (g x) = j' x := fun x => rfl
    have hind' : LocalLiftingRing.Induces j' (g⁻¹ • P₀) := PolarisedDeformation.th2.induces_smul e hind
    rw [hP, inv_smul_smul] at hind'
    have hlP : (l : Zb) ∈ P := by
      have h1 := (hind (l : Zb)).1 hl
      refine (hind' (l : Zb)).2 ?_
      simpa [j'] using h1
    have hgF : ∀ a ∈ PolarisedDeformation.kp K, g a = a := fun a ha => (mem_Gal.1 hg) a ha
    refine ⟨⟨⟨P, Finset.mem_filter.2 ⟨hPT, hlP⟩⟩, j'.comp (K.val : K →+* Qb), ⟨j', hind', fun a => rfl⟩⟩, ?_⟩
    ext a
    simp only [Φ, RingHom.toRatAlgHom_apply, RingHom.comp_apply]
    change (j : Qb →+* Ql l) (g (a : Qb)) = φ a
    rw [hgF _ a.2]
    exact hj a
  have finH : Finite (PolarisedDeformation.kp K →ₐ[ℚ] Ql l) := inferInstance
  have fin : ∀ P : S, Finite (PerfectRingCohomology.Emb l K P.1) := fun P => by
    have : Finite (K →ₐ[ℚ] Ql l) := inferInstance
    have : Finite (K →+* Ql l) := Finite.of_injective (fun f : K →+* Ql l => f.toRatAlgHom)
      (fun a b h => RingHom.ext fun x => DFunLike.congr_fun h x)
    exact Set.toFinite _ |>.to_subtype
  calc Module.finrank ℚ (PolarisedDeformation.kp K) = Nat.card (PolarisedDeformation.kp K →ₐ[ℚ] Ql l) := by
        rw [← Fintype.card_eq_nat_card, AlgHom.card]
    _ ≤ Nat.card (Σ P : S, PerfectRingCohomology.Emb l K P.1) := Nat.card_le_card_of_surjective Φ surj
    _ = ∑ P : S, Nat.card (PerfectRingCohomology.Emb l K P.1) := Nat.card_sigma
    _ = ∑ P ∈ S, PerfectRingCohomology.deg l K P := by
        rw [← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun P _ => Nat.card_coe_set_eq _
end ChangeOfWeight.EmbeddingExtensionDegree
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.AdjointScalarTrace
open DeRhamReciprocity.GramTraceValuation

variable {p n : ℕ} [Fact p.Prime]

theorem commScal {F : Type} [Field F] (a : Matrix (Fin 2) (Fin 2) F)
    (h1 : a * !![0, 1; 0, 0] = !![0, 1; 0, 0] * a) (h2 : a * !![0, 0; 1, 0] = !![0, 0; 1, 0] * a) :
    a = a 0 0 • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [Matrix.eta_fin_two a] at h1 h2
  simp at h1 h2
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> tauto

theorem trScal {F : Type} [Field F] (a A : GL (Fin n) F) (c : F) (ha : a.val = c • 1) :
    (a * A).val.trace * (a * A)⁻¹.val.trace = A.val.trace * A⁻¹.val.trace := by
  have e1 : (a * A).val = c • A.val := by rw [Units.val_mul, ha, smul_mul_assoc, one_mul]
  have h3 : (A⁻¹.val * a⁻¹.val) * a.val = A⁻¹.val := by
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  rw [ha, Matrix.mul_smul, Matrix.mul_one] at h3
  have e2 : c * ((a * A)⁻¹).val.trace = A⁻¹.val.trace := by
    conv_rhs => rw [← h3]
    rw [mul_inv_rev, Units.val_mul, Matrix.trace_smul, smul_eq_mul]
  rw [e1, Matrix.trace_smul, smul_eq_mul, mul_comm c, mul_assoc, e2]

def vv (r : Rep n (Ol p)) (x : G) : Ol p := (r x).val.trace * (r x⁻¹).val.trace

theorem algebraMap_vv_eq_trace_mul_trace_inv (r : Rep n (Ol p)) (x : G) :
    algebraMap (Ol p) (Ql p) (vv r x) = (gen r x).val.trace * (gen r x⁻¹).val.trace := by
  rw [trG, trG]; simp [vv]

theorem adTriv (a : GL (Fin 2) (Ql p)) (h : ∀ Y : Matrix (Fin 2) (Fin 2) (Ql p), Y.trace = 0 → a.val * Y * a⁻¹.val = Y) :
    a.val = a.val 0 0 • 1 := by
  have key : ∀ Y : Matrix (Fin 2) (Fin 2) (Ql p), Y.trace = 0 → a.val * Y = Y * a.val := fun Y hY => by
    conv_rhs => rw [← h Y hY]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  exact commScal _ (key _ (by simp [Matrix.trace_fin_two])) (key _ (by simp [Matrix.trace_fin_two]))

end DeRhamReciprocity.N.AdjointScalarTrace
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement MvPolynomial

noncomputable section
namespace DeRhamReciprocity.N.AdjointTraceDensityWitness
open DeRhamReciprocity.GramTraceValuation DeRhamReciprocity.N.AdjointScalarTrace

variable {p d : ℕ} [Fact p.Prime]

theorem exists_adjoint_trace_density_witness (hF : FrattiniAvoidFieldKeepsJointImage) (h0 : JointDensityDichotomy) (h1 : JointDensityByDimension) {K N0 : Fld} {E : Rep 2 (Ol p)} {ρ0 : Rep d (Ol p)}
    (hK : PolarisedDeformation.Fd K) (hE : IsRep (Gal K) E) (hρ : IsRep (Gal K) ρ0) (hN0 : FiniteDimensional ℚ N0)
    (hkill : ∀ g ∈ Gal N0, red E g = 1) {τ h : G} (hτK : τ ∈ Gal K) (hτN : τ ∈ Gal N0) (hτρ : ρ0 τ = 1)
    (hhK : h ∈ Gal K) (hne : vv E (τ * h) ≠ vv E h) :
    HasBoundedValuationWitnesses K E fun F x => HasBigAdjointImage F x → Dens F x ρ0 := by
  let dd : Bool → ℕ := fun b => Bool.rec d 2 b
  let ρ : ∀ b, Rep (dd b) (Ol p) := fun b => Bool.rec (motive := fun b => Rep (dd b) (Ol p)) ρ0 E b
  obtain ⟨Y, hY, -, hL⟩ := hF p K Bool dd ρ N0 hK (fun b => by cases b <;> assumption) hN0
  obtain ⟨k, hk⟩ := exists_not_prime_pow_dvd _ (sub_ne_zero.2 hne)
  refine ⟨k, Y, hY, fun F hKF hFd hD => ?_⟩
  have hFK : Gal F ≤ Gal K := Gal_anti hKF
  have hFfd : FiniteDimensional ℚ F := hFd.1.fd
  obtain ⟨t, htF, -, htg, htr⟩ := hL F hKF hFfd hD τ hτK
  obtain ⟨u, huF, -, -, hur⟩ := hL F hKF hFfd hD h hhK
  have htE : E t = E τ := htr true
  have htρ : ρ0 t = 1 := (htr false).trans hτρ
  have huE : E u = E h := hur true
  have htN : t ∈ Gal N0 := by have := mul_mem hτN (inv_mem htg); simpa using this
  have htu : t * u ∈ Gal F := mul_mem htF huF
  let Q : MvPolynomial (Gal F) (Ol p) :=
    X ⟨t * u, htu⟩ * X ⟨(t * u)⁻¹, inv_mem htu⟩ - X ⟨u, huF⟩ * X ⟨u⁻¹, inv_mem huF⟩
  have hQ : ∀ r : Rep 2 (Ol p), MvPolynomial.eval (fun x : Gal F => (r x).val.trace) Q = vv r (t * u) - vv r u := by
    intro r; simp [Q, vv]
  refine ⟨Q, ?_, fun r hr hc hne' hB => ?_⟩
  · rw [hQ]
    have e1 : vv E (t * u) = vv E (τ * h) := by
      simp only [vv, inv_of hE.1 (mul_mem (hFK htF) (hFK huF)), inv_of hE.1 (mul_mem hτK hhK),
        mul_of hE.1 (hFK htF) (hFK huF), mul_of hE.1 hτK hhK, htE, huE]
    have e2 : vv E u = vv E h := by simp only [vv, inv_of hE.1 (hFK huF), inv_of hE.1 hhK, huE]
    rw [e1, e2]; exact hk
  · have hρF : IsRep (Gal F) ρ0 := ⟨fun a ha b hb => hρ.1 a (hFK ha) b (hFK hb), hρ.2.mono fun x hx => hFK hx⟩
    have hN : FiniteDimensional ℚ (F ⊔ N0 : Fld) := fd_sup hFfd hN0
    obtain ⟨hAd, -⟩ := (h1 h0 p 2 d F r ρ0 hFfd hr hρF hB).2.2.2 (F ⊔ N0) le_sup_left hN
    have hSc : Scal (Gal (F ⊔ N0)) r := by
      intro x hx
      obtain ⟨hxF, hxN⟩ := mem_Gal_sup.1 hx
      refine ⟨1, (hc x hxF).trans ?_⟩
      rw [hkill x hxN]; simp [Matrix.charpoly_one]
    rcases h0 p 2 d F (F ⊔ N0) r ρ0 le_rfl le_sup_left hN hr hρF hAd hSc with hD' | ⟨W, f, -, hran, heq⟩
    · exact hD'
    · exfalso
      have htFN : t ∈ Gal (F ⊔ N0) := mem_Gal_sup.2 ⟨htF, htN⟩
      have hg1 : gen ρ0 t = 1 := by simp [gen, htρ]
      have hfix : ∀ X : W, f X = (gen r t).val * f X * (gen r t)⁻¹.val := by
        intro X
        obtain ⟨hm, he⟩ := heq t htFN X
        rw [← he]; congr 1; apply Subtype.ext; simp [hg1]
      have hsc := adTriv (gen r t) fun Y hY => by
        obtain ⟨X, rfl⟩ := (hran Y).1 hY
        exact (hfix X).symm
      apply hne'
      rw [hQ, sub_eq_zero]
      apply Subtype.ext
      have := algebraMap_vv_eq_trace_mul_trace_inv r (t * u)
      rw [gen_inv hr.1 htu, gen_mul hr.1 htF huF, trScal _ _ _ hsc, ← gen_inv hr.1 huF, ← algebraMap_vv_eq_trace_mul_trace_inv] at this
      exact this

end DeRhamReciprocity.N.AdjointTraceDensityWitness
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.AdjointTraceZero
open DeRhamReciprocity.GramTraceValuation DeRhamReciprocity.N.AdjointScalarTrace

theorem trZero {F : Type} [Field F] (n : Matrix (Fin 2) (Fin 2) F) (h : n * n = 0) : n.trace = 0 := by
  have e00 : n 0 0 * n 0 0 + n 0 1 * n 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
  have e01 : n 0 0 * n 0 1 + n 0 1 * n 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
  have e10 : n 1 0 * n 0 0 + n 1 1 * n 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 0
  have e11 : n 1 0 * n 0 1 + n 1 1 * n 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 1
  rw [Matrix.trace_fin_two]
  by_contra hs
  have hb : n 0 1 = 0 := (mul_eq_zero.1 (by linear_combination e01 : n 0 1 * (n 0 0 + n 1 1) = 0)).resolve_right hs
  have hc : n 1 0 = 0 := (mul_eq_zero.1 (by linear_combination e10 : n 1 0 * (n 0 0 + n 1 1) = 0)).resolve_right hs
  rw [hb, zero_mul, add_zero, mul_self_eq_zero] at e00
  rw [hc, zero_mul, zero_add, mul_self_eq_zero] at e11
  exact hs (by rw [e00, e11, add_zero])

theorem nzOf {F : Type} [Field F] [CharZero F] (n : Matrix (Fin 2) (Fin 2) F) (hn : n.trace = 0)
    (h1 : (n * !![0, 1; 0, 0]).trace = 0) (h2 : (n * !![0, 0; 1, 0]).trace = 0)
    (h3 : (n * !![1, 0; 0, -1]).trace = 0) : n = 0 := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hn h1 h2 h3
  have h00 : n 0 0 = 0 := by
    have : (2 : F) * n 0 0 = 0 := by linear_combination hn + h3
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · exact h00
  · exact h2
  · exact h1
  · linear_combination hn - h00

end DeRhamReciprocity.N.AdjointTraceZero
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.AdjointTraceSpan
open DeRhamReciprocity.GramTraceValuation DeRhamReciprocity.N.AdjointScalarTrace DeRhamReciprocity.N.AdjointTraceZero

variable {p : ℕ} [Fact p.Prime]

theorem trA {F : Type} [Field F] (n m : Matrix (Fin 2) (Fin 2) F) (hn : n * n = 0) (tn : n.trace = 0)
    (tm : m.trace = 0) :
    ((1 + n) * (1 + m)).trace = 2 + (n * m).trace ∧ ((1 - m) * (1 - n)).trace = 2 + (n * m).trace ∧
    ((1 + n) * (1 + n) * (1 + m)).trace = 2 + 2 * (n * m).trace ∧
    ((1 - m) * ((1 - n) * (1 - n))).trace = 2 + 2 * (n * m).trace ∧ (1 + m).trace = 2 ∧ (1 - m).trace = 2 := by
  have e1 : (1 + n) * (1 + m) = 1 + n + m + n * m := by noncomm_ring
  have e2 : (1 - m) * (1 - n) = 1 - m - n + m * n := by noncomm_ring
  have e3 : (1 + n) * (1 + n) * (1 + m) = 1 + n + n + m + n * m + n * m + n * n + n * n * m := by noncomm_ring
  have e4 : (1 - m) * ((1 - n) * (1 - n)) = 1 - m - n - n + m * n + m * n + n * n - m * (n * n) := by noncomm_ring
  have hc : (m * n).trace = (n * m).trace := Matrix.trace_mul_comm m n
  have h1 : (1 : Matrix (Fin 2) (Fin 2) F).trace = 2 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, h1, tn, tm]; ring
  · rw [e2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, h1, tn, tm, hc]; ring
  · rw [e3, hn, zero_mul]
    simp only [Matrix.trace_add, h1, tn, tm, Matrix.trace_zero]; ring
  · rw [e4, hn, mul_zero]
    simp only [Matrix.trace_add, Matrix.trace_sub, h1, tn, tm, hc, Matrix.trace_zero]; ring
  · rw [Matrix.trace_add, h1, tm]; ring
  · rw [Matrix.trace_sub, h1, tm]; ring

theorem hSpan {K : Fld} {E : Rep 2 (Ol p)} {τ : G} (hE : IsRep (Gal K) E) (hB : HasBigAdjointImage K E) (hτK : τ ∈ Gal K)
    (hτ1 : E τ ≠ 1) (hτ2 : ((gen E τ).val - 1) ^ 2 = 0) :
    ∃ h ∈ Gal K, vv E (τ * h) ≠ vv E h ∨ vv E (τ * τ * h) ≠ vv E h := by
  obtain ⟨-, N, hKN, -, hAd, -⟩ := hB
  have hNK : Gal N ≤ Gal K := Gal_anti hKN
  have hEN : IsHom (Gal N) E := fun a ha b hb => hE.1 a (hNK ha) b (hNK hb)
  obtain ⟨u, hu⟩ : ∃ u, gen E τ = u := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Matrix (Fin 2) (Fin 2) (Ql p), u.val - 1 = n := ⟨_, rfl⟩
  rw [hu, hn] at hτ2
  have hnn : n * n = 0 := by rw [← sq]; exact hτ2
  have htn : n.trace = 0 := trZero n hnn
  have hn0 : n ≠ 0 := by
    intro h0
    apply hτ1
    have hu1 : (gen E τ).val = 1 := by rw [hu]; exact sub_eq_zero.1 (hn.trans h0)
    have key : ∀ i j, (E τ).val i j = (1 : Matrix (Fin 2) (Fin 2) (Ol p)) i j := fun i j => by
      have h1 : ((E τ).val i j : Ql p) = (1 : Matrix (Fin 2) (Fin 2) (Ql p)) i j := by rw [← hu1]; rfl
      apply Subtype.ext
      rw [h1]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    exact Units.ext (by rw [Units.val_one]; exact Matrix.ext key)
  have step : ∃ g ∈ Gal N, (n * ((gen E g).val * n * (gen E g)⁻¹.val)).trace ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    let W : Submodule (Ql p) (Matrix (Fin 2) (Fin 2) (Ql p)) :=
      Submodule.span (Ql p) {X | ∃ g ∈ Gal N, X = (gen E g).val * n * (gen E g)⁻¹.val}
    have hWt : ∀ X ∈ W, X.trace = 0 := by
      intro X hX
      induction hX using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, -, rfl⟩ := hx
        rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]; exact htn
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.trace_add, hx, hy, add_zero]
      | smul c x _ hx => rw [Matrix.trace_smul, hx, smul_zero]
    have hWs : ∀ g ∈ Gal N, ∀ X ∈ W, (gen E g).val * X * (gen E g)⁻¹.val ∈ W := by
      intro g hg X hX
      induction hX using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g', hg', rfl⟩ := hx
        apply Submodule.subset_span
        refine ⟨g * g', mul_mem hg hg', ?_⟩
        rw [gen_mul hEN hg hg', mul_inv_rev, Units.val_mul, Units.val_mul]
        simp only [Matrix.mul_assoc]
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact W.add_mem hx hy
      | smul c x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact W.smul_mem c hx
    have hnW : n ∈ W := Submodule.subset_span ⟨1, one_mem _, by simp [gen_one hEN]⟩
    have hfun : ∀ X ∈ W, (n * X).trace = 0 := by
      intro X hX
      induction hX using Submodule.span_induction with
      | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; exact hcon g hg
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
      | smul c x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]
    rcases hAd W hWt hWs with h0 | hall
    · exact hn0 ((Submodule.mem_bot _).1 (h0 ▸ hnW))
    · exact hn0 (nzOf n htn (hfun _ (hall _ (by simp [Matrix.trace_fin_two])))
        (hfun _ (hall _ (by simp [Matrix.trace_fin_two]))) (hfun _ (hall _ (by simp [Matrix.trace_fin_two]))))
  obtain ⟨g, hgN, hc⟩ := step
  have hgK := hNK hgN
  obtain ⟨a, ha⟩ : ∃ a, gen E g = a := ⟨_, rfl⟩
  rw [ha] at hc
  obtain ⟨m, hm⟩ : ∃ m, a.val * n * a⁻¹.val = m := ⟨_, rfl⟩
  rw [hm] at hc
  have haa : a.val * a⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have haa' : a⁻¹.val * a.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have htm : m.trace = 0 := by rw [← hm, Matrix.trace_mul_cycle, haa', Matrix.one_mul]; exact htn
  have huv : u.val = 1 + n := by rw [← hn]; abel
  have hu1 : u.val * (1 - n) = 1 := by
    rw [huv]
    calc (1 + n) * (1 - n) = 1 - n * n := by noncomm_ring
      _ = 1 := by rw [hnn, sub_zero]
  have hui : u⁻¹.val = 1 - n := by
    calc u⁻¹.val = u⁻¹.val * (u.val * (1 - n)) := by rw [hu1, Matrix.mul_one]
      _ = 1 - n := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  obtain ⟨A, hA⟩ : ∃ A, a * u * a⁻¹ = A := ⟨_, rfl⟩
  have hAv : A.val = 1 + m := by
    rw [← hA, Units.val_mul, Units.val_mul, huv, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, haa, hm]
  have hAi : A⁻¹.val = 1 - m := by
    have : A⁻¹ = a * u⁻¹ * a⁻¹ := by rw [← hA]; simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [this, Units.val_mul, Units.val_mul, hui, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, haa, hm]
  have hhK : g * τ * g⁻¹ ∈ Gal K := mul_mem (mul_mem hgK hτK) (inv_mem hgK)
  have gh : gen E (g * τ * g⁻¹) = A := by
    rw [gen_mul hE.1 (mul_mem hgK hτK) (inv_mem hgK), gen_mul hE.1 hgK hτK, gen_inv hE.1 hgK, ha, hu, hA]
  refine ⟨g * τ * g⁻¹, hhK, ?_⟩
  by_contra H
  push_neg at H
  obtain ⟨e1, e2⟩ := H
  have f1 := congrArg (algebraMap (Ol p) (Ql p)) e1
  have f2 := congrArg (algebraMap (Ol p) (Ql p)) e2
  rw [algebraMap_vv_eq_trace_mul_trace_inv, algebraMap_vv_eq_trace_mul_trace_inv, gen_inv hE.1 (mul_mem hτK hhK), gen_inv hE.1 hhK, gen_mul hE.1 hτK hhK, gh, hu] at f1
  rw [algebraMap_vv_eq_trace_mul_trace_inv, algebraMap_vv_eq_trace_mul_trace_inv, gen_inv hE.1 (mul_mem (mul_mem hτK hτK) hhK), gen_inv hE.1 hhK,
    gen_mul hE.1 (mul_mem hτK hτK) hhK, gen_mul hE.1 hτK hτK, gh, hu] at f2
  simp only [mul_inv_rev, Units.val_mul, huv, hAv, hAi, hui] at f1 f2
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := trA n m hnn htn htm
  rw [t1, t2, t5, t6] at f1
  rw [t3, t4, t5, t6] at f2
  have g1 : (n * m).trace * ((n * m).trace + 4) = 0 := by linear_combination f1
  have g2 : (n * m).trace * ((n * m).trace + 2) = 0 := by linear_combination (1 / 4 : Ql p) * f2
  have k1 := (mul_eq_zero.1 g1).resolve_left hc
  have k2 := (mul_eq_zero.1 g2).resolve_left hc
  have : (2 : Ql p) = 0 := by linear_combination k1 - k2
  exact two_ne_zero this

end DeRhamReciprocity.N.AdjointTraceSpan
end
end
section

open scoped NumberField Pointwise Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.HodgeTateCharacterPullback
open PadicHodge

variable {p : ℕ} [Fact p.Prime]

theorem ht_inv (hL : T.HodgeTateDeRhamProperties p) {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {f : Γ p → ℤ}
    (h : ∀ γ, HasHT H ρ γ {f γ}) (γ : Γ p) {s : Γ p} (hs : s ∈ H) : f (γ * s) = f γ := by
  have h1 : HasHT H ρ γ {f (γ * s)} := fun i => by rw [h (γ * s) i, hL.dep n H ρ γ s hs]
  exact Multiset.singleton_inj.1 (h1.uniq (h γ))

theorem pullChar (hL : T.HodgeTateDeRhamProperties p) {M K : Fld} [FiniteDimensional ℚ M] (hfK : FiniteDimensional ℚ K) (hMK : M ≤ K)
    {Q : Ideal Zb} {j' : Qb →+* Qp p} (hj : Ind j' Q) (φ : G → (Ol p)ˣ) {μ : (Qb →+* Qp p) → Multiset ℤ}
    (hc : cris 1 p K Q (PolarisedDeformation.c1 φ)) (hd : deRhamWithHodgeTateWeights 1 p M Q (PolarisedDeformation.c1 φ) μ) {H' : Subgroup (Γ p)}
    (ho : IsOpen (H' : Set (Γ p))) (hle : H' ≤ localGaloisComap j' K Q) :
    Crys H' (dgL fun _ : Fin 1 => pullbackCharacter₂ j' φ) ∧ IsIntegralRepOn H' (dgL fun _ : Fin 1 => pullbackCharacter₂ j' φ) ∧
      IsHodgeTateLocal H' (dgL fun _ : Fin 1 => pullbackCharacter₂ j' φ) ∧
      ∀ γ : Γ p, HasHT H' (dgL fun _ : Fin 1 => pullbackCharacter₂ j' φ) γ (μ ((γ : Qp p →+* Qp p).comp j')) := by
  have hpd : localPullbackRep j' (PolarisedDeformation.c1 φ) = dgL fun _ : Fin 1 => pullbackCharacter₂ j' φ := pullback_diagonal j' _
  have e : ∀ g ∈ H', (dgL fun _ : Fin 1 => pullbackCharacter₂ j' φ) g = 1 * localPullbackRep j' (PolarisedDeformation.c1 φ) g * 1⁻¹ := fun g _ => by
    rw [hpd]; simp
  have hKM : localGaloisComap j' K Q ≤ localGaloisComap j' M Q := Subgroup.comap_mono (DeRhamReciprocity.CrystallineTensorStep.loc_mono hMK)
  have rK := local_properties_restrict_iso hL ho hle e
  have rM := local_properties_restrict_iso hL ho (hle.trans hKM) e
  have htM := hL.hodgeTateOfDeRham _ _ _ (hd.2 j' hj).1
  refine ⟨rK.1 (hc.2 j' hj), hpd ▸ integral_pullback₅ H' _, (rM.2.2.2.1 htM).1, fun γ => ?_⟩
  exact ((rM.2.2.2.1 htM).2 γ _).1 (deRhamWithHodgeTateWeights.ht hd hj γ)

theorem twChar (hL : T.HodgeTateDeRhamProperties p) {H' : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (c : ℤ) {w : Γ p → ℤ}
    (hc : Crys H' (dgL fun _ : Fin 1 => χ)) (hi : IsIntegralRepOn H' (dgL fun _ : Fin 1 => χ))
    (hh : ∀ γ, HasHT H' (dgL fun _ : Fin 1 => χ) γ {w γ}) :
    Crys H' (dgL fun _ : Fin 1 => fun g => χ g * epsL g ^ c) ∧
      IsIntegralRepOn H' (dgL fun _ : Fin 1 => fun g => χ g * epsL g ^ c) ∧
      ∀ γ, HasHT H' (dgL fun _ : Fin 1 => fun g => χ g * epsL g ^ c) γ {w γ - c} := by
  have e : ∀ g ∈ H', ((dgL fun _ : Fin 1 => fun g => χ g * epsL g ^ c) g).val =
      ((epsL g ^ c : (Qp p)ˣ) : Qp p) • ((dgL fun _ : Fin 1 => χ) g).val := fun g _ => by
    ext x y
    obtain rfl := Subsingleton.elim x y
    simp [dgL, mul_comm]
  refine ⟨(hL.twist 1 H' _ _ c e).1 hc, fun g hg x y => ?_, fun γ => by
    simpa using hasHT_of_epsL_zpow_twist hL c e (hh γ)⟩
  have h1 := hi g hg x y
  by_cases h : x = y
  · subst h
    simp only [dgL, Matrix.diagonal_apply_eq, Units.val_mul] at h1 ⊢
    rw [norm_mul, norm_eps, mul_one]; exact h1
  · exact absurd (Subsingleton.elim x y) h

theorem dualChar (hL : T.HodgeTateDeRhamProperties p) {H' : Subgroup (Γ p)} {χ ψ : Γ p → (Qp p)ˣ} (hψ : ∀ g, ψ g = (χ g)⁻¹)
    {w : Γ p → ℤ} (hc : Crys H' (dgL fun _ : Fin 1 => χ)) (ht : IsHodgeTateLocal H' (dgL fun _ : Fin 1 => χ))
    (hh : ∀ γ, HasHT H' (dgL fun _ : Fin 1 => χ) γ {w γ}) :
    Crys H' (dgL fun _ : Fin 1 => ψ) ∧ ∀ γ, HasHT H' (dgL fun _ : Fin 1 => ψ) γ {-w γ} := by
  have e : ∀ g ∈ H', ((dgL fun _ : Fin 1 => ψ) g).val = ((dgL fun _ : Fin 1 => χ) g)⁻¹.valᵀ := fun g _ => by
    ext x y
    obtain rfl := Subsingleton.elim x y
    simp [dgL, hψ]
  have d := hL.dual 1 H' _ _ e
  exact ⟨d.1 hc, fun γ => by simpa using (d.2.2 ht).2 γ _ (hh γ)⟩

theorem pullbackCharacter_inv (j' : Qb →+* Qp p) (φ : G → (Ol p)ˣ) (γ : Γ p) :
    pullbackCharacter₂ j' (fun s => (φ s)⁻¹) γ = (pullbackCharacter₂ j' φ γ)⁻¹ := by
  simp [pullbackCharacter₂]

theorem integral_pullbackCharacter (H' : Subgroup (Γ p)) (j' : Qb →+* Qp p) (φ : G → (Ol p)ˣ) :
    IsIntegralRepOn H' (dgL fun _ : Fin 1 => pullbackCharacter₂ j' φ) :=
  pullback_diagonal j' (fun _ : Fin 1 => φ) ▸ integral_pullback₅ H' _

theorem isMaximal_inv_smul_and_mem (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (s : G) :
    (s⁻¹ • P).IsMaximal ∧ (p : Zb) ∈ s⁻¹ • P := by
  obtain ⟨j, hj⟩ := LarsenPink.exists_ind (p := p) hP hp
  have := LarsenPink.Ind.comp hj s
  exact ⟨this.max, LarsenPink.Ind.mem this⟩

end DeRhamReciprocity.DeRhamPotentialAutomorphy.HodgeTateCharacterPullback
end
end
