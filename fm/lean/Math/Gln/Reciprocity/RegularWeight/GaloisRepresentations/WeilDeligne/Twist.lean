import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.AverageBounds
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilGroupDegrees
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.IntegralFrobeniusEigenvalues
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
variable (p : ℕ) [Fact p.Prime]
def FamilySpecializationWithUnitBall : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A →
  ∃ (Λ : Type) (_ : NormedCommRing Λ) (_ : NormedAlgebra ℂ_[p] Λ) (_ : CompleteSpace Λ)
    (_ : IsUltrametricDist Λ) (_ : TopologicalSpace (BdRPlusWithCoefficients p A)) (σ : Γ p → Λ →+* Λ) (I : Type)
    (c : Λ →ₗ[ℂ_[p]] I → ℂ_[p]) (θ : BdRPlusWithCoefficients p A →+* Λ) (ℓ : Λ → BdRPlusWithCoefficients p A),
    IsIsometricSemilinearAction σ ∧ IsFixedOrthonormalBasis σ I c ∧ IsAdicThickening (BdRPlusWithCoefficients p A) σ (gD A) θ (jD p A (W.tD p)) ((jD p A).comp (G.fD p)) ℓ ∧
    (∀ g a, gD A g (coeffAinfToBdRPlus p A (aR p A a)) = coeffAinfToBdRPlus p A (aR p A a)) ∧
    (∀ y : Λ, ‖y‖ ≤ 1 ↔ ∃ r, y = θ (coeffAinfToBdRPlus p A r)) ∧
    (∀ y : BdRPlusWithCoefficients p A, (nhds y).HasBasis (fun _ : ℕ × ℕ => True) fun i => {b | IsSmallInDeRham p A i.1 i.2 (b - y)}) ∧
    (∀ y, Fxd σ ⊤ y → ∃ (k : ℕ) (a : A), (p : Λ) ^ k * y = θ (coeffAinfToBdRPlus p A (aR p A a))) ∧
    (∀ (f : Γ p → A) (S : Set (Γ p)), (∀ g ∈ S, ∀ k : ℕ, ∀ᶠ h in 𝓝[S] g, (p : A) ^ k ∣ f h - f g) →
      ContinuousOn (fun g => coeffAinfToBdRPlus p A (aR p A (f g))) S) ∧
    ∀ (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E) (δ : Γ p), FiniteDimensional ℚ_[p] E →
      ∃ (ev : BdRPlusWithCoefficients p A →+* BdRPlus p) (eL : Λ →+* ℂ_[p]), (∀ y, thD p (ev y) = eL (θ y)) ∧
        (∀ b, ev (jD p A b) = b) ∧ (∀ a, ev (coeffAinfToBdRPlus p A (aR p A a)) = G.fD p (δ⁻¹ (x a))) ∧
        (∀ y, ‖eL y‖ ≤ ‖y‖) ∧ (∀ z : ℂ_[p], eL (algebraMap _ _ z) = z) ∧
        ∀ g : Γ p, (∀ a ∈ E, g (δ⁻¹ a) = δ⁻¹ a) → ∀ y, ev (gD A g y) = σDp g (ev y)

end PhiModuleTheory.T
end
section

open PadicHodge Polynomial
open scoped Classical

namespace PhiModuleTheory.G
namespace WeilGroupDegree
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem deg_cancel {g : Γ p} {m a b : ℕ} (h : Deg g (m + a) (m + b)) : Deg g a b := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    refine ih (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_down ?_)
    rwa [show m + a + 1 = m + 1 + a by omega, show m + b + 1 = m + 1 + b by omega]

theorem ex_root (q : ℕ) (hq : 2 ≤ q) : ∃ x : Qp p, x ^ q = x + 1 := by
  have hd : (X ^ q - (X + C 1) : (Qp p)[X]).degree ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    · exact_mod_cast (by omega : q ≠ 0)
    · rw [degree_X_pow, degree_X_add_C]; exact_mod_cast (by omega : 1 < q)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨x, ?_⟩
  simpa [IsRoot, sub_eq_zero] using hx

theorem root_int {q : ℕ} (hq : 2 ≤ q) {x : Qp p} (hx : x ^ q = x + 1) : ‖x‖ ≤ 1 := by
  by_contra h
  push Not at h
  have h1 : ‖x + 1‖ ≤ ‖x‖ :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl (by rw [norm_one]; exact h.le))
  have h2 : ‖x‖ ^ 1 < ‖x‖ ^ q := pow_lt_pow_right₀ h (by omega)
  rw [pow_one, ← norm_pow, hx] at h2
  linarith

theorem not_deg1 {k : ℕ} (hk : 0 < k) (h : Deg (1 : Γ p) k 0) : False := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq : 2 ≤ p ^ k := le_trans hp (Nat.le_self_pow (by omega) p)
  obtain ⟨x, hx⟩ := ex_root (p := p) _ hq
  have := h x (root_int hq hx)
  simp only [AlgEquiv.one_apply, pow_zero, pow_one, hx] at this
  simp at this

theorem deg_uniq {g : Γ p} {a b a' b' : ℕ} (h : Deg g a b) (h' : Deg g a' b') :
    (a : ℤ) - b = a' - b' := by
  have h1 := SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_inv h) h'
  rw [inv_mul_cancel] at h1
  by_contra hne
  rcases lt_or_gt_of_ne (show b + a' ≠ a + b' by omega) with hl | hl
  · obtain ⟨k, hk⟩ : ∃ k, a + b' = b + a' + k := ⟨_, (Nat.add_sub_cancel' hl.le).symm⟩
    rw [hk, show b + a' = b + a' + 0 by rfl] at h1
    have h2 := SemistableCompatibility.WeilGroupFrobeniusDegree.deg_inv (deg_cancel h1)
    rw [inv_one] at h2
    exact not_deg1 (by omega) h2
  · obtain ⟨k, hk⟩ : ∃ k, b + a' = a + b' + k := ⟨_, (Nat.add_sub_cancel' hl.le).symm⟩
    rw [hk, show a + b' = a + b' + 0 by rfl] at h1
    exact not_deg1 (by omega) (deg_cancel h1)

def weilDegree (g : Γ p) : ℤ :=
  if h : ∃ a b : ℕ, Deg g a b then (h.choose : ℤ) - h.choose_spec.choose else 0

theorem weilDegree_eq_sub {g : Γ p} {a b : ℕ} (h : Deg g a b) : weilDegree g = (a : ℤ) - b := by
  have e : ∃ a b : ℕ, Deg g a b := ⟨a, b, h⟩
  rw [weilDegree, dif_pos e]
  exact deg_uniq e.choose_spec.choose_spec h

end
end WeilGroupDegree
end PhiModuleTheory.G
end
section
open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W EichlerShimuraIwahori
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.G.PeriodTPowerAction
variable {p : ℕ} [Fact p.Prime]

theorem psi_cM (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (G : AmaxWithCoefficients p (OE E) →+* OE E ⊗[ℤ_[p]] Acris p)
    (a2 : ∀ b, G (aM p _ (iR p _ b)) = 1 ⊗ₜ aC (φA b)) (y : Acris p) :
    G (cM p _ y) = 1 ⊗ₜ eA good_φ y := by
  have := acris_isAdicComplete_span_p (p := p)
  obtain ⟨hc, ht⟩ := isAdicComplete_tensor_and_torsionFree (O := OE E) (acris_eq_zero_of_p_mul_eq_zero₂ (p := p))
  exact C_ext ht (fun _ => haus_dvd _) (G.comp (cM p _))
    ((Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := OE E)).toRingHom.comp (eA good_φ).toRingHom)
    (fun a => by
      change G (cM p _ (algebraMap _ _ a)) = 1 ⊗ₜ eA good_φ (aC a)
      rw [cM_alg, a2, eA_aC_eq_aC_map]) y


def tq : BQ p := (1 : Qp p) ⊗ₜ[ℤ_[p]] cB (tC p)

theorem isUnit_cyclotomicPeriod : IsUnit (tq (p := p)) := by
  obtain ⟨G, a1, a2, a3⟩ := ex_psi (p := p) (⊥ : PadicCoeffField p)
  obtain ⟨o, ho⟩ : ∃ o : OE (⊥ : PadicCoeffField p) ⊗[ℤ_[p]] Acris p →+* Qp p ⊗[ℤ_[p]] Bcris p,
      ∀ a b, o (a ⊗ₜ b) = a.1 ⊗ₜ cB b :=
    ⟨(Algebra.TensorProduct.map (OE (⊥ : PadicCoeffField p)).val cB).toRingHom, fun _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : BmaxPlusWithCoefficients p (OE (⊥ : PadicCoeffField p)) →+* Qp p ⊗[ℤ_[p]] Bcris p, ∀ z, F (mB p _ z) = o (G z) :=
    ⟨IsLocalization.Away.lift (p : AmaxWithCoefficients p (OE (⊥ : PadicCoeffField p))) (g := o.comp G) (by rw [map_natCast]; exact p_unit_T),
      IsLocalization.Away.lift_eq _ _⟩
  have hu : IsUnit (F (tB p _)) := by
    rw [((t_mu (A := OE (⊥ : PadicCoeffField p))).map F).isUnit_iff, show F (rB p _ _) = _ from hF (aM p _ _), a2, ho]
    exact (mu_unit (good_φ.mu _ ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩)).map
      (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))
  have e : F (tB p _) = (p : BQ p) * tq := by
    rw [tB, show F (algebraMap (AmaxWithCoefficients p _) _ _) = _ from hF _, psi_cM (⊥ : PadicCoeffField p) G (fun b => a2 b), ho]
    show (1 : Qp p) ⊗ₜ[ℤ_[p]] cB (extA good_φ (tC p)) = _
    rw [extA_frobenius_tC_eq_p_mul, map_mul, map_natCast, tq]
    rw [show (1 : Qp p) ⊗ₜ[ℤ_[p]] ((p : Bcris p) * cB (tC p)) =
      ((1 : Qp p) ⊗ₜ[ℤ_[p]] (p : Bcris p)) * ((1 : Qp p) ⊗ₜ cB (tC p)) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
    congr 1
    exact map_natCast (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p) (B := Bcris p)) p
  rw [e] at hu
  exact isUnit_of_mul_isUnit_right hu

theorem one_tmul_alg (r : ℤ_[p]) (y : Bcris p) : (1 : Qp p) ⊗ₜ[ℤ_[p]] (algebraMap ℤ_[p] (Bcris p) r * y) =
    algebraMap (Qp p) (BQ p) (algebraMap ℤ_[p] (Qp p) r) * ((1 : Qp p) ⊗ₜ[ℤ_[p]] y) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    Algebra.algebraMap_eq_smul_one r, Algebra.algebraMap_eq_smul_one r, smul_mul_assoc, one_mul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  simp

theorem galois_cyclotomicPeriod (g : Γ p) : coeffTensorMap (Qp p) (σB g) tq = algebraMap (Qp p) (BQ p) (epsL g : Qp p) * tq := by
  show (1 : Qp p) ⊗ₜ[ℤ_[p]] extB (good_σ g) (cB (tC p)) = _
  rw [extendBcris_acrisToBcris]
  show (1 : Qp p) ⊗ₜ[ℤ_[p]] cB (extA (good_σ g) (tC p)) = _
  rw [extA_galois_tC_eq_cyclotomicCharacter_mul, map_mul]
  exact one_tmul_alg _ _

theorem frobenius_cyclotomicPeriod : coeffTensorMap (Qp p) (φB (p := p)) tq = (p : BQ p) * tq := by
  show (1 : Qp p) ⊗ₜ[ℤ_[p]] extB good_φ (cB (tC p)) = _
  rw [extendBcris_acrisToBcris]
  show (1 : Qp p) ⊗ₜ[ℤ_[p]] cB (extA good_φ (tC p)) = _
  rw [extA_frobenius_tC_eq_p_mul, map_mul, map_natCast, show ((p : Bcris p)) = algebraMap ℤ_[p] (Bcris p) p from (map_natCast _ p).symm,
    one_tmul_alg, map_natCast, map_natCast]
  rfl

end PhiModuleTheory.G.PeriodTPowerAction
end
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W Polynomial

namespace PhiModuleTheory.G
namespace TwistedPeriodAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev cS : Bcris p →ₐ[ℤ_[p]] Bst p := IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p)

theorem cS_apply (x : Bcris p) : cS x = C x := rfl

def tPer : (Qp p ⊗[ℤ_[p]] Bst p)ˣ :=
  Units.map (coeffTensorMap (Qp p) (cS (p := p))).toMonoidHom (PhiModuleTheory.G.PeriodTPowerAction.isUnit_cyclotomicPeriod (p := p)).unit

theorem tPer_val : (tPer (p := p)).val = coeffTensorMap (Qp p) cS (PhiModuleTheory.G.PeriodTPowerAction.tq (p := p)) := rfl

theorem tPer_σ (g : Γ p) : algClosureTensorMap (σS g) (tPer (p := p)).val = algebraMap (Qp p) _ (epsL g : Qp p) * tPer.val := by
  rw [tPer_val, ← cmap_tmap_eq_tmap_cmap (a := σB g) (fun x => (galois_bst_C g x).symm)]
  have := PhiModuleTheory.G.PeriodTPowerAction.galois_cyclotomicPeriod (p := p) g
  change coeffTensorMap (Qp p) cS (coeffTensorMap (Qp p) (σB g) PhiModuleTheory.G.PeriodTPowerAction.tq) = _
  rw [this, map_mul, AlgHom.commutes]

theorem tPer_φ : algClosureTensorMap φS (tPer (p := p)).val = algebraMap (Qp p) _ (p : Qp p) * tPer.val := by
  rw [tPer_val, ← cmap_tmap_eq_tmap_cmap (a := φB) (fun x => (φS_C x).symm)]
  have := PhiModuleTheory.G.PeriodTPowerAction.frobenius_cyclotomicPeriod (p := p)
  change coeffTensorMap (Qp p) cS (coeffTensorMap (Qp p) φB PhiModuleTheory.G.PeriodTPowerAction.tq) = _
  rw [this, map_mul, map_natCast, map_natCast]

theorem N_mul (y : Qp p ⊗[ℤ_[p]] Bst p) (z : Qp p ⊗[ℤ_[p]] Bcris p) :
    BstMonodromy.baseChange (Qp p) (y * coeffTensorMap (Qp p) cS z) = BstMonodromy.baseChange (Qp p) y * coeffTensorMap (Qp p) cS z := by
  induction y with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
  | tmul a b =>
    induction z with
    | zero => simp
    | add c d hc hd => rw [map_add, mul_add, map_add, hc, hd, mul_add]
    | tmul c d =>
      simp only [coeffTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul]
      congr 1
      simp [BstMonodromy, cS_apply, derivative_mul]

theorem p_ne : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem tPer_zpow (c : ℤ) : ((tPer (p := p)) ^ c).val =
    coeffTensorMap (Qp p) cS (((PhiModuleTheory.G.PeriodTPowerAction.isUnit_cyclotomicPeriod (p := p)).unit ^ c : (EichlerShimuraIwahori.BQ p)ˣ).val) := by
  rw [tPer, ← map_zpow]; rfl

theorem tPer_σz (g : Γ p) (c : ℤ) : algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p) ((epsL g ^ c : (Qp p)ˣ) : Qp p) *
    algClosureTensorMap (σS g) ((tPer (p := p)) ^ (-c)).val = (tPer ^ (-c)).val := by
  have h1 : Units.map (algClosureTensorMap (σS g)).toMonoidHom tPer =
      Units.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)).toMonoidHom (epsL g) * tPer (p := p) := Units.ext (tPer_σ g)
  have : Units.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)).toMonoidHom (epsL g ^ c) *
      Units.map (algClosureTensorMap (σS g)).toMonoidHom (tPer ^ (-c)) = tPer (p := p) ^ (-c) := by
    rw [map_zpow, map_zpow, h1, mul_zpow, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  exact congrArg Units.val this

theorem iterate_frobenius_cyclotomicPeriod (k : ℕ) : (algClosureTensorMap φS)^[k] (tPer (p := p)).val = algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p) ((p : Qp p) ^ k) * tPer.val := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, pow_zero, map_one, one_mul]
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_mul, AlgHom.commutes, tPer_φ, ← mul_assoc, ← map_mul, pow_succ]

theorem iterate_frobenius_cyclotomicPeriod_zpow (k : ℕ) (c : ℤ) : (algClosureTensorMap φS)^[k] ((tPer (p := p)) ^ c).val =
    algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p) ((p : Qp p) ^ (c * k)) * (tPer ^ c).val := by
  set P : (Qp p)ˣ := Units.mk0 (p : Qp p) p_ne
  have h1 : Units.map ((algClosureTensorMap (φS (p := p))) ^ k).toMonoidHom tPer =
      Units.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)).toMonoidHom (P ^ k) * tPer := Units.ext (by
    rw [Units.val_mul, Units.coe_map, Units.coe_map]
    change ((algClosureTensorMap φS) ^ k) (tPer (p := p)).val = _
    rw [AlgHom.coe_pow, iterate_frobenius_cyclotomicPeriod]
    simp [P])
  have h2 := congrArg Units.val (congrArg (· ^ c) h1)
  rw [← map_zpow, mul_zpow, ← map_zpow, ← zpow_natCast, ← zpow_mul, Units.coe_map, Units.val_mul,
    Units.coe_map] at h2
  change ((algClosureTensorMap φS) ^ k) (tPer ^ c).val = _ at h2
  rw [AlgHom.coe_pow] at h2
  rw [h2, mul_comm c]
  simp [P]

theorem map_iterate_smul_matrix {n : ℕ} (ψ : (Qp p ⊗[ℤ_[p]] Bst p) →ₐ[Qp p] (Qp p ⊗[ℤ_[p]] Bst p)) (k : ℕ) (t : Qp p ⊗[ℤ_[p]] Bst p) (X : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)) :
    (t • X).map ψ^[k] = ψ^[k] t • X.map ψ^[k] := by
  rw [← AlgHom.coe_pow]; exact Matrix.map_smul' _ _ _ (map_mul _)

theorem act_tw {n : ℕ} {ρ τ : LRep p n} {c : ℤ} {g : Γ p}
    (e : (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val) (X : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)) :
    act (σS (p := p)) τ g ((tPer (p := p) ^ (-c)).val • X) = (tPer (p := p) ^ (-c)).val • act σS ρ g X := by
  rw [act, act, e, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _),
    smul_mul_smul_comm, tPer_σz]

end
end TwistedPeriodAction

theorem wdTwist (p : ℕ) [Fact p.Prime] : ∀ n (H : Subgroup (Γ p)) (ρ τ : LRep p n) (c : ℤ) r N,
    (∀ g ∈ H, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val) → IsWeilDeligneRepOf H ρ r N →
    IsWeilDeligneRepOf H τ (fun g : Γ p => (p : Qp p) ^ (c * WeilGroupDegree.weilDegree g) • r g) N := by
  intro n H ρ τ c r N e h
  obtain ⟨hρ, H', W, hU, hle, a1, a2, a3⟩ := h
  let W' : GL (Fin n) (Qp p ⊗[ℤ_[p]] Bst p) :=
    Units.map (algebraMap (Qp p ⊗[ℤ_[p]] Bst p) (Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p))).toMonoidHom (TwistedPeriodAction.tPer ^ (-c)) * W
  have hW' : W'.val = (TwistedPeriodAction.tPer ^ (-c)).val • W.val := (Algebra.smul_def _ _).symm
  refine ⟨rep_twist e hρ, H', W', hU, hle, fun g hg => ?_, ?_, fun g hg a b hd => ?_⟩
  · rw [hW', TwistedPeriodAction.act_tw (e g (hle hg)), a1 g hg]
  · rw [hW', smul_mul_assoc, ← a2]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_comm, TwistedPeriodAction.tPer_zpow, TwistedPeriodAction.N_mul, mul_comm]
  · rw [hW', TwistedPeriodAction.act_tw (e g hg), TwistedPeriodAction.map_iterate_smul_matrix, TwistedPeriodAction.map_iterate_smul_matrix, a3 g hg a b hd]
    beta_reduce
    rw [WeilGroupDegree.weilDegree_eq_sub hd, TwistedPeriodAction.iterate_frobenius_cyclotomicPeriod_zpow, TwistedPeriodAction.iterate_frobenius_cyclotomicPeriod_zpow,
      Matrix.map_smul' _ _ _ (map_mul _)]
    have key : algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p) ((p : Qp p) ^ (-c * b)) =
        algebraMap (Qp p) _ ((p : Qp p) ^ (-c * a)) * algebraMap (Qp p) _ ((p : Qp p) ^ (c * ((a : ℤ) - b))) := by
      rw [← map_mul, ← zpow_add₀ TwistedPeriodAction.p_ne, show -c * (a : ℤ) + c * (a - b) = -c * b by ring]
    rw [key]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

end PhiModuleTheory.G
end
section

namespace PhiModuleTheory.G
theorem wdTw (p : ℕ) [Fact p.Prime] : SemistableCompatibility.T.WdTw p := fun n H ρ τ c r N e h =>
  ⟨_, wdTwist p n H ρ τ c r N e h⟩
end PhiModuleTheory.G
end
