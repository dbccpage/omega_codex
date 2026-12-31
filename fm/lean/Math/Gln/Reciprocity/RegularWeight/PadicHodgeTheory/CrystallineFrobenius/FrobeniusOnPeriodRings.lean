import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisCrystallinePeriods
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.RamifiedTowerTraces
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Integrality
section
open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods PeriodModulesAndTowers PeriodModulesAndTowers.PeriodRingRegularity EichlerShimuraIwahori.LinearFormsTensorSeparate EichlerShimuraIwahori.FrobeniusIterateFixedPoints EichlerShimuraIwahori.CrystallineFrobeniusInjective EichlerShimuraIwahori.CrystallineFrobeniusSpan Ideal
namespace EichlerShimuraIwahori.FrobeniusBmaxToBcris
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem amax_ringHom_ext {T : Type} [CommRing T] (h0 : ∀ x : T, p * x = 0 → x = 0)
    (h1 : ∀ x : T, (∀ n, (p : T) ^ n ∣ x) → x = 0) (f g : AmaxWithCoefficients p ℤ_[p] →+* T)
    (hb : ∀ a, f (aM p _ (iR p _ a)) = g (aM p _ (iR p _ a))) (z) : f z = g z := by
  have e1 : ∀ r, f (aM p _ r) = g (aM p _ r) := fun r => by
    obtain ⟨x, rfl⟩ := (BreuilKisin.BoundedProjections.iR_padicInt_bijective₂ (BreuilKisin.fn p)).2 r
    exact hb x
  have e2 : ∀ y, f (m0 p _ y) = g (m0 p _ y) := fun y => by
    obtain ⟨n, hn⟩ := M0_rep y
    obtain ⟨j, -, e⟩ := hn n le_rfl
    have := e1 j
    rw [← m0_a0, ← e] at this
    simp only [map_mul, map_pow, map_natCast] at this
    exact sub_eq_zero.1 (Reg.eq_zero_of_pow_mul_eq_zero₃ (a := (p : T)) (b := 1) ⟨h0, by simp⟩ n _ (by linear_combination this))
  refine sub_eq_zero.1 (h1 _ fun n => ?_)
  obtain ⟨y, c, hc⟩ := M_dense z n
  exact ⟨f c - g c, by simp [sub_eq_iff_eq_add'.1 hc, e2]; ring⟩
theorem amax_eq_zero_of_p_mul_eq_zero₂ (x : AmaxWithCoefficients p ℤ_[p]) (h : p * x = 0) : x = 0 :=
  amax_p_pow_mul_cancel (n := 1) (by simpa using h)
theorem exists_amax_to_acris_frobenius : ∃ G : AmaxWithCoefficients p ℤ_[p] →+* Acris p, ∀ b, G (aM p _ (iR p _ b)) = aC (φA b) := by
  have := acris_isAdicComplete_span_p (p := p)
  let e : Ainf p ≃+* AinfWithCoefficients p ℤ_[p] := RingEquiv.ofBijective (iR p ℤ_[p]) (BreuilKisin.BoundedProjections.iR_padicInt_bijective₂ (BreuilKisin.fn p))
  let g0 : AinfWithCoefficients p ℤ_[p] →+* Acris p := (aC.comp φA : Ainf p →ₐ[ℤ_[p]] Acris p).toRingHom.comp e.symm.toRingHom
  have g1 : ∀ b, g0 (iR p _ b) = aC (φA b) := fun b =>
    congrArg (fun z => aC (φA z)) (e.symm_apply_apply b)
  obtain ⟨G, Ga⟩ := ex_M acris_eq_zero_of_p_mul_eq_zero₂ g0 fun b hb => by rw [g1]; exact φJ hb
  exact ⟨G, fun b => by rw [Ga, g1]⟩
def psM : AmaxWithCoefficients p ℤ_[p] →+* Acris p := (exists_amax_to_acris_frobenius (p := p)).choose
theorem frobeniusAmaxToAcris_ainf (b : Ainf p) : psM (aM p _ (iR p _ b)) = aC (φA b) := (exists_amax_to_acris_frobenius (p := p)).choose_spec b
theorem frobeniusAmaxToAcris_galois (g : Γ p) (z) : psM ((mσ ℤ_[p] g).M z) = eA (good_σ g) (psM z) :=
  amax_ringHom_ext (fun _ => acris_eq_zero_of_p_mul_eq_zero₂ _) (fun _ => C_haus) (psM.comp (mσ ℤ_[p] g).M)
    ((eA (good_σ g)).toRingHom.comp psM) (fun b => by
      simp only [RingHom.comp_apply]
      rw [Mor.M_alg, Mor.morphism_map_ainf, frobeniusAmaxToAcris_ainf, frobeniusAmaxToAcris_ainf]
      simp [mσ, eA_aC_eq_aC_map, σA_φA]) z
theorem frobeniusAmaxToAcris_frobenius (z) : psM ((mφ p ℤ_[p]).M z) = eA good_φ (psM z) :=
  amax_ringHom_ext (fun _ => acris_eq_zero_of_p_mul_eq_zero₂ _) (fun _ => C_haus) (psM.comp (mφ p ℤ_[p]).M)
    ((eA good_φ).toRingHom.comp psM) (fun b => by
      simp only [RingHom.comp_apply]
      rw [Mor.M_alg, Mor.morphism_map_ainf, frobeniusAmaxToAcris_ainf, frobeniusAmaxToAcris_ainf]
      simp [mφ, eA_aC_eq_aC_map]) z
theorem cM_ps (z) : cM p ℤ_[p] (psM z) = (mφ p ℤ_[p]).M z :=
  amax_ringHom_ext amax_eq_zero_of_p_mul_eq_zero₂ (fun _ => M_haus) ((cM p ℤ_[p]).comp psM) (mφ p ℤ_[p]).M (fun b => by
    simp only [RingHom.comp_apply]
    rw [frobeniusAmaxToAcris_ainf, φM_i]
    exact cM_alg _) z
def psB : BmaxPlusWithCoefficients p ℤ_[p] →+* Bcris p :=
  IsLocalization.Away.lift (p : AmaxWithCoefficients p ℤ_[p]) (g := (cB (p := p) : Acris p →+* Bcris p).comp psM)
    (by rw [map_natCast]; exact isUnit_p_bcris)
theorem frobeniusBmaxToBcris_amax (z : AmaxWithCoefficients p ℤ_[p]) : psB (mB p _ z) = cB (psM z) := IsLocalization.Away.lift_eq _ _ _
theorem bmax_to_bcris_ringHom_ext {f g : BmaxPlusWithCoefficients p ℤ_[p] →+* Bcris p} (h : ∀ z, f (mB p _ z) = g (mB p _ z)) (x) : f x = g x :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p ℤ_[p])) (RingHom.ext h)) x
theorem frobeniusBmaxToBcris_galois (g : Γ p) (x) : psB ((mσ ℤ_[p] g).B x) = σB g (psB x) :=
  bmax_to_bcris_ringHom_ext (f := psB.comp (mσ ℤ_[p] g).B) (g := (σB g : Bcris p →+* Bcris p).comp psB) (fun z => by
    simp only [RingHom.comp_apply]
    rw [Mor.B_alg, frobeniusBmaxToBcris_amax, frobeniusBmaxToBcris_amax, frobeniusAmaxToAcris_galois]
    exact (extendBcris_acrisToBcris _ _).symm) x
theorem frobeniusBmaxToBcris_frobenius (x) : psB ((mφ p ℤ_[p]).B x) = φB (psB x) :=
  bmax_to_bcris_ringHom_ext (f := psB.comp (mφ p ℤ_[p]).B) (g := (φB (p := p) : Bcris p →+* Bcris p).comp psB) (fun z => by
    simp only [RingHom.comp_apply]
    rw [Mor.B_alg, frobeniusBmaxToBcris_amax, frobeniusBmaxToBcris_amax, frobeniusAmaxToAcris_frobenius]
    exact (extendBcris_acrisToBcris _ _).symm) x
theorem frobeniusBmaxToBcris_ainf (b : Ainf p) : psB (iB ℤ_[p] b) = cB (aC (φA b)) := by
  rw [← frobeniusAmaxToAcris_ainf, ← frobeniusBmaxToBcris_amax]; rfl
theorem frobeniusBmaxToBcris_padicInt (a : ℤ_[p]) : psB (aB ℤ_[p] a) = algebraMap _ _ a := by
  have := aR_alg (p := p) (A := ℤ_[p]) a
  change psB (rB p _ (aR p _ a)) = _
  rw [show aR p ℤ_[p] a = iR p _ (algebraMap _ _ a) from this]
  change psB (iB ℤ_[p] _) = _
  rw [frobeniusBmaxToBcris_ainf, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
theorem isUnit_frobeniusBmaxToBcris_period : IsUnit (psB (tB p ℤ_[p])) := by
  rw [((t_mu (A := ℤ_[p])).map psB).isUnit_iff]
  change IsUnit (psB (iB ℤ_[p] _))
  rw [frobeniusBmaxToBcris_ainf]
  exact mu_unit (good_φ.mu _ ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩)
theorem βT_ps (x : BmaxPlusWithCoefficients p ℤ_[p]) : βT ℤ_[p] (psB x) = bT p _ (fB ℤ_[p] x) := by
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p ℤ_[p]))
    (j := (βT ℤ_[p]).toRingHom.comp psB) (k := (bT p ℤ_[p]).comp (fB ℤ_[p])) (RingHom.ext fun z => ?_)) x
  change βT ℤ_[p] (psB (mB p _ z)) = bT p _ ((mφ p ℤ_[p]).B (mB p _ z))
  rw [frobeniusBmaxToBcris_amax, βT_c, cM_ps, Mor.B_alg]
theorem frobeniusBmaxToBcris_injective : Function.Injective (psB (p := p)) := (injective_iff_map_eq_zero _).2 fun x hx => by
  have := βT_ps x
  rw [hx, map_zero, eq_comm, map_eq_zero_iff _ (bT_injective coef_padicInt₂), map_eq_zero_iff _ (BreuilKisin.CoefficientPeriodRings.phi_inj coef_padicInt₂)] at this
  exact this
end
end EichlerShimuraIwahori.FrobeniusBmaxToBcris
end
section
open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin PeriodModulesAndTowers PeriodModulesAndTowers.PeriodRingRegularity EichlerShimuraIwahori.LinearFormsTensorSeparate EichlerShimuraIwahori.FrobeniusIterateFixedPoints EichlerShimuraIwahori.CrystallineFrobeniusInjective EichlerShimuraIwahori.CrystallineFrobeniusSpan EichlerShimuraIwahori.FrobeniusBmaxToBcris
namespace EichlerShimuraIwahori.BmaxPeriodColumns
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def J : BmaxPlusWithCoefficients p ℤ_[p] →+* BQ p := bcrisIncludeRight.comp psB
theorem J_apply (z : BmaxPlusWithCoefficients p ℤ_[p]) : J z = bcrisIncludeRight (psB z) := rfl
theorem J_a (a : ℤ_[p]) : J (aB ℤ_[p] a) = algebraMap (Qp p) (BQ p) (algebraMap ℤ_[p] (Qp p) a) := by
  rw [J_apply, frobeniusBmaxToBcris_padicInt]
  change (1 : Qp p) ⊗ₜ[ℤ_[p]] (algebraMap ℤ_[p] (Bcris p) a) = (algebraMap ℤ_[p] (Qp p) a) ⊗ₜ[ℤ_[p]] 1
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
theorem J_g (g : Γ p) (z : BmaxPlusWithCoefficients p ℤ_[p]) : J (gB ℤ_[p] g z) = coeffTensorMap (Qp p) (σB g) (J z) := by
  rw [J_apply, J_apply, frobeniusBmaxToBcris_galois, cm_j]
theorem ps_iter (k : ℕ) (z : BmaxPlusWithCoefficients p ℤ_[p]) : psB ((fB (p := p) ℤ_[p])^[k] z) = (φB (p := p))^[k] (psB z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', frobeniusBmaxToBcris_frobenius, ih]
theorem J_f (k : ℕ) (z : BmaxPlusWithCoefficients p ℤ_[p]) : pr k (J z) = J ((fB (p := p) ℤ_[p])^[k] z) := by
  rw [J_apply, J_apply, frobeniusIterate_bcrisInclusion, ps_iter]
theorem J_inj : Function.Injective (J (p := p)) := (injective_iff_map_eq_zero _).2 fun x hx =>
  frobeniusBmaxToBcris_injective (by rw [one_inj isUnit_p_bcris hx, map_zero])
theorem J_mv (M : Matrix (Fin n) (Fin n) ℤ_[p]) (v : Fin n → BmaxPlusWithCoefficients p ℤ_[p]) (l : Fin n) :
    J ((M.map (aB ℤ_[p]) *ᵥ v) l) =
      ((M.map (algebraMap _ (Qp p))).map (algebraMap _ (BQ p)) *ᵥ fun l => J (v l)) l := by
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, J_a]
theorem col_mem {d : ℕ} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) ℤ_[p]} {P : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p ℤ_[p])}
    (hP : BreuilKisin.Inv H ρ P) (j : Fin d) : (fun l => J (P l j)) ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H (PerfectRingCohomology.toQ ρ) := fun g hg => by
  funext l
  have h := congrArg J (congrFun (congrFun (hP g hg) l) j)
  rw [← h, Matrix.mul_apply]
  simp only [map_sum, map_mul, Matrix.map_apply, J_a, J_g]
  rfl
theorem maxT : Max p := fun n H ρ f E T ho hr => by
  have key : ∀ (k : ℕ → ℕ) (v : Fin n → BmaxPlusWithCoefficients p ℤ_[p]) (e : ℕ) (l : Fin n),
      J (((T e).map (aB ℤ_[p]) *ᵥ fun l => (fB (p := p) ℤ_[p])^[k e] (v l)) l) =
        (((T e).map (algebraMap _ (Qp p))).map (algebraMap _ (BQ p)) *ᵥ phi (k e) fun l => J (v l)) l := fun k v e l => by
    rw [J_mv, phi_eq]
    simp only [J_f]
  refine ⟨fun h _ hk x hx => ?_, fun d h s P Q hP hPQ hs => ?_⟩
  · have h1 := hk (fun l => J (x l 0)) (col_mem hx 0)
    ext l c
    obtain rfl := Subsingleton.elim c 0
    refine J_inj ?_
    rw [Matrix.sum_apply, map_sum, Matrix.zero_apply, map_zero]
    have h2 := congrFun h1 l
    rw [Finset.sum_apply] at h2
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) h2
    exact key (fun e => f * e) (fun l => x l 0) e l
  · obtain ⟨u, hu⟩ := (isUnit_frobeniusBmaxToBcris_period (p := p)).map (bcrisIncludeRight (p := p))
    have hu' : J (tB p ℤ_[p]) ^ h = (u ^ h).val := by rw [Units.val_pow_eq_pow_val, hu]; rfl
    refine EichlerShimuraIwahori.CrystallineFrobeniusSpan.span n d H (PerfectRingCohomology.toQ ρ) f E s _ (P.map J) (((u ^ h)⁻¹).val • Q.map J) ho hr ?_
      (fun j => col_mem hP j) fun j => ?_
    · rw [Matrix.mul_smul, ← Matrix.map_mul, hPQ]
      ext a b
      simp [Matrix.one_apply, apply_ite J, Matrix.smul_apply, hu']
      rw [← mul_pow, Units.inv_mul, one_pow]
    · funext l
      have h2 := congrArg J (congrFun (congrFun hs l) j)
      rw [Matrix.sum_apply, map_sum, Matrix.zero_apply, map_zero] at h2
      rw [Finset.sum_apply]
      refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) h2
      exact (key (fun e => f * e + s) (fun l => P l j) e l).symm
end
end EichlerShimuraIwahori.BmaxPeriodColumns
end
section
namespace EichlerShimuraIwahori
theorem fixPhi (p : ℕ) [Fact p.Prime] : FixPhi p := CrystallineFrobeniusInjective.fix_all
theorem span_holds₂ (p : ℕ) [Fact p.Prime] : Span p := CrystallineFrobeniusSpan.span
theorem maxT (p : ℕ) [Fact p.Prime] : Max p := BmaxPeriodColumns.maxT
end EichlerShimuraIwahori
end
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusOnPeriodVectors
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}
abbrev CoefficientLinearFrobenius (p : ℕ) [Fact p.Prime] : BQ p →ₐ[Qp p] BQ p := coeffTensorMap (Qp p) (φB (p := p))
def FrobeniusPowOnVectors (f : ℕ) : Module.End (Qp p) (Fin n → BQ p) := ((CoefficientLinearFrobenius p ^ f : BQ p →ₐ[Qp p] BQ p).toLinearMap).compLeft (Fin n)
theorem frobeniusEnd_apply (f : ℕ) (x : Fin n → BQ p) : FrobeniusPowOnVectors f x = phi f x := by
  funext l
  change (CoefficientLinearFrobenius p ^ f) (x l) = (CoefficientLinearFrobenius p)^[f] (x l)
  rw [AlgHom.coe_pow]
theorem phi_add (a b : ℕ) (x : Fin n → BQ p) : phi (a + b) x = phi a (phi b x) := by
  funext l
  simp only [phi, Function.iterate_add_apply]
theorem frobeniusEnd_pow_apply (f e : ℕ) (x : Fin n → BQ p) : (FrobeniusPowOnVectors f ^ e) x = phi (f * e) x := by
  induction e generalizing x with
  | zero => funext l; simp [phi]
  | succ e ih => rw [pow_succ', Module.End.mul_apply, ih, frobeniusEnd_apply, mul_add, mul_one, add_comm, phi_add]
theorem sum_eq (f E : ℕ) (a : ℕ → Qp p) (x : Fin n → BQ p) :
    aeval (FrobeniusPowOnVectors (n := n) (p := p) f) (∑ e ∈ Finset.range E, monomial e (a e)) x = ∑ e ∈ Finset.range E, a e • phi (f * e) x := by
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [aeval_monomial, Module.algebraMap_end_eq_smul_id, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, frobeniusEnd_pow_apply]
theorem scalarFrobeniusSumKills_iff_aeval {H : Subgroup (Γ p)} {ρ : LRep p n} {f E : ℕ} {a : ℕ → Qp p} :
    ScalarFrobeniusSumKills H ρ f E a ↔ ∀ x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ, aeval (FrobeniusPowOnVectors (n := n) (p := p) f) (∑ e ∈ Finset.range E, monomial e (a e)) x = 0 := by
  simp only [ScalarFrobeniusSumKills, sum_eq]
theorem polynomialKillsDcris_iff_aeval {H : Subgroup (Γ p)} {ρ : LRep p n} {f : ℕ} {Q : (Qp p)[X]} :
    PolynomialKillsDcris H ρ f Q ↔ ∀ x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ, aeval (FrobeniusPowOnVectors (n := n) (p := p) f) Q x = 0 := by
  rw [PolynomialKillsDcris, scalarFrobeniusSumKills_iff_aeval]
  simp only [← Polynomial.as_sum_range]
theorem poly (H : Subgroup (Γ p)) (ρ : LRep p n) (f E : ℕ) (a : ℕ → Qp p) :
    ScalarFrobeniusSumKills H ρ f E a ↔ PolynomialKillsDcris H ρ f (∑ e ∈ Finset.range E, monomial e (a e)) := by
  rw [scalarFrobeniusSumKills_iff_aeval, polynomialKillsDcris_iff_aeval]
theorem scal (H : Subgroup (Γ p)) (ρ : LRep p n) (f E : ℕ) (a : ℕ → Qp p) :
    ScalarFrobeniusSumKills H ρ f E a ↔ MatrixFrobeniusSumKills H ρ f E fun e => Matrix.scalar _ (a e) := by
  have : ∀ (c : Qp p) (y : Fin n → BQ p), (Matrix.scalar (Fin n) c).map (algebraMap _ (BQ p)) *ᵥ y = c • y := fun c y => by
    funext l
    rw [Matrix.scalar_apply, Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal, Pi.smul_apply, Algebra.smul_def]
  simp only [ScalarFrobeniusSumKills, MatrixFrobeniusSumKills, this]
theorem mul (H : Subgroup (Γ p)) (ρ : LRep p n) (f : ℕ) (Q R : (Qp p)[X]) (h : PolynomialKillsDcris H ρ f Q) : PolynomialKillsDcris H ρ f (R * Q) := by
  rw [polynomialKillsDcris_iff_aeval] at h ⊢
  intro x hx
  rw [map_mul, Module.End.mul_apply, h x hx, map_zero]
theorem add (H : Subgroup (Γ p)) (ρ : LRep p n) (f : ℕ) (Q R : (Qp p)[X]) (h : PolynomialKillsDcris H ρ f Q) (h' : PolynomialKillsDcris H ρ f R) :
    PolynomialKillsDcris H ρ f (Q + R) := by
  rw [polynomialKillsDcris_iff_aeval] at h h' ⊢
  intro x hx
  rw [map_add, LinearMap.add_apply, h x hx, h' x hx, add_zero]
theorem phi_mulVec (k : ℕ) (M : Matrix (Fin m) (Fin n) (Qp p)) (x : Fin n → BQ p) :
    phi k (M.map (algebraMap _ (BQ p)) *ᵥ x) = M.map (algebraMap _ (BQ p)) *ᵥ phi k x := by
  funext l
  change (CoefficientLinearFrobenius p)^[k] _ = _
  rw [← AlgHom.coe_pow]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, AlgHom.commutes, phi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← AlgHom.coe_pow]
theorem res (H H' : Subgroup (Γ p)) (ρ ρ' : LRep p n) (X : GL (Fin n) (Qp p)) (f : ℕ) (Q : (Qp p)[X]) (le : H ≤ H')
    (e : ∀ g ∈ H', ρ' g = X * ρ g * X⁻¹) (h : PolynomialKillsDcris H ρ f Q) : PolynomialKillsDcris H' ρ' f Q := by
  intro x hx
  have key := h (PerfectRingCohomology.PhiModuleAlgebra.mv _ X⁻¹.val x) fun g hg => by
    have h1 := hx g (le hg)
    rw [e g (le hg)] at h1
    change PerfectRingCohomology.PhiModuleAlgebra.mv _ _ _ = _ at h1
    change PerfectRingCohomology.PhiModuleAlgebra.mv _ _ _ = _
    rw [PerfectRingCohomology.PhiModuleAlgebra.mv_app X⁻¹.val x] 
    rw [PerfectRingCohomology.PhiModuleAlgebra.cm_mulVec, ← PerfectRingCohomology.PhiModuleAlgebra.mv_app, PerfectRingCohomology.PhiModuleAlgebra.mv_mv]
    conv_rhs => rw [← h1, ← PerfectRingCohomology.PhiModuleAlgebra.mv_app, PerfectRingCohomology.PhiModuleAlgebra.mv_mv]
    congr 1
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  have e1 : ∀ k, phi k (PerfectRingCohomology.PhiModuleAlgebra.mv _ X⁻¹.val x) = PerfectRingCohomology.PhiModuleAlgebra.mv _ X⁻¹.val (phi k x) := fun k => phi_mulVec k _ x
  simp only [e1, ← map_smul, ← map_sum] at key
  have := congrArg (PerfectRingCohomology.PhiModuleAlgebra.mv _ X.val) key
  rw [PerfectRingCohomology.PhiModuleAlgebra.mv_mv, ← Units.val_mul, mul_inv_cancel, Units.val_one, PerfectRingCohomology.PhiModuleAlgebra.mv_one, map_zero] at this
  exact this
end EichlerShimuraIwahori.FrobeniusOnPeriodVectors
end
end
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial EichlerShimuraIwahori.FrobeniusOnPeriodVectors
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.PeriodMatrixDeterminant
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
abbrev CoefficientLinearGaloisAction (g : Γ p) : BQ p →ₐ[Qp p] BQ p := coeffTensorMap (Qp p) (σB g)
abbrev cM {a b : Type} (A : Matrix a b (Qp p)) : Matrix a b (BQ p) := A.map (algebraMap _ (BQ p))
theorem nt : Nontrivial (BQ p) := PadicHodge.V.nontrivial_tens.1
theorem cM_inj {a b : Type} {A A' : Matrix a b (Qp p)} (h : cM A = cM A') : A = A' := by
  have := nt (p := p)
  exact Matrix.map_injective (algebraMap (Qp p) (BQ p)).injective h
theorem cM_mul {a b c : Type} [Fintype b] (A : Matrix a b (Qp p)) (A' : Matrix b c (Qp p)) : cM (A * A') = cM A * cM A' :=
  Matrix.map_mul
theorem cM_one {a : Type} [Fintype a] [DecidableEq a] : cM (1 : Matrix a a (Qp p)) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
variable {a b c : Type} [Fintype b]
theorem mm (g : BQ p →ₐ[Qp p] BQ p) (M : Matrix a b (BQ p)) (N : Matrix b c (BQ p)) : (M * N).map g = M.map g * N.map g :=
  Matrix.map_mul (f := (g : BQ p →+* BQ p))
theorem mc (g : BQ p →ₐ[Qp p] BQ p) (A : Matrix a c (Qp p)) : (cM A).map g = cM A := Matrix.ext fun _ _ => g.commutes _
theorem m1 (g : BQ p →ₐ[Qp p] BQ p) [Fintype a] [DecidableEq a] : (1 : Matrix a a (BQ p)).map g = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem mv (g : BQ p →ₐ[Qp p] BQ p) (M : Matrix a b (BQ p)) (x : b → BQ p) :
    (fun l => g ((M *ᵥ x) l)) = M.map g *ᵥ fun l => g (x l) :=
  funext fun l => RingHom.map_mulVec (g : BQ p →+* BQ p) M x l
theorem md (g : BQ p →ₐ[Qp p] BQ p) (M : Matrix (Fin n) (Fin n) (BQ p)) : (M.map g).det = g M.det :=
  ((g : BQ p →+* BQ p).map_det M).symm
theorem matrix_map_frobenius_iterate (M : Matrix a c (BQ p)) (f : ℕ) : M.map (coeffTensorMap (Qp p) (φB (p := p)))^[f] = M.map (CoefficientLinearFrobenius p ^ f) := by
  rw [AlgHom.coe_pow]
variable {H : Subgroup (Γ p)} {ρ : LRep p n}
theorem col_mem {W : Matrix (Fin n) (Fin n) (BQ p)} (h : ∀ g ∈ H, act σB ρ g W = W) (j : Fin n) :
    (fun l => W l j) ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ := fun g hg => funext fun l => congrFun (congrFun (h g hg) l) j
theorem coord {W : GL (Fin n) (BQ p)} (h : ∀ g ∈ H, act σB ρ g W.val = W.val) {x : Fin n → BQ p}
    (hx : x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ) {g : Γ p} (hg : g ∈ H) (l : Fin n) : CoefficientLinearGaloisAction g ((W⁻¹.val *ᵥ x) l) = (W⁻¹.val *ᵥ x) l := by
  have h0 : cM (ρ g).val * W.val.map (CoefficientLinearGaloisAction g) = W.val := h g hg
  have h1 : cM (ρ g).val *ᵥ (fun l => CoefficientLinearGaloisAction g (x l)) = x := hx g hg
  have h2 : W.val.map (CoefficientLinearGaloisAction g) * W⁻¹.val.map (CoefficientLinearGaloisAction g) = 1 := by
    rw [← mm, ← Units.val_mul, mul_inv_cancel, Units.val_one, m1]
  have h3 : W⁻¹.val * cM (ρ g).val = W⁻¹.val.map (CoefficientLinearGaloisAction g) := by
    calc W⁻¹.val * cM (ρ g).val = W⁻¹.val * cM (ρ g).val * (W.val.map (CoefficientLinearGaloisAction g) * W⁻¹.val.map (CoefficientLinearGaloisAction g)) := by rw [h2, Matrix.mul_one]
      _ = W⁻¹.val * (cM (ρ g).val * W.val.map (CoefficientLinearGaloisAction g)) * W⁻¹.val.map (CoefficientLinearGaloisAction g) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h0, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have := congrFun (mv (CoefficientLinearGaloisAction g) W⁻¹.val x) l
  refine this.trans ?_
  conv_rhs => rw [← h1, Matrix.mulVec_mulVec, h3]
theorem map_frobenius_pow_mul_eq {W : Matrix (Fin n) (Fin n) (BQ p)} {A : Matrix (Fin n) (Fin n) (Qp p)} {f : ℕ}
    (h : W.map (CoefficientLinearFrobenius p ^ f) = W * cM A) (e : ℕ) : W.map (CoefficientLinearFrobenius p ^ (f * e)) = W * cM (A ^ e) := by
  induction e with
  | zero => simp [cM_one]; ext; simp
  | succ e ih =>
    have : W.map (CoefficientLinearFrobenius p ^ (f * (e + 1))) = (W.map (CoefficientLinearFrobenius p ^ (f * e))).map (CoefficientLinearFrobenius p ^ f) := by
      rw [Matrix.map_map, mul_add, mul_one, add_comm, pow_add]; rfl
    rw [this, ih, mm, h, mc, pow_succ', cM_mul, Matrix.mul_assoc]
theorem phi_W (k : ℕ) (M : Matrix (Fin n) (Fin n) (BQ p)) (x : Fin n → BQ p) : phi k (M *ᵥ x) = M.map (CoefficientLinearFrobenius p ^ k) *ᵥ phi k x := by
  have := mv (CoefficientLinearFrobenius p ^ k) M x
  rw [AlgHom.coe_pow] at this ⊢
  exact this
theorem phi_fix {f : ℕ} {c : Fin n → BQ p} (h : ∀ l, (CoefficientLinearFrobenius p)^[f] (c l) = c l) (e : ℕ) : phi (f * e) c = c :=
  funext fun l => by
    rw [phi, Function.iterate_mul]
    exact Function.IsFixedPt.iterate (h l) e
theorem sum_W {W : Matrix (Fin n) (Fin n) (BQ p)} {A : Matrix (Fin n) (Fin n) (Qp p)} {f : ℕ}
    (h : W.map (CoefficientLinearFrobenius p ^ f) = W * cM A) {c : Fin n → BQ p} (hc : ∀ l, (CoefficientLinearFrobenius p)^[f] (c l) = c l) (E : ℕ) (a : ℕ → Qp p) :
    ∑ e ∈ Finset.range E, a e • phi (f * e) (W *ᵥ c) = (W * cM (∑ e ∈ Finset.range E, a e • A ^ e)) *ᵥ c := by
  have e1 : ∀ e, phi (f * e) (W *ᵥ c) = (W * cM (A ^ e)) *ᵥ c := fun e => by rw [phi_W, map_frobenius_pow_mul_eq h, phi_fix hc]
  have e2 : cM (∑ e ∈ Finset.range E, a e • A ^ e) = ∑ e ∈ Finset.range E, a e • cM (A ^ e) := by
    refine (map_sum (algebraMap (Qp p) (BQ p)).mapMatrix _ _).trans (Finset.sum_congr rfl fun e _ => Matrix.ext fun i j => ?_)
    change algebraMap (Qp p) (BQ p) (a e * (A ^ e) i j) = a e • algebraMap (Qp p) (BQ p) ((A ^ e) i j)
    rw [map_mul, Algebra.smul_def]
  simp only [e1]
  rw [e2, Matrix.mul_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mulVec]
theorem cM_smul {a c : Type} (t : Qp p) (M : Matrix a c (Qp p)) : cM (t • M) = algebraMap _ (BQ p) t • cM M :=
  Matrix.ext fun i j => by
    change algebraMap (Qp p) (BQ p) (t * M i j) = algebraMap _ (BQ p) t * algebraMap (Qp p) (BQ p) (M i j)
    rw [map_mul]
theorem map_smul' {a c : Type} (g : BQ p →ₐ[Qp p] BQ p) (t : BQ p) (M : Matrix a c (BQ p)) : (t • M).map g = g t • M.map g :=
  Matrix.ext fun i j => by simp
theorem tw (H : Subgroup (Γ p)) (ρ ρ' : LRep p n) (χ : LRep p 1) (f : ℕ) (A : Matrix (Fin n) (Fin n) (Qp p)) (c : Qp p)
    (e : ∀ g ∈ H, (ρ' g).val = (χ g).val 0 0 • (ρ g).val) (h : HasFrobeniusMatrix H ρ f A) (h' : HasFrobeniusMatrix H χ f (Matrix.scalar _ c)) :
    HasFrobeniusMatrix H ρ' f (c • A) := by
  obtain ⟨W, w1, w2⟩ := h
  obtain ⟨w, v1, v2⟩ := h'
  rw [matrix_map_frobenius_iterate] at w2 v2
  let u : (BQ p)ˣ := Matrix.GeneralLinearGroup.det w
  have hu : u.val = w.val 0 0 := Matrix.det_fin_one _
  refine ⟨⟨u.val • W.val, u⁻¹.val • W⁻¹.val, ?_, ?_⟩, fun g hg => ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  · have a1 : algebraMap _ (BQ p) ((χ g).val 0 0) * CoefficientLinearGaloisAction g u.val = u.val := by
      rw [hu]
      have := congrFun (congrFun (v1 g hg) 0) 0
      simp only [act, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply] at this
      exact this
    have a2 : cM (ρ g).val * W.val.map (CoefficientLinearGaloisAction g) = W.val := w1 g hg
    change cM (ρ' g).val * (u.val • W.val).map (CoefficientLinearGaloisAction g) = u.val • W.val
    rw [map_smul', e g hg, cM_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm, a1, a2]
  · have a1 : (CoefficientLinearFrobenius p ^ f) u.val = u.val * algebraMap _ (BQ p) c := by
      rw [hu]
      have := congrFun (congrFun v2 0) 0
      simpa only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq] using this
    rw [matrix_map_frobenius_iterate]
    change (u.val • W.val).map (CoefficientLinearFrobenius p ^ f) = (u.val • W.val) * cM (c • A)
    rw [map_smul', w2, a1, cM_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (algebraMap _ _ c)]
theorem unit (H : Subgroup (Γ p)) (ρ : LRep p n) (f : ℕ) (A : Matrix (Fin n) (Fin n) (Qp p)) (h : HasFrobeniusMatrix H ρ f A) : IsUnit A := by
  obtain ⟨W, -, w2⟩ := h
  rw [matrix_map_frobenius_iterate] at w2
  have := nt (p := p)
  have hd := congrArg Matrix.det w2
  rw [md, Matrix.det_mul] at hd
  have u1 : IsUnit W.val.det := (Matrix.isUnit_iff_isUnit_det _).1 W.isUnit
  have u2 : IsUnit (A.map (algebraMap _ (BQ p))).det := by
    have := u1.map (CoefficientLinearFrobenius p ^ f)
    rw [hd] at this
    exact isUnit_of_mul_isUnit_right this
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro e0
  rw [show (A.map (algebraMap _ (BQ p))).det = algebraMap _ (BQ p) A.det from ((algebraMap (Qp p) (BQ p)).map_det A).symm, e0, map_zero] at u2
  exact not_isUnit_zero u2
theorem det (H : Subgroup (Γ p)) (ρ : LRep p n) (χ : LRep p 1) (f : ℕ) (A : Matrix (Fin n) (Fin n) (Qp p))
    (e : ∀ g ∈ H, (χ g).val 0 0 = (ρ g).val.det) (h : HasFrobeniusMatrix H ρ f A) : HasFrobeniusMatrix H χ f (Matrix.scalar _ A.det) := by
  obtain ⟨W, w1, w2⟩ := h
  rw [matrix_map_frobenius_iterate] at w2
  refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) (Matrix.GeneralLinearGroup.det W), fun g hg => ?_, ?_⟩
  · have a2 : cM (ρ g).val * W.val.map (CoefficientLinearGaloisAction g) = W.val := w1 g hg
    have := congrArg Matrix.det a2
    rw [Matrix.det_mul, md, show (cM (ρ g).val).det = algebraMap _ (BQ p) (ρ g).val.det from ((algebraMap (Qp p) (BQ p)).map_det _).symm] at this
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [act, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, e g hg]
    simp at this ⊢
    exact this
  · rw [matrix_map_frobenius_iterate]
    have := congrArg Matrix.det w2
    rw [md, Matrix.det_mul, show (cM A).det = algebraMap _ (BQ p) A.det from ((algebraMap (Qp p) (BQ p)).map_det _).symm] at this
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa using this
end EichlerShimuraIwahori.PeriodMatrixDeterminant
end
end
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial EichlerShimuraIwahori.FrobeniusOnPeriodVectors EichlerShimuraIwahori.PeriodMatrixDeterminant
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusMatrixUniqueness
theorem ex_pt (K S : Type) [Field K] [IsAlgClosed K] [CommRing S] [Nontrivial S] [Algebra K S] [Algebra.FiniteType K S] :
    Nonempty (S →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Algebra.FiniteType K (S ⧸ m) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) (Ideal.Quotient.mkₐ_surjective K m)
  have : Module.Finite K (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (S ⧸ m)
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := S ⧸ m)
  exact ⟨((AlgEquiv.ofBijective (Algebra.ofId K (S ⧸ m)) hb).symm : (S ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m)⟩
variable {K S : Type} [Field K] [IsAlgClosed K] [CommRing S] [Nontrivial S] [Algebra K S] {n : ℕ}
theorem conj {A A' : Matrix (Fin n) (Fin n) K} {C C' : Matrix (Fin n) (Fin n) S} (h1 : C * C' = 1)
    (h2 : A.map (algebraMap K S) * C = C * A'.map (algebraMap K S)) : ∃ X : GL (Fin n) K, A * X.val = X.val * A' := by
  classical
  let s : Finset S := Finset.univ.image (fun z : Fin n × Fin n => C z.1 z.2) ∪ Finset.univ.image (fun z : Fin n × Fin n => C' z.1 z.2)
  let T := Algebra.adjoin K (s : Set S)
  have hT : Algebra.FiniteType K T := (Subalgebra.fg_iff_finiteType _).1 ⟨s, rfl⟩
  have m1 : ∀ i j, C i j ∈ T := fun i j => Algebra.subset_adjoin (by simp [s]; exact Or.inl ⟨i, j, rfl⟩)
  have m2 : ∀ i j, C' i j ∈ T := fun i j => Algebra.subset_adjoin (by simp [s]; exact Or.inr ⟨i, j, rfl⟩)
  obtain ⟨ψ⟩ := ex_pt K T
  let D : Matrix (Fin n) (Fin n) T := fun i j => ⟨C i j, m1 i j⟩
  let D' : Matrix (Fin n) (Fin n) T := fun i j => ⟨C' i j, m2 i j⟩
  have inj : Function.Injective (Matrix.map · (T.val : T →+* S) : Matrix (Fin n) (Fin n) T → _) := Matrix.map_injective Subtype.val_injective
  have e1 : D * D' = 1 := inj (by
    change (D * D').map (T.val : T →+* S) = (1 : Matrix _ _ T).map (T.val : T →+* S)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact h1)
  have e2 : A.map (algebraMap K T) * D = D * A'.map (algebraMap K T) := inj (by
    change (A.map (algebraMap K T) * D).map (T.val : T →+* S) = (D * A'.map (algebraMap K T)).map (T.val : T →+* S)
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
    exact h2)
  have b : ∀ B : Matrix (Fin n) (Fin n) K, (B.map (algebraMap K T)).map (ψ : T →+* K) = B := fun B => Matrix.ext fun i j => ψ.commutes _
  have f1 : D.map (ψ : T →+* K) * D'.map (ψ : T →+* K) = 1 := by
    rw [← Matrix.map_mul, e1, Matrix.map_one _ (map_zero _) (map_one _)]
  have f2 := congrArg (Matrix.map · (ψ : T →+* K)) e2
  simp only [Matrix.map_mul, b] at f2
  exact ⟨⟨_, _, f1, mul_eq_one_comm.1 f1⟩, f2⟩
section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem iff (hF : FixPhi p) (H : Subgroup (Γ p)) (ρ : LRep p n) (f : ℕ) (A : Matrix (Fin n) (Fin n) (Qp p)) (Q : (Qp p)[X])
    (ho : IsOpen (H : Set (Γ p))) (hr : ResidueFieldDegreeDivides H f) (h : HasFrobeniusMatrix H ρ f A) : PolynomialKillsDcris H ρ f Q ↔ aeval A Q = 0 := by
  obtain ⟨W, w1, w2⟩ := h
  rw [matrix_map_frobenius_iterate] at w2
  have main : ∀ x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ, ∑ e ∈ Finset.range (Q.natDegree + 1), Q.coeff e • phi (f * e) x =
      (W.val * cM (aeval A Q)) *ᵥ (W⁻¹.val *ᵥ x) := fun x hx => by
    have := sum_W w2 (c := W⁻¹.val *ᵥ x) (fun l => (hF H f ho hr).1 _ fun g hg => coord w1 hx hg l) (Q.natDegree + 1) Q.coeff
    rw [← aeval_eq_sum_range, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at this
    exact this
  constructor
  · intro h
    have z : W.val * cM (aeval A Q) = 0 := by
      ext i j
      have hx : W.val *ᵥ Pi.single j 1 ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ := by
        rw [show W.val *ᵥ Pi.single j 1 = fun l => W.val l j from funext fun l => by simp]
        exact col_mem w1 j
      have := (main _ hx).symm.trans (h _ hx)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one] at this
      simpa using congrFun this i
    have z' := congrArg (W⁻¹.val * ·) z
    simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_zero] at z'
    exact cM_inj (z'.trans (Matrix.ext fun i j => by simp))
  · intro h x hx
    have := main x hx
    rw [h, show cM (0 : Matrix (Fin n) (Fin n) (Qp p)) = 0 from Matrix.ext fun i j => by simp] at this
    simpa using this
theorem uniq (hF : FixPhi p) (H : Subgroup (Γ p)) (ρ : LRep p n) (f : ℕ) (A A' : Matrix (Fin n) (Fin n) (Qp p))
    (ho : IsOpen (H : Set (Γ p))) (hr : ResidueFieldDegreeDivides H f) (h : HasFrobeniusMatrix H ρ f A) (h' : HasFrobeniusMatrix H ρ f A') : ∃ X : GL (Fin n) (Qp p), A' * X.val = X.val * A := by
  obtain ⟨W, w1, w2⟩ := h
  obtain ⟨V, v1, v2⟩ := h'
  rw [matrix_map_frobenius_iterate] at w2 v2
  have := nt (p := p)
  have fx : (V⁻¹.val * W.val).map (CoefficientLinearFrobenius p ^ f) = V⁻¹.val * W.val := Matrix.ext fun i j => by
    have := (hF H f ho hr).1 _ fun g hg => coord v1 (col_mem w1 j) hg i
    rw [Matrix.map_apply, AlgHom.coe_pow]
    exact this
  have e : V.val * (V⁻¹.val * W.val) = W.val := by
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have k := congrArg (Matrix.map · (CoefficientLinearFrobenius p ^ f)) e
  simp only [mm, fx, w2, v2] at k
  refine conj (S := BQ p) (C := V⁻¹.val * W.val) (C' := W⁻¹.val * V.val) ?_ ?_
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc W.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one]
  · have := congrArg (V⁻¹.val * ·) k
    simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at this
    simpa only [Units.val_mul] using this
end
end EichlerShimuraIwahori.FrobeniusMatrixUniqueness
end
end
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial EichlerShimuraIwahori.FrobeniusOnPeriodVectors EichlerShimuraIwahori.PeriodMatrixDeterminant
open PerfectRingCohomology.PhiModuleAlgebra (mv_mv mv_app cm_mv)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.CrystallineSubquotientRelation
variable {p : ℕ} [Fact p.Prime]
theorem mem_map {n m : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {τ : LRep p m} {M : Matrix (Fin m) (Fin n) (Qp p)}
    (e : ∀ g ∈ H, (τ g).val * M = M * (ρ g).val) {x : Fin n → BQ p} (hx : x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ) :
    PerfectRingCohomology.PhiModuleAlgebra.mv (Bcris p) M x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H τ := fun g hg => by
  change PerfectRingCohomology.PhiModuleAlgebra.mv (Bcris p) _ (fun l => coeffTensorMap (Qp p) (σB g) (PerfectRingCohomology.PhiModuleAlgebra.mv (Bcris p) M x l)) = _
  have h : PerfectRingCohomology.PhiModuleAlgebra.mv (Bcris p) _ _ = x := hx g hg
  rw [cm_mv, mv_mv, e g hg, ← mv_mv, h]
theorem subquotient_of_span (h2 : Span p) : EichlerShimuraIwahori.SubQ p := by
  intro n m H ρ τ f E T S A π hr hπ e t c k
  let b := (Module.finBasis (Qp p) A).equivFun.symm
  let f' := A.subtype ∘ₗ b.toLinearMap
  obtain ⟨l, hl⟩ := f'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (A.injective_subtype.comp b.injective))
  obtain ⟨s, hs⟩ := (π ∘ₗ b.toLinearMap).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (hπ.comp b.surjective))
  let ι := LinearMap.toMatrix' f'
  let L := LinearMap.toMatrix' l
  let q := LinearMap.toMatrix' (π ∘ₗ b.toLinearMap)
  let sM := LinearMap.toMatrix' s
  have h0 : L * ι = 1 := by
    rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]
  have h1 : q * sM = 1 := by
    rw [← LinearMap.toMatrix'_comp, hs, LinearMap.toMatrix'_id]
  have key : ∀ (M : Matrix (Fin n) (Fin n) (Qp p)) (N : Matrix (Fin m) (Fin m) (Qp p)),
      (∀ x : A, ∃ h : M *ᵥ x ∈ A, π ⟨_, h⟩ = N *ᵥ π x) →
      ∃ M' : Matrix (Fin (Module.finrank (Qp p) A)) (Fin (Module.finrank (Qp p) A)) (Qp p), M * ι = ι * M' ∧ q * M' = N * q := fun M N hm => by
    refine ⟨LinearMap.toMatrix' (b.symm.toLinearMap ∘ₗ
      (Matrix.toLin' M ∘ₗ f').codRestrict A fun x => (hm (b x)).1), Matrix.toLin'.injective (LinearMap.ext fun x => ?_),
      Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
    · simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, ι]
      simp [f']; rfl
    · simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, q]
      simp only [LinearMap.comp_apply]
      have := (hm (b x)).2
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact (congrArg π (Subtype.ext rfl)).trans this
  obtain ⟨υ, hυ, u⟩ := PerfectRingCohomology.PhiModuleAlgebra.ex_sub c.1 h0 fun g hg => (key _ _ (e g hg)).imp fun _ h => h.1
  have uq : ∀ g ∈ H, (τ g).val * q = q * (υ g).val := fun g hg => by
    obtain ⟨M', a1, a2⟩ := key _ _ (e g hg)
    have : (υ g).val = M' := by
      have := congrArg (L * ·) ((u g hg).symm.trans a1)
      simpa only [← Matrix.mul_assoc, h0, Matrix.one_mul] using this
    rw [this]
    exact a2.symm
  obtain ⟨-, W, hW⟩ : Crys H υ := (PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_subrep (S := Set.univ) h0 u ⟨c, fun _ _ _ => trivial⟩).1
  choose! T' t1 t2 using fun i (hi : i < E) => key (T i) (S i) (t i hi)
  refine h2 m _ H τ f E 0 S (cM q * W.val) (W⁻¹.val * cM sM) c.1.1 hr ?_ (fun j => ?_) fun j => ?_
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc W.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul,
      ← cM_mul, h1, cM_one]
  · have := mem_map uq (col_mem hW j)
    exact this
  · let y : Fin _ → BQ p := fun l => W.val l j
    have k1 := k (PerfectRingCohomology.PhiModuleAlgebra.mv (Bcris p) ι y) (mem_map u (col_mem hW j))
    have a1 : ∀ e ∈ Finset.range E, (T e).map (algebraMap _ (BQ p)) *ᵥ phi (f * e) (PerfectRingCohomology.PhiModuleAlgebra.mv (Bcris p) ι y) =
        PerfectRingCohomology.PhiModuleAlgebra.mv (Bcris p) ι (PerfectRingCohomology.PhiModuleAlgebra.mv (Bcris p) (T' e) (phi (f * e) y)) := fun e he => by
      rw [show phi (f * e) (PerfectRingCohomology.PhiModuleAlgebra.mv (Bcris p) ι y) = PerfectRingCohomology.PhiModuleAlgebra.mv (Bcris p) ι (phi (f * e) y) from phi_mulVec _ _ _, ← mv_app,
        mv_mv, mv_mv, t1 e (Finset.mem_range.1 he)]
    rw [Finset.sum_congr rfl a1, ← map_sum] at k1
    have z := congrArg (PerfectRingCohomology.PhiModuleAlgebra.mv (Bcris p) L) k1
    rw [mv_mv, h0, PerfectRingCohomology.PhiModuleAlgebra.mv_one, map_zero] at z
    have z2 := congrArg (PerfectRingCohomology.PhiModuleAlgebra.mv (Bcris p) q) z
    rw [map_sum, map_zero] at z2
    refine Eq.trans (Finset.sum_congr rfl fun e he => ?_) z2
    rw [mv_mv, t2 e (Finset.mem_range.1 he), ← mv_mv]
    exact congrArg _ (phi_mulVec _ _ _)
end EichlerShimuraIwahori.CrystallineSubquotientRelation
end
end
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial EichlerShimuraIwahori.FrobeniusOnPeriodVectors EichlerShimuraIwahori.PeriodMatrixDeterminant
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.BcrisInvariantsFrobeniusDegree
variable {p : ℕ} [Fact p.Prime]
theorem inv_W {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {e : Bcris p} (h : ∀ g ∈ K.fixingSubgroup, σB g e = e) :
    ∃ c : ℕ, ∃ w ∈ WittResidueFieldSet K, (p : Bcris p) ^ c * e = W.cB (W.aC w) := by
  obtain ⟨b, hb, e1⟩ := PeriodModulesAndTowers.PeriodRingRegularity.M_inv (K := K) (x := W.βT ℤ_[p] e) fun g hg => (W.βT_σ g e).symm.trans (congrArg _ (h g hg))
  obtain ⟨c, w, hw, e2⟩ := PeriodModulesAndTowers.PeriodRingRegularity.K0_W hb
  refine ⟨c, w, hw, PeriodModulesAndTowers.PeriodRingRegularity.βT_inj ?_⟩
  rw [map_mul, map_pow, map_natCast, e1, PeriodModulesAndTowers.PeriodRingRegularity.βT_a, ← e2, map_mul, map_pow, map_natCast]
def HasFrobeniusDegree (H : Subgroup (Γ p)) (g : Γ p) (a b : ℕ) : Prop := ∀ x : Fl p, IsFrobeniusPeriodic x → (∀ h ∈ H, σF h x = x) → σF g x ^ p ^ b = x ^ p ^ a
theorem HasFrobeniusDegree.of {H : Subgroup (Γ p)} {g : Γ p} {a b : ℕ} (d : Deg g a b) : HasFrobeniusDegree H g a b := fun _ hx _ => LocalCoefficients.Gal.galois_pow_eq_pow_of_deg d hx
theorem deg_w {K : PadicCoeffField p} {w : Ainf p} (hw : w ∈ WittResidueFieldSet K) {g : Γ p} {a b : ℕ} (d : HasFrobeniusDegree K.fixingSubgroup g a b) :
    LocalCoefficients.Gal.fr b (LocalCoefficients.Gal.sg g (LocalCoefficients.Gal.iT ((1 : Qp p) ⊗ₜ w))) = LocalCoefficients.Gal.fr a (LocalCoefficients.Gal.iT ((1 : Qp p) ⊗ₜ w)) := by
  rw [LocalCoefficients.Gal.sg, σB, LocalCoefficients.Gal.tmap_extB_iT, LocalCoefficients.Gal.fr_iT_apply, LocalCoefficients.Gal.fr_iT_apply]
  refine congrArg _ (congrArg ((1 : Qp p) ⊗ₜ ·) (WittVector.ext fun i => ?_))
  exact (LocalCoefficients.Gal.frobenius_pow_coeff _ _ _).trans ((d _ (hw i).1 (hw i).2).trans (LocalCoefficients.Gal.frobenius_pow_coeff a w i).symm)
theorem frobenius_pow_galois_of_hasFrobeniusDegree {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {x : BQ p} (hx : ∀ g ∈ H, CoefficientLinearGaloisAction g x = x) {g : Γ p} {a b : ℕ}
    (d : HasFrobeniusDegree H g a b) : (CoefficientLinearFrobenius p ^ b) (CoefficientLinearGaloisAction g x) = (CoefficientLinearFrobenius p ^ a) x := by
  obtain ⟨K, _, rfl⟩ := BreuilKisin.GaloisInvariantsOfPeriods.ex_K ho
  have R := PeriodModulesAndTowers.regCris (PeriodModulesAndTowers.sen p) (PeriodModulesAndTowers.frac p) K inferInstance
  have := R.dom
  obtain ⟨_, _⟩ := PeriodModulesAndTowers.FontainePeriodRegularity.ex_alg R.unit
  let _ := Algebra.TensorProduct.rightAlgebra (R := ℤ_[p]) (A := Qp p) (B := Bcris p)
  have := PeriodModulesAndTowers.FontainePeriodRegularity.tower (p := p) (A := Qp p) (B := Bcris p)
  obtain ⟨β, e, C⟩ := PeriodModulesAndTowers.FontainePeriodRegularity.regular_basis_aux R (Module.Free.chooseBasis ℚ_[p] (Qp p))
  refine Submodule.span_induction (p := fun y _ => (CoefficientLinearFrobenius p ^ b) (CoefficientLinearGaloisAction g y) = (CoefficientLinearFrobenius p ^ a) y) ?_ ?_ ?_ ?_
    (C.spE x fun g => hx g g.2)
  · rintro _ ⟨j, rfl⟩
    obtain ⟨c, w, hw, ew⟩ := inv_W (K := K) (e := e j) fun g hg => C.inv j ⟨g, hg⟩
    have e1 : ((p : Qp p) ^ c) • (algebraMap (Bcris p) (BQ p) (e j)) = LocalCoefficients.Gal.iT ((1 : Qp p) ⊗ₜ w) := by
      change ((p : Qp p) ^ c) • ((1 : Qp p) ⊗ₜ[ℤ_[p]] e j) = (1 : Qp p) ⊗ₜ[ℤ_[p]] (W.cB (W.aC w))
      have h1 : (p : Bcris p) ^ c * e j = ((p : ℤ_[p]) ^ c) • e j := by rw [Algebra.smul_def, map_pow, map_natCast]
      have h2 : ((p : Qp p) ^ c • (1 : Qp p)) = ((p : ℤ_[p]) ^ c) • (1 : Qp p) := by
        rw [Algebra.smul_def (R := ℤ_[p]), map_pow, map_natCast, smul_eq_mul]
      rw [← ew, TensorProduct.smul_tmul', h1, h2, TensorProduct.smul_tmul]
    have u0 : (p : Qp p) ^ c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have t : (CoefficientLinearFrobenius p ^ b) (CoefficientLinearGaloisAction g (((p : Qp p) ^ c) • (algebraMap (Bcris p) (BQ p) (e j)))) =
        (CoefficientLinearFrobenius p ^ a) (((p : Qp p) ^ c) • (algebraMap (Bcris p) (BQ p) (e j))) := by
      rw [e1]
      exact deg_w hw d
    rw [map_smul, map_smul, map_smul] at t
    have h3 := congrArg (fun y => ((p : Qp p) ^ c)⁻¹ • y) t
    simp only [inv_smul_smul₀ u0] at h3
    exact h3
  · simp
  · intro y z _ _ h h'
    simp only [map_add, h, h']
  · intro c y _ h
    simp only [map_smul, h]
end EichlerShimuraIwahori.BcrisInvariantsFrobeniusDegree
end
end
