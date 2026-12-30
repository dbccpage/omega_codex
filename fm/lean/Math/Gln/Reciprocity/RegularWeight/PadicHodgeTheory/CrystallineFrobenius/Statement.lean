import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.RamifiedTowerTraces
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.LinearFormsSeparate
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FontaineMinimalRelation
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
abbrev BQ (p : ℕ) [Fact p.Prime] : Type := Qp p ⊗[ℤ_[p]] Bcris p
def phi (k : ℕ) (x : Fin n → BQ p) : Fin n → BQ p := fun l => (coeffTensorMap (Qp p) (φB (p := p)))^[k] (x l)
def ResidueFieldDegreeDivides (H : Subgroup (Γ p)) (f : ℕ) : Prop :=
  0 < f ∧ ∀ x : Qp p, (∀ g ∈ H, g x = x) → ‖x‖ ≤ 1 → ‖x ^ p ^ f - x‖ < 1
def MatrixFrobeniusSumKills (H : Subgroup (Γ p)) (ρ : LRep p n) (f E : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) (Qp p)) : Prop :=
  ∀ x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ, ∑ e ∈ Finset.range E, (T e).map (algebraMap _ (BQ p)) *ᵥ phi (f * e) x = 0
def ScalarFrobeniusSumKills (H : Subgroup (Γ p)) (ρ : LRep p n) (f E : ℕ) (a : ℕ → Qp p) : Prop :=
  ∀ x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ, ∑ e ∈ Finset.range E, a e • phi (f * e) x = 0
def PolynomialKillsDcris (H : Subgroup (Γ p)) (ρ : LRep p n) (f : ℕ) (Q : (Qp p)[X]) : Prop := ScalarFrobeniusSumKills H ρ f (Q.natDegree + 1) Q.coeff
def HasFrobeniusMatrix (H : Subgroup (Γ p)) (ρ : LRep p n) (f : ℕ) (A : Matrix (Fin n) (Fin n) (Qp p)) : Prop :=
  ∃ W : GL (Fin n) (BQ p), (∀ g ∈ H, act σB ρ g W.val = W.val) ∧
    W.val.map (coeffTensorMap (Qp p) (φB (p := p)))^[f] = W.val * A.map (algebraMap _ (BQ p))
def IntegralFrobeniusSumKills (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) ℤ_[p]) (f E : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℤ_[p]) : Prop :=
  ∀ x : Matrix (Fin n) (Fin 1) (BmaxPlusWithCoefficients p ℤ_[p]), BreuilKisin.Inv H ρ x →
    ∑ e ∈ Finset.range E, (T e).map (BreuilKisin.aB (p := p) ℤ_[p]) * x.map (BreuilKisin.fB (p := p) ℤ_[p])^[f * e] = 0
variable (p)
def FixPhi : Prop := ∀ (H : Subgroup (Γ p)) (f : ℕ), IsOpen (H : Set (Γ p)) → ResidueFieldDegreeDivides H f →
  (∀ x : BQ p, (∀ g ∈ H, coeffTensorMap (Qp p) (σB g) x = x) → (coeffTensorMap (Qp p) (φB (p := p)))^[f] x = x) ∧
  ∀ x : BmaxPlusWithCoefficients p ℤ_[p], (∀ g ∈ H, BreuilKisin.gB ℤ_[p] g x = x) → (BreuilKisin.fB (p := p) ℤ_[p])^[f] x = x
def Span : Prop := ∀ (n d : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) (f E s : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) (Qp p))
  (P : Matrix (Fin n) (Fin d) (BQ p)) (Q : Matrix (Fin d) (Fin n) (BQ p)), IsOpen (H : Set (Γ p)) → ResidueFieldDegreeDivides H f → P * Q = 1 →
  (∀ j, (fun l => P l j) ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ) →
  (∀ j, ∑ e ∈ Finset.range E, (T e).map (algebraMap _ (BQ p)) *ᵥ phi (f * e + s) (fun l => P l j) = 0) → MatrixFrobeniusSumKills H ρ f E T
def Max : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) ℤ_[p]) (f E : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℤ_[p]),
  IsOpen (H : Set (Γ p)) → ResidueFieldDegreeDivides H f →
  (∀ h, BreuilKisin.IsCrystallineWithBasis H ρ h → MatrixFrobeniusSumKills H (PerfectRingCohomology.toQ ρ) f E (fun e => (T e).map (algebraMap _ _)) → IntegralFrobeniusSumKills H ρ f E T) ∧
  ∀ (d h s : ℕ) (P : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p ℤ_[p])) (Q : Matrix (Fin d) (Fin n) (BmaxPlusWithCoefficients p ℤ_[p])), BreuilKisin.Inv H ρ P →
    P * Q = tB p ℤ_[p] ^ h • (1 : Matrix (Fin n) (Fin n) _) →
    ∑ e ∈ Finset.range E, (T e).map (BreuilKisin.aB (p := p) ℤ_[p]) * P.map (BreuilKisin.fB (p := p) ℤ_[p])^[f * e + s] = 0 →
    MatrixFrobeniusSumKills H (PerfectRingCohomology.toQ ρ) f E fun e => (T e).map (algebraMap _ _)
def SubQ : Prop := ∀ (n m : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) (τ : LRep p m) (f E : ℕ)
  (T : ℕ → Matrix (Fin n) (Fin n) (Qp p)) (S : ℕ → Matrix (Fin m) (Fin m) (Qp p))
  (A : Submodule (Qp p) (Fin n → Qp p)) (π : A →ₗ[Qp p] (Fin m → Qp p)), ResidueFieldDegreeDivides H f → Function.Surjective π →
  (∀ g ∈ H, ∀ x : A, ∃ h : (ρ g).val *ᵥ x ∈ A, π ⟨_, h⟩ = (τ g).val *ᵥ π x) →
  (∀ e < E, ∀ x : A, ∃ h : T e *ᵥ x ∈ A, π ⟨_, h⟩ = S e *ᵥ π x) → Crys H ρ → MatrixFrobeniusSumKills H ρ f E T → MatrixFrobeniusSumKills H τ f E S
structure Laws : Prop where
  ex : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) f, ResidueFieldDegreeDivides H f → Crys H ρ → ∃ A, HasFrobeniusMatrix H ρ f A
  unit : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) f A, HasFrobeniusMatrix H ρ f A → IsUnit A
  iff : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) f A Q, IsOpen (H : Set (Γ p)) → ResidueFieldDegreeDivides H f → HasFrobeniusMatrix H ρ f A →
    (PolynomialKillsDcris H ρ f Q ↔ aeval A Q = 0)
  uniq : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) f A A', IsOpen (H : Set (Γ p)) → ResidueFieldDegreeDivides H f → HasFrobeniusMatrix H ρ f A → HasFrobeniusMatrix H ρ f A' →
    ∃ X : GL (Fin n) (Qp p), A' * X.val = X.val * A
  poly : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) f E a, ScalarFrobeniusSumKills H ρ f E a ↔ PolynomialKillsDcris H ρ f (∑ e ∈ Finset.range E, monomial e (a e))
  scal : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) f E a, ScalarFrobeniusSumKills H ρ f E a ↔ MatrixFrobeniusSumKills H ρ f E fun e => Matrix.scalar _ (a e)
  mul : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) f Q R, PolynomialKillsDcris H ρ f Q → PolynomialKillsDcris H ρ f (R * Q)
  add : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) f Q R, PolynomialKillsDcris H ρ f Q → PolynomialKillsDcris H ρ f R → PolynomialKillsDcris H ρ f (Q + R)
  res : ∀ n (H H' : Subgroup (Γ p)) (ρ ρ' : LRep p n) (X : GL (Fin n) (Qp p)) f Q, H ≤ H' →
    (∀ g ∈ H', ρ' g = X * ρ g * X⁻¹) → PolynomialKillsDcris H ρ f Q → PolynomialKillsDcris H' ρ' f Q
  tw : ∀ n (H : Subgroup (Γ p)) (ρ ρ' : LRep p n) (χ : LRep p 1) f A (c : Qp p),
    (∀ g ∈ H, (ρ' g).val = (χ g).val 0 0 • (ρ g).val) → HasFrobeniusMatrix H ρ f A → HasFrobeniusMatrix H χ f (Matrix.scalar _ c) → HasFrobeniusMatrix H ρ' f (c • A)
  det : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) (χ : LRep p 1) f A,
    (∀ g ∈ H, (χ g).val 0 0 = (ρ g).val.det) → HasFrobeniusMatrix H ρ f A → HasFrobeniusMatrix H χ f (Matrix.scalar _ A.det)
  wd : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) f R N g, ResidueFieldDegreeDivides H f → Crys H ρ → IsWeilDeligneRepOf H ρ R N → g ∈ H → Deg g 0 f →
    HasFrobeniusMatrix H ρ f (R g)
  unr : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) f g, ResidueFieldDegreeDivides H f → IsRepL H ρ → (∀ g ∈ H, Deg g 0 0 → ρ g = 1) → g ∈ H →
    Deg g 0 f → HasFrobeniusMatrix H ρ f (ρ g).val
def SemisimplificationKilling : Prop := ∀ (n : ℕ) (Δ : Type) [Group Δ] (H : Subgroup (Γ p)) (i : H →* Δ) (R R' : Δ →* GL (Fin n) (Qp p)) (ρ ρ' : LRep p n)
  (f E : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) (Qp p)) (a : ℕ → Qp p), ResidueFieldDegreeDivides H f → (∀ g : H, ρ g = R (i g) ∧ ρ' g = R' (i g)) →
  (∀ U : Submodule (Qp p) (Fin n → Qp p), (∀ g, ∀ x ∈ U, (R' g).val *ᵥ x ∈ U) →
    ∃ U', IsCompl U U' ∧ ∀ g, ∀ x ∈ U', (R' g).val *ᵥ x ∈ U') →
  (∀ g, (R g).val.trace = (R' g).val.trace) → (∀ e < E, ∀ g, Commute (T e) (R g).val) →
  (∀ e < E, ∀ e' < E, Commute (T e) (T e')) → (∀ e < E, IsNilpotent (T e - Matrix.scalar _ (a e))) →
  Crys H ρ → MatrixFrobeniusSumKills H ρ f E T → ScalarFrobeniusSumKills H ρ' f E a
def IsAdmissibleLatticeQuotient {N : ℕ} (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin N) ℤ_[p]) (f E : ℕ) (A : ℕ → Matrix (Fin N) (Fin N) ℤ_[p])
    (h m : ℕ) : Prop :=
  ∃ (n : ℕ) (σ : Γ p → GL (Fin n) ℤ_[p]) (T : ℕ → Matrix (Fin n) (Fin n) ℤ_[p]) (G : Matrix (Fin N) (Fin n) ℤ_[p])
    (U : Matrix (Fin n) (Fin N) ℤ_[p]), BreuilKisin.IsCrystallineWithBasis H σ h ∧ IntegralFrobeniusSumKills H σ f E T ∧
    (∀ g ∈ H, BreuilKisin.LimitsOfData.DvdMatrix ((p : ℤ_[p]) ^ m) ((ρ g).val * G - G * (σ g).val)) ∧
    (∀ e < E, BreuilKisin.LimitsOfData.DvdMatrix ((p : ℤ_[p]) ^ m) (A e * G - G * T e)) ∧ BreuilKisin.LimitsOfData.DvdMatrix ((p : ℤ_[p]) ^ m) (G * U - 1)
def TorsionLimitKeepsRelation : Prop := ∀ (N h f E : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin N) ℤ_[p]) (A : ℕ → Matrix (Fin N) (Fin N) ℤ_[p]),
  IsOpen (H : Set (Γ p)) → ResidueFieldDegreeDivides H f → (∀ m, IsAdmissibleLatticeQuotient p H ρ f E A h m) →
  MatrixFrobeniusSumKills H (PerfectRingCohomology.toQ ρ) f E fun e => (A e).map (algebraMap _ _)
def TorsionLimitEigenvalues : Prop := ∀ (N : ℕ) (lo hi : ℤ) (f E : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p N) (a : ℕ → Qp p), lo ≤ hi → IsRepL H ρ →
  IsIntegralRepOn H ρ → ResidueFieldDegreeDivides H f → (∀ e, ‖a e‖ ≤ 1) →
  (∀ (m s : ℕ) (x : Fin s → Fin N → Qp p), (∀ i l, ‖x i l‖ ≤ 1) →
    ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, LRep p (n j)) (u : ∀ j, Fin s → Fin (n j) → Qp p) (b : J → ℕ → Qp p)
      (D : Set (Γ p)), D ⊆ H ∧ (H : Set (Γ p)) ⊆ closure D ∧
      (∀ j, PerfectRingCohomology.IsCrystallineWithWeights H (σ j) (Set.Icc lo hi) ∧ IsIntegralRepOn H (σ j) ∧ (∀ i l, ‖u j i l‖ ≤ 1) ∧ (∀ e, ‖b j e‖ ≤ 1) ∧ ScalarFrobeniusSumKills H (σ j) f E (b j)) ∧
      ∀ c : Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p]), (∀ z ∈ c.support, z.1 ∈ D) →
        (∀ j, (c.sum fun z y => (z.2.prod fun e k => b j e ^ k) • (σ j z.1).val *ᵥ ∑ i, y i • u j i) = 0) →
        ∀ l, ‖(c.sum fun z y => (z.2.prod fun e k => a e ^ k) • (ρ z.1).val *ᵥ ∑ i, y i • x i) l‖ ≤ ‖(p : Qp p)‖ ^ m) →
  ScalarFrobeniusSumKills H ρ f E a
def CharpolyOfKillingProduct₂ : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (Qp p)) (s : Multiset (Qp p)), s.card = n →
  aeval A (s.map fun β => X - C β).prod = 0 → A.det = s.prod →
  (∀ t : Multiset (Qp p), t.card = n → (∀ β ∈ t, β ∈ s) → t.prod = s.prod → t = s) →
  A.charpoly = (s.map fun β => X - C β).prod
def Slope1 : Prop := ∀ (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (χ : LRep p 1) (f : ℕ) (c : Qp p) (a : (K →ₐ[ℚ_[p]] Qp p) → ℤ),
  ResidueFieldDegreeDivides K.fixingSubgroup f → Crys K.fixingSubgroup χ → HasFrobeniusMatrix K.fixingSubgroup χ f (Matrix.scalar _ c) →
  (∀ γ : Γ p, HasHT K.fixingSubgroup χ γ {a (γ.toAlgHom.comp K.val)}) →
  ‖c‖ ^ Module.finrank ℚ_[p] K = ‖(p : Qp p)‖ ^ ((f : ℤ) * ∑ τ, a τ)
end EichlerShimuraIwahori
end
end
section
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods PeriodModulesAndTowers PeriodModulesAndTowers.PeriodRingRegularity
namespace EichlerShimuraIwahori.FrobeniusIterateFixedPoints
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem pow_eq_self_of_residueFieldDegreeDivides {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {f : ℕ} (h : ResidueFieldDegreeDivides K.fixingSubgroup f) {x : Fl p}
    (hx : x ∈ kS K) : x ^ p ^ f = x := by
  obtain ⟨a, ha, h1, -⟩ := th_W (tm_mem_Wk hx)
  have a1 : ‖a‖ ≤ 1 := by
    have := nOC (θ p (tm x))
    rwa [h1, PadicComplex.norm_extends] at this
  have h2 := h.2 a (fun g hg => hg ⟨a, ha⟩) a1
  have hy : x ^ p ^ f - x ∈ kS K := sub_mem (pow_mem hx _) hx
  have b1 : nF (x ^ p ^ f - x) < 1 := by
    rw [tiltNorm_sub_lt_one_iff_untilt, ← theta_teichmuller_eq_untilt₂, ← theta_teichmuller_eq_untilt₂, tiltTeichmuller_pow, map_pow]
    push_cast
    rw [h1, PadicComplex.coe_eq, ← map_pow, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_sub, ← PadicComplex.coe_eq, PadicComplex.norm_extends]
    exact h2
  by_contra hne
  have hy0 : x ^ p ^ f - x ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨n, n0, hn⟩ := hy.1
  have := tiltNorm_pow₃ (x ^ p ^ f - x) (p ^ n)
  rw [hn] at this
  exact (pow_lt_self_of_lt_one₀ (tiltNorm_pos hy0) b1 (Nat.one_lt_pow n0.ne' (Fact.out : p.Prime).one_lt)).ne' this
theorem iter_coeff (f : ℕ) (w : Ainf p) (i : ℕ) : (φA^[f] w).coeff i = w.coeff i ^ p ^ f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [Function.iterate_succ_apply']
    change (WittVector.map (frobenius (Fl p) p) _).coeff i = _
    rw [WittVector.map_coeff, ih, frobenius_def, ← pow_mul, pow_succ]
theorem fix_W {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {f : ℕ} (h : ResidueFieldDegreeDivides K.fixingSubgroup f) {w : Ainf p}
    (hw : w ∈ WittResidueFieldSet K) : φA^[f] w = w :=
  WittVector.ext fun i => by rw [iter_coeff, pow_eq_self_of_residueFieldDegreeDivides h (mem_wittResidue_iff_coeff_mem.1 hw i)]
theorem f_iter (f : ℕ) (w : Ainf p) : (fB (p := p) ℤ_[p])^[f] (iB ℤ_[p] w) = iB ℤ_[p] (φA^[f] w) := by
  induction f with
  | zero => rfl
  | succ f ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact BreuilKisin.BoundedProjections.f_i _
theorem fix_K0 {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {f : ℕ} (h : ResidueFieldDegreeDivides K.fixingSubgroup f) {b : BmaxPlusWithCoefficients p ℤ_[p]}
    (hb : b ∈ K0 ℤ_[p] K) : (fB (p := p) ℤ_[p])^[f] b = b := by
  obtain ⟨c, w, hw, e⟩ := K0_W hb
  have h1 : ∀ (k : ℕ) z, (fB (p := p) ℤ_[p])^[k] ((p : BmaxPlusWithCoefficients p ℤ_[p]) ^ c * z) =
      (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ c * (fB (p := p) ℤ_[p])^[k] z := fun k z => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp
  refine ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow c).mul_left_cancel ?_
  have := congrArg (fB (p := p) ℤ_[p])^[f] e
  rw [h1, f_iter, fix_W h hw] at this
  exact this.trans e.symm
theorem frobenius_iterate_of_galois_fixed_bmax {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {f : ℕ} (h : ResidueFieldDegreeDivides K.fixingSubgroup f) {x : BmaxPlusWithCoefficients p ℤ_[p]}
    (hx : ∀ g ∈ K.fixingSubgroup, gB ℤ_[p] g x = x) : (fB (p := p) ℤ_[p])^[f] x = x := by
  obtain ⟨b, hb, e⟩ := M_inv (K := K) (x := bT p _ x) fun g hg => by
    rw [σM_alg]; exact congrArg _ (hx g hg)
  rw [bT_injective coef_padicInt₂ e]
  exact fix_K0 h hb
theorem φT_iter (f : ℕ) (y : BmaxPlusWithCoefficients p ℤ_[p]) : (φT (p := p))^[f] (bT p _ y) = bT p _ ((fB (p := p) ℤ_[p])^[f] y) := by
  induction f with
  | zero => rfl
  | succ f ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, φT_b]
theorem βT_iter (f : ℕ) (y : Bcris p) : βT ℤ_[p] ((φB (p := p))^[f] y) = (φT (p := p))^[f] (βT ℤ_[p] y) := by
  induction f with
  | zero => rfl
  | succ f ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', βT_φ, ih]
theorem fix_B {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {f : ℕ} (h : ResidueFieldDegreeDivides K.fixingSubgroup f) {y : Bcris p}
    (hy : ∀ g ∈ K.fixingSubgroup, σB g y = y) : (φB (p := p))^[f] y = y := by
  obtain ⟨b, hb, e⟩ := M_inv (K := K) (x := βT ℤ_[p] y) fun g hg => by
    rw [σM, ← βT_σ, hy g hg]
  refine βT_inj ?_
  rw [βT_iter, e, φT_iter, fix_K0 h hb]
end
end EichlerShimuraIwahori.FrobeniusIterateFixedPoints
end
section
open scoped TensorProduct
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods PeriodModulesAndTowers PeriodModulesAndTowers.PeriodRingRegularity EichlerShimuraIwahori.LinearFormsTensorSeparate EichlerShimuraIwahori.FrobeniusIterateFixedPoints
namespace EichlerShimuraIwahori.CrystallineFrobeniusInjective
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem L_iter (l : Qp p →ₗ[ℚ_[p]] ℚ_[p]) (k : ℕ) (x : BQ p) :
    L isUnit_p_bcris l ((coeffTensorMap (Qp p) (φB (p := p)))^[k] x) = (φB (p := p))^[k] (L isUnit_p_bcris l x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', L_map isUnit_p_bcris isUnit_p_bcris, ih]
theorem frobenius_iterate_of_galois_fixed_bcris {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {f : ℕ} (h : ResidueFieldDegreeDivides K.fixingSubgroup f) {x : BQ p}
    (hx : ∀ g ∈ K.fixingSubgroup, coeffTensorMap (Qp p) (σB g) x = x) : (coeffTensorMap (Qp p) (φB (p := p)))^[f] x = x := by
  refine sub_eq_zero.1 (sep isUnit_p_bcris fun l => ?_)
  rw [map_sub, L_iter, fix_B h fun g hg => ?_, sub_self]
  rw [← L_map isUnit_p_bcris isUnit_p_bcris, hx g hg]
theorem fix_all : FixPhi p := fun H f ho hr => by
  obtain ⟨K, fd, rfl⟩ := (PadicHodge.trans p).fixed H ho
  exact ⟨fun x hx => frobenius_iterate_of_galois_fixed_bcris hr hx, fun x hx => frobenius_iterate_of_galois_fixed_bmax hr hx⟩
theorem φT_inj : Function.Injective (φT (p := p)) := (injective_iff_map_eq_zero _).2 fun y hy => by
  obtain ⟨d, b, e⟩ := T_rep y
  have := congrArg φT e
  rw [φT_b, map_mul, hy, mul_zero, map_eq_zero_iff _ (bT_injective coef_padicInt₂),
    map_eq_zero_iff _ (BreuilKisin.CoefficientPeriodRings.phi_inj coef_padicInt₂)] at this
  rw [this, map_zero] at e
  exact (tT_unit.pow d).mul_right_eq_zero.1 e.symm
theorem φB_inj : Function.Injective (φB (p := p)) := fun a b h =>
  βT_inj (φT_inj (by rw [← βT_φ, ← βT_φ, h]))
theorem cφ_inj (k : ℕ) : Function.Injective (coeffTensorMap (Qp p) (φB (p := p)))^[k] := fun a b h =>
  sub_eq_zero.1 (sep isUnit_p_bcris fun l => by
    have := congrArg (L isUnit_p_bcris l) h
    rw [L_iter, L_iter] at this
    rw [map_sub, φB_inj.iterate k this, sub_self])
end
end EichlerShimuraIwahori.CrystallineFrobeniusInjective
end
section
open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods PeriodModulesAndTowers PeriodModulesAndTowers.PeriodRingRegularity EichlerShimuraIwahori.LinearFormsTensorSeparate EichlerShimuraIwahori.FrobeniusIterateFixedPoints EichlerShimuraIwahori.CrystallineFrobeniusInjective
namespace EichlerShimuraIwahori.CrystallineFrobeniusSpan
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n d : ℕ}
abbrev bcrisIncludeRight : Bcris p →+* BQ p := Algebra.TensorProduct.includeRight.toRingHom
theorem cm_j (f : Bcris p →ₐ[ℤ_[p]] Bcris p) (b : Bcris p) : coeffTensorMap (Qp p) f (bcrisIncludeRight b) = bcrisIncludeRight (f b) := by
  simp [coeffTensorMap]
def tv (ρ : LRep p n) (g : Γ p) : (Fin n → BQ p) →+ (Fin n → BQ p) :=
  AddMonoidHom.mk' (fun v => (ρ g).val.map (algebraMap _ _) *ᵥ fun l => coeffTensorMap (Qp p) (σB g) (v l)) fun a b => by
    rw [show (fun l => coeffTensorMap (Qp p) (σB g) ((a + b) l)) = (fun l => coeffTensorMap (Qp p) (σB g) (a l)) + fun l => coeffTensorMap (Qp p) (σB g) (b l)
      from funext fun _ => map_add _ _ _, Matrix.mulVec_add]
theorem twistedGaloisAction_smul (ρ : LRep p n) (g : Γ p) (b : Bcris p) (v : Fin n → BQ p) :
    tv ρ g (bcrisIncludeRight b • v) = bcrisIncludeRight (σB g b) • tv ρ g v := by
  change (ρ g).val.map (algebraMap _ _) *ᵥ (fun l => coeffTensorMap (Qp p) (σB g) ((bcrisIncludeRight b • v) l)) =
    bcrisIncludeRight (σB g b) • ((ρ g).val.map (algebraMap _ _) *ᵥ fun l => coeffTensorMap (Qp p) (σB g) (v l))
  rw [show (fun l => coeffTensorMap (Qp p) (σB g) ((bcrisIncludeRight b • v) l)) = bcrisIncludeRight (σB g b) • (fun l => coeffTensorMap (Qp p) (σB g) (v l))
    from funext fun l => by
      change coeffTensorMap (Qp p) (σB g) (bcrisIncludeRight b * v l) = bcrisIncludeRight _ * _
      rw [map_mul, cm_j], Matrix.mulVec_smul]
theorem tf (b : Bcris p) (v : Fin n → BQ p) (h : bcrisIncludeRight b • v = 0) (hd : IsDomain (Bcris p)) : b = 0 ∨ v = 0 := by
  by_cases b0 : b = 0
  · exact .inl b0
  refine .inr (funext fun l => sep isUnit_p_bcris fun f => ?_)
  have := congrArg (L isUnit_p_bcris f) (congrFun h l)
  have e : L isUnit_p_bcris f (bcrisIncludeRight b * v l) = b * L isUnit_p_bcris f (v l) := L_mul isUnit_p_bcris f b (v l)
  simpa [b0] using e.symm.trans this
theorem desc {H : Subgroup (Γ p)} {f' : ℕ} (R : Regular σB H f') (ρ : LRep p n)
    (P : Matrix (Fin n) (Fin d) (BQ p)) (Q : Matrix (Fin d) (Fin n) (BQ p)) (hPQ : P * Q = 1)
    (hP : ∀ j, (fun l => P l j) ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ) {x : Fin n → BQ p} (hx : x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ) :
    ∃ (s : Finset (Qp p × Fin d)) (c : Qp p × Fin d → Bcris p), (∀ i, ∀ g ∈ H, σB g (c i) = c i) ∧
      x = ∑ i ∈ s, bcrisIncludeRight (c i) • i.1 • fun l => P l i.2 := by
  have := R.dom
  let _ : Module (Bcris p) (Fin n → BQ p) := Module.compHom _ (bcrisIncludeRight (p := p))
  have sm : ∀ (b : Bcris p) (v : Fin n → BQ p), b • v = bcrisIncludeRight b • v := fun _ _ => rfl
  let w : Qp p × Fin d → Fin n → BQ p := fun i => i.1 • fun l => P l i.2
  have hw : ∀ i, w i ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ := fun i => Submodule.smul_mem _ _ (hP i.2)
  have h1 : ∀ (y : BQ p) j, y • (fun l => P l j) ∈ Submodule.span (Bcris p) (Set.range w) := fun y j => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have : (a ⊗ₜ[ℤ_[p]] b) • (fun l => P l j) = b • w (a, j) := by
        funext l
        change (a ⊗ₜ[ℤ_[p]] b) • P l j = bcrisIncludeRight b • (a • P l j)
        rw [smul_eq_mul, smul_eq_mul, Algebra.smul_def, ← mul_assoc]
        congr 1
        simp [Algebra.TensorProduct.algebraMap_apply]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    | add a b ha hb => rw [add_smul]; exact add_mem ha hb
  have h2 : x ∈ Submodule.span (Bcris p) (Set.range w) := by
    have e : x = ∑ j, (Q *ᵥ x) j • fun l => P l j := by
      funext l
      have := congrFun (congrArg (· *ᵥ x) hPQ) l
      simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at this
      rw [← this]
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [e]
    exact sum_mem fun j _ => h1 _ j
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h2
  obtain ⟨l, l1, l2⟩ := EichlerShimuraIwahori.FontaineMinimalRelation.desc (G := H) (fun g => (σB g.1 : Bcris p →+* Bcris p)) (fun g => tv ρ g.1)
    (fun g b v => twistedGaloisAction_smul ρ g.1 b v) (fun b v h => tf b v h R.dom)
    (fun b c c0 h => by
      obtain ⟨e, e1, e2⟩ := R.frac b c c0 fun g hg => h ⟨g, hg⟩
      exact ⟨e, fun g => e1 g.1 g.2, e2⟩) w (fun g i => hw i g.1 g.2) x (fun g => hx g.1 g.2) _ c.support c le_rfl hc.symm
  exact ⟨c.support, l, fun i g hg => l1 i ⟨g, hg⟩, l2⟩
def pr (k : ℕ) : BQ p →ₐ[Qp p] BQ p := (coeffTensorMap (Qp p) (φB (p := p))) ^ k
theorem bcrisComponent_eq_frobenius_apply (k : ℕ) (y : BQ p) : pr k y = (coeffTensorMap (Qp p) (φB (p := p)))^[k] y := by
  rw [pr, AlgHom.coe_pow]
theorem phi_eq (k : ℕ) (x : Fin n → BQ p) : phi k x = fun l => pr k (x l) := funext fun _ => (bcrisComponent_eq_frobenius_apply k _).symm
theorem frobeniusIterate_add (k m : ℕ) (y : BQ p) : pr (k + m) y = pr k (pr m y) := by
  simp only [bcrisComponent_eq_frobenius_apply, Function.iterate_add_apply]
theorem frobeniusIterate_bcrisInclusion (k : ℕ) (b : Bcris p) : pr k (bcrisIncludeRight b) = bcrisIncludeRight ((φB (p := p))^[k] b) := by
  induction k with
  | zero => simp [bcrisComponent_eq_frobenius_apply]
  | succ k ih =>
    rw [Nat.add_comm, frobeniusIterate_add, Function.iterate_add_apply, ih, bcrisComponent_eq_frobenius_apply, Function.iterate_one, Function.iterate_one, cm_j]
theorem map_action_compat (k : ℕ) (T : Matrix (Fin n) (Fin n) (Qp p)) (v : Fin n → BQ p) (l : Fin n) :
    pr k ((T.map (algebraMap _ (BQ p)) *ᵥ v) l) = (T.map (algebraMap _ (BQ p)) *ᵥ fun l => pr k (v l)) l := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, AlgHom.commutes]
theorem phi_sum {ι : Type} (k : ℕ) (S : Finset ι) (u : ι → Fin n → BQ p) :
    phi k (∑ i ∈ S, u i) = ∑ i ∈ S, phi k (u i) := by
  simp only [phi_eq]
  funext l
  simp [Finset.sum_apply, map_sum]
theorem span : Span p := fun n d H ρ f E s T P Q ho hr hPQ hP hk x hx => by
  obtain ⟨K, fd, rfl⟩ := (PadicHodge.trans p).fixed H ho
  obtain ⟨S, c, c1, e⟩ := desc (regCris (PeriodModulesAndTowers.sen p) (PeriodModulesAndTowers.frac p) K fd) ρ P Q hPQ hP hx
  have one : ∀ i : Qp p × Fin d, ∑ e ∈ Finset.range E, (T e).map (algebraMap _ (BQ p)) *ᵥ phi (f * e + s)
      (bcrisIncludeRight (c i) • i.1 • fun l => P l i.2) = 0 := fun i => by
    have hc : (φB (p := p))^[f] (c i) = c i := fix_B hr fun g hg => c1 i g hg
    have h1 : ∀ e, phi (f * e + s) (bcrisIncludeRight (c i) • i.1 • fun l => P l i.2) =
        (bcrisIncludeRight ((φB (p := p))^[s] (c i)) * algebraMap _ _ i.1) • phi (f * e + s) fun l => P l i.2 := fun e => by
      have h2 : (φB (p := p))^[f * e + s] (c i) = (φB (p := p))^[s] (c i) := by
        rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hc]
      rw [phi_eq, phi_eq]
      funext l
      change pr _ (bcrisIncludeRight (c i) * (i.1 • P l i.2)) = (_ * _) * pr _ (P l i.2)
      rw [map_mul, map_smul, frobeniusIterate_bcrisInclusion, h2, Algebra.smul_def, mul_assoc]
    simp_rw [h1, Matrix.mulVec_smul]
    rw [← Finset.smul_sum, hk, smul_zero]
  have key : ∑ e ∈ Finset.range E, (T e).map (algebraMap _ (BQ p)) *ᵥ phi (f * e + s) x = 0 := by
    rw [e]
    simp_rw [phi_sum, Matrix.mulVec_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => one i
  funext l
  have := congrFun key l
  rw [Pi.zero_apply] at this
  apply cφ_inj s
  rw [← bcrisComponent_eq_frobenius_apply, ← bcrisComponent_eq_frobenius_apply, Pi.zero_apply, map_zero, Finset.sum_apply, map_sum]
  refine Eq.trans ?_ this
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_action_compat]
  congr 2
  rw [phi_eq (f * e + s), phi_eq (f * e)]
  simp_rw [Nat.add_comm _ s, frobeniusIterate_add]
end
end EichlerShimuraIwahori.CrystallineFrobeniusSpan
end
