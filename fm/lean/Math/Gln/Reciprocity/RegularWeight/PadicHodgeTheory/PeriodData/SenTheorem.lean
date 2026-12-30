import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.ContinuityAndComponents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
section

open scoped Matrix Classical Topology
open Filter
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PhiModuleTheory.X
open PadicHodge PadicHodge.G
namespace SenCoefficientMatrices
noncomputable section

section
variable {K E C ι κ : Type} [Field K] [Field E] [Algebra K E] [CommRing C] [Algebra K C]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def pM (G : κ → Matrix ι ι C) (s : κ → E →+* C) (b : Module.Basis κ K E) : Matrix (ι × κ) (ι × κ) C :=
  fun x y => G x.2 x.1 y.1 * s x.2 (b y.2)
def rM (b : Module.Basis κ K E) (M : Matrix ι ι E) : Matrix (ι × κ) (ι × κ) K :=
  fun x y => Algebra.leftMulMatrix b (M x.1 y.1) x.2 y.2
def kroneckerInverseMatrix (G' : κ → Matrix ι ι C) (T' : Matrix κ κ C) : Matrix (ι × κ) (ι × κ) C :=
  fun y x => T' y.2 x.2 * G' x.2 y.1 x.1

theorem mul_restrictScalarsMatrix_apply (G : κ → Matrix ι ι C) (s : κ → E →+* C) (b : Module.Basis κ K E)
    (hs : ∀ σ a, s σ (algebraMap K E a) = algebraMap K C a) (M : Matrix ι ι E) (x y : ι × κ) :
    (pM G s b * (rM b M).map (algebraMap K C)) x y =
      (G x.2 * M.map (s x.2)) x.1 y.1 * s x.2 (b y.2) := by
  obtain ⟨i, σ⟩ := x
  obtain ⟨j, l⟩ := y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : M k j * b l = ∑ m, Algebra.leftMulMatrix b (M k j) m l • b m := by
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact (b.sum_repr _).symm
  simp only [Matrix.map_apply, pM, rM]
  rw [mul_assoc, ← map_mul, e, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Algebra.smul_def, map_mul, hs]
  ring

theorem pM_mul_qM_eq_one (G G' : κ → Matrix ι ι C) (s : κ → E →+* C) (b : Module.Basis κ K E)
    (T' : Matrix κ κ C) (hT : (Matrix.of fun σ l => s σ (b l)) * T' = 1)
    (hG : ∀ σ, G σ * G' σ = 1) : pM G s b * kroneckerInverseMatrix G' T' = 1 := by
  ext ⟨i, σ⟩ ⟨i', σ'⟩
  have h1 : ∀ j, ∑ l, pM G s b (i, σ) (j, l) * kroneckerInverseMatrix G' T' (j, l) (i', σ') =
      G σ i j * ((Matrix.of fun σ l => s σ (b l)) * T') σ σ' * G' σ' j i' := fun j => by
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [pM, kroneckerInverseMatrix, Matrix.of_apply]
    ring
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [h1, hT]
  by_cases e : σ = σ'
  · subst e
    have := congrFun (congrFun (hG σ) i) i'
    rw [Matrix.mul_apply] at this
    simpa [Matrix.one_apply, Prod.ext_iff] using this
  · simp [Matrix.one_apply, Prod.ext_iff, e]

theorem eq_one_of_restrictScalarsMatrix_eq_one (b : Module.Basis κ K E) (M : Matrix ι ι E) (h : rM b M = 1) : M = 1 := by
  ext i j
  refine Algebra.leftMulMatrix_injective b ?_
  ext m l
  have := congrFun (congrFun h (i, m)) (j, l)
  simp only [rM] at this
  rw [this]
  by_cases e : i = j
  · subst e
    simp [Matrix.one_apply, Prod.ext_iff]
  · simp [Matrix.one_apply, Prod.ext_iff, e]
end

variable {p : ℕ} [Fact p.Prime]

def cQ : Qp p →+* ℂ_[p] := (thD p).comp (fD p)
theorem algClosureToComplex_apply (a : Qp p) : cQ a = (a : ℂ_[p]) := thetaBdR_algClosureToBdRPlus _

theorem ex_basis (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] :
    ∃ (b : Module.Basis (Sg E) ℚ_[p] E) (T' : Matrix (Sg E) (Sg E) ℂ_[p]),
      (Matrix.of fun σ l => DeRhamTensorComponents.cS σ (b l)) * T' = 1 := by
  have hc : Fintype.card (Sg E) = Module.finrank ℚ_[p] E := AlgHom.card ℚ_[p] E (Qp p)
  let b : Module.Basis (Sg E) ℚ_[p] E := (Module.finBasis ℚ_[p] E).reindex (Fintype.equivFinOfCardEq hc).symm
  refine ⟨b, _, Matrix.mul_nonsing_inv _ ?_⟩
  have h0 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ_[p] (Qp p) b (Equiv.refl _)
  have h1 := Algebra.discr_not_zero_of_basis ℚ_[p] b
  have h2 : (Algebra.embeddingsMatrixReindex ℚ_[p] (Qp p) b (Equiv.refl _)).det ≠ 0 := fun hz => by
    rw [hz, zero_pow two_ne_zero] at h0
    exact h1 ((map_eq_zero _).1 h0)
  have e : (Matrix.of fun σ l => DeRhamTensorComponents.cS σ (b l)) =
      (Algebra.embeddingsMatrixReindex ℚ_[p] (Qp p) b (Equiv.refl _)).transpose.map cQ := by
    ext σ l
    rfl
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose]
  exact (Ne.isUnit h2).map (cQ (p := p))


section
variable {E C ι : Type} [Field E] [CommRing C] [Nontrivial C] [Fintype ι] [DecidableEq ι]

theorem cancel (s : E →+* C) (G G' : Matrix ι ι C) (h : G' * G = 1) (A B : Matrix ι ι E)
    (e : G * A.map s = G * B.map s) : A = B := by
  have := congrArg (G' * ·) e
  simp only [← mul_assoc, h, one_mul] at this
  exact Matrix.map_injective s.injective this

theorem mul_of (s : E →+* C) (G G' : Matrix ι ι C) (h : G' * G = 1) (A B D : Matrix ι ι E)
    (ta tb td : C →+* C) (ht : ∀ x, td x = ta (tb x)) (hs : ∀ x, ta (s x) = s x)
    (hA : G * A.map s = G.map ta) (hB : G * B.map s = G.map tb) (hD : G * D.map s = G.map td) :
    D = A * B := by
  refine cancel s G G' h _ _ ?_
  have e1 : G.map td = (G.map tb).map ta := by
    ext i j
    simp [ht]
  have e2 : (B.map s).map ta = B.map s := by
    ext i j
    simp [hs]
  have e3 : (A * B).map s = A.map s * B.map s := Matrix.map_mul
  have e4 : (G * B.map s).map ta = G.map ta * (B.map s).map ta := Matrix.map_mul
  rw [hD, e1, ← hB, e4, e2, e3, ← mul_assoc, hA]
end

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def fC {E : PadicCoeffField p} (σ : Sg E) : DDr E →+* ℂ_[p] := (thD p).comp (DeRhamTensorComponents.cpn σ)

theorem fC_algebraMap {E : PadicCoeffField p} (σ : Sg E) (a : E) : fC σ (algebraMap E (DDr E) a) = DeRhamTensorComponents.cS σ a := rfl
theorem fC_sigD {E : PadicCoeffField p} (σ : Sg E) (g : Γ p) (x : DDr E) : fC σ (componentwiseGaloisAction E g x) = σC g (fC σ x) :=
  thetaBdR_galois g _

theorem key {E : PadicCoeffField p} (σ : Sg E) (γ : Matrix ι ι (DDr E)) (M : Matrix ι ι E) (g : Γ p)
    (h : γ * M.map (algebraMap E (DDr E)) = γ.map (componentwiseGaloisAction E g)) :
    γ.map (fC σ) * M.map (DeRhamTensorComponents.cS σ) = (γ.map (fC σ)).map (σC g) := by
  ext i j
  have := congrArg (fC σ) (congrFun (congrFun h i) j)
  simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply, fC_algebraMap, fC_sigD] at this ⊢
  exact this

theorem fix_cS {E : PadicCoeffField p} (σ : Sg E) {g : Γ p} (hg : g ∈ conjugatesFixer E) (a : E) :
    σC g (DeRhamTensorComponents.cS σ a) = DeRhamTensorComponents.cS σ a := by
  rw [DeRhamTensorComponents.cS_apply, σC_coe, hg σ a]

theorem continuityCondition_sub_one_of_trivialisation {E : PadicCoeffField p} (H : Subgroup (Γ p)) (W : Γ p → Matrix ι ι E) (σ : Sg E) (G G' : Matrix ι ι ℂ_[p])
    (h : G' * G = 1) (hk : ∀ g ∈ H, G * (W g).map (DeRhamTensorComponents.cS σ) = G.map (σC g)) :
    TendsToZeroAtOneOn H fun g (x : ι × ι) => (W g - 1) x.1 x.2 := by
  refine DeRhamTensorComponents.continuous_at_one_of_tendsto_embedding H _ σ fun x => ?_
  obtain ⟨i, j⟩ := x
  have e : ∀ g ∈ H, DeRhamTensorComponents.cS σ ((W g - 1) i j) =
      (∑ k, G' i k * σC g (G k j)) - (1 : Matrix ι ι ℂ_[p]) i j := fun g hg => by
    have h1 : (W g).map (DeRhamTensorComponents.cS σ) = G' * G.map (σC g) := by
      rw [← hk g hg, ← mul_assoc, h, one_mul]
    have h2 := congrFun (congrFun h1 i) j
    rw [Matrix.map_apply, Matrix.mul_apply] at h2
    simp only [Matrix.map_apply] at h2
    rw [Matrix.sub_apply, map_sub, h2, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have lim : Tendsto (fun g => (∑ k, G' i k * σC g (G k j)) - (1 : Matrix ι ι ℂ_[p]) i j)
      (𝓝[(H : Set (Γ p))] 1) (𝓝 0) := by
    have e0 : (0 : ℂ_[p]) = (∑ k, G' i k * G k j) - (1 : Matrix ι ι ℂ_[p]) i j := by
      rw [← Matrix.mul_apply, h, sub_self]
    rw [e0]
    exact Tendsto.sub (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul
      ((DeRhamTensorComponents.cont_σC _).mono_left nhdsWithin_le_nhds)) tendsto_const_nhds
  exact lim.congr' (eventually_nhdsWithin_of_forall fun g hg => (e g hg).symm)

end
end SenCoefficientMatrices

open SenCoefficientMatrices in
theorem sen_coeff_of_senFinitenessTheorem (p : ℕ) [Fact p.Prime] (h : SenFinitenessTheorem p) : SenTheoremWithCoefficients p := by
  intro E _ ι _ _ H W γ hH hle hγ
  let G : Sg E → Matrix ι ι ℂ_[p] := fun σ => γ.val.map (fC σ)
  let G' : Sg E → Matrix ι ι ℂ_[p] := fun σ => (γ⁻¹).val.map (fC σ)
  have hG : ∀ σ, G σ * G' σ = 1 := fun σ => by
    have : G σ * G' σ = (γ.val * (γ⁻¹).val).map (fC σ) := Matrix.map_mul.symm
    rw [this, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hG' : ∀ σ, G' σ * G σ = 1 := fun σ => mul_eq_one_comm.1 (hG σ)
  have hk : ∀ σ, ∀ g ∈ H, G σ * (W g).map (DeRhamTensorComponents.cS σ) = (G σ).map (σC g) := fun σ g hg =>
    key σ _ _ g (hγ g hg)
  have hs : ∀ (σ : Sg E) a, DeRhamTensorComponents.cS σ (algebraMap ℚ_[p] E a) = algebraMap ℚ_[p] ℂ_[p] a := fun σ a => by
    rw [DeRhamTensorComponents.cS_apply, AlgHom.commutes]
    rfl
  obtain ⟨b, T', hT⟩ := ex_basis E
  let P : GL (ι × Sg E) ℂ_[p] := ⟨pM G (fun σ => DeRhamTensorComponents.cS σ) b, kroneckerInverseMatrix G' T', pM_mul_qM_eq_one G G' _ b T' hT hG,
    mul_eq_one_comm.1 (pM_mul_qM_eq_one G G' _ b T' hT hG)⟩
  obtain ⟨H', hle', ho, hu⟩ := h (ι × Sg E) H (fun g => rM b (W g)) P hH (fun g hg => by
    ext ⟨i, σ⟩ ⟨j, l⟩
    show _ = (pM G (fun σ => DeRhamTensorComponents.cS σ) b * (rM b (W g)).map (algebraMap ℚ_[p] ℂ_[p])) (i, σ) (j, l)
    rw [mul_restrictScalarsMatrix_apply G _ b hs]
    simp only [hk σ g hg]
    show σC g (G σ i j * DeRhamTensorComponents.cS σ (b l)) = (G σ).map (σC g) i j * DeRhamTensorComponents.cS σ (b l)
    rw [map_mul, fix_cS σ (hle hg)]
    rfl)
  let σ₀ : Sg E := E.val
  refine ⟨H', hle', ⟨ho, ?_, fun a ha b' hb => ?_, ?_⟩, fun g hg hd => eq_one_of_restrictScalarsMatrix_eq_one b _ (hu g hg hd)⟩
  · refine cancel (DeRhamTensorComponents.cS σ₀) (G σ₀) (G' σ₀) (hG' σ₀) _ _ ?_
    rw [hk σ₀ 1 H.one_mem, Matrix.map_one _ (map_zero _) (map_one _), mul_one]
    ext i j
    simp [σC_one]
  · exact mul_of (DeRhamTensorComponents.cS σ₀) (G σ₀) (G' σ₀) (hG' σ₀) _ _ _ (σC a) (σC b') (σC (a * b'))
      (fun x => σC_mul a b' x) (fun x => fix_cS σ₀ (hle (hle' ha)) x) (hk σ₀ a (hle' ha)) (hk σ₀ b' (hle' hb))
      (hk σ₀ _ (hle' (H'.mul_mem ha hb)))
  · exact continuityCondition_sub_one_of_trivialisation H' W σ₀ (G σ₀) (G' σ₀) (hG' σ₀) fun g hg => hk σ₀ g (hle' hg)

end PhiModuleTheory.X
end
section

open Polynomial
open scoped TensorProduct Classical Matrix

namespace PhiModuleTheory.X
open PadicHodge PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace CrystallineCoefficientTwist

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

theorem exists_equivariant_map_to_bcris (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : ∃ G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p,
    (∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a) ∧ IsUnit (G (tB p _)) ∧
    (∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z)) ∧
    ∀ y, G (algebraMap (AmaxWithCoefficients p (OE E)) _ (cM p _ y)) = 1 ⊗ₜ cB (eA good_φ y) := by
  obtain ⟨G, a1, a2, a3⟩ := ex_psi E
  obtain ⟨o, ho⟩ : ∃ o : OE E ⊗[ℤ_[p]] Acris p →+* Qp p ⊗[ℤ_[p]] Bcris p,
      ∀ a b, o (a ⊗ₜ b) = a.1 ⊗ₜ cB b :=
    ⟨(Algebra.TensorProduct.map (OE E).val cB).toRingHom, fun _ _ => rfl⟩
  have h1 : ∀ g x, o (coeffTensorMap _ (eA (good_σ g)) x) = algClosureTensorMap (σB g) (o x) := fun g x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coeffTensorMap, algClosureTensorMap, ho, σB, extendBcris_acrisToBcris]
    | add a b h h' => simp only [map_add, h, h']
  obtain ⟨F, hF⟩ : ∃ F : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p, ∀ z, F (mB p _ z) = o (G z) :=
    ⟨IsLocalization.Away.lift (p : AmaxWithCoefficients p (OE E)) (g := o.comp G) (by rw [map_natCast]; exact p_unit_T),
      IsLocalization.Away.lift_eq _ _⟩
  refine ⟨F, fun a => (hF (aM p _ (aR p _ a))).trans (by rw [a1, ho, map_one]; rfl), ?_, fun g => RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mσ _ g).B)
      (k := (algClosureTensorMap (σB g)).toRingHom.comp F) (RingHom.ext fun z => ?_)), fun y => ?_⟩
  · rw [((t_mu (A := OE E)).map F).isUnit_iff, show F (rB p _ _) = _ from hF (aM p _ _), a2, ho]
    exact (mu_unit (good_φ.mu _ ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩)).map
      (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a3, h1]; rfl
  · refine (hF _).trans ?_
    rw [psi_cM E G (fun b => a2 b), ho]; rfl

theorem twist {A T : Type} [CommRing A] [CommRing T] {n : ℕ} (Ψ : A →+* T) (s : A →+* A) (τ : T →+* T)
    (hs : ∀ x, Ψ (s x) = τ (Ψ x)) (R V : Matrix (Fin n) (Fin n) A) (c : A) (h : ℕ) (u : Tˣ)
    (hu : τ u = Ψ c * u) (hR : R * V.map s = c ^ h • V) (R' : Matrix (Fin n) (Fin n) T) (hR' : R' = R.map Ψ) :
    R' * (((u⁻¹ ^ h).val • V.map Ψ).map τ) = (u⁻¹ ^ h).val • V.map Ψ := by
  have e3 : τ (u⁻¹ ^ h).val * Ψ c ^ h = (u⁻¹ ^ h).val := by
    rw [Units.val_pow_eq_pow_val, map_pow, ← mul_pow]
    congr 1
    rw [← Units.mul_left_inj u, mul_assoc, ← hu, ← map_mul]
    simp
  have e1 := congrArg (fun M => M.map Ψ) hR
  simp only [Matrix.map_mul] at e1
  have e2 : (V.map s).map Ψ = (V.map Ψ).map τ := by ext a b; simp [hs]
  rw [e2] at e1
  rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_smul, hR', e1]
  ext a b
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_pow]
  rw [← mul_assoc, e3]

theorem gl_tw {A T : Type} [CommRing A] [CommRing T] {n : ℕ} (Ψ : A →+* T) (V V' : Matrix (Fin n) (Fin n) A)
    (t : A) (m h : ℕ) (u : Tˣ) (hu : Ψ t = u) (hV : V * V' = t ^ m • (1 : Matrix (Fin n) (Fin n) A)) :
    ∃ W : GL (Fin n) T, W.val = (u⁻¹ ^ h).val • V.map Ψ :=
  gl_of (P := (u⁻¹ ^ h).val • V.map Ψ) (Q := V'.map Ψ) (u := (u⁻¹ ^ h * u ^ m).val) (Units.isUnit _) (by
    rw [Matrix.smul_mul, ← Matrix.map_mul, hV]
    ext a b
    simp [Matrix.one_apply, apply_ite Ψ, hu])

end CrystallineCoefficientTwist
end
end PhiModuleTheory.X
end
section

open Polynomial
open scoped TensorProduct Classical Matrix

namespace PhiModuleTheory.X
open PadicHodge PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SemistablePolynomialExtension

def inS : Qp p ⊗[ℤ_[p]] Bcris p →ₐ[Qp p] Qp p ⊗[ℤ_[p]] Bst p :=
  Algebra.TensorProduct.map (AlgHom.id _ _) (IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p))

theorem bcrisToBst_one_tmul (b : Bcris p) : inS (1 ⊗ₜ b : Qp p ⊗[ℤ_[p]] Bcris p) = 1 ⊗ₜ C b := by
  simp [inS]

theorem inS_tmap_galois (g : Γ p) (x : Qp p ⊗[ℤ_[p]] Bcris p) : inS (algClosureTensorMap (σB g) x) = algClosureTensorMap (σS g) (inS x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [inS, algClosureTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    congr 1
    exact (galois_bst_C g b).symm
  | add a b h h' => simp only [map_add, h, h']

theorem one_mul_p (b : Bst p) : (1 ⊗ₜ ((p : Bst p) * b) : Qp p ⊗[ℤ_[p]] Bst p) =
    (p : Qp p ⊗[ℤ_[p]] Bst p) * (1 ⊗ₜ b) := by
  rw [← nsmul_eq_mul, TensorProduct.tmul_smul, nsmul_eq_mul]

variable {E : PadicCoeffField p}

def polynomialToBst (G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p) : (BmaxPlusWithCoefficients p (OE E))[X] →+* Qp p ⊗[ℤ_[p]] Bst p :=
  eval₂RingHom (inS.toRingHom.comp G) (1 ⊗ₜ ((p : Bst p) * X))

theorem polynomialToBst_C (G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p) (a) : polynomialToBst G (C a) = inS (G a) := eval₂_C _ _
theorem polynomialToBst_X (G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p) : polynomialToBst G X = 1 ⊗ₜ ((p : Bst p) * X) := eval₂_X _ _

theorem polynomialToBst_galois (G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p)
    (a3 : ∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z))
    (a4 : ∀ y, G (algebraMap (AmaxWithCoefficients p (OE E)) _ (cM p _ y)) = 1 ⊗ₜ cB (eA good_φ y)) (g : Γ p) (x) :
    polynomialToBst G (eval₂RingHom (C.comp (mσ _ g).B) (X + C (kummerLogElement (OE E) g)) x) = algClosureTensorMap (σS g) (polynomialToBst G x) := by
  refine RingHom.congr_fun (Polynomial.ringHom_ext' (f := (polynomialToBst G).comp (eval₂RingHom (C.comp (mσ _ g).B) (X + C (kummerLogElement (OE E) g))))
    (g := (algClosureTensorMap (σS g)).toRingHom.comp (polynomialToBst G)) (RingHom.ext fun a => ?_) ?_) x
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
    change polynomialToBst G (C _) = algClosureTensorMap (σS g) (polynomialToBst G (C a))
    rw [polynomialToBst_C, polynomialToBst_C, a3, inS_tmap_galois]
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
    change polynomialToBst G (X + C (kummerLogElement (OE E) g)) = algClosureTensorMap (σS g) (polynomialToBst G X)
    rw [map_add, polynomialToBst_X, polynomialToBst_C, kummerLogElement, a4, show eA good_φ _ = _ from frobenius_logTeichmuller (galois_pb_eq_kum_mul_and_untilt_kum g).2, bcrisToBst_one_tmul]
    simp only [algClosureTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_mul, map_natCast]
    rw [galois_bst_X, mul_add, TensorProduct.tmul_add, one_mul_p, one_mul_p]

end SemistablePolynomialExtension
open SemistablePolynomialExtension in
theorem endS (p : ℕ) [Fact p.Prime] : SemistableOfBmaxAdmissible p := by
  intro n H ρ E h m V V' fd hρ hV hg
  obtain ⟨G, a1, ⟨u, hu⟩, a3, a4⟩ := CrystallineCoefficientTwist.exists_equivariant_map_to_bcris E
  have az : ∀ a, G (rB p _ (iR p _ (algebraMap _ _ a))) = algebraMap (Qp p) _ (algebraMap ℤ_[p] (Qp p) a) :=
    fun a => by rw [← aR_alg, a1]; rfl
  let uS : (Qp p ⊗[ℤ_[p]] Bst p)ˣ := Units.map (inS (p := p)).toRingHom.toMonoidHom u
  have huS : polynomialToBst G (C (tB p _)) = uS.val := by rw [polynomialToBst_C, ← hu]; rfl
  obtain ⟨W, hW⟩ := CrystallineCoefficientTwist.gl_tw (polynomialToBst G) V V' (C (tB p _)) m h uS huS (by rw [← map_pow]; exact hV)
  refine ⟨hρ, W, fun g hg' => ?_⟩
  have e2 : algClosureTensorMap (σB g) u.val = algebraMap (Qp p) _ (algebraMap ℤ_[p] (Qp p)
      (cyclotomicCharacter (Qp p) p g.toRingEquiv).val) * u := by
    rw [hu, ← a3, t_σ, map_mul, az]
  rw [act, hW]
  refine CrystallineCoefficientTwist.twist (polynomialToBst G) (eval₂RingHom (C.comp (mσ _ g).B) (X + C (kummerLogElement (OE E) g)))
    (algClosureTensorMap (σS g)).toRingHom (polynomialToBst_galois G a3 a4 g) _ V
    (C (rB p (OE E) (iR p _ (algebraMap ℤ_[p] _ (cyclotomicCharacter (Qp p) p g.toRingEquiv).val)))) h uS ?_
    (by rw [← map_pow]; exact hg g hg') _ ?_
  · change algClosureTensorMap (σS g) (inS u.val) = _
    rw [← inS_tmap_galois, e2, map_mul, polynomialToBst_C, az]
    rfl
  · ext a b
    change algebraMap (Qp p) _ (algebraMap ℤ_[p] (Qp p) _) = polynomialToBst G (C _)
    rw [polynomialToBst_C, az, AlgHom.commutes]

end
end PhiModuleTheory.X
end
