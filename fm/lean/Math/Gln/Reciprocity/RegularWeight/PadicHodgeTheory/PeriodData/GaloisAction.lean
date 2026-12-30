import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.FirstOrderPoints
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.LowerBound
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.ContinuityAndComponents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.CocycleBasis
section

open scoped Classical

namespace PhiModuleTheory.X
namespace BmaxCoefficientAlgebra
open PadicHodge PadicHodge.G PadicHodge.W PhiModuleTheory.X.PeriodCoefficientExtension PhiModuleTheory.X.PeriodAlgebraElements
noncomputable section
variable {p : ℕ} [Fact p.Prime]
noncomputable local instance algebra_bmax_coefficient (E : PadicCoeffField p) : Algebra E (BmaxPlusWithCoefficients p (OE E)) := algB E

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

omit [FiniteDimensional ℚ_[p] E] in
theorem comp_inv (g : Γ p) (σ : Sg E) :
    (g : Qp p →ₐ[ℚ_[p]] Qp p).comp (((g⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp σ) = σ :=
  AlgHom.ext fun a => by
    show g (g⁻¹ (σ a)) = σ a
    rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl

theorem iE_galois_eq_sigP (g : Γ p) (x : BmaxPlusWithCoefficients p (OE E)) : iE E ((mσ _ g).B x) = permutingGaloisAction E g (iE E x) :=
  deRhamTensor_ext fun σ => by
    show piD σ (io (integers_isCoefficientRing E) ((mσ _ g).B x)) = σDp g (piD _ (io (integers_isCoefficientRing E) x))
    rw [← deRhamProj_galois, comp_inv, coe_bmaxToDeRham_eq_iota, (drs _ (integers_isCoefficientRing E)).iota_σ]

theorem iE_tB_eq_tDD : iE E (tB p _) = deRhamTensorPeriodT E :=
  deRhamTensor_ext fun σ => by
    show piD σ (io (integers_isCoefficientRing E) (tB p _)) = W.tD p
    rw [coe_bmaxToDeRham_eq_iota, ← (ex_t (p := p) max drs).choose_spec.2.2 _ (integers_isCoefficientRing E), deRhamProj_inclusion]
    rfl

theorem xi_dvd : psE E (xiD p (OE E)) ∣ deRhamTensorPeriodT E :=
  dvd_D fun σ => by rw [deRhamSplitting_apply, deRhamProj_xi]; exact W.tBdRPlus_associated_xi.symm.dvd

theorem t_dvd : deRhamTensorPeriodT E ∣ psE E (xiD p (OE E)) :=
  dvd_D fun σ => by rw [deRhamSplitting_apply, deRhamProj_xi]; exact W.tBdRPlus_associated_xi.dvd

theorem exists_eigenvector_periodT_pow_dvd_sub (h : ℕ) (b : DDr E) : ∃ x, (mφ p (OE E)).B x = (p : BmaxPlusWithCoefficients p (OE E)) ^ h * x ∧
    deRhamTensorPeriodT E ^ h ∣ iE E x - b := by
  obtain ⟨c, r, d, hy⟩ := (drs _ (integers_isCoefficientRing E)).bdd h ((psE E).symm b)
  obtain ⟨c', H⟩ := (fs _ (integers_isCoefficientRing E)).fs1 h
  obtain ⟨x, -, hφ, hd⟩ := H r
  obtain ⟨u, hu⟩ : IsUnit ((p : E) ^ c) :=
    (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).pow c
  refine ⟨u⁻¹.val • x, ?_, ?_⟩
  · rw [Algebra.smul_def, map_mul, mor_E _ (fun _ => rfl), hφ]; ring
  · have e1 : (p : DDr E) ^ c * b = psE E (coeffAinfToBdRPlus p _ r) + psE E (xiD p (OE E)) ^ h * psE E d := by
      simpa using congrArg (psE E) hy
    have e2 : psE E (xiD p (OE E)) ^ h ∣ iE E x - psE E (coeffAinfToBdRPlus p _ r) := by
      rw [iE_eq_psE_iota, ← map_sub, ← map_pow]; exact map_dvd _ hd
    obtain ⟨k, hk⟩ := e2
    have hv : algebraMap E (DDr E) u.val * algebraMap E _ u⁻¹.val = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hp : algebraMap E (DDr E) u.val = (p : DDr E) ^ c := by
      rw [hu, map_pow, map_natCast]
    refine (pow_dvd_pow_of_dvd t_dvd h).trans
      ⟨algebraMap E _ u⁻¹.val * (k - psE E d), ?_⟩
    rw [map_smul, Algebra.smul_def]
    linear_combination (algebraMap E (DDr E) u⁻¹.val) * hk - (algebraMap E (DDr E) u⁻¹.val) * e1
      - (algebraMap E (DDr E) u⁻¹.val) * b * hp + b * hv

theorem exists_eq_smul_t_pow_of_eigenvector_of_dvd (h : ℕ) (x : BmaxPlusWithCoefficients p (OE E)) (hx : (mφ p (OE E)).B x = (p : BmaxPlusWithCoefficients p (OE E)) ^ h * x)
    (hd : deRhamTensorPeriodT E ^ h ∣ iE E x) : ∃ a : E, x = a • tB p (OE E) ^ h := by
  have h1 : xiD p (OE E) ^ h ∣ iota p _ x := by
    rw [← map_dvd_iff (psE E), map_pow, ← iE_eq_psE_iota]
    exact (pow_dvd_pow_of_dvd xi_dvd h).trans hd
  obtain ⟨a, c, hc⟩ := (fs _ (integers_isCoefficientRing E)).fs2 h x hx h1
  obtain ⟨u, hu⟩ : IsUnit ((p : E) ^ c) :=
    (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).pow c
  refine ⟨u⁻¹.val * toE E a, ?_⟩
  have hv : algebraMap E (BmaxPlusWithCoefficients p (OE E)) u.val * algebraMap E _ u⁻¹.val = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hp : algebraMap E (BmaxPlusWithCoefficients p (OE E)) u.val = (p : BmaxPlusWithCoefficients p (OE E)) ^ c := by
    rw [hu, map_pow, map_natCast]
  rw [Algebra.smul_def, map_mul, alg_a]
  linear_combination (algebraMap E (BmaxPlusWithCoefficients p (OE E)) u⁻¹.val) * hc - x * hv +
    x * (algebraMap E (BmaxPlusWithCoefficients p (OE E)) u⁻¹.val) * hp

end
end
end BmaxCoefficientAlgebra

section
open PadicHodge PadicHodge.G PadicHodge.W PeriodCoefficientExtension PeriodAlgebraElements BmaxCoefficientAlgebra
noncomputable local instance BmaxCoefficientAlgebra.algBAll {p : ℕ} [Fact p.Prime] (E : PadicCoeffField p) : Algebra E (BmaxPlusWithCoefficients p (OE E)) := algB E
theorem gExAll (p : ℕ) [Fact p.Prime] : GEx p := by
  intro E _
  refine ⟨algB E, ⟨fun g => coeffFixingAlgHom (mσ _ g) fun _ => rfl, coeffFixingAlgHom (mφ p _) fun _ => rfl, iE E, tB p _⟩,
    ?_, fun a => alg_a a, fun _ _ => rfl, fun _ => rfl, fun g => alg_z E (chi g)⟩
  refine
    { fd := inferInstance
      s_one := fun x => σB_one x
      s_mul := fun g h x => σB_mul g h x
      φ_s := fun g x => (Mor.sq (mσ _ g) (mφ p _) (mφ p _) (mσ _ g) (fun _ => rfl)
        (fun a => (σA_φA g a).symm)).2.2.1 x
      inj := periodToDeRhamTensor_injective
      ι_s := fun g x => iE_galois_eq_sigP g x
      t_s := fun g => ?_
      t_φ := ?_
      t_ι := iE_tB_eq_tDD
      surj := exists_eigenvector_periodT_pow_dvd_sub
      ker := exists_eq_smul_t_pow_of_eigenvector_of_dvd }
  · change (mσ _ g).B (tB p _) = cyclotomicCharacterCoeffField E g • tB p _
    rw [Algebra.smul_def, PadicHodge.W.σ_t]
    exact congrArg (· * tB p _) (alg_z E (chi g)).symm
  · change (mφ p _).B (tB p _) = _
    rw [t_phi]
end
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace DeRhamTensorGaloisAction
open PadicHodge PadicHodge.G PhiModuleTheory.X.DeRhamTensorComponents PhiModuleTheory.X.EmbeddingCharacters
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] {R : GeneralPeriodData E B}
variable {J : Type} [Fintype J]

theorem chi_ne0 (g : Γ p) : cyclotomicCharacterCoeffField E g ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := cyclotomicCharacterCoeffField E g⁻¹) (by rw [← cyclotomicCharacterCoeffField_mul, mul_inv_cancel, cyclotomicCharacterCoeffField_one])

theorem tD_ne_zero : W.tD p ≠ 0 := assoc_ne (k := 1) (by rw [pow_one]; exact W.tBdRPlus_associated_xi)

theorem cpn_tDD_pow (σ : Sg E) (h : ℕ) : cpn σ (deRhamTensorPeriodT E ^ h) = W.tD p ^ h := by
  rw [map_pow]; rfl

theorem smul_deRhamTensorPeriodT_pow_inj {c c' : E} (h : ℕ) (e : c • deRhamTensorPeriodT E ^ h = c' • deRhamTensorPeriodT E ^ h) : c = c' := by
  obtain ⟨σ⟩ := nonempty_embeddings E
  exact sc_inj (σ := σ) (by rw [cpn_tDD_pow]; exact pow_ne_zero h tD_ne_zero) e

theorem t_inj (hok : R.Ok) {c c' : E} (h : ℕ) (e : c • R.t ^ h = c' • R.t ^ h) : c = c' := by
  refine smul_deRhamTensorPeriodT_pow_inj h ?_
  have := congrArg R.ι e
  rwa [map_smul, map_smul, map_pow, hok.t_ι] at this

theorem sigP_tDD_pow (hok : R.Ok) (g : Γ p) (h : ℕ) :
    permutingGaloisAction E g (deRhamTensorPeriodT E ^ h) = algebraMap E _ (cyclotomicCharacterCoeffField E g ^ h) * deRhamTensorPeriodT E ^ h := by
  have e : permutingGaloisAction E g (deRhamTensorPeriodT E) = cyclotomicCharacterCoeffField E g • deRhamTensorPeriodT E := by
    rw [← hok.t_ι, ← hok.ι_s, hok.t_s, map_smul]
  rw [map_pow, e, smul_pow, Algebra.smul_def]

theorem ac_apply (U : Γ p → Matrix J J E) (g : Γ p) (x : J → B) (i : J) :
    R.ac U g x i = ∑ j, algebraMap E B (U g i j) * R.s g (x j) := rfl

theorem firstOrderDeRhamAction_eq_sum (U : Γ p → Matrix J J E) (g : Γ p) (x : J → DDr E) (i : J) :
    firstOrderDeRhamAction U g x i = ∑ j, algebraMap E (DDr E) (U g i j) * permutingGaloisAction E g (x j) := rfl

theorem ac_add (U : Γ p → Matrix J J E) (g : Γ p) (x y : J → B) :
    R.ac U g (x + y) = R.ac U g x + R.ac U g y := by
  funext i; simp only [ac_apply, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem ac_smul (U : Γ p → Matrix J J E) (g : Γ p) (c : E) (x : J → B) :
    R.ac U g (c • x) = c • R.ac U g x := by
  funext i; simp only [ac_apply, Pi.smul_apply, map_smul, Finset.smul_sum, mul_smul_comm]

theorem ac_tau {g : Γ p} {τ : B} {d : E} (hτ : R.s g τ = d • τ) (U : Γ p → Matrix J J E) (w : J → E) (i : J) :
    R.ac U g (fun j => w j • τ) i = (d * (U g *ᵥ w) i) • τ := by
  simp only [ac_apply, map_smul, hτ, smul_smul]
  simp only [Algebra.smul_def, Matrix.mulVec, dotProduct, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem ι_ac (hok : R.Ok) (U : Γ p → Matrix J J E) (g : Γ p) (x : J → B) (i : J) :
    R.ι (R.ac U g x i) = firstOrderDeRhamAction U g (fun j => R.ι (x j)) i := by
  simp only [ac_apply, firstOrderDeRhamAction_eq_sum, map_sum, map_mul, AlgHom.commutes, hok.ι_s]

theorem φ_ac (hok : R.Ok) (U : Γ p → Matrix J J E) (g : Γ p) {h : ℕ} {x : J → B}
    (hx : ∀ j, R.φ (x j) = (p : B) ^ h * x j) (i : J) :
    R.φ (R.ac U g x i) = (p : B) ^ h * R.ac U g x i := by
  simp only [ac_apply, map_sum, map_mul, AlgHom.commutes, hok.φ_s, hx, map_pow, map_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem ac_mul (hok : R.Ok) (U : Γ p → Matrix J J E) {a b : Γ p} (hU : U (a * b) = U a * U b) (x : J → B) :
    R.ac U (a * b) x = R.ac U a (R.ac U b x) := by
  funext i
  simp only [ac_apply, map_sum, map_mul, AlgHom.commutes, hU, Matrix.mul_apply, hok.s_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem firstOrderDeRhamAction_add_mul (U : Γ p → Matrix J J E) (g : Γ p) (y z : J → DDr E) (T : DDr E) (i : J) :
    firstOrderDeRhamAction U g (fun j => y j + T * z j) i = firstOrderDeRhamAction U g y i + permutingGaloisAction E g T * firstOrderDeRhamAction U g z i := by
  simp only [firstOrderDeRhamAction_eq_sum, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem permutedGalois_apply_of_mem_fix {g : Γ p} (hg : g ∈ conjugatesFixer E) (z : DDr E) (σ : Sg E) : permutingGaloisAction E g z σ = σDp g (z σ) := by
  show σDp g (z (((g⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp σ)) = σDp g (z σ)
  rw [show ((g⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp σ = σ from
    AlgHom.ext fun a => (conjugatesFixer E).inv_mem hg σ a]

end
end DeRhamTensorGaloisAction
end PhiModuleTheory.X
end
section

open scoped Matrix Classical Topology
open Filter

namespace PhiModuleTheory.X
namespace CoboundaryContinuity
open PadicHodge PadicHodge.G PhiModuleTheory.X.DeRhamTensorComponents PhiModuleTheory.X.EmbeddingCharacters PhiModuleTheory.X.MatrixMapConvergence PhiModuleTheory.X.DeRhamTensorGaloisAction
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {J : Type} [Fintype J] [DecidableEq J]

theorem isContinuousRepOn_inf_fix [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {U : Γ p → Matrix J J E} (hU : IsContinuousRepOn H U) :
    IsContinuousRepOn (H ⊓ conjugatesFixer E) U :=
  ⟨by rw [Subgroup.coe_inf]; exact hU.op.inter (isOpen_fixingSubgroup_embeddings E), hU.one, fun a ha b hb => hU.mul a ha.1 b hb.1,
    fun ε hε => let ⟨V, o, hV⟩ := hU.ct ε hε; ⟨V, o, fun g hg => hV g hg.1⟩⟩

omit [Fintype J] [DecidableEq J] in
theorem continuityCondition_of_inf_fix [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {f : Γ p → J → E}
    (h : TendsToZeroAtOneOn (H ⊓ conjugatesFixer E) f) : TendsToZeroAtOneOn H f := fun ε hε => by
  obtain ⟨V, o, hV⟩ := h ε hε
  exact ⟨V ⊓ conjugatesFixer E, by rw [Subgroup.coe_inf]; exact o.inter (isOpen_fixingSubgroup_embeddings E),
    fun g hg hgV i => hV g ⟨hg, hgV.2⟩ hgV.1 i⟩

theorem continuityCondition_one_sub_one (H : Subgroup (Γ p)) : TendsToZeroAtOneOn H fun (_ : Γ p) (_ : Unit) => (1 : E) - 1 := fun ε hε =>
  ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun g _ _ _ => by simpa using hε.le⟩

theorem ct_of_algebraMap_eq_coboundary [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {U : Γ p → Matrix J J E} (hU : IsContinuousRepOn H U)
    (bb : J → DDr E) (y : Γ p → J → E)
    (hy : ∀ g ∈ H, ∀ i, algebraMap E (DDr E) (y g i) = firstOrderDeRhamAction U g bb i - bb i) : TendsToZeroAtOneOn H y := by
  obtain ⟨σ⟩ := nonempty_embeddings E
  refine continuityCondition_of_inf_fix (continuous_at_one_of_tendsto_embedding _ _ σ fun i => ?_)
  refine Tendsto.congr' ?_ (y_tend σ _ U (isContinuousRepOn_inf_fix hU) (fun _ => 1) (continuityCondition_one_sub_one _) (fun j => thD p (bb j σ)) i)
  filter_upwards [self_mem_nhdsWithin] with g hg
  have e := congrArg (cpn σ) (hy g hg.1 i)
  rw [deRhamComponent_algebraMap, map_sub, firstOrderDeRhamAction_eq_sum, map_sum] at e
  simp only [map_mul, deRhamComponent_apply, permutedGalois_apply_of_mem_fix hg.2] at e
  have e2 := congrArg (thD p) e
  simp only [map_sub, map_mul, map_sum, thetaBdR_galois] at e2
  simp only [map_one, one_mul]
  exact e2.symm

end
end CoboundaryContinuity

open PadicHodge DeRhamTensorComponents EmbeddingCharacters DeRhamTensorGaloisAction CoboundaryContinuity in
theorem gExp (p : ℕ) [Fact p.Prime] : GeneralExponentialMap p := by
  intro E B _ _ R hok J _ _ H U h x hU hx
  have := hok.fd
  choose u hu using fun i => hok.surj h (x i)
  choose bb hbb using fun i => (hu i).2
  obtain ⟨v, hv⟩ : ∃ v : Γ p → J → B, ∀ g i, v g i = R.ac U g u i - cyclotomicCharacterCoeffField E g ^ h • u i :=
    ⟨_, fun _ _ => rfl⟩
  have hφv : ∀ g i, R.φ (v g i) = (p : B) ^ h * v g i := fun g i => by
    rw [hv, map_sub, map_smul, φ_ac hok U g (fun j => (hu j).1), (hu i).1, Algebra.smul_def,
      Algebra.smul_def]
    ring
  have hιu' : ∀ j, R.ι (u j) = x j + deRhamTensorPeriodT E ^ h * bb j := fun j => by rw [← hbb j]; ring
  have hιu : (fun j => R.ι (u j)) = fun j => x j + deRhamTensorPeriodT E ^ h * bb j := funext hιu'
  have hιv : ∀ g ∈ H, ∀ i, R.ι (v g i) =
      algebraMap E _ (cyclotomicCharacterCoeffField E g ^ h) * deRhamTensorPeriodT E ^ h * (firstOrderDeRhamAction U g bb i - bb i) := fun g hg i => by
    have e1 := congrFun (hx g hg) i
    rw [Pi.smul_apply] at e1
    rw [hv, map_sub, map_smul, ι_ac hok, hιu, firstOrderDeRhamAction_add_mul, e1, sigP_tDD_pow hok, hιu' i, Algebra.smul_def,
      Algebra.smul_def]
    ring
  have hdv : ∀ g ∈ H, ∀ i, deRhamTensorPeriodT E ^ h ∣ R.ι (v g i) := fun g hg i => by
    rw [hιv g hg i]; exact ⟨algebraMap E _ (cyclotomicCharacterCoeffField E g ^ h) * (firstOrderDeRhamAction U g bb i - bb i), by ring⟩
  choose! a0 ha0 using fun g (hg : g ∈ H) i => hok.ker h (v g i) (hφv g i) (hdv g hg i)
  obtain ⟨y, hy⟩ : ∃ y : Γ p → J → E, ∀ g i, y g i = if g ∈ H then (cyclotomicCharacterCoeffField E g ^ h)⁻¹ * a0 g i else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hyv : ∀ g ∈ H, ∀ i, v g i = (cyclotomicCharacterCoeffField E g ^ h * y g i) • R.t ^ h := fun g hg i => by
    rw [hy, if_pos hg, mul_inv_cancel_left₀ (pow_ne_zero h (chi_ne0 g))]; exact ha0 g hg i
  have hyD : ∀ g ∈ H, ∀ i, algebraMap E (DDr E) (y g i) = firstOrderDeRhamAction U g bb i - bb i := fun g hg i => by
    have e := hιv g hg i
    rw [hyv g hg i, map_smul, map_pow, hok.t_ι, Algebra.smul_def, map_mul] at e
    have e' : (algebraMap E (DDr E) (cyclotomicCharacterCoeffField E g ^ h) * deRhamTensorPeriodT E ^ h) * algebraMap E (DDr E) (y g i) =
        (algebraMap E (DDr E) (cyclotomicCharacterCoeffField E g ^ h) * deRhamTensorPeriodT E ^ h) * (firstOrderDeRhamAction U g bb i - bb i) := by
      linear_combination e
    refine deRhamComponent_ext fun σ => ?_
    have hne : cpn σ (algebraMap E (DDr E) (cyclotomicCharacterCoeffField E g ^ h) * deRhamTensorPeriodT E ^ h) ≠ 0 := by
      rw [map_mul, deRhamComponent_algebraMap, cpn_tDD_pow]
      exact mul_ne_zero ((map_ne_zero _).2 ((map_ne_zero _).2 (pow_ne_zero h (chi_ne0 g))))
        (pow_ne_zero h tD_ne_zero)
    have e2 := congrArg (cpn σ) e'
    rw [map_mul, map_mul] at e2
    exact mul_left_cancel₀ hne e2
  have hvec : ∀ g, R.ac U g u = v g + cyclotomicCharacterCoeffField E g ^ h • u := fun g => funext fun j => by
    rw [Pi.add_apply, Pi.smul_apply, hv, sub_add_cancel]
  have hcoc : ∀ a ∈ H, ∀ b ∈ H, y (a * b) = y a + U a *ᵥ y b := fun a ha b hb => by
    funext i
    have hab := hU.mul a ha b hb
    have e : v (a * b) i = R.ac U a (v b) i + cyclotomicCharacterCoeffField E b ^ h • v a i := by
      rw [hv (a * b) i, ac_mul hok U hab, hvec b, ac_add, ac_smul, hvec a, cyclotomicCharacterCoeffField_mul, mul_pow]
      simp only [Pi.add_apply, Pi.smul_apply, smul_add]
      simp only [Algebra.smul_def, map_mul]
      ring
    have hw : v b = fun j => (cyclotomicCharacterCoeffField E b ^ h * y b j) • R.t ^ h := funext fun j => hyv b hb j
    have ht : R.s a (R.t ^ h) = cyclotomicCharacterCoeffField E a ^ h • R.t ^ h := by rw [map_pow, hok.t_s, smul_pow]
    rw [hyv _ (mul_mem ha hb), hw, ac_tau ht U (fun j => cyclotomicCharacterCoeffField E b ^ h * y b j), hyv a ha, smul_smul,
      ← add_smul] at e
    have e2 := t_inj hok h e
    have hm : (U a *ᵥ fun j => cyclotomicCharacterCoeffField E b ^ h * y b j) i = cyclotomicCharacterCoeffField E b ^ h * (U a *ᵥ y b) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hm, cyclotomicCharacterCoeffField_mul, mul_pow] at e2
    have hne : cyclotomicCharacterCoeffField E a ^ h * cyclotomicCharacterCoeffField E b ^ h ≠ 0 :=
      mul_ne_zero (pow_ne_zero h (chi_ne0 a)) (pow_ne_zero h (chi_ne0 b))
    rw [Pi.add_apply]
    apply mul_left_cancel₀ hne
    linear_combination e2
  refine ⟨u, y, fun i => (hu i).1, fun i => (hu i).2,
    ⟨fun g hg => funext fun i => by rw [hy, if_neg hg]; rfl, hcoc, ct_of_algebraMap_eq_coboundary hU bb y hyD⟩,
    fun g hg i => ?_⟩
  rw [← hv]
  exact hyv g hg i
end PhiModuleTheory.X
end
section

open scoped Matrix Classical Topology
open Filter

namespace PhiModuleTheory.X
namespace CyclotomicInvariantDimension
open PadicHodge NormedDualRepresentation
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

section chiS
theorem chi_ne (g : Γ p) : cyclotomicCharacterCoeffField E g ≠ 0 := by
  have h : cyclotomicCharacterCoeffField E g * cyclotomicCharacterCoeffField E g⁻¹ = 1 := by
    rw [← DeRhamTensorComponents.cyclotomicCharacterCoeffField_mul, mul_inv_cancel, DeRhamTensorComponents.cyclotomicCharacterCoeffField_one]
  exact left_ne_zero_of_mul_eq_one h

theorem continuityCondition_cyclotomic_sub_one (H : Subgroup (Γ p)) : TendsToZeroAtOneOn H fun g (_ : Unit) => cyclotomicCharacterCoeffField E g - 1 := by
  obtain ⟨σ⟩ := EmbeddingCharacters.nonempty_embeddings E
  refine DeRhamTensorComponents.continuous_at_one_of_tendsto_embedding _ _ σ fun _ => ?_
  have := (DeRhamTensorComponents.chi_tend σ (H : Set (Γ p))).sub_const 1
  rw [sub_self] at this
  refine Tendsto.congr' ?_ this
  exact Eventually.of_forall fun g => by simp only [map_sub, map_one]
end chiS

section acS
variable {B : Type} [CommRing B] [Algebra E B] (R : GeneralPeriodData E B) {κ : Type} [Fintype κ]
  (M : Γ p → Matrix κ κ E) (g : Γ p)

theorem ac_zero : R.ac M g 0 = 0 := by
  unfold GeneralPeriodData.ac
  simp only [Pi.zero_apply, map_zero]
  exact Matrix.mulVec_zero _

theorem ac_add (x y : κ → B) : R.ac M g (x + y) = R.ac M g x + R.ac M g y := by
  unfold GeneralPeriodData.ac
  simp only [Pi.add_apply, map_add]
  exact Matrix.mulVec_add _ _ _

theorem ac_sub (x y : κ → B) : R.ac M g (x - y) = R.ac M g x - R.ac M g y := by
  unfold GeneralPeriodData.ac
  simp only [Pi.sub_apply, map_sub]
  exact Matrix.mulVec_sub _ _ _

theorem ac_smul (d : E) (x : κ → B) : R.ac M g (d • x) = d • R.ac M g x := by
  unfold GeneralPeriodData.ac
  have : (fun i => R.s g ((d • x) i)) = d • fun i => R.s g (x i) := by
    funext i; simp only [Pi.smul_apply, map_smul]
  rw [this, Matrix.mulVec_smul]

theorem ac_sum {α : Type} (s : Finset α) (f : α → κ → B) :
    R.ac M g (∑ a ∈ s, f a) = ∑ a ∈ s, R.ac M g (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ac_zero R M g
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ac_add, ih]

theorem s_t_pow_eq_chiE_pow_smul (hR : R.Ok) (h : ℕ) : R.s g (R.t ^ h) = cyclotomicCharacterCoeffField E g ^ h • R.t ^ h := by
  rw [map_pow, hR.t_s, smul_pow]

theorem action_smul_t_pow (hR : R.Ok) (h : ℕ) (v : κ → E) :
    R.ac M g (fun i => v i • R.t ^ h) = fun j => (cyclotomicCharacterCoeffField E g ^ h * (M g *ᵥ v) j) • R.t ^ h := by
  unfold GeneralPeriodData.ac
  funext j
  simp only [Algebra.smul_def, map_mul, AlgHom.commutes, map_pow, hR.t_s, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Finset.mul_sum, Finset.sum_mul, map_sum, mul_pow]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem frobenius_smul_t_pow (hR : R.Ok) (h : ℕ) (v : E) : R.φ (v • R.t ^ h) = (p : B) ^ h * (v • R.t ^ h) := by
  rw [map_smul, map_pow, hR.t_φ, mul_pow, mul_smul_comm]
end acS

section dExtS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)} {s : ℕ}
  {V : Γ p → Matrix ι ι E} {y : Fin s → Γ p → ι → E}

theorem isContinuousRepOn_dualExtension (hV : IsContinuousRepOn H V) (hy : ∀ l, IsContinuousCocycleOn H V (y l)) : IsContinuousRepOn H (dExt V y) :=
  isContinuousRepOn_twist (isContinuousRepOn_dualMatrixRep (isContinuousRepOn_extensionRep hV hy)) (DeRhamTensorComponents.cyclotomicCharacterCoeffField_one E) (fun a _ b _ => DeRhamTensorComponents.cyclotomicCharacterCoeffField_mul E a b) (continuityCondition_cyclotomic_sub_one H)

theorem dualExtension_congr_one_mod_prime (hV : IsCongruentOneModP H V) (hy : ∀ l, ∀ g ∈ H, ∀ i, ‖(y l g i : Qp p)‖ ≤ ‖(p : Qp p)‖)
    (hc : ∀ g ∈ H, ‖(cyclotomicCharacterCoeffField E g - 1 : E).1‖ ≤ ‖(p : Qp p)‖) : IsCongruentOneModP H (dExt V y) :=
  isSmall_twist (isSmall_dualMatrixRep (isSmall_extensionRep hV hy)) hc

theorem dExt_inr (V : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E) (g : Γ p) (z : Fin s → E) :
    dExt V y g *ᵥ Sum.elim (0 : ι → E) z = Sum.elim (0 : ι → E) (cyclotomicCharacterCoeffField E g • z) := by
  ext (i | l) <;> simp [dExt, twistAux₂, Matrix.smul_mulVec, dualMatrixRep_extensionRep, Matrix.fromBlocks_mulVec]

theorem dExt_inl (V : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E) (g : Γ p) (w : ι ⊕ Fin s → E) (i : ι) :
    (dExt V y g *ᵥ w) (Sum.inl i) = (twistAux₂ (cyclotomicCharacterCoeffField E) (dualMatrixRep₃ V) g *ᵥ fun i => w (Sum.inl i)) i := by
  simp [dExt, twistAux₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, dualMatrixRep₃, extensionRep]

theorem ac_inl {B : Type} [CommRing B] [Algebra E B] (R : GeneralPeriodData E B) (V : Γ p → Matrix ι ι E)
    (y : Fin s → Γ p → ι → E) (g : Γ p) (x : ι ⊕ Fin s → B) (i : ι) :
    R.ac (dExt V y) g x (Sum.inl i) = R.ac (twistAux₂ (cyclotomicCharacterCoeffField E) (dualMatrixRep₃ V)) g (fun i => x (Sum.inl i)) i := by
  simp [GeneralPeriodData.ac, dExt, twistAux₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, dualMatrixRep₃, extensionRep]

theorem dInv_mem (hind : ∀ (c : Fin s → E) (v : ι → E), (∀ g ∈ H, ∑ l, c l • y l g = V g *ᵥ v - v) → c = 0)
    {f : ι ⊕ Fin s → E} (hf : f ∈ dInv H (dExt V y)) :
    (fun l => f (Sum.inr l)) = 0 ∧ (fun i => f (Sum.inl i)) ∈ rInv H V := by
  have h1 : ∀ g ∈ H, extensionRep V y g *ᵥ f = f := by
    intro g hg
    have := hf g⁻¹ (H.inv_mem hg)
    rw [dExt, twistAux₂, Matrix.vecMul_smul, dualMatrixRep₃, inv_inv, Matrix.vecMul_transpose] at this
    exact smul_right_injective _ (chi_ne g⁻¹) this
  set a : ι → E := fun i => f (Sum.inl i)
  set c : Fin s → E := fun l => f (Sum.inr l)
  have hf' : f = Sum.elim a c := by ext (i | l) <;> rfl
  have h2 : ∀ g ∈ H, V g *ᵥ a + (Matrix.of fun i l => y l g i) *ᵥ c = a := by
    intro g hg; funext i
    have := congrFun (h1 g hg) (Sum.inl i)
    rw [hf'] at this
    simpa [extensionRep, Matrix.fromBlocks_mulVec] using this
  have hc : c = 0 := hind c (-a) fun g hg => by
    have := h2 g hg
    have e : (Matrix.of fun i l => y l g i) *ᵥ c = ∑ l, c l • y l g := by
      ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [e] at this
    rw [Matrix.mulVec_neg, eq_sub_of_add_eq' this]; abel
  refine ⟨hc, fun g hg => ?_⟩
  have := h2 g hg; rwa [hc, Matrix.mulVec_zero, add_zero] at this

theorem dInv_le (hind : ∀ (c : Fin s → E) (v : ι → E), (∀ g ∈ H, ∑ l, c l • y l g = V g *ᵥ v - v) → c = 0) :
    Module.finrank E (dInv H (dExt V y)) ≤ Module.finrank E (rInv H V) := by
  let L : (ι ⊕ Fin s → E) →ₗ[E] (ι → E) := LinearMap.funLeft E E Sum.inl
  let L' : dInv H (dExt V y) →ₗ[E] rInv H V :=
    (L.domRestrict _).codRestrict _ fun f => (dInv_mem hind f.2).2
  refine LinearMap.finrank_le_finrank_of_injective (f := L') fun f f' hff => ?_
  have hd : ∀ f : dInv H (dExt V y), (f : ι ⊕ Fin s → E) = Sum.elim (fun i => (f : ι ⊕ Fin s → E) (Sum.inl i)) 0 :=
    fun f => by
      funext j
      rcases j with i | l
      · rfl
      · exact congrFun (dInv_mem hind f.2).1 l
  have e : (fun i => (f : ι ⊕ Fin s → E) (Sum.inl i)) = fun i => (f' : ι ⊕ Fin s → E) (Sum.inl i) :=
    congrArg Subtype.val hff
  exact Subtype.ext (by rw [hd f, hd f', e])
end dExtS

end
end CyclotomicInvariantDimension
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace CocycleFamilyIndependence₂
open PadicHodge NormedDualRepresentation CyclotomicInvariantDimension
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : GeneralPeriodData E B)
  {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι E} {s : ℕ}
  {y : Fin s → Γ p → ι → E}

def fam (V : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E) (H : Subgroup (Γ p))
    {Ka Kb Kc : Type} (Fa : Ka → Γ p → Fin s → E) (vb : Kb → ι → E) (yc : Kc → Γ p → ι ⊕ Fin s → E) :
    Ka ⊕ (Kb ⊕ Kc) → Γ p → ι ⊕ Fin s → E
  | Sum.inl a => fun g => Sum.elim 0 (Fa a g)
  | Sum.inr (Sum.inl b) => fun g =>
      if g ∈ H then dExt V y g *ᵥ Sum.elim (vb b) 0 - Sum.elim (vb b) 0 else 0
  | Sum.inr (Sum.inr c) => yc c

theorem eq_zero_of_smul_t_pow_eq_zero (hR : R.Ok) (h : ℕ) {v : E} (hv : v • R.t ^ h = 0) : v = 0 := by
  obtain ⟨σ⟩ := EmbeddingCharacters.nonempty_embeddings E
  have h1 := congrArg R.ι hv
  rw [map_smul, map_pow, hR.t_ι, map_zero] at h1
  have h2 := congrFun h1 σ
  have e : (v • deRhamTensorPeriodT E ^ h) σ = G.fD p (σ v) * W.tD p ^ h := by
    rw [Algebra.smul_def]; rfl
  rw [e] at h2
  have ht : W.tD p ^ h ≠ 0 := pow_ne_zero _ ((W.tBdRPlus_associated_xi (p := p)).ne_zero_iff.2 G.xB_ne_zero)
  have h3 := (mul_eq_zero.1 h2).resolve_right ht
  simpa using h3

theorem inl_coords_combination_eq_zero {Ka Kb Kc : Type} [Fintype Ka] [Fintype Kb] [Fintype Kc]
    (Fa : Ka → Γ p → Fin s → E) (vb : Kb → ι → E) (yc : Kc → Γ p → ι ⊕ Fin s → E)
    (c : Ka ⊕ (Kb ⊕ Kc) → ℚ_[p]) (hc : ∑ k, c k • fam V y H Fa vb yc k = 0) {g : Γ p} (hg : g ∈ H) (i : ι) :
    (twistAux₂ (cyclotomicCharacterCoeffField E) (dualMatrixRep₃ V) g *ᵥ ∑ b, c (Sum.inr (Sum.inl b)) • vb b) i -
      (∑ b, c (Sum.inr (Sum.inl b)) • vb b) i + ∑ k, c (Sum.inr (Sum.inr k)) • yc k g (Sum.inl i) = 0 := by
  have h0 := congrFun (congrFun hc g) (Sum.inl i)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at h0
  have e2 : ∀ b, fam V y H Fa vb yc (Sum.inr (Sum.inl b)) g (Sum.inl i) =
      (twistAux₂ (cyclotomicCharacterCoeffField E) (dualMatrixRep₃ V) g *ᵥ vb b) i - vb b i := fun b => by
    simp only [fam, if_pos hg, Pi.sub_apply, dExt_inl, Sum.elim_inl]
  simp only [fam, Sum.elim_inl, Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_add] at h0
  simp only [fam] at e2
  rw [← h0, Finset.sum_congr rfl fun b _ => congrArg _ (e2 b)]
  congr 1
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_sub,
    Finset.sum_sub_distrib]

theorem inl_sum_add_smul_t_pow_eq_zero (hR : R.Ok) (hNP : NoPer R H V) (h : ℕ) {Kc : Type} [Fintype Kc]
    (u : Kc → ι ⊕ Fin s → B) (yc : Kc → Γ p → ι ⊕ Fin s → E)
    (hu1 : ∀ k j, R.φ (u k j) = (p : B) ^ h * u k j)
    (hu3 : ∀ k, ∀ g ∈ H, ∀ j, R.ac (dExt V y) g (u k) j - cyclotomicCharacterCoeffField E g ^ h • u k j =
      (cyclotomicCharacterCoeffField E g ^ h * yc k g j) • R.t ^ h)
    (d : Kc → E) (vbar : ι → E)
    (hA : ∀ g ∈ H, ∀ i, (twistAux₂ (cyclotomicCharacterCoeffField E) (dualMatrixRep₃ V) g *ᵥ vbar) i - vbar i +
      ∑ k, d k * yc k g (Sum.inl i) = 0) (i : ι) :
    (∑ k, d k • u k) (Sum.inl i) + vbar i • R.t ^ h = 0 := by
  let x' : ι → B := fun i => (∑ k, d k • u k) (Sum.inl i) + vbar i • R.t ^ h
  have hφ : ∀ i, R.φ (x' i) = (p : B) ^ h * x' i := by
    intro i
    simp only [x', map_add, frobenius_smul_t_pow R hR, mul_add, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, hu1,
      Finset.mul_sum, mul_smul_comm]
  have hinv : ∀ g ∈ H, R.ac (twistAux₂ (cyclotomicCharacterCoeffField E) (dualMatrixRep₃ V)) g x' = cyclotomicCharacterCoeffField E g ^ h • x' := by
    intro g hg
    have e1 : x' = (fun i => (∑ k, d k • u k) (Sum.inl i)) + fun i => vbar i • R.t ^ h := rfl
    rw [e1, ac_add, action_smul_t_pow R _ g hR h]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [← ac_inl R V y g _ i, ac_sum]
    simp only [ac_smul, Finset.sum_apply, Pi.smul_apply]
    have h2 : ∀ k, R.ac (dExt V y) g (u k) (Sum.inl i) =
        cyclotomicCharacterCoeffField E g ^ h • u k (Sum.inl i) + (cyclotomicCharacterCoeffField E g ^ h * yc k g (Sum.inl i)) • R.t ^ h := fun k =>
      sub_eq_iff_eq_add'.1 (hu3 k g hg (Sum.inl i))
    simp only [h2, smul_add, Finset.sum_add_distrib]
    have h3 : (twistAux₂ (cyclotomicCharacterCoeffField E) (dualMatrixRep₃ V) g *ᵥ vbar) i = vbar i - ∑ k, d k * yc k g (Sum.inl i) := by
      linear_combination hA g hg i
    rw [h3]
    have h4 : ∑ k, d k • (cyclotomicCharacterCoeffField E g ^ h * yc k g (Sum.inl i)) • R.t ^ h =
        (cyclotomicCharacterCoeffField E g ^ h * ∑ k, d k * yc k g (Sum.inl i)) • R.t ^ h := by
      rw [Finset.mul_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_smul]; ring_nf
    have h5 : ∑ k, d k • cyclotomicCharacterCoeffField E g ^ h • u k (Sum.inl i) = cyclotomicCharacterCoeffField E g ^ h • ∑ k, d k • u k (Sum.inl i) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    rw [h4, h5]
    module
  exact congrFun (hNP h x' hφ hinv) i

theorem ind (hR : R.Ok) (hNP : NoPer R H V) (h : ℕ) {Ka Kb Kc : Type} [Fintype Ka] [Fintype Kb]
    [Fintype Kc] (Fa : Ka → Γ p → Fin s → E) (hFa : LinearIndependent ℚ_[p] Fa)
    (vb : Kb → ι → E) (hvb : LinearIndependent ℚ_[p] vb)
    (u : Kc → ι ⊕ Fin s → B) (yc : Kc → Γ p → ι ⊕ Fin s → E) (X : Kc → ι ⊕ Fin s → DDr E)
    (hu1 : ∀ k j, R.φ (u k j) = (p : B) ^ h * u k j) (hu2 : ∀ k j, deRhamTensorPeriodT E ^ h ∣ R.ι (u k j) - X k j)
    (hu3 : ∀ k, ∀ g ∈ H, ∀ j, R.ac (dExt V y) g (u k) j - cyclotomicCharacterCoeffField E g ^ h • u k j =
      (cyclotomicCharacterCoeffField E g ^ h * yc k g j) • R.t ^ h)
    (hX : ∀ d : Kc → ℚ_[p], (∀ i, deRhamTensorPeriodT E ^ h ∣ ∑ k, algebraMap ℚ_[p] E (d k) • X k (Sum.inl i)) → d = 0) :
    LinearIndependent ℚ_[p] (fam V y H Fa vb yc) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let cb : Kb → ℚ_[p] := fun b => c (Sum.inr (Sum.inl b))
  let cc : Kc → ℚ_[p] := fun k => c (Sum.inr (Sum.inr k))
  let d : Kc → E := fun k => algebraMap ℚ_[p] E (cc k)
  let vbar : ι → E := ∑ b, cb b • vb b
  have hA : ∀ g ∈ H, ∀ i, (twistAux₂ (cyclotomicCharacterCoeffField E) (dualMatrixRep₃ V) g *ᵥ vbar) i - vbar i +
      ∑ k, d k * yc k g (Sum.inl i) = 0 := by
    intro g hg i
    have := inl_coords_combination_eq_zero (V := V) (y := y) (H := H) Fa vb yc c hc hg i
    have e : ∑ k, d k * yc k g (Sum.inl i) = ∑ k, c (Sum.inr (Sum.inr k)) • yc k g (Sum.inl i) :=
      Finset.sum_congr rfl fun k _ => (Algebra.smul_def _ _).symm
    rw [e]; exact this
  have hC := inl_sum_add_smul_t_pow_eq_zero R hR hNP h u yc hu1 hu3 d vbar hA
  have hcc : cc = 0 := hX cc fun i => by
    have h1 : deRhamTensorPeriodT E ^ h ∣ R.ι ((∑ k, d k • u k) (Sum.inl i)) := by
      rw [eq_neg_of_add_eq_zero_left (hC i), map_neg, map_smul, dvd_neg, map_pow, hR.t_ι, Algebra.smul_def]
      exact dvd_mul_left _ _
    have h2 : deRhamTensorPeriodT E ^ h ∣ R.ι ((∑ k, d k • u k) (Sum.inl i)) - ∑ k, d k • X k (Sum.inl i) := by
      rw [Finset.sum_apply, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun k _ => by
        rw [Pi.smul_apply, map_smul, ← smul_sub, Algebra.smul_def]; exact (hu2 k _).mul_left _
    have := dvd_sub h1 h2
    rwa [sub_sub_cancel] at this
  have hcc' : ∀ k, c (Sum.inr (Sum.inr k)) = 0 := fun k => congrFun hcc k
  have hxs : (∑ k, d k • u k) = 0 := by
    simp only [d, cc, hcc', map_zero, zero_smul, Finset.sum_const_zero]
  have hv : vbar = 0 := funext fun i => by
    have h' := hC i
    rw [hxs, Pi.zero_apply, zero_add] at h'
    exact eq_zero_of_smul_t_pow_eq_zero R hR h h'
  have hcb : ∀ b, c (Sum.inr (Sum.inl b)) = 0 := Fintype.linearIndependent_iff.1 hvb cb hv
  have hca : ∀ a, c (Sum.inl a) = 0 := by
    have h0 : ∑ a, c (Sum.inl a) • Fa a = 0 := by
      funext g l
      have := congrFun (congrFun hc g) (Sum.inr l)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, hcb, hcc', zero_smul,
        Finset.sum_const_zero, add_zero] at this
      simpa [fam] using this
    exact Fintype.linearIndependent_iff.1 hFa _ h0
  rintro (a | b | k)
  · exact hca a
  · exact hcb b
  · exact hcc' k

end
end CocycleFamilyIndependence₂
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace CoordinateCocycles
open PadicHodge NormedDualRepresentation CyclotomicInvariantDimension CocycleFamilyIndependence₂
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)}
  {V : Γ p → Matrix ι ι E} {s : ℕ} {y : Fin s → Γ p → ι → E}

def cocycleInCoordinate {K : Type} (w : K → Γ p → Unit → E) (m : K × Fin s) (g : Γ p) : Fin s → E :=
  Pi.single m.2 (w m.1 g ())

theorem cocycleInCoordinate_z {w : Γ p → Unit → E} (hw : IsContinuousCocycleOn H (twistAux₂ (cyclotomicCharacterCoeffField E) fun _ => (1 : Matrix Unit Unit E)) w) (l : Fin s) :
    IsContinuousCocycleOn H (dExt V y) (fun g => Sum.elim (0 : ι → E) (Pi.single l (w g ()))) := by
  refine ⟨fun g hg => by simp [hw.1 g hg], fun a ha b hb => ?_, ?_⟩
  · beta_reduce
    rw [dExt_inr]
    have e := congrFun (hw.2.1 a ha b hb) ()
    simp only [Pi.add_apply, twistAux₂, Matrix.smul_mulVec, Pi.smul_apply, Matrix.one_mulVec, smul_eq_mul] at e
    rw [e]
    funext j
    rcases j with i | l'
    · simp
    · by_cases hl : l' = l
      · subst hl; simp
      · simp [hl]
  · intro ε hε
    obtain ⟨U, o, h⟩ := hw.2.2 ε hε
    refine ⟨U, o, fun g hg hU j => ?_⟩
    rcases j with i | l'
    · simp [hε.le]
    · by_cases hl : l' = l
      · subst hl; simpa using h g hg hU ()
      · simp [hl, hε.le]

theorem linearIndependent_cocycleInCoordinate {K : Type} [Fintype K] {w : K → Γ p → Unit → E} (hw : LinearIndependent ℚ_[p] w) :
    LinearIndependent ℚ_[p] (cocycleInCoordinate (s := s) w) := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro c hc m
  obtain ⟨k, l⟩ := m
  refine hw (fun k => c (k, l)) ?_ k
  funext g u
  have := congrFun (congrFun hc g) l
  simpa [Fintype.sum_prod_type, cocycleInCoordinate, Finset.sum_apply, Pi.single_apply] using this

def scaledBasisVector₂ {e : ℕ} (b : Fin e → E) (m : Fin e × ι) : ι → E := Pi.single m.2 (b m.1)

theorem linearIndependent_scaledBasisVector {e : ℕ} {b : Fin e → E} (hb : LinearIndependent ℚ_[p] b) :
    LinearIndependent ℚ_[p] (scaledBasisVector₂ (ι := ι) b) := by
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro c hc m
  obtain ⟨j, i⟩ := m
  refine hb (fun j => c (j, i)) ?_ j
  have := congrFun hc i
  simpa [Fintype.sum_prod_type, scaledBasisVector₂, Finset.sum_apply, Pi.single_apply] using this

end
end CoordinateCocycles

open PadicHodge NormedDualRepresentation CyclotomicInvariantDimension CocycleFamilyIndependence₂ CoordinateCocycles in
theorem gCore_of (p : ℕ) [Fact p.Prime] (he : EulerCharacteristicInequality p) (hx : GeneralExponentialMap p) (hk : KummerCocycleLowerBound p) : GeneralCocycleCount p := by
  intro E B _ _ R hok ι _ _ H V s h N y hV hVs hc hy hys hind hNP hFam
  have := hok.fd
  obtain ⟨x, hx1, hx2⟩ := hFam
  have hU : IsContinuousRepOn H (dExt V y) := isContinuousRepOn_dualExtension hV hy
  have hUs : IsCongruentOneModP H (dExt V y) := dualExtension_congr_one_mod_prime hVs hys hc
  choose u yc hu1 hu2 hyc hu3 using fun k => hx E B R hok (ι ⊕ Fin s) H (dExt V y) h (x k) hU (hx1 k)
  obtain ⟨z, hzli, hz⟩ := hk E H hV.op hc
  let b := Module.finBasis ℚ_[p] E
  let w : Fin (Module.finrank ℚ_[p] E) × Fin (H.index + 2) → Γ p → Unit → E := fun m => b m.1 • z m.2
  have hw : LinearIndependent ℚ_[p] w := linearIndependent_smul b.linearIndependent hzli
  have hwz : ∀ m, IsContinuousCocycleOn H (twistAux₂ (cyclotomicCharacterCoeffField E) fun _ => (1 : Matrix Unit Unit E)) (w m) :=
    fun m => CocycleSubspace.isContinuousCocycleOn_smul (hz m.2) _
  have hF : ∀ k, IsContinuousCocycleOn H (dExt V y) (fam V y H (cocycleInCoordinate (s := s) w) (scaledBasisVector₂ (ι := ι) b) yc k) := by
    rintro (a | m | k)
    · exact cocycleInCoordinate_z (hwz a.1) a.2
    · exact FixedFieldIndependent.isContinuousCocycleOn_coboundary hU _
    · exact hyc k
  have hli := ind R hok hNP h (cocycleInCoordinate (s := s) w) (linearIndependent_cocycleInCoordinate hw) (scaledBasisVector₂ (ι := ι) b) (linearIndependent_scaledBasisVector b.linearIndependent)
    u yc x hu1 hu2 hu3 hx2
  have hcard := he E (ι ⊕ Fin s) H (dExt V y) hU hUs _ _ hF hli
  have hdi := dInv_le hind
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
  nlinarith [Nat.mul_le_mul_left (Module.finrank ℚ_[p] E) hdi]

end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace CoboundaryRankCount
open PadicHodge
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)}
  {V : Γ p → Matrix ι ι E}

theorem cocycleDiesInBdRPlus_zero (σ : Sg E) : CocycleDiesInBdRPlus H V σ 0 :=
  ⟨⊤, 0, by rw [Subgroup.coe_top]; exact isOpen_univ, fun g _ _ => by funext i; simp [Matrix.mulVec, dotProduct]⟩

theorem dies_add_cochain {σ : Sg E} {y1 y2 : Γ p → ι → E} (h1 : CocycleDiesInBdRPlus H V σ y1) (h2 : CocycleDiesInBdRPlus H V σ y2) :
    CocycleDiesInBdRPlus H V σ (y1 + y2) := by
  obtain ⟨U1, Z1, o1, e1⟩ := h1
  obtain ⟨U2, Z2, o2, e2⟩ := h2
  refine ⟨U1 ⊓ U2, Z1 + Z2, by rw [Subgroup.coe_inf]; exact o1.inter o2, fun g hg hU => ?_⟩
  have hs : (fun i => σDp g ((Z1 + Z2) i)) = (fun i => σDp g (Z1 i)) + fun i => σDp g (Z2 i) := by
    funext i; simp [map_add]
  have hl : (fun i => G.fD p (σ ((y1 + y2) g i))) =
      (fun i => G.fD p (σ (y1 g i))) + fun i => G.fD p (σ (y2 g i)) := by
    funext i; simp [map_add]
  rw [hs, hl, Matrix.mulVec_add, e1 g hg (Subgroup.mem_inf.1 hU).1, e2 g hg (Subgroup.mem_inf.1 hU).2]
  abel

theorem dies_smul_cochain [FiniteDimensional ℚ_[p] E] {σ : Sg E} {y : Γ p → ι → E} (h : CocycleDiesInBdRPlus H V σ y) (c : E) :
    CocycleDiesInBdRPlus H V σ (c • y) := by
  obtain ⟨U, Z, o, e⟩ := h
  refine ⟨U ⊓ conjugatesFixer E, fun i => G.fD p (σ c) * Z i,
    by rw [Subgroup.coe_inf]; exact o.inter (DeRhamTensorComponents.isOpen_fixingSubgroup_embeddings E), fun g hg hU => ?_⟩
  have hf : g (σ c) = σ c := (Subgroup.mem_inf.1 hU).2 σ c
  have hs : (fun i => σDp g (G.fD p (σ c) * Z i)) = G.fD p (σ c) • fun i => σDp g (Z i) := by
    funext i; rw [map_mul, G.galois_algClosureToBdRPlus, hf]; rfl
  have hl : (fun i => G.fD p (σ ((c • y) g i))) = G.fD p (σ c) • fun i => G.fD p (σ (y g i)) := by
    funext i; simp [map_mul]
  rw [hs, hl, Matrix.mulVec_smul, e g hg (Subgroup.mem_inf.1 hU).1, smul_sub]
  rfl

theorem span_good [FiniteDimensional ℚ_[p] E] {κ : Type} (y : κ → Γ p → ι → E) (hz : ∀ l, IsContinuousCocycleOn H V (y l))
    (hd : ∀ l σ, CocycleDiesInBdRPlus H V σ (y l)) {x : Γ p → ι → E} (hx : x ∈ Submodule.span E (Set.range y)) :
    IsContinuousCocycleOn H V x ∧ ∀ σ, CocycleDiesInBdRPlus H V σ x := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨l, rfl⟩ := h; exact ⟨hz l, hd l⟩
  | zero => exact ⟨CocycleSubspace.isContinuousCocycleOn_zero, fun σ => cocycleDiesInBdRPlus_zero σ⟩
  | add x y _ _ a b => exact ⟨CocycleSubspace.isContinuousCocycleOn_add a.1 b.1, fun σ => dies_add_cochain (a.2 σ) (b.2 σ)⟩
  | smul c x _ a => exact ⟨CocycleSubspace.isContinuousCocycleOn_smul a.1 c, fun σ => dies_smul_cochain (a.2 σ) c⟩

theorem ker_cob : LinearMap.ker (CocycleSubspace.cobd H V) = rInv H V := by
  ext v
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    show ∀ g ∈ H, V g *ᵥ v = v
    intro g hg
    have := congrFun h g
    simp only [CocycleSubspace.cobd, LinearMap.coe_mk, AddHom.coe_mk, if_pos hg, Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  · intro h
    have h' : ∀ g ∈ H, V g *ᵥ v = v := h
    funext g
    by_cases hg : g ∈ H
    · simp [CocycleSubspace.cobd, hg, h' g hg]
    · simp [CocycleSubspace.cobd, hg]

theorem rank_cob : Module.finrank E (LinearMap.range (CocycleSubspace.cobd H V)) + Module.finrank E (rInv H V) =
    Fintype.card ι := by
  rw [← ker_cob, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

theorem count_ge [FiniteDimensional ℚ_[p] E] (w : Sg E → ι → ℤ) (c : ℕ)
    (h : ∀ σ, c ≤ Nat.card {i // 0 ≤ w σ i}) :
    Module.finrank ℚ_[p] E * c ≤ Nat.card {z : Sg E × ι // 0 ≤ w z.1 z.2} := by
  have e : {z : Sg E × ι // 0 ≤ w z.1 z.2} ≃ Σ σ, {i // 0 ≤ w σ i} :=
    Equiv.subtypeProdEquivSigmaSubtype (fun σ i => 0 ≤ w σ i)
  rw [Nat.card_congr e, Nat.card_sigma, ← DeRhamTensorComponents.card_embeddings_eq_finrank, Nat.card_eq_fintype_card]
  calc Fintype.card (Sg E) * c = ∑ _σ : Sg E, c := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun σ _ => h σ

end
end CoboundaryRankCount
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
open PadicHodge

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem gBnd_of_gCore_of_gPer (p : ℕ) [Fact p.Prime] (hc : GeneralCocycleCount p) (hp : GeneralPeriodExistence p) : GeneralCocycleBound₂ p := by
  intro E B _ _ R hR ι _ _ H V w c κ _ y hV hs hχ hN hE hcnt hz hd hli
  have := hR.fd
  let S := Submodule.span E (Set.range y)
  let B1 := LinearMap.range (CocycleSubspace.cobd H V)
  have : FiniteDimensional E S := FiniteDimensional.span_of_finite E (Set.finite_range y)
  have : FiniteDimensional E B1 := LinearMap.finiteDimensional_range _
  obtain ⟨s, z, hzS, hzi, hle⟩ := BasisModCoboundaries.bmod S B1
  have hzg := fun l => CoboundaryRankCount.span_good y hz hd (hzS l)
  choose n hn using fun l => BoundedScaling.scale hs (hzg l).1
  let z' : Fin s → Γ p → ι → E := fun l => ((p : E) ^ n l) • z l
  have hz'S : ∀ l, z' l ∈ S := fun l => S.smul_mem _ (hzS l)
  have hz'g := fun l => CoboundaryRankCount.span_good y hz hd (hz'S l)
  have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hind : ∀ (a : Fin s → E) (v : ι → E), (∀ g ∈ H, ∑ l, a l • z' l g = V g *ᵥ v - v) → a = 0 := by
    intro a v h
    have hmem : ∑ l, (a l * (p : E) ^ n l) • z l ∈ B1 := by
      refine ⟨v, ?_⟩
      funext g
      by_cases hg : g ∈ H
      · simp only [CocycleSubspace.cobd, LinearMap.coe_mk, AddHom.coe_mk, if_pos hg]
        rw [← h g hg]
        simp [z', Finset.sum_apply, mul_smul]
      · simp only [CocycleSubspace.cobd, LinearMap.coe_mk, AddHom.coe_mk, if_neg hg]
        rw [Finset.sum_apply]
        exact (Finset.sum_eq_zero fun l _ => by rw [Pi.smul_apply, (hzg l).1.1 g hg, smul_zero]).symm
    funext l
    have := congrFun (hzi (fun l => a l * (p : E) ^ n l) hmem) l
    simp only [Pi.zero_apply] at this ⊢
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hp0)
  have hbd : ∀ l, ∀ g ∈ H, ∀ i, ‖(z' l g i : Qp p)‖ ≤ ‖(p : Qp p)‖ := fun l g hg i => hn l g hg i
  obtain ⟨h, hF⟩ := hp E ι H V s z' w hV (fun l => (hz'g l).1) hE (fun l σ => (hz'g l).2 σ)
  have core := hc E B R hR ι H V s h _ z' hV hs hχ (fun l => (hz'g l).1) hbd hind hN hF
  have hcount := CoboundaryRankCount.count_ge w c hcnt
  have hrk := CoboundaryRankCount.rank_cob (H := H) (V := V)
  have hκ : Module.finrank E S = Fintype.card κ := finrank_span_eq_card hli
  have epos : 0 < Module.finrank ℚ_[p] E := Module.finrank_pos
  have h1 : Module.finrank ℚ_[p] E * (s + H.index * c) ≤
      Module.finrank ℚ_[p] E * (Fintype.card ι * H.index + Module.finrank E (rInv H V)) := by
    calc Module.finrank ℚ_[p] E * (s + H.index * c)
        = Module.finrank ℚ_[p] E * s + H.index * (Module.finrank ℚ_[p] E * c) := by ring
      _ ≤ Module.finrank ℚ_[p] E * s + H.index * Nat.card {z : Sg E × ι // 0 ≤ w z.1 z.2} := by gcongr
      _ ≤ _ := core
  have h2 := Nat.le_of_mul_le_mul_left h1 epos
  rw [Nat.mul_add, mul_one]
  have h3 : Fintype.card κ ≤ Module.finrank E B1 + s := hκ ▸ hle
  have h4 : Fintype.card ι * H.index = H.index * Fintype.card ι := mul_comm _ _
  linarith

end PhiModuleTheory.X
end
