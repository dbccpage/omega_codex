import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.LowerBound
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.AverageBounds
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
section

open scoped Classical
open Ideal

namespace PhiModuleTheory.X.PositiveSlopeEigenvectors
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z PhiModuleTheory.X.PeriodCoefficientExtension PhiModuleTheory.X.PeriodAlgebraElements PhiModuleTheory.X.PeriodEigenFundamentalSequence
noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algB

theorem key_R {R : Type} [CommRing R] (f : R → R) (inj : Function.Injective f) (surj : Function.Surjective f)
    (P : R) {k : ℕ} (hk : 0 < k) (hf : ∀ x, f (P ^ k * x) = P ^ k * f x) (m : ℕ) :
    ∀ b, f b = P ^ k * b → P ^ m ∣ b := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro b h
    obtain ⟨c, rfl⟩ := surj b
    have e : f c = P ^ k * c := inj (by rw [h, hf])
    rw [e]
    have h2 : P ^ (m + 1) ∣ P ^ k * P ^ m := by
      rw [← pow_add]
      exact pow_dvd_pow _ (by omega)
    exact h2.trans (mul_dvd_mul_left _ (ih c e))
theorem ainf_eq_zero_of_frobenius_iterate_eq_pow_mul {n k : ℕ} (hk : 0 < k) {b : Ainf p} (h : φA^[n] b = (p : Ainf p) ^ k * b) : b = 0 := by
  have hi : ∀ (j : ℕ) (x : Ainf p), φA^[j] ((p : Ainf p) ^ k * x) = (p : Ainf p) ^ k * φA^[j] x := by
    intro j x
    induction j generalizing x with
    | zero => rfl
    | succ j ih' => simp [Function.iterate_succ_apply', ih']
  have key := key_R (φA (p := p))^[n] (BreuilKisin.PowerSeriesFiltrations.φ_inj.iterate n) (Function.Surjective.iterate BreuilKisin.PowerSeriesFiltrations.φ_surj n)
    (p : Ainf p) hk (hi n)
  have := (ai (p := p)).complete
  exact haus_eq (J0 p) fun m => by
    obtain ⟨c, hc⟩ := key m b h
    rw [hc]
    exact mul_mem_right _ _ (pow_mem_pow (mem_sup_left (mem_span_singleton_self _)) m)
section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem mπ_f (a : Ainf p) : (mπ p A).f a = piA p a := by
  rw [mπ, dif_pos (ai (p := p)).pi]
theorem prime_dvd_piA_of_mem_J0 {x : Ainf p} (hx : x ∈ J0 p) : (p : Ainf p) ∣ piA p x := by
  have h : J0 p ≤ (span {(p : Ainf p)}).comap (piA p).toRingHom := sup_le
    (by
      rw [span_le]
      rintro _ rfl
      exact mem_span_singleton.2 (by simp))
    (fun a ha => by
      have h1 : a ∈ span {xi p} := (ai (p := p)).ker ▸ ha
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 h1
      exact mem_span_singleton.2 (by simp [ainfProj_xi fl1]))
  exact mem_span_singleton.1 (h hx)
theorem exists_projection_eq_algebraMap_of_mem {y : RP p A} (hy : y ∈ M0 p A) : ∃ r : AinfWithCoefficients p A, (mπ p A).P y = algebraMap _ _ r := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨x, hx, e⟩ := hy
    obtain ⟨c, hc⟩ := prime_dvd_piA_of_mem_J0 hx
    refine ⟨iR p A c, ?_⟩
    have h1 := congrArg (mπ p A).P e
    rw [map_mul, map_natCast, Mor.P_alg, Mor.morphism_map_ainf, mπ_f, hc, map_mul, map_natCast, map_mul, map_natCast] at h1
    exact (isUnit_p_completedAinfInvP (p := p) (A := A)).mul_left_cancel h1
  | algebraMap r => exact ⟨_, Mor.P_alg _ r⟩
  | add x y _ _ a b =>
    obtain ⟨r, hr⟩ := a
    obtain ⟨s, hs⟩ := b
    exact ⟨r + s, by rw [map_add, hr, hs, map_add]⟩
  | mul x y _ _ a b =>
    obtain ⟨r, hr⟩ := a
    obtain ⟨s, hs⟩ := b
    exact ⟨r * s, by rw [map_mul, hr, hs, map_mul]⟩
theorem exists_projection_eq_aM (z : AmaxWithCoefficients p A) : ∃ r, (mπ p A).M z = aM p A r := by
  obtain ⟨r, w, e⟩ := M_dec' (mπ p A).M.toAddMonoidHom 0 (fun z => by simp) (fun y => by
    obtain ⟨r, hr⟩ := exists_projection_eq_algebraMap_of_mem y.2
    refine ⟨r, 0, ?_⟩
    rw [zero_mul, add_zero]
    exact (compMap_of _ _ _ _ y).trans (congrArg (m0 p A) (Subtype.ext hr))) z
  exact ⟨r, by simpa using e⟩
theorem exists_prime_pow_mul_projection_eq (x : BmaxPlusWithCoefficients p A) : ∃ (c : ℕ) (r : AinfWithCoefficients p A), (p : BmaxPlusWithCoefficients p A) ^ c * (mπ p A).B x = rB p A r := by
  obtain ⟨n, z, e⟩ := exists_p_pow_mul_eq_mB x
  obtain ⟨r, hr⟩ := exists_projection_eq_aM z
  refine ⟨n, r, ?_⟩
  have := congrArg (mπ p A).B e
  rw [map_mul, map_pow, map_natCast, Mor.B_alg, hr] at this
  exact this
theorem φ_π (x : BmaxPlusWithCoefficients p A) : (mφ p A).B ((mπ p A).B x) = (mπ p A).B ((mφ p A).B x) :=
  (Mor.sq (mπ p A) (mφ p A) (mφ p A) (mπ p A) (fun a => by rw [mπ_x, mπ_x])
    (fun a => by rw [mπ_f]; exact (PadicHodge.O.ainfProj_frobenius a).symm.trans (mπ_f _).symm)).2.2.1 x
theorem r_zero (hA : Coef p A) {n k : ℕ} (hk : 0 < k) {r : AinfWithCoefficients p A}
    (h : (mφ p A).R^[n] r = (p : AinfWithCoefficients p A) ^ k * r) : r = 0 := by
  obtain ⟨I, e', c, hc⟩ := (coord A hA).ex
  have h1 : ∀ (j : ℕ) (s : AinfWithCoefficients p A) i, c ((mφ p A).R^[j] s) i = φA^[j] (c s i) := by
    intro j s i
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc.mor _ rfl, ih]; rfl
  refine hc.inj (funext fun i => ?_)
  rw [map_zero]
  refine ainf_eq_zero_of_frobenius_iterate_eq_pow_mul (n := n) hk ?_
  rw [← h1, h]
  have := hc.lin ((p : Ainf p) ^ k) r i
  simpa using this
theorem pi_eig (hA : Coef p A) {v : A} {e k : ℕ} (hk : 0 < k) (hv : v ^ e = (p : A)) {x : BmaxPlusWithCoefficients p A}
    (h : (mφ p A).B x = rB p A (aR p A v) ^ k * x) : (mπ p A).B x = 0 := by
  set w := rB p A (aR p A v) with hw
  have wφ : (mφ p A).B w = w := by rw [hw, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl
  have wπ : (mπ p A).B w = w := by rw [hw, Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mπ_x]
  have we : w ^ e = (p : BmaxPlusWithCoefficients p A) := by
    rw [hw, ← map_pow, ← map_pow, hv, map_natCast, map_natCast]
  set y := (mπ p A).B x with hy
  have y1 : (mφ p A).B y = w ^ k * y := by rw [hy, φ_π, h, map_mul, map_pow, wπ]
  have y2 : ∀ j : ℕ, (mφ p A).B^[j] y = (w ^ k) ^ j * y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_pow, wφ, y1]; ring
  obtain ⟨c, r, hr⟩ := exists_prime_pow_mul_projection_eq (A := A) x
  have h2 : ∀ (j : ℕ) (s : AinfWithCoefficients p A), (mφ p A).B^[j] (rB p A s) = rB p A ((mφ p A).R^[j] s) := by
    intro j s
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Mor.morphism_map_toBmax]
  have h3 : ∀ (j : ℕ) (s : BmaxPlusWithCoefficients p A) (c : ℕ), (mφ p A).B^[j] ((p : BmaxPlusWithCoefficients p A) ^ c * s) =
      (p : BmaxPlusWithCoefficients p A) ^ c * (mφ p A).B^[j] s := by
    intro j s c
    induction j with
    | zero => rfl
    | succ j ih => simp [Function.iterate_succ_apply', ih]
  have h4 : (mφ p A).R^[e] r = (p : AinfWithCoefficients p A) ^ k * r := completedAinf_to_bmaxPlus_injective hA (by
    rw [← h2, ← hr, h3, y2, map_mul, map_pow, map_natCast, ← hr, ← pow_mul, mul_comm k e, pow_mul, we]
    ring)
  have := r_zero hA hk h4
  rw [this, map_zero] at hr
  exact ((isUnit_prime_periodRing A).pow c).mul_left_cancel (by rw [hr, mul_zero])
end
end
end PhiModuleTheory.X.PositiveSlopeEigenvectors
end
section

open scoped Classical

namespace PhiModuleTheory.X.PeriodFrobeniusInvariants
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z PhiModuleTheory.X.PeriodCoefficientExtension PhiModuleTheory.X.PeriodAlgebraElements PhiModuleTheory.X.PeriodEigenFundamentalSequence
noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algB

section
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
theorem inv_of (H : Subgroup (Γ p)) (j : ℕ) (x : BmaxPlusWithCoefficients p (OE E)) (hH : IsOpen (H : Set (Γ p)))
    (h : ∀ g ∈ H, (mσ _ g).B x = cyclotomicCharacterCoeffField E g ^ j • x) :
    ∃ y, x = tB p _ ^ j * y ∧ (mπ p _).B y = y := by
  obtain ⟨K, fd, hK⟩ := (trans p).fixed H hH
  have hI := BreuilKisin.iv' p (OE E) K ⟨inferInstance, inferInstance⟩ fd
  obtain ⟨b, hb, e⟩ := hI.B j x fun g hg => by
    rw [hK] at hg
    rw [BreuilKisin.gB, h g hg, periodRing_smul_eq_algebraMap_mul, map_pow]
    exact congrArg (· ^ j * x) (alg_z E (chi g))
  exact ⟨b, e, (hI.fix b hb).1⟩

abbrev oB (E : PadicCoeffField p) : BmaxPlusWithCoefficients p ℤ_[p] →+* BmaxPlusWithCoefficients p (OE E) := (mx (Algebra.ofId ℤ_[p] (OE E))).B
omit [FiniteDimensional ℚ_[p] E] in
theorem galois_comm_oB (g : Γ p) (y) : (mσ _ g).B (oB E y) = oB E ((mσ _ g).B y) :=
  (Mor.sq (mx (Algebra.ofId ℤ_[p] (OE E))) (mσ _ g) (mσ _ g) (mx (Algebra.ofId ℤ_[p] (OE E)))
    (fun _ => rfl) (fun _ => rfl)).2.2.1 y
omit [FiniteDimensional ℚ_[p] E] in
theorem frobenius_comm_oB (y) : (mφ p _).B (oB E y) = oB E ((mφ p _).B y) :=
  (Mor.sq (mx (Algebra.ofId ℤ_[p] (OE E))) (mφ p _) (mφ p _) (mx (Algebra.ofId ℤ_[p] (OE E)))
    (fun _ => rfl) (fun _ => rfl)).2.2.1 y
theorem no_k (H : Subgroup (Γ p)) (b b' : BmaxPlusWithCoefficients p (OE E)) (hH : IsOpen (H : Set (Γ p)))
    (h : ∀ g ∈ H, (mσ _ g).B b = b) (h' : ∀ g ∈ H, (mσ _ g).B b' + b * kummerLogElement _ g = b') : b = 0 := by
  let e := Module.finBasis ℤ_[p] (OE E)
  have hF := ((BreuilKisin.fn p) (OE E) ⟨inferInstance, inferInstance⟩).2 _ e
  let F : (Fin (Module.finrank ℤ_[p] (OE E)) → BmaxPlusWithCoefficients p ℤ_[p]) → BmaxPlusWithCoefficients p (OE E) :=
    fun b => ∑ i, BreuilKisin.aB _ (e i) * oB E (b i)
  have hB : Function.Bijective F := hF.B
  have Fσ : ∀ g β, (mσ _ g).B (F β) = F fun i => (mσ _ g).B (β i) := fun g β => by
    simp only [F, map_sum, map_mul, galois_comm_oB, BreuilKisin.aB, RingHom.comp_apply, σ_a]
  have Fc : ∀ β c, F β * oB E c = F fun i => β i * c := fun β c => by
    simp only [F, Finset.sum_mul, map_mul, mul_assoc]
  have Fa : ∀ β β', F β + F β' = F fun i => β i + β' i := fun β β' => by
    simp only [F, map_add, mul_add, Finset.sum_add_distrib]
  obtain ⟨β, rfl⟩ := hB.2 b
  obtain ⟨β', rfl⟩ := hB.2 b'
  have k1 : ∀ g ∈ H, ∀ i, (mσ _ g).B (β i) = β i := fun g hg i =>
    congrFun (hB.1 ((Fσ g β).symm.trans (h g hg))) i
  have k2 : ∀ g ∈ H, ∀ i, (mσ _ g).B (β' i) + β i * cK g = β' i := fun g hg i => by
    have := h' g hg
    rw [kummerLogElement_eq_baseChange, Fσ] at this
    exact congrFun (hB.1 ((Fa _ _).symm.trans ((congrArg _ (Fc _ _).symm).trans this))) i
  have z : β = 0 := funext fun i => bT_injective coef_padicInt₂ (by
    rw [Pi.zero_apply, map_zero]
    exact eq_zero_of_invariant_of_add_mul_cK_eq_via_kummer hH (b := bT p _ (β i)) (b' := bT p _ (β' i))
      (fun g hg => by rw [σT_b, k1 g hg i])
      (fun g hg => by rw [σT_b, ← map_mul, ← map_add, k2 g hg i]))
  subst z
  simp [F]
end
end
end PhiModuleTheory.X.PeriodFrobeniusInvariants
end
section

open scoped Classical

namespace PhiModuleTheory.X
namespace SlopeZeroEigenvectors
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z PeriodCoefficientExtension PeriodAlgebraElements PeriodEigenFundamentalSequence PositiveSlopeEigenvectors PeriodFrobeniusInvariants
noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algB

theorem exists_eq_algebraMap_of_prime_pow_mul_eq {E : PadicCoeffField p} {x : BmaxPlusWithCoefficients p (OE E)} {c : ℕ} {a : OE E}
    (hc : (p : BmaxPlusWithCoefficients p (OE E)) ^ c * x = rB p _ (aR p _ a)) : ∃ a' : E, x = algebraMap E _ a' := by
  obtain ⟨u, hu⟩ : IsUnit ((p : E) ^ c) :=
    (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).pow c
  refine ⟨u⁻¹.val * toE E a, ?_⟩
  have hv : algebraMap E (BmaxPlusWithCoefficients p (OE E)) u.val * algebraMap E _ u⁻¹.val = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hp : algebraMap E (BmaxPlusWithCoefficients p (OE E)) u.val = (p : BmaxPlusWithCoefficients p (OE E)) ^ c := by
    rw [hu, map_pow, map_natCast]
  rw [map_mul, alg_a]
  linear_combination (algebraMap E (BmaxPlusWithCoefficients p (OE E)) u⁻¹.val) * hc - x * hv +
    x * (algebraMap E (BmaxPlusWithCoefficients p (OE E)) u⁻¹.val) * hp

theorem periodData_ok_of_isRoot {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {e : ℕ} {ϖ : OE E} (h1 : PhiModuleTheory.I.FSd p) (h2 : UnramifiedRepOverBmax p)
    (hr : PhiModuleTheory.I.IsRootOfPrimeExtension p E e ϖ) : (coeffPeriodData E e ϖ).Ok := by
  obtain ⟨e0, hw, -, hf⟩ := id hr
  have hw' : (toE E ϖ) ^ e = (p : E) := by rw [← map_pow, hw, map_natCast]
  refine
    { fd := inferInstance
      e_pos := e0
      rank := hf
      pw := hw'
      s_one := fun x => σB_one x
      s_mul := fun g h x => σB_mul g h x
      φ_s := fun g x => (Mor.sq (mσ _ g) (mφ p _) (mφ p _) (mσ _ g) (fun _ => rfl)
        (fun a => (σA_φA g a).symm)).2.2.1 x
      inj := periodToDeRhamTensor_injective
      ι_s := fun g hg x => iE_galois_eq_sigD hg x
      t_s := fun g => ?_
      t_φ := ?_
      t_ι := associated_iE_tB_xB
      c_mul := fun g h => ?_
      c_φ := fun g => ?_
      ell_s := (ex_l (E := E)).choose_spec.1
      ell_t := (ex_l (E := E)).choose_spec.2
      eig0 := fun x hx => ?_
      fs := fs_of h1 hr
      π_inv := fun H j x hH h => inv_of H j x hH h
      π_eig := fun k x hk hx => pi_eig (integers_isCoefficientRing E) (v := ϖ) (e := e) hk hw (eig_iff.1 hx)
      noKummer := fun H b b' hH h h' => no_k H b b' hH h h'
      unr := fun ι _ _ H W hR hU => h2 E (algebraMap E _) (fun a => alg_a a) ι H W hR hU }
  · change (mσ _ g).B (tB p _) = cyclotomicCharacterCoeffField E g • tB p _
    rw [periodRing_smul_eq_algebraMap_mul, PadicHodge.W.σ_t]
    exact congrArg (· * tB p _) (alg_z E (chi g)).symm
  · change (mφ p _).B (tB p _) = (toE E ϖ ^ e) • tB p _
    rw [hw', periodRing_smul_eq_algebraMap_mul, map_natCast, t_phi]
  · change kummerLogElement _ (g * h) = kummerLogElement _ g + (mσ _ g).B (kummerLogElement _ h)
    rw [kummerLogElement_eq_baseChange, kummerLogElement_eq_baseChange, kummerLogElement_eq_baseChange, logKummerCocycle_bmax_mul, map_add, galois_comm_oB]
  · change (mφ p _).B (kummerLogElement _ g) = (toE E ϖ ^ e) • kummerLogElement _ g
    rw [hw', periodRing_smul_eq_algebraMap_mul, map_natCast, kummerLogElement_eq_baseChange, frobenius_comm_oB, frobenius_cK_eq_p_mul, map_mul, map_natCast]
  · obtain ⟨a, c, hc⟩ := (fs _ (integers_isCoefficientRing E)).fs2 0 x (by rw [pow_zero, one_mul]; exact hx) (by simp)
    rw [pow_zero, one_mul] at hc
    exact exists_eq_algebraMap_of_prime_pow_mul_eq hc
end
end SlopeZeroEigenvectors

open PadicHodge PadicHodge.G PeriodCoefficientExtension PeriodAlgebraElements PeriodEigenFundamentalSequence SlopeZeroEigenvectors in
attribute [local instance] algB in
theorem perEx_of (p : ℕ) [Fact p.Prime] (h1 : PhiModuleTheory.I.FSd p) (h2 : UnramifiedRepOverBmax p) : PerEx p := by
  intro E e ϖ hr
  have : FiniteDimensional ℚ_[p] E := Module.finite_of_finrank_pos (by rw [hr.2.2.2]; exact hr.1)
  exact ⟨algB E, coeffPeriodData E e ϖ, psE E, periodData_ok_of_isRoot h1 h2 hr, rfl, rfl, fun a => alg_a a, fun _ _ => rfl, fun _ => rfl,
    fun _ => rfl, fun x => iE_eq_psE_iota x, fun g hg y => deRhamSplitting_galois hg y⟩
end PhiModuleTheory.X
end
section

open scoped Matrix Topology
open PadicHodge Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section

namespace PeriodPartialSums

section
variable {K R : Type} [CommRing K] [CommRing R] (f : K →+* R) (t : R)

def psum (κ : ℕ) (a : K⟦X⟧) : R := ∑ k ∈ Finset.range κ, f (coeff k a) * t ^ k

theorem psum_succ (κ : ℕ) (a : K⟦X⟧) : psum f t (κ + 1) a = psum f t κ a + f (coeff κ a) * t ^ κ :=
  Finset.sum_range_succ _ _

theorem psum_add (κ : ℕ) (a b : K⟦X⟧) : psum f t κ (a + b) = psum f t κ a + psum f t κ b := by
  simp only [psum, map_add, add_mul, Finset.sum_add_distrib]

theorem psum_eval (κ : ℕ) (a : K⟦X⟧) : psum f t κ a = (trunc κ a).eval₂ f t := by
  induction κ with
  | zero => simp [psum, trunc_zero']
  | succ κ ih =>
    rw [psum_succ, ih, trunc_succ, Polynomial.eval₂_add, Polynomial.eval₂_monomial]

theorem psum_mul (κ : ℕ) (a b : K⟦X⟧) : t ^ κ ∣ psum f t κ a * psum f t κ b - psum f t κ (a * b) := by
  have h : (Polynomial.X : Polynomial K) ^ κ ∣ trunc κ a * trunc κ b - trunc κ (a * b) := by
    refine Polynomial.X_pow_dvd_iff.2 fun d hd => ?_
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, coeff_trunc, if_pos hd, coeff_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [coeff_trunc, coeff_trunc, if_pos (by omega), if_pos (by omega)]
  obtain ⟨q, hq⟩ := h
  refine ⟨q.eval₂ f t, ?_⟩
  have := congrArg (Polynomial.eval₂ f t) hq
  simpa [psum_eval, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow] using this

theorem psum_one {κ : ℕ} (h : 0 < κ) : psum f t κ (1 : K⟦X⟧) = 1 := by
  obtain ⟨κ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [psum, Finset.sum_range_succ']
  simp [coeff_one]

theorem expansion_add₂ {y y' : R} {a b : K⟦X⟧} (h : HasAdicExpansion t f y a) (h' : HasAdicExpansion t f y' b) :
    HasAdicExpansion t f (y + y') (a + b) := fun κ => by
  have := dvd_add (h κ) (h' κ)
  have e := psum_add f t κ a b
  simp only [psum] at e
  rw [e]
  convert this using 1
  ring

theorem expansion_mul₂ {y y' : R} {a b : K⟦X⟧} (h : HasAdicExpansion t f y a) (h' : HasAdicExpansion t f y' b) :
    HasAdicExpansion t f (y * y') (a * b) := fun κ => by
  obtain ⟨c, hc⟩ := h κ
  obtain ⟨d, hd⟩ := h' κ
  obtain ⟨e, he⟩ := psum_mul f t κ a b
  simp only [psum] at he
  set P := ∑ k ∈ Finset.range κ, f (coeff k a) * t ^ k
  set Q := ∑ k ∈ Finset.range κ, f (coeff k b) * t ^ k
  set S := ∑ k ∈ Finset.range κ, f (coeff k (a * b)) * t ^ k
  refine ⟨c * Q + P * d + t ^ κ * c * d + e, ?_⟩
  have e1 : y = P + t ^ κ * c := by linear_combination hc
  have e2 : y' = Q + t ^ κ * d := by linear_combination hd
  rw [e1, e2]
  linear_combination he

theorem expansion_one₂ : HasAdicExpansion t f 1 (1 : K⟦X⟧) := fun κ => by
  rcases Nat.eq_zero_or_pos κ with rfl | h
  · simp
  · have := psum_one f t h
    simp only [psum] at this
    rw [this, sub_self]; exact dvd_zero _

theorem expansion_zero₂ : HasAdicExpansion t f 0 (0 : K⟦X⟧) := fun κ => by simp

theorem X_dvd_of {y : R} {a : K⟦X⟧} {κ : ℕ} (ht : ∀ x, t ∣ f x → x = 0) (hn : ∀ y, t * y = 0 → y = 0)
    (h : HasAdicExpansion t f y a) (hy : t ^ κ ∣ y) : X ^ κ ∣ a := by
  refine X_pow_dvd_iff.2 fun m => ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have e0 : psum f t m a = 0 := Finset.sum_eq_zero fun k hk => by
      rw [ih k (Finset.mem_range.1 hk) (by have := Finset.mem_range.1 hk; omega)]; simp
    have h1 := h (m + 1)
    have e1 := psum_succ f t m a
    simp only [psum] at e1 e0
    rw [e1, e0, zero_add] at h1
    have h2 : t ^ (m + 1) ∣ f (coeff m a) * t ^ m :=
      (dvd_sub_right ((pow_dvd_pow t (by omega)).trans hy)).1 h1
    obtain ⟨c, hc⟩ := h2
    have h3 : ∀ (j : ℕ) (z : R), t ^ j * z = 0 → z = 0 := fun j => by
      induction j with
      | zero => simp
      | succ j ih => intro z hz; exact ih z (hn _ (by rw [← hz]; ring))
    refine ht _ ⟨c, ?_⟩
    have := h3 m (f (coeff m a) - t * c) (by linear_combination hc)
    linear_combination this

theorem expansion_map_rescale {y : R} {a : K⟦X⟧} (σ : R →+* R) (s : K →+* K) (u : K)
    (hf : ∀ x, σ (f x) = f (s x)) (ht : σ t = f u * t) (h : HasAdicExpansion t f y a) :
    HasAdicExpansion t f (σ y) (rescale u (PowerSeries.map s a)) := fun κ => by
  obtain ⟨c, hc⟩ := h κ
  have := congrArg σ hc
  simp only [map_sub, map_sum, map_mul, map_pow, hf, ht] at this
  refine ⟨f u ^ κ * σ c, ?_⟩
  have e : ∑ k ∈ Finset.range κ, f (coeff k (rescale u (PowerSeries.map s a))) * t ^ k =
      ∑ k ∈ Finset.range κ, f (s (coeff k a)) * (f u * t) ^ k := Finset.sum_congr rfl fun k _ => by
    simp only [coeff_rescale, coeff_map, map_mul, map_pow, mul_pow]; ring
  rw [e, this]; ring

variable [IsAdicComplete (Ideal.span {t}) R]

theorem eq_of_expansion {y y' : R} {a : K⟦X⟧} (h : HasAdicExpansion t f y a) (h' : HasAdicExpansion t f y' a) : y = y' := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (inferInstance : IsHausdorff (Ideal.span {t}) R) _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have := dvd_sub (h n) (h' n)
  simpa using this

theorem exists_expansion₂ (a : K⟦X⟧) : ∃ y, HasAdicExpansion t f y a := by
  have hd : ∀ {m n : ℕ}, m ≤ n → t ^ m ∣ psum f t m a - psum f t n a := fun {m n} h => by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have := dvd_sub ih (Dvd.dvd.mul_left (pow_dvd_pow t h) (f (coeff n a)))
      rw [psum_succ]
      convert this using 1
      ring
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (Ideal.span {t}) R)
    (f := fun n => psum f t n a) fun {m n} h => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hd h
  refine ⟨L, fun κ => ?_⟩
  have := hL κ
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  have h2 := (dvd_neg (a := t ^ κ)).2 this
  rw [neg_sub] at h2
  exact h2

def evH : K⟦X⟧ →+* R where
  toFun a := (exists_expansion₂ f t a).choose
  map_one' := eq_of_expansion f t (exists_expansion₂ f t 1).choose_spec (expansion_one₂ f t)
  map_zero' := eq_of_expansion f t (exists_expansion₂ f t 0).choose_spec (expansion_zero₂ f t)
  map_add' a b := eq_of_expansion f t (exists_expansion₂ f t (a + b)).choose_spec
    (expansion_add₂ f t (exists_expansion₂ f t a).choose_spec (exists_expansion₂ f t b).choose_spec)
  map_mul' a b := eq_of_expansion f t (exists_expansion₂ f t (a * b)).choose_spec
    (expansion_mul₂ f t (exists_expansion₂ f t a).choose_spec (exists_expansion₂ f t b).choose_spec)

theorem hasAdicExpansion_eval (a : K⟦X⟧) : HasAdicExpansion t f (evH f t a) a := (exists_expansion₂ f t a).choose_spec
end

variable {p : ℕ} [Fact p.Prime]

theorem tD_nonZeroDivisors (y : BdRPlus p) (h : W.tD p * y = 0) : y = 0 := by
  have := mul_eq_zero.1 h
  refine this.resolve_left fun h0 => G.xB_ne_zero (p := p) ?_
  have := (W.tBdRPlus_associated_xi (p := p))
  rw [h0] at this
  exact (associated_zero_iff_eq_zero _).1 this.symm

theorem th_t : thD p (W.tD p) = 0 :=
  (G.thetaBdR_eq_zero_iff_xi_dvd _).2 ((W.tBdRPlus_associated_xi (p := p)).symm.dvd)

theorem t_dvd (x : BdRPlus p) : W.tD p ∣ x ↔ thD p x = 0 := by
  rw [G.thetaBdR_eq_zero_iff_xi_dvd]
  exact (W.tBdRPlus_associated_xi (p := p)).dvd_iff_dvd_left

instance isAdicComplete_span_period : IsAdicComplete (Ideal.span {W.tD p}) (BdRPlus p) := by
  rw [Ideal.span_singleton_eq_span_singleton.2 (W.tBdRPlus_associated_xi (p := p))]
  infer_instance

theorem coe_inj (a : Qp p) (h : (a : ℂ_[p]) = 0) : a = 0 := by
  simpa using h

theorem eq_zero_of_periodT_dvd_algebraic (x : Qp p) (h : W.tD p ∣ G.fD p x) : x = 0 := by
  have := (t_dvd _).1 h
  rw [G.thetaBdR_algClosureToBdRPlus] at this
  exact coe_inj _ this

end PeriodPartialSums

open PeriodPartialSums

variable (p : ℕ) [Fact p.Prime]

theorem evP : EvP p := by
  refine ⟨evH (G.fD p) (W.tD p), hasAdicExpansion_eval _ _, fun y f h => eq_of_expansion _ _ h (hasAdicExpansion_eval _ _ f), ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h1 : ∀ κ, X ^ κ ∣ a := fun κ => X_dvd_of _ _ eq_zero_of_periodT_dvd_algebraic tD_nonZeroDivisors (hasAdicExpansion_eval _ _ a) (by rw [ha]; simp)
    ext k
    simpa using X_pow_dvd_iff.1 (h1 (k + 1)) k (by omega)
  · intro g f
    exact eq_of_expansion _ _ (expansion_map_rescale _ _ (σDp g) (g : Qp p →+* Qp p) (epsL g : Qp p) (G.galois_algClosureToBdRPlus g)
      (W.galois_tBdRPlus g) (hasAdicExpansion_eval _ _ f)) (hasAdicExpansion_eval _ _ _)

end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section

namespace PeriodExpansionFixed
open PeriodPartialSums

section
variable {K R : Type} [CommRing K] [CommRing R] (f : K →+* R) (t : R)

theorem expansion_C₂ (a : K) : HasAdicExpansion t f (f a) (C a : K⟦X⟧) := fun κ => by
  rcases Nat.eq_zero_or_pos κ with rfl | h
  · simp
  · obtain ⟨κ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [Finset.sum_range_succ']
    have : ∀ k : ℕ, coeff (k + 1) (C a : K⟦X⟧) = 0 := fun k => by simp
    simp [this]

theorem expansion_X : HasAdicExpansion t f t (X : K⟦X⟧) := fun κ => by
  rcases Nat.lt_or_ge κ 2 with h | h
  · have e : ∑ k ∈ Finset.range κ, f (coeff k (X : K⟦X⟧)) * t ^ k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have := Finset.mem_range.1 hk
        simp [coeff_X, show k ≠ 1 by omega]
    rw [e, sub_zero]
    interval_cases κ <;> simp
  · have e : ∑ k ∈ Finset.range κ, f (coeff k (X : K⟦X⟧)) * t ^ k = t := by
      rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.2 (by omega)) fun k _ hk => by
        simp [coeff_X, hk]]
      simp [coeff_X]
    rw [e, sub_self]; exact dvd_zero _
end

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev cQ : Qp p →+* ℂ_[p] := algebraMap (Qp p) ℂ_[p]

theorem algClosureToComplex_eq_coe (a : Qp p) : cQ a = (a : ℂ_[p]) := (PadicComplex.coe_eq p a).symm

theorem eq_of_cQ_eq {a b : Qp p} (h : cQ a = cQ b) : a = b := (cQ (p := p)).injective h

theorem galois_algClosureToComplex (g : Γ p) (a : Qp p) : σC g (cQ a) = cQ (g a) := by
  rw [algClosureToComplex_eq_coe, algClosureToComplex_eq_coe, σC_coe]

theorem theta_algebraic_eq_algClosureToComplex (a : Qp p) : thD p (G.fD p a) = cQ a := by rw [G.thetaBdR_algClosureToBdRPlus, algClosureToComplex_eq_coe]

theorem t_ne : W.tD p ≠ 0 := fun h => by
  have := tD_nonZeroDivisors (p := p) 1 (by rw [h, zero_mul])
  exact one_ne_zero this

theorem t_cancel {κ : ℕ} {x y : BdRPlus p} (h : W.tD p ^ κ * x = W.tD p ^ κ * y) : x = y :=
  mul_left_cancel₀ (pow_ne_zero _ t_ne) h

section
variable {e : (Qp p)⟦X⟧ →+* BdRPlus p} (he : IsEv p e)
include he

theorem e_C (a : Qp p) : e (C a) = G.fD p a := (he.2.1 _ _ (expansion_C₂ _ _ a)).symm

theorem e_X : e X = W.tD p := (he.2.1 _ _ (expansion_X _ _)).symm

theorem e_th (f : (Qp p)⟦X⟧) : thD p (e f) = cQ (constantCoeff f) := by
  have := he.1 f 1
  simp only [Finset.sum_range_one, pow_zero, pow_one, mul_one, coeff_zero_eq_constantCoeff_apply] at this
  have h := (t_dvd _).1 this
  rw [map_sub, theta_algebraic_eq_algClosureToComplex, sub_eq_zero] at h
  exact h

theorem e_dvd {κ : ℕ} {f : (Qp p)⟦X⟧} (h : W.tD p ^ κ ∣ e f) : X ^ κ ∣ f :=
  X_dvd_of _ _ eq_zero_of_periodT_dvd_algebraic tD_nonZeroDivisors (he.1 f) h

theorem e_dvd' {κ : ℕ} {f : (Qp p)⟦X⟧} (h : X ^ κ ∣ f) : W.tD p ^ κ ∣ e f := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, map_pow, e_X he]
  exact dvd_mul_right _ _
end

def FxM (Z : Subgroup (Γ p)) (N : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) : Prop :=
  ∀ z ∈ Z, ∀ i j, PowerSeries.map (z : Qp p →+* Qp p) (N i j) = N i j

theorem fixed_matrix_of_coeff_fixed {Z : Subgroup (Γ p)} {N : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧} (h : CoF Z N) : FxM Z N :=
  fun z hz i j => by
    ext k
    rw [coeff_map]
    exact h z hz k i j

theorem gal_eps (g a : Γ p) : g (epsL a : Qp p) = epsL a := by
  rw [cyclotomicCharacter_val_eq_algebraMap]; exact galois_apply_algebraMap_padicInt g _

theorem gal_zpow (g a : Γ p) (w : ℤ) : g ((epsL a ^ w : (Qp p)ˣ) : Qp p) = ((epsL a ^ w : (Qp p)ˣ) : Qp p) := by
  have h : Units.map (g : Qp p →+* Qp p).toMonoidHom (epsL a) = epsL a := Units.ext (gal_eps g a)
  have := congrArg Units.val (map_zpow (Units.map (g : Qp p →+* Qp p).toMonoidHom) (epsL a) w)
  rw [h] at this
  exact this

theorem powerSeries_map_rescale_of_fixed (z : Γ p) (u : Qp p) (hu : z u = u) (f : (Qp p)⟦X⟧) :
    PowerSeries.map (z : Qp p →+* Qp p) (rescale u f) = rescale u (PowerSeries.map (z : Qp p →+* Qp p) f) := by
  ext k
  simp only [coeff_map, coeff_rescale, map_mul, map_pow]
  rw [show (z : Qp p →+* Qp p) u = u from hu]

def DescentEquationMatrix (Wg : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) (N : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) (g : Γ p)
    (w : Fin n → ℤ) : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧ :=
  Wg * N.map (rescale (epsL g : Qp p)) * diagonal (fun l => C ((epsL g ^ w l : (Qp p)ˣ) : Qp p))

theorem fxM_fm {Z : Subgroup (Γ p)} {Wg N : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧} (g : Γ p) (w : Fin n → ℤ)
    (h1 : FxM Z Wg) (h2 : FxM Z N) : FxM Z (DescentEquationMatrix Wg N g w) := fun z hz i j => by
  have e1 : Wg.map (PowerSeries.map (z : Qp p →+* Qp p)) = Wg := by
    ext1 i j; exact h1 z hz i j
  have e2 : (N.map (rescale (epsL g : Qp p))).map (PowerSeries.map (z : Qp p →+* Qp p)) =
      N.map (rescale (epsL g : Qp p)) := by
    ext1 i j
    rw [map_apply, map_apply, powerSeries_map_rescale_of_fixed z _ (gal_eps z g), h2 z hz]
  have e3 : (diagonal (fun l => (C ((epsL g ^ w l : (Qp p)ˣ) : Qp p) : (Qp p)⟦X⟧))).map
      (PowerSeries.map (z : Qp p →+* Qp p)) = diagonal (fun l => C ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) := by
    rw [diagonal_map (map_zero _)]
    congr 1
    ext1 l
    simp only [PowerSeries.map_C]
    rw [show (z : Qp p →+* Qp p) _ = _ from gal_zpow z g (w l)]
  have : (DescentEquationMatrix Wg N g w).map (PowerSeries.map (z : Qp p →+* Qp p)) = DescentEquationMatrix Wg N g w := by
    rw [DescentEquationMatrix, Matrix.map_mul, Matrix.map_mul, e1, e2, e3]
  exact congrFun (congrFun this i) j

end PeriodExpansionFixed
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section

namespace FixedCoefficientInduction
open PeriodPartialSums PeriodExpansionFixed

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

structure MatrixDescentSetting (e : (Qp p)⟦X⟧ →+* BdRPlus p) (H U₂ : Subgroup (Γ p)) (γ : Γ p)
    (Wg : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧) (B : Matrix (Fin n) (Fin n) (BdRPlus p)) (w : Fin n → ℤ) : Prop where
  ev : IsEv p e
  op : IsOpen (U₂ : Set (Γ p))
  inf : CyclotomicKernelSubgroup₃ H ≤ U₂
  eps : ∀ h ∈ CyclotomicKernelSubgroup₃ H, epsL h = 1
  fixB : ∀ h ∈ CyclotomicKernelSubgroup₃ H, ∀ i j, σDp h (B i j) = B i j
  fixW : FxM U₂ Wg
  eq : Wg.map e * B.map (σDp γ) *
    diagonal (fun l => G.fD p ((epsL γ ^ w l : (Qp p)ˣ) : Qp p)) = B
  tw : ∀ (κ : ℕ) (Y : Matrix (Fin n) (Fin n) ℂ_[p]), (∀ i j, ∀ h ∈ CyclotomicKernelSubgroup₃ H, σC h (Y i j) = Y i j) →
    (∀ i j, ∀ g ∈ U₂, σC g ((((cQ (epsL γ : Qp p)) ^ κ • Wg.map (fun f => cQ (constantCoeff f))) *
      Y.map (σC γ) * diagonal (fun l => cQ ((epsL γ ^ w l : (Qp p)ˣ) : Qp p)) - Y) i j) =
      (((cQ (epsL γ : Qp p)) ^ κ • Wg.map (fun f => cQ (constantCoeff f))) *
      Y.map (σC γ) * diagonal (fun l => cQ ((epsL γ ^ w l : (Qp p)ˣ) : Qp p)) - Y) i j) →
    ∀ i j, ∀ g ∈ U₂, σC g (Y i j) = Y i j
  mem : γ ∈ U₂

variable {e : (Qp p)⟦X⟧ →+* BdRPlus p} {H U₂ : Subgroup (Γ p)} {γ : Γ p}
  {Wg : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧} {B : Matrix (Fin n) (Fin n) (BdRPlus p)} {w : Fin n → ℤ}

theorem fix_coeff {Z : Subgroup (Γ p)} {N : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧} (h : FxM Z N) {z : Γ p} (hz : z ∈ Z)
    (k : ℕ) (i j) : z (coeff k (N i j)) = coeff k (N i j) := by
  have := congrArg (coeff k) (h z hz i j)
  rwa [coeff_map] at this

theorem key (S : MatrixDescentSetting e H U₂ γ Wg B w) {κ : ℕ} {N : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧} (hF : FxM U₂ N)
    {D : Matrix (Fin n) (Fin n) (BdRPlus p)} (hD : ∀ i j, B i j - e (N i j) = W.tD p ^ κ * D i j) (i j) :
    e ((DescentEquationMatrix Wg N γ w) i j) - e (N i j) = W.tD p ^ κ * (D - (G.fD p (epsL γ : Qp p)) ^ κ •
      (Wg.map e * D.map (σDp γ) * diagonal (fun l => G.fD p ((epsL γ ^ w l : (Qp p)ˣ) : Qp p)))) i j := by
  have he := S.ev
  have hσ : B.map (σDp γ) = (N.map (rescale (epsL γ : Qp p))).map e +
      (W.tD p ^ κ * G.fD p (epsL γ : Qp p) ^ κ) • D.map (σDp γ) := by
    ext i j
    have h1 := he.2.2.2 γ (N i j)
    rw [hF γ S.mem i j] at h1
    have h2 : B i j = e (N i j) + W.tD p ^ κ * D i j := by linear_combination hD i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h2, map_add, map_mul, map_pow, W.galois_tBdRPlus, h1, mul_pow]
    ring
  have hFe : (DescentEquationMatrix Wg N γ w).map e = Wg.map e * (N.map (rescale (epsL γ : Qp p))).map e *
      diagonal (fun l => G.fD p ((epsL γ ^ w l : (Qp p)ˣ) : Qp p)) := by
    rw [DescentEquationMatrix, Matrix.map_mul, Matrix.map_mul]
    congr 1
    rw [diagonal_map (map_zero _)]
    congr 1
    ext1 l
    exact e_C he _
  have h := S.eq
  rw [hσ, Matrix.mul_add, Matrix.add_mul, ← hFe, Matrix.mul_smul, Matrix.smul_mul] at h
  have h' := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h'
  have h'' := hD i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination h' + h''

theorem step (S : MatrixDescentSetting e H U₂ γ Wg B w) {κ : ℕ} {N : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧} (hF : FxM U₂ N)
    (hN : ∀ i j, W.tD p ^ κ ∣ B i j - e (N i j)) :
    ∃ N' : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧, FxM U₂ N' ∧ (∀ i j, W.tD p ^ (κ + 1) ∣ B i j - e (N' i j)) ∧
      ∀ i j, X ^ κ ∣ N' i j - N i j := by
  have he := S.ev
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin n) (Fin n) (BdRPlus p), ∀ i j, B i j - e (N i j) = W.tD p ^ κ * D i j := by
    choose D hD using hN
    exact ⟨D, hD⟩
  have hk := key S hF (D := D) hD
  set M := Wg.map e * D.map (σDp γ) *
    diagonal (fun l => G.fD p ((epsL γ ^ w l : (Qp p)ˣ) : Qp p)) with hMdef
  set Q : Matrix (Fin n) (Fin n) (BdRPlus p) := D - (G.fD p (epsL γ : Qp p)) ^ κ • M with hQdef
  have hdiv : ∀ i j, X ^ κ ∣ (DescentEquationMatrix Wg N γ w) i j - N i j := fun i j =>
    e_dvd he ⟨Q i j, by rw [map_sub]; exact hk i j⟩
  choose Gs hG using hdiv
  have hQ : ∀ i j, Q i j = e (Gs i j) := fun i j => t_cancel (κ := κ) (by
    rw [← hk i j, ← map_sub, hG i j, map_mul, map_pow, e_X he])
  let Y : Matrix (Fin n) (Fin n) ℂ_[p] := D.map (thD p)
  have hth : ∀ i j, thD p (Q i j) = cQ (coeff κ ((DescentEquationMatrix Wg N γ w) i j - N i j)) := fun i j => by
    rw [hQ, e_th he, hG i j]
    congr 1
    simpa using (coeff_X_pow_mul (Gs i j) κ 0).symm
  have hM : M.map (thD p) = Wg.map (fun f => cQ (constantCoeff f)) * Y.map (σC γ) *
      diagonal (fun l => cQ ((epsL γ ^ w l : (Qp p)ˣ) : Qp p)) := by
    rw [hMdef, Matrix.map_mul, Matrix.map_mul]
    congr 1
    · congr 1
      · ext i j; exact e_th he _
      · ext i j; exact G.thetaBdR_galois γ _
    · rw [diagonal_map (map_zero _)]
      congr 1
      ext1 l
      exact theta_algebraic_eq_algClosureToComplex _
  have hQm : ∀ i j, (((cQ (epsL γ : Qp p)) ^ κ • Wg.map (fun f => cQ (constantCoeff f))) *
      Y.map (σC γ) * diagonal (fun l => cQ ((epsL γ ^ w l : (Qp p)ˣ) : Qp p)) - Y) i j =
      - cQ (coeff κ ((DescentEquationMatrix Wg N γ w) i j - N i j)) := fun i j => by
    have h1 := hth i j
    have h2 : thD p (Q i j) = Y i j - (cQ (epsL γ : Qp p)) ^ κ * (M.map (thD p)) i j := by
      simp only [hQdef, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, map_pow, theta_algebraic_eq_algClosureToComplex,
        Matrix.map_apply, Y]
    rw [hM] at h2
    rw [Matrix.smul_mul, Matrix.smul_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination h2 - h1
  have hY0 : ∀ i j, ∀ h ∈ CyclotomicKernelSubgroup₃ H, σC h (Y i j) = Y i j := fun i j h hh => by
    have e1 := he.2.2.2 h (N i j)
    rw [hF h (S.inf hh) i j, S.eps h hh, Units.val_one, rescale_one, RingHom.id_apply] at e1
    have e3 : σDp h (W.tD p) = W.tD p := by
      rw [W.galois_tBdRPlus, S.eps h hh, Units.val_one, map_one, one_mul]
    have e2 : σDp h (W.tD p ^ κ * D i j) = W.tD p ^ κ * D i j := by
      rw [← hD, map_sub, S.fixB h hh, e1]
    rw [map_mul, map_pow, e3] at e2
    have := t_cancel e2
    simp only [Y, Matrix.map_apply]
    rw [← G.thetaBdR_galois, this]
  have hYU := S.tw κ Y hY0 fun i j g hg => by
    rw [hQm i j, map_neg, galois_algClosureToComplex, map_sub, map_sub, fix_coeff (fxM_fm γ w S.fixW hF) hg,
      fix_coeff hF hg]
  have hT := fun i j => (tate U₂ S.op (Y i j)).1 (fun g hg => hYU i j g hg)
  choose a ha hay using hT
  refine ⟨fun i j => N i j + X ^ κ * C (a i j), ?_, ?_, ?_⟩
  · intro z hz i j
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C]
    rw [hF z hz i j]
    congr 3
    exact ha i j z hz
  · intro i j
    have h0 : W.tD p ∣ D i j - G.fD p (a i j) := by
      rw [t_dvd, map_sub, G.thetaBdR_algClosureToBdRPlus, sub_eq_zero]
      exact hay i j
    obtain ⟨c, hc⟩ := h0
    refine ⟨c, ?_⟩
    simp only [map_add, map_mul, map_pow, e_X he, e_C he, pow_succ]
    linear_combination hD i j + W.tD p ^ κ * hc
  · intro i j
    exact ⟨C (a i j), by simp⟩

end FixedCoefficientInduction
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section

namespace PeriodAdicLimit
open PeriodPartialSums PeriodExpansionFixed FixedCoefficientInduction

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {e : (Qp p)⟦X⟧ →+* BdRPlus p} {H U₂ : Subgroup (Γ p)} {γ : Γ p}
  {Wg : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧} {B : Matrix (Fin n) (Fin n) (BdRPlus p)} {w : Fin n → ℤ}

theorem t_haus {x : BdRPlus p} (h : ∀ κ, W.tD p ^ κ ∣ x) : x = 0 := by
  refine IsHausdorff.haus (inferInstance : IsHausdorff (Ideal.span {W.tD p}) (BdRPlus p)) _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact h n

theorem lim_N (S : MatrixDescentSetting e H U₂ γ Wg B w) :
    ∃ N : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧, FxM U₂ N ∧ B = N.map e := by
  have he := S.ev
  let T : ℕ → Type := fun κ => {N : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧ //
    FxM U₂ N ∧ ∀ i j, W.tD p ^ κ ∣ B i j - e (N i j)}
  have st : ∀ κ (x : T κ), ∃ y : T (κ + 1), ∀ i j, X ^ κ ∣ y.1 i j - x.1 i j := fun κ x => by
    obtain ⟨N', h1, h2, h3⟩ := step S x.2.1 x.2.2
    exact ⟨⟨N', h1, h2⟩, h3⟩
  let t0 : T 0 := ⟨0, fun z _ i j => by simp, fun i j => by simp⟩
  let s : ∀ κ, T κ := fun κ => Nat.rec t0 (fun κ x => (st κ x).choose) κ
  have hs : ∀ κ i j, X ^ κ ∣ (s (κ + 1)).1 i j - (s κ).1 i j := fun κ => (st κ (s κ)).choose_spec
  have hl : ∀ κ κ', κ ≤ κ' → ∀ i j, X ^ κ ∣ (s κ').1 i j - (s κ).1 i j := fun κ κ' h i j => by
    induction κ', h using Nat.le_induction with
    | base => simp
    | succ m h ih =>
      have := dvd_add ((pow_dvd_pow X h).trans (hs m i j)) ih
      simpa using this
  let N : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧ := fun i j => PowerSeries.mk fun k => coeff k ((s (k + 1)).1 i j)
  have hc : ∀ i j k, coeff k (N i j) = coeff k ((s (k + 1)).1 i j) := fun i j k => coeff_mk _ _
  have hN : ∀ κ i j, X ^ κ ∣ N i j - (s κ).1 i j := fun κ i j => by
    refine X_pow_dvd_iff.2 fun m hm => ?_
    have := X_pow_dvd_iff.1 (hl (m + 1) κ hm i j) m (by omega)
    rw [map_sub, sub_eq_zero] at this
    rw [map_sub, hc, this, sub_self]
  refine ⟨N, fun z hz i j => ?_, ?_⟩
  · ext k
    rw [coeff_map, hc]
    exact fix_coeff (s (k + 1)).2.1 hz k i j
  · ext i j
    rw [Matrix.map_apply, ← sub_eq_zero]
    refine t_haus fun κ => ?_
    have h1 := (s κ).2.2 i j
    have h2 := e_dvd' he (hN κ i j)
    rw [map_sub] at h2
    have := dvd_sub h1 h2
    simpa using this

theorem map_twistedAction_eq_mul_diagonal (he : IsEv p e) {N : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧} (Wg) (g : Γ p)
    (hN : ∀ i j, PowerSeries.map (g : Qp p →+* Qp p) (N i j) = N i j) :
    (DescentEquationMatrix Wg N g w).map e = Wg.map e * (N.map e).map (σDp g) *
      diagonal (fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) := by
  rw [DescentEquationMatrix, Matrix.map_mul, Matrix.map_mul]
  congr 1
  · congr 1
    ext i j
    simp only [Matrix.map_apply]
    rw [he.2.2.2 g (N i j), hN i j]
  · rw [diagonal_map (map_zero _)]
    congr 1
    ext1 l
    exact e_C he _

theorem chi_inf {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ H) : chi h = 1 := by
  have h1 : ∀ m : ℕ, ‖chi h - 1‖ ≤ ((p : ℝ)⁻¹) ^ m := fun m => by
    have := (Subgroup.mem_iInf.1 hh m).2
    have h2 : ‖chi h - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := this
    rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at h2
  have hp := CyclotomicGenerator.one_lt_p (p := p)
  have h3 := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ hp)) h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

theorem eps_inf {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ H) : epsL h = 1 :=
  Units.ext (by rw [cyclotomicCharacter_val_eq_algebraMap, chi_inf hh]; simp)

theorem eps_zpow (g : Γ p) (w : ℤ) : epsL (g ^ w) = epsL g ^ w :=
  map_zpow (MonoidHom.mk' (epsL (p := p)) cyclotomicCharacter_map_mul) g w

theorem eps_near {g : Γ p} {m : ℕ} (hg : g ∈ CyclotomicLevelSubgroup₂ p m) (w : ℤ) :
    ‖((epsL g ^ w : (Qp p)ˣ) : Qp p) - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := by
  have h : g ^ w ∈ CyclotomicLevelSubgroup₂ p m := (CyclotomicLevelSubgroup₂ p m).zpow_mem hg w
  have h1 : ‖chi (g ^ w) - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := h
  rw [← eps_zpow, cyclotomicCharacter_val_eq_algebraMap, ← map_one (algebraMap ℤ_[p] (Qp p)), ← map_sub, norm_algebraMap_padicInt₆]
  exact h1

theorem powerSeriesCocycle_one_map_constantCoeff {U : Subgroup (Γ p)} {W : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧}
    (hP : IsPowerSeriesCocycle U γ epsL W) : (W 1).map constantCoeff = 1 := by
  set P := (W 1).map constantCoeff with hPd
  have hr : (W 1).map (rescale ((epsL (1 : Γ p) : (Qp p)ˣ) : Qp p)) = W 1 := by
    ext1 i j
    rw [Matrix.map_apply, cyclotomicCharacter_map_one, Units.val_one, rescale_one, RingHom.id_apply]
  have hPP : P * P = P := by
    have := hP.mul 1 (one_mem U) 1 (one_mem U)
    rw [mul_one, hr] at this
    have h2 := congrArg (fun M => M.map (constantCoeff (R := Qp p))) this
    simp only [Matrix.map_mul] at h2
    exact h2.symm
  set E := P - 1 with hEd
  have hE : E * E = -E := by
    simp only [hEd, mul_sub, sub_mul, hPP, mul_one, one_mul]
    abel
  have hs := hP.sm 1 (one_mem U)
  have hp := CyclotomicGenerator.one_lt_p (p := p)
  set r : ℝ := (p : ℝ) ^ (-2 : ℤ) with hr'
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := zpow_lt_one_of_neg₀ hp (by norm_num)
  have hk : ∀ k : ℕ, EntriesNormLe₃ (r ^ (k + 1)) E := fun k => by
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      intro i j
      have h1 : E i j = -(E * E) i j := by rw [hE]; simp
      rw [h1, norm_neg, Matrix.mul_apply]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
      rw [norm_mul, pow_succ r (k + 1)]
      exact mul_le_mul (ih i l) (hs l j) (norm_nonneg _) (by positivity)
  have h0 : E = 0 := by
    ext i j
    have h3 := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
      (tendsto_add_atTop_nat 1)) fun k => hk k i j
    exact norm_le_zero_iff.1 h3
  exact sub_eq_zero.1 h0

theorem nbhd {U : Subgroup (Γ p)} {W : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧}
    (hP : IsPowerSeriesCocycle U γ epsL W) {c : ℝ} (hc : 0 < c) : ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧ V ≤ U ∧
      ∀ g ∈ V, EntriesNormLe₃ c ((W g).map constantCoeff - 1) := by
  have h1U : (U : Set (Γ p)) ∈ 𝓝 (1 : Γ p) := hP.op.mem_nhds (one_mem U)
  have h1 : ∀ i j, ∀ᶠ g in 𝓝 (1 : Γ p), ‖((W g).map constantCoeff - 1) i j‖ ≤ c := fun i j => by
    have hcont := (hP.cont 0 i j).continuousAt h1U
    have h2 := Metric.tendsto_nhds.1 hcont c hc
    filter_upwards [h2] with g hg
    have e1 := congrFun (congrFun (powerSeriesCocycle_one_map_constantCoeff hP) i) j
    simp only [Matrix.map_apply] at e1
    simp only [coeff_zero_eq_constantCoeff_apply, e1, dist_eq_norm] at hg
    simpa [Matrix.sub_apply, Matrix.map_apply] using hg.le
  have h2 : ∀ᶠ g in 𝓝 (1 : Γ p), ∀ i j, ‖((W g).map constantCoeff - 1) i j‖ ≤ c :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => h1 i j
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qp p) _).1 h2
  exact ⟨E.fixingSubgroup ⊓ U, (IntermediateField.fixingSubgroup_isOpen E).inter hP.op, inf_le_right,
    fun g hg => hE hg.1⟩

end PeriodAdicLimit
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section

namespace TwistConstantNorm
open PeriodPartialSums PeriodExpansionFixed FixedCoefficientInduction PeriodAdicLimit

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem norm_algClosureToComplex (a : Qp p) : ‖cQ a‖ = ‖a‖ := by
  rw [algClosureToComplex_eq_coe, PadicComplex.norm_extends]

theorem tw_of (ht : TwistPerturbation p) {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} {C c : ℝ} {R : ℂ_[p] → ℂ_[p]}
    {Wg : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧} {w : Fin n → ℤ}
    (hT : IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R) (hC1 : 1 ≤ C) (hc0 : 0 ≤ c) (hcC : c * C < 1) (hc1 : c ≤ 1)
    (hm : (p : ℝ) ^ (-m : ℤ) ≤ c) (hW : FxM (Hmm H m) Wg) (hs : EntriesNormLe₃ c (Wg.map constantCoeff - 1))
    (κ : ℕ) (Y : Matrix (Fin n) (Fin n) ℂ_[p]) (h1 : ∀ i j, ∀ h ∈ CyclotomicKernelSubgroup₃ H, σC h (Y i j) = Y i j)
    (h2 : ∀ i j, ∀ g ∈ Hmm H m, σC g ((((cQ (epsL γ : Qp p)) ^ κ • Wg.map (fun f => cQ (constantCoeff f))) *
      Y.map (σC γ) * diagonal (fun l => cQ ((epsL γ ^ w l : (Qp p)ˣ) : Qp p)) - Y) i j) =
      (((cQ (epsL γ : Qp p)) ^ κ • Wg.map (fun f => cQ (constantCoeff f))) *
      Y.map (σC γ) * diagonal (fun l => cQ ((epsL γ ^ w l : (Qp p)ˣ) : Qp p)) - Y) i j) :
    ∀ i j, ∀ g ∈ Hmm H m, σC g (Y i j) = Y i j := by
  have hγ : γ ∈ CyclotomicLevelSubgroup₂ p m := hT.mem.2
  have hA : ∀ i j, Fxd σC (Hmm H m)
      (((cQ (epsL γ : Qp p)) ^ κ • Wg.map (fun f => cQ (constantCoeff f))) i j) := fun i j g hg => by
    have := fix_coeff hW hg 0 i j
    rw [coeff_zero_eq_constantCoeff_apply] at this
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_pow, galois_algClosureToComplex, gal_eps, this]
  have hA' : ∀ i j, Fxd σC (Hmm H m)
      ((diagonal (fun l => cQ ((epsL γ ^ w l : (Qp p)ˣ) : Qp p)) : Matrix (Fin n) (Fin n) ℂ_[p]) i j) :=
    fun i j g hg => by
      by_cases h : i = j
      · subst h
        rw [diagonal_apply_eq, galois_algClosureToComplex, gal_zpow]
      · rw [diagonal_apply_ne _ h, map_zero]
  have sA : EntriesNormLe₃ c (((cQ (epsL γ : Qp p)) ^ κ • Wg.map (fun f => cQ (constantCoeff f))) - 1) := fun i j => by
    set x := constantCoeff (Wg i j) with hx
    set d : Qp p := (1 : Matrix (Fin n) (Fin n) (Qp p)) i j with hd
    have hd1 : ‖d‖ ≤ 1 := by
      by_cases h : i = j
      · subst h; simp [hd]
      · simp [hd, Matrix.one_apply_ne h]
    have e1 : (1 : Matrix (Fin n) (Fin n) ℂ_[p]) i j = cQ d := by
      by_cases h : i = j
      · subst h; simp [hd]
      · simp [hd, Matrix.one_apply_ne h]
    have hxd : ‖x - d‖ ≤ c := by
      have := hs i j
      simpa [Matrix.sub_apply, Matrix.map_apply] using this
    have hxn : ‖x‖ ≤ 1 := by
      have : x = (x - d) + d := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hxd.trans hc1) hd1)
    have he := (eps_near hγ (κ : ℤ)).trans hm
    rw [zpow_natCast, Units.val_pow_eq_pow_val] at he
    have e2 : (((cQ (epsL γ : Qp p)) ^ κ • Wg.map (fun f => cQ (constantCoeff f))) - 1) i j =
        cQ (((epsL γ : Qp p) ^ κ - 1) * x + (x - d)) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, e1]
      rw [← map_pow, ← map_mul, ← map_sub]
      congr 1
      ring
    rw [e2, norm_algClosureToComplex]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hxd)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hxn).trans he
  have sA' : EntriesNormLe₃ c ((diagonal (fun l => cQ ((epsL γ ^ w l : (Qp p)ˣ) : Qp p)) :
      Matrix (Fin n) (Fin n) ℂ_[p]) - 1) := fun i j => by
    by_cases h : i = j
    · subst h
      rw [Matrix.sub_apply, diagonal_apply_eq, Matrix.one_apply_eq, ← map_one cQ, ← map_sub, norm_algClosureToComplex]
      exact (eps_near hγ _).trans hm
    · rw [Matrix.sub_apply, diagonal_apply_ne _ h, Matrix.one_apply_ne h, sub_zero, norm_zero]
      exact hc0
  exact (ht ℂ_[p] σC H m γ C c R n n _ _ (isSemilinearAction_padicComplex p) hT hC1 hc0 hcC hA hA' sA sA').1 Y h1 h2

end TwistConstantNorm
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section

namespace PeriodEigenbasisDeterminant
open PeriodPartialSums PeriodExpansionFixed FixedCoefficientInduction PeriodAdicLimit TwistConstantNorm

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem mul_inv_mul_mul_eq_of_intertwine {R : Type} [Monoid R] {Mi M A Ms Mis Ns Wm d M' : R} (h1 : A * Ms = M * Wm)
    (h2 : Mi * M = 1) (h3 : Ms * Mis = 1) (h4 : A * Ns * d = M') : Wm * (Mis * Ns) * d = Mi * M' := by
  have e : Wm = Mi * (A * Ms) := by rw [h1, ← mul_assoc, h2, one_mul]
  rw [← h4, e]
  calc Mi * (A * Ms) * (Mis * Ns) * d = Mi * (A * (Ms * Mis) * Ns * d) := by simp only [mul_assoc]
    _ = Mi * (A * Ns * d) := by rw [h3, mul_one]

theorem mul_mul_mul_eq_of_intertwine {R : Type} [Monoid R] {A Ms Ns d M Wm Ne : R} (h1 : A * Ms = M * Wm)
    (h2 : Ne = Wm * Ns * d) : A * (Ms * Ns) * d = M * Ne := by
  rw [h2]
  calc A * (Ms * Ns) * d = (A * Ms) * Ns * d := by simp only [mul_assoc]
    _ = M * (Wm * Ns * d) := by rw [h1]; simp only [mul_assoc]

theorem det_unit {e : (Qp p)⟦X⟧ →+* BdRPlus p} (he : IsEv p e) {N : Matrix (Fin n) (Fin n) (Qp p)⟦X⟧}
    (h : IsUnit (N.map e).det) : IsUnit N.det := by
  have h1 : (N.map e).det = e N.det := (RingHom.map_det e N).symm
  rw [h1] at h
  have h2 := h.map (thD p)
  rw [e_th he] at h2
  rw [PowerSeries.isUnit_iff_constantCoeff]
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h0, map_zero] at h2
  exact not_isUnit_zero h2

theorem eig_of {e : (Qp p)⟦X⟧ →+* BdRPlus p} (he : IsEv p e) {W : Γ p → Matrix (Fin n) (Fin n) (Qp p)⟦X⟧}
    {N : GL (Fin n) (Qp p)⟦X⟧} {w : Fin n → ℤ} {V : Subgroup (Γ p)} (hF : FxM V N.val)
    (h : ∀ g ∈ V, (W g).map e * (N.val.map e).map (σDp g) *
      diagonal (fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = N.val.map e) : IsEigenbasis V W N w := by
  intro g hg
  refine Matrix.map_injective he.2.2.1 ?_
  have := map_twistedAction_eq_mul_diagonal (w := w) he (W g) g (hF g hg)
  rw [DescentEquationMatrix] at this
  exact this.trans (h g hg)

end PeriodEigenbasisDeterminant

open PeriodPartialSums PeriodExpansionFixed FixedCoefficientInduction PeriodAdicLimit TwistConstantNorm PeriodEigenbasisDeterminant

variable (p : ℕ) [Fact p.Prime]

theorem eigenbasis_mem_decompletion : NormalisedTracesExist p → TwistPerturbation p → BdREigenbasisInDecompletion p := by
  rintro ⟨C, hC1, hC⟩ ht n U U' Z γ W e B w he hP hU' hle hZ hCo hEq
  have hp := CyclotomicGenerator.one_lt_p (p := p)
  have hC0 : 0 < C := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (2 * C) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcC : c * C < 1 := by
    rw [hc]; field_simp; norm_num
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]; linarith
  obtain ⟨V, hV, hVU, hVs⟩ := nbhd hP hc0
  obtain ⟨U₁, hU₁d⟩ : ∃ U₁, U₁ = V ⊓ U' ⊓ Z := ⟨_, rfl⟩
  have hU₁ : IsOpen (U₁ : Set (Γ p)) := by
    rw [hU₁d]; exact (hV.inter hU').inter hZ
  have l1 : U₁ ≤ V := by rw [hU₁d]; exact inf_le_left.trans inf_le_left
  have l2 : U₁ ≤ U' := by rw [hU₁d]; exact inf_le_left.trans inf_le_right
  have l3 : U₁ ≤ Z := by rw [hU₁d]; exact inf_le_right
  obtain ⟨m₀, hm₀⟩ := hC U₁ hU₁
  obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one hc0 (inv_lt_one_of_one_lt₀ hp)
  obtain ⟨m, hm⟩ : ∃ m, m = max m₀ m₁ := ⟨_, rfl⟩
  obtain ⟨γ', R, hT⟩ := hm₀ m (by rw [hm]; exact le_max_left _ _)
  have hmc : (p : ℝ) ^ (-m : ℤ) ≤ c := by
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    exact (pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hp).le
      (by rw [hm]; exact le_max_right _ _)).trans hm₁.le
  have hγ₁ : γ' ∈ U₁ := hT.mem.1
  have hFW : FxM (Hmm U₁ m) (W γ') :=
    fixed_matrix_of_coeff_fixed fun z hz => hCo γ' (hle (l2 hγ₁)) z (l3 hz.1)
  have hInf : ∀ h ∈ CyclotomicKernelSubgroup₃ U₁, ∀ i j, σDp h (B.val i j) = B.val i j := fun h hh i j => by
    have hh1 : h ∈ U₁ := (CyclotomicGenerator.cyclotomicKernelSubgroup_le_level U₁ 0 hh).1
    have e1 := hEq h (l2 hh1)
    have e2 : W h = 1 := hP.inf h (CyclotomicGenerator.Hinf_le_Hinf_of_le (l2.trans hle) hh)
    have e3 : (diagonal (fun l => G.fD p ((epsL h ^ w l : (Qp p)ˣ) : Qp p)) :
        Matrix (Fin n) (Fin n) (BdRPlus p)) = 1 := by
      rw [eps_inf hh]
      simp
    rw [e2, e3, mul_one, Matrix.map_one _ (map_zero e) (map_one e), one_mul] at e1
    exact congrFun (congrFun e1 i) j
  have S : MatrixDescentSetting e U₁ (Hmm U₁ m) γ' (W γ') B.val w :=
    { ev := he
      op := CyclotomicGenerator.Hmm_open hU₁ m
      inf := CyclotomicGenerator.cyclotomicKernelSubgroup_le_level U₁ m
      eps := fun h hh => eps_inf hh
      fixB := hInf
      fixW := hFW
      eq := hEq γ' (l2 hγ₁)
      tw := fun κ Y h1 h2 => tw_of ht hT hC1 hc0.le hcC hc1 hmc hFW (hVs γ' (l1 hγ₁)) κ Y h1 h2
      mem := hT.mem }
  obtain ⟨N, hF, hB⟩ := lim_N S
  have hdet : IsUnit N.det := det_unit he (by
    rw [← hB]
    exact (Matrix.isUnit_iff_isUnit_det _).1 B.isUnit)
  refine ⟨GeneralLinearGroup.mk'' N hdet, Hmm U₁ m, CyclotomicGenerator.Hmm_open hU₁ m,
    (CyclotomicGenerator.Hmm_le U₁ m).trans l2, ?_⟩
  refine eig_of he hF fun g hg => ?_
  have := hEq g (l2 hg.1)
  change (W g).map e * (N.map e).map (σDp g) * _ = N.map e
  rw [← hB]
  exact this

theorem critP : EigenbasisOfEquations p → EquationsOfOpenEigenbasis p → BdREigenbasisInDecompletion p → EigenbasisCriterionAtPoint p := by
  intro hA hB hC n U U' Z γ W e ρ δ M a k he hP hU' hle hZ hCo hM
  constructor
  · rintro ⟨w, hw, V, M', hV, hE⟩
    have hinv : M.val * (M⁻¹).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hinv' : (M⁻¹).val * M.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    obtain ⟨N, U'', hU'', hle'', hN⟩ := hC n U (U' ⊓ V) Z γ W e (M⁻¹ * M') w he hP (hU'.inter hV)
      (inf_le_left.trans hle) hZ hCo fun g hg => by
        have e1 := hM g hg.1
        have e2 := hE g hg.2
        have e3 : M.val.map (σDp g) * (M⁻¹).val.map (σDp g) = 1 := by
          rw [← Matrix.map_mul, hinv, Matrix.map_one _ (map_zero _) (map_one _)]
        rw [Units.val_mul, Matrix.map_mul]
        exact mul_inv_mul_mul_eq_of_intertwine e1 hinv' e3 e2
    exact hB n U U'' γ W a k N w hP hU'' (hle''.trans (inf_le_left.trans hle)) hw hN
  · intro h
    obtain ⟨N, w, Z', hw, hN, hZ', hcf⟩ := hA n U γ W a k Z hP hZ hCo h
    refine ⟨w, hw, U' ⊓ Z', M * GeneralLinearGroup.map e N, hU'.inter hZ', fun g hg => ?_⟩
    have e1 := hM g hg.1
    have e2 := hN g (hle hg.1)
    have e3 := map_twistedAction_eq_mul_diagonal (w := w) he (W g) g (fixed_matrix_of_coeff_fixed hcf g hg.2)
    rw [DescentEquationMatrix, e2] at e3
    change (ρ g).val.map (fun x => G.fD p (δ⁻¹ x)) * (M.val * N.val.map e).map (σDp g) * _ =
      M.val * N.val.map e
    rw [Matrix.map_mul]
    exact mul_mul_mul_eq_of_intertwine e1 e3

end
end PhiModuleTheory.T
end
