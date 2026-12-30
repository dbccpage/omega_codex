import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.PrincipalUnitRoots
import Gln.PadicHodgeTheory.DeRham.Tilt.Basic

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

namespace CoverTiltAux

theorem eps_pow_appr {κ : ℤ_[p]} {n a : ℕ} (h : (p : ℤ_[p]) ^ n ∣ κ - a) :
    (eps p).1 n ^ κ.appr n = (eps p).1 n ^ a :=
  (ChiAux.eps_pow_eq_iff ..).2 (PadicInt.zmod_congr_of_sub_mem_span n κ _ _ (PadicInt.appr_spec n κ)
    (Ideal.mem_span_singleton.2 h))

theorem tilt_ext {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))] {x y : PreTilt R p}
    (h : ∀ n, PreTilt.coeff n x = PreTilt.coeff n y) : x = y := Perfection.ext h

theorem exists_coeff {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))] (x : PreTilt R p) (n : ℕ) :
    ∃ a : R, PreTilt.coeff n x = Ideal.Quotient.mk _ a :=
  (Ideal.Quotient.mk_surjective _).imp fun _ => Eq.symm

omit [Fact p.Prime] in
theorem root_pow {M : Type} [Monoid M] {y : ℕ → M} (h : ∀ n, y (n + 1) ^ p = y n) (m n : ℕ) :
    y (m + n) ^ p ^ m = y n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, add_right_comm, h, ih]

theorem norm_primeRoots_pow (n : ℕ) : ‖toC p ((pRoots p).1 n)‖ ^ p ^ n = 𝐪 := by
  have := root_pow (pRoots p).2 n 0
  rw [add_zero] at this
  rw [← norm_pow, ← map_pow, this, pRoots_zero, map_natCast, norm_p_C]

theorem primeRoots_ne_zero (n : ℕ) : toC p ((pRoots p).1 n) ≠ 0 := fun e => by
  have := norm_primeRoots_pow (p := p) n
  rw [e, norm_zero, zero_pow (TiltAux.pow_ne n)] at this
  exact TiltAux.q_pos.ne this

end CoverTiltAux

open CoverTiltAux

def epsPow (κ : ℤ_[p]) : Flat p := flat ⟨fun n => (eps p).1 n ^ κ.appr n, fun n => by
  beta_reduce
  rw [pow_right_comm, (eps p).2 n]
  exact (eps_pow_appr ((pow_dvd_pow _ n.le_succ).trans
    (Ideal.mem_span_singleton.1 (PadicInt.appr_spec (n + 1) κ)))).symm⟩
theorem CoverTiltAux.coeff_epsPow (κ : ℤ_[p]) (n : ℕ) :
    PreTilt.coeff n (epsPow κ) = Ideal.Quotient.mk _ ((eps p).1 n ^ κ.appr n) := rfl
theorem epsPow_one : epsPow (1 : ℤ_[p]) = epsF p := tilt_ext fun n => by
  rw [coeff_epsPow, eps_pow_appr (a := 1) (by simp), pow_one, epsF, coeff_flat]
theorem nrm_epsPow_sub_one {κ : ℤ_[p]} {n : ℕ} (h : ‖κ‖ ≤ 𝐪 ^ n) : nrm (epsPow κ - 1) ≤ 𝐪 ^ p ^ n := by
  rw [nrm_le_iff_coeff, map_sub, coeff_epsPow,
    eps_pow_appr (a := 0) (by simpa using (ChiAux.norm_le_iff_dvd _ _).1 h), pow_zero, map_one, map_one, sub_self]

variable {A G : Type} [NormedCommRing A] [IsDomain A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A]
  [Group G] [MulSemiringAction G A] (𝒞 : Cover p A G)

namespace Cover

def ball : Subring A where
  carrier := {f | f ∈ 𝒞.S ∧ ‖f‖ ≤ 1}
  one_mem' := ⟨one_mem _, norm_one.le⟩
  zero_mem' := ⟨zero_mem _, norm_zero.trans_le zero_le_one⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.2 h'.2)⟩
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, (norm_mul_le _ _).trans (mul_le_one₀ h.2 (norm_nonneg _) h'.2)⟩
  neg_mem' h := ⟨neg_mem h.1, (norm_neg _).trans_le h.2⟩

def O : Type := 𝒞.ball
instance : CommRing 𝒞.O := inferInstanceAs (CommRing 𝒞.ball)
def val : 𝒞.O →+* A := 𝒞.ball.subtype
instance : Fact (¬ IsUnit (p : 𝒞.O)) := ⟨fun h => by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have e := congrArg (fun f => ‖𝒞.val f‖) hu
  have le : ‖𝒞.val u‖ ≤ 1 := u.2.2
  beta_reduce at e
  rw [map_one, norm_one, map_mul, map_natCast, ← map_natCast (algebraMap ℂ_[p] A), ← Algebra.smul_def,
    _root_.norm_smul, norm_p_C] at e
  exact ((mul_le_of_le_one_right TiltAux.q_pos.le le).trans_lt TiltAux.q_lt_one).ne e⟩
instance : MulSemiringAction G 𝒞.O where
  smul h f := ⟨h • f.1, 𝒞.smul_mem_S h f.2.1, (𝒞.norm_smul h _).trans_le f.2.2⟩
  one_smul f := Subtype.ext (one_smul G f.1)
  mul_smul h h' f := Subtype.ext (mul_smul h h' f.1)
  smul_zero h := Subtype.ext (smul_zero (A := A) h)
  smul_add h f f' := Subtype.ext (smul_add h f.1 f'.1)
  smul_one h := Subtype.ext (MulSemiringAction.smul_one (R := A) h)
  smul_mul h f f' := Subtype.ext (MulSemiringAction.smul_mul h f.1 f'.1)

abbrev Tilt : Type := PreTilt 𝒞.O p
abbrev W : Type := WittVector p 𝒞.Tilt
def tiltAction (h : G) : 𝒞.Tilt →+* 𝒞.Tilt := tiltMap (modMap p (MulSemiringAction.toRingHom G 𝒞.O h))
def const : PadicAlgClIntegers₃ p →+* 𝒞.O := ((algebraMap ℂ_[p] A).comp (toC p)).codRestrict 𝒞.ball fun a =>
  ⟨𝒞.S.algebraMap_mem _, (norm_algebraMap' A _).trans_le (norm_toPadicComplex_le_one a)⟩
def cT : Flat p →+* 𝒞.Tilt := tiltMap (modMap p 𝒞.const)
def TiltCoordinate : 𝒞.Tilt := flat ⟨fun n => ⟨𝒞.T n, 𝒞.T_mem_S n, (𝒞.norm_T n).le⟩, fun n => Subtype.ext (𝒞.T_pow n)⟩

end Cover

namespace CoverTiltAux

set_option linter.unusedSectionVars false

variable {𝒞}

theorem val_injective : Function.Injective 𝒞.val := Subtype.val_injective
theorem val_mem (f : 𝒞.O) : 𝒞.val f ∈ 𝒞.S := f.2.1
theorem norm_val_le (f : 𝒞.O) : ‖𝒞.val f‖ ≤ 1 := f.2.2
theorem exists_val {f : A} (mem : f ∈ 𝒞.S) (le : ‖f‖ ≤ 1) : ∃ f', 𝒞.val f' = f := ⟨⟨f, mem, le⟩, rfl⟩
theorem val_smul (h : G) (f : 𝒞.O) : 𝒞.val (h • f) = h • 𝒞.val f := rfl
theorem val_const (a : PadicAlgClIntegers₃ p) : 𝒞.val (𝒞.const a) = algebraMap ℂ_[p] A (toC p a) := rfl
theorem norm_point_le (x : A →ₐ[ℂ_[p]] ℂ_[p]) (f : 𝒞.O) : ‖x (𝒞.val f)‖ ≤ 1 :=
  (𝒞.norm_point x _).trans (norm_val_le f)

theorem const_dvd_iff {a : PadicAlgClIntegers₃ p} (ne : toC p a ≠ 0) {f : 𝒞.O} : 𝒞.const a ∣ f ↔ ‖𝒞.val f‖ ≤ ‖toC p a‖ := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [map_mul, val_const, ← Algebra.smul_def, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_val_le g)
  · intro h
    obtain ⟨g, hg⟩ := exists_val (𝒞.S.smul_mem (val_mem f) (toC p a)⁻¹) (by
      rw [norm_smul, norm_inv]
      exact inv_mul_le_one_of_le₀ h (norm_nonneg _))
    refine ⟨g, val_injective ?_⟩
    rw [map_mul, val_const, ← Algebra.smul_def, hg, smul_inv_smul₀ ne]

theorem mk_eq_mk {f g : 𝒞.O} :
    (Ideal.Quotient.mk _ f : ModP 𝒞.O p) = Ideal.Quotient.mk _ g ↔ ‖𝒞.val f - 𝒞.val g‖ ≤ 𝐪 := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← map_natCast 𝒞.const,
    const_dvd_iff (by rw [map_natCast]; exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero),
    map_natCast, norm_p_C, map_sub]

theorem coeff_tiltAction (h : G) {a : 𝒞.Tilt} {n : ℕ} {f : 𝒞.O} (e : PreTilt.coeff n a = Ideal.Quotient.mk _ f) :
    PreTilt.coeff n (𝒞.tiltAction h a) = Ideal.Quotient.mk _ (h • f) :=
  congrArg (modMap p (MulSemiringAction.toRingHom G 𝒞.O h)) e

theorem coeff_tiltConst {a : Flat p} {n : ℕ} {c : PadicAlgClIntegers₃ p} (e : PreTilt.coeff n a = Ideal.Quotient.mk _ c) :
    PreTilt.coeff n (𝒞.cT a) = Ideal.Quotient.mk _ (𝒞.const c) :=
  congrArg (modMap p 𝒞.const) e

theorem coeff_smul (g : PadicAbsoluteGaloisGroup₃ p) {a : Flat p} {n : ℕ} {c : PadicAlgClIntegers₃ p} (e : PreTilt.coeff n a = Ideal.Quotient.mk _ c) :
    PreTilt.coeff n (g • a) = Ideal.Quotient.mk _ (g • c) :=
  congrArg (modMap p (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (PadicAlgClIntegers₃ p) g)) e

variable (𝒞) in
theorem exists_coeff_coordFlat (n : ℕ) : ∃ f, 𝒞.val f = 𝒞.T n ∧ PreTilt.coeff n 𝒞.TiltCoordinate = Ideal.Quotient.mk _ f :=
  ⟨⟨𝒞.T n, 𝒞.T_mem_S n, (𝒞.norm_T n).le⟩, rfl, rfl⟩

end CoverTiltAux

namespace Cover

set_option linter.unusedSectionVars false

theorem exists_evP (x : A →ₐ[ℂ_[p]] ℂ_[p]) : ∃ e : ModP 𝒞.O p →+* ModP (PadicAlgClIntegers₃ p) p, ∀ (f : 𝒞.O) (a : PadicAlgClIntegers₃ p),
    e (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ a ↔ ‖x (𝒞.val f) - toC p a‖ ≤ 𝐪 := by
  choose σ hσ using fun f : 𝒞.O => exists_norm_sub_toPadicComplex_le (norm_point_le x f) (TiltAux.q_pos (p := p))
  have key : ∀ f a, (Ideal.Quotient.mk _ (σ f) : ModP (PadicAlgClIntegers₃ p) p) = Ideal.Quotient.mk _ a ↔
      ‖x (𝒞.val f) - toC p a‖ ≤ 𝐪 := fun f a => by
    rw [TiltAux.mk_eq_mk]
    exact ⟨ThetaAux.norm_sub_trans (hσ f), ThetaAux.norm_sub_trans (by rw [norm_sub_rev]; exact hσ f)⟩
  let φ : 𝒞.O →+* ModP (PadicAlgClIntegers₃ p) p :=
    { toFun f := Ideal.Quotient.mk _ (σ f)
      map_one' := (key 1 1).2 (by simp)
      map_zero' := (key 0 0).2 (by simp)
      map_add' f g := (key (f + g) (σ f + σ g)).2 (by
        rw [map_add, map_add, map_add, add_sub_add_comm]
        exact ThetaAux.norm_add_le' (hσ f) (hσ g))
      map_mul' f g := (key (f * g) (σ f * σ g)).2 (by
        rw [map_mul, map_mul, map_mul]
        exact ThetaAux.norm_mul_sub_mul (norm_point_le x g) (norm_toPadicComplex_le_one _) (hσ f) (hσ g)) }
  refine ⟨Ideal.Quotient.lift _ φ fun f hf => ?_, key⟩
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 hf
  rw [map_mul, map_natCast, CharP.cast_eq_zero (ModP (PadicAlgClIntegers₃ p) p), zero_mul]
def evT (x : A →ₐ[ℂ_[p]] ℂ_[p]) : 𝒞.Tilt →+* Flat p := tiltMap (𝒞.exists_evP x).choose

theorem _root_.ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.CoverTiltAux.coeff_tiltEval_eq_iff {𝒞 : Cover p A G} (x : A →ₐ[ℂ_[p]] ℂ_[p]) {a : 𝒞.Tilt} {n : ℕ} {f : 𝒞.O}
    (e : PreTilt.coeff n a = Ideal.Quotient.mk _ f) {c : PadicAlgClIntegers₃ p} :
    PreTilt.coeff n (𝒞.evT x a) = Ideal.Quotient.mk _ c ↔ ‖x (𝒞.val f) - toC p c‖ ≤ 𝐪 := by
  rw [evT, coeff_tiltMap, e]
  exact (𝒞.exists_evP x).choose_spec f c

def Lifts (w : 𝒞.W) (f : A) : Prop := ∃ f' : 𝒞.O, 𝒞.val f' = f ∧ PreTilt.coeff 0 (w.coeff 0) = Ideal.Quotient.mk _ f'

theorem tiltAction_one (a : 𝒞.Tilt) : 𝒞.tiltAction 1 a = a := tilt_ext fun n => by
  obtain ⟨f, hf⟩ := exists_coeff a n
  rw [coeff_tiltAction 1 hf, one_smul, hf]
theorem tiltAction_mul (h h' : G) (a : 𝒞.Tilt) : 𝒞.tiltAction (h * h') a = 𝒞.tiltAction h (𝒞.tiltAction h' a) := tilt_ext fun n => by
  obtain ⟨f, hf⟩ := exists_coeff a n
  rw [coeff_tiltAction _ hf, coeff_tiltAction h (coeff_tiltAction h' hf), mul_smul]
theorem tiltAction_tiltConst (h : G) (a : Flat p) : 𝒞.tiltAction h (𝒞.cT a) = 𝒞.cT (𝒞.gal h • a) := tilt_ext fun n => by
  obtain ⟨c, hc⟩ := exists_coeff a n
  rw [coeff_tiltAction h (coeff_tiltConst hc), coeff_tiltConst (coeff_smul _ hc)]
  refine congrArg _ (val_injective ?_)
  rw [val_smul, val_const, val_const, 𝒞.smul_const, galoisPadicComplex_toPadicComplex]
theorem tiltAction_coordFlat (h : G) : 𝒞.tiltAction h 𝒞.TiltCoordinate = 𝒞.cT (epsPow (𝒞.kummerCocycle₅ h)) * 𝒞.TiltCoordinate := tilt_ext fun n => by
  obtain ⟨f, hf, e⟩ := exists_coeff_coordFlat 𝒞 n
  rw [coeff_tiltAction h e, map_mul, coeff_tiltConst (coeff_epsPow _ n), e, ← map_mul]
  refine congrArg _ (val_injective ?_)
  rw [val_smul, map_mul, val_const, hf, 𝒞.smul_T_eq, map_pow (toC p), ← Algebra.smul_def, zeta]
theorem tiltEval_tiltConst (x) (a : Flat p) : 𝒞.evT x (𝒞.cT a) = a := tilt_ext fun n => by
  obtain ⟨c, hc⟩ := exists_coeff a n
  rw [hc, coeff_tiltEval_eq_iff x (coeff_tiltConst hc), val_const, x.commutes]
  simp
theorem tiltEval_tiltAction {h : G} {x x'} (m : 𝒞.Moves h x x') (a : 𝒞.Tilt) : 𝒞.evT x' (𝒞.tiltAction h a) = 𝒞.gal h • 𝒞.evT x a :=
  tilt_ext fun n => by
    obtain ⟨f, hf⟩ := exists_coeff a n
    obtain ⟨c, hc⟩ := exists_coeff (𝒞.evT x a) n
    rw [coeff_smul _ hc, coeff_tiltEval_eq_iff x' (coeff_tiltAction h hf), val_smul, m, ← galoisPadicComplex_toPadicComplex, ← map_sub, norm_galoisPadicComplex]
    exact (coeff_tiltEval_eq_iff x hf).1 hc
theorem sharp_root_tiltEval_coordFlat (x) (n : ℕ) : sharp p (rt n (𝒞.evT x 𝒞.TiltCoordinate)) = x (𝒞.T n) := ThetaAux.eq_of_near fun m => by
  obtain ⟨f, hf, e⟩ := exists_coeff_coordFlat 𝒞 (m + n)
  obtain ⟨c, hc⟩ := exists_norm_sub_toPadicComplex_le (norm_point_le x f) (pow_pos (TiltAux.q_pos (p := p)) (m + 1))
  have h1 := norm_sharp_sub ((coeff_root₂ n m _).trans ((coeff_tiltEval_eq_iff x e).2
    (hc.trans ((ThetaAux.q_pow_le (Nat.le_add_left 1 m)).trans (pow_one _).le))))
  have h2 := ThetaAux.norm_pow_sub_pow (norm_point_le x f) (norm_toPadicComplex_le_one _) hc (p ^ m)
  rw [← map_pow x, hf, root_pow 𝒞.T_pow] at h2
  exact ThetaAux.norm_sub_trans' h1 h2
theorem exists_tiltEval_coordFlat_eq (y : Flat p) : ∃ x, 𝒞.evT x 𝒞.TiltCoordinate = y := by
  obtain ⟨x, hx⟩ := 𝒞.point (fun n => sharp p (rt n y)) (nrm_le_one _) fun n => by
    rw [← map_pow, root_succ_pow₃]
  exact ⟨x, ext_sharp fun n => by rw [sharp_root_tiltEval_coordFlat, hx]⟩
theorem cT_pF_dvd_of_coeff_zero_eq_zero {a : 𝒞.Tilt} (h : PreTilt.coeff 0 a = 0) : 𝒞.cT (pF p) ∣ a := by
  choose c hc using exists_coeff a
  have two : 2 ≤ p := (Fact.out : p.Prime).two_le
  have ϖpow : ∀ n, 𝒞.const ((pRoots p).1 (n + 1)) ^ p = 𝒞.const ((pRoots p).1 n) := fun n => by
    rw [← map_pow, (pRoots p).2]
  have dv : ∀ n, 𝒞.const ((pRoots p).1 n) ∣ c n := fun n => by
    have e := root_pow (y := fun n => PreTilt.coeff n a) (PreTilt.coeff_pow_p a) n 0
    beta_reduce at e
    rw [add_zero, hc, h, ← map_pow, ← map_zero (Ideal.Quotient.mk _), mk_eq_mk, map_zero, sub_zero, map_pow,
      𝒞.norm_pow, ← norm_primeRoots_pow n] at e
    rw [const_dvd_iff (primeRoots_ne_zero n)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (TiltAux.pow_ne n)).1 e
  choose z hz using dv
  have comp : ∀ n, ((Ideal.Quotient.mk _ (z (n + 1 + 1)) : ModP 𝒞.O p) ^ p) ^ p =
      (Ideal.Quotient.mk _ (z (n + 1)) : ModP 𝒞.O p) ^ p := fun n => by
    have e := PreTilt.coeff_pow_p a (n + 1)
    rw [hc, hc, ← map_pow, mk_eq_mk, ← map_sub, hz, hz, mul_pow, ϖpow, ← mul_sub, map_mul, val_const,
      ← Algebra.smul_def, _root_.norm_smul] at e
    rw [← sub_eq_zero, ← sub_pow_char, ← map_pow, ← map_sub, ← map_pow, ← map_zero (Ideal.Quotient.mk _),
      mk_eq_mk, map_zero, sub_zero, map_pow, 𝒞.norm_pow]
    have r := norm_primeRoots_pow (p := p) (n + 1)
    have pos := norm_pos_iff.2 (primeRoots_ne_zero (p := p) (n + 1))
    have le := norm_toPadicComplex_le_one ((pRoots p).1 (n + 1))
    obtain ⟨N, hN⟩ : ∃ N, p ^ (n + 1) = N + 1 := Nat.exists_eq_succ_of_ne_zero (TiltAux.pow_ne _)
    have N1 : 1 ≤ N := by
      have : p ≤ p ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) p
      omega
    rw [← r, hN] at e ⊢
    rw [pow_succ'] at e
    refine (pow_le_pow_left₀ (norm_nonneg _) (le_of_mul_le_mul_left e pos) p).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one pos.le le (by nlinarith)
  let y : 𝒞.Tilt := (⟨fun n => (Ideal.Quotient.mk _ (z (n + 1)) : ModP 𝒞.O p) ^ p, comp⟩ : Perfection (ModP 𝒞.O p) p)
  refine ⟨y, tilt_ext fun n => ?_⟩
  have hy : PreTilt.coeff n y = (Ideal.Quotient.mk _ (z (n + 1)) : ModP 𝒞.O p) ^ p := rfl
  rw [map_mul, hy, pF, coeff_tiltConst (coeff_flat n (pRoots p)), ← PreTilt.coeff_pow_p, hc, hz,
    map_mul, mul_pow, ← map_pow, ϖpow]

theorem exists_lifts {f : A} (mem : f ∈ 𝒞.S) (le : ‖f‖ ≤ 1) : ∃ w, 𝒞.Lifts w f := by
  have onto : Function.Surjective (frobenius (ModP 𝒞.O p) p) := fun y => by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨v, hv, le, near⟩ := 𝒞.exists_pow_near (val_mem g) (norm_val_le g)
    obtain ⟨v, rfl⟩ := exists_val hv le
    refine ⟨Ideal.Quotient.mk _ v, ?_⟩
    rwa [frobenius_def, ← map_pow, mk_eq_mk, map_pow, norm_sub_rev]
  obtain ⟨g, rfl⟩ := exists_val mem le
  obtain ⟨a, ha⟩ : ∃ a : 𝒞.Tilt, PreTilt.coeff 0 a = Ideal.Quotient.mk _ g := Perfection.coeff_surjective onto 0 _
  exact ⟨WittVector.teichmuller p a, g, rfl, by rw [WittVector.teichmuller_coeff_zero, ha]⟩
theorem exists_lifted (w : 𝒞.W) : ∃ f ∈ 𝒞.S, ‖f‖ ≤ 1 ∧ 𝒞.Lifts w f := by
  obtain ⟨f, hf⟩ := exists_coeff (w.coeff 0) 0
  exact ⟨_, val_mem f, norm_val_le f, f, rfl, hf⟩
theorem lifts_T (n : ℕ) : 𝒞.Lifts (WittVector.teichmuller p (rt n 𝒞.TiltCoordinate)) (𝒞.T n) := by
  obtain ⟨f, hf, e⟩ := exists_coeff_coordFlat 𝒞 n
  exact ⟨f, hf, by rw [WittVector.teichmuller_coeff_zero, coeff_root₂, zero_add, e]⟩
theorem lifts_const (a : Ainf p) : 𝒞.Lifts (WittVector.map 𝒞.cT a) (algebraMap ℂ_[p] A (theta p a)) := by
  obtain ⟨f, hf⟩ := exists_val (𝒞.S.algebraMap_mem (theta p a)) ((norm_algebraMap' A _).trans_le (norm_theta_le a))
  obtain ⟨c, hc⟩ := exists_coeff (a.coeff 0) 0
  obtain ⟨b, hb, -⟩ := exists_eq_teichmuller_add a
  refine ⟨f, hf, ?_⟩
  have h1 := norm_sharp_sub hc
  rw [pow_zero, pow_one, zero_add, pow_one] at h1
  rw [WittVector.map_coeff, coeff_tiltConst hc, mk_eq_mk, hf, val_const, ← map_sub, norm_algebraMap', norm_sub_rev]
  refine ThetaAux.norm_sub_trans ?_ h1
  rw [← theta_teichmuller, ← map_sub, sub_eq_iff_eq_add'.2 hb, map_mul, map_natCast, norm_mul, norm_p_C]
  exact mul_le_of_le_one_right TiltAux.q_pos.le (norm_theta_le _)
variable {𝒞} {w w' : 𝒞.W} {f f' : A}
theorem Lifts.add (h : 𝒞.Lifts w f) (h' : 𝒞.Lifts w' f') : 𝒞.Lifts (w + w') (f + f') := by
  obtain ⟨g, rfl, e⟩ := h
  obtain ⟨g', rfl, e'⟩ := h'
  exact ⟨g + g', map_add .., by rw [WittVector.add_coeff_zero, map_add, map_add, e, e']⟩
theorem Lifts.mul (h : 𝒞.Lifts w f) (h' : 𝒞.Lifts w' f') : 𝒞.Lifts (w * w') (f * f') := by
  obtain ⟨g, rfl, e⟩ := h
  obtain ⟨g', rfl, e'⟩ := h'
  exact ⟨g * g', map_mul .., by rw [WittVector.mul_coeff_zero, map_mul, map_mul, e, e']⟩
theorem Lifts.sum {ι : Type} (s : Finset ι) {w : ι → 𝒞.W} {f : ι → A} (h : ∀ i ∈ s, 𝒞.Lifts (w i) (f i)) :
    𝒞.Lifts (∑ i ∈ s, w i) (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, map_zero _, by rw [Finset.sum_empty, WittVector.zero_coeff, map_zero, map_zero]⟩
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h i (Finset.mem_cons_self ..)).add (ih fun j hj => h j (Finset.mem_cons_of_mem hj))
theorem Lifts.smul (h : 𝒞.Lifts w f) (g : G) : 𝒞.Lifts (WittVector.map (𝒞.tiltAction g) w) (g • f) := by
  obtain ⟨u, rfl, e⟩ := h
  exact ⟨g • u, rfl, by rw [WittVector.map_coeff, coeff_tiltAction g e]⟩
theorem Lifts.exists_sub (h : 𝒞.Lifts w f) (h' : 𝒞.Lifts w' f') (near : ‖f - f'‖ ≤ 𝐪) :
    ∃ u v : 𝒞.W, w - w' = WittVector.map 𝒞.cT (WittVector.teichmuller p (pF p)) * u + p * v := by
  obtain ⟨g, rfl, e⟩ := h
  obtain ⟨g', rfl, e'⟩ := h'
  obtain ⟨v, hv, -⟩ := exists_eq_teichmuller_add (w - w')
  obtain ⟨z, hz⟩ := 𝒞.cT_pF_dvd_of_coeff_zero_eq_zero (a := (w - w').coeff 0) (by
    have : (w - w').coeff 0 = w.coeff 0 - w'.coeff 0 := map_sub (WittVector.constantCoeff : 𝒞.W →+* 𝒞.Tilt) w w'
    rw [this, map_sub, e, e', sub_eq_zero, mk_eq_mk]
    exact near)
  exact ⟨WittVector.teichmuller p z, v, by rw [WittVector.map_teichmuller, ← map_mul, ← hz]; exact hv⟩

end Cover

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
