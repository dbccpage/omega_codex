import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Steps

set_option autoImplicit false

noncomputable section

open TensorProduct PadicHodge PadicHodge.W Polynomial

namespace MainClauses.ArithmeticGeometry.Ring.WeakAdmissibilitySlopes

variable {p : ℕ} [Fact p.Prime]

theorem core (y : Z.TT p) (h0 : y ≠ 0) (hy : y ∈ Z.F0 p) (c : Qp p) (e : algClosureTensorMap Z.φT y = c • y) : ‖c‖ ≤ 1 := by
  classical
  by_contra! hc
  have c0 : c ≠ 0 := by rintro rfl; norm_num at hc
  refine h0 (Z.co_ext Z.q1 fun l => ?_)
  rw [map_zero]
  let z : Qp p → Z.B1 p := fun a => Z.co Z.q1 l (a • y)
  let i : AmaxWithCoefficients p ℤ_[p] →+* Z.B1 p := (bT p _).comp (mB p _)
  have inj : Function.Injective i := (bT_injective G.coef_padicInt₂).comp amax_to_bmaxPlus_injective
  have zφ : ∀ m a, Z.φT^[m] (z a) = z (c ^ m * a) := fun m a => by
    refine (Z.φm_co m l _).symm.trans (congrArg _ ?_)
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, map_smul, e, smul_smul]; congr 1; ring
  have zr : ∀ (r : ℤ_[p]) a, z (r • a) = algebraMap _ _ r * z a := fun r a => by
    rw [mul_comm, ← Z.co_mul]
    refine congrArg (Z.co Z.q1 l) ?_
    rw [smul_assoc, mul_comm, Algebra.smul_def r, Algebra.TensorProduct.algebraMap_apply']
  have iφ : ∀ (N m : ℕ) a, (p : Z.B1 p) ^ N * z a ∈ i.range → (p : Z.B1 p) ^ N * z (c ^ m * a) ∈ i.range := fun N m a h => by
    induction m with
    | zero => simpa using h
    | succ m ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨(mφ p _).M w, ?_⟩
      have := congrArg Z.φT hw
      rw [map_mul, map_pow, map_natCast, show Z.φT (z _) = _ from zφ 1 _, ← mul_assoc, ← pow_add, add_comm] at this
      rw [← this]
      exact ((Z.φT_b _).trans (congrArg _ (Mor.B_alg _ _))).symm
  have mono : ∀ (N j M : ℕ) a, N ≤ M → j ≤ M → (p : Z.B1 p) ^ N * z (c ^ j * a) ∈ i.range →
      (p : Z.B1 p) ^ M * z (c ^ M * a) ∈ i.range := fun N j M a h1 h2 h => by
    have := mul_mem (pow_mem (natCast_mem i.range p) (M - N)) (iφ N (M - j) _ h)
    rwa [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at this
  have all : ∀ a, ∃ M : ℕ, (p : Z.B1 p) ^ M * z (c ^ M * a) ∈ i.range := fun a => by
    obtain ⟨j, w, hw⟩ := Z.to_plus (y := z a) fun m => by
      rw [zφ]; exact Z.F0_iff.1 (by rw [Algebra.smul_def]; exact mul_mem (Z.F0_alg _) hy) l
    obtain ⟨N, u, hu⟩ := exists_p_pow_mul_eq_mB w
    refine ⟨max N j, mono N j _ a (le_max_left _ _) (le_max_right _ _) ⟨u, ?_⟩⟩
    rw [← zφ, hw, RingHom.comp_apply, ← hu, map_mul, map_pow, map_natCast]
  let E : PadicCoeffField p := IntermediateField.adjoin ℚ_[p] {c}
  have : FiniteDimensional ℚ_[p] E := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  have cE : c ∈ E := IntermediateField.mem_adjoin_simple_self _ _
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite ℤ_[p] (OE E)).fg_top
  choose M hM using all
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a : OE E, (p : Z.B1 p) ^ N * z (c ^ N * a) ∈ i.range := ⟨s.sup fun a => M a, fun a => by
    have ha : a ∈ Submodule.span ℤ_[p] (s : Set (OE E)) := hs ▸ trivial
    induction ha using Submodule.span_induction with
    | mem a h => exact mono _ _ _ _ (Finset.le_sup (f := fun a : OE E => M a) h) (Finset.le_sup (f := fun a : OE E => M a) h) (hM a)
    | zero => simp [z]
    | add a b _ _ h h' => simpa only [z, Subalgebra.coe_add, mul_add, add_smul, map_add] using add_mem h h'
    | smul r a _ h =>
      rw [Subalgebra.coe_smul, mul_smul_comm, zr, mul_left_comm]
      exact mul_mem ⟨aM p _ (iR p _ (algebraMap _ _ r)), rfl⟩ h⟩
  have p0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have dv : ∀ m : ℕ, ∃ w, i (p ^ m * w) = (p : Z.B1 p) ^ N * z 1 := fun m => by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖((p : Qp p) ^ m * c ^ N)⁻¹‖ hc
    obtain ⟨w, hw⟩ := iφ N k _ (hN ⟨((p : Qp p) ^ m * c ^ N)⁻¹ / c ^ k,
      div_mem (inv_mem (mul_mem (pow_mem (natCast_mem E p) _) (pow_mem cE _))) (pow_mem cE _), by
        rw [norm_div, norm_pow]; exact div_le_one_of_le₀ hk.le (by positivity)⟩)
    refine ⟨w, ?_⟩
    have := zr (p ^ m) (c ^ k * (c ^ N * (((p : Qp p) ^ m * c ^ N)⁻¹ / c ^ k)))
    rw [Algebra.smul_def, map_pow, map_natCast, map_pow, map_natCast] at this
    rw [map_mul, map_pow, map_natCast, hw, mul_left_comm, ← this]
    congr 2
    field_simp
  obtain ⟨w, hw⟩ := dv 0
  rw [M_haus (z := (p : AmaxWithCoefficients p ℤ_[p]) ^ 0 * w) fun m => let ⟨u, hu⟩ := dv m; ⟨u, inj (hw.trans hu.symm)⟩, map_zero] at hw
  have u : IsUnit (p : Z.B1 p) := by simpa using isUnit_p_bmaxPlusWithCoefficients.map (bT p ℤ_[p])
  simpa [z] using ((u.pow N).mul_right_eq_zero).1 hw.symm

variable (p)
abbrev S := Qp p ⊗[ℤ_[p]] Bst p
abbrev R := Qp p ⊗[ℤ_[p]] BdR p
def DeRhamPlusComponents : Subring (R p) := ⨅ δ, (dD p).range.comap (nz (fZ p) δ)
def oneTensorT : (R p)ˣ := Units.map (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p)).toRingHom.toMonoidHom (tU p)
def oneTensorHom : Qp p →+* R p := (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p)).toRingHom.comp (fZ p).toRingHom
variable {p}

theorem mem_R0 {x : R p} : x ∈ DeRhamPlusComponents p ↔ ∀ δ, nz (fZ p) δ x ∈ (dD p).range := by simp [DeRhamPlusComponents, Subring.mem_iInf]
theorem tR_pow (i : ℤ) : (oneTensorT p ^ i).val = 1 ⊗ₜ (tU p ^ i).val := by rw [oneTensorT, ← map_zpow]; rfl
theorem fR_apply (a : Qp p) : oneTensorHom p a = 1 ⊗ₜ fZ p a := rfl
theorem fR_mem (a : Qp p) : oneTensorHom p a ∈ DeRhamPlusComponents p := mem_R0.2 fun δ => ⟨G.fD p a, by rw [fR_apply, nz_tmul, map_one, map_one, one_mul]; rfl⟩
theorem alg_mem (a : Qp p) : algebraMap _ _ a ∈ DeRhamPlusComponents p := mem_R0.2 fun δ => ⟨G.fD p (δ a), (nz_alg (fZ p) δ a).symm⟩

theorem key (w : St_words p) (y : S p) (h0 : coeffTensorMap _ (semistableRingToDeRhamRing p) y ≠ 0) (c d : Qp p) (eφ : coeffTensorMap _ φS y = c • y)
    (eN : BstMonodromy.baseChange _ y = d • y) (h : ℤ) (hy : (oneTensorT p ^ (-h)).val * coeffTensorMap _ (semistableRingToDeRhamRing p) y ∈ DeRhamPlusComponents p) : ‖c‖ ≤ (p : ℝ) ^ (-h) := by
  have ev : ∀ y, Z.evX (coeffTensorMap _ Z.κT) (1 ⊗ₜ dD p (logPFlatDivP p)) (Z.ΨX y) = coeffTensorMap _ (semistableRingToDeRhamRing p) y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b h h' => simp only [map_add, h, h']
    | tmul a b =>
      rw [Z.ΨX_tmul, map_mul, AlgHom.commutes]
      have : Z.evX (coeffTensorMap _ Z.κT) (1 ⊗ₜ dD p (logPFlatDivP p)) (b.map (Algebra.TensorProduct.includeRight.comp (βT ℤ_[p])).toRingHom) =
          (1 : Qp p) ⊗ₜ semistableRingToDeRhamRing p b := by
        induction b using Polynomial.induction_on with
        | C a => simp [coeffTensorMap, semistableRingToDeRhamRing, crisToDeRham]
        | add a b h h' => rw [Polynomial.map_add, map_add, map_add, tmul_add, h, h']
        | monomial k a h =>
          rw [pow_succ, ← mul_assoc, Polynomial.map_mul, map_mul, h, map_mul _ _ X, map_X, Z.evalAlgHom_X]
          simp [semistableRingToDeRhamRing]
      rw [this]; simp [coeffTensorMap]
  have P0 : Z.ΨX y ≠ 0 := fun e => h0 (by rw [← ev, e, map_zero])
  have e1 := Z.ΨX_N y
  rw [eN, map_smul] at e1
  have d0 : d = 0 := by
    by_contra d0
    have : Z.ΨX y = d⁻¹ • -derivative (Z.ΨX y) := by rw [← e1, inv_smul_smul₀ d0]
    have h2 := degree_smul_le d⁻¹ (-derivative (Z.ΨX y))
    rw [← this, degree_neg] at h2
    exact (degree_derivative_lt P0).not_ge h2
  have : IsAddTorsionFree (Z.TT p) := .of_isTorsionFree (Qp p) _
  obtain ⟨x, hx⟩ : ∃ x, Z.ΨX y = C x := ⟨_, eq_C_of_derivative_eq_zero (by simpa [d0] using e1.symm)⟩
  have e2 : algClosureTensorMap Z.φT x = c • x := C_injective (by rw [← Z.φX_C, ← hx, ← Z.ΨX_φ, w.inducedMapEq, eφ, map_smul, hx, smul_C])
  have e3 : coeffTensorMap _ Z.κT x = coeffTensorMap _ (semistableRingToDeRhamRing p) y := by rw [← ev, hx, Z.evalAlgHom_C]
  have p0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t1 : Units.map (algClosureTensorMap (Z.φT (p := p))).toRingHom.toMonoidHom (Z.tT p) =
      Units.map (algebraMap (Qp p) (Z.TT p)).toMonoidHom (Units.mk0 _ p0) * Z.tT p := Units.ext (by simpa using Z.tT_φ)
  have t2 : algClosureTensorMap Z.φT (Z.tT p ^ (-h)).val = (p : Qp p) ^ (-h) • (Z.tT p ^ (-h)).val := by
    have := congrArg (fun u => (u ^ (-h)).val) t1
    simp only [mul_zpow, ← map_zpow, Units.val_mul, Units.coe_map, Units.val_zpow_eq_zpow_val, Units.val_mk0] at this
    rw [Algebra.smul_def]; exact this
  have t3 : Units.map (coeffTensorMap (Qp p) Z.κT).toRingHom.toMonoidHom (Z.tT p) = oneTensorT p :=
    Units.ext (by simp [Z.tT_val, coeffTensorMap, Z.κT_t, oneTensorT])
  have t4 : coeffTensorMap (Qp p) Z.κT (Z.tT p ^ (-h)).val = (oneTensorT p ^ (-h)).val := by rw [← t3, ← map_zpow]; rfl
  have := core ((Z.tT p ^ (-h)).val * x) (fun e => P0 (by rw [hx, (Units.mul_right_eq_zero _).1 e, map_zero]))
    (Z.mem_F0.2 fun δ => by
      have := mem_R0.1 hy δ
      rwa [← t4, ← e3, ← map_mul] at this) ((p : Qp p) ^ (-h) * c) (by rw [map_mul, t2, e2, smul_mul_smul_comm])
  have np : ‖(p : Qp p)‖ = (p : ℝ)⁻¹ := by
    rw [← Padic.norm_p, ← PadicAlgCl.norm_extends p]; simp
  have pp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [norm_mul, norm_zpow, np, inv_zpow, inv_mul_le_iff₀ (zpow_pos pp _), mul_one] at this
  exact this

theorem fil_mul {i j : ℤ} {x y : BdR p} (hx : x ∈ deRhamFiltration p i) (hy : y ∈ deRhamFiltration p j) : x * y ∈ deRhamFiltration p (i + j) := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  exact ⟨x * y, by rw [zpow_add, map_mul, Units.val_mul]; ring⟩

theorem fil_anti : Antitone (deRhamFiltration p) := fun i j h => by
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, rfl⟩ := Int.le.dest h
  exact ⟨tD p ^ k * x, by rw [zpow_add, zpow_natCast, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc]; rfl⟩

theorem fil_act (g : Γ p) {i : ℤ} {x : BdR p} (hx : x ∈ deRhamFiltration p i) : σD g x ∈ deRhamFiltration p i := by
  obtain ⟨x, rfl⟩ := hx
  have t1 : Units.map (σD g).toRingHom.toMonoidHom (tU p) = Units.map (fZ p).toRingHom.toMonoidHom (epsL g) * tU p :=
    Units.ext ((sD_d g _).trans (by rw [galois_tBdRPlus, map_mul]; rfl))
  have := congrArg (fun u => (u ^ i).val) t1
  simp only [mul_zpow, ← map_zpow, Units.val_mul, Units.coe_map] at this
  refine ⟨G.fD p (epsL g ^ i).val * σDp g x, ?_⟩
  rw [map_mul, map_mul, sD_d, show σD g _ = _ from this, mul_left_comm, mul_assoc]
  rfl

theorem ind {i : ℤ} (P : R p → Prop) (h0 : P 0) (h1 : ∀ x y, P x → P y → P (x + y)) (h2 : ∀ a, ∀ c ∈ deRhamFiltration p i, P (a ⊗ₜ c)) {x : R p}
    (hx : x ∈ (deRhamFiltration p i).baseChange (Qp p)) : P x := by
  obtain ⟨y, rfl⟩ := hx
  induction y using TensorProduct.induction_on with
  | zero => simpa using h0
  | add a b h h' => simpa using h1 _ _ h h'
  | tmul a b => exact h2 a b b.2

theorem norm_mem (g : Γ p) {i : ℤ} {x : R p} (hx : x ∈ (deRhamFiltration p i).baseChange (Qp p)) :
    (oneTensorT p ^ (-i)).val * coeffTensorMap _ (σD g) x ∈ DeRhamPlusComponents p := by
  refine ind (fun x => (oneTensorT p ^ (-i)).val * coeffTensorMap _ (σD g) x ∈ DeRhamPlusComponents p) (by simp) (fun x y h h' => ?_) (fun a c hc => ?_) hx
  · simpa only [map_add, mul_add] using add_mem h h'
  · obtain ⟨y, hy⟩ := fil_act g hc
    refine mem_R0.2 fun δ => ⟨G.fD p (δ a) * y, ?_⟩
    rw [tR_pow, show coeffTensorMap _ (σD g) (a ⊗ₜ c) = a ⊗ₜ σD g c from rfl, Algebra.TensorProduct.tmul_mul_tmul, nz_tmul, hy, ← mul_assoc _ _ (algebraMap _ _ y),
      ← Units.val_mul, ← zpow_add, one_mul, map_mul]
    simp; rfl

theorem fR_mul (b : Qp p) {i : ℤ} {x : R p} (hx : x ∈ (deRhamFiltration p i).baseChange (Qp p)) : oneTensorHom p b * x ∈ (deRhamFiltration p i).baseChange (Qp p) := by
  refine ind (fun x => oneTensorHom p b * x ∈ (deRhamFiltration p i).baseChange (Qp p)) (by simp) (fun x y h h' => ?_) (fun a c hc => ?_) hx
  · simpa only [mul_add] using add_mem h h'
  · rw [fR_apply, Algebra.TensorProduct.tmul_mul_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ (zero_add i ▸ fil_mul ⟨G.fD p b, by simp; rfl⟩ hc)

variable {n : ℕ}

theorem base_anti : Antitone fun i => (deRhamFiltration p i).baseChange (Qp p) := fun _ _ h => Submodule.baseChange_mono _ (fil_anti h)

theorem Fil_anti : Antitone (DeRhamFiltrationTensor p (Qp p) n) := fun _ _ h => Submodule.pi_mono fun _ _ => base_anti h

theorem Fil_all (x : Fin n → R p) : ∃ i, x ∈ DeRhamFiltrationTensor p (Qp p) n i := by
  have : ∀ x : R p, ∃ k : ℕ, x ∈ (deRhamFiltration p (-k)).baseChange (Qp p) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_mem _⟩
    | add a b h h' =>
      obtain ⟨k, h⟩ := h
      obtain ⟨l, h'⟩ := h'
      exact ⟨k + l, add_mem (base_anti (by omega) h) (base_anti (by omega) h')⟩
    | tmul a b =>
      obtain ⟨k, y, hy⟩ := D_rep b
      refine ⟨k, Submodule.tmul_mem_baseChange_of_mem _ ⟨y, ?_⟩⟩
      rw [show algebraMap _ _ y = _ from hy, ← Units.val_pow_eq_pow_val, zpow_neg, zpow_natCast, Units.inv_mul_cancel_left]
  choose k hk using this
  exact ⟨-(Finset.univ.sup fun r => k (x r) : ℕ), fun r _ =>
    base_anti (neg_le_neg (Nat.cast_le.2 (Finset.le_sup (f := fun r => k (x r)) (Finset.mem_univ r)))) (hk _)⟩

theorem Fil_sep (l : Laws p) (x : Fin n → R p) (h : ∀ i, x ∈ DeRhamFiltrationTensor p (Qp p) n i) : x = 0 := by
  ext r : 1
  refine (nz_spec (fZ p)).1 _ _ fun δ => ?_
  have e : coeffTensorMap _ (σD 1) (x r) = x r := by
    rw [show σD (1 : Γ p) = AlgHom.id _ _ from AlgHom.ext l.action_deRham.1]; simp [coeffTensorMap]
  have k : ∀ m : ℕ, ∃ y, dD p (tD p ^ m * y) = nz (fZ p) δ (x r) := fun m => by
    obtain ⟨y, hy⟩ := mem_R0.1 (norm_mem 1 (h m r trivial)) δ
    refine ⟨y, ?_⟩
    rw [map_mul, hy, e, map_mul, tR_pow, nz_tmul, map_pow, ← tUnit_bdR_val, ← Units.val_pow_eq_pow_val, map_one, map_one, one_mul,
      zpow_neg, zpow_natCast, Units.mul_inv_cancel_left]
  obtain ⟨y, hy⟩ := k 0
  obtain ⟨-, hc, -, -, hk, -, ht⟩ := l.deRham
  rw [hk, ← dD_injective (tUnit_bdR_val.symm.trans ht)] at hc
  have : tD p ^ 0 * y = 0 := hc.toIsHausdorff.haus _ fun m => by
    obtain ⟨u, hu⟩ := k m
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨u, dD_injective (hy.trans hu.symm)⟩
  rw [← hy, this]; simp

end MainClauses.ArithmeticGeometry.Ring.WeakAdmissibilitySlopes
