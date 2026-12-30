import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Degree
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Global
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Torus
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Unipotent

open Filter MeasureTheory MulAction

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n N N' m m' : ℕ} {β β' : Place K → Fin n → ℂ} {φ : G K n → ℂ}
  {v : Place K}

theorem IsForm.of_dvd (h : IsForm N β φ) (d : N ∣ N') : IsForm N' β φ :=
  { h with eigen := fun v hv => h.eigen v fun k => hv (Hecke.divides_of_dvd k d) }

theorem IsForm.const_mul (h : IsForm N β φ) (c : ℂ) : IsForm N β fun g => c * φ g where
  continuous := continuous_const.mul h.continuous
  automorphic γ g := congrArg _ (h.automorphic γ g)
  cuspidal k a b := funext fun g => (integral_const_mul _ _).trans (mul_eq_zero_of_right _ (congrFun (h.cuspidal k a b) g))
  central z := (h.central z).imp fun _ k => ⟨k.1, fun g => by rw [k.2, mul_left_comm]⟩
  eigen v hv := ⟨fun k hk g => by rw [(h.eigen v hv).1 k hk], fun ϖ u i hi g => by
    rw [mul_left_comm, ← (h.eigen v hv).2 ϖ u i hi, heckeAt, heckeAt, mul_finsum_mem]⟩

theorem IsForm.mul_right (h : IsForm N β φ) {y : G K n} (hy : y ∈ Hecke.unitsOff K n N) : IsForm N β fun g => φ (g * y) where
  continuous := h.continuous.comp (continuous_mul_const y)
  automorphic γ g := by simp only [mul_assoc, h.automorphic γ]
  cuspidal k a b := funext fun g => by
    simpa only [constantTerm, mul_assoc, Pi.zero_apply] using congrFun (h.cuspidal k a b) (g * y)
  central z := (h.central z).imp fun _ k => ⟨k.1, fun g => by rw [mul_assoc, k.2]⟩
  eigen v hv :=
    have sph : Hecke.IsSpherical N φ := fun v hv => (h.eigen v hv).1
    ⟨sph.right hy v hv, fun ϖ u i hi g => by
      rw [← (h.eigen v hv).2 ϖ u i hi, Hecke.heckeAt_eq, Hecke.heckeAt_eq,
        Hecke.act_right (Hecke.push_mem_algebra hv (Hecke.doubleCoset_mem _)) sph hy]⟩

private theorem complexity (form : IsForm N β φ) (pos : 0 < N') (d : N ∣ N') (osc : HasOscillation N' m 1 φ) {g : G K n}
    (big : 1 ≤ N * ‖φ g‖) : HasComplexity N' m β :=
  ⟨φ, form.of_dvd d, osc, g, big.trans (by gcongr; exact Nat.le_of_dvd pos d)⟩

theorem HasComplexity.mono (h : HasComplexity N m β) (pos : 0 < N') (d : N ∣ N') (le : m' ≤ m) :
    HasComplexity N' m' β :=
  let ⟨_, form, osc, _, big⟩ := h
  complexity form pos d ((osc.of_le le).of_dvd d pos) big

theorem HasComplexity.congr (h : HasComplexity N m β) (eq : ∀ v, ¬Divides v N → β' v = β v) :
    HasComplexity N m β' :=
  h.imp fun _ k => ⟨{ k.1 with eigen := fun v hv => eq v hv ▸ k.1.eigen v hv }, k.2⟩

section

variable {R : Type} [CommRing R]

private theorem dia_top_eq_scalar (z : Rˣ) : RamanujanSelberg.blockScalarDiagonal n z = Matrix.GeneralLinearGroup.scalar (Fin n) z :=
  Units.ext (by simp [RamanujanSelberg.blockScalarDiagonal])

private theorem scalar_comm (z : Rˣ) (g : GL (Fin n) R) : RamanujanSelberg.blockScalarDiagonal n z * g = g * RamanujanSelberg.blockScalarDiagonal n z := by
  rw [dia_top_eq_scalar]; exact Units.ext (Matrix.scalar_commute z.val (fun _ => .all ..) g.val)

private theorem dual_diagonal_eq_inv (i : ℕ) (z : Rˣ) : dual (RamanujanSelberg.blockScalarDiagonal i z : GL (Fin n) R) = (RamanujanSelberg.blockScalarDiagonal i z)⁻¹ :=
  Units.ext (Matrix.diagonal_transpose _)

variable (R n) in
private def reversal : GL (Fin n) R :=
  have h : (Matrix.of fun i j : Fin n => if i.rev = j then (1 : R) else 0) *
      (Matrix.of fun i j : Fin n => if i.rev = j then (1 : R) else 0) = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul]; simp [Matrix.one_apply]
  ⟨_, _, h, h⟩

private theorem map_reversal {S : Type} [CommRing S] (f : R →+* S) :
    Matrix.GeneralLinearGroup.map f (reversal n R) = reversal n S := by
  ext i j; simp [reversal]

private theorem reversal_mul {g h : GL (Fin n) R} (e : ∀ i j, g.val i.rev j.rev = h.val i j) :
    reversal n R * g = h * reversal n R := by
  ext i j
  simp only [Units.val_mul, reversal, Matrix.mul_apply, Matrix.of_apply, Fin.rev_eq_iff (j := j)]
  simp [← e]

end

private theorem spherical_out {b : Fin n → ℂ} (h : IsEigenAt v b φ) (g : G K n) (x : Hecke.Local v n) :
    φ (g * single v (x : _ ⧸ RamanujanSelberg.KO v n).out) = φ (g * single v x) := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) x
  rw [e, map_mul, ← mul_assoc, h.1 k k.2]

private theorem eigen_centre {b : Fin n → ℂ} (h : IsEigenAt v b φ) {ϖ} (u : RamanujanSelberg.Unif v ϖ) (g : G K n) :
    φ (g * single v (RamanujanSelberg.blockScalarDiagonal n ϖ)) = (∏ i, b i) * φ g := by
  have one : orbit (RamanujanSelberg.KO v n) ((RamanujanSelberg.blockScalarDiagonal n ϖ : Hecke.Local v n) : _ ⧸ RamanujanSelberg.KO v n) = {↑(RamanujanSelberg.blockScalarDiagonal n ϖ : Hecke.Local v n)} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨mem_orbit_self _, Set.forall_mem_range.2 fun k =>
      (congrArg QuotientGroup.mk (scalar_comm ϖ k.1).symm).trans (QuotientGroup.mk_mul_of_mem _ k.2)⟩
  have top : Finset.powersetCard n (.univ : Finset (Fin n)) = {.univ} := by
    simpa using Finset.powersetCard_self (.univ : Finset (Fin n))
  have := h.2 ϖ u n le_rfl g
  rw [heckeAt, one, finsum_mem_singleton, spherical_out h, Finset.esymm_map_val, top] at this
  simpa using this

theorem HasComplexity.norm_prod (h : HasComplexity N m β) {v : Place K} (hv : ¬Divides v N) : ‖∏ i, β v i‖ = 1 := by
  obtain ⟨φ, form, osc, g, big⟩ := h
  have pos : 0 < ⨆ g, ‖φ g‖ := (pos_of_mul_pos_right (one_pos.trans_le big) N.cast_nonneg).trans_le
    (le_ciSup ⟨1, Set.forall_mem_range.2 osc.norm_le⟩ g)
  rw [← mul_eq_right₀ pos.ne', Real.mul_iSup_of_nonneg (norm_nonneg _)]
  simp only [← norm_mul, ← eigen_centre (form.eigen v hv) (Hecke.unif_unif v)]
  exact (mul_right_surjective _).iSup_comp fun g => ‖φ g‖

theorem HasComplexity.parameter_ne_zero (h : HasComplexity N m β) (hv : ¬Divides v N) (i : Fin n) : β v i ≠ 0 :=
  Finset.prod_ne_zero_iff.1 (norm_ne_zero_iff.1 ((h.norm_prod hv).trans_ne one_ne_zero)) i (Finset.mem_univ i)

private theorem esymm_inv {b : Fin n → ℂ} (ne : ∀ i, b i ≠ 0) {i : ℕ} (hi : i ≤ n) :
    (Finset.univ.val.map b).esymm (n - i) = (Finset.univ.val.map b⁻¹).esymm i * ∏ j, b j := by
  rw [Finset.esymm_map_val, Finset.esymm_map_val, Finset.sum_mul]
  refine Finset.sum_bijective _ compl_bijective (fun s => ?_) fun s _ => ?_
  · have := s.card_le_univ
    simp only [Finset.mem_powersetCard_univ, Finset.card_compl, Fintype.card_fin] at this ⊢
    omega
  · rw [← Finset.prod_compl_mul_prod s, ← mul_assoc, ← Finset.prod_mul_distrib]; simp [ne]

private theorem eigen_dual {b : Fin n → ℂ} (h : IsEigenAt v b φ) (ne : ∀ i, b i ≠ 0) :
    IsEigenAt v b⁻¹ fun g => φ (dual g) := by
  refine ⟨fun k hk g => by rw [map_mul, Hecke.dual_single, h.1 _ (Hecke.dual_mem_maximalCompact₂ hk)], fun ϖ u i hi g => ?_⟩
  let Θ (c : Hecke.Local v n ⧸ RamanujanSelberg.KO v n) : Hecke.Local v n ⧸ RamanujanSelberg.KO v n := QuotientGroup.mk (RamanujanSelberg.blockScalarDiagonal n ϖ * dual c.out)
  have mk (x : Hecke.Local v n) : Θ x = QuotientGroup.mk (RamanujanSelberg.blockScalarDiagonal n ϖ * dual x) := by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) x
    simp only [Θ, e, map_mul, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ (Hecke.dual_mem_maximalCompact₂ k.2)]
  have inv (c) : Θ (Θ c) = c := QuotientGroup.induction_on c fun x => by
    rw [mk x, mk, map_mul, dual_diagonal_eq_inv, dual_dual, mul_inv_cancel_left]
  have rev : reversal n _ ∈ RamanujanSelberg.KO v n := ⟨_, map_reversal _⟩
  have maps {i j} (e : i + j = n) : Set.MapsTo Θ (orbit (RamanujanSelberg.KO v n) ↑(RamanujanSelberg.blockScalarDiagonal i ϖ : Hecke.Local v n))
      (orbit (RamanujanSelberg.KO v n) ↑(RamanujanSelberg.blockScalarDiagonal j ϖ : Hecke.Local v n)) := by
    rintro _ ⟨k, rfl⟩
    have swap : reversal n _ * RamanujanSelberg.blockScalarDiagonal j ϖ = RamanujanSelberg.blockScalarDiagonal n ϖ * (RamanujanSelberg.blockScalarDiagonal i ϖ)⁻¹ * reversal n _ := reversal_mul fun a b => by
      simp only [RamanujanSelberg.blockScalarDiagonal, Units.val_mul, Units.inv_mk, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Fin.rev_inj,
        Fin.val_rev]
      split_ifs <;> first | omega | simp
    refine ⟨⟨_, mul_mem (Hecke.dual_mem_maximalCompact₂ k.2) rev⟩, Eq.trans ?_ (mk (k.1 * RamanujanSelberg.blockScalarDiagonal i ϖ)).symm⟩
    change QuotientGroup.mk (dual k.1 * reversal n _ * RamanujanSelberg.blockScalarDiagonal j ϖ) = _
    rw [mul_assoc, swap, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ rev, map_mul, dual_diagonal_eq_inv, ← mul_assoc, ← mul_assoc,
      scalar_comm ϖ (dual k.1)]
  obtain ⟨y, hy⟩ : ∃ y, dual g = y * single v (RamanujanSelberg.blockScalarDiagonal n ϖ) := ⟨_, (inv_mul_cancel_right ..).symm⟩
  calc _ = heckeAt v (RamanujanSelberg.blockScalarDiagonal (n - i) ϖ) φ y := finsum_mem_eq_of_bijOn Θ
        (Set.InvOn.bijOn ⟨fun c _ => inv c, fun c _ => inv c⟩ (maps (by omega)) (maps (by omega))) fun c _ => by
          simp only [Θ, spherical_out h, map_mul, hy, Hecke.dual_single, mul_assoc]
    _ = _ := by
      rw [h.2 ϖ u _ (n.sub_le i), hy, eigen_centre h u, esymm_inv ne hi, Nat.sub_sub_self hi]; ring

private theorem constantTerm_dual (aut : IsAutomorphic φ) (cont : Continuous φ) {k : ℕ} (g : G K n) :
    constantTerm k (fun g => φ (dual g)) g = constantTerm (n - k) φ (reversal n _ * dual g) := by
  have swap (x : Fin n → Fin n → Adele K) :
      reversal n _ * dual (radical k x) = radical (n - k) (fun i j => -x j.rev i.rev) * reversal n _ :=
    reversal_mul fun i j => by
      rw [val_dual, inv_eq_of_mul_eq_one_right (b := radical k (-x)) (by rw [← radical_add, add_neg_cancel, radical_zero])]
      simp only [Matrix.transpose_apply, val_radical, Matrix.add_apply, cornerBlock, Matrix.of_apply, Matrix.one_apply,
        Fin.rev_inj, Fin.val_rev]
      exact congrArg₂ _ (if_congr eq_comm rfl rfl) (if_congr (by omega) rfl rfl)
  refine Eq.trans ?_ ((isTorus_matrix K n).integral_comp (isTorus_matrix K n) (φ := fun x i j => -x j.rev i.rev)
    (by fun_prop) (fun x y => funext₂ fun _ _ => neg_add ..) (Function.Involutive.surjective fun x => by simp)
    (fun q => ⟨fun i j => -q j.rev i.rev, by simp⟩) (by fun_prop) fun q x => ?_)
  · refine integral_congr_ae (.of_forall fun x => (aut (reversal n K) _).symm.trans ?_)
    simp only [rat, map_reversal, map_mul, ← mul_assoc, swap]
  · rw [radical_add, ← map_radical, mul_assoc]; exact aut _ _

theorem IsForm.comp_dual (h : IsForm N β φ) (ne : ∀ v, ¬Divides v N → ∀ i, β v i ≠ 0) :
    IsForm N β⁻¹ fun g => φ (dual g) where
  continuous := h.continuous.comp <| Units.continuous_iff.2
    ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
  automorphic γ g := by simp only [map_mul, dual_rat, h.automorphic _ _]
  cuspidal k a b := funext fun g => by
    rw [constantTerm_dual h.automorphic h.continuous, h.cuspidal _ (by omega) (by omega)]; rfl
  central z := (h.central z⁻¹).imp fun _ k => ⟨k.1, fun g => by rw [← k.2, map_mul, map_inv, ← dia_top_eq_scalar, dual_diagonal_eq_inv]⟩
  eigen v hv := eigen_dual (h.eigen v hv) (ne v hv)

private theorem degree_orbit {ϖ} (u : RamanujanSelberg.Unif v ϖ) {i : ℕ} (hi : i ≤ n) {c : Hecke.Local v n ⧸ RamanujanSelberg.KO v n}
    (hc : c ∈ orbit (RamanujanSelberg.KO v n) ↑(RamanujanSelberg.blockScalarDiagonal i ϖ : Hecke.Local v n)) : degree (single v c.out) = i * Real.log (RamanujanSelberg.q v) := by
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨k', e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) (k.1 * RamanujanSelberg.blockScalarDiagonal i ϖ)
  have ord : Hecke.order (RamanujanSelberg.blockScalarDiagonal i ϖ : Hecke.Local v n) = i := by
    simp [Hecke.order, RamanujanSelberg.blockScalarDiagonal, Finset.prod_ite, Fin.card_filter_val_lt, hi, show Valued.v ϖ.val = _ from u]
  refine (congrArg (fun x => degree (single v x)) e).trans ?_
  rw [Hecke.degree_single]
  simp [ord, (Hecke.mem_maximalCompact_iff_order_eq_zero.1 k.2).2, (Hecke.mem_maximalCompact_iff_order_eq_zero.1 k'.2).2]

theorem IsForm.twist (h : IsForm N β φ) {s : ℂ} (hs : s.re = 0) :
    IsForm N (fun v i => Complex.exp (s * Real.log (RamanujanSelberg.q v)) * β v i) fun g => Complex.exp (s * degree g) * φ g where
  continuous := by have := h.continuous; fun_prop
  automorphic γ g := by simp [h.automorphic γ g]
  cuspidal k a b := funext fun g => by
    simpa [constantTerm, integral_const_mul] using congrFun (h.cuspidal k a b) g
  central z := by
    obtain ⟨c, one, hc⟩ := h.central z
    refine ⟨Complex.exp (s * degree (Matrix.GeneralLinearGroup.scalar (Fin n) z)) * c,
      by simp [Complex.norm_exp, hs, one], fun g => ?_⟩
    rw [hc, degree_mul, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
  eigen v hv := by
    refine ⟨fun k hk g => congrArg₂ _ (Hecke.isSpherical_degree (fun t => Complex.exp (s * t)) v hv k hk g)
      ((h.eigen v hv).1 k hk g), fun ϖ u i hi g => ?_⟩
    calc _ = Complex.exp (s * degree g) * Complex.exp (s * Real.log (RamanujanSelberg.q v)) ^ i * heckeAt v (RamanujanSelberg.blockScalarDiagonal i ϖ) φ g := by
          rw [heckeAt, heckeAt, mul_finsum_mem]
          refine finsum_mem_congr rfl fun c hc => ?_
          rw [degree_mul, degree_orbit u hi hc, ← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 2; push_cast; ring
      _ = _ := by
          have := Multiset.pow_smul_esymm (Complex.exp (s * Real.log (RamanujanSelberg.q v))) i (Finset.univ.val.map (β v))
          simp only [Multiset.map_map, Function.comp_def, smul_eq_mul] at this
          rw [(h.eigen v hv).2 ϖ u i hi, ← this]; ring

variable (K n)

theorem exists_hasComplexity_inv : ∃ c > 0, ∀ m, ∀ᶠ N : ℕ in atTop, ∀ β : Place K → Fin n → ℂ,
    HasComplexity N m β → HasComplexity (N ^ c) m β⁻¹ := by
  refine ⟨2, two_pos, fun m => (eventually_ge_atTop (2 * n + 2)).mono fun N le β h => ?_⟩
  obtain ⟨φ, form, osc, g, big⟩ := id h
  have pos : 0 < N := by omega
  rw [sq]
  exact complexity (form.comp_dual fun _ => h.parameter_ne_zero) (mul_pos pos pos) (dvd_mul_right ..) (osc.dual pos le)
    (g := dual g) (by rwa [dual_dual])

theorem exists_hasComplexity_twist : ∃ c > 0, ∀ m, ∀ᶠ N : ℕ in atTop, ∀ β : Place K → Fin n → ℂ,
    HasComplexity N m β → ∀ t : ℝ, |t| ≤ N →
      HasComplexity (N ^ c) m fun v i => Complex.exp (-(t * Complex.I) * Real.log (RamanujanSelberg.q v)) * β v i := by
  refine ⟨3, three_pos, fun m => ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (3 ^ m),
    eventually_abs_degree_near_le (K := K) (n := n) one_pos] with N pos le slow β ⟨φ, form, osc, g, big⟩ t ht
  have derivs (s : ℂ) (i : ℕ) :
      iteratedDeriv i (fun x : ℝ => Complex.exp (s * x)) = fun x : ℝ => s ^ i * Complex.exp (s * x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      ext x
      rw [iteratedDeriv_succ, ih, ((((hasDerivAt_id' (x : ℂ)).const_mul s).cexp.const_mul (s ^ i)).comp_ofReal).deriv]
      ring
  have d := dvd_pow_self N two_ne_zero
  have wave : HasOscillation (N ^ 2) m 1 fun g : G K n => Complex.exp (-(t * Complex.I) * degree g) :=
    oscillation_comp_degree (χ := fun x => Complex.exp (-(t * Complex.I) * x))
      (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp (abs_nonneg t)
      (fun i _ x => by rw [derivs]; simp [Complex.norm_exp]) fun u hu => by
        grw [ht, slow u (near_anti d (by positivity) hu)]; push_cast; linarith
  exact complexity (form.twist (by simp)) (by positivity) (dvd_pow_self N three_ne_zero)
    ((wave.mul_of_le (osc.of_dvd d (by positivity)) (by positivity) le).mono (by simp)) (g := g)
    (by simpa [Complex.norm_exp] using big)

end FontaineMazurTheory.Automorphy
