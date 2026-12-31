import Gln.GaussianModel.SteinbergForms.Local.UniformLimits
import Gln.GaussianModel.SteinbergForms.Leaf.Periods
import Gln.GaussianModel.SteinbergForms.Leaf.Contact

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Set Topology Matrix
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {n : ℕ} (z : Shtuka Cl n) (x : Pt (Fin n)) (v : Fin n → ℚ_[ℓ]) (b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) {Y : Set (Shtuka Cl n)} {ε δ r R s : ℝ}

def columnSpanMap : (Fin n → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Pt (Fin n) := z.up.transpose.site

theorem columnCombination_apply (i) : columnSpanMap z v i = ∑ j, v j • up (z.entry i j) := Shtuka.site_apply ..

def wedge (i i' j : Fin n) : ℂ_[ℓ] := toC (z.log i j) * log (x i') - toC (z.log i' j) * log (x i)

def cofactorNumerator : Fin n → Curve := z.mat.adjugate *ᵥ fun i => fn (x i)

theorem toC_smul (c : ℚ_[ℓ]) (a : Cl) : toC (c • a) = c • toC a := (toC (K := Cl)).toLinearMap.map_smul c a

theorem wedge_sub (y i i' j) : wedge z (x - y) i i' j = wedge z x i i' j - wedge z y i i' j := by simp [wedge]; ring
theorem cofactorNumerator_sub (y j) : cofactorNumerator z (x - y) j = cofactorNumerator z x j - cofactorNumerator z y j := by simp [cofactorNumerator, mulVec, dotProduct, mul_sub]

@[simp] theorem wedge_columnCombination (i i' j) : wedge z (columnSpanMap z v) i i' j = 0 := by
  simp only [wedge, columnCombination_apply, map_sum, map_smul, log_up, Finset.mul_sum, mul_smul_comm, ← map_mul, Shtuka.log, sub_eq_zero, z.minor i i' j, mul_comm (log (z.entry i' j))]

theorem cofactorNumerator_columnCombination (j) : cofactorNumerator z (columnSpanMap z v) j = z.mat.det * algebraMap _ _ (v j) := by
  have : (fun i => fn (columnSpanMap z v i)) = z.mat *ᵥ fun j => algebraMap _ _ (v j) := by
    ext i; simp [columnCombination_apply, mulVec, dotProduct, Shtuka.mat, Algebra.smul_def, mul_comm]
  simp [cofactorNumerator, this, adjugate_mul, smul_mulVec]

theorem columnCombination_smul : columnSpanMap (b • z) v = act b (columnSpanMap z v) := funext fun i => by
  simp only [columnCombination_apply, act_apply, Shtuka.entry_smul, Shtuka.site_apply, map_sum, map_smul, Finset.smul_sum, smul_comm (v _)]; exact Finset.sum_comm

theorem columnCombination_translate : columnSpanMap (z.translate b) v = columnSpanMap z (b *ᵥ v) := funext fun i => by
  simp only [columnCombination_apply, Shtuka.entry_translate, map_sum, map_smul, Finset.smul_sum, mulVec, dotProduct, Finset.sum_smul, smul_comm (v _), mul_smul]
  exact Finset.sum_comm

theorem wedge_smul (i i' j) : wedge (b • z) (act b x) i i' j = ∑ k, ∑ l, (b i k * b i' l) • wedge z x k l j := by
  simp only [wedge, act_apply, Shtuka.log, Shtuka.entry_smul, Shtuka.site_apply, map_sum, map_smul, toC_smul, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
  rw [sub_right_inj, Finset.sum_comm]; exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by rw [mul_comm (b i _)]

theorem cofactorNumerator_smul (j) : cofactorNumerator (b • z) (act b x) j = b.det • cofactorNumerator z x j := by
  let B := (algebraMap ℚ_[ℓ] Curve).mapMatrix b
  have a : (b • z).mat = B * z.mat := by ext i j; simp [B, Shtuka.mat, Shtuka.entry_smul, Shtuka.site_apply, Matrix.mul_apply, Algebra.smul_def]
  have c : (fun i => fn (act b x i)) = B *ᵥ fun i => fn (x i) := by ext i; simp [B, act_apply, mulVec, dotProduct, Algebra.smul_def]
  rw [cofactorNumerator, a, c, adjugate_mul_distrib, mulVec_mulVec, Matrix.mul_assoc, adjugate_mul, ← RingHom.map_det]; simp [smul_mulVec, cofactorNumerator]

theorem frob_cofactorNumerator (j) : (cofactorNumerator z x j).frob = (ℓ : ℚ_[ℓ]) ^ n • cofactorNumerator z x j := by
  rw [cofactorNumerator, ← cramer_eq_adjugate_mulVec, cramer_apply, AlgEquiv.map_det]
  convert det_smul_of_tower (ℓ : ℚ_[ℓ]) (z.mat.updateCol j fun i => fn (x i)) using 2
  · ext i k; simp only [AlgEquiv.mapMatrix_apply, map_apply, Matrix.smul_apply, updateCol_apply, Shtuka.mat, of_apply]; split <;> simp [Algebra.smul_def]
  · simp

section
variable {y : Roots ℂ_[ℓ]} {f : Curve} {c : ℚ_[ℓ]}

theorem leg_smul (h : y ≠ 0) (c : ℚ_[ℓ]) (f) : (y.leg (c • f) : ℝ) = ‖c‖ ^ y.size * y.leg f := by simp [Algebra.smul_def, leg_algebraMap h]

theorem smul_leg (h : y ≠ 0) (z : c ≠ 0) (e : f.frob = (ℓ : ℚ_[ℓ]) ^ n • f) : ((c • y).leg (c ^ n • f) : ℝ) ^ ‖c‖ = y.leg f := by
  have step (d : ℚ_[ℓ]) (z : d ≠ 0) : (((ℓ * d) • y).leg ((ℓ * d) ^ n • f) : ℝ) ^ ‖ℓ * d‖ = ((d • y).leg (d ^ n • f) : ℝ) ^ ‖d‖ := by
    rw [mul_smul, mul_pow, mul_comm (_ ^ n), mul_smul, ← e, ← map_smul, leg_frob _ (smul_ne_zero z h), NNReal.coe_pow, ← Real.rpow_natCast_mul (by simp)]
    simp [NeZero.ne]
  have P (k : ℤ) : (((ℓ : ℚ_[ℓ]) ^ k • y).leg (((ℓ : ℚ_[ℓ]) ^ k) ^ n • f) : ℝ) ^ ‖(ℓ : ℚ_[ℓ]) ^ k‖ = y.leg f := by
    induction k with
    | zero => simp
    | succ k i => rwa [add_comm, zpow_one_add₀ p_ne, step _ (zpow_ne_zero _ p_ne)]
    | pred k i => rwa [← step _ (zpow_ne_zero _ p_ne), ← zpow_one_add₀ p_ne, add_sub_cancel]
  obtain ⟨d, k, u, rfl⟩ : ∃ (d : ℚ_[ℓ]) (k : ℤ), ‖d‖ = 1 ∧ d * (ℓ : ℚ_[ℓ]) ^ k = c :=
    ⟨c / (ℓ : ℚ_[ℓ]) ^ c.valuation, _, by rw [norm_div, Padic.norm_p_zpow, ← Padic.norm_eq_zpow_neg_valuation z, div_self (by simpa)], div_mul_cancel₀ _ (zpow_ne_zero _ p_ne)⟩
  rw [mul_smul, leg_unit_smul u, mul_pow, mul_smul, leg_smul (smul_ne_zero (zpow_ne_zero _ p_ne) h), norm_mul, norm_pow, u, ← P k]; simp

theorem leg_sum_le {α} {t : Finset α} {f : α → Curve} (p : 0 ≤ ε) (h : ∀ a ∈ t, (y.leg (f a) : ℝ) ≤ ε) : (y.leg (∑ a ∈ t, f a) : ℝ) ≤ ε :=
  y.leg.map_sum_le (g := ⟨ε, p⟩) h

end

theorem det_mem {A T : Type*} [CommRing A] (P : Subring (T → A)) {M : T → Matrix (Fin n) (Fin n) A} (h : ∀ i j, (M · i j) ∈ P) : (fun t => (M t).det) ∈ P := by
  convert (Matrix.of fun i j => (⟨_, h i j⟩ : P)).det.2 using 1
  exact funext fun t => (((Pi.evalRingHom _ t).comp P.subtype).map_det (.of fun i j => ⟨_, h i j⟩)).symm

theorem adjugate_mem {A T : Type*} [CommRing A] (P : Subring (T → A)) {M : T → Matrix (Fin n) (Fin n) A} (h : ∀ i j, (M · i j) ∈ P) (i j) :
    (fun t => (M t).adjugate i j) ∈ P := by
  convert ((Matrix.of fun i j => (⟨_, h i j⟩ : P)).adjugate i j).2 using 1
  exact funext fun t => congr($(((Pi.evalRingHom _ t).comp P.subtype).map_adjugate (.of fun i j => ⟨_, h i j⟩)) i j).symm

variable [NeZero n]

def Close (δ : ℝ) : Prop := ∃ v, ‖v‖ ≤ 1 ∧ ‖x - columnSpanMap z v‖ ≤ δ

def Near : Prop := ∃ v, ‖v‖ ≤ 1 ∧ ∀ w, 1 < ‖w‖ → ‖x - columnSpanMap z v‖ < ‖columnSpanMap z w‖

def Touch (ε δ : ℝ) : Prop := (∀ i i' j, ‖wedge z x i i' j‖ ≤ ε) ∧ ∀ j, (z.base.leg (cofactorNumerator z x j) : ℝ) ≤ δ

def tube (r s : ℝ) : Set (Pt (Fin n)) := {x | Near z x ∧ Touch z x ((ℓ : ℝ) ^ (-s)) ((ℓ : ℝ) ^ (-(s / r)))}

variable {z x} in
theorem Touch.mono {ε' δ'} (h : Touch z x ε δ) (a : ε ≤ ε') (b : δ ≤ δ') : Touch z x ε' δ' := ⟨fun _ _ _ => (h.1 ..).trans a, fun _ => (h.2 _).trans b⟩

theorem antitone_tube (p : 0 < r) : Antitone (tube z r) := fun _ _ l _ m => ⟨m.1, m.2.mono (by simpa) (by simpa [div_le_div_iff_of_pos_right p])⟩

variable {z} in
theorem leg_det (h : z.base ≠ 0) : z.base.leg z.mat.det = 0 := by rw [z.det_mat, map_mul, (leg_eq_zero h).2 ⟨1, (one_smul ..).symm⟩, mul_zero]

variable {z x} in
theorem touch_sub (h : z.base ≠ 0) : Touch z (x - columnSpanMap z v) ε δ ↔ Touch z x ε δ := by
  have this (j) : z.base.leg (cofactorNumerator z (x - columnSpanMap z v) j) = z.base.leg (cofactorNumerator z x j) := by
    rw [cofactorNumerator_sub, sub_eq_add_neg]; exact Valuation.map_add_supp _ _ (by simp [cofactorNumerator_columnCombination, leg_det h])
  simp [Touch, this, wedge_sub]

variable (Y) in
structure Tame : Prop where
  bdd : ∃ R < 1, ∀ z ∈ Y, ‖z.entry‖ ≤ R
  off : ∃ c > 0, ∀ z ∈ Y, c ≤ ‖log z.base‖

omit [NeZero n] in
theorem entry_le (i j) : ‖z.entry i j‖ ≤ ‖z.entry‖ := (norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)

omit [NeZero n] in
theorem norm_columnCombination_le {v} (h : ‖v‖ ≤ 1) : ‖columnSpanMap z v‖ ≤ ‖z.entry‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
  columnCombination_apply z v i ▸ sum_le (norm_nonneg _) fun j _ => by grw [smul_le ((norm_le_pi_norm v j).trans h), norm_up, entry_le]

namespace Tame
variable (h : Tame Y)
include h

theorem mono {Z} (l : Z ⊆ Y) : Tame Z := ⟨h.bdd.imp fun _ => .imp_right fun k z m => k z (l m), h.off.imp fun _ => .imp_right fun k z m => k z (l m)⟩

theorem log_ne {z} (m : z ∈ Y) : log z.base ≠ 0 := let ⟨_, p, l⟩ := h.off; norm_pos_iff.1 (p.trans_le (l z m))
theorem base_ne {z} (m : z ∈ Y) : z.base ≠ 0 := fun e => h.log_ne m (by simp [e])

theorem le_base : ∃ c > 0, ∀ z ∈ Y, c ≤ ‖z.base‖ := by
  obtain ⟨c, p, l⟩ := h.off
  refine (Metric.eventually_nhds_iff.1 ((tendsto_log_zero ℂ_[ℓ]).eventually_lt_const p)).imp fun δ => .imp_right fun k z m => ?_
  exact not_lt.1 fun o => (l z m).not_gt (k (by simpa))

theorem size : ∃ t > 0, ∃ T, ∀ z ∈ Y, z.base.size ∈ Icc t T := by
  obtain ⟨⟨c, p, l⟩, Q, q, b⟩ := And.intro h.le_base h.bdd
  obtain ⟨R, o, k⟩ := (Shtuka.family_base (A := ⊤) (Y := Y) (z := id) fun i j =>
    ⟨⟨Q, q, fun z m => by grw [norm_up, id, entry_le, b z m]⟩, fun a _ p => ⟨(·.entry i j a), trivial, by simp [p.le]⟩⟩).bdd
  have a := sub_pos.2 inv_p_lt
  refine ⟨-(1 - (ℓ : ℝ)⁻¹) * Real.logb ℓ (max R (1 / 2)), mul_pos_of_neg_of_neg (by linarith) (Real.logb_neg one_lt_p (by positivity) (max_lt o one_half_lt_one)),
    -(1 - (ℓ : ℝ)⁻¹) * Real.logb ℓ c, fun z m => ⟨?_, ?_⟩⟩ <;> refine mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le one_lt_p ?_ ?_) (by linarith)
  exacts [p.trans_le (l z m), le_max_of_le_left (k z m), p, l z m]

theorem scalar_le (c : ℚ_[ℓ]) : ∃ B > 0, ∀ z ∈ Y, ‖c‖ ^ z.base.size ≤ B := by
  obtain ⟨t, p, T, k⟩ := h.size
  exact ⟨max ‖c‖ 1 ^ T, by positivity, fun z m => (Real.rpow_le_rpow (norm_nonneg _) (le_max_left _ 1) (p.le.trans (k z m).1)).trans
    (Real.rpow_le_rpow_of_exponent_le (le_max_right ..) (k z m).2)⟩

theorem cofactorNumerator_small {y : Shtuka Cl n → Roots ℂ_[ℓ]} {c t T : ℝ} (pc : 0 < c) (pt : 0 < t) (l : ∀ z ∈ Y, c ≤ ‖y z‖) (k : ∀ z ∈ Y, (y z).size ∈ Icc t T) (p : 0 < ε) :
    ∀ᶠ x in 𝓝 0, ∀ z ∈ Y, ∀ j, ((y z).leg (cofactorNumerator z x j) : ℝ) ≤ ε := by
  have key (z) (m : z ∈ Y) (d : ℚ_[ℓ]) (x : Roots ℂ_[ℓ]) (o : d ≠ 0) (b : ‖d • x‖ ≤ c) : ((y z).leg (fn x) : ℝ) ≤ ‖d⁻¹‖ ^ (y z).size := by
    have n := norm_pos_iff.1 (pc.trans_le (l z m))
    grw [← inv_smul_smul₀ o x, map_smul, leg_smul n, leg_le n (b.trans (l z m)), coe_nnnorm, (y z).norm_lt_one.le, mul_one]
  let P : Subring (Shtuka Cl n → Curve) :=
    { carrier := {f | ∃ B, ∀ z ∈ Y, (y z).leg (f z) ≤ B}, zero_mem' := ⟨0, by simp⟩, one_mem' := ⟨1, by simp⟩, neg_mem' := by simp
      add_mem' := fun ⟨A, a⟩ ⟨B, b⟩ => ⟨max A B, fun z m => (Valuation.map_add ..).trans (max_le_max (a z m) (b z m))⟩
      mul_mem' := fun ⟨A, a⟩ ⟨B, b⟩ => ⟨A * B, fun z m => (map_mul ..).trans_le (mul_le_mul' (a z m) (b z m))⟩ }
  obtain ⟨R, o, b⟩ := h.bdd
  obtain ⟨e, E⟩ := (eventually_smul_le ℂ_[ℓ] o pc).exists
  choose B H using show ∀ i j, ∃ B, ∀ z ∈ Y, (y z).leg (z.mat.adjugate i j) ≤ B from adjugate_mem P (M := Shtuka.mat) fun i j => ⟨((ℓ : NNReal) ^ e) ^ T, fun z m => by
    have := key z m _ (up (z.entry i j)) (pow_ne_zero e p_ne) (E _ (by grw [norm_up, entry_le, b z m]))
    simp only [fn_up, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv] at this
    simp only [Shtuka.mat, of_apply]
    exact_mod_cast this.trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_lt_p.le) (k z m).2)⟩
  have this (j i) : ∀ᶠ x : Pt (Fin n) in 𝓝 0, ∀ z ∈ Y, B j i * ((y z).leg (fn (x i)) : ℝ) ≤ ε := by
    obtain ⟨e, E⟩ := ((((tendsto_pow_atTop_nhds_zero_of_lt_one inv_p_pos.le inv_p_lt).rpow_const_nhds_zero pt).const_mul (B j i : ℝ)).eventually_le_const
      (u := ε) (by simpa)).exists
    filter_upwards [((by fun_prop : Continuous fun x : Pt (Fin n) => ‖((ℓ : ℚ_[ℓ]) ^ e)⁻¹ • x i‖).tendsto' 0 0 (by simp)).eventually_le_const pc] with x o z m
    grw [← E, key z m ((ℓ : ℚ_[ℓ]) ^ e)⁻¹ (x i) (inv_ne_zero (pow_ne_zero e p_ne)) o, inv_inv, norm_pow, Padic.norm_p]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (pow_pos inv_p_pos _) (pow_le_one₀ inv_p_pos.le inv_p_lt.le) (k z m).1) (by simp)
  filter_upwards [eventually_all.2 fun j => eventually_all.2 (this j)] with x o z m j
  rw [cofactorNumerator, mulVec, dotProduct]; exact leg_sum_le p.le fun i _ => by grw [map_mul, NNReal.coe_mul, H j i z m, o j i z m]

theorem touch (p : 0 < ε) (q : 0 < δ) : ∀ᶠ x in 𝓝 0, ∀ z ∈ Y, Touch z x ε δ := by
  obtain ⟨⟨c, pc, l⟩, t, pt, T, k⟩ := And.intro h.le_base h.size
  obtain ⟨R, o, b⟩ := h.bdd
  obtain ⟨B, o, H⟩ := exists_log_le Cl o
  filter_upwards [h.cofactorNumerator_small pc pt l k q, eventually_all.2 fun i : Fin n =>
    ((tendsto_log_zero ℂ_[ℓ]).comp ((continuous_apply i).tendsto (0 : Pt (Fin n)))).eventually_le_const (div_pos p o)] with x a d z m
  have this (i i' j) : ‖toC (z.log i j) * log (x i')‖ ≤ ε := by
    grw [norm_mul, norm_toC, Shtuka.log, H _ ((entry_le ..).trans (b z m)), show ‖log (x i')‖ ≤ _ from d i', mul_div_cancel₀ _ o.ne']
  exact ⟨fun _ _ _ => sub_le (this ..) (this ..), a z m⟩

theorem discrete : ∃ ε > 0, ∀ z ∈ Y, ∀ v, 1 ≤ ‖v‖ → ε ≤ ‖columnSpanMap z v‖ := by
  obtain ⟨⟨c, p, l⟩, R, o, b⟩ := And.intro h.le_base h.bdd
  refine (Shtuka.exists_le_site ℂ_[ℓ] n o p).imp fun ε => .imp_right fun k z m => k _ ?_ (by simpa using l z m)
  simpa [pi_norm_le_iff_of_nonempty] using fun j i => (entry_le z i j).trans (b z m)

theorem near : ∀ᶠ δ in 𝓝[>] 0, ∀ z ∈ Y, ∀ x, Close z x δ → Near z x := by
  obtain ⟨ε, p, k⟩ := h.discrete
  filter_upwards [Ioo_mem_nhdsGT p] with δ o z m x ⟨v, a, b⟩ using ⟨v, a, fun w l => b.trans_lt (o.2.trans_le (k z m w l.le))⟩

theorem isolated (l : R < 1) (p : 0 < δ) : ∃ ε > 0, ∀ z ∈ Y, ∀ x, ‖x‖ ≤ R → Touch z x ε ε → ∃ v, ‖x - columnSpanMap z v‖ ≤ δ := by
  obtain ⟨⟨c, q, o⟩, Q, k, b⟩ := And.intro h.off h.bdd
  obtain ⟨⟨ε, e, H⟩, C, L⟩ := And.intro (Shtuka.exists_near_site ℂ_[ℓ] n (max_lt l k) q p) (Shtuka.norm_log_base_le ℂ_[ℓ] n k)
  refine ⟨min (c / max C 1 * ε) ε, by positivity, fun z m x i t => ?_⟩
  have B : ‖z.up.transpose.entry‖ ≤ Q := by simpa [pi_norm_le_iff_of_nonempty] using fun j i => (entry_le z i j).trans (b z m)
  have O : c ≤ ‖log z.up.transpose.base‖ := by simpa using o z m
  refine H _ x (le_max_of_le_right B) (le_max_of_le_left i) O (fun i j => ?_) fun j => ?_
  · obtain ⟨N, -, α, E⟩ := z.up.transpose.period_spec
    have a : ‖z.up.transpose.log‖ ≤ ‖α‖ := by
      simp only [pi_norm_le_iff_of_nonempty]; intro i j; grw [E, norm_mul, norm_le_pi_norm α, norm_le_pi_norm _ j, N, mul_one]
    have : c / max C 1 ≤ ‖α‖ := by grw [div_le_iff₀' (by positivity), O, L _ B, ← a, ← le_max_left]
    refine NNReal.coe_le_coe.1 (le_of_mul_le_mul_left ?_ (show 0 < c / max C 1 by positivity))
    nth_grw 1 [this]; rw [coe_nnnorm, mul_comm, ← _root_.norm_smul, pi_norm_le_iff_of_nonempty]
    refine fun k => le_of_eq_of_le (congrArg _ ?_) ((t.1 i j k).trans (min_le_left ..))
    have F (i) : toC (z.log i k) = α k * z.up.transpose.period i := (log_up _).symm.trans (E k i)
    rw [wedge, F, F, Pi.smul_apply, smul_eq_mul]; ring
  have : z.up.transpose.mat = z.matᵀ := by ext; simp [Shtuka.mat]
  rw [this, updateRow_transpose, det_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec, Shtuka.base_transpose, Shtuka.base_up, ← NNReal.coe_le_coe]
  exact (t.2 j).trans (min_le_right ..)

omit h in
theorem _root_.SteinbergForms.Local.eventually_rpow_le (o : 0 < r) (p : 0 < ε) : ∀ᶠ s in atTop, (ℓ : ℝ) ^ (-s) ≤ ε ∧ (ℓ : ℝ) ^ (-(s / r)) ≤ ε :=
  (tendsto_rpow_neg.eventually_le_const p).and ((tendsto_rpow_neg.comp (tendsto_id.atTop_div_const o)).eventually_le_const p)

theorem close (o : 0 < r) (p : 0 < δ) : ∀ᶠ s in atTop, ∀ z ∈ Y, ∀ x ∈ tube z r s, Close z x δ := by
  obtain ⟨⟨c, q, d⟩, R, l, b⟩ := And.intro h.discrete h.bdd
  obtain ⟨Q, H, lq, q1⟩ := ((eventually_smul_bdd ℂ_[ℓ] l (ℓ : ℚ_[ℓ])⁻¹).and (Ioo_mem_nhdsLT l)).exists
  obtain ⟨ε, e, I⟩ := h.isolated q1 (lt_min p (half_pos q))
  filter_upwards [eventually_rpow_le o e] with s k z m x ⟨⟨v, a, N⟩, t⟩
  have B : ‖x‖ ≤ Q := by
    rw [← sub_add_cancel x (columnSpanMap z v)]
    refine add_le ((N ((ℓ : ℚ_[ℓ])⁻¹ • 1) (by simpa [_root_.norm_smul] using one_lt_p)).le.trans ?_) (by grw [norm_columnCombination_le z a, b z m, lq])
    rw [map_smul, pi_norm_le_iff_of_nonempty]
    exact fun i => H _ (by grw [norm_le_pi_norm, norm_columnCombination_le z (by simp), b z m])
  obtain ⟨w, W⟩ := I z m x B (t.mono k.1 k.2)
  rw [le_min_iff] at W
  refine ⟨w, not_lt.1 fun o => ?_, W.1⟩
  replace o : 1 < ‖w - v‖ := not_le.1 fun k => o.not_ge (by simpa using add_le k a)
  have := (sub_le (le_max_left ..) (le_max_right ..)).trans_lt (max_lt (N _ o) (W.2.trans_lt ((half_lt_self q).trans_le (d z m _ o.le))))
  simp at this

theorem add_mem (o : 0 < r) (K : ℝ) : ∀ᶠ w in 𝓝 0, ∀ z ∈ Y, ∀ s ≤ K, ∀ x ∈ tube z r s, x - w ∈ tube z r s := by
  obtain ⟨c, q, d⟩ := h.discrete
  filter_upwards [h.touch (p_rpow_pos (-K)) (p_rpow_pos (-(K / r))), Metric.ball_mem_nhds _ q] with w t b z m s l x ⟨⟨v, a, N⟩, T⟩
  replace t : Touch z w ((ℓ : ℝ) ^ (-s)) ((ℓ : ℝ) ^ (-(s / r))) := (t z m).mono (by simpa) (by simpa [div_le_div_iff_of_pos_right o])
  refine ⟨⟨v, a, fun y k => ?_⟩, fun i i' j => wedge_sub .. ▸ sub_le (T.1 ..) (t.1 ..), fun j => ?_⟩
  · rw [sub_right_comm]
    exact (sub_le (le_max_left ..) (le_max_right ..)).trans_lt (max_lt (N y k) ((mem_ball_zero_iff.1 b).trans_le (d z m y k.le)))
  · grw [cofactorNumerator_sub, Valuation.map_sub, NNReal.coe_max]; exact max_le (T.2 j) (t.2 j)

theorem periodic (o : 0 < r) (K : ℝ) : ∀ᶠ k in atTop, ∀ z ∈ Y, ∀ s ≤ K, Periodic k (tube z r s) := by
  obtain ⟨δ, p, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (h.add_mem o K)
  filter_upwards [eventually_small ℂ_[ℓ] p] with k a z m s l x i y e
  refine sub_sub_cancel x y ▸ H (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg p.le).2 fun j => a _ ?_)) z m s l x i
  rw [Pi.sub_apply, norm_sub_apply, sub_left_inj.1 (congrFun e j)]; simp

protected theorem smul {b : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (d : b.det ≠ 0) : Tame ((b • ·) '' Y) := by
  obtain ⟨⟨c, p, l⟩, R, o, k⟩ := And.intro h.off h.bdd
  obtain ⟨Q, q, H⟩ := exists_act_bdd b o
  refine ⟨⟨Q, q, forall_mem_image.2 fun z m => ?_⟩, ‖b.det‖ * c, by positivity, forall_mem_image.2 fun z m => by grw [Shtuka.base_smul, map_smul, _root_.norm_smul, l z m]⟩
  simp only [pi_norm_le_iff_of_nonempty]; intro i j
  have := (norm_le_pi_norm _ i).trans (H _ ((norm_columnCombination_le z (v := Pi.single j 1) (by simp [Pi.norm_single])).trans (k z m)))
  simpa [← columnCombination_smul, columnCombination_apply, Pi.single_apply] using this

theorem tube_smul {b : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (d : b.det ≠ 0) (o : 0 < r) :
    ∀ᶠ C in atTop, ∀ z ∈ Y, ∀ s ≥ 0, ∀ x ∈ tube z r (s + C), act b x ∈ tube (b • z) (r * ‖b.det‖) s := by
  obtain ⟨ε, N, p⟩ := ((h.smul d).near.and self_mem_nhdsWithin).exists
  obtain ⟨δ, q, A⟩ := exists_act_le b p
  obtain ⟨B, pb, k⟩ := h.scalar_le (b.det / b.det ^ n)
  filter_upwards [h.close o q, (tendsto_id.atTop_div_const o).eventually (exists_le_rpow B),
    eventually_all.2 fun i : (Fin n × Fin n) × Fin n × Fin n => exists_le_rpow ‖b i.1.1 i.1.2 * b i.2.1 i.2.2‖] with C c L M z m s l x i
  obtain ⟨v, a, c⟩ := c z m x (antitone_tube z o (by linarith) i)
  refine ⟨N _ ⟨z, m, rfl⟩ _ ⟨v, a, by simpa [columnCombination_smul] using A _ c⟩, fun j j' t => ?_, fun j => ?_⟩
  · rw [wedge_smul]
    exact sum_le (p_rpow_pos _).le fun a _ => sum_le (p_rpow_pos _).le fun c _ => by grw [_root_.norm_smul, i.2.1]; exact M ((j, a), j', c) s
  · have e := smul_leg (n := n) (f := (b.det / b.det ^ n) • cofactorNumerator z x j) (h.base_ne m) d (by rw [map_smul, frob_cofactorNumerator, smul_comm])
    rw [smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ d), leg_smul (h.base_ne m)] at e
    have p := norm_pos_iff.2 d
    grw [cofactorNumerator_smul, Shtuka.base_smul, ← Real.rpow_le_rpow_iff (by simp) (p_rpow_pos _).le p, e, k z m, i.2.2 j, add_div]
    exact (L _).trans (by rw [← Real.rpow_mul p_pos.le, p_rpow_le]; apply le_of_eq; field_simp)

end Tame

theorem tube_translate {z : Shtuka Cl n} {b : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : z.base ≠ 0) (d : ‖b.det‖ = 1) (l : ∀ v, ‖b *ᵥ v‖ = ‖v‖) (r s) :
    tube z r s ⊆ tube (z.translate b) r s := fun x ⟨⟨v, a, N⟩, t⟩ => by
  have I (i j) : ‖b i j‖ ≤ 1 := by simpa [Pi.norm_single] using (norm_le_pi_norm _ i).trans (l (Pi.single j 1)).le
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 (b.isUnit_iff_isUnit_det.2 (norm_ne_zero_iff.1 (by simp [d])).isUnit) v
  refine ⟨⟨v, l v ▸ a, fun w o => by simpa only [columnCombination_translate] using N _ (by rwa [l])⟩, fun i i' j => ?_, fun j => ?_⟩
  · rw [show wedge (z.translate b) x i i' j = ∑ k, b k j • wedge z x i i' k by
      simp [wedge, Shtuka.log, Shtuka.entry_translate, smul_sub, Finset.sum_mul, toC_smul]]
    exact sum_le (p_rpow_pos _).le fun k _ => by grw [_root_.norm_smul, I, t.1, one_mul]
  · let B : Matrix (Fin n) (Fin n) ℤ_[ℓ] := .of fun i j => ⟨_, I i j⟩
    have : (z.translate b).mat = z.mat * ((algebraMap ℚ_[ℓ] Curve).comp PadicInt.Coe.ringHom).mapMatrix B := by
      ext i j; simp only [Shtuka.mat, Shtuka.entry_translate, Matrix.mul_apply, of_apply, map_sum, map_smul, Algebra.smul_def, mul_comm (fn _)]; rfl
    rw [cofactorNumerator, this, adjugate_mul_distrib, ← mulVec_mulVec, ← RingHom.map_adjugate, Shtuka.base_translate, leg_unit_smul d]
    rw [mulVec, dotProduct]; refine leg_sum_le (p_rpow_pos _).le fun k _ => ?_
    change (z.base.leg (algebraMap ℚ_[ℓ] _ (B.adjugate j k) * cofactorNumerator z x k) : ℝ) ≤ _
    grw [← Algebra.smul_def, leg_smul h, Real.rpow_le_one (norm_nonneg _) (B.adjugate j k).2 (size_pos h).le, t.2, one_mul]

end SteinbergForms.Local
