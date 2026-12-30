import Gln.GaussianModel.SteinbergForms.Leaf.Period.Base

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity fn)
open Matrix Finset
open scoped MatrixGroups NNReal
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n : ℕ} [NeZero n]

namespace Roots
variable {y : Roots ℂ_[ℓ]} {f g : Curve}
theorem ne_of_log (o : log y ≠ 0) : y ≠ 0 := fun h => o (by simp [h])
theorem leg_tElement_ne_zero (o : log y ≠ 0) : y.leg elementT ≠ 0 := fun h => by
  obtain ⟨c, e⟩ := (leg_eq_zero (ne_of_log o)).1 h
  obtain rfl : c = 0 := by simpa [o] using congrArg log e.symm
  simp at e
theorem leg_self (y : Roots ℂ_[ℓ]) : y.leg (fn y) = 0 := by
  obtain rfl | h := eq_or_ne y 0; exacts [by simp, (leg_eq_zero h).2 ⟨1, by simp⟩]
theorem leg_const_smul (h : y ≠ 0) (c : ℚ_[ℓ]) (f) : y.leg (c • f) = ‖c‖₊ ^ y.size * y.leg f := by rw [Algebra.smul_def, map_mul, leg_algebraMap h]

omit [NeZero n] in
theorem leg_mulVec {v : Fin n → Curve} (h : ∀ i, y.leg (v i) = 0) (M : Matrix (Fin n) (Fin n) Curve) (i) : y.leg ((M *ᵥ v) i) = 0 :=
  nonpos_iff_eq_zero.1 (y.leg.map_sum_le (s := univ) (f := fun j => M i j * v j) fun j _ => by simp [h])

theorem exists_frob_leg (h : y ≠ 0) {c : ℚ_[ℓ]} (o : c ≠ 0) : ∃ (φ : Curve ≃ₐ[ℚ_[ℓ]] Curve) (d : ℚ_[ℓ]),
    (∀ x : Roots ℂ_[ℓ], fn x = d • φ (fn x)) ∧ (∀ f, (c • y).leg (φ f) = y.leg f ^ ‖c‖⁻¹) := by
  have l : (ℓ : ℚ_[ℓ]) ≠ 0 := NeZero.ne _
  have F (x : Roots ℂ_[ℓ]) : (fn x).frob = (ℓ : ℚ_[ℓ]) • fn x := by simp [Algebra.smul_def]
  have I (k : ℤ) : (∀ x : Roots ℂ_[ℓ], (Curve.frob ^ k) (fn x) = (ℓ : ℚ_[ℓ]) ^ k • fn x) ∧ ∀ f, ((ℓ : ℚ_[ℓ]) ^ k • y).leg ((Curve.frob ^ k) f) = y.leg f ^ (ℓ : ℝ) ^ k := by
    have A (k : ℤ) (x : Roots ℂ_[ℓ]) : (Curve.frob ^ (k + 1)) (fn x) = (ℓ : ℚ_[ℓ]) ^ (k + 1) • fn x ↔ (Curve.frob ^ k) (fn x) = (ℓ : ℚ_[ℓ]) ^ k • fn x := by
      rw [_root_.zpow_add_one, AlgEquiv.mul_apply, F, map_smul, zpow_add_one₀ l, mul_comm, mul_smul, smul_right_inj l]
    have B (k : ℤ) (f) : ((ℓ : ℚ_[ℓ]) ^ (k + 1) • y).leg ((Curve.frob ^ (k + 1)) f) = y.leg f ^ (ℓ : ℝ) ^ (k + 1) ↔
        ((ℓ : ℚ_[ℓ]) ^ k • y).leg ((Curve.frob ^ k) f) = y.leg f ^ (ℓ : ℝ) ^ k := by
      rw [zpow_add_one₀ l, zpow_add_one₀ ell_gt_zero.ne', add_comm, _root_.zpow_one_add, AlgEquiv.mul_apply, mul_comm, mul_smul,
        leg_frob _ (smul_ne_zero (zpow_ne_zero _ l) h), NNReal.rpow_mul_natCast, pow_left_inj₀ zero_le zero_le ell_ne]
    induction k with
    | zero => simp
    | succ k i => simpa only [A, B]
    | pred k i => rw [← sub_add_cancel (-k : ℤ) 1] at i; simpa only [A, B] using i
  have e := Padic.norm_eq_zpow_neg_valuation o
  refine ⟨Curve.frob ^ c.valuation, (ℓ ^ c.valuation)⁻¹, fun x => by rw [(I _).1, inv_smul_smul₀ (zpow_ne_zero _ l)], fun f => ?_⟩
  rw [e, _root_.zpow_neg, inv_inv, ← (I _).2, ← leg_unit_smul (y := (ℓ : ℚ_[ℓ]) ^ c.valuation • y) (c := c / ℓ ^ c.valuation)
    (by simp [e, zpow_ne_zero]), smul_smul, div_mul_cancel₀ _ (zpow_ne_zero _ l)]

theorem blur_pos (y : Roots ℂ_[ℓ]) : 0 < y.blur := negPower_pos _
theorem blur_lt_one (h : y ≠ 0) : y.blur < 1 := by simpa [blur] using size_pos h

def tilts (y : Roots ℂ_[ℓ]) (h : y ≠ 0) : Subsemiring (Curve × Tilted) :=
  have l {f a} (p : ‖a‖₊ ≤ 1) (q : y.leg (f - teich a) ≤ pw y.size) : y.leg f ≤ 1 := by
    simpa using y.leg.map_add_le (q.trans (negPower_le_one.2 (size_pos h).le)) ((leg_teich a).trans_le p)
  { carrier := {x | ‖x.2‖₊ ≤ 1 ∧ y.leg (x.1 - teich x.2) ≤ pw y.size}
    zero_mem' := by simp
    one_mem' := by simp
    add_mem' := by
      rintro ⟨f, a⟩ ⟨g, b⟩ p q
      refine ⟨norm_add_le' (r := 1) p.1 q.1, ?_⟩
      convert y.leg.map_sub_le (y.leg.map_add_le p.2 q.2) ((leg_le_gauss _ h).trans <|
        (teich_add (size_pos h) a b).trans (mul_le_of_le_one_right' (max_le p.1 q.1))) using 2
      simp; ring
    mul_mem' := by
      rintro ⟨f, a⟩ ⟨g, b⟩ p q
      refine ⟨by simpa using mul_le_one' p.1 q.1, ?_⟩
      rw [show ((f, a) * (g, b)).1 - teich ((f, a) * (g, b)).2 = f * (g - teich b) + teich b * (f - teich a) by simp; ring]
      refine y.leg.map_add_le ?_ ?_ <;> rw [map_mul]
      exacts [mul_le_of_le_one_of_le (l p.1 p.2) q.2, mul_le_of_le_one_of_le (by simpa using q.1) p.2] }

theorem leg_le_one {h a} (m : (f, a) ∈ y.tilts h) : y.leg f ≤ 1 := by
  simpa using y.leg.map_add_le (m.2.trans (negPower_le_one.2 (size_pos h).le)) ((leg_teich a).trans_le m.1)
theorem lead_mem (h : y ≠ 0) (l : y.leg f ≤ 1) : (f, y.lead f) ∈ y.tilts h := ⟨by simpa, (leg_sub_lead f h).trans (mul_le_of_le_one_right' l)⟩
theorem max_tilts {h a} (m : (f, a) ∈ y.tilts h) {c} (l : pw y.size ≤ c) : y.leg f ≤ c ↔ ‖a‖₊ ≤ c :=
  ⟨fun k => by simpa using y.leg.map_sub_le k (m.2.trans l), fun k => by simpa using y.leg.map_add_le (m.2.trans l) ((leg_teich a).trans_le k)⟩

theorem exists_tilts {c : ℚ_[ℓ]} (l : ‖c‖ ≤ 1) : ∃ k : ℕ, ∀ y h, (algebraMap _ _ c, (k : Tilted)) ∈ tilts y h := by
  obtain ⟨k, d⟩ := PadicInt.denseRange_natCast.exists_dist_lt (⟨c, l⟩ : ℤ_[ℓ]) (NNReal.coe_pos.2 (negPower_pos 1))
  replace d : ‖c - k‖₊ ≤ pw 1 := ((dist_eq_norm ..).symm.trans_lt (d : dist c k < _)).le
  refine ⟨k, fun y h => ?_⟩
  have : (algebraMap _ _ (c - k), 0) ∈ tilts y h := ⟨by simp, by
    dsimp only; rw [map_zero, sub_zero, leg_algebraMap h]; exact (NNReal.rpow_le_rpow d (size_pos h).le).trans (by simp [negPower_rpow])⟩
  convert add_mem this (natCast_mem _ k) using 1; ext <;> simp

theorem untilt_sub_le {a b : Tilted} {c} (p : ‖a‖₊ ≤ 1) (q : ‖b‖₊ ≤ 1) (l : pw 1 ≤ c) : ‖untilt a - untilt b‖₊ ≤ c ↔ ‖a - b‖₊ ≤ c := by
  have := (untilt_add (a - b) b).trans (mul_le_of_le_of_le_one l (max_le (norm_sub_le' (r := 1) p q) q))
  rw [sub_add_cancel, add_comm, ← sub_sub] at this; rw [← nnnorm_untilt (a - b)]
  exact ⟨fun h => by simpa only [sub_sub_cancel] using! norm_sub_le' (r := c) h this, fun h => by simpa only [sub_add_cancel] using! norm_add_le' (r := c) this h⟩
end Roots

namespace Shtuka
variable (z : Shtuka K n) {a b : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {Q R : Fin n → Curve}

theorem period_spec : ‖z.period‖ = 1 ∧ (∃ j, z.period j = 1) ∧ ∃ α : Fin n → K, ∀ i j, z.log i j = α i * z.period j := by
  obtain ⟨a, ⟨j, b⟩, c⟩ : ‖z.period‖ ≤ 1 ∧ (∃ j, z.period j = 1) ∧ Submodule.span K (Set.range z.log) ≤ K ∙ z.period := by
    apply Classical.epsilon_spec (p := fun π : Fin n → K => ‖π‖ ≤ 1 ∧ (∃ j, π j = 1) ∧ Submodule.span K (Set.range z.log) ≤ K ∙ π)
    obtain ⟨α, π, h⟩ := z.exists_log
    obtain ⟨k, m⟩ := Finite.exists_max (‖π ·‖)
    simp only [Submodule.span_le, Set.range_subset_iff, SetLike.mem_coe, Submodule.mem_span_singleton, funext_iff, Shtuka.log, h]
    by_cases o : π k = 0
    · exact ⟨1, by simp, ⟨0, rfl⟩, fun i => ⟨0, by simp_all⟩⟩
    · exact ⟨(π · / π k), (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by simpa using div_le_one_of_le₀ (m j) (norm_nonneg _),
        ⟨k, div_self o⟩, fun i => ⟨α i * π k, fun j => by simp; field_simp⟩⟩
  choose α e using fun i => Submodule.mem_span_singleton.1 (c (Submodule.subset_span ⟨i, rfl⟩))
  exact ⟨a.antisymm (by simpa [b] using norm_le_pi_norm z.period j), ⟨j, b⟩, α, fun i j => (congrFun (e i) j).symm⟩

theorem nnnorm_period_le (j) : ‖z.period j‖₊ ≤ 1 := (norm_le_pi_norm _ j).trans z.period_spec.1.le

omit [NeZero n] in
theorem log_smul (a : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (i) : (a • z).log i = ∑ k, a i k • z.log k := by ext; simp [Shtuka.log, entry_smul, site_apply]
omit [NeZero n] in
theorem log_translate (b i j) : (z.translate b).log i j = ∑ k, b k j • z.log i k := by simp [Shtuka.log, entry_translate]

omit [NeZero n] in
theorem period_smul (h : a.det ≠ 0) : (a • z).period = z.period := by
  have (a : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (z : Shtuka K n) : Submodule.span K (Set.range (a • z).log) ≤ .span K (Set.range z.log) :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun i => by
      rw [log_smul]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [period, period, (this a z).antisymm (by simpa [smul_smul, h] using this a⁻¹ (a • z))]

theorem first_mul (l) : z.first l * ‖z.log‖₊ = ‖fun i => ∑ j, l j • z.log i j‖₊ := by
  obtain ⟨p, -, α, h⟩ := z.period_spec
  have e : ‖z.log‖₊ = ‖α‖₊ := by
    rw [Pi.nnnorm_def, Pi.nnnorm_def]; congr! with i
    rw [show z.log i = α i • z.period from funext (h i)]; ext; simp [norm_smul, p]
  rw [e, first, ← nnnorm_smul]; congr 1; ext i; simp [h, mul_sum, mul_comm]

theorem first_translate {z : Shtuka K n} (o : z.log ≠ 0) (h : b.det ≠ 0) : ∃ c > 0, ∀ l, (z.translate b).first l = c * z.first (b *ᵥ l) := by
  have : (z.translate b).log ≠ 0 := fun e => o <| by ext i j; simpa [← translate_mul, h, e] using (z.translate b).log_translate b⁻¹ i j
  refine ⟨‖z.log‖₊ / ‖(z.translate b).log‖₊, div_pos (nnnorm_pos.2 o) (nnnorm_pos.2 this), fun l => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (by simpa), first_mul, mul_comm, first_mul]; congr 1; ext i
  simp only [log_translate, mulVec, dotProduct, smul_sum, sum_smul, smul_smul, mul_comm]; exact sum_comm

def second (u : Fin n → ℚ_[ℓ]) : ℝ≥0 :=
  (Finset.univ.sup fun i => z.base.leg (∑ j, u j • z.mat.adjugate j i)) / Finset.univ.sup fun j => Finset.univ.sup fun i => z.base.leg (z.mat.adjugate j i)

structure IsDual (Q : Fin n → Curve) : Prop where
  off : log z.base ≠ 0
  kills (i) : z.base.leg (∑ j, z.mat i j * Q j) = 0
  le (j) : z.base.leg (Q j) ≤ 1
  unit : ∃ j, z.base.leg (Q j) = 1

variable {z}

theorem exists_adjugate (o : log z.base ≠ 0) : ∃ j i, z.base.leg (z.mat.adjugate j i) ≠ 0 := by
  by_contra! h
  have y := Roots.ne_of_log o
  choose N e using fun j i => Roots.fn_dvd y (k := n - 1) (by
    have := Curve.frob.toRingHom.map_adjugate z.mat
    rw [frob_mat, adjugate_smul, Fintype.card_fin] at this; exact congrFun₂ this j i) (h j i)
  have d := det_adjugate z.mat
  rw [show z.mat.adjugate = fn z.base • of N from Matrix.ext e, det_smul, det_eq, Fintype.card_fin, ← pow_sub_one_mul (NeZero.ne n), mul_pow,
    mul_assoc, mul_comm, mul_left_inj' (by simp [y])] at d
  simpa [Roots.leg_self, Roots.leg_tElement_ne_zero o] using congrArg z.base.leg d.symm

theorem leg_mat_adjugate (k i) : z.base.leg (∑ j, z.mat k j * z.mat.adjugate j i) = 0 := by
  rw [← mul_apply, mul_adjugate]; simp [det_eq, Roots.leg_self]

theorem exists_isDual_of (o : log z.base ≠ 0) (h : ∀ i, z.base.leg (∑ j, z.mat i j * Q j) = 0) {j} (p : z.base.leg (Q j) ≠ 0) :
    ∃ c ≠ 0, z.IsDual fun j => teich c * Q j := by
  obtain ⟨k, m⟩ := Finite.exists_max fun j => z.base.leg (Q j)
  have q := ((pos_iff_ne_zero.2 p).trans_le (m j)).ne'
  exact ⟨(z.base.lead (Q k))⁻¹, by rw [← nnnorm_ne_zero_iff, nnnorm_inv]; simpa, o, fun i => by simp [mul_left_comm _ (teich _), ← mul_sum, h],
    fun j => by simpa using inv_mul_le_one_of_le₀ (m j) zero_le, k, by simp [q]⟩

theorem exists_isDual (o : log z.base ≠ 0) : ∃ Q, z.IsDual Q :=
  let ⟨_, i, h⟩ := exists_adjugate o; let ⟨_, _, k⟩ := exists_isDual_of o (leg_mat_adjugate · i) h; ⟨_, k⟩

theorem leg_cross (o : log z.base ≠ 0) (h : ∀ i, z.base.leg (∑ j, z.mat i j * Q j) = 0) (k : ∀ i, z.base.leg (∑ j, z.mat i j * R j) = 0) (u v : Fin n → Curve) :
    z.base.leg (u ⬝ᵥ Q * v ⬝ᵥ R - v ⬝ᵥ Q * u ⬝ᵥ R) = 0 := by
  obtain ⟨j, i, d⟩ := exists_adjugate o
  obtain ⟨A, _, _, φ, e⟩ : ∃ (A : Type) (_ : Field A) (_ : DecidableEq A) (φ : Curve →+* A), ∀ f, z.base.leg f = 0 ↔ φ f = 0 :=
    ⟨z.base.leg.supp.ResidueField, _, Classical.decEq _, algebraMap .., fun f => by simp⟩
  simp only [Ne, e, adjugate_apply, φ.map_det] at h k d ⊢
  have (Q : Fin n → Curve) (h : ∀ i, φ (∑ j, z.mat i j * Q j) = 0) : φ ∘ Q = φ (Q j) • (φ.mapMatrix (z.mat.updateRow i (Pi.single j 1)))⁻¹ *ᵥ Pi.single i 1 := by
    rw [← mulVec_smul, show φ (Q j) • Pi.single i 1 = φ.mapMatrix (z.mat.updateRow i (Pi.single j 1)) *ᵥ φ ∘ Q from ?_, mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit d), one_mulVec]
    ext l; obtain rfl | e := eq_or_ne l i
    · simp [mulVec, dotProduct, Pi.single_apply]
    · simpa [mulVec, dotProduct, e] using (h l).symm
  simp only [map_sub, map_mul, φ.map_dotProduct, this Q h, this R k, dotProduct_smul, smul_eq_mul]; ring

namespace IsDual
theorem ne (h : z.IsDual Q) : z.base ≠ 0 := Roots.ne_of_log h.off
theorem sup (h : z.IsDual Q) : (univ.sup fun j => z.base.leg (Q j)) = 1 :=
  let ⟨j, e⟩ := h.unit; (Finset.sup_le fun j _ => h.le j).antisymm (le_sup_of_le (mem_univ j) e.ge)

theorem exists_mul (h : z.IsDual Q) (k : ∀ i, z.base.leg (∑ j, z.mat i j * R j) = 0) : ∃ c, ∀ u, z.base.leg (u ⬝ᵥ R) = z.base.leg (u ⬝ᵥ Q) * c := by
  obtain ⟨j, e⟩ := h.unit
  refine ⟨z.base.leg (R j), fun u => ?_⟩
  simpa [e] using (z.base.leg.map_add_supp (Pi.single j 1 ⬝ᵥ Q * u ⬝ᵥ R) (leg_cross h.off h.kills k u (Pi.single j 1))).symm

theorem second (h : z.IsDual Q) (u) : z.second u = z.base.leg (∑ j, u j • Q j) := by
  choose c e using fun i => h.exists_mul (leg_mat_adjugate · i)
  have f (i j) : z.base.leg (z.mat.adjugate j i) = z.base.leg (Q j) * c i := by simpa using e i (Pi.single j 1)
  obtain ⟨j, i, d⟩ := exists_adjugate h.off
  simp only [dotProduct] at e
  simp only [Shtuka.second, Algebra.smul_def, e, f, ← NNReal.mul_finset_sup, ← NNReal.finset_sup_mul, h.sup, one_mul]
  exact mul_div_cancel_right₀ _ fun o => d (by simp [f, (Finset.sup_eq_bot_iff _ _).1 o i])

theorem sl_smul (h : z.IsDual Q) (γ : SL(n, ℚ_[ℓ])) : (γ • z).IsDual Q := by
  have e : (γ • z).base = z.base := by simp [Shtuka.sl_smul, base_smul]
  refine ⟨e ▸ h.off, fun i => ?_, e ▸ h.le, e ▸ h.unit⟩
  change (γ • z).base.leg (((γ.1 • z).mat *ᵥ Q) i) = 0
  rw [e, mat_smul, ← mulVec_mulVec]; exact Roots.leg_mulVec h.kills ..
end IsDual

@[simp] theorem base_sl_smul (γ : SL(n, ℚ_[ℓ])) : (γ • z).base = z.base := by simp [sl_smul, base_smul]
omit [NeZero n] in @[simp] theorem period_sl_smul (γ : SL(n, ℚ_[ℓ])) : (γ • z).period = z.period := z.period_smul (a := γ.1) (by simp)
omit [NeZero n] in @[simp] theorem first_sl_smul (γ : SL(n, ℚ_[ℓ])) : (γ • z).first = z.first := by unfold first; simp
@[simp] theorem isDual_sl_smul (γ : SL(n, ℚ_[ℓ])) : (γ • z).IsDual Q ↔ z.IsDual Q := ⟨fun h => by simpa using h.sl_smul γ⁻¹, (·.sl_smul γ)⟩

theorem second_add_le (u v) : z.second (u + v) ≤ max (z.second u) (z.second v) := by
  simp only [second, max_div_div_right zero_le, Pi.add_apply, add_smul, sum_add_distrib]; gcongr
  exact Finset.sup_le fun i m => (z.base.leg.map_add ..).trans (max_le_max (le_sup_of_le m le_rfl) (le_sup_of_le m le_rfl))
theorem second_const_smul (o : log z.base ≠ 0) (c : ℚ_[ℓ]) (u) : z.second (c • u) = ‖c‖₊ ^ z.base.size * z.second u := by
  obtain ⟨Q, h⟩ := exists_isDual o; simp only [h.second, Pi.smul_apply, smul_assoc, ← smul_sum, Roots.leg_const_smul h.ne]
theorem sup_second (o : log z.base ≠ 0) : (Finset.univ.sup fun j => z.second (Pi.single j 1)) = 1 := by
  obtain ⟨Q, h⟩ := exists_isDual o; simp [h.second, Pi.single_apply, h.sup]
theorem second_le (o : log z.base ≠ 0) (u) : z.second u ≤ ‖u‖₊ ^ z.base.size := by
  obtain ⟨Q, h⟩ := exists_isDual o; rw [h.second]; refine Valuation.map_sum_le _ fun j _ => ?_
  rw [Roots.leg_const_smul h.ne]; exact mul_le_of_le_of_le_one (NNReal.rpow_le_rpow (nnnorm_le_pi_nnnorm ..) (Roots.size_pos h.ne).le) (h.le j)
theorem first_le (l) : z.first l ≤ ‖l‖₊ := IsUltrametricDist.nnnorm_sum_le_of_forall_le fun j _ => by
  rw [nnnorm_smul]; exact mul_le_of_le_of_le_one (nnnorm_le_pi_nnnorm ..) (z.nnnorm_period_le j)

theorem second_smul (o : log z.base ≠ 0) (h : a.det ≠ 0) (u) : (a • z).second u = z.second u ^ ‖a.det‖⁻¹ := by
  obtain ⟨Q, k⟩ := exists_isDual o
  obtain ⟨φ, d, f, e⟩ := Roots.exists_frob_leg k.ne h
  rw [← base_smul] at e
  have : (a • z).IsDual fun j => φ (Q j) := by
    refine ⟨by simp [base_smul, h, o], fun i => ?_, fun j => e _ ▸ NNReal.rpow_le_one (k.le j) (by positivity), k.unit.imp fun j m => by simp [e, m]⟩
    change (a • z).base.leg (((a • z).mat *ᵥ fun j => φ (Q j)) i) = 0
    rw [mat_smul, ← mulVec_mulVec]; refine Roots.leg_mulVec (fun l => ?_) ..
    rw [show (z.mat *ᵥ fun j => φ (Q j)) l = d • φ (∑ j, z.mat l j * Q j) by
      simp only [map_sum, map_mul, smul_sum, ← smul_mul_assoc, mulVec, dotProduct, mat_apply, ← Roots.fn_up (z.entry _ _), ← f]]
    rw [Algebra.smul_def d, map_mul, e]; simp [k.kills, h]
  rw [this.second, k.second, ← e]; simp

theorem second_sl_smul (o : log z.base ≠ 0) (γ : SL(n, ℚ_[ℓ])) : (γ • z).second = z.second := by
  ext1 u; simpa [sl_smul] using second_smul o (a := γ.1) (by simp) u

theorem second_translate (o : log z.base ≠ 0) (h : b.det ≠ 0) : ∃ c > 0, ∀ u, (z.translate b).second (u ᵥ* b) = c * z.second u ^ ‖b.det‖⁻¹ := by
  have e : (z.translate b).base = (b • z).base := by rw [base_smul, base_translate]
  obtain ⟨Q, k⟩ := exists_isDual (z := z.translate b) (by simp [base_translate, h, o])
  obtain ⟨R, l⟩ := exists_isDual (e ▸ k.off)
  obtain ⟨c, m⟩ := l.exists_mul (R := (algebraMap _ Curve).mapMatrix b *ᵥ Q) fun i => by
    change (b • z).base.leg (((b • z).mat *ᵥ _) i) = 0
    rw [mulVec_mulVec, mat_smul, Matrix.mul_assoc, ← mat_translate, ← mulVec_mulVec, ← e]
    exact Roots.leg_mulVec k.kills ..
  have s (u) : (z.translate b).second (u ᵥ* b) = c * z.second u ^ ‖b.det‖⁻¹ := by
    have := m (algebraMap _ _ ∘ u)
    rw [dotProduct_mulVec] at this; rw [← second_smul o h, k.second, l.second, e, mul_comm]
    simpa [dotProduct, vecMul, Algebra.smul_def] using this
  refine ⟨c, pos_iff_ne_zero.2 fun p => ?_, s⟩
  obtain ⟨j, q⟩ := k.unit
  have := s (Pi.single j 1 ᵥ* b⁻¹)
  rw [vecMul_vecMul, nonsing_inv_mul _ h.isUnit, vecMul_one] at this; simp [k.second, Pi.single_apply, q, p] at this

def dual (z : Shtuka K n) : Fin n → K := Classical.epsilon fun d => ∃ Q, z.IsDual Q ∧ ∀ j, ‖toC (d j) - z.base.sharp (Q j)‖₊ ≤ z.base.blur
theorem dual_spec (o : log z.base ≠ 0) : ∃ Q, z.IsDual Q ∧ ∀ j, ‖toC (z.dual j) - z.base.sharp (Q j)‖₊ ≤ z.base.blur := by
  obtain ⟨Q, h⟩ := exists_isDual o
  choose d e using fun j => (InC.dense (K := K)).exists_dist_lt (z.base.sharp (Q j)) (NNReal.coe_pos.2 z.base.blur_pos)
  exact Classical.epsilon_spec (p := fun d : Fin n → K => ∃ Q, z.IsDual Q ∧ ∀ j, ‖toC (d j) - z.base.sharp (Q j)‖₊ ≤ z.base.blur)
    ⟨d, Q, h, fun j => (dist_eq_norm' ..).ge.trans (e j).le⟩
theorem dual_sl_smul (γ : SL(n, ℚ_[ℓ])) : (γ • z).dual = z.dual := by simp [dual]

theorem max_dual (o : log z.base ≠ 0) {u : Fin n → ℚ_[ℓ]} (h : ‖u‖ ≤ 1) : max ‖∑ j, u j • z.dual j‖₊ z.base.blur = max (z.second u) z.base.blur := by
  obtain ⟨Q, k, d⟩ := dual_spec o
  have b (j) := (norm_le_pi_norm u j).trans h
  choose v m using fun j => Roots.exists_tilts (b j)
  have p : (∑ j, u j • Q j, ∑ j, v j * z.base.lead (Q j)) ∈ z.base.tilts k.ne := by
    simpa [prod_mk_sum, Algebra.smul_def] using sum_mem (t := univ) fun j _ => mul_mem (m j _ k.ne) (Roots.lead_mem k.ne (k.le j))
  have q : (∑ j, u j • teich (z.base.lead (Q j)), ∑ j, v j * z.base.lead (Q j)) ∈ Roots.tilts _ Roots.unity_ne := by
    simpa [prod_mk_sum, Algebra.smul_def] using sum_mem (t := univ) fun j _ => mul_mem (m j _ Roots.unity_ne)
      (b := (teich (z.base.lead (Q j)), z.base.lead (Q j))) ⟨by simpa using k.le j, by simp⟩
  refine eq_of_forall_ge_iff fun c => ?_
  simp only [max_le_iff]; refine and_congr_left fun l => ?_
  rw [k.second, Roots.max_tilts p (le_trans (by simp [Roots.blur]) l), ← Roots.max_tilts q (le_trans (by simp [Roots.blur]) l), Roots.leg_unity_eq,
    ← NNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, ← norm_toC (K := K)]
  have : ‖toC (∑ j, u j • z.dual j) - (∑ j, u j • teich (z.base.lead (Q j))).theta‖₊ ≤ c := by
    simp only [map_sum, map_smul, theta_teich, ← sum_sub_distrib, ← smul_sub]
    exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun j _ => (nnnorm_smul ..).trans_le (mul_le_of_le_one_of_le (b j) ((d j).trans l))
  exact ⟨fun h => by simpa only [sub_sub_cancel] using norm_sub_le' h this, fun h => by simpa only [sub_add_cancel] using norm_add_le' (r := c) this h⟩

def Admissible (δ : ℝ≥0) (z : Shtuka K n) : Prop := ∀ A : Submodule ℚ_[ℓ] (Fin n → ℚ_[ℓ]),
  (∃ l, ‖l‖ ≤ 1 ∧ (∀ u ∈ A, u ⬝ᵥ l = 0) ∧ δ ≤ z.first l) ∨ ∃ u ∈ A, ‖u‖ ≤ 1 ∧ δ ≤ z.second u

end Shtuka
end SteinbergForms.Leaf
