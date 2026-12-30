import Gln.GaussianModel.QuaternionForms.Length.Matrix.Law.Basic

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

open MatrixLaw MeasureTheory

variable {A E E' ι κ μ ι' κ' σ : Type} [Ring A] [VField E] [VField E'] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype σ]
  {β α : Type*} [MulAction 𝔖 β] {z : β} {a a' : Matrix ι κ E} {b : Matrix κ μ E} {q : Matrix κ ι E} {c e : E} {s s' r r' ε : ℝ} {t : EReal}

namespace MatrixLaw

theorem lt_v_sum {S : Finset α} {f : α → E} (h : ∀ i ∈ S, s < v (f i)) : s < v (∑ i ∈ S, f i) :=
  Finset.sum_induction f (s < v ·) (fun _ _ => lt_v_add) (by simp) h

def Int (P : Packing e ι) : Prop := ∀ i, 0 ≤ v (P.inj i) ∧ 0 ≤ v (P.proj i)

variable {P : Packing e ι} {Q : Packing e κ}

theorem le_v_pack (p : Int P) (q : Int Q) (h : t ≤ Mx.v a) : t ≤ v (pack P Q a) :=
  le_v_sum fun i _ => le_v_sum fun j _ => (le_v.1 h i j).trans ((QuaternionForms.v_le_mul_left (p i).1 _).trans (QuaternionForms.v_le_mul_right (q j).2 _))

theorem rks_pack_le (p : Int P) (q : Int Q) (h : e ⫫ a) (s : ℝ) : rks s (pack P Q a) ≤ ‖e‖ * Mx.rks s a := by
  have : Nonempty {b : Matrix ι κ E // s < Mx.v b} := ⟨0, by simp⟩
  rw [Mx.rks, Real.mul_iInf_of_nonneg (norm_nonneg _)]
  refine le_ciInf fun ⟨d, l⟩ => ?_
  obtain ⟨g, f, k⟩ := h.symm.exists_copy (a - d)
  refine (QuaternionForms.rks_le (b := pack P Q (g • d)) (l.trans_le (le_v_pack p q (v_copy g).ge)) _).trans_eq ?_
  have := rk_pack P Q k.symm
  rwa [rk_copy, smul_sub, f, pack_sub] at this

theorem rank_full (f : P.Full) : card ι * ‖e‖ = 1 := by
  classical simpa [pack_one, show _ = _ from f, mul_comm] using (rk_pack P P (a := 1) (Apart.of_fixed fun _ => smul_one _).symm).symm

theorem rks_diagonal_le [DecidableEq ι] (d : ι → E) : Mx.rks s (diagonal d) ≤ ∑ i, rks s (d i) := by
  simpa [diagonal_apply, apply_ite (rks s)] using rks_le_sum s (diagonal d)

theorem like_square {a : Matrix ι ι E} (f : P.Full) (p : Int P) (h : e ⫫ a) (k : ∀ i, P.inj i ⫫ a ∧ P.proj i ⫫ a) : Like a (pack P P a) := by
  classical
  refine ⟨fun s => le_antisymm ?_ (by grw [rks_pack_le p p h, ← mul_assoc, rank_full f, one_mul])⟩
  have i : 0 ≤ Mx.v P.swap := le_v.2 fun i j => QuaternionForms.v_mul_nonneg (p j).1 (p i).2
  have := (rks_mid i i s _).trans (rks_diagonal_le fun _ => pack P P a)
  rw [← P.swap_conj (a := a) fun i j l => ⟨(entry_apart (k l).1.symm).symm.commute, (entry_apart (k l).2.symm).symm.commute⟩] at this
  simp only [← mul_assoc, f.swap_swap, one_mul] at this
  simpa [mul_assoc, f.swap_swap] using this

theorem v_of_rks (p : ε ≠ 0) (h : ∀ s, Mx.rks s a = ε * rks s c) : v c = Mx.v a := by
  have (s : ℝ) : s ≤ v c ↔ s ≤ Mx.v a := by rw [le_v_iff_rks, QuaternionForms.le_v_iff_rks]; simp [h, p]
  exact le_antisymm (EReal.ge_of_forall_gt_iff_ge.1 fun s l => (this s).1 l.le) (EReal.ge_of_forall_gt_iff_ge.1 fun s l => (this s).2 l.le)

variable (E σ) in
theorem exists_toOp [DecidableEq σ] [Nonempty σ] : ∃ ρ : Matrix σ σ E →+* E, ∀ a, Like a (ρ a) ∧ rk a = card σ * ‖ρ a‖ ∧
    ((∀ i j, a i j ∈ consts E) → ρ a ∈ consts E) := by
  obtain ⟨ρ, _, e, P, f, h⟩ := exists_packHom (ι := σ) (Const.incl E).toNHom
  refine ⟨ρ.toRingHom, fun a => ?_⟩
  obtain ⟨g, h⟩ := h fun _ => a
  obtain ⟨p, h⟩ := h 0
  simp only [prod_apart] at p
  rw [Act.coe_toRingHom, h]
  refine ⟨⟨fun s => ?_⟩, ?_, fun m => sum_mem fun i _ => sum_mem fun j _ => mul_mem (mul_mem (P.inj i).mem (CField.smul_const g (m i j))) (P.proj j).mem⟩
  · rw [← rks_copy g]
    exact (like_square (f.map _) (fun i => ⟨v_const_nonneg (P.inj i).mem, v_const_nonneg (P.proj i).mem⟩) (NHom.apart _ p.1)
      fun i => ⟨NHom.apart _ (p.2.1.apply i), NHom.apart _ (p.2.2.apply i)⟩).rks s
  · rw [← rkOf_field, rk_pack _ _ (NHom.apart _ p.1), rkOf_field, ← mul_assoc, rank_full (f.map _), one_mul, rk_copy]

end MatrixLaw

theorem Like.poleAt (h : Like a c) (s : ℝ) : Mx.poleAt s a = card ι * poleAt s c := by
  simp [Mx.poleAt, QuaternionForms.poleAt, h.rks, ENNReal.ofReal_mul, lintegral_const_mul']

theorem Like.pole (h : Like a c) : Mx.pole a = card ι * pole c := h.poleAt 0

theorem Like.len (h : Like a c) : Mx.len a = card ι * len c := by
  simp [Mx.len, QuaternionForms.len, h.rks, ← mul_one_sub, ENNReal.ofReal_mul, lintegral_const_mul']

theorem Like.lenTo (h : Like a c) (s : ℝ) : Mx.lenTo s a = card ι * lenTo s c := by
  simp [Mx.lenTo, QuaternionForms.lenTo, h.rks, ← mul_one_sub, integral_const_mul]

theorem Like.mean (h : Like a c) : Mx.mean a = card ι * mean c := by simp [Mx.mean, QuaternionForms.mean, h.len, h.pole, mul_sub]

section
variable [DecidableEq σ] [Nonempty σ]

@[irreducible] def toOp {E σ : Type} [VField E] [Fintype σ] [DecidableEq σ] [Nonempty σ] : Matrix σ σ E →+* E := (exists_toOp E σ).choose

theorem like_toOp (a : Matrix σ σ E) : Like a (toOp a) := by unfold toOp; exact ((exists_toOp E σ).choose_spec a).1
theorem MatrixLaw.rk_toOp (a : Matrix σ σ E) : rk a = card σ * ‖toOp a‖ := by unfold toOp; exact ((exists_toOp E σ).choose_spec a).2.1
theorem toOp_const {a : Matrix σ σ E} (h : ∀ i j, a i j ∈ consts E) : toOp a ∈ consts E := by unfold toOp; exact ((exists_toOp E σ).choose_spec a).2.2 h
@[simp] theorem v_toOp (a : Matrix σ σ E) : v (toOp a) = Mx.v a := v_of_rks (by simp) (like_toOp a).rks
theorem toOp_injective : Injective (toOp : Matrix σ σ E → E) := (injective_iff_map_eq_zero _).2 fun a h => by simpa [h] using rk_toOp a
@[simp] theorem isUnit_toOp {a : Matrix σ σ E} : IsUnit (toOp a) ↔ IsUnit a := by simp [isUnit_iff_rank, isUnit_iff_rk, rk_toOp]

theorem MatrixLaw.toOp_inverse (a : Matrix σ σ E) : toOp (Ring.inverse a) = Ring.inverse (toOp a) := by
  by_cases u : IsUnit a
  · exact (u.map toOp).mul_left_cancel (by simp [← _root_.map_mul, Ring.mul_inverse_cancel, u])
  · simp [u]

@[simp] theorem within_toOp {a : Matrix σ σ E} : Within s s' (toOp a) ↔ Mx.Within s s' a := by
  constructor <;> rintro ⟨u, h, k⟩ <;> constructor <;> simp_all only [← toOp_inverse, v_toOp, isUnit_toOp]

end

namespace MatrixLaw

def tr (n : ℕ) (a : Matrix ι κ E) : E := toOp (pad (Fin (n + 1)) a)

variable (n : ℕ)

@[simp] theorem tr_zero : tr n (0 : Matrix ι κ E) = 0 := by simp [tr]
theorem tr_add : tr n (a + a') = tr n a + tr n a' := by simp [tr, pad_add]
theorem tr_sub : tr n (a - a') = tr n a - tr n a' := by simp [tr, pad_sub]
theorem tr_mul [Fits (Fin (n + 1)) κ] : tr n (a * b) = tr n a * tr n b := by simp [tr, pad_mul]

variable [Fits (Fin (n + 1)) ι] [Fits (Fin (n + 1)) κ]

theorem v_tr : v (tr n a) = Mx.v a := by simp [tr]
theorem le_v_tr (h : t ≤ Mx.v a) : t ≤ v (tr n a) := by rwa [v_tr]
theorem rks_tr : Mx.rks s a = (n + 1) * rks s (tr n a) := by simpa [tr] using (like_toOp (pad (Fin (n + 1)) a)).rks s
theorem rk_tr : rk a = (n + 1) * ‖tr n a‖ := by simpa [tr] using rk_toOp (pad (Fin (n + 1)) a)
theorem poleAt_tr : Mx.poleAt s a = (n + 1) * poleAt s (tr n a) := by simpa [tr] using (like_toOp (pad (Fin (n + 1)) a)).poleAt s

variable (E σ) in
theorem exists_mon [DecidableEq σ] : ∃ ρ : Matrix σ σ E →* E, ∀ a, Like a (ρ a) := by
  cases isEmpty_or_nonempty σ
  · exact ⟨1, fun a => ⟨by simp [Subsingleton.elim a 0]⟩⟩
  · exact ⟨toOp.toMonoidHom, like_toOp⟩

end MatrixLaw

theorem tendsto_rks_atBot (a : Matrix ι κ E) : Tendsto (Mx.rks · a) atBot (𝓝 0) := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  simpa [rks_tr n] using (QuaternionForms.tendsto_rks_atBot (tr n a)).const_mul (n + 1 : ℝ)

theorem tendsto_rks_atTop (a : Matrix ι κ E) : Tendsto (Mx.rks · a) atTop (𝓝 (rk a)) := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  simpa [rks_tr n, rk_tr n] using (QuaternionForms.tendsto_rks_atTop (tr n a)).const_mul (n + 1 : ℝ)

theorem tendsto_rks_right (s : ℝ) (a : Matrix ι κ E) : Tendsto (Mx.rks · a) (𝓝[≥] s) (𝓝 (Mx.rks s a)) := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  simpa [rks_tr n] using (QuaternionForms.tendsto_rks_right s (tr n a)).const_mul (n + 1 : ℝ)

theorem Like.rk (h : Like a c) : rk a = card ι * ‖c‖ :=
  tendsto_nhds_unique (tendsto_rks_atTop a) (by simpa [h.rks] using (QuaternionForms.tendsto_rks_atTop c).const_mul (card ι : ℝ))

theorem rks_add_of_blocks {e : Matrix ι ι E} {f : Matrix κ κ E} (he : 0 ≤ Mx.v e) (hf : 0 ≤ Mx.v f) (ea : e * a = a) (eb : e * a' = 0) (af : a * f = a)
    (bf : a' * f = 0) (s : ℝ) : Mx.rks s (a + a') = Mx.rks s a + Mx.rks s a' := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  simp only [rks_tr n, tr_add]
  rw [QuaternionForms.rks_add_of_blocks (le_v_tr n he) (le_v_tr n hf), mul_add] <;> simp [← tr_mul, *]

theorem Splits.rest (h : Mx.Splits s a q) : s ≤ Mx.v (a - a * q * a) := le_v_of_rks h.null

theorem Splits.tr (h : Mx.Splits s a q) (n : ℕ) [Fits (Fin (n + 1)) ι] [Fits (Fin (n + 1)) κ] : Splits s (tr n a) (tr n q) := by
  constructor <;> simp only [← tr_mul, ← tr_sub, v_tr, h.quasi, h.left, h.right, h.inv, h.rest]
  simpa [rks_tr n, Nat.cast_add_one_ne_zero] using h.null

structure MatrixLaw.Retract [DecidableEq ι] (y : Matrix ι σ E) (x : Matrix σ ι E) : Prop where
  eq : y * x = 1
  left : 0 ≤ Mx.v y
  right : 0 ≤ Mx.v x

omit [Fintype μ] in
theorem MatrixLaw.Retract.cancel [DecidableEq ι] {y : Matrix ι σ E} {x} (h : Retract y x) (d : Matrix ι μ E) : y * (x * d) = d := by
  rw [← Matrix.mul_assoc, h.eq, Matrix.one_mul]

theorem MatrixLaw.Retract.mul [DecidableEq ι] [DecidableEq σ] {y : Matrix ι σ E} {y' : Matrix σ μ E} {x x'} (h : Retract y x) (k : Retract y' x') :
    Retract (y * y') (x' * x) := ⟨by rw [Matrix.mul_assoc, k.cancel, h.eq], v_mul_nonneg h.left k.left, v_mul_nonneg k.right h.right⟩

theorem MatrixLaw.exists_conj_scalar [DecidableEq ι] (a : Matrix ι ι E) : ∃ (S : Matrix ι ι E) (c : E), Retract S S ∧ S * a * S = diagonal fun _ => c := by
  obtain ⟨S, b, i, h⟩ := exists_scalar (Const.incl E).toNHom fun _ : Unit => a
  have p : 0 ≤ Mx.v (S.map (Const.incl E).toNHom) := le_v.2 fun i j => v_const_nonneg (S i j).mem
  have i := congrArg (Const.incl E).toNHom.toRingHom.mapMatrix i
  rw [_root_.map_mul, _root_.map_one] at i
  exact ⟨_, _, ⟨i, p, p⟩, h ()⟩

theorem MatrixLaw.exists_pad_scalar [DecidableEq ι] [DecidableEq κ] (a : Matrix ι κ E) :
    ∃ (n : ℕ) (x : Matrix (Fin n) ι E) (y : Matrix κ (Fin n) E) (x' y' c : _), Retract x' x ∧ Retract y y' ∧ x * a * y = diagonal fun _ => c := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  obtain ⟨S, c, i, h⟩ := exists_conj_scalar (pad (Fin (n + 1)) a)
  exact ⟨_, _, _, _, _, c, .mul ⟨slot_slot, v_slot', v_slot⟩ i, .mul ⟨slot_slot, v_slot', v_slot⟩ i, by simpa only [pad, Matrix.mul_assoc] using h⟩

theorem Splits.of_conj [DecidableEq ι] [DecidableEq κ] {x : Matrix ι' ι E} {y : Matrix κ κ' E} {x' y' q} (h : Mx.Splits s (x * a * y) q)
    (p : Retract x' x) (r : Retract y y') : Mx.Splits s a (y * q * x) := by
  refine ⟨?_, ?_, ?_, v_mid r.left p.right h.inv, le_antisymm ?_ (rks_nonneg ..)⟩
  · simpa only [Matrix.mul_assoc] using congrArg (y * · * x) h.quasi
  · simpa only [Matrix.mul_assoc, p.cancel] using v_mid p.left p.right h.left
  · simpa only [Matrix.mul_assoc, r.eq, Matrix.mul_one] using v_mid r.left r.right h.right
  · simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, p.cancel, r.eq, Matrix.mul_one] using (rks_mid p.left r.right s _).trans h.null.le

theorem splits_diagonal [DecidableEq ι] {c d : ι → E} (k : ∀ i, Splits s (c i) (d i)) : Mx.Splits s (diagonal c) (diagonal d) := by
  constructor <;> simp only [diagonal_mul_diagonal, diagonal_sub, le_v_diagonal, (k _).quasi, (k _).left, (k _).right, (k _).inv, implies_true]
  exact le_antisymm ((rks_diagonal_le _).trans (by simp [(k _).null])) (rks_nonneg ..)

theorem exists_splits (s : ℝ) (a : Matrix ι κ E) : ∃ q, Mx.Splits s a q := by
  classical
  obtain ⟨n, x, y, x', y', c, p, r, e⟩ := exists_pad_scalar a
  obtain ⟨q, k⟩ := QuaternionForms.exists_splits s c
  exact ⟨_, Splits.of_conj (e ▸ splits_diagonal fun _ => k) p r⟩

theorem exists_splits_apart (s : ℝ) (h : a ⫫ z) : ∃ q, Mx.Splits s a q ∧ q ⫫ z := by
  obtain ⟨q, k⟩ := exists_splits s a
  obtain ⟨g, f, p⟩ := h.exists_copy q
  refine ⟨g • q, ?_, p⟩
  rw [← f]; constructor <;> simp only [← copy_mul, ← smul_sub, v_copy, rks_copy, k.quasi, k.left, k.right, k.inv, k.null]

theorem Splits.rank (h : Mx.Splits s a q) : rk q = Mx.rks s a := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  rw [rks_tr n, rk_tr n, (h.tr n).rank]

theorem Splits.rank_left (h : Mx.Splits s a q) : rk (a * q) = Mx.rks s a := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  rw [rks_tr n, rk_tr n, tr_mul, (h.tr n).rank_left]

theorem Splits.rank_right (h : Mx.Splits s a q) : rk (q * a) = Mx.rks s a := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  rw [rks_tr n, rk_tr n, tr_mul, (h.tr n).rank_right]

theorem Splits.rank_first (h : Mx.Splits s a q) : rk (a * q * a) = Mx.rks s a := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  rw [rks_tr n, rk_tr n, tr_mul, tr_mul, (h.tr n).rank_first]

theorem Splits.idem_left (h : Mx.Splits s a q) : a * q * (a * q) = a * q := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc q, h.quasi]
theorem Splits.idem_right (h : Mx.Splits s a q) : q * a * (q * a) = q * a := by rw [← Matrix.mul_assoc, h.quasi]

theorem Splits.rks_first (h : Mx.Splits s a q) (r : ℝ) : Mx.rks r (a * q * a) = Mx.rks (min r s) a := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  simp only [rks_tr n, tr_mul, (h.tr n).rks_first]

theorem Splits.rks_rest (h : Mx.Splits s a q) (r : ℝ) : Mx.rks r (a - a * q * a) = Mx.rks (max r s) a - Mx.rks s a := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  simp only [rks_tr n, tr_sub, tr_mul, (h.tr n).rks_rest, mul_sub]

theorem exists_le_v_rank (s : ℝ) (a : Matrix ι κ E) : ∃ a', s ≤ Mx.v a' ∧ Mx.rks s a' = 0 ∧ rk (a - a') = Mx.rks s a :=
  let ⟨_, h⟩ := exists_splits s a
  ⟨_, h.rest, h.null, by simpa using h.rank_first⟩

@[simp] theorem rks_map (φ : E →ᵥ E') : Mx.rks s (a.map φ) = Mx.rks s a := by
  obtain ⟨q, h⟩ := exists_splits s a
  have m {ι κ μ : Type} [Fintype κ] (a : Matrix ι κ E) (b : Matrix κ μ E) : a.map φ * b.map φ = (a * b).map φ := by ext; simp [mul_apply]
  rw [← h.rank, ← rk_map (φ := φ) (by simp)]
  refine (Splits.rank ?_).symm
  constructor <;> simp only [m, v_map, h.quasi, h.left, h.right, h.inv]
  exact rks_eq_zero_iff.2 fun i j => by
    simpa only [m, Matrix.sub_apply, map_apply, ← _root_.map_sub, φ.rks_map] using rks_eq_zero_iff.1 h.null i j

theorem MatrixLaw.rks_pack' {P : Packing e ι} {Q : Packing e κ} (p : Int P) (q : Int Q) (h : e ⫫ a) (s : ℝ) : rks s (pack P Q a) = ‖e‖ * Mx.rks s a := by
  obtain ⟨d, k, l⟩ := exists_splits_apart s h.symm
  have ca i j : Commute e (a i j) := (entry_apart h.symm).symm.commute
  have cd i j : Commute e (d i j) := (entry_apart l).symm.commute
  rw [← k.rank]
  refine (QuaternionForms.Splits.rank ?_).symm.trans (rk_pack Q P l.symm)
  constructor <;> try simp only [← pack_mul _ _ _ _ ca, ← pack_mul _ _ _ _ cd, ← pack_sub, k.quasi]
  exacts [le_v_pack p p k.left, le_v_pack q q k.right, le_v_pack q p k.inv, le_v_pack p q k.rest, le_antisymm
    ((rks_pack_le p q (h.symm.of₂ l fun g x y => by simp only [smul_sub, copy_mul, x, y]).symm s).trans (by simp [k.null])) (by simp)]

omit [Fintype ι] in
theorem MatrixLaw.int_incl {e : 𝒪 E} (P : Packing e ι) : Int (P.map (𝒪.incl E)) := by simp [MatrixLaw.Int]

theorem rks_pack {e : 𝒪 E} (P : Packing e ι) (Q : Packing e κ) (h : e ⫫ a) (s : ℝ) :
    rks s (pack (P.map (𝒪.incl E)) (Q.map (𝒪.incl E)) a) = ‖(e : E)‖ * Mx.rks s a := rks_pack' (int_incl P) (int_incl Q) (NHom.apart _ h) s

theorem poleAt_pack {e : 𝒪 E} (P : Packing e ι) (Q : Packing e κ) (h : e ⫫ a) (s : ℝ) :
    poleAt s (pack (P.map (𝒪.incl E)) (Q.map (𝒪.incl E)) a) = .ofReal ‖(e : E)‖ * Mx.poleAt s a := by
  simp only [poleAt, Mx.poleAt, rks_pack P Q h, ENNReal.ofReal_mul (norm_nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem v_pack {e : 𝒪 E} (P : Packing e ι) (Q : Packing e κ) (h : e ⫫ a) (n : e ≠ 0) : v (pack (P.map (𝒪.incl E)) (Q.map (𝒪.incl E)) a) = Mx.v a := by
  have n : ‖(e : E)‖ ≠ 0 := fun h => n (𝒪.ext (norm_eq_zero.1 h))
  exact v_of_rks (inv_ne_zero n) fun s => by rw [rks_pack P Q h, inv_mul_cancel_left₀ n]

theorem like_pack {e : 𝒪 E} {P : Packing e ι} (f : P.Full) (Q : Packing e κ) (h : e ⫫ a) : Like a (pack (P.map (𝒪.incl E)) (Q.map (𝒪.incl E)) a) :=
  ⟨fun s => by rw [rks_pack' (int_incl P) (int_incl Q) (NHom.apart _ h), ← mul_assoc, rank_full (f.map _), one_mul]⟩

end QuaternionForms.Mx
