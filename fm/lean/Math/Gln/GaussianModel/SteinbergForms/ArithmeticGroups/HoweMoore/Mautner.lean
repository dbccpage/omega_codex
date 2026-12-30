import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SpecialLinear
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HoweMoore.RootGroupsMautner

noncomputable section

namespace SteinbergForms.Howe

open Filter Topology
open Matrix hiding transvection
open Matrix.SpecialLinearGroup (transvection transvection_coe diag2n)
open SteinbergRankThree.Howe (seminorm_mul_mul)
open scoped MatrixGroups

variable [Base] {R K α : Type*} [CommRing R] [NontriviallyNormedField K] {i j : Fin n}

def shear (i : Fin n) (r : Fin n → R) : SL(n, R) :=
  ⟨1 + vecMulVec (Pi.single i 1) (Function.update r i 0), by rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp⟩

theorem shear_apply (r : Fin n → R) (a b) : (shear i r).1 a b = if a = b then 1 else if a = i then r b else 0 := by
  simp only [shear, Matrix.add_apply, one_apply, vecMulVec_apply, Pi.single_apply, Function.update_apply]
  grind

theorem shear_add (r s : Fin n → R) : shear i (r + s) = shear i r * shear i s := by
  refine Subtype.ext (show 1 + _ = (1 + _) * (1 + _) from ?_)
  have := Function.update_add r s i 0 0
  rw [add_zero] at this
  simp [this, mul_add, add_mul, vecMulVec_mul_vecMulVec, vecMulVec_add, add_assoc]

theorem shear_neg (r : Fin n → R) : shear i (-r) = (shear i r)⁻¹ :=
  map_inv (MonoidHom.mk' (fun r : Multiplicative (Fin n → R) => shear i r.toAdd) fun _ _ => shear_add ..) (.ofAdd r)

theorem shear_row {r : Fin n → R} (h : r i = 1) : (shear i r).1 i = r := by
  ext b; rw [shear_apply]; grind

theorem tendsto_transvection (h : i ≠ j) : Tendsto (transvection h) (𝓝 (0 : K)) (𝓝 1) := by
  refine Continuous.tendsto' (Continuous.subtype_mk (continuous_const.add (continuous_matrix fun a b => ?_)) _) _ _ (SpecialLinearGroup.transvection_coeff_zero h)
  exact continuous_id.if_const _ continuous_const

section
variable {ν : GroupSeminorm SL(n, K)} (cont : Tendsto ν (𝓝 1) (𝓝 0))
include cont

theorem seminorm_diag (h : i ≠ j) (z : ∀ t, ν (transvection h t) = 0) {c : K} (hc : c ≠ 0) : ν (diag2n h c hc) = 0 := by
  have t := cont.comp (tendsto_transvection h.symm)
  have s : Tendsto (fun e : K => -(c * e)) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine le_antisymm (ge_of_tendsto (x := 𝓝[≠] (0 : K)) ((add_zero (0 : ℝ) ▸ t.add (t.comp s)).mono_left nhdsWithin_le_nhds) ?_) (apply_nonneg ..)
  filter_upwards [self_mem_nhdsWithin] with e (he : e ≠ 0)
  have : diag2n h c hc = transvection h ((c - 1) / e) * transvection h.symm e * transvection h ((c⁻¹ - 1) / e) * transvection h.symm (-(c * e)) := by
    refine Subtype.ext ?_
    simp only [Matrix.SpecialLinearGroup.coe_mul, transvection_coe, mul_add, add_mul, mul_one, one_mul, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ h, single_mul_single_of_ne _ _ _ _ h.symm, zero_mul, diag2n]
    ext a b
    simp only [Matrix.add_apply, single_apply, one_apply, diagonal_apply, Matrix.zero_apply]
    grind
  rw [this]
  exact (map_mul_le_add ..).trans_eq (by rw [seminorm_mul_mul ν (z _) (z _)]; rfl)

theorem seminorm_root (h : i ≠ j) {g : SL(n, K)} {d} (e : g.1 = diagonal d) (z : ν g = 0) (ne : ‖d i‖ ≠ ‖d j‖) (t) : ν (transvection h t) = 0 := by
  have k t : ν (transvection h (d i * t)) = ν (transvection h (d j * t)) := by
    rw [← seminorm_mul_mul ν z (v := g⁻¹) (by simpa) (transvection h (d j * t))]
    refine congrArg ν (eq_mul_inv_of_mul_eq (Subtype.ext ?_))
    ext a b
    simp only [Matrix.SpecialLinearGroup.coe_mul, transvection_coe, e, mul_diagonal, diagonal_mul, Matrix.add_apply, single_apply, one_apply]
    grind
  generalize d i = a, d j = b at ne k
  wlog lt : ‖a‖ < ‖b‖ generalizing a b
  · exact this b a ne.symm (fun t => (k t).symm) ((not_lt.1 lt).lt_of_ne ne.symm)
  have p := (norm_nonneg a).trans_lt lt
  have s : Tendsto (fun N : ℕ => (a / b) ^ N * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := a / b) (by rwa [norm_div, div_lt_one p])).mul_const t
  refine tendsto_const_nhds_iff.1 ((cont.comp ((tendsto_transvection h).comp s)).congr fun N => ?_)
  have := norm_pos_iff.1 p
  induction N with
  | zero => simp
  | succ N ih =>
    have := k ((a / b) ^ N * t / b)
    rw [mul_div_cancel₀ _ ‹_›] at this
    refine .trans ?_ (this.trans ih)
    exact congrArg (fun t => ν (transvection h t)) (by ring)

theorem seminorm_eq_zero (h : i ≠ j) (z : ∀ t, ν (transvection h t) = 0) (g) : ν g = 0 := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have step {i j : Fin n} (h : i ≠ j) (z) {a b : Fin n} (p : a ≠ b) (o : a = i ∨ b = i) :=
    seminorm_root cont p rfl (seminorm_diag cont h z (norm_pos_iff.1 (one_pos.trans hc))) <| by
      have := inv_lt_one_of_one_lt₀ hc
      simp only [apply_ite norm, norm_inv, norm_one]
      grind
  have r (a b : Fin n) (p : a ≠ b) : ∀ t, ν (transvection p t) = 0 :=
    if e : a = i then step h z p (.inl e) else step e (step h z e (.inr rfl)) p (.inl rfl)
  exact SpecialLinearGroup.diagonal_transvection_induction' (ν · = 0) g (fun i j h _ => seminorm_diag cont h (r i j h)) r
    fun u v a b => by simpa using seminorm_mul_mul ν a b 1

end

theorem exists_conj {x y : Fin n → K} (hx : x ≠ 0) (hy : y ≠ 0) (h : y ⬝ᵥ x = 0) :
    ∃ (k : SL(n, K)) (i j : Fin n) (a b : K), i ≠ j ∧ (fun r => k.1 r i) = a • x ∧ k⁻¹.1 j = b • y := by
  obtain ⟨i, hi : x i ≠ 0⟩ := Function.ne_iff.1 hx
  obtain ⟨A, e⟩ : ∃ A : SL(n, K), (fun r => A.1 r i) = (x i)⁻¹ • x := ⟨(shear i _).transpose, shear_row (inv_mul_cancel₀ hi)⟩
  have c : y ᵥ* A.1 ᵥ* A⁻¹.1 = y := by rw [vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul]; simp
  have z : (y ᵥ* A.1) i = 0 := show y ⬝ᵥ (fun r => A.1 r i) = 0 by simp [e, h]
  generalize y ᵥ* A.1 = w at c z
  obtain ⟨j, hj : w j ≠ 0⟩ := Function.ne_iff.1 (show w ≠ 0 by rintro rfl; simp [hy.symm] at c)
  have ne : i ≠ j := by rintro rfl; exact hj z
  refine ⟨A * (shear j ((w j)⁻¹ • w))⁻¹, i, j, _, (w j)⁻¹, ne, .trans (funext fun r => ?_) e, ?_⟩
  · rw [← shear_neg]; simp [mul_apply, shear_apply, z]
  · rw [_root_.mul_inv_rev, inv_inv, Matrix.SpecialLinearGroup.coe_mul, mul_apply_eq_vecMul, shear_row (inv_mul_cancel₀ hj), smul_vecMul, c]

theorem conj_transvection (g : SL(n, K)) (h : i ≠ j) (t) : (g * transvection h t * g⁻¹).1 = 1 + t • vecMulVec (fun r => g.1 r i) (g⁻¹.1 j) := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, transvection_coe, mul_one_add, add_mul]
  congr 1
  · exact congrArg Subtype.val (mul_inv_cancel g)
  · ext u v
    simp [mul_apply, single_apply, vecMulVec_apply, ite_and]; ring

variable [ProperSpace K]

theorem exists_direction (l : Ultrafilter α) {x : α → Fin n → K} (h : ∀ a, x a ≠ 0) :
    ∃ c : α → K, (∀ a, ‖c a‖ = ‖x a‖⁻¹) ∧ ∃ y ≠ 0, Tendsto (fun a => c a • x a) l (𝓝 y) := by
  have (a : α) : ∃ c : K, ‖c‖ = ‖x a‖⁻¹ := by
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖x a i‖
    exact ⟨(x a i)⁻¹, by rw [norm_inv, (norm_le_pi_norm (x a) i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)]⟩
  choose c hc using this
  obtain ⟨y, s, t⟩ := (isCompact_sphere (0 : Fin n → K) 1).ultrafilter_le_nhds' (l.map fun a => c a • x a)
    (Ultrafilter.mem_map.2 (univ_mem' fun a => by simp [norm_smul, hc, h]))
  exact ⟨c, hc, y, by rintro rfl; simp at s, t⟩

theorem exists_expanding {l : Ultrafilter α} {g : α → SL(n, K)} (h : Tendsto g l (cocompact _)) :
    ∃ i j, i ≠ j ∧ Tendsto (fun a => ‖fun r => (g a).1 r i‖ * ‖(g a)⁻¹.1 j‖) l atTop := by
  by_contra! no
  have off i j (h : i ≠ j) r s : ∃ z, Tendsto (fun a => (g a).1 r i * (g a)⁻¹.1 j s) l (𝓝 z) := by
    obtain ⟨R, e⟩ := not_forall.1 (mt tendsto_atTop.2 (no i j h))
    refine ((isCompact_closedBall (0 : K) R).ultrafilter_le_nhds' (l.map _) ((Ultrafilter.eventually_not.2 e).mono fun a e => ?_)).imp fun _ h => h.2
    exact mem_closedBall_zero_iff.2 ((norm_mul_le_of_le (norm_le_pi_norm (fun r => (g a).1 r i) r) (norm_le_pi_norm _ s)).trans (not_le.1 e).le)
  have all i j r s : ∃ z, Tendsto (fun a => (g a).1 r i * (g a)⁻¹.1 j s) l (𝓝 z) := by
    obtain h | rfl := ne_or_eq i j
    · exact off i j h r s
    obtain ⟨j, h⟩ := exists_ne i
    choose z t using off
    refine ⟨_, (tendsto_finsetSum .univ fun u _ => (t i j h.symm r u).mul (t j i h u s)).congr fun a => ?_⟩
    have : ∑ u, (g a)⁻¹.1 j u * (g a).1 u j = 1 := (congrArg (fun x : SL(n, K) => x.1 j j) (inv_mul_cancel (g a))).trans (one_apply_eq j)
    refine .trans ?_ ((congrArg _ this).trans (mul_one _))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  choose z t using all
  have b r i : ∃ R, ∀ᶠ a in l, ‖(g a).1 r i‖ ≤ R := by
    have : Tendsto (fun a => (g a).1 r i • (g a)⁻¹.1) l (𝓝 (of fun j s => z i j r s)) := tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 (t i j r)
    obtain ⟨R, e⟩ := ((continuous_id.matrix_det.tendsto _).comp this).norm.isBoundedUnder_le
    refine ⟨max 1 R, (eventually_map.1 e).mono fun a e => le_max_iff.2 ((le_total _ _).imp_right fun o => (le_self_pow₀ o n_ne_zero).trans ?_)⟩
    simpa [-Matrix.SpecialLinearGroup.coe_inv] using e
  choose R b using b
  have c : IsCompact {x : Mat K | ∀ r i, x r i ∈ Metric.closedBall 0 (R r i)} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall ..
  obtain ⟨a, p, q⟩ := ((eventually_all.2 fun r => eventually_all.2 (b r)).and (h (SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage c).compl_mem_cocompact)).exists
  exact q fun r i => by simpa using p r i

theorem exists_root {l : Ultrafilter α} {g : α → SL(n, K)} (h : Tendsto g l (cocompact _)) : ∃ (k : SL(n, K)) (i j : Fin n) (h : i ≠ j), ∀ t,
    ∃ v : α → SL(n, K), Tendsto v l (𝓝 1) ∧ Tendsto (fun a => g a * v a * (g a)⁻¹) l (𝓝 (k * transvection h t * k⁻¹)) := by
  obtain ⟨i, j, ne, big⟩ := exists_expanding h
  have o a i j : (g a)⁻¹.1 j ⬝ᵥ (fun r => (g a).1 r i) = (1 : Mat K) j i := congrArg (fun x : SL(n, K) => x.1 j i) (inv_mul_cancel (g a))
  obtain ⟨c, hc, x, hx, tx⟩ := exists_direction l (x := fun a r => (g a).1 r i) fun a e => by simpa [e] using o a i i
  obtain ⟨d, hd, y, hy, ty⟩ := exists_direction l (x := fun a => (g a)⁻¹.1 j) fun a e => by have := o a j j; rw [e] at this; simp at this
  have p := tx.prodMk_nhds ty
  obtain ⟨k, i', j', u, w, ne', hu, hw⟩ := exists_conj hx hy <| tendsto_nhds_unique (((continuous_snd.dotProduct continuous_fst).tendsto _).comp p) <|
    tendsto_const_nhds.congr fun a => by simp only [Function.comp, smul_dotProduct, dotProduct_smul, o]; simp [ne.symm]
  have s : Tendsto (fun a => c a * d a) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (big.inv_tendsto_atTop.congr fun a => by rw [norm_mul, hc, hd, ← mul_inv]; rfl)
  refine ⟨k, i', j', ne', fun t => ⟨fun a => transvection ne (t * u * w * (c a * d a)), (tendsto_transvection ne).comp (by simpa using s.const_mul (t * u * w)), ?_⟩⟩
  refine SpecialLinearGroup.isClosedEmbedding_val.tendsto_nhds_iff.2 (show Tendsto (fun a => (g a * _ * (g a)⁻¹).1) _ _ from ?_)
  simp only [conj_transvection, hu, hw]
  have : Continuous fun p : (Fin n → K) × (Fin n → K) => 1 + (t * u * w) • vecMulVec p.1 p.2 := by fun_prop
  convert (this.tendsto _).comp p using 2 <;> ext <;> simp [vecMulVec_apply] <;> ring

end SteinbergForms.Howe
