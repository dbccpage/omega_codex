import Gln.GaussianModel.QuaternionForms.Cover.ValuationExtension.ConjugateSums
import Gln.GaussianModel.QuaternionForms.Cover.ValuationExtension.Equicontinuity
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Subfield.Theorems
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Rescaling.Theorems

noncomputable section
namespace QuaternionForms.Extend
open GaussianFoundations.Laurent Set Function Filter Topology

variable {F L E N G : Type} [VField F] [VField L] [VField E] [OpField N] [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]

theorem exists_image {φ : F →ₒ N} (s : φ.SameConstants) (τ : N →ₒ E) (ext : ∀ x, v (τ (φ x)) = v x) :
    ∃ (K : Type) (_ : VField K) (ψ : N →ₒ K) (j : K →ᵥ E), Surjective ψ ∧ ∀ a, j (ψ a) = τ a := by
  let i : F →ᵥ E := ⟨τ.comp φ, ext⟩
  obtain ⟨K, _, j, r, -⟩ := exists_valuedSubfield (i.int.comp (𝒪.ofConst F)) τ.toRingHom.range τ.isometry.isClosedEmbedding.isClosed_range
    (by rintro g _ ⟨a, rfl⟩; exact ⟨g • a, map_smul τ g a⟩)
    (by
      rintro _ ⟨a, rfl⟩
      by_cases u : IsUnit (τ a)
      · obtain ⟨a, rfl⟩ : IsUnit a := by simpa [isUnit_iff_rank] using u
        exact ⟨↑a⁻¹, (Ring.inverse_unit (a.map τ.toRingHom.toMonoidHom)).symm⟩
      · simp [Ring.inverse_non_unit _ u])
    (fun _ => ⟨_, rfl⟩)
    (fun g T x c f m => by
      choose y e using m
      obtain ⟨θ, u, l, k⟩ := s.comp (φ := Const.incl F) (CField.serves F) g T y c f
      exact ⟨θ, u, l, fun n => by simpa [← e, show ∀ x, i x = τ (φ x) from fun _ => rfl] using congrArg τ (k n)⟩)
    fun ε p => let ⟨a, w⟩ := exists_within F (half_lt_self p); ⟨i a, ⟨_, rfl⟩, _, half_pos p, i.within_map.2 w⟩
  obtain ⟨ψ, e⟩ := τ.exists_comp_eq j.toOpHom fun x => r.ge ⟨x, rfl⟩
  exact ⟨K, _, ψ, j, fun y => (r.le ⟨y, rfl⟩).imp fun x h => j.injective ((DFunLike.congr_fun e x).trans h), DFunLike.congr_fun e⟩

def block (e : Fin 2 → Fin 2 → N) (p q r s : N) : N := e 0 0 * p + e 0 1 * q + e 1 0 * r + e 1 1 * s

theorem block_mul {e : Fin 2 → Fin 2 → N} (u : ∀ i j k l, e i j * e k l = if j = k then e i l else 0) {p q r s : N} (a : ∀ i j, (p, q, r, s) ⫫ e i j)
    (p' q' r' s') : block e p q r s * block e p' q' r' s' = block e (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') := by
  simp only [prod_apart, forall_and] at a
  have k {x : N} (h : ∀ i j, x ⫫ e i j) (y i j k l) : e i j * x * (e k l * y) = e i j * e k l * (x * y) := (h k l).commute.mul_mul_mul_comm ..
  simp [block, add_mul, mul_add, k a.1, k a.2.1, k a.2.2.1, k a.2.2.2, u]; abel

variable [VComplete F] {φ : F →ᵥ L} {ρ : OpAction G L} (o : ρ.Over φ.toOpHom) (f : ρ.Faithful) {τ : L →ₒ E} (ext : ∀ x, v (τ (φ x)) = v x)
include o f ext

theorem eq_zero_of_opposite {t t' : F} {r δ : ℝ} (bt : r ≤ v (φ t)) (bt' : r ≤ v (φ t')) (i : φ t' * φ t = 1) {x c : L} {c' : E} (d0 : 0 < δ)
    (p : δ < v c) (p' : δ < v c') (e : φ t * x = c * x) (e' : τ x = c' * τ (φ t * x)) : x = 0 := by
  by_contra n
  rw [← ne_eq, ← norm_pos_iff] at n
  have cancel y : τ (φ t') * τ (φ t * y) = τ y := by rw [← map_mul, ← mul_assoc, i, one_mul]
  obtain ⟨ε, e0, C, dev⟩ := exists_deviations r d0 (show 0 < ‖x‖ / 2 * (1 / 2) by positivity)
  obtain ⟨a, y, la, ly, yx, steady⟩ := exists_steady ρ x (lt_min e0 (half_pos n))
  obtain ⟨c, bc, sc, ec⟩ := exists_fault bt p e yx
  obtain ⟨c', bc', sc', ec'⟩ := exists_fault (r := r) (by simpa [ext] using bt') p' ((cancel x).trans e') (map_dvd τ (mul_dvd_mul_left (φ t) yx))
  simp only [OpHom.rank_map, rank_unit_mul (.of_mul_eq_one_right _ i)] at sc'
  rw [cancel, ec] at ec'
  have powers m : ∃ (A Y D : L) (T : F) (D' : E), ‖A‖ = ‖a‖ ^ m ∧ IsPow c m D ∧ IsPow c' m D' ∧ φ T * Y = D * Y ∧ τ Y = D' * τ (D * Y) ∧
      ∀ g, y ∣ ρ g a → Y ∣ ρ g A := by
    induction m with
    | zero => exact ⟨1, 1, 1, 1, 1, by simp, .zero, .zero, by simp⟩
    | succ m ih =>
      obtain ⟨A, Y, D, T, D', n, w, w', h, h', dv⟩ := ih
      obtain ⟨g, ap⟩ := exists_apart_copy (a, y, c, t, c') (A, Y, D, D')
      simp only [Prod.smul_mk, prod_apart, apart_prod] at ap
      casesm* _ ∧ _
      refine ⟨A * g • a, Y * g • y, _, T * g • t, _, ?_, w.succ g (by apart), w'.succ g (by apart), ?_, ?_, fun d k => ?_⟩
      · rw [Apart.rank_mul (by apart), n, rank_smul, pow_succ]
      · rw [map_mul, (show φ (g • t) ⫫ Y by apart).commute.mul_mul_mul_comm, (show g • c ⫫ Y by apart).commute.mul_mul_mul_comm, h,
          map_smul, ← smul_mul', ec, smul_mul']
      · rw [(show g • c ⫫ Y by apart).commute.mul_mul_mul_comm, map_mul τ (D * Y), (show g • c' ⫫ τ (D * Y) by apart).commute.mul_mul_mul_comm,
          ← h', ← smul_mul', map_smul, ← smul_mul', ← ec', map_mul, map_smul]
      · obtain ⟨Z, z⟩ := dv d k
        rw [map_mul, map_smul]
        refine dvd_trans ?_ (mul_dvd_mul_left _ (map_dvd (MulSemiringAction.toRingHom 𝔖 L g) k))
        change _ ∣ _ * g • y
        rw [(show ρ d A ⫫ g • y by apart).commute.eq, (show Y ⫫ g • y by apart).commute.eq]
        exact mul_dvd_mul_left _ ⟨Z, z⟩
  choose A Y D T D' nA w w' h h' dv using powers
  have ha : ‖x‖ / 2 ≤ ‖a‖ := by linarith [min_le_right ε (‖x‖ / 2)]
  have hy : ‖y‖ - ‖x‖ ≤ ε := by linarith [min_le_left ε (‖x‖ / 2)]
  have pos m : 0 < ‖A m‖ := nA m ▸ pow_pos (by linarith) m
  obtain ⟨b, hb, eq⟩ := exists_spans ρ (hyperfilter ℕ) pos (steady.mono fun g k m => dv m g k)
  have small s ε (e : 0 < ε) : ∀ᶠ m in hyperfilter ℕ, C s * (‖x‖ / 2 * (1 / 2)) ^ m ≤ ε * ‖b m‖ := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (C s)
    filter_upwards [Nat.hyperfilter_le_atTop (this.eventually_le_const (u := ε) (by simpa))] with m k
    rw [mul_pow, mul_left_comm, mul_comm]
    exact mul_le_mul k (le_trans (by rw [nA]; gcongr) (hb m).1) (by positivity) e.le
  choose q γ e iq iγ bq left idem ne using fun m => exists_basis o.constants (b m)
  choose Z hZ using fun m => (hb m).2.trans (bq m)
  have hq m : φ (T m) * q m = D m * q m := by rw [hZ, ← mul_assoc, h, mul_assoc]
  refine false_of_equicontinuous o f ext (a := fun m => φ (T m) * q m) (ν := fun m => ‖b m‖) (fun m => (pos m).trans_le (hb m).1) (fun _ => rank_le_one _)
    (fun m => (rank_mul_le_right ..).trans (let ⟨_, e⟩ := bq m; e ▸ rank_mul_le_left ..)) (fun ε p => ?_) (fun s ε p => (small s ε p).mono fun m k => ?_)
    ((small 0 _ one_half_pos).mono fun m k => ?_)
  · obtain ⟨W, w, k⟩ := eq ε p
    refine ⟨W, w, k.mono fun m ⟨B, r, d⟩ g i => ?_⟩
    obtain ⟨z, hz⟩ := (d g i).trans (map_dvd _ (bq m))
    obtain ⟨z', hz'⟩ : B ∣ q m := dvd_trans (by simpa using d 1 (mem_of_mem_nhds w)) (bq m)
    have fr := rank_frobenius (φ (γ m)) B (z - z')
    have lo := rank_mul_le_left (φ (γ m) * B) z'
    have fix x : ρ g⁻¹ (φ x) = φ x := o.fixes _ x
    rw [mul_assoc, ← hz', left, φ.rank_map, ne] at lo
    rw [mul_assoc, mul_sub B, ← hz, ← hz', show φ (γ m) * (ρ g⁻¹ (q m) - q m) = 0 by rw [mul_sub, left, ← fix, ← map_mul, left, fix, sub_self], norm_zero] at fr
    rw [map_mul, fix, ← mul_sub]
    exact (rank_mul_le_right ..).trans (by linarith)
  · rw [hq]; exact (rks_mul_int_le (iq m) ..).trans ((dev bc (sc.trans hy) (w m) s).trans k)
  · have l := (rks_int_mul_le ((iγ m).trans (ext _).ge) _ _).trans (rks_mul_le 0 0 (D' m) (τ (φ (T m) * q m)))
    rw [show D' m * τ (φ (T m) * q m) = τ (q m) by rw [hZ, ← mul_assoc, h, map_mul τ _ (Z m), ← mul_assoc, ← h', map_mul], ← map_mul, left,
      rks_idem (e := τ (φ (e m))) (by simp only [← map_mul, idem]) (by simp), τ.rank_map, φ.rank_map, ne] at l
    linarith [dev bc' (sc'.trans hy) (w' m) 0]

theorem eq_zero_of_pos {a b : L} (p : 0 < v a) (q : 0 ≤ v (τ b)) (i : b * a * b = b) : b = 0 := by
  obtain ⟨s, s0, sa⟩ := EReal.exists_between_coe_real p
  rw [EReal.coe_pos] at s0
  obtain ⟨t, w⟩ := exists_within F (show s / 3 < 2 * s / 3 by linarith)
  have w' := w.inverse
  have k : φ (Ring.inverse t) * φ t = 1 := by rw [← map_mul, Ring.inverse_mul_cancel _ w.unit, map_one]
  have k' := mul_eq_one_symm k
  generalize Ring.inverse t = t' at *
  obtain ⟨c, u, one, -⟩ := exists_matrix_units (Const F) (Fin 2)
  obtain ⟨g, ap⟩ := exists_apart_copy c (a, b, t, t')
  let j : Const F →+* L := (φ.toOpHom.comp (Const.incl F)).toRingHom.comp (MulSemiringAction.toRingHom 𝔖 _ g)
  have ap' i l : j (c i l) ⫫ (a, b, t, t') := φ.apart (Const.coe_apart ((ap.apply i).apply l))
  have ground p q : ∃ T, φ T = block (fun i l => j (c i l)) (φ p) 0 0 (φ q) := ⟨block (fun i l => ↑(g • c i l)) p 0 0 q, by simp [block, j]⟩
  have int i l : 0 ≤ v (j (c i l)) ∧ 0 ≤ v (τ (j (c i l))) := by simpa [j, ext] using v_const_nonneg (c i l).mem
  replace u i l m n : j (c i l) * j (c m n) = if l = m then j (c i n) else 0 := by simpa [apply_ite j] using congrArg j (u i l m n)
  replace one : j (c 0 0) + j (c 1 1) = 1 := by simpa using congrArg j one
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → Fin 2 → L, ∀ i l, j (c i l) = e i l := ⟨_, fun _ _ => rfl⟩
  simp only [he, apart_prod] at ap' ground int u one
  have mul {p q r s : L} (h : ∀ z : L, z ⫫ a → z ⫫ b → z ⫫ t → z ⫫ t' → (p, q, r, s) ⫫ z) :=
    block_mul u fun i l => h _ (ap' i l).1 (ap' i l).2.1 (ap' i l).2.2.1 (ap' i l).2.2.2
  have le {K : Type} [VField K] (σ : L →ₒ K) (h : ∀ i l, 0 ≤ v (σ (e i l))) {x : ℝ} {p q r s} (a : x ≤ v (σ p)) (b : x ≤ v (σ q)) (c : x ≤ v (σ r))
      (d : x ≤ v (σ s)) : x ≤ v (σ (block e p q r s)) := by
    simp only [block, map_add, map_mul]
    refine le_v_add (le_v_add (le_v_add ?_ ?_) ?_) ?_ <;> exact le_trans ‹_› (v_le_mul_left (h ..) _)
  obtain ⟨T, hT⟩ := ground t t'
  obtain ⟨T', hT'⟩ := ground t' t
  have vt := (φ.within_map.2 w).le; have vt' := (φ.within_map.2 w').le; have vτ := w.le.trans (ext t).ge
  have lo := le_v_of_le vt (show -(2 * s / 3) ≤ _ by linarith)
  have lt : ((s / 4 : ℝ) : EReal) < (s / 3 : ℝ) := EReal.coe_lt_coe (by linarith)
  have h : φ T * block e b 0 (a * b) 0 = block e (φ t * b) 0 (φ t' * (a * b)) 0 := by rw [hT, mul (by intros; apart)]; simp
  have z : block e b 0 (a * b) 0 = 0 := by
    refine eq_zero_of_opposite o f ext (t := T) (t' := T') (r := -(2 * s / 3)) (δ := s / 4) (c := block e (φ t) 0 (φ t' * a) 0)
      (c' := τ (block e 0 (b * φ t) 0 (φ t))) (hT ▸ le (.id L) (int · · |>.1) lo (by simp) (by simp) vt')
      (hT' ▸ le (.id L) (int · · |>.1) vt' (by simp) (by simp) lo) ?_ (by positivity)
      (lt.trans_le (le (.id L) (int · · |>.1) vt (by simp) (le_v_mul_of_le vt' sa.le (by linarith)) (by simp)))
      (lt.trans_le (le τ (int · · |>.2) (by simp) (by simpa using vτ.trans (v_le_mul_left q _)) (by simp) vτ)) ?_ ?_
    · rw [hT, hT', mul (by intros; apart)]; simp [block, k, k', one]
    · rw [h, mul (by intros; apart)]; simp [mul_assoc]
    · rw [h, ← map_mul, mul (by intros; apart)]; simp [← mul_assoc, mul_assoc b (φ t) (φ t'), k', i]
  have (l : Fin 2) : e l l * b = 0 := by
    have := congrArg (e l 0 * · * e 0 l) z
    simp only [block, mul_add, ← mul_assoc, u] at this
    simpa [mul_assoc, ← (ap' 0 l).2.1.commute.eq, ← mul_assoc (e _ _) (e _ _), u] using this
  rw [← one_mul b, ← one, add_mul, this, this, add_zero]

theorem v_le_map (a : L) : v a ≤ v (τ a) := by
  obtain ⟨K, _, ψ, j, onto, e⟩ := exists_image o.constants τ ext
  refine le_of_not_gt fun l => ?_
  obtain ⟨s, l, l'⟩ := EReal.exists_between_coe_real l
  obtain ⟨s', l', l''⟩ := EReal.exists_between_coe_real l'
  rw [EReal.coe_lt_coe_iff] at l'
  obtain ⟨t, w⟩ := exists_within F (show -(s + s') / 2 < -s by linarith)
  obtain ⟨b, S⟩ := onto.exists.1 (exists_splits s (ψ a))
  have k : φ (Ring.inverse t) * φ t = 1 := by rw [← map_mul, Ring.inverse_mul_cancel _ w.unit, map_one]
  have i : b * a * b = b := ψ.injective (by simpa using S.quasi)
  replace S := S.map j; rw [e, e] at S
  have z := eq_zero_of_pos o f ext (a := φ t * a) (b := b * φ (Ring.inverse t))
    ((EReal.coe_pos.2 (by linarith)).trans_le (le_v_mul (φ.within_map.2 w).le l''.le))
    (by rw [map_mul]; exact le_v_mul_of_le (r := 0) S.inv (w.inverse.le.trans (ext _).ge) (by simp))
    (by simp [← mul_assoc, mul_assoc b (φ _) (φ t), k, i])
  replace z : b = 0 := by simpa [mul_assoc, k] using congrArg (· * φ t) z
  exact l.not_ge (le_v_of_rks (by simp [← S.rank, z]))

end QuaternionForms.Extend

namespace GaussianFoundations.Laurent.OpAction.Over
open QuaternionForms Set

variable {F L E E' Δ : Type} [VField F] [VField E] [VField E'] [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ]

section
variable [VComplete F] [OpField L] {ρ : OpAction Δ L} {φ : F →ₒ L} {t t' : ℝ}

theorem v_eq (o : ρ.Over φ) (τ : L →ₒ E) (τ' : L →ₒ E') (h : ∀ x, v (τ (φ x)) = v x) (h' : ∀ x, v (τ' (φ x)) = v x) (a : L) :
    v (τ a) = v (τ' a) := by
  wlog l : v (τ' a) ≤ v (τ a) generalizing E E'; · exact (this τ' τ h' h (le_of_not_ge l)).symm
  obtain ⟨N, G, _, _, _, _, _, σ, i, j, o', f, rfl, a, rfl⟩ := Extend.exists_small o a
  replace o := o'
  obtain ⟨K, _, ψ, k, onto, e⟩ := Extend.exists_image o.constants (τ.comp j) h
  obtain ⟨χ, p, q⟩ := ψ.exists_inverse onto
  simp only [OpHom.ext_iff, OpHom.comp_apply, OpHom.id_apply] at p q e
  let σ' : OpAction G K := ⟨fun g => ψ.comp ((σ g).comp χ), by simp [p], by simp [q, σ.mul_apply], fun x => ψ.continuous.comp (σ.continuous _)⟩
  have := Extend.v_le_map (φ := ⟨ψ.comp i, fun x => by simpa [← e] using h x⟩) (ρ := σ') (τ := τ'.comp (j.comp χ))
    ⟨@fun x => by obtain ⟨x, rfl⟩ := onto x; simpa [σ', q, ψ.injective.eq_iff] using o.mem_range (x := x),
      (OpHom.sameConstants_of_surjective onto).comp o.constants⟩
    (fun g k => f g fun x => ψ.injective (by simpa [σ', q] using k (ψ x))) (by simpa [q] using h') (ψ a)
  exact l.antisymm' (by simpa [q, ← e] using this)

theorem rks_eq (o : ρ.Over φ) (τ : L →ₒ E) (τ' : L →ₒ E') (h : ∀ x, v (τ (φ x)) = v x) (h' : ∀ x, v (τ' (φ x)) = v x) (s : ℝ) (a : L) :
    rks s (τ a) = rks s (τ' a) := by
  obtain ⟨K, _, ψ, k, onto, e⟩ := Extend.exists_image o.constants τ h
  obtain ⟨χ, p, q⟩ := ψ.exists_inverse onto
  simp only [OpHom.ext_iff, OpHom.comp_apply, OpHom.id_apply] at p q
  rw [← e, k.rks_map, ← ValuedFieldHom.rks_map ⟨τ'.comp χ, fun x => by simp [← o.v_eq τ τ' h h', ← e, p]⟩]; simp [q]

theorem mul_v_eq (o : ρ.Over φ) (τ : L →ₒ E) (τ' : L →ₒ E') (p : 0 < t) (p' : 0 < t') (h : ∀ x, v (τ (φ x)) = t * v x)
    (h' : ∀ x, v (τ' (φ x)) = t' * v x) (a : L) : t' * v (τ a) = t * v (τ' a) := by
  have k := o.v_eq ((Rescale.of t⁻¹).comp τ) ((Rescale.of t'⁻¹).comp τ') (Scales.toRescale (φ := τ.comp φ) ⟨p, h⟩).v_map
    (Scales.toRescale (φ := τ'.comp φ) ⟨p', h'⟩).v_map a
  have e := (Rescale.scales_out E (inv_pos.2 p)).v_map (.of _ (τ a))
  have e' := (Rescale.scales_out E' (inv_pos.2 p')).v_map (.of _ (τ' a))
  simp only [Rescale.out_of, inv_inv, OpHom.comp_apply] at e e' k
  rw [e, e', k, mul_left_comm]

theorem rks_mul_eq (o : ρ.Over φ) (τ : L →ₒ E) (τ' : L →ₒ E') (p : 0 < t) (p' : 0 < t') (h : ∀ x, v (τ (φ x)) = t * v x)
    (h' : ∀ x, v (τ' (φ x)) = t' * v x) (s : ℝ) (a : L) : rks (t * s) (τ a) = rks (t' * s) (τ' a) := by
  simpa [(Rescale.scales E (inv_pos.2 p)).rks_map, (Rescale.scales E' (inv_pos.2 p')).rks_map, mul_comm s] using
    o.rks_eq ((Rescale.of t⁻¹).comp τ) ((Rescale.of t'⁻¹).comp τ') (Scales.toRescale (φ := τ.comp φ) ⟨p, h⟩).v_map
      (Scales.toRescale (φ := τ'.comp φ) ⟨p', h'⟩).v_map s a

end

theorem valuation_unique [CField L] {ρ : OpAction Δ L} {φ : F →ₒ L} [VComplete F] (o : ρ.Over φ) {w w' : L → EReal} (h : IsValuation w)
    (h' : IsValuation w') (e : ∀ x, w (φ x) = v x) (e' : ∀ x, w' (φ x) = v x) : w = w' :=
  funext (@v_eq F L L L Δ _ ⟨w, h⟩ ⟨w', h'⟩ _ _ _ _ _ _ ρ φ o (.id L) (.id L) e e')

theorem v_apply [VComplete F] [VField L] {ρ : OpAction Δ L} {φ : F →ᵥ L} (o : ρ.Over φ.toOpHom) (d : Δ) (a : L) : v (ρ d a) = v a :=
  o.v_eq (ρ d) (.id L) (fun x => by rw [o.fixes]; simp) (by simp) a

end GaussianFoundations.Laurent.OpAction.Over
