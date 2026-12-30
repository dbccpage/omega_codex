import Gln.GaussianModel.Foundations.Graphs.RatiosOfOrders
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Main

namespace FormsAsCovers.Graph.Base
open GaussianFoundations Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology Set

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {P : Class L} {σ : PartialRankEmbedding P L} {l : ℝ} {J J' A A' : L.Place → ℝ}

structure Stretches (σ : PartialRankEmbedding P L) (l : ℝ) : Prop extends IsShift σ where
  pos : 0 < l
  ht_eq {ι : Type} [Finite ι] {X : L.Sub ι} : P X → ht (σ X) = l * ht X

def Moves (σ : PartialRankEmbedding P L) (J J' : L.Place → ℝ) : Prop := ∃ I I', (∀ n, Twin σ (I n) (I' n)) ∧ TendsTo I J ∧ TendsTo I' J'

namespace Stretches
variable (s : Stretches σ l)
include s

omit [Places L] in
theorem height_eq {F F' : L.Sheaf ι} : Twin σ F F' → height F' = l * height F := by
  rintro ⟨_, _, X, f, x, rfl, rfl⟩
  have k : P (ker f : L.Sub _) := Class.comap _ (Class.bot _)
  have := s.ht_eq (P.inf x k)
  rw [σ.map_inf x k, σ.map_comap _ (Class.bot _), PHom.map_bot] at this
  rw [height_map_sheaf f (s.isBundleCondition x), height_map_sheaf f (s.bdl x), s.ht_eq x, mul_sub, ← this]

omit [Places L] in
theorem sorted {F F' : ℕ → L.Sheaf ι} (h : ∀ n, Twin σ (F n) (F' n)) : ∀ m k, Twin σ (GaussianFoundations.sorted F m k) (GaussianFoundations.sorted F' m k)
  | _, 0 => by simpa using Twin.top
  | 0, _ + 1 => by simpa [GaussianFoundations.sorted] using Twin.bot
  | m + 1, k + 1 => (sorted h m (k + 1)).sup s.1 ((sorted h m k).inf s.1 (h m))

theorem quantile {F F' : L.Sheaf Unit} (h : Twin σ F F') {t : ℝ} (a : sheafCorank F < t) (b : sheafCorank F' < t) : Moves σ (quantile F t) (quantile F' t) := by
  obtain ⟨S, c, o⟩ := exists_lies F; obtain ⟨S', c', o'⟩ := exists_lies F'
  obtain ⟨g, k, -⟩ := exists_copies ℕ countable_empty (c.union c') countable_empty (empty_disjoint _)
  exact ⟨_, _, fun m => s.sorted (fun n => h.move s.1 (g n)) m ⌈(1 - t - Vanishing.margin m) * m⌉₊,
    Vanishing.tendsTo_sorted (fun m => ⟨_, fun n _ => Lies.image (Lies.mono o subset_union_left) (g n), fun _ _ _ l => k.pairwise l.ne⟩) a,
    Vanishing.tendsTo_sorted (fun m => ⟨_, fun n _ => Lies.image (Lies.mono o' subset_union_right) (g n), fun _ _ _ l => k.pairwise l.ne⟩) b⟩

theorem add : Moves σ J J' → Moves σ A A' → Moves σ (J + A) (J' + A') := by
  rintro ⟨I, I', a, t, t'⟩ ⟨K, K', b, u, u'⟩
  choose g d d' h using fun n => (a n).exists_product s.1 (b n)
  refine ⟨_, _, fun n => ?_, t.mul (u.move g) d, t'.mul (u'.move g) d'⟩
  simp only [Sheaf.mul_def, Sheaf.smul_def, reindex_eq_map]
  exact (h n).map _

theorem nsmul (h : Moves σ J J') : ∀ m : ℕ, Moves σ (m • J) (m • J')
  | 0 => by simpa using ⟨_, _, fun _ => .top, Vanishing.top_zero, Vanishing.top_zero⟩
  | m + 1 => by simpa only [succ_nsmul] using s.add (nsmul h m) h

theorem integral_min : Moves σ J J' → Moves σ A A' → ∫ v, min (J' v) (A' v) = l * ∫ v, min (J v) (A v) :=
  fun ⟨_, _, a, t, t'⟩ ⟨_, _, b, u, u'⟩ =>
    tendsto_nhds_unique ((t'.sup u').height.congr fun n => s.height_eq ((a n).sup s.1 (b n))) ((t.sup u).height.const_mul l)

omit s in
theorem abs_integral_min_le (j : Integrable J) (k : Integrable J') (a : Integrable A) :
    |(∫ v, min (J v) (A v)) - ∫ v, min (J' v) (A v)| ≤ ∫ v, |J v - J' v| := by
  rw [← integral_sub (by exact j.inf a) (by exact k.inf a)]
  exact norm_integral_le_of_norm_le (G := ℝ) (j.sub k).abs (.of_forall fun v => by simp only [Real.norm_eq_abs, Pi.sub_apply]; grind)

theorem integral_min_of_near (j : Integrable J) (a : Moves σ A A')
    (h : ∀ ε > 0, ∃ (m : ℕ) (Q Q' : _), 0 < m ∧ Moves σ Q Q' ∧ ∫ v, |Q v - m * J v| ≤ m * ε ∧ ∫ v, |Q' v - m * (l * J v)| ≤ m * (l * ε)) :
    ∫ v, min (l * J v) (A' v) = l * ∫ v, min (J v) (A v) := by
  have := s.pos
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨m, Q, Q', pos, q, x, y⟩ := h (ε / 2 / l) (by positivity)
  have eq := s.integral_min q (s.nsmul a m)
  obtain ⟨-, -, -, ⟨q, -⟩, ⟨q', -⟩⟩ := q; obtain ⟨-, -, -, ⟨a, -⟩, ⟨a', -⟩⟩ := a
  replace x := (abs_integral_min_le q (j.const_mul m) (a.const_mul m)).trans x
  replace y := (abs_integral_min_le q' ((j.const_mul l).const_mul m) (a'.const_mul m)).trans y
  simp only [← mul_min_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) m), integral_const_mul] at x y
  simp only [Pi.smul_apply, nsmul_eq_mul] at eq
  have c : l * (ε / 2 / l) = ε / 2 := by field_simp
  have p : (0 : ℝ) < m := mod_cast pos
  rw [eq, c, abs_le] at y; rw [abs_le] at x
  rw [Real.dist_eq, abs_le]
  constructor <;> refine le_of_mul_le_mul_left ?_ p <;> nlinarith [mul_le_mul_of_nonneg_left x.1 this.le, mul_le_mul_of_nonneg_left x.2 this.le]

end Stretches

variable {F F' : L.Sheaf Unit} {η : ℝ}

theorem ae_le_lenTo (c : sheafCorank F < 1 - η) (p : 0 ≤ η) : ∀ᵐ v, ∀ a, η * (a - min a (quantile F (1 - η) v)) ≤ lenTo F v a := by
  filter_upwards [ae_lt_quantile_iff F] with v h a
  obtain k | k := le_total a (quantile F (1 - η) v)
  · simp [k]
  have t := not_lt.1 ((h _ c _ (quantile_nonneg F (1 - η) v)).not.1 (lt_irrefl _))
  have := le_lenTo_sub F v (quantile_nonneg ..) k
  rw [min_eq_right k]; simp only [Nat.card_unique, Nat.cast_one] at this
  nlinarith [lenTo_nonneg F v (quantile F (1 - η) v)]

theorem lenTo_le_quantile (F : L.Sheaf Unit) (p : 0 ≤ η) (v) {a} (n : 0 ≤ a) : lenTo F v a ≤ η * a + (a - min a (quantile F (1 - η) v)) := by
  have r : rk (sat F) ≤ 1 := by simpa using rk_le_card (sat F)
  suffices min a (quantile F (1 - η) v) ≤ η * a + a - lenTo F v a by linarith
  refine le_of_forall_lt_imp_le_of_dense fun b h => ?_
  obtain k | k := le_total b 0
  · nlinarith [lenTo_le_rk F v n]
  rw [lt_min_iff] at h
  have := lenTo_le F v k; simp only [Nat.card_unique, Nat.cast_one] at this
  nlinarith [lenTo_sub_le_rk F v h.1.le, lt_tail_of_lt_quantile k h.2]

theorem Stretches.lenMod_le (s : Stretches σ l) (j : Integrable J) (n : 0 ≤ J)
    (h : ∀ A A', Moves σ A A' → ∫ v, min (l * J v) (A' v) = l * ∫ v, min (J v) (A v)) (t : Twin σ F F') (p : 0 < η) (c : sheafCorank F < 1 - η)
    (c' : sheafCorank F' < 1 - η) : lenMod (fun v => l * J v) F' ≤ l * (η * (∫ v, J v) + lenMod J F / η) := by
  have i : Integrable fun v => min (J v) (Places.quantile F (1 - η) v) := j.inf (integrable_quantile c)
  have i' : Integrable fun v => min (l * J v) (Places.quantile F' (1 - η) v) := (j.const_mul l).inf (integrable_quantile c')
  have a : ∫ v, η * (J v - min (J v) (Places.quantile F (1 - η) v)) ≤ lenMod J F :=
    integral_mono_ae (by fun_prop) (integrable_lenTo F j) ((ae_le_lenTo c p.le).mono fun v h => h _)
  have b : lenMod (fun v => l * J v) F' ≤ ∫ v, η * (l * J v) + (l * J v - min (l * J v) (Places.quantile F' (1 - η) v)) :=
    integral_mono (integrable_lenTo F' (j.const_mul l)) (by fun_prop) fun v => lenTo_le_quantile F' p.le v (mul_nonneg s.pos.le (n v))
  rw [integral_add (by fun_prop) (by fun_prop), integral_sub (by fun_prop) i', h _ _ (s.quantile t c c')] at b
  rw [integral_const_mul, integral_sub j i, ← le_div_iff₀' p] at a
  simp only [integral_const_mul] at b
  nlinarith [s.pos]

theorem integral_median_le (j : Integrable J) (n : 0 ≤ J) (r : 7 / 8 ≤ rk (sat F)) (c : sheafCorank F' < 1 / 2) (h : ∀ v a, tail F' v a ≤ tail F v a + 1 / 8) :
    ∫ v, |quantile F' (1 / 2) v - J v| ≤ 2 * lenMod J F' + 8 * (lenMod J F + height F - rk (sat F) * ∫ v, J v) := by
  have := integrable_lenTo F j; have := integrable_lenTo F' j; have := integrable_locLen F; have := integrable_quantile c
  suffices k : ∫ v, |quantile F' (1 / 2) v - J v| ≤ ∫ v, 2 * lenTo F' v (J v) + 8 * (lenTo F v (J v) + locLen F v - rk (sat F) * J v) by
    rw [integral_add (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul, integral_sub (by fun_prop) (by fun_prop),
      integral_add (by fun_prop) (by fun_prop), integral_const_mul, integral_locLen] at k
    simp only [lenMod]; linarith [hiddenDegree_nonneg F]
  refine integral_mono_ae (by fun_prop) (by fun_prop) ?_
  filter_upwards [ae_le_lenTo (F := F') (η := 1 / 2) (by linarith) (by simp), ae_rk_mul_le F] with v a b
  specialize a (J v); rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at a
  have z : 0 ≤ J v := n v
  obtain k | k := le_or_gt (quantile F' (1 / 2) v) (J v)
  · rw [min_eq_right k] at a; rw [abs_of_nonpos (by linarith)]; linarith [b (J v)]
  set M := (J v + quantile F' (1 / 2) v) / 2 with e
  have t := (lt_tail_of_lt_quantile (a := M) (by linarith) (show M < quantile F' (1 / 2) v by linarith)).trans_le (h v M)
  have := lenTo_sub_le F v z (b := M) (by linarith); simp only [Nat.card_unique, Nat.cast_one] at this
  rw [abs_of_pos (by linarith)]
  nlinarith [b M, lenTo_nonneg F' v (J v)]

end FormsAsCovers.Graph.Base
