import Gln.GaussianModel.TensorProducts.Cycles.Lattices
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.NestedLattices

noncomputable section
namespace GaussianTensorProducts.Cross
open Grand Grand.𝔸 Grand.Chain FormsAsCovers.Tube Set Filter Topology
open scoped Matrix

variable {n q N : ℕ} {c : Chain n} {g g' : GL (Fin n) ℝ} {k k' : GL (Fin n) Zhat} {A M : Matrix (Fin n) (Fin n) ℝ} {a b t K V B ε : ℝ} {v : Fin n → ℝ}
  {w w' : Fin n → ℤ} {u : Fin n → 𝔸}

def act (A : Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℝ) →ₗ[ℝ] Euc (Fin n) := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ A.mulVecLin

theorem act_eq : act A v = WithLp.toLp 2 (A *ᵥ v) := rfl
theorem sub_act : act (A - M) v = act A v - act M v := by simp [act_eq, Matrix.sub_mulVec]

@[simp] theorem ι_single (j : Fin n) : (ι (Pi.single j 1)).ofLp = Pi.single j 1 := by ext; simp [Pi.single_apply]

theorem abs_sub_le_act (i j) : |A i j - M i j| ≤ ‖act A (Pi.single j 1) - act M (Pi.single j 1)‖ := (PiLp.norm_apply_le _ i).trans_eq' (by simp [act_eq])

theorem norm_act_le (z : 0 ≤ a) (h : ∀ i j, |A i j| ≤ a) (v) : ‖act A v‖ ≤ (n + 1) ^ 2 * a * ‖v‖ := by
  rw [← (EuclideanSpace.basisFun _ ℝ).sum_repr (act A v)]
  refine (norm_sum_le_of_le (n := fun _ => ∑ _ : Fin n, a * ‖v‖) _ fun i _ => ?_).trans (by simp [sq, mul_assoc]; gcongr <;> simp)
  rw [norm_smul, OrthonormalBasis.norm_eq_one, mul_one]
  exact norm_sum_le_of_le Finset.univ fun j _ => norm_mul_le_of_le (h i j) (norm_le_pi_norm v j)

structure IsNearCentreBasis (K V : ℝ) (M A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  lower (v : Fin n → ℝ) : ‖v‖ ≤ K * ‖act A v‖
  upper (v : Fin n → ℝ) : ‖act A v‖ ≤ K * ‖v‖
  near {v : Fin n → ℝ} : ‖v‖ ≤ V → 8 * K * ‖act A v - act M v‖ ≤ 1

theorem IsNearCentreBasis.abs_le (f : IsNearCentreBasis K V M A) (z : 0 ≤ K) (l : ‖v‖ ≤ V) (v' : Fin n → ℝ) (i) : |v' i - v i| ≤ K * ‖act A v' - act M v‖ + 1 / 8 := by
  have := (norm_le_pi_norm _ i).trans (f.lower (v' - v))
  rw [map_sub] at this
  grw [norm_sub_le_norm_sub_add_norm_sub _ (act M v), norm_sub_rev (act M v)] at this
  exact this.trans (by linarith [f.near l])

theorem IsNearCentreBasis.eq (f : IsNearCentreBasis K V M A) (z : 0 ≤ K) (l : ‖(ι w).ofLp‖ ≤ V) (h : K * ‖act A (ι w') - act M (ι w)‖ ≤ 1 / 2) : w' = w := funext fun i =>
  sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by have := f.abs_le z l (ι w') i; simp only [ι_apply] at this; rify; linarith))

variable (n) in
theorem exists_nearby_basis_log_det_le : ∃ C ≥ (1 : ℝ), ∀ {B V ε : ℝ} {M A : Matrix (Fin n) (Fin n) ℝ} {g : GL (Fin n) ℝ}, 1 ≤ B → 1 ≤ V → 0 ≤ ε → C * (B * V * ε) ≤ 1 → IsSmall B g → (∀ i j, |g.1 i j - M i j| ≤ ε) →
    (∀ i j, |A i j - g.1 i j| ≤ ε) → IsNearCentreBasis (2 * (n + 1) ^ 2 * B) V M A ∧ 32 * (n + 1) ^ 2 * B * ε ≤ 1 ∧
      ∃ g' : GL (Fin n) ℝ, g'.1 = A ∧ |(Real.log |g'.1.det|) - Real.log (|g.1.det|)| ≤ 1 / 12 := by
  have t : Tendsto (fun Y : Fin n → Fin n → ℝ => (1 + Matrix.of Y).det) (𝓝 0) (𝓝 1) :=
    (continuous_const.add continuous_id).matrix_det.tendsto' _ _ ((congrArg _ (add_zero (1 : Matrix _ _ ℝ))).trans Matrix.det_one)
  obtain ⟨η, pos, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((t.eventually_ne one_ne_zero).and ((t.log one_ne_zero).abs.eventually_le_const (u := 1 / 12) (by simp)))
  have one : (1 : ℝ) ≤ (n + 1) ^ 2 := one_le_pow₀ (by simp)
  have le := @norm_act_le n
  have dim : (n : ℝ) ≤ (n + 1) ^ 2 := by nlinarith
  generalize ((n : ℝ) + 1) ^ 2 = C at *
  refine ⟨max (32 * C ^ 2) (C / η), le_max_of_le_left (by nlinarith), fun {B V ε M A g} hB hV z l s m a => ?_⟩
  have l₁ : 32 * C ^ 2 * (B * V * ε) ≤ 1 := l.trans' (by gcongr; simp)
  have l₂ : 32 * C ^ 2 * (B * 1 * ε) ≤ 1 := l₁.trans' (by gcongr)
  have l₃ : 32 * (C * 1) * (B * 1 * ε) ≤ 1 := l₂.trans' (by rw [sq]; gcongr)
  have l₄ : 32 * (1 * 1) * (1 * 1 * ε) ≤ 1 := l₃.trans' (by gcongr)
  refine ⟨⟨fun v => ?_, fun v => (le (a := 2 * B) (by positivity) (fun i j => by linarith [abs_sub_abs_le_abs_sub (A i j) (g.1 i j), a i j, (s i j).1]) v).trans_eq (by ring),
    fun {v} o => ?_⟩, by linarith, ?_⟩
  · have k (x : Euc (Fin n)) : ‖x.ofLp‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le x)
    have x := (k _).trans (le (A := g⁻¹.1) (a := B) (by positivity) (fun i j => (s i j).2) (act g.1 v))
    rw [show (act g⁻¹.1 (act g.1 v)).ofLp = v by simp only [act_eq, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]] at x
    grw [k, norm_le_insert (act A v) (act g.1 v), ← sub_act, le (A := A - g.1) z a] at x
    nlinarith [norm_nonneg v]
  · rw [← sub_act]
    grw [le (A := A - M) (a := ε + ε) (by positivity) fun i j => (abs_sub_le ..).trans (add_le_add (a i j) (m i j)), o]
    linarith
  have l₅ : C / η * (B * 1 * ε) ≤ 1 := l.trans' (by gcongr; simp)
  rw [div_mul_eq_mul_div, div_le_one pos] at l₅
  obtain ⟨x, y⟩ := @h (Matrix.of.symm ((A - g.1) * g⁻¹.1)) (by
    simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg pos.le]
    exact fun i j => (norm_sum_le_of_le (E := ℝ) (n := fun _ => ε * B) .univ fun k _ => norm_mul_le_of_le (a i k) (s k j).2).trans (l₅.trans' (by simp [mul_comm ε]; gcongr)))
  rw [Equiv.apply_symm_apply] at x y
  refine ⟨.mkOfDetNeZero _ x * g, ?_, ?_⟩
  · change (1 + _) * g.1 = A
    rw [add_mul, Units.inv_mul_cancel_right]; simp
  change |(Real.log |((1 + _) * g.1).det|) - _| ≤ _
  rwa [Real.log_abs, Real.log_abs, Matrix.det_mul, Real.log_mul x g.det_ne_zero, add_sub_cancel_right]

theorem exists_shell {L : AddSubgroup (Euc (Fin n))} (h : ∀ w, act g.1 (ι w) ∈ L) {u} (m : u ∈ L) (o : ∀ w, act g.1 (ι w) ≠ u) :
    ∃ v : Fin n → ℝ, ‖v‖ ≤ 1 ∧ (∃ i, |v i| ∈ Icc (1 / 3) (2 / 3)) ∧ act g.1 v ∈ L := by
  obtain ⟨v, rfl⟩ : ∃ v, act g.1 v = u := ⟨g⁻¹.1 *ᵥ u, by simp only [act_eq, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩
  obtain ⟨x, z, l, m⟩ : ∃ x ≠ 0, ‖x‖ ≤ 1 / 2 ∧ act g.1 x ∈ L := ⟨v - ι fun i => round (v i), fun e => o _ (congrArg _ (sub_eq_zero.1 e).symm),
    (pi_norm_le_iff_of_nonneg (by simp)).2 fun i => abs_sub_round _, map_sub (act g.1) .. ▸ sub_mem m (h _)⟩
  have p := norm_pos_iff.2 z
  obtain ⟨k, a, b⟩ : ∃ k : ℕ, 1 / 3 ≤ k * ‖x‖ ∧ k * ‖x‖ ≤ 2 / 3 := by
    obtain a | a := le_total (1 / 3) ‖x‖
    · exact ⟨1, by simpa using a, by grind⟩
    exact ⟨_, by nlinarith [(div_lt_iff₀ p).1 (Nat.lt_floor_add_one (2 / 3 / ‖x‖))], (le_div_iff₀ p).1 (Nat.floor_le (a := 2 / 3 / ‖x‖) (by positivity))⟩
  rw [← nsmul_eq_mul, ← RCLike.norm_nsmul ℝ] at a b
  have : Nonempty (Fin n) := (Function.ne_iff.1 z).nonempty
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖(k • x) i‖
  exact ⟨k • x, by linarith, ⟨i, a.trans ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 e), (norm_le_pi_norm _ i).trans b⟩, map_nsmul (act g.1) k x ▸ nsmul_mem m k⟩

theorem join_mul_join : join g k * join g' k' = join (g * g') (k * k') := (joinGL_mul g g' _ _).trans (congrArg (joinGL _) (map_mul _ k k').symm)

theorem position_join : position (join g k) = -Real.log |g.1.det| := congrArg (-Real.log ·) (absDet_joinGL g ⟨k, rfl⟩)

def begins (c : Chain n) (h : GL (Fin n) 𝔸) : ℝ := start (h⁻¹ • c) + c.G (h • origin n)

structure During (c : Chain n) (g : GL (Fin n) ℝ) (k : GL (Fin n) Zhat) (a b : ℝ) : Prop where
  isAt : At c (join g k)
  left : begins c (join g k) ≤ a
  right : b ≤ begins c (join g k) + duration ((join g k)⁻¹ • c)

theorem enter_act (s : Stays ((join g k)⁻¹ • c)) (z : w ≠ 0) : enter c (act g.1 (ι w)) = begins c (join g k) - age ((join g k)⁻¹ • c) w := by
  refine (congrArg sInf (Set.ext fun t => ?_)).trans csInf_Ici
  have := mem_points_inv.symm.trans (s.mem_points z (t := t - c.G (join g k • origin n)))
  rw [sub_add_cancel] at this
  exact this.trans (by simp only [begins, mem_Ici]; constructor <;> intro <;> linarith)

theorem exists_during (pos : 0 < c.zp q) (z : c.z = 0) (l : a < b) (T : ∀ t < b, t ∈ c.times 1) (m : ∀ w, act g.1 (ι w) ∈ points c a)
    (o : ∀ t < b, ∀ u ∈ points c t, ∃ w, act g.1 (ι w) = u) : ∃ k, During c g k a b := by
  have key (k) {t} (h : t ∈ Ico a b) : t - c.G (join g k • origin n) ∈ stay ((join g k)⁻¹ • c) (grid n) := by
    refine ⟨by rw [join_inv, mem_times_smul, ← join_inv, inv_inv, sub_add_cancel]; exact T t h.2, AddSubgroup.ext fun u => ?_⟩
    rw [mem_points_inv, sub_add_cancel]
    exact ⟨fun x => (o t h.2 _ x).imp fun w e => WithLp.ofLp_injective 2 (Matrix.mulVec_injective_of_isUnit g.isUnit (congrArg WithLp.ofLp e)),
      fun ⟨w, e⟩ => e ▸ points_mono c h.1 (m w)⟩
  obtain ⟨k, h⟩ := exists_at pos (a := g) ⟨by simpa, _, key 1 ⟨le_rfl, l⟩⟩
  replace key {t} (x : t ∈ Ico a b) := h.stays.stay_eq.le (key k x)
  refine ⟨k, h, le_sub_iff_add_le.1 (key ⟨le_rfl, l⟩).1, (isLUB_Ico l).2 fun t x => ?_⟩
  have := (key x).2; unfold begins duration; linarith

namespace During
variable (h : During c g k a b)
include h

theorem mem (w) : act g.1 (ι w) ∈ points c a := points_mono c h.left (mem_points_inv.1 (h.isAt.stays.start_mem.2.ge (ι_mem w)))

theorem exists_eq (l : t < b) (m : u ∈ c.group 1 t) (i : finite u ∈ lattice (Fin n) 1) :
    ∃ w, act g.1 (ι w) = real u ∧ ∀ N ∈ away c, finite u - finite ((join g k).1 *ᵥ FormsAsCovers.Tube.diag w) ∈ lattice (Fin n) N := by
  obtain ⟨x, rfl⟩ : ∃ x, (join g k).1 *ᵥ x = u := ⟨_, mulVec_inv ..⟩
  obtain ⟨t, rfl⟩ := add_right_surjective (c.G (join g k • origin n)) t
  have f {x N} : finite ((join g k).1 *ᵥ x) ∈ lattice (Fin n) N ↔ finite x ∈ lattice (Fin n) N := by
    rw [show (join g k).1 *ᵥ x = _ from joinGL_mulVec g (k.map Zhat.subtype) x, finite_vec, integralGL_mem_iff ⟨k, rfl⟩]
  have lt : t < stop ((join g k)⁻¹ • c) := by have := h.right; unfold begins duration at this; linarith
  rw [← mem_group_inv] at m; rw [f] at i
  obtain ⟨w, e⟩ := h.isAt.stays.points_le lt ⟨x, m, rfl, i⟩
  refine ⟨w, ?_, fun N o => ?_⟩
  · rw [show (join g k).1 *ᵥ x = _ from joinGL_mulVec g (k.map Zhat.subtype) x, real_vec, e]; rfl
  have z : ((join g k)⁻¹ • c).zp N = 0 := (away_smul.ge o).2
  have := (h.isAt.accurate o).address h.isAt.stays o.1 (z ▸ h.isAt.stays.duration_pos) (by rwa [z, sub_zero]) m e.symm i
  rw [← f, Matrix.mulVec_sub] at this; exact this

end During

theorem _root_.GaussianTensorProducts.At.finish_join {n q g k} {c : Chain n} (h : At c (join g k)) (pos : 0 < c.zp q) :
    finish c (position (join g k)) = begins c (join g k) + duration ((join g k)⁻¹ • c) := by
  have := (Ico_subset_Ico_iff (lt_add_of_pos_right (begins c (join g k)) h.stays.duration_pos)).1 fun t m => (timesAt_eq c (position (join g k))).le (by
    obtain ⟨T, -⟩ := h.stays.mem (t := t - c.G (join g k • origin n)) (le_sub_iff_add_le.2 m.1) (by have := m.2; unfold begins duration at this; linarith)
    rw [FormsAsCovers.Tube.join_inv, Chain.mem_times_smul, ← FormsAsCovers.Tube.join_inv, inv_inv, sub_add_cancel] at T
    have d : During c g k t _ := ⟨h, m.1, le_rfl⟩
    exact ⟨by simpa using h.stays.sharp, T, g, by rw [position_join, neg_neg, Real.exp_log (abs_pos.2 g.det_ne_zero)],
      Set.ext fun _ => ⟨fun ⟨u, a, e, i⟩ => (d.exists_eq m.2 a i).imp fun _ o => o.1.trans e, fun ⟨w, e⟩ => e ▸ d.mem w⟩⟩)
  linarith [h.dwell_eq pos]

theorem _root_.GaussianTensorProducts.IsWeight.near_join {Q F} (h : IsWeight N Q F) (lower : ∀ v, ‖v‖ ≤ K * ‖act g.1 v‖) (z : 0 ≤ ε) (hK : 0 ≤ K) (near : ∀ i j, |g'.1 i j - g.1 i j| ≤ ε)
    (small : n * (ε * K) ≤ Q⁻¹) (e : ∀ i j, (N : Zhat) ∣ k'.1 i j - k.1 i j) (y) : ‖F (join g' k' * y) - F (join g k * y)‖ ≤ Q * (n * (ε * K)) := by
  rw [show join g' k' * y = join 1 (k' * k⁻¹) * (join (g' * g⁻¹) 1 * (join g k * y)) by simp [← mul_assoc, join_mul_join], h.level _ fun i j => ?_]
  · refine h.lipschitz _ _ _ (by positivity) small fun i j => ?_
    rw [← g.mul_inv, Units.val_mul, ← sub_mul, Matrix.mul_apply]
    refine (norm_sum_le_of_le (E := ℝ) (n := fun _ => ε * K) .univ fun l _ => norm_mul_le_of_le (r₂ := K) (near i l) ?_).trans_eq (by simp)
    have := (norm_le_pi_norm _ l).trans (lower (g⁻¹.1 *ᵥ Pi.single j 1))
    rw [act_eq, Matrix.mulVec_mulVec, g.mul_inv, Matrix.one_mulVec] at this; simpa using this
  rw [← k.mul_inv, Units.val_mul, ← sub_mul, Matrix.mul_apply]
  exact Finset.dvd_sum fun l _ => (e i l).mul_right _

end GaussianTensorProducts.Cross
