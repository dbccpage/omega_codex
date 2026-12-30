import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.ApproximateSolutions
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Basic

noncomputable section
namespace FormsAsCovers.Tests
open Grand Grand.Variety Grand.Limit FormsAsCovers.Graph Filter Topology Finset
variable {K P α : Type} [GaussianFoundations.Laurent.OpField K] {d : ℕ} [Meets d P] {l : Filter α} {f g : α → P → ℝ} {u v : P → ℝ}

def Weakly (l : Filter α) (f : α → P → ℝ) (u : P → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ a in l, ∀ p, |f a p - u p| ≤ ε * weak p

namespace Weakly

theorem of_eq (h : ∀ᶠ a in l, f a = u) : Weakly l f u := fun ε q => h.mono fun _ e p => by simpa [e] using (mul_pos q (weak_pos p)).le

theorem add (h : Weakly l f u) (k : Weakly l g v) : Weakly l (f + g) (u + v) := fun ε q =>
  ((h _ (half_pos q)).and (k _ (half_pos q))).mono fun _ h p => by have := h.1 p; have := h.2 p; dsimp; grind

theorem sup (h : Weakly l f u) (k : Weakly l g v) : Weakly l (f ⊔ g) (u ⊔ v) := fun ε q =>
  ((h ε q).and (k ε q)).mono fun _ h p => (abs_max_sub_max_le_max ..).trans (max_le (h.1 p) (h.2 p))

theorem bound (h : Weakly l f u) (c : IsConvex u) : ∃ M > 0, (∀ p, |u p| ≤ M * weak p) ∧ ∀ᶠ a in l, ∀ p, |f a p| ≤ M * weak p :=
  let ⟨M, q, b⟩ := c.isDivisor.le_weak
  ⟨M + 1, by linarith, fun p => by linarith [b p, weak_pos p], (h 1 one_pos).mono fun _ h p => by have := h p; have := b p; grind⟩

theorem smul (h : Weakly l f u) (k : IsConvex u) {t : α → ℝ} {c : ℝ} (lim : Tendsto t l (𝓝 c)) : Weakly l (fun a => t a • f a) (c • u) := fun ε q => by
  obtain ⟨M, z, -, b⟩ := h.bound k
  obtain ⟨δ, p, s⟩ := exists_pos_mul_lt q (M + |c|)
  filter_upwards [b, h δ p, lim.eventually (eventually_abs_sub_lt c p)] with a b h t' p
  have := weak_pos p
  rw [show (t a • f a) p - (c • u) p = (t a - c) * f a p + c * (f a p - u p) by dsimp; ring]
  grw [abs_add_le, abs_mul, abs_mul, t', b, h, ← s]; linarith

end Weakly

def volume (u : P → ℝ) : ℝ := deg (cl u ^ (d + 1)) / (d + 1).factorial

variable (P) in
theorem exists_weak_bound : ∃ C, ∀ a > (0 : ℝ), ∀ b > (0 : ℝ), ∀ (D : P → ℝ) (H : Fin d → P → ℝ), IsDivisor D → (∀ i, IsConvex (H i)) → (∀ p, |D p| ≤ a * weak p) →
    (∀ i p, |H i p| ≤ b * weak p) → |deg (cl D * ∏ i, cl (H i))| ≤ b ^ d * C * a := (Meets.bound P).imp fun C h a p b q D H x y l k => by
  have key (c : ℝ) (e : |c| = a⁻¹) := h _ _ (x.const_mul c) (fun i => show IsConvex (b⁻¹ • H i) from Divisors.smul_mem (by positivity) (y i))
    (fun x => by rw [abs_mul, e, inv_mul_le_iff₀ p]; exact l x) fun i x => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 q), inv_mul_le_iff₀ q]; exact k i x
  simp only [cl_mul, map_smul, prod_smul, prod_const, card_fin, smul_mul_assoc, mul_smul_comm, smul_eq_mul, inv_pow, inv_mul_le_iff₀ (pow_pos q d)] at key
  have x := key a⁻¹ (by simp [p.le])
  have y := key (-a⁻¹) (by simp [p.le])
  rw [neg_mul_comm] at y
  rw [inv_mul_le_iff₀' p] at x y
  exact abs_le'.2 ⟨x, y⟩

theorem Weakly.volume (h : Weakly l f u) (c : ∀ a, IsConvex (f a)) (k : IsConvex u) : Tendsto (fun a => volume (f a)) l (𝓝 (volume u)) := by
  refine (tendsto_sub_nhds_zero_iff.1 ?_).div_const _
  simp only [← map_sub, ← geom_sum₂_mul, sum_mul, map_sum]
  refine sum_const_zero (s := range (d + 1)) (M := ℝ) ▸ tendsto_finsetSum _ fun i m => NormedAddGroup.tendsto_nhds_zero.2 fun ε q => ?_
  obtain ⟨M, z, x, y⟩ := h.bound k
  obtain ⟨C, b⟩ := exists_weak_bound P
  obtain ⟨δ, p, s⟩ := exists_pos_mul_lt q (M ^ d * C)
  obtain ⟨t, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset (Fin d))) (n := i) (by simpa using m)
  filter_upwards [y, h δ p] with a y h
  have := b δ p M z (f a - u) (fun j => if j ∈ t then f a else u) ((c a).isDivisor.sub k.isDivisor) (fun _ => by split; exacts [c a, k]) h
    fun _ => by split <;> assumption
  simpa [apply_ite cl, prod_ite, filter_notMem_eq_sdiff, card_univ_sdiff, mul_comm] using this.trans_lt s

variable (K P) in
structure Stage where
  E : Type
  [group : AddCommGroup E]
  [module : Module ℚ E]
  X : Variety K E (d + 1)
  val : P → Val E
  unit (φ : E) : (val · φ) ∈ units P
  vol {Q} : IsPolytope Q → X.vol Q = volume (Q ∘ val)

namespace Stage
attribute [instance] group module
variable (S : Stage K P)

def Has (u : P → ℝ) : Prop := ∃ φ, (S.val · φ) = u

theorem convex {Q} : IsPolytope Q → IsConvex (Q ∘ S.val) := by rintro ⟨s, n, rfl⟩; exact IsConvex.sup' n fun φ _ => .of_unit (S.unit φ)

variable (S : ℕ → Stage K P)

structure Near (D : P → ℝ) (Q : ∀ n, Val (S n).E → ℝ) : Prop where
  convex : IsConvex D
  polytope (n) : IsPolytope (Q n)
  lim : Weakly late (fun n => Q n ∘ (S n).val) D

variable {S} {Q Q' : ∀ n, Val (S n).E → ℝ}

theorem Near.zero : Near S 0 0 := ⟨.of_unit (zero_mem _), fun _ => .zero, .of_eq (.of_forall fun _ => rfl)⟩

theorem Near.sup (h : Near S u Q) (k : Near S v Q') : Near S (u ⊔ v) (Q ⊔ Q') := ⟨Divisors.sup_mem h.1 k.1, fun n => (h.2 n).sup (k.2 n), h.3.sup k.3⟩

theorem Near.smul (h : Near S u Q) {q : ℕ → ℚ} {c : ℝ} (p : ∀ n, 0 ≤ q n) (t : Tendsto (fun n => (q n : ℝ)) late (𝓝 c)) : Near S (c • u) fun n => (q n : ℝ) • Q n :=
  ⟨Divisors.smul_mem (ge_of_tendsto' t (mod_cast p)) h.1, fun n => (h.2 n).ratCast_smul (p n), h.3.smul h.1 t⟩

variable (S) in
def tower (big : ∃ D Q, Near S D Q ∧ 0 < volume (D ⊔ 0)) : Tower K (d + 1) P where
  E n := (S n).E
  X n := (S n).X
  Near := Near S
  polytope := Near.polytope
  zero := .zero
  add h k := ⟨Divisors.add_mem h.1 k.1, fun n => (h.2 n).add (k.2 n), h.3.add k.3⟩
  sup := .sup
  smul {_ _ c} h p := let ⟨q, _, l, t⟩ := c.exists_seq_rat_strictAnti_tendsto
    ⟨_, h.smul (q := q) (fun n => mod_cast p.trans (l n).le) (t.mono_left Nat.hyperfilter_le_atTop)⟩
  vol := volume
  tendsto h := (h.3.volume (fun n => (S n).convex (h.2 n)) h.1).congr fun n => ((S n).vol (h.2 n)).symm
  narrow := by
    obtain ⟨D, Q, h, p⟩ := big
    replace h := h.sup .zero
    refine ⟨_, _, ?_, fun j => ⟨h.smul (q := fun _ => 1 / (j + 1)) (fun _ => by positivity) tendsto_const_nhds, ?_, ?_⟩, fun U R r => ?_⟩
    · exact fun i j l n G => mul_le_mul_of_nonneg_right (by gcongr) le_sup_right
    · exact fun n G => mul_nonneg (by positivity) le_sup_right
    · rw [volume, map_smul, smul_pow, map_smul, smul_eq_mul, mul_div_assoc]; exact mul_pos (by positivity) p
    · have := ((Weakly.of_eq (.of_forall fun _ => rfl)).smul h.1 tendsto_one_div_add_atTop_nhds_zero_nat).add (.of_eq (u := U) (.of_forall fun _ => rfl))
      rw [zero_smul, zero_add] at this
      push_cast
      exact this.volume (fun _ => Divisors.add_mem (Divisors.smul_mem (by positivity) h.1) r.1) r.1

theorem exists_polytope (h : IsPoly u) : ∃ s : Finset (P → ℝ), ↑s ⊆ (units P : Set (P → ℝ)) ∧ ∀ S : Stage K P, (∀ v ∈ s, S.Has v) → ∃ Q, IsPolytope Q ∧ Q ∘ S.val = u := by
  classical
  obtain ⟨s, n, m, e⟩ := h
  refine ⟨s, m, fun S h => ?_⟩
  choose! φ h using h
  exact ⟨_, ⟨_, n.image φ, rfl⟩, funext fun p => by rw [e]; exact (sup'_image (n.image φ) _).trans (sup'_congr _ rfl fun v m => congrFun (h v m) p)⟩

theorem exists_near (h : IsConvex u) : ∃ s ⊆ (units P : Set (P → ℝ)), s.Countable ∧ ∀ S : ℕ → Stage K P, (∀ v ∈ s, ∀ᶠ n in late, (S n).Has v) → ∃ Q, Near S u Q := by
  choose U p e using fun j : ℕ => Meets.dense h (1 / (j + 1)) (by positivity)
  choose s m k using fun j => exists_polytope (K := K) (p j)
  refine ⟨⋃ j, s j, Set.iUnion_subset m, Set.countable_iUnion fun j => (s j).countable_toSet, fun S a => ?_⟩
  obtain ⟨J, top, f⟩ := Tower.exists_slow (F := fun n j => ∃ Q, IsPolytope Q ∧ (0 < j → Q ∘ (S n).val = U j)) (fun _ => ⟨0, .zero, nofun⟩) fun j =>
    ((s j).eventually_all.2 fun v m => a v (Set.mem_iUnion.2 ⟨j, m⟩)).mono fun n h => (k j _ h).imp fun _ h => ⟨h.1, fun _ => h.2⟩
  choose Q q w using f
  refine ⟨Q, h, q, fun ε z => ?_⟩
  filter_upwards [top.eventually_gt_atTop 0, top.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z)] with n x y p
  rw [w n x, abs_sub_comm]
  exact (e _ p).trans (mul_le_mul_of_nonneg_right y (weak_pos p).le)

end Stage
end FormsAsCovers.Tests
