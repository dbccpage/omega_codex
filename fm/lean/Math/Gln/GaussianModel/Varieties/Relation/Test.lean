import Gln.GaussianModel.Varieties.Relation.SectionModel
import Gln.GaussianModel.Varieties.Relation.Defs
import Gln.GaussianModel.Varieties.Germ.TestLimit

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked MulOpposite Asymptotics
open RamanujanBound (IsHard)
variable {S : Blocks} {F R I α β κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype κ] {b₀ : ℕ} {l : Filter I} {ρ : I → ℝ}

namespace Omega

def Small (b₀ : ℕ) (l : Filter I) (ρ : I → ℝ) (f : I → (S.ι → ℝ) → ℝ) : Prop := ∀ a : S.ι → ℝ, (∀ k, b₀ ≤ a k) → ∀ ε > 0, ∀ᶠ i in l, f i a ≤ ε * ρ i

namespace Small
variable {f g : I → (S.ι → ℝ) → ℝ}

theorem le (h : Small b₀ l ρ g) (k : ∀ i (a : S.ι → ℝ), (∀ k, b₀ ≤ a k) → f i a ≤ g i a) : Small b₀ l ρ f := fun a m ε p => (h a m ε p).mono fun i => (k i a m).trans

theorem le' (h : Small b₀ l ρ g) (k : ∀ᶠ i in l, ∀ a : S.ι → ℝ, (∀ k, b₀ ≤ a k) → f i a ≤ g i a) : Small b₀ l ρ f := fun a m ε p =>
  (k.and (h a m ε p)).mono fun _ k => (k.1 a m).trans k.2

theorem add (h : Small b₀ l ρ f) (k : Small b₀ l ρ g) : Small b₀ l ρ fun i a => f i a + g i a := fun a m _ p =>
  ((h a m _ (half_pos p)).and (k a m _ (half_pos p))).mono fun _ h => by linarith

theorem sum (h : Small b₀ l ρ f) : Small b₀ l ρ fun i a => ∑ T : Finset (Fin (S.width + 1)), f i (a · + T.card) := fun a m ε p =>
  (eventually_all.2 fun T : Finset (Fin (S.width + 1)) => h (a · + T.card) (fun k => le_add_of_le_of_nonneg (m k) (by simp)) (ε / 2 ^ (S.width + 1)) (by positivity)).mono
    fun _ h => (Finset.sum_le_sum fun T _ => h T).trans_eq (by simp; field_simp)

theorem const {f : (S.ι → ℝ) → ℝ} [l.NeBot] : Small b₀ l 0 (fun _ => f) ↔ ∀ a : S.ι → ℝ, (∀ k, b₀ ≤ a k) → f a ≤ 0 :=
  forall₂_congr fun _ _ => ⟨fun h => by simpa using h 1 one_pos, by simp +contextual⟩

end Small

def Iso (W : Problem S F α) (g : Matrix α β F) (W' : Problem S F β) : Prop := ∀ y : Marked F F S.Mark F, y.mark .zero = ⊥ →
  (∀ r ∈ y.sol W.conds, y.mat g r ∈ y.sol W'.conds ∧ (y.mat g r = 0 → r = 0)) ∧ rdim F (y.sol W'.conds) ≤ rdim F (y.sol W.conds)

omit [Algebra Qbar F] in
theorem Iso.of_eq [DecidableEq α] {W W' : Problem S F α} (h : ∀ y : Marked F F S.Mark F, y.mark .zero = ⊥ → y.sol W.conds = y.sol W'.conds) : Iso W 1 W' := fun y z => by
  rw [h y z]; simp

omit [Algebra Qbar F] in
theorem linear_of_additive {f : F → ℝ} (add : ∀ {p q}, p * p = p → q * q = q → p * q = 0 → q * p = 0 → f (p + q) = f p + f q)
    (equal : ∀ {p q a b}, p * p = p → q * q = q → a * q * b = p → ‖q‖ ≤ ‖p‖ → f p = f q) {B} (bound : ∀ p, |f p| ≤ B) {p} (i : p * p = p) : f p = ‖p‖ * f 1 := by
  suffices ∀ (n : ℕ) p, p * p = p → |f p - ‖p‖ * f 1| ≤ 2⁻¹ ^ n * (B + B) by
    simpa [sub_eq_zero] using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) two_inv_lt_one).mul_const _) (this · p i)
  intro n; induction n with
  | zero => intro p _; grw [abs_sub, abs_mul, abs_norm, GaussianFoundations.Laurent.rank_le_one, bound, bound]; simp
  | succ n ih =>
    have half (p) (i : p * p = p) (l : ‖p‖ ≤ ‖1 - p‖) : |f p - ‖p‖ * f 1| ≤ 2⁻¹ ^ (n + 1) * (B + B) := by
      obtain ⟨a, b, e, ap, pb, bp⟩ : ∃ a b, a * b = p ∧ a * p = 0 ∧ p * b = 0 ∧ b * p = b := let ⟨a, b, e⟩ := Neumann.exists_factor l
        ⟨a * (1 - p), (1 - p) * b * p, by linear_combination (norm := noncomm_ring) e * p + i + a * i * b * p, by simp [mul_assoc, sub_mul, i],
          by simp [← mul_assoc, mul_sub, i], by rw [mul_assoc, i]⟩
      have j : b * a * (b * a) = b * a := by rw [mul_assoc, ← mul_assoc a, e, ← mul_assoc, bp]
      have pq : p * (b * a) = 0 := by simp [← mul_assoc, pb]
      have qp : b * a * p = 0 := by simp [mul_assoc, ap]
      have c : a * (b * a) * b = p := by rw [← mul_assoc, e, mul_assoc, e, i]
      have r : ‖b * a‖ = ‖p‖ := le_antisymm (bp ▸ rank_mul_le_mid ..) (c ▸ rank_mul_le_mid ..)
      have := ih (p + b * a) (by simp only [add_mul, mul_add, i, j, pq, qp, add_zero, zero_add])
      rw [add i j pq qp, rank_add i j pq qp, r, ← equal i j c r.le, abs_le] at this
      rw [pow_succ, abs_le]; constructor <;> linarith
    intro p i
    have j := IsIdempotentElem.one_sub i
    refine (le_total ‖p‖ ‖1 - p‖).elim (half p i) fun l => ?_
    have a := add i j (by simp [mul_sub, i]) (by simp [sub_mul, i])
    have b := half _ j (by simpa)
    rw [add_sub_cancel] at a; rw [rank_one_sub i] at b; grind

end Omega

namespace Germs
open Omega
variable (γ : Germs F R) {μ : ∀ ⦃α : Type⦄ [Fintype α], Problem S F α → ℝ}

def Test (b₀ : ℕ) (μ : ∀ ⦃α : Type⦄ [Fintype α], Problem S F α → ℝ) : Prop := ∃ (grid : Finset (S.ι → ℝ)) (C : ℝ), 0 ≤ C ∧ (∀ a ∈ grid, ∀ k, b₀ ≤ a k) ∧
  ∀ {α : Type} [Fintype α] (W : Problem S F α), |μ W| ≤ C * ∑ a ∈ grid, γ.dim W a ∧ ∀ {β : Type} [Fintype β] (g : Matrix α β F) W',
    |μ W - μ (W ∪ .ker g) - μ W'| ≤ C * ∑ a ∈ grid, (γ.defect W a + γ.defect (W ∪ .ker g) a + γ.defect W' a + γ.gap W g W' a)

theorem gap_nonneg (W : Problem S F α) (g : Matrix α β F) (W' a) : 0 ≤ γ.gap W g W' a := (abs_nonneg _).trans (γ.abs_dim_le_gap ..)

theorem error_nonneg (W : Problem S F α) (g : Matrix α β F) (W' : Problem S F β) (a) : 0 ≤ γ.defect W a + γ.defect (W ∪ .ker g) a + γ.defect W' a :=
  add_nonneg (add_nonneg γ.defect_nonneg γ.defect_nonneg) γ.defect_nonneg

variable {γ}

theorem IsTest.exists_test {grid C} (t : γ.IsTest μ grid C) (high : ∀ a ∈ grid, ∀ k, (b₀ : ℝ) ≤ a k) : ∃ ν, γ.Test b₀ ν ∧
    ∀ {α : Type} [Fintype α] (W : Problem S F α), (∀ a ∈ grid, γ.defect W a = 0) → limUnder atTop (fun s => μ (W.part s)) = ν W := by
  classical
  obtain ⟨U, le⟩ := Ultrafilter.exists_le (atTop : Filter (Finset S.Mark × Finset F))
  have bound {α : Type} [Fintype α] (W : Problem S F α) (s) : |μ (trunc s W)| ≤ |C| * ∑ a ∈ grid, γ.dim (trunc s W) a :=
    (t.bounded (trunc_finite ..)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.sum_nonneg fun _ _ => γ.dim_nonneg))
  choose ν _ lim using fun (α : Type) [Fintype α] (W : Problem S F α) => (isCompact_closedBall (0 : ℝ) (|C| * ∑ a ∈ grid, γ.dim (∅ : Problem S F α) a)).ultrafilter_le_nhds'
    (U.map (μ <| trunc · W)) (univ_mem' (f := U.1) fun s => mem_closedBall_zero_iff.2 ((bound W s).trans (by gcongr; exact γ.dim_anti (by simp))))
  replace lim {α : Type} [Fintype α] (W : Problem S F α) : Tendsto (μ <| trunc · W) U (𝓝 (ν α W)) := lim ..
  let E {α : Type} (V : _ → Problem S F α) (W) := (∀ s, V s ⊆ W) ∧ ∀ w ∈ W, ∀ᶠ s in U.1, w ∈ V s
  have base {α : Type} [Fintype α] (W : Problem S F α) : E (trunc · W) W := ⟨fun _ => Set.inter_subset_left, fun w m => le (eventually_trunc w m)⟩
  have dim {α : Type} [Fintype α] {V} {W : Problem S F α} (h : E V W) := γ.tendsto_dim_of_subset h.1 h.2
  have def' {α : Type} [Fintype α] {V} {W : Problem S F α} (h : E V W) := γ.tendsto_defect_of_subset h.1 h.2
  have union {α : Type} {V V'} {W W' : Problem S F α} (h : E V W) (k : E V' W') : E (fun s => V s ∪ V' s) (W ∪ W') :=
    ⟨fun s => Set.union_subset_union (h.1 s) (k.1 s), fun w => Or.rec (fun m => (h.2 w m).mono fun _ => .inl) fun m => (k.2 w m).mono fun _ => .inr⟩
  refine ⟨ν, ⟨grid, |C|, abs_nonneg _, high, fun W => ⟨le_of_tendsto_of_tendsto' (lim W).abs ((tendsto_finsetSum _ fun a _ => dim (base W) a).const_mul _) (bound W), fun g W' => ?_⟩⟩,
    fun W z => tendsto_nhds_unique (((t.tendsto z).comp (f := fun s => ((trunc_finite s W).preimage Subtype.val_injective.injOn).toFinset) ?_).congr fun s => ?_) (lim W)⟩
  · have k := union (base W) (V' := fun _ => .ker g) ⟨fun _ => le_rfl, by simp +contextual⟩
    have c := union (base W) (V' := fun s => (trunc s W').comap g) (W' := W'.comap g)
      ⟨fun s => Set.image_mono ((base _).1 s), Set.forall_mem_image.2 fun w m => ((base _).2 w m).mono fun _ m => ⟨w, m, rfl⟩⟩
    refine le_of_tendsto_of_tendsto (((lim W).sub (lim _)).sub (lim W')).abs ((tendsto_finsetSum _ fun a _ => (((def' (base W) a).add (def' k a)).add (def' (base W') a)).add
      ((((dim (base W) a).add (dim (base W') a)).add (dim k a)).sub ((dim c a).const_mul 2))).const_mul _) ?_
    filter_upwards [(eventually_all_finite (Set.finite_range _)).2 (base (.ker g)).2] with s h
    rw [show trunc s (W ∪ .ker g) = trunc s W ∪ .ker g from (Set.union_inter_distrib_right ..).trans (congrArg _ (Set.inter_subset_left.antisymm h))]
    exact (t.additive g (trunc_finite ..) (trunc_finite ..)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.sum_nonneg fun _ _ => add_nonneg (γ.error_nonneg ..) (γ.gap_nonneg ..)))
  · exact tendsto_atTop.2 fun p => (eventually_all_finset p).2 fun w _ => by simpa using (base W).2 w w.2
  · simp [Problem.part, trunc]

namespace Test
variable (t : γ.Test b₀ μ)
include t

theorem mono {b} (l : b ≤ b₀) : γ.Test b μ := let ⟨g, C, p, h, k⟩ := t; ⟨g, C, p, fun a m k => (Nat.cast_le.2 l).trans (h a m k), k⟩

theorem sub_dim (c : ℝ) {b : S.ι → ℝ} (l : ∀ k, b₀ ≤ b k) : γ.Test b₀ fun _ _ W => μ W - c * γ.dim W b := by
  classical
  obtain ⟨grid, C, p, high, h⟩ := t
  have key {x y : ℝ} {f : _ → ℝ} (n : ∀ a, 0 ≤ f a) (hx : |x| ≤ C * ∑ a ∈ grid, f a) (hy : |y| ≤ f b) : |x - c * y| ≤ (C + |c|) * ∑ a ∈ insert b grid, f a := by
    grw [abs_sub, abs_mul, hx, hy, add_mul]
    gcongr _ * ?_ + _ * ?_; exacts [Finset.sum_le_sum_of_subset_of_nonneg (by simp) fun a _ _ => n a, Finset.single_le_sum (fun a _ => n a) (by simp)]
  exact ⟨insert b grid, C + |c|, by positivity, Finset.forall_mem_insert .. |>.2 ⟨l, high⟩, fun W => ⟨key (fun _ => γ.dim_nonneg) (h W).1 (abs_of_nonneg γ.dim_nonneg).le,
    fun g W' => le_of_eq_of_le (congrArg _ (by ring)) (key (fun _ => add_nonneg (γ.error_nonneg ..) (γ.gap_nonneg ..)) ((h W).2 g W')
      (le_add_of_nonneg_of_le (γ.error_nonneg ..) (γ.abs_dim_le_gap ..)))⟩⟩

section
variable {W : I → Problem S F α} {W' : I → Problem S F β} {g : I → Matrix α β F}

omit t in
theorem small_sum {grid : Finset (S.ι → ℝ)} {C : ℝ} {f} {x : I → ℝ} (p : 0 ≤ C) (high : ∀ a ∈ grid, ∀ k, b₀ ≤ a k) (s : Small b₀ l ρ f) (h : ∀ i, |x i| ≤ C * ∑ a ∈ grid, f i a) :
    x =o[l] ρ := isLittleO_iff.2 fun ε pos =>
  let ⟨δ, d, lt⟩ := exists_pos_mul_lt pos (C * grid.card)
  ((eventually_all_finset _).2 fun a m => s a (high a m) δ d).mono fun i k => by
    grw [Real.norm_eq_abs, h, Finset.sum_le_sum k, ← lt.le, ← Real.le_norm_self (ρ i)]; simp [mul_assoc]

theorem exact (a : Small b₀ l ρ (γ.defect <| W ·)) (b : Small b₀ l ρ (γ.defect <| W' ·)) (c : Small b₀ l ρ fun i => γ.gap (W i) (g i) (W' i)) :
    (Small b₀ l ρ fun i => γ.defect (W i ∪ .ker (g i))) ∧ (fun i => μ (W i) - μ (W i ∪ .ker (g i)) - μ (W' i)) =o[l] ρ :=
  have k : Small b₀ l ρ fun i => γ.defect (W i ∪ .ker (g i)) := ((a.add b).add c.sum).le fun i a _ => by linarith [(abs_le.1 (γ.defect_three (W i) (W' i) (g i) a).1).1]
  let ⟨_, _, p, high, h⟩ := t; ⟨k, small_sum p high (((a.add k).add b).add c) fun _ => (h _).2 ..⟩

theorem near (k : Small b₀ l ρ fun i => γ.dim (W i ∪ .ker (g i))) (c : Small b₀ l ρ fun i => γ.gap (W i) (g i) (W' i)) :
    (Small b₀ l ρ (γ.defect <| W ·) ↔ Small b₀ l ρ (γ.defect <| W' ·)) ∧ (Small b₀ l ρ (γ.defect <| W ·) → (fun i => μ (W i) - μ (W' i)) =o[l] ρ) :=
  have d : Small b₀ l ρ fun i => γ.defect (W i ∪ .ker (g i)) := k.sum.le fun _ _ _ => γ.defect_le
  have e : Small b₀ l ρ (γ.defect <| W ·) ↔ Small b₀ l ρ (γ.defect <| W' ·) := ⟨fun a => ((a.add d).add c.sum).le fun _ _ _ => (γ.defect_three ..).2,
    fun a => ((a.add d).add c.sum).le fun i a _ => by linarith [(abs_le.1 (γ.defect_three (W i) (W' i) (g i) a).1).2]⟩
  let ⟨_, _, p, high, h⟩ := t; ⟨e, fun a => ((t.exact a (e.1 a) c).2.add (small_sum p high k fun _ => (h _).1)).congr_left fun _ => by ring⟩

end

variable {W : Problem S F α} {W' : Problem S F β} {g : Matrix α β F}

theorem eq_of_gap (n : W.Countable) (n' : W'.Countable) (h : ∀ a : S.ι → ℝ, (∀ k, b₀ ≤ a k) → γ.dim (W ∪ .ker g) a = 0 ∧ γ.gap W g W' a = 0) :
    (γ.RegularFrom b₀ W ↔ γ.RegularFrom b₀ W') ∧ (γ.RegularFrom b₀ W → μ W = μ W') := by
  have e {α : Type} [Fintype α] {W : Problem S F α} (n : W.Countable) : γ.RegularFrom b₀ W ↔ Small b₀ (pure ()) 0 fun _ => γ.defect W :=
    .trans ⟨fun h a l => (h.2 a l).le, fun h => ⟨n, fun a l => (h a l).antisymm γ.defect_nonneg⟩⟩ Small.const.symm
  simpa [e, n, n', sub_eq_zero, ↓isLittleO_pure] using t.near (l := pure ()) (Small.const.2 fun a l => (h a l).1.le) (Small.const.2 fun a l => (h a l).2.le)

theorem add_of_gap (r : γ.RegularFrom b₀ W) (n' : W'.Countable) (h : ∀ a : S.ι → ℝ, (∀ k, b₀ ≤ a k) → γ.gap W g W' a = 0) :
    (γ.RegularFrom b₀ (W ∪ .ker g) ↔ γ.RegularFrom b₀ W') ∧ (γ.RegularFrom b₀ W' → μ W = μ (W ∪ .ker g) + μ W') := by
  have key (r' : γ.RegularFrom b₀ W') :=
    t.exact (l := pure ()) (Small.const.2 fun a l => (r.2 a l).le) (Small.const.2 fun a l => (r'.2 a l).le) (Small.const.2 fun a l => (h a l).le)
  refine ⟨⟨fun k => ⟨n', fun a l => γ.defect_nonneg.antisymm' ((γ.defect_three W W' g a).2.trans ?_)⟩,
    fun k => ⟨r.1.union (Set.countable_range _), fun a l => (Small.const.1 (key k).1 a l).antisymm γ.defect_nonneg⟩⟩, fun k => by simpa [sub_sub, sub_eq_zero, ↓isLittleO_pure] using (key k).2⟩
  rw [r.2 a l, k.2 a l, Finset.sum_eq_zero fun T _ => h _ fun k => le_add_of_le_of_nonneg (l k) (by simp)]; simp

end Test

variable [IsHard (lin F)] [γ.HasSections] [NeZero b₀] {W : Problem S F α} {W' : Problem S F β} {g : Matrix α β F}

theorem pos_of_high {a : S.ι → ℝ} (l : ∀ k, b₀ ≤ a k) (k) : 0 < a k := (Nat.cast_pos.2 (NeZero.pos _)).trans_le (l k)

variable (γ) in
theorem _root_.GaussianVarieties.Omega.Iso.gap (h : Iso W g W') (n : W.Countable) (n' : W'.Countable) {a : S.ι → ℝ} (pos : ∀ k, 0 < a k) : γ.dim (W ∪ .ker g) a = 0 ∧ γ.gap W g W' a = 0 := by
  obtain ⟨c, y, z, e⟩ := γ.exists_gap_model n n' pos
  obtain ⟨h, d⟩ := h y z
  have l : (y.sol W.conds).map (y.mat g) ≤ y.sol W'.conds := Submodule.map_le_iff_le_comap.2 fun r m => (h r m).1
  rw [(e g).1, (e g).2, excess_eq_zero_of_le₂ l, excess_of_ge₃ l, (realModuleDim_mono l).antisymm (d.trans (realDim_map_eq₂ fun r m => (h r m).2).ge),
    (Submodule.eq_bot_iff (y.sol W.conds ⊓ (y.mat g).ker)).2 fun r m => (h r m.1).2 m.2]; simp

namespace Test
variable (t : γ.Test b₀ μ)
include t

theorem iso (h : Iso W g W') (n : W.Countable) (n' : W'.Countable) : (γ.RegularFrom b₀ W ↔ γ.RegularFrom b₀ W') ∧ (γ.RegularFrom b₀ W → μ W = μ W') :=
  t.eq_of_gap n n' fun _ l => h.gap γ n n' (pos_of_high l)

theorem multiple [DecidableEq α] (reg : γ.RegularFrom b₀ W) {φ : F →+* F} (comm : ∀ w ∈ W, ∀ a c, Commute (φ c) (w.2 a)) (c : F) :
    γ.RegularFrom b₀ (W ∪ .ker (.diagonal fun _ => φ c)) ∧ μ (W ∪ .ker (.diagonal fun _ => φ c)) = (1 - ‖c‖) * μ W := by
  let D (c : F) : Matrix α α F := .diagonal fun _ => φ c
  let K (p : F) := W ∪ .ker (D (1 - p))
  have count {V : Problem S F α} (h : V.Countable) (g : Matrix α α F) : (V ∪ .ker g).Countable := h.union (Set.countable_range _)
  have n (p) : (K p).Countable := count reg.1 _
  have mul (y : Marked F F S.Mark F) (a b v) : y.mat (D b) (y.mat (D a) v) = y.mat (D (a * b)) v := by simp [D]
  have stable (y : Marked F F S.Mark F) (c) {v} (m : v ∈ y.sol W.conds) : y.mat (D c) v ∈ y.sol W.conds := by
    rw [mem_conds] at m ⊢
    refine ⟨fun _ => y.form_mem _ m.1, fun w k => ?_⟩
    rw [form_mat, show (D c).mulVec w.2 = (w.2 · * φ c) from funext fun a => (Matrix.mulVec_diagonal ..).trans (comm w k a c), form_mul]
    exact y.act_mark _ (m.2 w k)
  have mem {y : Marked F F S.Mark F} (z : y.mark .zero = ⊥) (p v) : v ∈ y.sol (K p).conds ↔ v ∈ y.sol W.conds ∧ y.mat (D p) v = v := by
    simp [K, Marked.sol_ker _ _ _ z, D, funext_iff, sub_eq_zero, eq_comm (a := v _)]
  have image {y : Marked F F S.Mark F} (z : y.mark .zero = ⊥) {p} (i : p * p = p) : y.sol (K p).conds = (y.sol W.conds).map (y.mat (D p)) :=
    le_antisymm (fun v m => ⟨v, (mem z ..).1 m⟩) (Submodule.map_le_iff_le_comap.2 fun v m => (mem z ..).2 ⟨stable y p m, by rw [mul, i]⟩)
  have dim {y : Marked F F S.Mark F} (z : y.mark .zero = ⊥) {p} (i : p * p = p) : rdim F (y.sol (K p).conds) = rdim F (y.sol W.conds) * ‖p‖ := by
    rw [image z i, show y.mat (D p) = ((y.along φ).pi α).act (op p) from LinearMap.ext fun _ => y.mat_diagonal _]
    exact rdim_map_act_eq_mul_norm (x := ((y.along φ).pi α).restrict (y.sol W.conds) fun c _ m => by have := stable y c.unop m; rwa [mat_diagonal] at this) p
  have regular {p} (i : p * p = p) : γ.RegularFrom b₀ (K p) := ⟨n p, fun a l => by
    have := γ.defect_add W a (A := .ker (D (1 - p))) (B := .ker (D (1 - (1 - p))))
    rw [reg.2 a l, Finset.sum_eq_zero fun T _ => ?_] at this
    · exact γ.defect_nonneg.antisymm' ((le_add_of_nonneg_right γ.defect_nonneg).trans (this.trans (by simp)))
    obtain ⟨c, -, y, z, e⟩ := γ.exists_dim_model (((n p).union (n (1 - p))).image Prod.fst) (a := (a · + T.card)) fun k => by have := pos_of_high l k; positivity
    replace e (V) (s : V ⊆ K p ∪ K (1 - p)) := e V fun w m => .inr ⟨w, s m, rfl⟩
    rw [e W (by grind), e (K p) (by simp), e (K (1 - p)) (by simp), e _ le_rfl, dim z i, dim z (IsIdempotentElem.one_sub i), rank_one_sub i,
      (Submodule.eq_bot_iff (y.sol (Problem.conds (K p ∪ K (1 - p))))).2 fun v m => ?_]
    · simp; ring
    rw [Problem.conds, Set.image_union, sol_union] at m
    rw [← ((mem z ..).1 m.1).2, ← ((mem z ..).1 m.2).2, mul, one_sub_mul, i]; simp [D, funext_iff]⟩
  have add {p q} (i : p * p = p) (j : q * q = q) (pq : p * q = 0) (qp : q * p = 0) : μ (K (p + q)) = μ (K p) + μ (K q) := by
    have k := t.iso (W' := K (p + q) ∪ .ker (D q)) (.of_eq fun y z => Submodule.ext fun v => by
      rw [Marked.sol_ker y (K _) _ z, Submodule.mem_inf, mem z, mem z, and_assoc, show y.mat (D (p + q)) v = y.mat (D p) v + y.mat (D q) v by ext; simp [D, -mat_apply]]
      have : y.mat (D q) (y.mat (D p) v) = 0 := by rw [mul, pq]; simp [D, funext_iff]
      simp only [LinearMap.mem_ker]; grind) (n p) (count (n _) _)
    rw [k.2 (regular i)]
    refine (t.add_of_gap (regular (by simp [add_mul, mul_add, i, j, pq, qp])) (n q) fun a l => ?_).2 (regular j)
    obtain ⟨c, y, z, e⟩ := γ.exists_gap_model (n (p + q)) (n q) (pos_of_high l)
    rw [(e _).2, image z (p := p + q) (by simp [add_mul, mul_add, i, j, pq, qp]), ← Submodule.map_comp,
      show y.mat (D q) ∘ₗ y.mat (D (p + q)) = y.mat (D q) from LinearMap.ext fun _ => (mul ..).trans (by rw [add_mul, pq, j, zero_add]), ← image z j]; simp [excess_eq_zero_of_le₂]
  have equal {p q a b} (i : p * p = p) (j : q * q = q) (e : a * q * b = p) (l : ‖q‖ ≤ ‖p‖) : μ (K p) = μ (K q) :=
    (t.iso (g := D (a * q)) (fun y z => ⟨fun v m => ⟨(mem z ..).2 ⟨stable y _ ((mem z ..).1 m).1, by rw [mul, mul_assoc, j]⟩,
      fun h => by rw [← ((mem z ..).1 m).2, ← e, ← mul, h, map_zero]⟩, by grw [dim z i, dim z j, l]; exact realModuleDim_nonneg⟩) (n p) (n q)).2 (regular i)
  have total : μ (K 1) = μ W := (t.iso (.of_eq fun y z => Submodule.ext fun v => by simp [mem z, D]) (n 1) reg.1).2 (regular (mul_one _))
  obtain ⟨grid, C, pos, -, bound⟩ := id t
  have key := linear_of_additive (f := (μ <| K ·)) add equal (B := C * ∑ a ∈ grid, γ.dim (∅ : Problem S F α) a)
    (fun p => (bound _).1.trans (by gcongr; exact γ.dim_anti (by simp))) (proj_idem (a := c) (b := c))
  have k := t.iso (W' := W ∪ .ker (D c)) (.of_eq fun y z => Submodule.ext fun v => by
    have := fun v => act_proj (a := c) (b := c) (y.along φ).act (v := v)
    simp at this; rw [mem z]; simp [Marked.sol_ker _ _ _ z, D, funext_iff, this]) (n (proj c c)) (count reg.1 _)
  refine ⟨k.1.1 (regular proj_idem), (k.2 (regular proj_idem)).symm.trans (key.trans (congrArg₂ _ ?_ total))⟩
  simpa [← Pi.zero_def, pair_zero] using norm_proj (f := fun _ : Option Unit => c) (s := ∅) (j := none)

end Test
end Germs
end GaussianVarieties
