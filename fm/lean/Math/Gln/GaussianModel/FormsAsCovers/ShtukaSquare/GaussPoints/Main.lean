import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Pairs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.GenericPairs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Estimate

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand Grand.Mirror GaussianFoundations.Galois Maass Filter Topology Finset 𝔸
open GaussianFoundations hiding Spot
open Far hiding res
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)
open FormsAsCovers.Blur.Contact (mirror)
open scoped BigOperators

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι σ : Type} [Finite ι] [Fintype σ] [DecidableEq σ] {β : Set (GL (Fin n) 𝔸)} {γ : GL (Fin n) 𝔸}
  {C R δ q a b N N' ε η : ℝ} {θ : Pos}

namespace Cycle
variable {p : Nat.Primes} {𝕜 : Residue (matrices L) p} (Y : Cycle n 𝕜 σ)

def point (x : σ → Qbar) : FarPoint n := ⟨Y.g, chart Y.dir x⟩

def model (v : Spot (matrices L) p) (x : σ → Qbar) : FarModel L n := modelAt L p v.level Y.scale (Y.point x)

def centre (x : σ → ZMod p) : Centre n 𝕜 where
  toFarPoint := Y.point fun j => (x j).val
  linear := ⟨Y.stable, add_mem (Y.mem _) (sum_mem fun _ _ => Submodule.smul_mem _ _ (Y.mem _))⟩
  integral := Y.integral
  int i := by simpa only [point, chart, Pi.add_apply, Finset.sum_apply] using! (Y.int _ i).add (.sum _ fun j _ => (isIntegral_natCast _).mul (Y.int _ i))
  red := chart Y.red x
  has i := by
    simp only [point, chart, Pi.add_apply, Finset.sum_apply]
    exact has_add (Y.has _ i) (has_sum fun j => has_mul (by simp [Residue.Has]) (Y.has _ i))
  scale := Y.scale
  pos := Y.pos

omit [DecidableEq σ] in
theorem exists_disc {v : Spot (matrices L) p} {ε : Root p} (deep : v.ε.depth ≤ Y.scale * ε.depth) (x) (Λ : Lifts p σ δ) (i u) :
    ∃ D : Disc (Y.centre x) v, D.point = Y.point (ε.point (Λ.lift x i) u) := by
  have int : IsIntegral ℤ ε.val := .of_pow ε.ne.bot_lt (ε.pow_eq ▸ isIntegral_natCast _)
  refine ⟨⟨ε, deep, ∑ j, (ε.val ^ (ε.order - 1) * Λ.h i j + u j) • Y.dir j, sum_mem fun _ _ => Submodule.smul_mem _ _ (Y.mem _), fun k => ?_⟩, congrArg (FarPoint.mk Y.g) ?_⟩
  · rw [Finset.sum_apply]; exact .sum _ fun j _ => (((int.pow _).mul (isIntegral_intCast _)).add (isIntegral_intCast _)).mul (Y.int ..)
  simp only [centre, point, chart, add_assoc, smul_sum, ← sum_add_distrib, smul_smul, ← add_smul, mul_add, ← mul_assoc, mul_pow_sub_one ε.ne, ε.pow_eq]
  simp [Root.point, Lifts.lift, add_assoc]

end Cycle

namespace Stage
variable (S : Stage (matrices L) n σ β γ C R) (v : Spot (matrices L) S.p)

theorem exists_root : ∃ ε : Root S.p, S.X ^ n * ε.depth ∈ Set.Icc v.ε.depth (2 * v.ε.depth) := by
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near (one_le_pow₀ (n := n) S.one_le) one_lt_two
  obtain ⟨e, h⟩ := IsAlgClosed.exists_pow_nat_eq v.ε.val (Nat.two_pow_pos k)
  have z := v.ε.depth_pos
  refine ⟨⟨e, 2 ^ k * v.ε.order, by simp [v.ε.ne], by rw [pow_mul, h, v.ε.pow_eq]⟩, ?_⟩
  rw [show Root.depth ⟨e, _, _, _⟩ = v.ε.depth / 2 ^ k by simp [Root.depth, div_div, mul_comm]]
  constructor <;> field_simp <;> linarith [pow_succ (2 : ℝ) k]

def root : Root S.p := (S.exists_root v).choose

variable (Λ : Lifts S.p σ δ)

def left (j : S.grid.P) (i : Λ.H) : σ → Qbar := v.ε.point (Λ.lift (S.grid.dir j) i) (Λ.u i)

def right (j : S.grid.P) (k : σ → Fin S.B) (i : Λ.H) : σ → Qbar := (S.root v).point (Λ.lift (S.grid.slide j k) i) (Λ.u i)

theorem estimate {A : (σ → Qbar) → (σ → Qbar) → L.Sub ι} (first : ∀ x, Λ.Ruled (matrices L) v.ε q (a * S.X ^ n * (S.p : ℕ) ^ v.level) N (A · x))
    (second : ∀ y, Λ.Ruled (matrices L) (S.root v) q (b * (S.p : ℕ) * (S.p : ℕ) ^ v.level) N' (A y))
    (q0 : 0 < q) (a0 : 0 < a) (b0 : 0 < b) (C0 : 0 < C) (d : δ ∈ Set.Ioc 0 (1 / 20)) (one : 1 ≤ N ∧ 1 ≤ N')
    (ha : a ≤ δ ^ 3 * θ * R ^ n) (hb : 2 * C * (2 * R) ^ n * b ≤ δ ^ 3 * θ) (room : S.M + 4 * N / δ ^ 4 ≤ δ * S.p) (room' : S.B + 4 * N' / δ ^ 4 ≤ δ * S.p) (X) :
    𝔼 j, 𝔼 i, 𝔼 k, 𝔼 i', (v.depth θ).defect q (A (S.left v Λ j i) (S.right v Λ j k i')) X ≤
      C * 𝔼 x, 𝔼 i', 𝔼 y, 𝔼 i, (v.depth θ).defect q (A (Λ.lift y i ·) (Λ.lift x i' ·)) X + (C + 1) * (Fintype.card σ * (61 * δ)) := by
  have ⟨d0, d1⟩ := d; have ⟨N1, N2⟩ := one
  have := S.p.2.pos; have := S.one_le; have := θ.2; have := v.ε.depth_pos; have := (S.root v).depth_pos
  have le : δ * S.p ≤ S.p := mul_le_of_le_one_left (by positivity) (by linarith)
  have zero (ε : Root S.p) (a : σ → ℤ) : ε.point a 0 = (a · : _ → Qbar) := by ext; simp [Root.point]
  refine (S.grid.estimate (d := v.depth θ) S.many Λ first second q0 ⟨by positivity, N1, d0, d1, ?_, room.trans le⟩ ⟨by positivity, N2, d0, d1, ?_, room'.trans le⟩
    (le_of_add_le_of_nonneg_left room (by positivity)) (le_of_add_le_of_nonneg_left room' (by positivity)) X).trans_eq (by simp only [zero]) <;>
    dsimp only [Spot.depth, Spot.unit]
  · grw [ha, ← S.side.1]; exact le_of_eq (by ring)
  calc _ ≤ C * (2 * R) ^ n * b * S.B * (S.p : ℕ) ^ v.level * (S.X ^ n * (S.root v).depth) := by
        nth_grw 1 [S.box.1]; grw [S.side.2]; exact le_of_eq (by ring)
    _ ≤ _ := by
      grw [show C * (2 * R) ^ n * b ≤ δ ^ 3 * θ / 2 by linarith, show S.X ^ n * (S.root v).depth ≤ _ from (S.exists_root v).choose_spec.2]; exact le_of_eq (by ring)

end Stage

variable [NeZero n]

variable (L) in
open Classical in
theorem exists_stage_meets (card : Fintype.card σ + 1 = frank n) (cell : β ∈ 𝓝 1) : ∃ γ ∈ linearGL n, absDet γ = 1 ∧ ∃ C > 0, ∀ (d : GenericityCondition L n) (B), ∀ ε > 0,
    ∀ᶠ R in atTop, ∀ s : ℝ, ∃ s' : ℝ, ∀ p : ℝ, ∃ S : Stage (matrices L) n σ β γ C R, p ≤ S.p ∧ (S.p : ℝ) ∈ Set.Icc (s * S.X ^ n) (s' * S.X ^ n) ∧
      ∃ bad : Finset (S.grid.P × (σ → Fin S.B)), (bad.dens : ℝ) ≤ ε ∧ ∀ j k, (j, k) ∉ bad → (S.Y.centre (S.grid.dir j)).Meets d ∧
        (S.Z.centre (S.grid.slide j k)).Meets d ∧ Linked (S.Y.centre (S.grid.dir j)) (S.Z.centre (S.grid.slide j k)) β B := by
  obtain ⟨γ, lin, det, C, C0, h⟩ := exists_stage (matrices L) card cell
  refine ⟨γ, lin, det, C, C0, fun d B ε z => ?_⟩
  obtain ⟨U, u, V, v, sub⟩ := mem_prod_iff.1 d.mem
  obtain ⟨p₁, large⟩ := (mem_cofinite.1 u |>.image fun p => (p.1 : ℝ)).bddAbove
  have m := lt_min d.pos one_pos
  refine (h d.t.test (K := d.K ∪ ⋃ s, tsupport (d.t.test.label s).1) (fun s _ m => .inr (Set.mem_iUnion_of_mem s m))
    (d.compact.union (isCompact_iUnion fun s => (d.t.test.label s).1.hasCompactSupport)) V v B _ (mul_pos z m)).mono fun R h s => (h s).imp fun s' h p => ?_
  obtain ⟨S, big, ratio, a, b, apart, mean⟩ := h (p ⊔ (p₁ + 1))
  have mem : S.p ∈ U := by_contra fun n => by linarith [large ⟨_, n, rfl⟩, le_of_max_le_right big]
  refine ⟨S, le_of_max_le_left big, ratio, univ.filter (min d.δ 1 ≤ S.flaws d.t.test (d.K ∪ ⋃ s, tsupport (d.t.test.label s).1) ·),
    le_of_mul_le_mul_right (le_trans ?_ mean) m, fun j k out => ?_⟩
  · rw [nnratCast_dens, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, ← nsmul_eq_mul]; gcongr
    exact (card_nsmul_le_sum _ _ _ fun _ m => (mem_filter.1 m).2).trans (sum_le_univ_sum_of_nonneg fun _ => add_nonneg (flaw_mem_Icc ..).1 (flaw_mem_Icc ..).1)
  have meets {K} (x : Centre n S.𝕜) (far : x.g ∈ V) (l : genericityDefect d.t.test (d.K ∪ K) S.𝕜 x.g x.scale x.red < min d.δ 1) : x.Meets d := by
    unfold genericityDefect at l; split_ifs at l with inj
    · exact ⟨sub ⟨mem, far⟩, inj.mono fun _ => .inl, by clear * - l; grind⟩
    · simp at l
  rw [mem_filter_univ, not_le] at out
  have link := S.grid.link j k
  refine ⟨meets _ a (lt_of_add_lt_of_nonneg_left out (flaw_mem_Icc ..).1), meets _ b (lt_of_add_lt_of_nonneg_right out (flaw_mem_Icc ..).1),
    _, S.grid.mem j k, _, link, S.lifts j k, apart j k, ?_⟩
  obtain ⟨_, agree, -⟩ := link.first
  change S.Y.scale * _ = S.Z.scale
  rw [S.scale_left, S.scale_right, agree.density_eq, S.lattice, ← density_shrink (one_pos.trans_le S.one_le)]; simp [density, det, link.det]

variable (L) in
theorem exists_stage_vanishes (card : Fintype.card σ + 1 = frank n) (cell : β ∈ 𝓝 1) (compact : IsCompact β) : ∃ γ ∈ linearGL n, absDet γ = 1 ∧ ∃ C > 0,
    ∀ {ι : Type} [Finite ι] {X X' : (Sht (matrices L) n).Sub ι} {ε θ η} (e e'), IsEquation ε β θ X X' → ε + Sht.gap X e + Sht.gap (mirror L n X') e' < η → ∀ ρ > 0,
      ∀ᶠ g in fresh _, ∀ᶠ g' in fresh _, ∀ᶠ R in atTop, ∀ s : ℝ, ∃ s' : ℝ, ∀ p : ℝ, ∃ S : Stage (matrices L) n σ β γ C R, p ≤ S.p ∧
        (S.p : ℝ) ∈ Set.Icc (s * S.X ^ n) (s' * S.X ^ n) ∧ ∃ bad : Finset (S.grid.P × (σ → Fin S.B)), (bad.dens : ℝ) ≤ ρ ∧
          ∀ l, Computes l S.𝕜.point → ∀ᶠ v in l, ∀ j k, (j, k) ∉ bad → ∀ {δ} (Λ : Lifts S.p σ δ) (i i'),
            exc ((v.depth θ).red (e'.eval (constants L).incl (S.Z.model v (S.right v Λ j k i')) g'))
              ((v.depth θ).red (e.eval (constants L).incl (S.Y.model v (S.left v Λ j i)) g)) < η := by
  obtain ⟨γ, lin, det, C, C0, h⟩ := exists_stage_meets L card cell
  refine ⟨γ, lin, det, C, C0, fun e e' eq lt ρ z => (eq.eventually compact e e' lt).mono fun g => (·.mono fun g' ⟨d, B, key⟩ =>
    (h d B ρ z).mono fun R h s => (h s).imp fun s' h p => ?_)⟩
  obtain ⟨S, big, ratio, bad, few, good⟩ := h p
  refine ⟨S, big, ratio, bad, few, fun l near => eventually_all.2 fun j => eventually_all.2 fun k => eventually_imp_distrib_left.2 fun out => ?_⟩
  obtain ⟨a, b, c⟩ := good j k out
  filter_upwards [key _ _ _ _ a b c l near] with v h δ Λ i i'
  obtain ⟨D, u⟩ := S.Y.exists_disc (v := v) (ε := v.ε) (by rw [S.scale_left, one_mul]) (S.grid.dir j) Λ i (Λ.u i)
  obtain ⟨D', w⟩ := S.Z.exists_disc (v := v) (ε := S.root v) (S.scale_right ▸ (S.exists_root v).choose_spec.1) (S.grid.slide j k) Λ i' (Λ.u i')
  have := h D D'
  rwa [u, w] at this

end FormsAsCovers.Blur.Gauss
