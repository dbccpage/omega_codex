import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Base.Pencil
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratingScalars

set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Link.Wide
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Summit.Model Matrix Finset
open Products.Lat (unit)
variable {P A ι : Type} [Divisors P] [Ring A] {d r n₀ : ℕ} {X : Summit.Model P d} {Y : X.Over} {F : Tests.Filtration (convex P) d A} {H : (convex P).Convex} {a Q Z : Deg H} {ε : ℝ}
  (𝓑 : ∀ n, Submodule ℚ (X.E n))

local notation "𝐡" => Tests.Space.polar H

structure HasVertices (Q : P → ℝ) (φ : Fin (r + 1) → X.E n₀) : Prop where
  mem (j : Fin (r + 1)) : φ j ∈ 𝓑 n₀
  top (p : P) : IsGreatest (.range fun j => X.val n₀ p (φ j)) (Q p)
  nonneg : 0 ≤ Q

def OnBase (Z : Deg H) : Prop := ∀ b ≥ (0 : ℝ), ∀ θ > (0 : ℝ), ∃ (n r : ℕ) (φ : Fin (r + 1) → X.E n) (Q : Deg H), HasVertices 𝓑 Q φ ∧ ∀ p, |Q.1 p - b * Z.1 p| ≤ θ * H.1 p

variable {𝓑}

theorem HasVertices.smul {Q : P → ℝ} {φ : Fin (r + 1) → X.E n₀} (h : HasVertices 𝓑 Q φ) {t : ℚ} (p : 0 ≤ (t : ℝ)) : HasVertices 𝓑 ((t : ℝ) • Q) (t • φ) :=
  ⟨fun j => Submodule.smul_mem _ _ (h.mem j), fun x => ⟨(h.top x).1.imp fun j e => by simp [Val.map_rat, ← e], Set.forall_mem_range.2 fun j => by
    simpa [Val.map_rat] using mul_le_mul_of_nonneg_left ((h.top x).2 ⟨j, rfl⟩) p⟩, smul_nonneg p h.nonneg⟩

theorem HasVertices.isConvex {Q : P → ℝ} {φ : Fin (r + 1) → X.E n₀} (h : HasVertices 𝓑 Q φ) : IsConvex Q :=
  IsConvex.congr (sup'_induction (p := IsConvex) univ_nonempty (fun j p => X.val n₀ p (φ j)) (fun _ a _ b => Divisors.sup_mem a b) fun _ _ => Divisors.unit_mem (X.unit ..)) fun p => by
    rw [Finset.sup'_apply]
    first
    | exact le_antisymm (sup'_le _ _ fun j _ => (h.top p).2 ⟨j, rfl⟩) ((h.top p).1.elim fun j e => le_sup'_of_le _ (mem_univ j) e.ge)
    | exact ge_antisymm (sup'_le _ _ fun j _ => (h.top p).2 ⟨j, rfl⟩) ((h.top p).1.elim fun j e => le_sup'_of_le _ (mem_univ j) e.ge)

theorem OnBase.smul (h : OnBase 𝓑 Z) {c : ℝ} (p : 0 ≤ c) : OnBase 𝓑 (c • Z) := fun b q => by simpa [mul_assoc] using h (b * c) (mul_nonneg q p)

theorem eventually_onBase {Z : P → ℝ} (h : ∀ ε > 0, ∃ (n r : ℕ) (φ : Fin (r + 1) → X.E n) (Q : _), HasVertices 𝓑 Q φ ∧ ∀ p, |Q p - Z p| ≤ ε * majorant p) :
    ∀ᶠ H in Fibres.polars P, ∀ c > (0 : ℝ), c • majorant ≤ H.1 → ∀ g : Deg H, g.1 = Z → OnBase 𝓑 g := by
  obtain ⟨M, bound⟩ := Divisors.exists_le (Divisors.limit_mem (u := Z) fun ε p => let ⟨_, _, _, Q, v, l⟩ := h ε p; ⟨Q, v.isConvex, fun p => (abs_sub_comm ..).trans_le (l p)⟩)
  choose n r φ Q v near using fun k : ℕ => h (1 / (k + 1)) (by positivity)
  filter_upwards [eventually_countable_forall.2 fun k => Fibres.polars_mem (Submodule.subset_span (v k).isConvex)] with H mem c pc big g e b pb θ pθ
  have pos := half_pos (mul_pos pθ pc)
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt pos |M|
  obtain ⟨t, lo, hi⟩ := exists_rat_btwn (lt_add_of_pos_right b pδ)
  have pt := le_trans pb lo.le
  obtain ⟨k, late⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (t : ℝ)).eventually_le_const (u := θ * c / 2) (by rwa [mul_zero])).exists
  refine ⟨_, _, _, (t : ℝ) • ⟨Q k, mem k⟩, (v k).smul pt, fun p => ?_⟩
  have := (majorant_pos p).le
  change |t * Q k p - _| ≤ _
  grw [e, show t * Q k p - b * Z p = t * (Q k p - Z p) + (t - b) * Z p by ring, abs_add_le, abs_mul, abs_mul, near, bound, le_abs_self M, abs_of_nonneg pt, abs_of_pos (sub_pos.2 lo),
    ← show c * majorant p ≤ _ from big p, ← mul_assoc, late, show (t : ℝ) - b ≤ δ by linarith]
  nlinarith

theorem commute_rat (χ : ℚ →+* A) (q : ℚ) (x : A) : Commute (χ q) x := (((isUnit_iff_ne_zero (a := (q.den : ℚ))).2 (by simp)).map χ).mul_right_cancel (by
    rw [mul_assoc x, ← _root_.map_mul, Rat.mul_den_eq_num, map_natCast, (Nat.commute_cast x _).right_comm, ← map_natCast χ, ← _root_.map_mul, Rat.mul_den_eq_num, map_intCast, Int.cast_comm])

namespace Cone

variable (𝓑) in
structure IsFlat {K : Type} [OpField K] {n : Deg H → ℕ} (C : Cone K F n) (f : Y.Ring →+* A) : Prop where
  step {n r : ℕ} {φ : Fin (r + 1) → X.E n} {Q a : Deg H} : HasVertices 𝓑 Q φ → Weak.ample H a → IsConvex (a - r • Q).1 → C.dim (a + Q) = C.dim a ∧ C.Separates (fun j => f (unit Y (φ j))) Q a
  thick {a : Deg H} {ε : ℝ} : IsConvex a.1 → 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, C.dim (a + θ • 𝐡) ≤ C.dim a + ε ∧ C.dim a ≤ Mx.rk (C.act a (a + θ • 𝐡) 1) + ε

variable (𝓑 F) in
def Stocks (f : Y.Ring →+* A) (S : Subring A) : Prop := ∀ ⦃n r : ℕ⦄ ⦃φ : Fin (r + 1) → X.E n⦄ ⦃Q⦄, HasVertices 𝓑 Q φ →
  ∃ y : _ → A, (∀ i j, Commute (y i) (y j)) ∧ ∀ j, y j ∈ S ∧ y j ∈ F.sec Q ∧ ∃ v ∈ F.sec 0, v * y j = f (unit Y (φ j))

theorem exists_root (am : Weak.ample H a) (g : Deg H) : ∃ k : ℕ, IsConvex (a - (k + 1 : ℝ)⁻¹ • g).1 := by
  obtain ⟨⟨θ, pos, cv⟩, r, -, dom⟩ := And.intro am g.2
  obtain ⟨k, many⟩ := exists_lt_nsmul (show 0 < θ from pos) r
  refine ⟨k, ?_⟩
  rw [show a - (k + 1 : ℝ)⁻¹ • g = a - θ • 𝐡 + (k + 1 : ℝ)⁻¹ • (r • 𝐡 - g + ((k + 1) * θ - r) • 𝐡) by match_scalars <;> field_simp; ring]
  exact Divisors.add_mem cv ((convex P).Convex.smul_mem (by positivity) (add_mem dom ((convex P).Convex.smul_mem (by rw [nsmul_eq_mul] at many; linarith [show 0 < θ from pos]) H.2)))

variable [Finite ι] {K : ι → Type} [∀ l, OpField (K l)] {n : ι → Deg H → ℕ} {C : ∀ l, Cone (K l) F (n l)} {f : Y.Ring →+* A} {S : Subring A} (flat : ∀ l, (C l).IsFlat 𝓑 f)
  (stock : Stocks F 𝓑 f S) (χ : ℚ →+* A) (const : ∀ c, χ c ∈ F.sec 0)
include flat stock const

theorem exists_polytope {φ : Fin (r + 1) → X.E n₀} (v : HasVertices 𝓑 Q φ) (am : Weak.ample H a) (pos : 0 < ε) :
    ∃ s ∈ S, s ∈ F.sec Q ∧ ∀ l, (C l).dim (a + Q) = (C l).dim a ∧ (C l).dim a ≤ Mx.rk ((C l).act a (a + Q) s) + ε := by
  obtain ⟨k, g, ψ, root, rfl, small⟩ : ∃ (k : ℕ) (g : Deg H) (ψ : Fin (r + 1) → X.E n₀), HasVertices 𝓑 g ψ ∧ (k + 1) • g = Q ∧ IsConvex (a - r • g).1 :=
    let ⟨k, small⟩ := exists_root am (r • Q)
    ⟨k, (k + 1 : ℝ)⁻¹ • Q, _, by simpa using v.smul (t := (k + 1)⁻¹) (by positivity), by rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_succ, smul_inv_smul₀ (by positivity)], by rwa [smul_comm]⟩
  replace v := root
  obtain ⟨y, comm, each⟩ := stock v
  choose inside mem u zero eq using each
  have ray (i : ℕ) : IsConvex (i • g).1 := nsmul_mem (S := (convex P).Convex) v.isConvex i
  have cv i : IsConvex (a + i • g).1 := Weak.isConvex_of_ample ((Weak.ample H).add am (ray i))
  have step l {b} (late : IsConvex (b - a).1) := (flat l).step (a := b) v (add_sub_cancel a b ▸ (Weak.ample H).add am late) (isConvex_of_isConvex_sub small (by rwa [sub_sub_sub_cancel_right]))
  suffices ∀ δ > 0, ∀ i : ℕ, ∃ s ∈ S, s ∈ F.sec ↑(i • g) ∧ ∀ l, (C l).dim (a + i • g) = (C l).dim a ∧ (C l).dim a ≤ Mx.rk ((C l).act a (a + i • g) s) + i * δ by
    simpa only [Nat.cast_succ, mul_div_cancel₀ _ (k.cast_add_one_ne_zero (R := ℝ))] using this _ (div_pos pos k.cast_add_one_pos) (k + 1)
  intro δ pos i
  induction i with
  | zero => rw [zero_smul, add_zero]; exact ⟨1, one_mem _, F.one le_rfl, by simp [dim]⟩
  | succ i ih =>
    obtain ⟨s, o, m, ih⟩ := ih
    obtain ⟨c, good⟩ := (eventually_all.2 fun l => eventually_injective (C := C l) (cv i) v.isConvex pos χ (fun c => ⟨const c, commute_rat χ c⟩) (t := (Nat.cast : ℕ → ℚ))
      (fun _ _ ne => (sub_ne_zero.2 (Nat.cast_injective.ne ne)).isUnit) mem comm fun b late => (step l (isConvex_of_isConvex_sub (ray i) (by rwa [sub_sub]))).2.of_sum (isConvex_of_isConvex_sub (cv i) late) v.isConvex mem
        fun j => ⟨fun k => if k = j then u j else 0, fun _ => by dsimp only; split; exacts [zero j, zero_mem _], by simp [eq]⟩).exists
    have sec : ∑ j, χ ((c : ℚ) ^ j.1) * y j ∈ F.sec g := sum_mem fun j _ => by simpa only [zero_add] using F.mul (const _) (mem j)
    rw [succ_nsmul, ← add_assoc]
    refine ⟨(∑ j, χ ((c : ℚ) ^ j.1) * y j) * s, mul_mem (sum_mem fun j _ => mul_mem (by rw [_root_.map_pow, map_natCast]; exact pow_mem (natCast_mem ..) _) (inside j)) o,
      by rw [add_comm _ g]; exact F.mul sec m, fun l => ?_⟩
    have same := (step l (b := a + i • g) (by rw [add_sub_cancel_left]; exact ray i)).1
    refine ⟨same.trans (ih l).1, ?_⟩
    push_cast
    linarith [good l, (ih l).1, (ih l).2, ((C l).rk_mul (c := a + i • g + g) (Weak.isConvex_of_ample am) (cv i) (up m a) (Divisors.add_mem (cv i) v.isConvex) (up sec _)).2.2]

theorem eventually_section (big : X.IsBig H) (on : OnBase 𝓑 Z) (cZ : IsConvex Z.1) (p : IsConvex a.1) (pos : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0,
    ∃ s ∈ S, s ∈ F.sec ↑(a + Z + θ • 𝐡 - a) ∧ ∀ l, (C l).dim (a + Z) ≤ (C l).dim a + ε ∧ (C l).dim a ≤ Mx.rk ((C l).act a (a + Z + θ • 𝐡) s) + ε := by
  have q : IsConvex (a + Z).1 := Divisors.add_mem p cZ
  have thick := eventually_all.2 fun l => ((flat l).thick p (half_pos pos)).and ((flat l).thick q (half_pos pos))
  filter_upwards [thick, (show Tendsto ((2 : ℝ) * ·) (𝓝[>] 0) (𝓝[>] 0) by simpa using Filter.TendstoNhdsWithinIoi.const_mul two_pos (tendsto_id (x := 𝓝[>] (0 : ℝ)))).eventually thick,
    self_mem_nhdsWithin] with θ once twice (z : 0 < θ)
  obtain ⟨_, _, _, Q, v, near⟩ := on 1 zero_le_one θ z
  have am {a : Deg H} {θ : ℝ} (p : IsConvex a.1) (z : 0 < θ) : Weak.ample H (a + θ • 𝐡) := ⟨θ, z, by rwa [Over.lower, add_sub_cancel_right]⟩
  have cv {a : Deg H} {θ} (p) (z) := Weak.isConvex_of_ample (@am a θ p z)
  have z₂ := mul_pos two_pos z
  obtain ⟨⟨s, o, m, k⟩, _, -, -, same⟩ := And.intro (exists_polytope flat stock χ const v (am p z₂) (half_pos pos))
    (exists_polytope flat stock χ const v (am p z) pos)
  have one {a b : Deg H} (l : ∀ x, |Q.1 x - 1 * Z.1 x| ≤ θ * (𝐡).1 x → a.1 x ≤ b.1 x) : 1 ∈ F.sec ↑(b - a) := F.one (sub_nonneg.2 fun x => l x (near x))
  have mem : s ∈ F.sec ↑(a + Z + θ • 𝐡 - a) := one_mul s ▸ F.mul_mem_sub (up m a) (one fun x l => by simp; linarith [le_of_abs_le l])
  refine ⟨s, o, mem, fun l => ⟨?_, ?_⟩⟩
  · have c : IsConvex (a + θ • 𝐡 + Q).1 := Divisors.add_mem (cv p z) v.isConvex
    have i := @one (a + Z) (a + θ • 𝐡 + Q) fun x l => by simp; linarith [neg_le_of_abs_le l]
    have x := ((C l).rk_mul q c i (cv q z₂) (one fun x l => by simp; linarith [le_of_abs_le l])).1
    rw [one_mul] at x
    linarith [((C l).rk_le q c i).2, (same l).1, (once l).1.1, (twice l).2.2]
  have c : IsConvex (a + (2 * θ) • 𝐡 + Q).1 := Divisors.add_mem (cv p z₂) v.isConvex
  have x := ((C l).rk_mul p (cv q z) mem c (one fun x l => by simp; linarith [neg_le_of_abs_le l])).1
  have y := ((C l).rk_mul p (cv p z₂) (up (g := (2 * θ) • 𝐡) (F.one (big.smul z₂).nonneg) a) c (up m _)).2.2
  rw [one_mul] at x; rw [mul_one] at y
  linarith [(k l).2, (twice l).1.2]

theorem dim_eq (big : X.IsBig H) (on : OnBase 𝓑 Z) (cZ : IsConvex Z.1) (p : IsConvex a.1) (l) : (C l).dim (a + Z) = (C l).dim a := by
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨θ, z, ⟨s, -, m, k⟩, thick, -⟩ := (eventually_mem_nhdsWithin.and ((eventually_section flat stock χ const big on cZ p (half_pos pos)).and
    ((flat l).thick (a := a + Z) (Divisors.add_mem p cZ) (half_pos pos)))).exists
  have := ((C l).rk_le p (b := a + Z + θ • 𝐡) (Divisors.add_mem (Divisors.add_mem p cZ) (big.smul z).convex) m).2
  exact abs_le.2 ⟨by linarith [(k l).2], by linarith [(k l).1]⟩

end Cone
end FormsAsCovers.Summit.Robustness.Link.Wide
