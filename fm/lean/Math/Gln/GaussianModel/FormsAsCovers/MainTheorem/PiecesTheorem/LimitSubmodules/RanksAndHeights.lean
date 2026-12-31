import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.LegSymmetry
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.SemistableSolutions

noncomputable section
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Products.Lat (Stage Dir Margins)
open Products.Steps (tick)
open Yoneda (NearSectionPair Sites Scaled whole whole_apply len mass)

variable {P ι ρ R : Type} [Divisors P] [Fintype ρ] [DecidableEq ρ] [OpField R] {d q : ℕ} {X : Model P d} {H : (convex P).Convex} {r m : ℝ}

section
variable {Y : X.Over} {V : Wide Y H} {M : Y.Mod H}

variable [Consts Y.C R] [Serves Y.C R] {S : Yoneda.Exchange Y.C R} {T : NearSectionPair H S} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {Z : Products.GradedSubmodules M} {E : Term Y H} {o : Deg H} {l : ρ → ℕ}
  (σ : Scaled (Y := Y) (Products.GradedSubmodules.quot Z) N o (l · • E.h))

theorem dim_scaled (a) : dim σ.Q a = σ.w * (Rk ⊤ (Z.1 a)).toReal := (σ.multiple.dim a).trans <|
  congrArg (σ.w * ENNReal.toReal ·) ((Rk.comap_eq (Z.1 a).mkQ_surjective ⊤ ⊥).symm.trans (congrArg _ (Z.1 a).ker_mkQ))

variable {σ} in
theorem Term.Twists.tendsto_rank (W : E.Twists σ m) (r) : Tendsto (fun i => W.weight i * (Rk ⊤ (Z.1 (E.g i + l r • E.h))).toReal) atTop (𝓝 (Mx.rk (σ.R _ (σ.G.isConvex r)).P)) := by
  have e (v) : T.total σ.L (fun _ : Unit => l r • E.h + o) v - mass (⊥ : Submodule Y.flat.Cᵐᵒᵖ (T.Rows σ.L (fun _ : Unit => l r • E.h + o) v)) = dim σ.Q (l r • E.h + o + T.deg v) := by
    rw [mass, Rk.eq_zero le_rfl, ENNReal.toReal_zero, sub_zero, NearSectionPair.total, mass, Yoneda.Rk_power]
    rw [Fintype.card_unit, Nat.cast_one, one_mul]; exact tendsto_nhds_unique (σ.L.tendsto_dim (l r • E.h + o + T.deg v)) tendsto_const_nhds
  have k := (σ.spans.comp fun _ : Unit => r).grows (N := fun _ => ⊥) (fun _ _ _ _ => (Submodule.map_bot _).le)
    (((σ.R _ (σ.G.isConvex r)).generates.tendsto_dim (σ.R _ (σ.G.isConvex r)).1.1).congr fun _ => by rw [e])
  exact (Tendsto.comp k W.large).congr' (W.eq.mono fun i eq => by simp only [Function.comp, e]; rw [← dim_shift σ.Q (b := E.g i + l r • E.h) (Set.mem_of_eq_of_mem (by abel) eq), dim_scaled, mul_div_right_comm])

def twists (side) (α β : ℕ) (eq : ∀ i, E.g i - (o + T.legs side (α, 0) + 2 ^ i • T.legs side (α + 1, β + 1)) ∈ principal Y H)
    (unit : ∀ i, E.μ i = 4 ^ i * m) : E.Twists σ (σ.w * m / ((α + 1) * (β + 1))) where
  v i := Yoneda.flipped side (α + 2 ^ i * (α + 1), 2 ^ i * (β + 1))
  large := tendsto_atTop_mono (fun i => have := i.lt_two_pow_self; Yoneda.le_flipped side <| Prod.mk_le_mk.2 ⟨by nlinarith, by nlinarith⟩) tendsto_atTop_diagonal
  eq := .of_forall fun i => (Set.mem_of_eq_of_mem · (eq i)) <| by rw [T.deg_flipped, add_assoc, ← map_nsmul, ← map_add]; simp [whole_apply, mul_add]
  unit := by
    have t := (tendsto_const_nhds (x := σ.w * m)).div (((tendsto_const_nhds (x := (α : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) |>.add_const (α + 1 : ℝ)).mul_const (β + 1 : ℝ))
      (by positivity)
    rw [zero_add] at t
    exact t.congr fun i => by rw [Yoneda.area_flipped, unit, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, Pi.div_apply]; push_cast; field_simp

end

open Products (xs)

variable [NeZero d] {F : Products.Lat.Frame ι X H} {W : Stage F} (S : Products.Generic.Site W) {ν : ι → Deg H}

omit [NeZero d] in
theorem tiny_smul {c : ι → ℝ} (t : Tendsto c F.𝒰 (𝓝 0)) (i : Dir) : F.Tiny fun n => c n • F.dir i n := fun θ p => (t.eventually (Icc_mem_nhds (neg_lt_zero.2 p) p)).mono fun n ⟨a, b⟩ => by
  have k {c : ℝ} (l : 0 ≤ θ + c) : Grand.Limit.IsConvex (θ • F.deg 1 n + c • F.dir i n).1 := by
    rw [show θ • F.deg 1 n + c • F.dir i n = θ • F.deg (Function.update 1 i 0) n + (θ + c) • F.dir i n by
      nth_rw 1 [show (1 : Products.Lat.Point) = Function.update (1 : Products.Lat.Point) i 0 + i.by 1 by ext1 j; by_cases j = i <;> simp [*]]
      rw [F.deg_add, F.deg_by]; push_cast; module]
    exact Divisors.add_mem (Divisors.smul_mem p.le (F.convex_deg _ n)) (Divisors.smul_mem l (F.convex_dir i n))
  exact ⟨k (by linarith), by convert k (c := -c n) (by linarith) using 2; module⟩

def generic (q a : ℕ) : ℝ := Products.Generic.excess S.L (S.g + tick .one q a) (fun _ => ⊤) S.rel

variable {S} (slow : S.g .slow = 1) (formula : ∀ δ > 0, W.plain.Formula (Function.update S.g .slow δ) S.N) (tiny : F.Tiny ν)
include slow formula tiny

theorem le_generic (q a : ℕ) (p : 0 < r) : S.GenericLengthLe (fun n i => |xs ⊤ ((S.N n).1 (F.deg (S.far i) n + a • (F.deg (tick .one q 1) n + ν n))) - generic S q a * S.unit n i|) r := by
  replace formula := ((Function.update_eq_self_iff (f := S.g)).2 slow.symm ▸ formula 1 one_pos).add (tick .one q a)
  exact (S.add (tick .one q a)).length_near (by simpa) (.const (.top formula.isDef.has.pos)) (.const formula) (tiny.nsmul a)
    (fun n i => by simp only [Products.Generic.Site.far, F.deg_add, F.deg_by, Pi.smul_apply]; push_cast; module) p

theorem exists_low (q) (p : 0 < r) {β : ι → ℕ} (large : Tendsto β F.𝒰 atTop) : ∃ k > (0 : ℕ), ∃ j : ι → ℕ, Tendsto j F.𝒰 atTop ∧ ∀ᶠ n in F.𝒰, j n ≤ β n ∧ ∀ a ≤ q, ∀ s ≤ (1 : ℕ),
    xs ⊤ ((S.N n).1 (a • (F.deg (tick .one q 1) n + ν n) + F.deg (Function.update S.g .slow 0) n + ((1 + (s + 1) / (k * (β n + 1) : ℝ)) / (j n + 1)) • F.slow.deg n + F.deg (S.L.up k) n + (s / (β n + 1 : ℝ)) • F.deg (Dir.fast.by S.L.f) n)) <
      (generic S q a + r) * (k / (j n + 1)) * W.unit n := by
  have move (δ a) : Function.update (S.g + tick .one q a) .slow δ = Function.update S.g .slow δ + tick .one q a := by ext1 i; cases i <;> simp
  obtain ⟨k, z, all⟩ := ((eventually_gt_atTop 0).and ((Set.finite_Iic q).eventually_all.2 fun a _ =>
    (S.add (tick .one q a)).eventually_low (by simpa) (fun δ p => move δ a ▸ (formula δ p).add _) p)).exists
  refine ⟨k, z, F.exists_diagonal (p := fun j n => j ≤ β n ∧ ∀ a ≤ q, ∀ s ≤ (1 : ℕ), xs ⊤ ((S.N n).1 (a • (F.deg (tick .one q 1) n + ν n) + F.deg (Function.update S.g .slow 0) n +
    ((1 + (s + 1) / (k * (β n + 1) : ℝ)) / (j + 1)) • F.slow.deg n + F.deg (S.L.up k) n + (s / (β n + 1 : ℝ)) • F.deg (Dir.fast.by S.L.f) n)) < (generic S q a + r) * (k / (j + 1)) * W.unit n) fun j =>
    (large.eventually_ge_atTop j).and <| (Set.finite_Iic q).eventually_all.2 fun a le =>
    (Set.finite_Iic 1).eventually_all.2 fun s _ => ?_⟩
  have t (c : ℝ) := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp large).mul_const c
  simp only [zero_mul] at t
  filter_upwards [all a le (j + 1)⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ le_add_self⟩ (fun n => a • (F.deg (tick .one q 1) n + ν n) + F.deg (Function.update S.g .slow 0) n +
    ((1 + (s + 1) / (k * (β n + 1) : ℝ)) / (j + 1)) • F.slow.deg n + F.deg (S.L.up k) n + (s / (β n + 1 : ℝ)) • F.deg (Dir.fast.by S.L.f) n) 
    ((((tiny.nsmul a).add (tiny_smul (t ((s + 1) / (k * (j + 1)))) .slow)).add (tiny_smul (t (s * S.L.f)) .fast)).congr fun n => by
      rw [move, show Function.update S.g .slow (j + 1 : ℚ≥0)⁻¹ = Function.update S.g .slow 0 + Dir.slow.by (j + 1)⁻¹ by ext1 i; cases i <;> simp]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, F.deg_add, F.deg_by, Function.comp, Products.Lat.Frame.dir]; push_cast; match_scalars <;> field_simp <;> ring)] with n lt
  have := W.pos n
  rw [← div_lt_iff₀ this, ← div_lt_iff₀ (by positivity), div_eq_inv_mul (k : ℝ)]; push_cast at lt; exact sub_lt_iff_lt_add'.1 (abs_lt.1 lt).2

omit slow formula tiny in
theorem le_of_errors {x y a b l v u δ e : ℝ} (p : 0 < u) (h : |x - l * y + v * u| ≤ δ * u) (i : |x - a * u| ≤ e * u) (j : |y - b * u| ≤ e * u) (small : (1 + |l|) * e ≤ r) : |a - l * b + v| ≤ δ + r := by
  replace j := abs_le.1 ((abs_mul l _).trans_le (mul_le_mul_of_nonneg_left j (abs_nonneg _)))
  rw [abs_le] at h i ⊢
  constructor <;> refine le_of_mul_le_mul_right ?_ p <;> linarith [mul_le_mul_of_nonneg_right small p.le]

omit tiny in
theorem abs_growth_le {M : Margins} {𝒯 𝒟 v τ} (st : S.IsStable M 𝒯 𝒟 m v) (mem : τ ∈ 𝒯) (pos : 0 < M.q) :
    |generic S 1 1 - M.l * generic S 1 0 + M.ε * v τ| ≤ M.δ * m := le_of_forall_pos_le_add fun r p => by
  obtain ⟨e, z, small⟩ := exists_pos_mul_lt p (1 + |M.l|)
  obtain ⟨n, a, b, c⟩ := (Eventually.and (st.mean τ mem) (.and (le_generic slow formula Products.Lat.Frame.tiny_zero 1 1 z) (le_generic slow formula Products.Lat.Frame.tiny_zero 1 0 z))).exists
  obtain ⟨i, a, b, c⟩ := (a.and (b.and c)).exists
  have row (a : ℕ) : F.deg (S.far i) n + a • (F.deg (tick .one 1 1) n + (0 : ι → Deg H) n) = F.deg ((S.row M (a * M.q)).far i) n := by
    simp only [Products.Generic.Site.far, F.deg_add, F.deg_by, Pi.zero_apply]; push_cast; match_scalars <;> field_simp
  beta_reduce at a b c
  rw [row] at b c; rw [one_mul] at b; rw [zero_mul] at c
  exact le_of_errors (S.unit_pos n i) a b c small.le

end FormsAsCovers.Summit.Prime.Ends
