import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TestHypotheses

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Model Model.Over
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (Sites ClosureSquareData Decides)
open FormsAsCovers.Summit.Prime.Ends (Ready StepScaleParameters corner generic)
open UltraPower (diag)
open Closed

local notation "Cv" => Grand.Limit.IsConvex

open Products.Generic (relations)
open Products.Lat (grid)
open FormsAsCovers.Close (flow Recurrence AreFrobenius)

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F}
  {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ}

section
variable {h : Ready E} {ν ν' : Mult ι} (J : Job h ν ν')

def unitOf {Y : X.Over} (M : Y.Mod H) (ω : Windows) (h : Deg H) (g : ℕ → Deg H) (u : ℕ → ℝ) : ℝ :=
  (limUnder atTop fun i => blockRank M (ω.deg d h · + g i) (ω.deg d h · + g i) (fun r s => Y.all.of (ω.deg d h r - ω.deg d h s) (if r = s then 1 else 0)) / u i)⁻¹

abbrev Job.rank (n : ι) : ℝ := unitOf (Y := E.Y n) (Products.GradedSubmodules.quot (J.N₀ n)) J.ω (J.𝔥 n) (fun i => F.deg (J.site.far i) n) (J.m * J.site.unit n ·)

def Query.Spot.Place.rank {𝒬 : Query E} {π} {x : 𝒬.Spot} (p : x.Place π) (n : ι) : ℝ := letI S := 𝒬.site x.r (x.g + grid 𝒬.M.q' 0 p.b 0)
  (2 * π.rows : ℝ)⁻¹ ⊔ unitOf (Y := E.Y n) (Products.GradedSubmodules.quot (relations x.r 𝒬.s 𝒬.t n)) ⟨π.count, π.q, 2 ^ π.Δ.i, p.start⟩ (F.deg (tick .one π.q 1) n + p.e n)
    (fun i => F.deg (S.far i) n) (x.m * S.unit n ·) ⊓ 2 * π.Λ

theorem Query.Spot.Place.rank_mem {𝒬 : Query E} {π} {x : 𝒬.Spot} (p : x.Place π) (n) : p.rank n ∈ Set.Icc (2 * π.rows : ℝ)⁻¹ ((2 * π.rows : ℝ)⁻¹ ⊔ 2 * π.Λ) :=
  ⟨le_sup_left, sup_le_sup_left inf_le_right _⟩

theorem rk_block_one {Y : X.Over} {B : Ground} {A : B.Tame tripleUltrafilter} {R : Inner Y H A} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {a : ρ → Deg H} (G : R.Folding a) :
    Mx.rk (.of fun j i : Σ j, Fin (R.n (a j)) => R.act (a i.1) (a j.1) (fun _ => if j.1 = i.1 then 1 else 0) j.2 i.2) = 1 := by
  have e : Mx.rk (G.U * G.V) = 1 := by simp [G.UV]
  refine .trans (congrArg Mx.rk (.trans (Matrix.ext fun j i => ?_) G.VU.symm)) (le_antisymm ((Mx.rk_mul_le_right ..).trans (by simpa using Mx.rk_le_rows G.U)) ?_)
  · by_cases k : j.1 = i.1 <;> simp only [Inner.block, Matrix.of_apply, Matrix.one_apply, k, ite_true, ite_false] <;> rfl
  rw [← e, ← Matrix.mul_one (G.U * G.V), ← G.UV, Matrix.mul_assoc, ← Matrix.mul_assoc G.V]; exact (Mx.rk_mul_le_right ..).trans (Mx.rk_mul_le_left ..)

theorem Job.mean_le {τ} (mem : τ ∈ J.𝒯) : Prime.Ends.generic J.site J.ω.q J.ω.q - J.M.l * Prime.Ends.generic J.site J.ω.q 0 + J.M.ε * J.v τ ≤ J.M.δ * J.m ∨ J.ω.q = 0 := or_iff_not_imp_right.2 fun q => by
  simpa only [Prime.Ends.generic, show tick .one J.ω.q J.ω.q = tick .one 1 1 by simp [tick, q], show tick .one J.ω.q 0 = tick .one 1 0 by simp [tick]] using
    le_of_abs_le (Prime.Ends.abs_growth_le (S := J.site) J.legs.1 J.formula J.stable mem (J.mesh.1 ▸ Nat.mul_pos J.pos.2.2.1 (Nat.pos_of_ne_zero q)))

variable {J} {f : A.model.Lower X pull} {𝔽 : CoverField 𝕃} [IsCover 𝔽] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {z : Zone (Weil 𝕃) Γ}
  {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {inf : rows.Infinite} {κ : Type} [Fintype κ] {θ γ : ℝ} {D steps b : ℕ} {n : ι}
  {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : ClosureSquareData i} {Φ : Floor H f home 𝔽} (T : J.Data z count apart inf κ θ γ D steps b n Φ)

set_option maxHeartbeats 800000 in
theorem Job.Data.rank_eq : J.rank n = T.m' := by
  have pos := (div_pos J.pos.1 (mul_pos two_pos J.pos.2.2.2)).trans_le T.mem.1
  have t := (T.sees (s := fun r s => if r = s then 1 else 0) T.V.G.isConvex T.V.G.isConvex fun r s => by split; exacts [by subst r; exact (E.Y n).all.one_mem_sub _, zero_mem _]).div_const T.m'
  rw [rk_block_one T.V.G, one_div] at t
  exact inv_eq_iff_eq_inv.2 (t.congr fun _ => by rw [div_div, div_mul_cancel₀ _ pos.ne']).limUnder_eq

theorem Job.Data.Rounds.gain_le {T : J.Data z count apart inf κ θ γ D steps b n Φ} {dividingLine U g Q} (r : T.Rounds dividingLine U g Q) : g ≤ T.m'⁻¹ + 7 * J.M.ε := by
  have pos := (div_pos J.pos.1 (mul_pos two_pos J.pos.2.2.2)).trans_le T.mem.1
  have top : T.V.excess J.M.l U ≤ 1 := (sub_le_self _ (mul_nonneg J.slope.1 (rk_nonneg _))).trans ((rk_mono le_top).trans_eq (by simp))
  refine le_of_mul_le_mul_right ?_ pos
  rw [add_mul, inv_mul_cancel₀ pos.ne']
  linarith only [r.gain.2, top, J.small.2.1.trans (mul_le_mul_of_nonneg_left T.mem.1 (J.margins.2.1.1.le.trans J.margins.2.1.2)), mul_le_mul_of_nonneg_right J.margins.2.1.2 pos.le]

end

theorem tame_mono {Y : X.Over} {h : Deg H} {Q : Y.Cx H} {b : ℕ} {u : ℝ} (p : 0 < u) : (∃ κ > (0 : ℝ), ∃ μ : ℝ, κ⁻¹ ⊔ μ ≤ b ∧ Products.Rough.IsTame h κ (μ * u) Q) →
    Products.Rough.IsTame h (b + 1 : ℝ)⁻¹ (b * u) Q
  | ⟨_, k, _, le, t⟩, θ, i => (t.mono (mul_le_mul_of_nonneg_right (le_sup_right.trans le) p.le) θ i).trans <|
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge i.1 i.2 (inv_le_of_inv_le₀ k ((le_sup_left.trans le).trans (lt_add_one _).le))) (by positivity)

theorem isStableOnCell_test_of_within {B : Ground} {A : B.Tame tripleUltrafilter} {V : Tuple A} {κ : Type} [Countable κ] {s k r D i : ℕ} {C η α : ℝ} (damper : V.SharedSiteConstants s) (t : V.Loose C (s + 2 : ℝ)⁻¹) (pos : 0 ≤ C) (η0 : 0 < η)
    {a : κ → Op A.L} (mem : ∀ i, a i ∈ V.ops ∧ Lies B.sites (a i)) (splits : B.SplitsAt tripleUltrafilter) (le : i ≤ D)
    (h : Prime.Decide A (fun _ : Unit => V) (fun _ => t.t) (fun _ => a) (2 * η) (α - 4 * (C * 4) * η) k {()} (r + (D + 1) + 2 / η)) {c : B.Cell tripleUltrafilter} (within : c.Within r) :
    IsDeterminedOnCellForOperators (damper.test t pos) c a k η α (1 / (i + 1)) := by
  rw [← sub_add_cancel α (4 * (C * 4) * η)]
  refine Decide.isStableOnCell_of_splitsAt_of_within (t := fun _ : Unit => damper.test t pos) (a := fun _ => a) (n := ()) (r := r + (D + 1)) ?_ (mem · |>.1) splits Nat.one_div_pos_of_nat
    (by rw [mul_one_div, one_le_div (by positivity)]; norm_cast; omega) (within.mono (by linarith only [(within.2 0 0).1, (within.2 0 0).2]) (le_add_of_nonneg_right (by positivity)))
  apply decide_of_small (t := fun _ : Unit => damper.test t pos) (a := fun _ => a) (by positivity) η0 fun _ => mem
  apply Tuple.SharedSiteConstants.decide (fun _ : Unit => damper) η0.le; exact @h

theorem areDeterminedTests_of {B : Ground} {A : B.Tame tripleUltrafilter} {V : ℕ → Tuple A} {κ : Type} [Countable κ] {s : ℕ} {C η α : ℝ} (D : ∀ l, (V l).SharedSiteConstants s) (t : ∀ l, (V l).Loose C (s + 2 : ℝ)⁻¹) (pos : 0 ≤ C)
    (η0 : 0 < η) (h : ∀ k s r, ∃ a : ℕ → κ → Op A.L, (∀ l i, a l i ∈ (V l).ops ∧ Lies B.sites (a l i)) ∧ Prime.Decide A V (t · |>.t) a (2 * η) (α - 4 * (C * 4) * η) k s r) :
    AreDeterminedTests A (fun l => (D l).test (t l) pos) κ η α := by
  rw [← sub_add_cancel α (4 * (C * 4) * η)]
  refine areDeterminedTests_of_small (by positivity) η0 fun k s r => ?_
  obtain ⟨a, mem, h⟩ := h k s r
  refine ⟨a, mem, ?_⟩
  apply Tuple.SharedSiteConstants.decide D η0.le; exact @h

theorem abs_scaled {u a b m ε s x D : ℝ} (p : 0 < a) (h : u ∈ Set.Icc a b) (m0 : 0 < m) (ε0 : 0 < ε) (sign : |s| ≤ 1) (le : |x| ≤ D * m) : |u / m * s / ε * x| ≤ b * |D| / ε := by
  have u0 := p.trans_le h.1
  rw [abs_mul, abs_div, abs_mul, abs_of_pos ε0, abs_of_pos (div_pos u0 m0)]
  grw [sign, le, ← h.2, ← le_abs_self D]; exact le_of_eq (by field_simp)

theorem product_le {n u m k α β e ε s x : ℝ} (n0 : 0 < n) (lo : (2 * n)⁻¹ ≤ u) (m0 : 0 < m) (k0 : 0 < k) (α0 : 0 ≤ α) (e0 : 0 ≤ e) (ε0 : 0 < ε) (le : ε ≤ e / k) (small : 24 * n * α ≤ β * k)
    (h : u / m * s / ε * x ≤ 12 * α) : s * x ≤ β * e * m := by
  have u0 : 0 < u := lo.trans_lt' (by positivity)
  grw [show s * x = u / m * s / ε * x * (ε * m / u) by field_simp, h, le, ← lo, ← (div_le_iff₀ k0).2 small]; exact le_of_eq (by field_simp; ring)

theorem eventually_abs_le {𝒰 : Ultrafilter ι} {A : ι → Type*} [∀ n, Nonempty (A n)] {p q : ∀ n, A n → Prop} {f : ∀ n, A n → ℝ} {b : ℝ}
    (h : ∀ s : ℝ, |s| = 1 → ∀ x : ∀ n, A n, ¬∀ᶠ n in 𝒰, (p n (x n) ∧ q n (x n)) ∧ b < s * f n (x n)) : ∀ᶠ n in 𝒰, ∀ x, p n x → q n x → |f n x| ≤ b := by
  replace h (s e) := Ultrafilter.eventually_not.2 fun k => ((skolem (P := fun n x => (p n x ∧ q n x) ∧ b < s * f n x)).1 k).elim (h s e)
  filter_upwards [h 1 abs_one, h (-1) (by simp)] with n a b
  clear h; grind

namespace TestConstants
variable {r : ℕ} (π : TestConstants d r) (c K : ℝ)

def bound : ℝ := c * (2 * K ^ 2 + 4 * (K * (2 * π.rows + 7 + K))) + 1

def price : ℝ := π.k * (2 * π.Λ) * (2 * π.bound c K)

def extra : ℝ := π.sides * (2 * π.Λ) * (d + 1) * π.bound c K

theorem bound_pos {c K : ℝ} (p : 0 ≤ c) (q : 0 ≤ K) : 0 < π.bound c K := by unfold bound; positivity

def ε (C e : ℝ) : ℝ := e / (π.k + e * (C * cost ⟨π.count, 0, 0, 0⟩ (π.Δ.C * 2 ^ (r + 5)) K + π.k * K))

variable {c K} in
theorem le_bound {m ε g : ℝ} (c0 : 0 ≤ c) (K0 : 0 ≤ K) (m0 : 0 ≤ m) (e : ε ≤ 1) (l : g ≤ 2 * π.rows + 7) : c * (K ^ 2 * (1 + ε) * m + 4 * (K * (g * m + K * ε * m))) + m ≤ π.bound c K * m := by
  grw [e, l, bound]; exact le_of_eq (by ring)

variable {c K} in
theorem mul_div_add_le_badProfileBound {m u β a b v η x t e g : ℝ} (G0 : 0 < π.bound c K) (m0 : 0 < m) (u0 : 0 < u) (hi : u ≤ 2 * π.Λ) (β0 : 0 ≤ β) (near : -(η * m) ≤ a - v)
    (le : a - b ≤ x + 2 * π.bound c K * m * (β + π.α / 16 / π.price c K)) (tiny : π.k * u * η ≤ π.α / 16) (tie : π.k * u * (x / m) ≤ t + e + π.α / 4 + g) :
    π.k * u * ((v - b) / m) + π.α / 8 ≤ t + (π.price c K * β + π.α / 2 + g) + e := by
  obtain ⟨k0, Λ0, α0, -⟩ := π.pos
  have p : 0 < π.price c K := by unfold price; positivity
  have k : π.k * u * (2 * π.bound c K) * (β + π.α / 16 / π.price c K) ≤ π.price c K * β + π.α / 16 := by grw [hi, ← price]; exact le_of_eq (by field_simp)
  grw [show (v - b) / m ≤ η + x / m + 2 * π.bound c K * (β + π.α / 16 / π.price c K) from (div_le_iff₀ m0).2 (by linarith only [near, le, div_mul_cancel₀ x m0.ne'])]
  linarith only [k, tiny, tie]

variable {K} in
theorem ε_mem {C e : ℝ} (K0 : 0 ≤ K) (C0 : 0 ≤ C) (p : 0 < e) : π.ε K C e ∈ Set.Ioc 0 (e / π.k) :=
  have k := π.pos.1; ⟨by unfold ε cost; positivity, div_le_div_of_nonneg_left p.le k (le_add_of_nonneg_right (by unfold cost; positivity))⟩

variable {c K} in
theorem test_le_excess_growth_bound {m u β a v η x t e g w C A ε δ : ℝ} (G0 : 0 < π.bound c K) (m0 : 0 < m) (u0 : 0 < u) (hi : u ≤ 2 * π.Λ) (β0 : 0 ≤ β) (C0 : 0 ≤ C) (A0 : 0 ≤ A) (K0 : 0 ≤ K) (ε0 : 0 < ε)
    (δ0 : 0 ≤ δ) (η1 : η ≤ 1) (near : |a - v| ≤ η * m) (size : |a| ≤ π.bound c K * m) (le : x ≤ a + 2 * π.bound c K * m * (β + π.α / 16 / π.price c K)) (tiny : π.k * u * η ≤ π.α / 16)
    (mean : w + ε * v ≤ δ * m) (growth : e ≤ (w / m + δ) * u) (top : e ≤ (π.bound c K + 1 + 1 + 1) * (ε * u))
    (last : 2 * π.Λ * (((C * A + π.k * K) * (π.bound c K + 1) + C * A * (π.bound c K + 3 + A)) * ε + 2 / (ε / (π.k + ε * (C * A + π.k * K))) * δ) ≤ π.α / 16)
    (tie : t ≤ π.k * u * (x / m) + C * (A * (e + A * (ε * u))) + 3 * π.α / 16 + g) :
    e + ε / (π.k + ε * (C * A + π.k * K)) * t ≤ ε / (π.k + ε * (C * A + π.k * K)) * (π.price c K * β + 3 * π.α / 8 + g) := by
  have k0 := π.pos.1
  grw [top] at tie; grw [← hi] at last; rw [abs_le] at near size
  have key := π.mul_div_add_le_badProfileBound (a := -a) (v := -v) (b := 0) (x := -x) (t := -t) (g := g) (e := C * (A * ((π.bound c K + 3 + A) * (ε * u))) - π.α / 16) G0 m0 u0 hi β0
    (by linarith only [near.2]) (by linarith only [le]) tiny (by rw [neg_div]; linarith only [tie])
  have low : -(π.bound c K + 1) ≤ v / m := (le_div_iff₀ m0).2 (by linarith only [near.2, size.1, mul_le_of_le_one_left m0.le η1])
  grw [show w / m ≤ δ - ε * (v / m) by rw [le_sub_iff_add_le, ← mul_div_assoc, ← add_div, div_le_iff₀ m0]; exact mean] at growth
  rw [sub_zero, neg_div] at key
  rw [← le_sub_iff_add_le, ← mul_sub, ← inv_mul_le_iff₀ (by positivity)]
  grw [growth]
  rw [show (ε / (π.k + ε * (C * A + π.k * K)))⁻¹ * ((δ - ε * (v / m) + δ) * u) =
    u * (2 / (ε / (π.k + ε * (C * A + π.k * K))) * δ) - (π.k + ε * (C * A + π.k * K)) * u * (v / m) by field_simp; ring]
  linarith only [key, last, mul_le_mul_of_nonneg_left low (show 0 ≤ ε * (C * A + π.k * K) * u by positivity)]

structure Suits (M : Margins) (C ζ : ℝ) : Prop where
  pos : 0 ≤ c ∧ M.ε < 1
  big : cost ⟨π.count, 0, 0, 0⟩ (π.Δ.C * 2 ^ (r + 5)) M.C ≤ C
  top : (cost ⟨π.count, 0, 0, 0⟩ (π.Δ.C * 2 ^ (r + 5)) M.C ⊔ (π.bound c M.C + 1 + 1 + 1)) * (M.ε * (2 * π.Λ)) ≤ C * π.ε M.C C M.ε
  drift : 0 < c ∧ 192 * c ≤ π.drift ∧ 10 * c * π.k ≤ C
  fine : ζ ≤ π.α * π.ε M.C C M.ε
  room : letI K := cost ⟨π.count, 0, 0, 0⟩ (π.Δ.C * 2 ^ (r + 5)) M.C
    (C * K + π.k * M.C) * (K * (M.ε * (2 * π.Λ))) + π.k / M.ε * (40 * ζ + 3 * M.δ * (2 * π.Λ)) ≤ π.α / 8
  small : π.k * (2 * π.Λ) * M.η ≤ π.α / 16 ∧ 2 * (2 * π.price c M.C + 3 * π.extra c M.C) * M.η ≤ π.α
  more : 1024 * (d + 1) * c ≤ π.drift ∧ (π.bound c M.C + 1) * 4 ≤ C ∧ M.C * M.ε ≤ 1 ∧ M.ε / (2 * π.k) ≤ π.ε M.C C M.ε
  sides : π.sides * (2 * π.Λ) * (d + 1) * (M.C + π.bound c M.C) * M.ε ≤ π.α / 16
  last : letI K := cost ⟨π.count, 0, 0, 0⟩ (π.Δ.C * 2 ^ (r + 5)) M.C
    2 * π.Λ * (((C * K + π.k * M.C) * (π.bound c M.C + 1) + C * K * (π.bound c M.C + 3 + K)) * M.ε + 2 / π.ε M.C C M.ε * M.δ) ≤ π.α / 16

end TestConstants

variable {n₀ : ℕ} [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)] {Z : GaussianFoundations.Flow}
  {𝓦 : Integers.Cover (thetaCode 𝕃) Z} {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)} {Fr : GaussianFoundations.Ideles.DegOne (Fld n₀) → flow Λ} {P₁ : Type} [Limit.Divisors P₁] {places : Finset (GaussianFoundations.Ideles.Place (Fld n₀))}
  {pr : P₁ → FormsAsCovers.Graph.Pair n₀} {B : Fibres.TowerBands Fr places pr} {y c : ℝ} {rec : Recurrence (Fld n₀)}

theorem abs_profile (ψ : (B.profiles y).Ψ) {j} {g : flow (B.C j).labels → ℝ} (h : ∀ σ, |(flow _).pos σ| ≤ y → |g σ| ≤ c) : |∫ z, ψ.1 z * g ((B.C j).q z)| ≤ c := by
  refine (MeasureTheory.norm_integral_le_of_norm_le (G := ℝ) ((MeasureTheory.integrable_of_integral_eq_one ψ.2.total).mul_const c) (.of_forall fun z => ?_)).trans_eq
    (by rw [MeasureTheory.integral_mul_const, ψ.2.total, one_mul])
  by_cases e : ψ.1 z = 0; · simp [e]
  rw [norm_mul, Real.norm_of_nonneg (ψ.2.nonneg z)]; exact mul_le_mul_of_nonneg_left (h _ ((congrArg abs ((B.C j).restricts.pos z)).trans_le (ψ.2.near z e))) (ψ.2.nonneg z)

theorem integral_sub_solutions (ψ : (B.profiles y).Ψ) {j} (on : (B.C j).Carries ψ.1) {f g : flow (B.C j).labels → ℝ} (p : Continuous f) (q : Continuous g) :
    ∫ z, ψ.1 z * (f - g) ((B.C j).q z) = (∫ z, ψ.1 z * f ((B.C j).q z)) - ∫ z, ψ.1 z * g ((B.C j).q z) := by
  obtain ⟨Ψ, -, compact, e⟩ := on
  have int {f : flow (B.C j).labels → ℝ} (p : Continuous f) : MeasureTheory.Integrable fun z => ψ.1 z * f ((B.C j).q z) := by
    obtain ⟨b, le⟩ := IsCompact.exists_bound_of_continuousOn compact p.continuousOn
    have i := MeasureTheory.integrable_of_integral_eq_one ψ.2.total
    refine (i.norm.mul_const b).mono' (i.1.mul (p.comp (map_continuous _)).aestronglyMeasurable) (.of_forall fun z => ?_)
    by_cases n : ψ.1 z = 0; · simp [n]
    grw [norm_mul, le _ (subset_tsupport _ ((congrFun e z).symm.trans_ne n))]
  simpa only [Pi.sub_apply, mul_sub] using MeasureTheory.integral_sub (int p) (int q)

theorem integral_product (ψ : (B.profiles y).Ψ) {j} (on : (B.C j).Carries ψ.1) {f g h : flow (B.C j).labels → ℝ} (p : Continuous f) (q : Continuous g) (r : Continuous h) (a b : ℝ) :
    letI m (f : _ → ℝ) := ∫ z, ψ.1 z * f ((B.C j).q z); m (f - a • g + b • h) = m f - a * m g + b * m h := by
  beta_reduce
  rw [← sub_neg_eq_add, ← neg_smul, integral_sub_solutions ψ on (p.sub (q.const_smul a)) (r.const_smul _), integral_sub_solutions ψ on p (q.const_smul a)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (ψ.1 _), MeasureTheory.integral_const_mul]; ring

theorem label_shift (S : Products.Generic.Site E) (t : ι → Transport.Test H) (n Q) :
    S.label (fun n => t n ∘ₗ Products.Rough.shift (F.one.deg n)) n Q = (S.add (Dir.one.by 1)).label t n Q :=
  congrArg (t n · / _) (funext fun a => by simp [Products.Rough.shift, F.deg_add, F.deg_by, Products.Lat.Frame.dir]; congr 2 <;> abel)

theorem lift_le {ε x y u e t p β α g s : ℝ} (z : 0 < ε) (h : x = u / ε * y) (pos : 0 ≤ p * β + 3 * α / 8 + g) (score : s ≤ ε * (p * β + 3 * α / 8 + g)) (k : e + u * y + ε * (t - α / 8 - g) ≤ s⁺) :
    e + ε * (t + (p * β + α / 2 + g) + (x - 2 * p * β - α - 3 * g)) ≤ 0 := by
  linarith only [k.trans (sup_le score (mul_nonneg z.le pos)), show ε * x = u * y by rw [h]; field_simp]

abbrev product (S : Products.Generic.Site E) (M : Margins) (t τ : ι → Transport.Test H) (n : ι) (Q : (E.Y n).Cx H) : ℝ :=
  S.label (fun n => t n ∘ₗ Products.Rough.shift (F.one.deg n)) n Q - M.l * S.label t n Q + M.ε * S.label τ n Q

variable (rec c) in
structure Densities.Read (𝒟 : Densities F B.C) (𝒬 : Query E) (τ₁ t₂ τ₂ : (B.profiles y).Ψ → ι → Transport.Test H) : Prop where
  labels (S : Products.Generic.Site 𝒬.stage) {j n Q} {ψ : (B.profiles y).Ψ} : (B.C j).Carries ψ.1 → Transport.IsThick Q →
    S.label (τ₁ ψ) n Q = ∫ z, ψ.1 z * 𝒟.first S j n Q ((B.C j).q z) ∧ Term.product S 𝒬.M (t₂ ψ) (τ₂ ψ) n Q = ∫ z, ψ.1 z * 𝒟.product 𝒬.M S j n Q ((B.C j).q z)
  holds (S : Products.Generic.Site 𝒬.stage) (j n Q) : 𝒟.first S j n Q ∈ rec.solutions ((B.C j).q ∘ Fr) ∧ Continuous (𝒟.product 𝒬.M S j n Q)
  first (S : Products.Generic.Site 𝒬.stage) (j) : ∀ κ > 0, ∀ μ, ∀ ε > 0, ∀ᶠ n in F.𝒰, ∀ ⦃Q s⦄, Transport.IsThick Q → Products.Rough.IsTame (F.deg 1 n) κ (μ * 𝒬.stage.unit n) Q →
    (∀ a ∈ Set.Icc 1 𝒬.M.q, ∀ᶠ i in atTop, Tests.Mods.row Q (F.deg ((S.row 𝒬.M a).far i) n) ≤ s * S.unit n i) →
      ∀ σ, |(flow _).pos σ| ≤ y → |𝒟.first S j n Q σ| ≤ c * s + ε
  drift (S : Products.Generic.Site 𝒬.stage) (j) {t q : ℕ} {x : ℚ≥0} : t * q = 𝒬.M.q → d < q → x ≤ 1 → ∀ κ > 0, ∀ μ, ∀ ε > 0, ∀ᶠ n in F.𝒰, ∀ ⦃Q s⦄, Transport.IsThick Q →
    Products.Rough.IsTame (F.deg 1 n) κ (μ * 𝒬.stage.unit n) Q → (∀ a ≤ q, ∀ᶠ i in atTop, Tests.Mods.row Q (F.deg ((S.row 𝒬.M (t * a)).far i) n) ≤ s * S.unit n i) →
      ∀ σ, |(flow _).pos σ| ≤ y → |𝒟.first (S.add (Dir.one.by x)) j n Q σ - 𝒟.first S j n Q σ| ≤ x * (c * s + ε)
  double (p : 𝒬.Spot) (j) {x : ℚ≥0} : x ≤ 1 → 𝒬.M.η ≤ 1 → ∀ κ > 0, ∀ μ, ∀ᶠ n in F.𝒰, ∀ Q, p.Rounds κ μ n Q →
    letI f := 𝒟.double ((𝒬.site p.r p.g).add (Dir.one.by x)) j n Q - 𝒟.double (𝒬.site p.r p.g) j n Q; Continuous f ∧ ∀ σ, |(flow _).pos σ| ≤ y → |f σ| ≤ x * (c * p.m)
  product : ∃ D, ∀ (x : 𝒬.Spot) j, ∀ κ > 0, ∀ μ, ∀ᶠ n in F.𝒰, ∀ Q, x.Rounds κ μ n Q → ∀ σ, |(flow _).pos σ| ≤ y → |𝒟.product 𝒬.M (𝒬.site x.r x.g) j n Q σ| ≤ D * x.m

section
variable {L' Ω : Lin} [World L'] [GaussianFoundations.Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] [Products Ω] {R : Integers.Realisation (absolute 𝕃) L'} {k : SubField Ω} [Volume.Exact k] [Wild k]
  {σ : SitedFieldEmbedding (CoverField.closure 𝕃).Sq Ω} {hosts : ContainsCurveConstants R k σ} {w : Weight Λ}

theorem mean_mul {g : flow Λ → ℝ} (c : Continuous g) (a : ℝ) (N) : w.mean hosts (a * g ·) N = a * w.mean hosts g N := by
  have e := w.mean_affine hosts c c (a - 1) 0 N
  simpa only [sub_mul, one_mul, add_sub_cancel, add_zero] using e

theorem exists_profile {j β} {good : Set (flow Λ → ℝ)} (h : w.Absorbs Fr hosts rec y (B.C j) good β) {ψ : (B.profiles y).Ψ} (mem : ψ.1 ∈ good) {g} (sol : g ∈ rec.solutions ((B.C j).q ∘ Fr))
    (c0 : 0 < c) (le : ∀ σ, |(flow _).pos σ| ≤ y → |g σ| ≤ c) {ε} (pos : 0 < ε) (N) : ∃ χ ∈ good, ∫ z, χ z * g ((B.C j).q z) ≤ w.mean hosts (g ∘ (B.C j).q) N + c * (β N + ε) := by
  by_contra! no
  have k := h.le (g := c⁻¹ • g) (a := c⁻¹ * (w.mean hosts (g ∘ (B.C j).q) N + c * (β N + ε))) ((rec.solutions _).smul_mem _ sol)
    (fun z p => by simpa [abs_of_pos c0, inv_mul_le_one₀ c0] using le z p) ((inv_mul_le_one₀ c0).2 ((no _ mem).le.trans (le_of_abs_le (abs_profile ψ le))))
    (fun χ m => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (χ _), MeasureTheory.integral_const_mul]; grw [no χ m]) N
  rw [show w.mean hosts ((c⁻¹ • g) ∘ (B.C j).q) N = _ from mean_mul (g := g ∘ (B.C j).q) (sol.1.comp (map_continuous _)) c⁻¹ N, mul_add, inv_mul_cancel_left₀ c0.ne'] at k
  linarith only [k, pos]

theorem exists_profile_ge {j β} {good : Set (flow Λ → ℝ)} (h : w.Absorbs Fr hosts rec y (B.C j) good β) {ψ : (B.profiles y).Ψ} (mem : ψ.1 ∈ good) {g} (sol : g ∈ rec.solutions ((B.C j).q ∘ Fr))
    (c0 : 0 < c) (le : ∀ σ, |(flow _).pos σ| ≤ y → |g σ| ≤ c) {ε} (pos : 0 < ε) (N) : ∃ χ ∈ good, w.mean hosts (g ∘ (B.C j).q) N ≤ (∫ z, χ z * g ((B.C j).q z)) + c * (β N + ε) :=
  (exists_profile h mem ((rec.solutions _).smul_mem (-1) sol) c0 (by simpa using le) pos N).imp fun χ => .imp_right fun k => by
    rw [show w.mean hosts (((-1 : ℝ) • g) ∘ (B.C j).q) N = _ from mean_mul (g := g ∘ (B.C j).q) (sol.1.comp (map_continuous _)) (-1) N] at k
    simp only [neg_smul, one_smul, Pi.neg_apply, mul_neg, MeasureTheory.integral_neg] at k; linarith only [k]

end

end FormsAsCovers.Summit.Prime.Term
