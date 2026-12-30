import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TermStructure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.ShallowSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.SolutionBound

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

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F} {h : Ready E} {ν ν' : Mult ι}

theorem Piece.excess_le {Y : X.Over} {R : Type} [OpField R] [Consts Y.C R] [Serves Y.C R] {Ξ : Yoneda.Exchange Y.C R} {T : Yoneda.NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H}
    {Z : Products.GradedSubmodules M} {ω o h s} (V : Piece N Z ω o h s) {l : ℝ} (m : l / (d + 1) ∈ Set.Icc 0 4) (U U') : V.excess l U' ≤ V.excess l U + 5 * dist U U' := by
  have k (b) := abs_le.1 (abs_rk_img (V.row b) U U')
  unfold excess; linarith only [(k true).1, mul_le_mul_of_nonneg_left (k false).2 m.1, mul_le_mul_of_nonneg_right m.2 (dist_nonneg (x := U) (y := U'))]

theorem rows_le {S : Products.Generic.Site E} {M : Margins} {Z : ℕ → ℕ → E.Sub} {x s n Q} (r : S.Rounds (fun a : Finset.Iic M.q => tick .one M.q a) (Z ·) x n Q)
    (h : ∀ᶠ i in atTop, ∀ a ∈ Set.Icc 1 M.q, Products.xs ⊤ ((S.row M a).space (Z a) n i) ≤ s * S.unit n i) (a) (k : a ∈ Set.Icc 1 M.q) :
    ∀ᶠ i in atTop, Tests.Mods.row Q (F.deg ((S.row M a).far i) n) ≤ (s + 4 * x) * S.unit n i := by
  obtain ⟨b, rfl⟩ : ∃ b : Finset.Iic M.q, b.1 = a := ⟨⟨a, Finset.mem_Iic.2 k.2⟩, rfl⟩
  have e := r.row_le (k := b) (s := s)
  beta_reduce at e
  exact e (by filter_upwards [h] with i h using h b.1 k)

theorem Job.margin_nonneg (J : Job h ν ν') : 0 ≤ J.M.ζ * J.m :=
  (mul_pos (pos_of_mul_pos_left ((mul_pos Nat.ofNat_pos J.pos.2.1).trans J.small.1) (div_pos J.pos.1 (mul_pos two_pos J.pos.2.2.2)).le) J.pos.1).le

theorem third_le {e ζ m δ ε C K γ u y A k slack : ℝ} (m0 : 0 ≤ m) (ε0 : 0 < ε) (C0 : 0 ≤ C) (A0 : 0 ≤ A) (k0 : 0 < k) (big : C + 9 ≤ K) (ζ0 : 0 ≤ ζ) (small : 8 * ζ ≤ ε * m) (δε : δ ≤ ε)
    (growth : (γ - 2 * δ) * m ≤ e + 40 * ζ) (label : -δ ≤ γ + ε * (u + C * (γ + C * ε))) (tie : k * m * u + slack ≤ y + A * (K * (e + K * (ε * m))))
    (room : (A * K + k * C) * (K * (ε * m)) + k / ε * (40 * ζ + 3 * δ * m) ≤ slack) : 0 ≤ e + ε / (k + ε * (A * K + k * C)) * y := by
  have K0 : 0 ≤ K := by linarith
  have a : (γ + C * ε) * m ≤ e + K * (ε * m) := by linarith [mul_le_mul_of_nonneg_right δε m0, mul_le_mul_of_nonneg_right big (mul_nonneg ε0.le m0)]
  replace room := mul_le_mul_of_nonneg_left room ε0.le
  rw [mul_add, ← mul_assoc ε (k / ε), mul_div_cancel₀ _ ε0.ne'] at room
  rw [div_mul_eq_mul_div, add_div' _ _ _ (by positivity)]
  refine div_nonneg ?_ (by positivity)
  linear_combination room + mul_le_mul_of_nonneg_left tie ε0.le + mul_le_mul_of_nonneg_left growth k0.le + mul_le_mul_of_nonneg_left label (mul_nonneg k0.le m0) +
    mul_le_mul_of_nonneg_left a (show 0 ≤ k * ε * C by positivity)

variable {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {f : A.model.Lower X pull} {𝔽 : CoverField 𝕃} [IsCover 𝔽]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {z : Zone (Weil 𝕃) Γ} {rows shared : Set Site} {count : (rows ∪ shared).Countable}
  {apart : Disjoint rows shared} {inf : rows.Infinite} {J : Job h ν ν'} {κ : Type} [Fintype κ] {θ γ : ℝ} {D steps b : ℕ} {n : ι} {i : Op (Far.Const 𝕃) →ₒ (E.Y n).C} {home : ClosureSquareData i}
  {Φ : Floor H f home 𝔽}

namespace Job

variable (J) in
abbrev K : ℝ := cost J.ω (J.Δ.C * 2 ^ (F.r₁ + 5)) J.M.C

variable (J) in
abbrev ε (C k : ℝ) : ℝ := J.M.ε / (k + J.M.ε * (C * J.K + k * J.M.C))

namespace Data
variable (T : J.Data z count apart inf κ θ γ D steps b n Φ)

structure Rounds (dividingLine : T.V.StandardDividingLine T.degrees) (U : (home.tame z count apart).L.Sub Unit) (g : ℝ) (Q : (((h.stage.pow ν').pow ν).Y n).Cx H) : Prop where
  gain : -(J.M.C * J.M.ε) ≤ g ∧ (g - 2 * J.M.δ) * T.m' ≤ T.V.excess J.M.l U + 40 * J.ζ
  irr : (T.V.tuple T.V.poles).irr U + J.ζ ≤ J.K * (T.V.excess J.M.l U - J.ζ + J.K * (J.M.ε * T.m'))
  sizes : ∀ a ∈ Set.Icc 1 J.M.q, ∀ᶠ i in atTop, Tests.Mods.row Q (F.deg ((J.site.row J.M a).far i) n) ≤
    (J.M.C ^ 2 * (1 + J.M.ε) * J.m + 4 * (J.M.C * (g * J.m + J.M.C * J.M.ε * J.m))) * J.site.unit n i
  tame : ∃ κ > (0 : ℝ), ∃ μ : ℝ, κ⁻¹ ⊔ μ ≤ b ∧ Products.Rough.IsTame (F.deg 1 n) κ (μ * ((h.stage.pow ν').pow ν).unit n) Q
  model : ∃ (U' : _) (Z : ℕ → ℕ → ((h.stage.pow ν').pow ν).Sub), dist U U' ≤ 8 * J.ζ ∧
    Nonempty (T.twists.Pinned (V := h.all ν ν' n) (J.N n).1 dividingLine.line U' g fun i a => (Z (J.t * a) (2 ^ i) n).1 _) ∧
    (∀ᶠ i in atTop, ∀ a ≤ J.ω.q, |Products.xs ⊤ ((Z (J.t * a) (2 ^ i) n).1 (F.deg (J.site.far i) n + a • J.𝔥 n)) - Products.xs ⊤ ((J.site.row J.M (J.t * a)).space (Z (J.t * a)) n i)| ≤
      J.M.δ * J.m / 2 * J.site.unit n i) ∧
    J.site.Rounds (fun a : Finset.Iic J.M.q => tick .one J.M.q a) (Z ·) (J.M.C * (g * J.m + J.M.C * J.M.ε * J.m)) n Q

set_option maxHeartbeats 1600000 in
theorem nonempty_storey (closed fixed) {C r η α k slack : ℝ} {β φ} (t : (T.V.tuple T.V.poles).Test C) (some : T.V.StandardDividingLine T.degrees)
    (k0 : 0 < k) (big : J.K ≤ C ∧ J.K * (J.M.ε * T.m') ≤ C * J.ε C k)
    (top : (J.level + 1) * (J.M.ε * T.m') ≤ C * J.ε C k) (fine : J.ζ ≤ α * J.ε C k)
    (room : (C * J.K + k * J.M.C) * (J.K * (J.M.ε * T.m')) + k / J.M.ε * (40 * J.ζ + 3 * J.M.δ * T.m') ≤ slack)
    (a : κ → Op (home.tame z count apart).L) (letters : ∀ j, a j ∈ T.V.letters T.V.poles ∧ Lies (rows ∪ shared) (a j))
    (robust : ∀ j ≤ D, ∀ {c : (home.ground z count apart).Cell tripleUltrafilter}, c.Within r → IsDeterminedOnCellForOperators t c a ⌈θ / γ⌉₊ η (α / 192) (1 / (j + 1)))
    (nonneg : ∀ c : (home.ground z count apart).Cell tripleUltrafilter, 0 ≤ β c.slow)
    (tie : ∀ {c : (home.ground z count apart).Cell tripleUltrafilter}, c.Within r → c.IsPower → ∀ Y, ∃ dividingLine, ∀ g Q, letI U := (T.fair.over closed fixed J.slope).frame.j Y
      (T.V.tuple T.V.poles).IsSub U → T.Rounds dividingLine U g Q → ∃ τ ∈ J.𝒯,
        k * T.m' * ((J.v τ - J.site.label τ n Q) / J.m) + slack ≤ t.val c U + β c.slow + C * (J.K * (T.V.excess J.M.l U + J.K * (J.M.ε * T.m'))))
    (lift : ∀ {I : Type} [Countable I] {𝒰 : Ultrafilter I} {π} (e : 𝒰.map π = tripleUltrafilter) (c : (home.ground z count apart).Cell 𝒰), (c.along π e).Within r → (c.along π e).IsPower →
      ∃ (c' : (home.ground z count apart).Cell 𝒰) (P : _), c.Embeds c' ∧ (T.V.tuple T.V.poles).IsLift c' e P ∧
        (T.fair.over closed fixed J.slope).frame.tilt (c'.along π e) (Ground.Cell.limit P) + J.ε C k * (t.t (c'.along π e) ⊥ P + β c.slow + φ c.slow) ≤ 0) :
    Nonempty (TupleDeficitBounds κ (T.fair.over closed fixed J.slope) t r η θ γ (J.ε C k) α β φ) := by
  obtain ⟨j, le, R, decided, good⟩ := T.storey closed fixed a letters
  obtain ⟨⟨m0, ζ0, -, total⟩, one, δ, -⟩ := And.intro J.pos J.margins
  have ε0 := δ.1.trans_le δ.2
  have large : J.M.C + 9 ≤ J.K := by rw [K, cost, add_assoc]; exact le_add_of_nonneg_left (by positivity)
  have C0 : 0 ≤ C := by linarith only [large, big.1, one]
  refine ⟨R, J.c, J.ζ, _, ⟨ζ0, fine⟩, Nat.one_div_pos_of_nat, a, _, decided, robust j le, (T.fair.excess_eq ..).trans_le (T.top.trans top), fun Y sub shallow => ?_, nonneg, fun {c} within power Y sub shallow => ?_, lift⟩ <;>
    rw [T.fair.excess_eq]
  · obtain ⟨x, y⟩ := (good some Y sub shallow).1
    exact ⟨(neg_le_neg big.2).trans x, y.trans (mul_le_mul big.1 (add_le_add le_rfl big.2) (neg_le_iff_add_nonneg.1 x) C0)⟩
  obtain ⟨dividingLine, tie⟩ := tie within power Y
  obtain ⟨⟨-, irr⟩, U', g, Z, near, ⟨low, sizes, same, w, label, Q, rounds, close, tame⟩, ⟨G⟩⟩ := good dividingLine Y sub shallow
  have growth := (G.growth.trans_eq (T.V.excess_eq (U := U') (r := G.r) fun b => G.rank (J.ω.edge_injective b)).symm).trans
    ((T.V.excess_le J.slope _ U').trans (add_le_add le_rfl (show _ ≤ 40 * J.ζ from (mul_le_mul_of_nonneg_left near (by norm_num)).trans_eq (by ring))))
  obtain ⟨τ, mem, tie⟩ := tie g Q sub ⟨⟨low, growth⟩, irr, rows_le (S := J.site) (M := J.M) rounds (sizes J.margin_nonneg), tame, U', Z, near, ⟨G⟩, same, rounds⟩
  refine third_le (T.mem.1.trans' (by positivity)) ε0 (zero_le_one.trans one) C0 k0 large ζ0.le (J.small.2.1.trans (mul_le_mul_of_nonneg_left T.mem.1 ε0.le)) δ.2 growth
    (le_of_mul_le_mul_right ?_ m0) tie room
  linear_combination label τ mem + mul_le_mul_of_nonneg_left (abs_le.1 (close τ mem)).2 ε0.le - J.M.ε * div_mul_cancel₀ (J.v τ - J.site.label τ n Q) m0.ne'

end FormsAsCovers.Summit.Prime.Term.Job.Data
