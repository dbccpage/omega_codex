import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Decision.TermHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.LongerOrder
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.SinglePole

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Inner.Folding

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Ground.Cell (limit)
open Robustness.Compare (Wish Facts)
open Robustness.Covers (Cvx)
open Robustness.Compare (cube)

variable {B : Ground} {P P₀ I κ F : Type} [Limit.Divisors P] [Limit.Divisors P₀] [Fintype κ] [DecidableEq κ] {d d₀ N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕏₀ : Model P₀ d₀}
  {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
  {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {a Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (𝕏.E n)}

local notation "𝐡" => Tests.Space.polar

theorem hall_mono {𝕋 : Summit.Near.EvenSiteBaseChange 𝕏.self} {Γ : Robustness.Values.Bed H 𝕋} {u ω ω'} (k : Robustness.Values.Hall Γ.R a u ω) (le : ω ≤ ω') : Robustness.Values.Hall Γ.R a u ω' := by
  refine ⟨fun s m u => by grw [← le]; exact k.1 s m u, k.2.mono fun _ k _ _ _ p Ξ _ _ _ q r s => ?_⟩
  exact (k p Ξ q r s).imp fun _ => .imp_right (·.trans (add_le_add le_rfl le))

set_option maxHeartbeats 1600000 in
variable (d) in
theorem exists_compared (N₁ N₂ o G J : ℕ) : ∀ᶠ T : ℕ in atTop, ∀ᶠ o₀ : ℕ in atTop, ∃ (L : ℕ) (D : ℝ),
    ∀ C ≥ 1, ∀ α > 0, ∃ α' > 0, ∃ ε₀ > 0, ∀ η > 0, ∀ (N : ℕ) [NeZero N], ∀ᶠ tol in 𝓝[>] 0,
    ∀ (ι : Type) [Finite ι], ∀ᶠ count : ℕ in atTop, ∀ {B : Ground} {P ν : Type} [Limit.Divisors P] {W W' M M' j β : ℕ} {𝕏 : Model P d} {H} {A : B.Tame tripleUltrafilter} {h} {f : 𝕏.self.C →ₒ B.E}
    [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {b : ν → Bundle N W H A h f} {terms 𝓨 𝓩 V Q 𝓞 𝓕 w q Z K Good ω} {ε : ℝ} {g : ν → Deg H}
    (tail : ∀ l, (b l).Tail (T + o₀) W') (O : ν → ∀ c, CellChoice f c) (read : ∀ l c, ((tail l).S.weak (O l c)).FiniteModuleReading M') (ρ : ν → ∀ 𝕋, Rays.Rank (X := 𝕏) H 𝕋),
    Setting b terms 𝓨 𝓩 V Q 𝓞 𝓕 w q Z K β D → (L ≤ M ∧ L ≤ W ∧ N ≤ W) ∧ (J ≤ M' ∧ J ≤ W' ∧ N ≤ W') ∧ j ≤ J ∧ ε ∈ Set.Icc 0 ε₀ ∧ (∀ B, 0 < ω B) →
    Rays.Likens ι (Robustness.Degrees.coords d N₁ N₂) 𝓕 w q Z K (fun m => β * (m + 1)) J j o T (2 * T) ε C η α' ω Good → (∀ l, Rays.IsLow (b l).Θ.𝔹.h (g l) G ∧ Cvx ((b l).Θ.𝔹.h - w)) →
    (∀ l ∈ terms, ∀ c, (O l c).IsUsual ∧ Nonempty (((b l).S.weak (O l c)).FiniteModuleReading M) ∧ Good (b l).Θ.𝔹.h ((b l).Θ.D.h · - (b l).Θ.𝔹.h) (g l) _ (ρ l (O l c).𝕋) ∧
      Robustness.Ranks.IsRank (hyperfilter ℕ) (L := fun i => Robustness.Values.stage ((O l c).𝕋 i) ((b l).Θ.D.ample i) (Rays.bare 𝕏.self H)) J (ρ l (O l c).𝕋)) → ∀ k r,
    ∃ Z ∈ 𝓩, ∃ x ≥ (0 : ℝ), ∃ a : ν → Fin count → Op A.L, (∀ l i, a l i ∈ (V l).ops ∧ Lies B.sites (a l i)) ∧ (∀ l ∈ terms, ∀ i, (b l).F.IsFraction (b l).p {0, x • Z} (a l i)) ∧
      ∀ some : Finset ν, ↑some ⊆ terms → Decide A V (fun l c X Y => -ρ l (O l c).𝕋 ((read l c).mod ((tail l).S.sub (O l c) Y) ((tail l).S.sub (O l c) X))) a tol α k some r := by
  obtain ⟨𝒳, top, far, boxes, longer⟩ := Robustness.Degrees.exists_longer d N₁ N₂ J
  obtain ⟨K₀, box⟩ := (boxes 0 le_rfl).exists
  have two := Robustness.Degrees.two_le_stretch d
  obtain ⟨σ, eσ⟩ : ∃ σ, (2 * Robustness.Degrees.stretch d)⁻¹ = σ := ⟨_, rfl⟩
  have σ0 : 0 < σ := eσ ▸ by positivity
  have σ1 : σ ≤ 1 := eσ ▸ inv_le_one_of_one_le₀ (by linarith only [two])
  obtain ⟨L₁, L0, fine⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (2 * d * (J + 4) : ℝ)).eventually_le_const σ0)).exists
  obtain ⟨T₀, decided, T2⟩ := ((Uniform.exists_decided d K₀ two).and (eventually_ge_atTop 2)).exists
  refine (eventually_ge_atTop (T₀ + o)).mono fun T late => ?_
  obtain ⟨C₀, C0, agreed⟩ := exists_agreed d J (FormsAsCovers.Summit.Prime.Rays.lag d + 1) T (T + G + 4) J ⌈far⌉₊ L0 (G := 2 * T) (by positivity) le_rfl
  obtain ⟨n, agreed, long⟩ := (agreed.and (eventually_ge_atTop (T + G + T₀))).exists
  filter_upwards [decided n, eventually_ge_atTop 1] with o₀ ⟨L, decided⟩ one
  obtain ⟨E, E₁, E₂, E₃, E₄⟩ := (((eventually_ge_atTop ((n + 1 : ℕ) + 1 + o₀ : ℝ)).and ((eventually_ge_atTop (T₀ + T + G + o₀ : ℝ)).and
    ((eventually_ge_atTop (d + 6 + T + G + o₀ : ℝ)).and (eventually_ge_atTop ((2 * J + 1) * (2 * T) + o₀ : ℝ)))))).exists
  refine ⟨L + o₀, E, fun C C1 α α0 => ?_⟩
  obtain ⟨μ, μ0, decided⟩ := decided C C1
  have tiny (c : ℝ) {x : ℝ} (z : 0 < x) := (((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))).eventually_le_const z
  have part : 0 < α * μ / 18 := by positivity
  obtain ⟨ε₀, slight, e0, e1⟩ := ((tiny (8 * J * (d + 1) * μ) part).and (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨_, part, ε₀, e0, fun η η0 N _ => ?_⟩
  obtain ⟨δ, decided, δ₁, δ₂, δ0 : 0 < δ⟩ := ((decided _ (half_pos η0)).and ((tiny (C₀ * N) (half_pos η0)).and ((tiny (C₀ * N) part).and self_mem_nhdsWithin))).exists
  refine (decided N).mono fun tol decided ι _ => (decided 𝒳 ι).mono fun count decided => ?_
  rintro B P ν _ W W' M M' j β 𝕏 H A h f _ _ b terms 𝓨 𝓩 V Q 𝓞 𝓕 w q Z K Good ω ε g tail O read ρ S ⟨rows, rows', short, small, ω0⟩ likens offsets each k r
  obtain ⟨⟨big, cq, less, β0⟩, P₀, F, _, d₀, 𝕏₀, pull, low, 𝒮, 𝓒, _, ψ, base, value, inside⟩ := And.intro S.nef S.ground
  have cw : Cvx w := (less.add cq).congr; have ch l : Cvx (b l).Θ.𝔹.h := Weak.isConvex_of_ample (b l).Θ.ample.1; have cH : Cvx (𝐡 H) := H.2
  have am {γ : ℝ} (z : 0 < γ) : Weak.ample H (γ • 𝐡 H) := (Transport.IsAmple.polar (A := 𝕏.self.all.rich H)).smul z
  have first l : Cvx (T • (b l).Θ.𝔹.h + g l - o • w - T₀ • (b l).Θ.𝔹.h) := (((offsets l).1.1.1.add ((offsets l).2.smul o.cast_nonneg)).add ((ch l).smul (sub_nonneg.2 (Nat.cast_le.2 late)))).congr
  have last l : Cvx ((T + G) • (b l).Θ.𝔹.h - (T • (b l).Θ.𝔹.h + g l - o • w)) := ((offsets l).1.1.2.add (cw.smul o.cast_nonneg)).congr
  have cv l : Cvx (T • (b l).Θ.𝔹.h + g l - o • w) := ((first l).add ((ch l).smul T₀.cast_nonneg)).congr
  have thin := S.thin
  obtain ⟨most, bound⟩ : ∃ most : ℝ, 2 * (k * ⌊μ / 3 * r⌋₊ : ℕ) + 1 = most := ⟨_, rfl⟩
  have m0 : 0 < most := bound ▸ by positivity
  obtain ⟨θ₀, t0, narrow⟩ := thin.exists_tiny S.consts r (𝓞 := 𝓞) E₁ (fun l i e k => (S.hull l i e k).2) (div_pos δ0 m0)
  obtain ⟨γ₁, wide, g1 : 0 < γ₁⟩ := (S.above.and self_mem_nhdsWithin).exists
  obtain ⟨γ₀, above, solutionsNearlyGenerate₂, g0 : 0 < γ₀⟩ := (S.above.and ((tiny (4 + o) (mul_pos t0 g1)).and self_mem_nhdsWithin)).exists
  replace above l i := (above l i).1.2
  refine Exists.imp (fun Z => And.imp_left fun k : Z ∈ {Z ∈ 𝓩 | ∀ l ∈ terms, Z ∈ 𝓨 l} => k.1) ?_
  have fewer {R : Inner 𝕏.self H A} {G V θ ε} (l : terms) (k : ∃ L, R.IsThin h f G (𝓨 l) V θ ε L) : ∃ L, R.IsThin h f G {Z ∈ 𝓩 | ∀ l ∈ terms, Z ∈ 𝓨 l} V θ ε L :=
    k.imp fun _ k => ⟨k.1, fun Z i => k.2 Z (i.2 l l.2), k.3.mono fun _ k Z i => k Z (i.2 l l.2)⟩
  refine decided b Q (Ours := fun l c x => x = O l c) (y := 0) (M := M) cv ⟨by omega, by omega, rows.2.2, α0.le⟩ box le_rfl ⟨big, cq, less, am g0⟩ S.consts S.splits (base · ·.1) value S.tuple
    (thin.imp fun _ => .imp_right fun k ε z => (k ε z).imp fun _ => .imp_right fun k l => fewer l <| k l l.2 (G := T₀ • (w + γ₀ • 𝐡 H)) (((b l).S.termFromRow o₀).beyond (cv l)).cv
      (((cw.add (cH.smul g0.le)).smul T₀.cast_nonneg).congr)
      (((cv l).add ((ch l).smul o₀.cast_nonneg)).congr (by dsimp only; module))
      ((((last l).add ((above l l.2).smul T₀.cast_nonneg)).add ((ch l).smul (sub_nonneg.2 E₂))).congr (by dsimp only; module)))
    (fun l i => ⟨⟨(above l i).congr, first l, ((last l).add ((ch l).smul (sub_nonneg.2 (Nat.cast_le.2 long)))).congr⟩, fun c => ⟨_, (each l i c).1, (each l i c).2.1, rfl⟩⟩) fun Λ => ?_
  obtain ⟨γ, ⟨i, ray, τ, rank, zigzag, alike⟩, lower, tinier, γ0, γ1⟩ := (Eventually.and likens (S.above.and ((tiny Λ g0).and (Ioc_mem_nhdsGT g0)))).exists
  obtain ⟨Y, mem, t, t1, eq, common⟩ := S.bases i
  have cone l k := (S.hull l k _ (common l k).2).1.1
  have cY := (base Y mem).1; have cZ : Cvx (Z i) := eq ▸ cY.1.smul t1.le; have ap : Weak.ample H (w + γ • 𝐡 H) := add_comm _ w ▸ (Weak.ample H).add (am γ0) cw
  obtain ⟨V0, firm⟩ := thin.exists_uniform_modulus_along_ray S.consts r cY ap ⟨γ, γ0, le_add_of_nonneg_left S.pos⟩
  generalize thin.choose = U at V0 firm
  obtain ⟨θ, firm, alike⟩ := ((firm (2 * β * t + 1) (by simp; positivity) _ (div_pos (ω0 (most * U)) m0)).and
    ((tendsto_pos (φ := (· ^ 3)) (by fun_prop) (by simp) fun _ _ => by positivity).eventually (alike (most * U) S.sites.1 S.sites.2))).exists
  refine ⟨γ • 𝐡 H, ⟨smul_nonneg γ0.le big.2, am γ0, (cH.smul (sub_nonneg.2 tinier)).congr⟩, Y, ⟨mem, (common · · |>.1)⟩,
    2 * β * t + 1, (Robustness.Degrees.frequently_whole d).mono fun D whole => alike.frequently.mono ?_⟩
  rintro θ' ⟨y, y0, 𝓛, fractions, R, alike⟩
  obtain ⟨free, alike⟩ := alike D
  refine ⟨y * t, by positivity, 𝓛, by rwa [mul_smul, eq], ?_⟩
  intro I κ _ _ _ 𝒰 c s e own few within size flaws serves
  obtain ⟨term, on, outlet, cover, plain, X, X', lo, hi, le⟩ := s
  obtain rfl : term = fun l => b (e l) := funext (own · |>.2.1)
  let s : Summands N W H A h f κ c := ⟨(b <| e ·), on, outlet, cover, plain, X, X', lo, hi, le⟩
  let Γ : Robustness.Degrees.Plot ι 𝕏 H := ⟨w, q, γ • 𝐡 H, R, D, 𝓛, Q.site ⁻¹' B.sites, 𝓕⟩
  replace few : Fintype.card (κ ⊕ κ) ≤ most := by rw [← bound, Fintype.card_sum]; norm_cast; omega
  replace within l : (s.cell l).Within r := Ground.Cell.Within.along within (on l)
  have scale : ∀ᶠ m : ℕ in hyperfilter ℕ, (β * (m + 1) : ℕ) * t ∈ Set.Ioc (D * (y * t)) ((2 * β * t + 1) * m) := Nat.hyperfilter_le_atTop <| by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (D * y), tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with m p q
    have β1 : (1 : ℝ) ≤ β := mod_cast β0
    push_cast; exact ⟨by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right (by nlinarith only [p, q, β1]) t1, by nlinarith only [q, show 0 ≤ β * t by positivity]⟩
  have supply : ∀ᶠ m : ℕ in hyperfilter ℕ, ∃ x : (κ ⊕ κ → Set (Deg H)) × 𝕏.F, x.2 ∈ Robustness.Link.monomials 𝕏 ↑((D : ℝ)⁻¹ • ((β * (m + 1) : ℕ) : ℝ) • Z i) ∧
      (s.summandsFromRow o₀).Purges (cv <| e ·) m n δ x.1 ∧ ((s.summandsFromRow o₀).beyond (cv <| e ·)).Supplies m x.1 (Γ.order 𝒳 (ray m) ((β * (m + 1)) • K i) x.2) (σ • w + (2 : ℝ)⁻¹ • γ₀ • 𝐡 H)
        ((4 : ℝ) • γ₀ • 𝐡 H + 0) C (η / 2) θ' := by
    filter_upwards [serves, scale, eventually_all.2 fun l => (S.kills i).2 _ (own l).1 (s.cell l)] with m serves scale kills
    obtain ⟨𝒯, pure, y, unit, all⟩ := serves _ scale R (one_pos.trans_le free.large)
    rw [mul_smul, eq] at unit all; rw [eσ, zero_smul] at all
    exact ⟨(𝒯, y), unit, pure, all _ ((free.smul (by positivity)).grid _ rfl) ⟨rfl, rfl⟩ inside fun l _ (e : _ = _) => e ▸ kills l⟩
  obtain ⟨x, supply⟩ := supply.choice
  have step l := above _ (own l).1
  have main := agreed (o₀ := o₀) s (cv <| e ·) (𝓞 := (𝓞 <| e ·)) (p := w + γ • 𝐡 H) (o := (4 : ℝ) • γ₀ • 𝐡 H) (v := (4 * γ₀ + o * γ) • 𝐡 H) (a := σ • w + (2 : ℝ)⁻¹ • γ₀ • 𝐡 H)
    (E := fun m => ((β * (m + 1) : ℕ) : ℝ) • Z i) (b := 0) (top := fun m => top • (Γ.order 𝒳 (ray m) 0 0).k) (O := fun m => Γ.order 𝒳 (ray m) ((β * (m + 1)) • K i) (x m).2) (𝒮 := (x · |>.1))
    (F := fun m => (Γ.order (Robustness.Degrees.coords d N₁ N₂) (ray m) 0 0).first) (τ := τ s.O.𝕋) (ε := ε) (C := C) (ζ := η / 2) (θ' := θ') (V := U) (ω := ω (most * U) / most) (θ := θ ^ 3)
    (α := α * μ / 18) (ρ := δ / most) (r := r) (x := fun l => ρ (e l) (O (e l) (s.cell l)).𝕋 ((read (e l) (s.cell l)).mod ((tail (e l)).S.sub _ (X' l)) ((tail (e l)).S.sub _ (X l))))
    ⟨⟨one, by omega⟩, div_pos δ0 m0, by grw [few, mul_div_cancel₀ _ m0.ne'], (div_pos (ω0 _) m0).le, small.1⟩ ⟨small.2.trans e1, zero_le_one.trans C1, by positivity⟩ size flaws
  replace main := main (fun l => ⟨⟨fun a k => (S.hull _ (own l).1 a k).1.2, within l, narrow _ (own l).1 _ ⟨cH.smul (by positivity), smul_nonneg (by positivity) big.2⟩ ((((wide _ (own l).1).1.2.add cw).smul t0.le).add
      (cH.smul (x := θ₀ * γ₁ - (4 * γ₀ + o * γ)) (by grw [γ1]; linarith only [solutionsNearlyGenerate₂]))).congr⟩, fun m => ⟨zero_mem _, fun y z => smul_smul y _ (Z i) ▸ cone _ (own l).1 _ (by positivity)⟩,
    ⟨show Cvx ((b (e l)).Θ.𝔹.h - _) from (lower _ (own l).1).1.2.congr, show Cvx (_ - 2 • (b (e l)).Θ.𝔹.h) from ((first (e l)).add ((ch (e l)).smul (sub_nonneg.2 (Nat.cast_le.2 T2)))).congr,
      show Cvx (_ • (b (e l)).Θ.𝔹.h - _) from ((last (e l)).add (((step l).add cw).smul zero_le_four)).congr⟩, ?meets⟩) (fun ζ z => ?alike) (rank _)
    ⟨ap, (cH.smul g0.le).smul zero_le_four, cH.smul (by positivity), smul_nonneg (by positivity) big.2⟩ (fun m => ⟨add_right_comm .., cZ.smul (by positivity), .zero⟩) (fun x k => ?early)
    (.of_forall fun m W ε fin clear => ?clear) ?supply
  · rw [sum_neg_distrib, sum_neg_distrib, ← sub_le_iff_le_add', neg_sub_neg]
    exact ((abs_sub_le_iff.1 main).1.trans (by grw [small.2]; linarith only [slight, δ₂]))
  case alike =>
    refine fun V m k => Rays.HasComparableRanks.mono (alike whole s.O.𝕋 (supply.mono fun _ => And.left)) short (η := ζ) (by linarith only [z, δ₁]) V m (k.mono fun _ => .imp_right (.imp fun _ k x i => ?_))
    exact ⟨(k x i).1.trans (by grw [few]), hall_mono (k x i).2 (by have := ω0 (most * U); grw [few, mul_div_cancel₀ _ m0.ne'])⟩
  case early =>
    have lo : (1 : ℝ) ≤ x := mod_cast k.1
    have hi : (x : ℝ) ≤ J := mod_cast k.2
    have good {a : Deg H} (x y : ℝ) (p : 0 ≤ x) (q : 0 < y) (e : y • 𝐡 H + x • w = a) : Weak.ample H a := e ▸ (Weak.ample H).add (am q) (cw.smul p)
    obtain ⟨z, ez⟩ : ∃ z : ℝ, d * (L₁ : ℝ)⁻¹ = z := ⟨_, rfl⟩
    have z0 : 0 ≤ z := ez ▸ by positivity
    replace fine : 2 * z * (x + 4) ≤ σ := by grw [hi, ← fine, ← ez]; exact le_of_eq (by ring)
    exact ⟨good (x - σ) (x * γ + 7 / 2 * γ₀) (by linarith only [lo, σ1]) (by positivity) (by module), good (σ - z * (x - σ)) (γ₀ / 2 - z * (x * γ + 7 / 2 * γ₀))
      (by nlinarith only [fine, z0, σ0, lo]) (by grw [γ1]; nlinarith only [g0, show z * (x + 7 / 2) < 1 / 2 by nlinarith only [fine, σ1, z0, lo]]) (by rw [← ez]; module)⟩
  case clear =>
    have cE := cZ.smul (β * (m + 1)).cast_nonneg; have more := sub_nonneg.2 (Nat.le_ceil far); have cp := cw.add (cH.smul γ0.le)
    exact longer Γ (ray m) _ _ ⟨rfl, free.large⟩ ⟨cq, less, cH.smul γ0.le, cE⟩ fin fun j a e ⟨c, x, i, k, p, q⟩ u v =>
      clear j a e ⟨c, x, ⟨i.1, i.2.trans (Nat.le_ceil _)⟩, k, p, (q.add (cp.smul more)).congr (by simp only [Γ]; module)⟩ u ((v.add ((cp.add cE).smul more)).congr (by dsimp only; module))
  case supply =>
    filter_upwards [supply, scale, Nat.hyperfilter_le_atTop (eventually_all.2 fun l => firm _ (own l).1 (common _ (own l).1).1 (J := d + 2) (((b (e l)).S.termFromRow o₀).beyond (cv (e l))).cv ((cH.smul g0.le).smul zero_le_four)
      (by norm_cast; omega) (((cv (e l)).add ((ch (e l)).smul o₀.cast_nonneg)).congr (by dsimp only; module)) (((((last (e l)).add (((step l).add cw).smul zero_le_four)).add
        ((lower _ (own l).1).1.2.smul (d + 2).cast_nonneg)).add ((ch (e l)).smul (sub_nonneg.2 E₃))).congr (by dsimp only; module)))] with m supply scale firm
    exact ⟨supply.2.1, supply.2.2, fun y k l => firm l _ (s.outlet l) (within l) _ ⟨by positivity, scale.2⟩ (y + 1 + d) ⟨by linarith only [k.1, d.cast_nonneg (α := ℝ)], by linarith only [k.2]⟩
      (by rw [mul_smul, eq]; exact add_right_comm ..) (by simp only [Pi.zero_apply]; module)⟩
  case meets =>
    suffices all : ∀ x, x = O (e l) (s.cell l) → (b (e l)).Meets x (X l) (X' l) (𝓞 (e l)) J (Rays.lag d + 1) J o₀ T (2 * T) ε (τ x.𝕋) (fun m => w + γ • 𝐡 H + ((β * (m + 1) : ℕ) : ℝ) • Z i)
      ((4 : ℝ) • γ₀ • 𝐡 H + (T • (b (e l)).Θ.𝔹.h + g (e l) - o • w)) ((4 * γ₀ + o * γ) • 𝐡 H)
      (ρ (e l) (O (e l) (s.cell l)).𝕋 ((read (e l) (s.cell l)).mod ((tail (e l)).S.sub _ (X' l)) ((tail (e l)).S.sub _ (X l)))) from all (s.outlet l) (own l).2.2
    rintro _ rfl
    obtain ⟨-, -, good, rank⟩ := each _ (own l).1 (s.cell l)
    obtain ⟨depth, a, a', zigzag, twists⟩ := zigzag (𝓞 := 𝓞 (e l)) good (lower _ (own l).1) fun x z => ⟨cone _ (own l).1 x z, fun m => (S.hull _ (own l).1 _ (S.poles _ (own l).1 m)).1.1 x z⟩
    simp only [add_sub_cancel] at zigzag; simp only [add_right_comm w (γ • 𝐡 H)]
    obtain ⟨Ψ, Ψ0, under, slope⟩ := S.slope _ (own l).1
    obtain ⟨v, v0, slope⟩ := slope i
    refine ⟨W', M', _, (tail (e l)).cv, (tail (e l)).rows, read (e l) (s.cell l), _, _, _, a, a', ⟨(tail _).eq.trans (by dsimp only; module), rfl, rows'⟩, rank,
      AreThin.isSturdy (C := (2 * J + 1) * (2 * T)) (p := (b (e l)).Θ.𝔹.h) (𝓩 := 𝓨 (e l)) (thin.imp fun _ => .imp_right fun k ε z => (k ε z).imp fun _ => .imp_right fun k _ => 
        k _ (own l).1 (G := ((2 * J + 1) * (2 * T) : ℝ) • (b (e l)).Θ.𝔹.h) ((b (e l)).S.termFromRow o₀).cv ((ch _).smul (by positivity))
        (((ch (e l)).smul o₀.cast_nonneg).congr (by dsimp only; module)) (((ch (e l)).smul (sub_nonneg.2 E₄)).congr (by dsimp only; module))) _ _ (ch _)
        (fun Z k => let ⟨_, _, c, _, z, e⟩ := (S.hull _ (own l).1 Z k).2; e ▸ c.smul z.le) (fun Z k => under Z (by simpa using k 1 zero_le_one)) ⟨by positivity, v0, Ψ0⟩ le_rfl
        (Nat.hyperfilter_le_atTop ((eventually_gt_atTop 0).mono slope)), zigzag, ((S.kills depth).2 _ (own l).1 (s.cell l)).mono fun m kills =>
      ⟨⟨S.poles _ (own l).1 m, (twists m).1⟩, by convert (twists m).2 using 1; module, nsmul_nonneg (S.kills depth).1 _, kills⟩⟩

end FormsAsCovers.Summit.Prime.Inner.Folding
