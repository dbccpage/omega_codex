import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.SmallEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.NormBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.ProfileTests

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Transport RamanujanBound NumberField Robustness.Link
open Grand.Limit (Divisors IsConvex majorant)
open Fibres (polars sharp)
open Products.Rough (shift)
open Robustness.ExactTestTheory (eventually_sloped)

variable {P P₀ : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {A H : (convex P).Convex}

local instance instNonempty_gaussianModel_1 : Nonempty P := Divisors.nonempty P

structure Line (N k : ℕ) (z W : Deg H) (t : Generic.Test (X.self.all.axes H)) (Ω : Set P) (𝓦 : Set (P → ℝ)) (n : ℕ → ℕ) (h : ℕ → Deg H) (K ε a l₀ l₁ : ℝ) where
  {H' : (convex (P × ℝ)).Convex}
  w : Walls X H' W
  (points p : ℕ → Deg H')
  τ : ℕ → Test H'
  linePolarisation (i) : StrongRankDescent.SmallSlopeLinePolarisation (h i) (p i) N ε
  width (i) : width (linePolarisation i).L (slopes (points i)) = (3 * N : ℝ)⁻¹
  large : ∃ δ > (0 : ℝ), ∀ i, δ • H'.1 ≤ (p i).1
  covers : ∀ x ∈ Ω, W.1 x ≤ w.B.1 x
  rig ⦃e g : ℕ → Deg H⦄ : (∀ i, (IsConvex (e i).1 ∧ 0 ≤ (e i).1) ∧ Dom (X.self.all.rich H) (K • (h i + e i)) (g i)) → letI q i := p i + w.up (e i); letI σ i := τ i ∘ₗ shift (w.up (g i))
    Rig N k z t w n points (h + e) g q σ l₀ l₁ ∧ Deep X.line atTop (H := fun _ => H') σ (fun i => {(n i • w.K).1}) q a ∧ ∀ ⦃u : Deg H⦄, u.1 ∈ 𝓦 → (∀ᶠ i in atTop, IsConvex ((h i + e i).1 - a • u.1)) →
      (∀ᶠ i in atTop, AreSmall X.line.self {(w.up u).1} ((N : ℝ)⁻¹ • q i)) ∧ Deep X.line atTop (H := fun _ => H') σ (fun i => {(w.up u).1, (n i • w.K).1}) q ε

variable {m M : ℕ} [Grand.HasField m] [IsPrincipalIdealRing (𝓞 (Grand.Fld m))] [NeZero M] [NeZero m] {pr : P → Graph.Pair m} {F : Tests.Global.Lattices m M → ℝ} {σ : ℝ} {B : P → ℝ}
  {ξ : Tests.Poly P} {π : P → P₀} {V z : P₀ → ℝ} {Q : ℕ → P₀ → ℝ} {𝒞 : Cone P}

variable (X X₀ pr F σ π V z Q 𝒞) in
structure Factor where
  hom : X₀.Hom X (· ∘ π)
  ζ : Summit.Exact.Class P₀
  r : ℝ
  Z : P₀ × ℝ → ℝ
  pos : 0 < r
  nef : IsConvex Z ∧ IsConvex (-V) ∧ IsConvex z
  nonneg : 0 ≤ z
  polytope (j) : IsConvex (Q j)
  bounds : Bounds X₀.line (fun H => r⁻¹ • lineTest d₀ ζ V r H) Q Z fun i => strict (V - (i : ℝ) • z) r
  vars : ∀ᶠ H in polars _, ∀ j, ∀ u ∈ ((ζ.pull Prod.fst).poly (Summit.Exact.point (V ∘ Prod.fst) (r * ·.2 : P₀ × ℝ → ℝ)) j).vars, u ∈ Deg H
  units : Tests.Flat.IsUnits fun p => (pr p).chain
  ext : Fibres.Extends pr (V ∘ π) (ζ.pull π) F σ
  fading : Generic.HasNarrowDenominators X (z ∘ π) (sharp pr)
  finite : (sharp pr).Nonempty ∧ ∀ p ∈ sharp pr, z (π p) = 0
  base : (fun p => Z (π p, 0)) ∈ 𝒞.1 ∧ -V ∘ π ∈ 𝒞.1 ∧ z ∘ π ∈ 𝒞.1

theorem convex_strict (c : IsConvex (-V)) (r) : IsConvex (-strict V r) :=
  ((convex_fst c).add (Divisors.sup_mem (convex_snd r) IsConvex.zero)).congr fun _ => by simp [strict]; ring

theorem twisted_shift (n ξ) (a b : Deg H) (t) : twisted n ξ a t ∘ₗ shift b = twisted n ξ (a + b) t := LinearMap.ext fun F => congrArg (t <| Fibres.derive H n ξ ·) (shift_shift a b F)

def HasWalls (𝒞 : Cone P) (B : P → ℝ) (good : ∀ H : (convex P).Convex, Deg H → Prop) : Prop := ∀ K, -K ∈ 𝒞.1 → ∀ c ≥ (0 : ℝ),
  ∃ D, (∀ u ∈ ({B ⊓ c • K⁺, c • K⁺, B} : Set _), (convex P).Dominates D u) ∧ ∀ A ∈ 𝒞.1, ∀ᶠ H in polars P, ∀ ⦃Z : Deg H⦄ ⦃c : ℝ⦄, IsConvex (c • (A + D) - Z.1) → good H Z

theorem exists_above {f₀ f₁ f₂ f₃ D : P → ℝ} (h₀ : IsConvex f₀) (h₁ : IsConvex f₁) (h₂ : IsConvex f₂) (h₃ : IsConvex f₃) (a b c e : ℝ)
    (eq : ∀ p, D p = a * f₀ p + b * f₁ p + c * f₂ p + e * f₃ p) : ∃ t : ℝ, IsConvex (t • (f₀ + f₁ + f₂ + f₃) - D) :=
  (((eventually_ge_atTop a).and (eventually_ge_atTop b)).and ((eventually_ge_atTop c).and (eventually_ge_atTop e))).exists.imp fun _ l =>
    (((h₀.const_mul (sub_nonneg.2 l.1.1)).add (h₁.const_mul (sub_nonneg.2 l.1.2))).add ((h₂.const_mul (sub_nonneg.2 l.2.1)).add (h₃.const_mul (sub_nonneg.2 l.2.2)))).congr
      fun _ => by dsimp; rw [eq]; ring

set_option maxHeartbeats 4000000 in
theorem Factor.exists_line (T : Factor X X₀ pr F σ π V z Q 𝒞) (Φ : Generic.PullbackFormula B pr F σ) (inside : ∃ c : ℝ, ∀ p ∈ sharp pr, B p ≤ c * (V (π p))⁺)
    (vars : ∀ u ∈ ξ.vars, u ∈ Deg A) {N} (wide : Generic.reach d ≤ N ∧ Generic.reach (d + 1) ≤ N) (k) {K b : ℝ} (K0 : 0 ≤ K) (b0 : 0 < b) {good : ∀ H, Deg H → Prop}
    (late : HasWalls 𝒞 B good) : ∃ a > 0, ∀ᶠ j in atTop, ∃ R, IsConvex (P := P₀) R ∧ ∃ l₁ : ℝ → ℝ, ∀ U ⦃ξ' A'⦄, Stretches ξ A ξ' A' →
      ∀ᶠ H in polars P, X.IsBig H.1 → (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ ⦃y W h₀ : Deg H⦄ ⦃t L⦄, IsFinite X.self L Φ ξ' y W t → y.1 = z ∘ π → IsAmple (X.self.all.rich H) h₀ →
      (∃ δ > (0 : ℝ), δ • H.1 ≤ h₀.1) → IsConvex (h₀.1 - b • Q j ∘ π) → IsConvex (h₀.1 - (2 : ℝ) • A'.1) → ∀ ρ > (0 : ℝ), IsConvex (h₀.1 - ρ • R ∘ π) →
      ∀ L₀ > 0, IsRound X.self y W t h₀ L₀ → ∀ ε ∈ Set.Ioc 0 1, ∃ D : Deg H, (IsConvex D.1 ∧ good H D) ∧
      ∀ ⦃n : ℕ → ℕ⦄ ⦃h : ℕ → Deg H⦄, (∀ i, i < n i) → (∀ i, h₀.1 ≤ (h i).1 ∧ IsConvex ((h i).1 - h₀.1 - (n i : ℝ) • D.1)) →
        ∃ Λ : Line N k y W t (sharp pr) ((· ∘ π) '' {u | u ∈ Deg U ∧ IsConvex u ∧ 0 ≤ u}) n h K ε a (L₀ * cost d K) (l₁ ρ), ∀ u ∈ ({Λ.w.B, Λ.w.K₀, W} : Set _), (convex P).Dominates D u.1 := by
  have N0 := (Generic.reach_pos d).trans_le wide.1; have r0 := T.pos
  obtain ⟨c, c1, inside⟩ : ∃ c ≥ (1 : ℝ), ∀ p ∈ sharp pr, B p ≤ c * (V (π p))⁺ := inside.elim fun c l => ⟨c ⊔ 1, le_sup_right, fun p m => (l p m).trans (by gcongr; exact le_sup_left)⟩
  have c0 := one_pos.trans_le c1
  have lifted : ∀ u ∈ (ξ.rename (· ∘ (Prod.fst : P × ℝ → P))).vars, u ∈ Deg ⟨_, convex_fst A.2⟩ := fun _ m =>
    let ⟨u, m, e⟩ := MvPolynomial.mem_vars_rename _ _ m; e ▸ (vars u m).imp fun _ => .imp convex_fst convex_fst
  obtain ⟨⟨s, s0, C, C0, pushed⟩, C', C'0, linear⟩ := And.intro (exists_bound_of_tail X.line X₀.line (Tests.Cox.const (d + 1) 0) lifted (2 * K + (2 * (d + 1) + 3 + k : ℕ)))
    (exists_linear X.line X₀.line (Tests.Cox.const (d + 1) 0) lifted (2 * K + (2 * (d + 1) + 3 + k : ℕ)))
  obtain ⟨⟨a, a0, bounds⟩, S, more, most⟩ := And.intro (T.bounds (b / 4) (by positivity)) ((eventually_ge_atTop N).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop s)).exists
  refine ⟨C * a + 4 * (a + S), by positivity, bounds.mono fun j bounds => ?_⟩
  let G (i : ℕ) := strict (V - (i : ℝ) • z) T.r
  have roofs (i) := isConvex_roof_and_dominates (G := G i) (convex_strict ((T.nef.2.1.add (T.nef.2.2.const_mul i.cast_nonneg)).congr fun _ => by dsimp; ring) _)
  have low (i : ℕ) : -(fun p => G i (π p, 0)) ∈ 𝒞.1 := 𝒞.congr (add_mem T.base.2.1 (𝒞.smul (c := i) T.base.2.2)) (by ext; simp [G, strict]; ring)
  choose D dom late using fun i => late _ (low i) c c0.le
  have cD (i) := convex_of_dominates (dom i _ (.inl rfl))
  have polar (U : (convex P₀).Convex) := Fibres.exists_big_polar X₀.line (bounds.and (T.vars.and (((eventually_deg T.nef.1).and
    (eventually_deg (convex_fst (convex_mid T.nef.1)))).and (((eventually_deg (convex_fst (T.polytope j))).and (eventually_deg (convex_fst U.2))).and ((eventually_deg convex_ends).and
      (eventually_countable_forall.2 fun i => eventually_deg (roofs i).1))))))
  obtain ⟨H₀, big₀, bounds, terms, mZ, ⟨mQ, -⟩, mends, mG⟩ := polar 0
  obtain ⟨nearly, bounds⟩ := bounds big₀
  choose! l l0 bounds using bounds
  have c₀ : IsConvex H₀.1 := H₀.2
  refine ⟨_, (convex_mid c₀).const_mul zero_le_four, (C' * l ·), fun U ξ' A' like => ?_⟩
  obtain ⟨H₁, big₁, edge, terms₁, mZ₁, ⟨mQ₁, mU⟩, mends₁, mG₁⟩ := polar U
  clear polar
  have alike : Stretches (ξ.rename (· ∘ (Prod.fst : P × ℝ → P))) ⟨_, convex_fst A.2⟩ (ξ'.rename (· ∘ Prod.fst)) ⟨_, convex_fst A'.2⟩ :=
    like.imp fun _ => .imp_right (.imp (fun e => by rw [e, MvPolynomial.rename_rename, MvPolynomial.rename_rename]; rfl) (congrArg (· ∘ Prod.fst)))
  replace pushed := @pushed _ _ alike; replace linear := @linear _ _ alike; replace vars := like.vars vars; replace lifted := alike.vars lifted
  clear alike like; rename' ξ => ξ₀, A => A₀, ξ' => ξ, A' => A
  filter_upwards [eventually_above X ((eventually_slope X Φ T.units (ξ := ξ) T.ext (T.hom.isPull.convex T.nef.2.1) r0.le).and
    ((eventually_deg (T.hom.line.isPull.convex H₀.2)).and (eventually_deg (T.hom.line.isPull.convex H₁.2)))),
    eventually_wide X Φ T.units (ξ := ξ) (MvPolynomial.mem_supported.2 fun u m => div_of_deg ⟨u, vars u m⟩), eventually_deg (𝒞.nef T.base.1),
    eventually_deg (T.hom.isPull.convex (convex_mid c₀)),
    eventually_countable_forall.2 fun i => (eventually_deg (cD i)).and (eventually_deg (𝒞.nef (𝒞.convexMajorant_mem (low i)))),
    eventually_countable_forall.2 fun i => late i _ (add_mem (add_mem T.base.1 (𝒞.convexMajorant_mem (low i))) T.base.2.2)]
    with H above kept dZ dH dD fine big ⟨γ, γ0, major⟩ y W h₀ t L finite ey am ⟨δ, δ0, lower⟩ poly extra ρ ρ0 long L₀ L0 round
  obtain ⟨H', ⟨slope, dom₀, dom₁⟩, above⟩ := above big
  have pull {u} (m : u ∈ Deg H₀) : u ∘ Prod.map π id ∈ Deg H' := (T.hom.line.isPull.deg dom₀ ⟨u, m⟩).2
  have same {Y : X.line.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (x : ℝ) (E : (Y.all.axes H').Mod R) : (x • T.r⁻¹ • lineTest d₀ T.ζ V T.r H₀)
      (E.obj.chi ∘ T.hom.line.isPull.deg dom₀) = (x • T.r⁻¹ • lineTest d (T.ζ.pull π) (V ∘ π) T.r H') E.obj.chi :=
    congrArg (fun y => x * (T.r⁻¹ * y)) ((hilbertTest_pull T.hom.line dom₀ terms E).trans (by simp only [lineTest, Summit.Exact.Class.pull_pull]; rfl))
  obtain ⟨R, (R0 : 0 < R), far, top⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop δ⁻¹).and (am.eventually ((convex P).polar H)))).exists
  obtain ⟨κ, κ0, roomy, less⟩ : ∃ κ > (0 : ℝ), (IsConvex fun x => h₀.1 x - 2 * κ * H.1 x - 2 * ρ * H₀.1 (π x, 0)) ∧ κ • H.1 ≤ h₀.1 := ⟨R⁻¹ / 4, by positivity,
    (((IsConvex.const_mul (u := R • h₀.1 - H.1) top.2 (inv_pos.2 R0).le).add long).const_mul (c := 2⁻¹) (by simp)).congr fun _ => by dsimp; field_simp; ring,
    (smul_le_smul_of_nonneg_right ((div_le_self (by positivity) (by simp)).trans (inv_le_of_inv_le₀ δ0 far)) big.nonneg).trans lower⟩
  have room : IsConvex fun x => h₀.1 x - 2 * κ * H.1 x := (roomy.add ((T.hom.isPull.convex (convex_mid c₀)).const_mul (c := 2 * ρ) (by positivity))).congr fun _ => sub_add_cancel ..
  specialize l0 ρ ρ0; specialize bounds ρ ρ0; have := cost_twist_constant_pos d K
  obtain ⟨R₁, (_ : 0 < R₁), -, (whole : IsConvex (R₁ • H'.1 - H₁.1 ∘ Prod.map π id))⟩ := ((eventually_gt_atTop 0).and ((IsAmple.polar (A := X.line.self.all.rich H')).eventually ⟨_, dom₁⟩)).exists
  obtain ⟨_, -, edge⟩ := (edge big₁).2 (κ / R₁) (by positivity)
  rintro ε ⟨ε0, ε1⟩
  obtain ⟨u, u0, -, first⟩ := ((eventually_gt_atTop 0).and (eventually_sloped T.nef.1)).exists
  obtain ⟨i, bounds⟩ := ((bounds (ε / 6 / u) (by positivity) (ε / C) (by positivity)).and (edge (ε / 6 / u) (by positivity) (ε / C) (by positivity))).exists
  obtain ⟨v, v0, ⟨-, second⟩, ⟨-, third⟩, -, fourth⟩ := ((eventually_gt_atTop 0).and ((eventually_sloped (roofs i).1).and ((eventually_sloped H'.2).and (eventually_sloped c₀)))).exists
  obtain ⟨E, (E0 : (0 : ℝ) < E), broad, thin, bounds, edge⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop 0).and ((eventually_ge_atTop ((κ + ρ) * v / (ε / 6))).and
    ((eventually_ge_atTop (S * c / (ε / 6 / v))).and ((tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_id.atTop_div_const c0)).eventually
      ((bounds.1 (ε / 6 / v) (by positivity)).and (bounds.2 (ε / 6 / v) (by positivity)))))))).exists
  rw [div_le_iff₀ (by positivity)] at broad thin
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, Ω = (ε / 6 / u) • T.Z + (ε / 6 / v) • convexMajorant (G i) := ⟨_, rfl⟩
  have cZ := T.nef.1.const_mul (c := ε / 6 / u) (by positivity)
  have cΩ : IsConvex Ω := eΩ ▸ cZ.add ((roofs i).1.const_mul (by positivity))
  have mΩ : Ω ∈ Deg H₀ := eΩ ▸ add_mem (Submodule.smul_mem _ _ mZ.1) (Submodule.smul_mem _ _ (mG i))
  have mid : (fun p => Ω (π p, 0)) ∈ Deg H ∧ (fun p => Ω (π p, 0)) ∈ 𝒞.1 := by
    rw [eΩ]; exact ⟨add_mem (Submodule.smul_mem _ (ε / 6 / u) dZ) (Submodule.smul_mem _ (ε / 6 / v) (dD i).2),
      add_mem (𝒞.smul (c := ε / 6 / u) T.base.1) (𝒞.smul (c := ε / 6 / v) (𝒞.convexMajorant_mem (low i)))⟩
  refine ⟨(2 : ℝ) • ((E : ℝ) • (⟨_, mid.1⟩ + ⟨_, dZ⟩) + (y + (S : ℝ) • ⟨_, (dD i).1⟩)),
    ⟨(((𝒞.nef (add_mem mid.2 T.base.1)).const_mul E0.le).add (finite.unit.1.add ((cD i).const_mul S.cast_nonneg))).const_mul zero_le_two,
      fine i (exists_above (𝒞.nef T.base.1) (𝒞.nef (𝒞.convexMajorant_mem (low i))) (𝒞.nef T.base.2.2)
      (cD i) (2 * E * (ε / 6 / u + 1)) (2 * E * (ε / 6 / v)) 2 (2 * S) fun _ => by dsimp; rw [eΩ, ey]; dsimp [convexMajorant]; ring).choose_spec⟩, fun n h late each => ?_⟩
  have one (m) : (1 : ℝ) ≤ n m := Nat.one_le_cast.2 (late m).pos
  have n0 (m) := one_pos.trans_le (one m)
  have mix (m) {x : P → ℝ} (cv : IsConvex x) (a b e f : ℝ) (p : 0 ≤ a := by positivity) (q : 0 ≤ b := by positivity) (r : 0 ≤ e := by positivity) (s : 0 ≤ f := by positivity) :=
    (((each m).2.add cv).add (((𝒞.nef mid.2).const_mul p).add ((𝒞.nef T.base.1).const_mul q))).add ((finite.unit.1.const_mul r).add ((cD i).const_mul s))
  have longer (m) : IsConvex fun x => (h m).1 x - h₀.1 x := have := n0 m; (mix m .zero (2 * E * n m) (2 * E * n m) (2 * n m) (2 * S * n m)).congr fun _ => by dsimp; ring
  have half (m) : IsConvex fun x => 2⁻¹ * (h m).1 x - κ * H.1 x - ρ * H₀.1 (π x, 0) - E * n m * (Ω (π x, 0) + T.Z (π x, 0)) :=
    have := n0 m; ((mix m roomy 0 0 (2 * n m) (2 * S * n m)).const_mul (c := 2⁻¹) (by simp)).congr fun _ => by dsimp; ring
  have nef (m) : IsConvex (h m).1 := ((longer m).add am.nef).congr fun _ => sub_add_cancel ..
  have gentle (m) : Robustness.ExactTestTheory.IsSloped (κ • H'.1 + (ρ • H₀.1 ∘ Prod.map π id + (E * n m : ℝ) • Ω ∘ Prod.map π id)) (ε / 2 * (E * n m)) := have := n0 m; ⟨by positivity, fun x => calc
    _ = |κ * (H'.1 x - H'.1 (x.1, 0)) + (ρ * (H₀.1 (π x.1, x.2) - H₀.1 (π x.1, 0)) +
        E * n m * (ε / 6 / u * (T.Z (π x.1, x.2) - T.Z (π x.1, 0)) + ε / 6 / v * (convexMajorant (G i) (π x.1, x.2) - convexMajorant (G i) (π x.1, 0))))| :=
      congrArg _ (by rw [eΩ]; dsimp [Prod.map]; ring)
    _ ≤ κ * (v * |x.2|) + (ρ * (v * |x.2|) + E * n m * (ε / 6 / u * (u * |x.2|) + ε / 6 / v * (v * |x.2|))) := by
      have times {c a b : ℝ} (pos : 0 < c) (l : |a| ≤ b) : |c * a| ≤ c * b := by grw [abs_mul, l, abs_of_pos pos]
      exact (abs_add_le ..).trans (add_le_add (times κ0 (third x)) ((abs_add_le ..).trans (add_le_add (times ρ0 (fourth (π x.1, x.2))) (times (by positivity) ((abs_add_le ..).trans
        (add_le_add (times (by positivity) (first (π x.1, x.2))) (times (by positivity) (second (π x.1, x.2)))))))))
    _ ≤ _ := by
      rw [← add_assoc, ← add_mul, ← mul_assoc, ← mul_one ((κ + ρ) * v)]; grw [broad, one m]; exact le_of_eq (by field_simp; ring)⟩
  replace broad := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := κ) ρ0.le) v0.le).trans broad
  choose p linePolarisation length ep using fun m => above.exists_linePolarisation (N := N) (Λ := E * n m) (h := h m) (ε := ε) N0 κ0
    ⟨add_mem (Submodule.smul_mem _ ρ dom₀) (Submodule.smul_mem _ (E * n m : ℝ) (pull mΩ)), add_mem (Submodule.smul_mem _ ρ dH) (Submodule.smul_mem _ (E * n m : ℝ) mid.1)⟩
    (Divisors.add_mem (Divisors.smul_mem ρ0.le (T.hom.line.isPull.convex c₀)) (Divisors.smul_mem (by positivity) (T.hom.line.isPull.convex cΩ)))
    ((((half m).add ((nef m).const_mul (c := 2⁻¹) (by simp))).add ((𝒞.nef T.base.1).const_mul (c := E * n m) (by positivity))).congr fun _ => by dsimp; ring) (gentle m)
    (by have := n0 m; positivity) (by push_cast; nlinarith only [mul_pos E0 (n0 m), ε1]) (by push_cast; linarith only)
  simp only [Nat.cast_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Prod.map, id] at ep
  have wall : (convex _).Dominates (c • convexMajorant (G i) ∘ Prod.map π id) (c • (G i)⁺ ∘ Prod.map π id) :=
    dominates_of (D := convexMajorant (G i) ∘ Prod.map π id) ((roofs i).2.imp T.hom.line.isPull.convex T.hom.line.isPull.convex) c0.le (IsConvex.zero.congr fun _ => (sub_self _).symm)
  obtain ⟨w, eK, eB, walls⟩ : ∃ w : Walls X H' W, w.K.1 = c • (G i)⁺ ∘ Prod.map π id ∧ w.B.1 = B ⊓ c • (fun p => G i (π p, 0))⁺ ∧ ∀ u ∈ ({w.B, w.K₀, W} : Set _), (convex P).Dominates (D i) u.1 :=
    ⟨⟨above, ⟨_, mem_of_dominates wall (Submodule.smul_mem _ c (pull (mG i)))⟩, ⟨_, mem_of_dominates (dom i _ (.inr (.inl rfl))) (dD i).1⟩,
      ⟨_, mem_of_dominates (dom i _ (.inl rfl)) (dD i).1⟩, rfl, congrArg (· ⊓ _) finite.supportCondition.symm⟩, rfl, rfl, fun _ m =>
        dom i _ (m.imp (congrArg _) (.imp (congrArg _) fun e => (congrArg _ e).trans finite.supportCondition))⟩
  have large (m) : κ • H'.1 ≤ (p m).1 := fun x => by
    have := neg_le_of_abs_le ((gentle m).2 x); have pos := mul_nonneg (mul_pos E0 (n0 m)).le (abs_nonneg x.2)
    dsimp [Prod.map] at this ⊢
    linarith only [ep m x, this, show κ * H.1 x.1 ≤ _ from less.trans (each m).1 x.1, mul_le_mul_of_nonneg_left (le_of_abs_le (third x)) κ0.le, mul_le_mul_of_nonneg_left ε1 pos, pos,
      mul_le_mul_of_nonneg_right (mul_le_mul broad (one m) zero_le_one (by positivity)) (abs_nonneg x.2)]
  obtain ⟨points, ept⟩ : ∃ a : ℕ → Deg H', ∀ m x, (a m).1 x = (E * n m : ℕ) * max x.2 0 := ⟨fun m => ((E * n m : ℕ) : ℝ) • ⟨_, above.point⟩, fun _ _ => rfl⟩
  obtain ⟨q, eq⟩ : ∃ q : ℕ → Deg H₀, ∀ m x, (q m).1 x = b / 4 * Q j x.1 + ρ * H₀.1 x + E * n m * (T.Z (x.1, 0) + |x.2| + Ω x) :=
    ⟨fun m => (b / 4) • ⟨_, mQ⟩ + ρ • (convex _).polar H₀ + (E * n m : ℝ) • (⟨_, mZ.2⟩ + ⟨_, mends⟩ + ⟨_, mΩ⟩), fun _ _ => rfl⟩
  have ample (m) : IsAmple (X₀.line.self.all.rich H₀) (q m) := ample_above ρ0 ((((convex_fst (T.polytope j)).const_mul (div_pos b0 four_pos).le).add
    ((((convex_fst (convex_mid T.nef.1)).add convex_ends).add cΩ).const_mul (mul_pos E0 (n0 m)).le)).congr fun _ => by rw [eq]; dsimp; ring)
  have thick (m) : (E * n m : ℝ) * (E / c)⁻¹ = n m * c := by field_simp
  obtain ⟨deep, norm, -⟩ := bounds (N := fun m => E * n m) (q := q) (fun m => (one_le_mul_of_one_le_of_one_le (one m) c1).trans (thick m).ge)
    ((tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (late · |>.le) tendsto_id)).const_mul_atTop E0) (ample · |>.nef) fun m => IsConvex.zero.congr fun _ => by rw [eq, eΩ]; exact (sub_self _).symm
  obtain ⟨q₁, eq₁⟩ : ∃ q : ℕ → Deg H₁, ∀ m x, (q m).1 x = b / 4 * Q j x.1 + κ / R₁ * H₁.1 x + E * n m * (T.Z (x.1, 0) + |x.2| + Ω x) :=
    ⟨fun m => (b / 4) • ⟨_, mQ₁⟩ + (κ / R₁) • (convex _).polar H₁ + (E * n m : ℝ) • (⟨_, mZ₁.2⟩ + ⟨_, mends₁⟩ +
      ⟨Ω, eΩ ▸ add_mem (Submodule.smul_mem _ _ mZ₁.1) (Submodule.smul_mem _ _ (mG₁ i))⟩), fun _ _ => rfl⟩
  have ample₁ (m) : IsAmple (X₀.line.self.all.rich H₁) (q₁ m) := ample_above (δ := κ / R₁) (by positivity) ((((convex_fst (T.polytope j)).const_mul (div_pos b0 four_pos).le).add
    ((((convex_fst (convex_mid T.nef.1)).add convex_ends).add cΩ).const_mul (mul_pos E0 (n0 m)).le)).congr fun _ => by rw [eq₁]; dsimp; ring)
  obtain ⟨-, -, edge⟩ := edge (N := fun m => E * n m) (q := q₁) (fun m => (one_le_mul_of_one_le_of_one_le (one m) c1).trans (thick m).ge)
    ((tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (late · |>.le) tendsto_id)).const_mul_atTop E0) (ample₁ · |>.nef) fun m => IsConvex.zero.congr fun _ => by rw [eq₁, eΩ]; exact (sub_self _).symm
  have killer (m) : ((E * n m : ℝ) • (E / c)⁻¹ • (G i)⁺) ∘ Prod.map π id = (n m • w.K).1 := by rw [smul_smul, thick, ← Nat.cast_smul_eq_nsmul ℝ, Submodule.coe_smul, eK, mul_smul]; rfl
  clear bounds first second third gentle
  refine ⟨⟨w, points, p, fun m => turned d ξ 0 ((E * n m : ℝ) • T.r⁻¹ • lineTest d (T.ζ.pull π) (V ∘ π) T.r H'), linePolarisation, fun m => width_eq (length m) (ept m), ⟨κ, κ0, large⟩,
    fun x m => by rw [eB, finite.supportCondition]; exact le_min le_rfl ((inside x m).trans_eq (by simp [G, strict, T.finite.2 x m])), fun e g hyp => ?_⟩, fun u m =>
      one_smul ℝ u.1 ▸ dominates_of (walls u m) zero_le_one (((((𝒞.nef (add_mem mid.2 T.base.1)).const_mul E0.le).add finite.unit.1).const_mul zero_le_two).add
        ((cD i).const_mul (c := 2 * S - 1) (by linarith only [show (1 : ℝ) ≤ S from mod_cast N0.trans_le more])) |>.congr fun _ => by dsimp; ring)⟩
  simp only [twisted_shift, zero_add]
  have sum (m) (x) : (p m + w.up (e m)).1 x = (p m).1 x + (e m).1 x.1 := rfl
  have key (m) {x : P → ℝ} (cv : IsConvex x) := convex_fst ((half m).add (((hyp m).1.1.add cv).const_mul (c := 2⁻¹) (by simp)))
  have fits (m) {J} (pos : 0 < J) (le : J ≤ S) : w.Fits J y (n m) (points m) (h m + e m) (p m + w.up (e m)) :=
    have := n0 m; have gap : (0 : ℝ) ≤ S - J := sub_nonneg.2 (mod_cast le)
    w.fits pos κ0 (Nat.cast_nonneg _) ⟨finite.supportCondition ▸ Φ.eff.2, eK ▸ smul_nonneg c0.le fun _ => posPart_nonneg (G i) _⟩ finite.unit walls (eK ▸ wall) (ept m)
      ⟨add_nonneg ((smul_nonneg κ0.le big.nonneg).trans (less.trans (each m).1)) (hyp m).1.2, add_nonneg ((smul_nonneg κ0.le above.big.nonneg).trans (large m)) fun x => (hyp m).1.2 x.1⟩
      ((mix m (room.add (hyp m).1.1) (2 * E * n m) (2 * E * n m) (2 * (n m - 1)) (2 * (S - J) * n m) (r := by linarith only [one m])).congr fun _ => by dsimp; ring)
      ((((key m .zero).add (T.hom.line.isPull.convex (c₀.const_mul ρ0.le))).add (T.hom.line.isPull.convex (((((convex_fst (convex_mid T.nef.1)).add cZ).const_mul E0.le).add ((roofs i).1.const_mul (c := E * (ε / 6 / v) - J * c)
        (by linarith only [thin, mul_nonneg gap c0.le]))).const_mul this.le))).congr fun _ => by rw [sum, ep, eΩ]; dsimp [Prod.map]; push_cast; ring)
  have beyond (m) {u : P → ℝ} (cv : IsConvex fun x => (h m).1 x + (e m).1 x - 4 * u x) : IsConvex fun x => (p m + w.up (e m)).1 x - ((q m).1 (π x.1, x.2) + u x.1) :=
    ((key m (((((longer m).add poly).add cv).add (hyp m).1.1).const_mul (c := 2⁻¹) (by simp))).add (IsConvex.const_mul H'.2 κ0.le)).congr fun _ => by
      rw [sum, ep, eq]; dsimp [Prod.map]; ring
  have each (m) {x : ℝ} {o} (l : Dom (X.line.self.all.rich H') (x • (p m + w.up (e m))) o) : IsConvex ((p m + w.up (e m)).1 - (q m).1 ∘ Prod.map π id) ∧
      IsConvex ((p m + w.up (e m)).1 - A.1 ∘ Prod.fst) ∧ Dom (X.line.self.all.rich H') ((2 * K + x) • (p m + w.up (e m))) (w.up (g m) + o) :=
    have twice : IsConvex fun x => 2 * (p m + w.up (e m)).1 x - ((h m).1 x.1 + (e m).1 x.1) := (fits m N0 more).above.1
    ⟨(beyond m (u := 0) (by simpa using (nef m).add (hyp m).1.1)).congr fun _ => congrArg _ (add_zero _),
      ((twice.add (convex_fst (((longer m).add extra).add (hyp m).1.1))).const_mul (c := 2⁻¹) (by simp)).congr fun _ => by dsimp; ring, by
        have := dominates_of (E := (2 * K) • (p m + w.up (e m)).1) (D := K • (h m + e m).1 ∘ Prod.fst) (u := (g m).1 ∘ Prod.fst) ⟨convex_fst (hyp m).2.1, convex_fst (hyp m).2.2⟩
          zero_le_one ((twice.const_mul K0).congr fun _ => by dsimp; ring)
        rw [one_smul] at this; rw [add_smul]; exact Dom.add ⟨this.1, this.2⟩ l⟩
  have lo (m) := ample_of (X := X) (fits m N0 more).low; have hi (m) := ample_of (X := X.line) (fits m N0 more).high
  have twist (m) := add_zero (w.up (g m)) ▸ each m (x := (2 * (d + 1) + 3 + k : ℕ)) (.zero (PointedCone.smul_mem _ (Nat.cast_nonneg _) (hi m).nef))
  have small (m) : AreSmall X.line.self {(n m • w.K).1} (s⁻¹ • (p m + w.up (e m))) :=
    forall_eq.2 (((fits m (N0.trans_le more) le_rfl).high.kill _ (.inr rfl)).imp_right fun k => ⟨_, rfl, Dom.of_le (hi m).nef ⟨k.1, k.2⟩ (inv_anti₀ s0 most)⟩)
  have rim {q D₀ D a} (deep : Deep X₀.line atTop (H := fun _ => H₁) (fun m => (E * n m : ℝ) • T.r⁻¹ • lineTest d₀ T.ζ V T.r H₁) D₀ q a) (a0) :=
    pushed T.hom.line dom₁ (p := fun m => p m + w.up (e m)) (g := (w.up <| g ·)) (D := D) (t := fun m => (E * n m : ℝ) • T.r⁻¹ • lineTest d (T.ζ.pull π) (V ∘ π) T.r H') deep a0 above.big
      fun m _ M => congrArg (fun y => E * n m * (T.r⁻¹ * y)) ((hilbertTest_pull T.hom.line dom₁ terms₁ M).trans (by simp only [lineTest, Summit.Exact.Class.pull_pull]; rfl))
  replace pushed {q D₀ D a} (deep : Deep X₀.line atTop (H := fun _ => H₀) (fun m => (E * n m : ℝ) • T.r⁻¹ • lineTest d₀ T.ζ V T.r H₀) D₀ q a) (a0) :=
    pushed T.hom.line dom₀ (p := fun m => p m + w.up (e m)) (g := (w.up <| g ·)) (D := D) (t := fun m => (E * n m : ℝ) • T.r⁻¹ • lineTest d (T.ζ.pull π) (V ∘ π) T.r H') deep a0 above.big
      fun _ _ E => same _ E
  refine ⟨⟨wide, ⟨by positivity, by positivity⟩, (fits · N0 more), fun m => finite.natural _ (lo m), fun {m _ _ _ _ M} has => ?_, fun {m _ _ _ _ _ _} => kept finite _ (lo m) (.inr (.inr rfl)),
    fun m => ?_, ?_, fun {m R _ _ _ M} has => ?_⟩, deep_le (pushed deep a0.le (fun m => ⟨ample m, hi m⟩) (.of_forall twist)
      (.of_forall fun m => ⟨Set.forall_mem_singleton.2 (killer m), small m⟩)) (le_add_of_nonneg_right (by positivity)), fun u ⟨v, ⟨mv, cv, v0⟩, ev⟩ under => ?_⟩
  · exact (round _ (lo m) (((longer m).add (hyp m).1.1).congr fun _ => by dsimp; ring) _ _ (has_twist (lo m) has _)).trans
      ((mul_le_mul_of_nonneg_left (size_tw (lo m).nef (hyp m).2 M) L0.le).trans (mul_assoc ..).ge)
  · rw [twisted_shift]
    exact ((nearly.smul _).push T.hom.line dom₀ (same _)).twisted _ (fun u i => Fibres.deg_le (mem_deg (convex_fst A.2) (p m + w.up (e m)).2 (each m (x := 1) (.of_abs (hi m).nef abs_one.le)).2.1) (lifted u i)) _
  · simp only [twisted_shift]
    exact linear T.hom.line dom₀ norm l0.le (fun _ _ _ _ _ => same _) (ample · |>.nef) (fun m => each m (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← neg_smul]; exact .of_abs (hi m).nef (by rw [abs_neg, Nat.abs_cast]))) fun m =>
        forall_eq.2 ⟨smul_nonneg (by positivity) (smul_nonneg (by dsimp; positivity) (posPart_nonneg _)), killer m⟩
  swap
  · have cu : IsConvex u.1 := ev ▸ T.hom.isPull.convex cv
    have narrow {m} (l : IsConvex ((h m + e m).1 - (C * a + 4 * (a + S)) • u.1)) {x : ℝ} (pos : 0 < x) (le : x ≤ S) : AreSmall X.line.self {(w.up u).1} (x⁻¹ • (p m + w.up (e m))) :=
      forall_eq.2 ⟨fun x => (v0 _).trans (congrFun ev x.1).le, _, rfl, (Dom.refl (convex_fst cu)).mono (((IsConvex.add (fits m N0 more).above.1 (convex_fst (l.add
        (cu.const_mul (c := C * a + 4 * (a + S) - 2 * x) (by linarith only [mul_pos C0 a0, a0, le, pos]))))).const_mul (c := (2 * x)⁻¹) (by positivity)).congr fun t => by
          change (2 * x)⁻¹ * (2 * (p m + w.up (e m)).1 t - ((h m).1 t.1 + (e m).1 t.1) + _) = x⁻¹ * (p m + w.up (e m)).1 t - u.1 t.1; rw [sum]; dsimp; field_simp; ring)⟩
    replace mv : v ∘ Prod.fst ∈ Deg H₁ := Fibres.deg_le (H := ⟨_, convex_fst U.2⟩) mU (mv.imp fun _ => .imp convex_fst convex_fst)
    replace edge := edge (W := ⟨_, mv⟩) (u := a • ⟨_, mv⟩) (convex_fst cv) (v0 ·.1) (IsConvex.zero.congr fun _ => (sub_self _).symm)
    refine ⟨under.mono fun _ l => narrow l (mod_cast N0) (mod_cast more), deep_le (rim (D := fun i => {(w.up u).1, (n i • w.K).1}) edge (div_pos ε0 C0).le
      (fun m => ⟨(ample₁ m).add ((convex_fst cv).const_mul a0.le), hi m⟩) (under.mono fun m l => ⟨?_, (twist m).2⟩) (under.mono fun m l => ⟨?_, ?_⟩)) (mul_div_cancel₀ _ C0.ne').le⟩
    · exact (((key m (((((longer m).add poly).add (l.add (cu.const_mul (c := C * a + 4 * S) (by positivity)))).add (hyp m).1.1).const_mul (c := 2⁻¹) (by simp))).add
        (whole.const_mul (c := κ / R₁) (by positivity))).add (T.hom.line.isPull.convex (c₀.const_mul ρ0.le))).congr fun _ => by
          simp only [Pi.sub_apply, sum, ep, ← ev]; dsimp [Prod.map]; rw [eq₁]; field_simp; ring
    · exact Set.forall_mem_insert.2 ⟨.inl (congrArg (· ∘ Prod.fst) ev), Set.forall_mem_singleton.2 (.inr (killer m))⟩
    exact Set.forall_mem_insert.2 ⟨narrow l s0 most _ rfl, small m⟩
  rw [smul_smul]
  refine slope finite w.above.dom ((T.fading.line T.finite.1).seesOnly _ (lt_min γ0 one_pos) (fun x => le_trans ?_ (above.le x)) (fun x => (congrFun ey x.1).ge) (fun x => finite.unit.2 x.1)
    (convex_fst finite.unit.1)) (j := n m) (c := n m * c) (g m) (hi m) (has_larger (has_one has (.inl rfl)) ((fits m N0 more).high.kill _ (.inl rfl)).1 fun x =>
      nsmul_le_nsmul_right (w.eq.trans_le inf_le_left) (n m) x.1) (Generic.kills_iff.2 (has.kill _ ⟨_, .inr rfl, rfl⟩)) (by positivity)
    ⟨((fits m N0 more).high.kill _ (.inr rfl)).1, ?_⟩ (funext fun x => (ept m x).trans ?_)
  · refine (mul_add ..).trans_le (add_le_add ((mul_le_mul_of_nonneg_right (min_le_left ..) (Grand.Limit.majorant_pos x.1).le).trans (major x.1)) (mul_le_of_le_one_left (abs_nonneg _) (min_le_right ..)))
  · rw [← Nat.cast_smul_eq_nsmul ℝ, Submodule.coe_smul, eK, smul_smul]
    exact smul_le_smul_of_nonneg_left (fun x => sup_le_sup_right (sub_le_sub_right (sub_le_self _ (mul_nonneg i.cast_nonneg (T.nonneg _))) _) _) (by positivity)
  change _ = _ * max (T.r * x.2) 0
  rw [mul_assoc _ T.r⁻¹, mul_max_of_nonneg _ _ (inv_pos.2 r0).le, inv_mul_cancel_left₀ r0.ne', mul_zero, Nat.cast_mul]

end FormsAsCovers.Summit.Prime.Strong
