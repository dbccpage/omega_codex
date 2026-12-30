import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.WeightBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Degrees.LargeScale

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory Filter Topology Transport RamanujanBound Robustness.Link Robustness.Link.Wide
open Grand.Limit (Divisors IsConvex majorant)
open Fibres (polars sharp)
open Products.Rough (shift)
open Robustness.Covers (Cvx)
open Robustness.Degrees (IsLean)
open FormsAsCovers.Shear (tw)
open FormsAsCovers.Summit.Prime.StrongRankDescent (onLines)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex}

local instance instNonempty_gaussianModel : Nonempty P := Divisors.nonempty P

theorem nef_of {Y : X.Over} {a : Deg H} (c : Cvx a) : a ∈ (Y.all.rich H).nef := c
theorem isConvex_val {a : Deg H} (c : Cvx a) : IsConvex a.1 := c

theorem chi_level {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (E : (Y.all.axes H).Mod R) {a b : Deg H} (up : IsConvex (a - b).1) (down : IsConvex (b - a).1) :
    E.obj.chi a = E.obj.chi b := by
  have key (k : ℕ) : ∀ f : Deg H → ℝ, (∀ c, ∃ C, ∀ n : ℕ, |f (c + n • (a - b))| ≤ C) → (fwdDiff (a - b))^[k] f = 0 → ∀ c, f (c + (a - b)) = f c := by
    induction k with
    | zero => exact fun f _ (z : f = 0) _ => z ▸ rfl
    | succ k ih =>
      intro f bound zero c
      replace ih := ih (fwdDiff (a - b) f) (fun c => let ⟨_, x⟩ := bound (c + (a - b)); let ⟨_, y⟩ := bound c
        ⟨_, fun n => (abs_sub ..).trans (add_le_add (add_right_comm c _ _ ▸ x n) (y n))⟩) zero
      have line (n : ℕ) : ∀ c, f (c + n • (a - b)) - f c = n * fwdDiff (a - b) f c := n.rec (by simp) fun n e c => by
        have := e (c + (a - b)); rw [ih] at this; rw [succ_nsmul', ← add_assoc]; unfold fwdDiff at this ⊢; push_cast; linarith only [this]
      obtain ⟨C, le⟩ := bound c
      by_contra ne
      obtain ⟨n, l⟩ := exists_nat_gt ((C + |f c|) / |fwdDiff (a - b) f c|)
      exact ((div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 ne))).1 l).not_ge (by change _ * |fwdDiff _ f c| ≤ _; grw [← n.abs_cast, ← abs_mul, ← line, abs_sub, le])
  refine add_sub_cancel b a ▸ key _ E.obj.chi (fun c => ((IsAmple.polar (A := Y.all.rich H)).eventually c).exists.elim fun _ dom => ⟨_, fun n => (Frame.abs_chi_le_row ..).trans
    (Transport.row_le (Y.all.rich H).mem ((dom.add (show Dom _ 0 (n • (a - b)) from ⟨nef_of <| (Cvx.smul up n.cast_nonneg).congr,
      nef_of <| (Cvx.smul down n.cast_nonneg).congr⟩)).congr (add_zero _) rfl) E)⟩) (Robustness.Exact.diff_chi (A := Y.all.rich H) up E) b

namespace IsAbove
variable {H' : (convex (P × ℝ)).Convex} (k : IsAbove X H H')

abbrev up : Deg H →ₗ[ℝ] Deg H' := (onLines X).deg k.dom
abbrev tips : Deg H' := ⟨_, k.ends⟩
abbrev mid : Deg H' →ₗ[ℝ] Deg H :=
  IsPull.deg (pull := fun u p => u (p, 0)) ⟨fun _ => .inl ⟨_, fun _ => rfl⟩, Summit.Line.isConvex_middle⟩ (Set.mem_of_eq_of_mem k.polar ((convex P).polar H).2)

theorem convex_up₂ {a} (c : Cvx a) : Cvx (k.up a) := convex_fst (isConvex_val c)
omit [NeZero d] in theorem convex_mid₂ {a} (c : Cvx a) : Cvx (k.mid a) := convex_mid (isConvex_val c)
omit [NeZero d] in theorem convex_tips₂ : Cvx k.tips := convex_ends

end IsAbove

variable (X) in
structure Ribs (W : Deg H) where
  {H' : (convex (P × ℝ)).Convex}
  k : IsAbove X H H'
  w : ℕ → Walls X H' W
  (D F : ℕ → Deg H)
  Ω : ℕ → Deg H'
  τ : Test H'

namespace Ribs
variable {W : Deg H} (Λ : Ribs X W)

abbrev least (U : Deg H) (κ : ℝ) (E i j n : ℕ) : Deg Λ.H' := Λ.k.up U + κ • Tests.Space.polar Λ.H' + (n : ℝ) • ((2 * E : ℝ) • Λ.k.up (Λ.F j) + Λ.Ω i)

abbrev ray (E : ℕ) (n : ℕ → ℕ) (s : ℕ → Deg Λ.H') (m : ℕ) : Deg Λ.H' := s m + (E * n m : ℝ) • Λ.k.tips

abbrev test (E : ℕ) (n : ℕ → ℕ) (g : ℕ → Deg Λ.H') (m : ℕ) : Test Λ.H' := (E * n m : ℝ) • Λ.τ ∘ₗ shift (g m)

abbrev turn (ξ : Tests.Poly P) : Ribs X W := { Λ with τ := turned d ξ 0 Λ.τ }

abbrev eqs (i : ℕ) (n : ℕ → ℕ) (m : ℕ) : Set (P × ℝ → ℝ) := {(n m • (Λ.w i).K).1}

def Work (U : Deg H) (𝓦 : Set (P → ℝ)) (K a κ l Δ : ℝ) (E i : ℕ) : Prop := ∀ ⦃j n s g⦄, (∀ m, m < n m) → (∀ m, Cvx (s m - Λ.least U κ E i j (n m))) →
  (∀ m, Dom (X.line.self.all.rich Λ.H') (K • Λ.ray E n s m) (g m)) → Deep X.line atTop (H := fun _ => Λ.H') (Λ.test E n g) (Λ.eqs i n) (Λ.ray E n s) a ∧
    Robustness.ExactTestTheory.IsLinear X.line atTop (Λ.ray E n s) (Λ.eqs i n) (Λ.test E n g) l ∧ ∀ ⦃u : Deg H⦄, u.1 ∈ 𝓦 → (∀ᶠ m in atTop, Cvx (s m - Λ.least U κ E i j (n m) - a • Λ.k.up u)) →
      Deep X.line atTop (H := fun _ => Λ.H') (Λ.test E n g) (insert (Λ.k.up u).1 <| Λ.eqs i n ·) (Λ.ray E n s) Δ

end Ribs

def Ribs.Rounds {W : Deg H} (Λ : Ribs X W) (U : Deg H) (K : ℝ) (S : ℕ) (R : P → ℝ) (l : ℝ → ℝ) : Prop := ∃ u : Deg Λ.H', Cvx u ∧ IsLean u.1 0 1 ∧ (Λ.k.mid u).1 = R ∧
  ∀ ρ > 0, 0 < l ρ ∧ ∀ E ≥ S, ∀ᶠ i in atTop, ∀ ⦃j n s g⦄, (∀ m, m < n m) → (∀ m, Cvx (s m - Λ.least U 0 E i j (n m) - ρ • u)) →
    (∀ m, Dom (X.line.self.all.rich Λ.H') (K • Λ.ray E n s m) (g m)) → Robustness.ExactTestTheory.IsLinear X.line atTop (Λ.ray E n s) (Λ.eqs i n) (Λ.test E n g) (l ρ)

structure Ribs.IsSlopedWallSystem {W : Deg H} (Λ : Ribs X W) (N : ℕ) (z : Deg H) (t : Generic.Test (X.self.all.axes H)) (Θ : Set P) (U : Deg H) (𝓦 : Set (P → ℝ)) (K a σ : ℝ) (S : ℕ) : Prop where
  big : X.IsBig H
  pos : 0 < a ∧ 0 ≤ σ ∧ 0 < S
  nef : Cvx U ∧ (∀ j, Cvx (Λ.F j)) ∧ (∀ i, Cvx (Λ.Ω i)) ∧ ∀ u ∈ insert z.1 𝓦, IsConvex u ∧ 0 ≤ u
  lean (i : ℕ) : IsLean (Λ.Ω i).1 0 σ
  low (i : ℕ) : ∀ u ∈ ({(Λ.w i).B, (Λ.w i).K₀, W} : Set _), (convex P).Dominates (Λ.D i) u.1
  high (i : ℕ) : (convex _).Dominates ((N : ℝ)⁻¹ • (Λ.Ω i).1) (Λ.w i).K.1
  nonneg (i : ℕ) : 0 ≤ W.1 ∧ 0 ≤ (Λ.w i).K.1
  deeper : Antitone fun i => (Λ.w i).K.1
  covers (i : ℕ) : ∀ x ∈ Θ, W.1 x ≤ (Λ.w i).B.1 x
  work : ∀ κ > 0, ∃ l > 0, ∀ E ≥ S, ∀ Δ > 0, ∀ᶠ i in atTop, Λ.Work U 𝓦 K a κ l Δ E i
  nearly (x : ℝ) (g : Deg Λ.H') : IsNearly X.line (x • Λ.τ ∘ₗ shift g)
  natural (n : ℕ) ⦃h : Deg H⦄ : IsAmple (X.self.all.rich H) h → Generic.IsNatural (X.self.all.rich H) (Generic.kind _ z (n • W)) h t
  wide {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {Q : (Y.wide.axes H).Mod R} {h 𝒵} {n : ℕ} (g) : IsAmple (Y.all.rich H) h → n • W ∈ 𝒵 → (kindOf _ 𝒵 {z}).Has h Q →
    t ((tw _ R g).obj ((StrongRankDescent.even Y.flat H).cx ((Into.flat Y H).cx Q))) = t ((tw _ R g).obj ((StrongRankDescent.root Y H).cx ((Into.old Y H).cx Q)))
  slope {i n p} (x y : ℝ) (g) {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {Q : (X.line.self.all.axes Λ.H').Mod R} : IsAmple (X.line.self.all.rich Λ.H') p →
    (kindOf _ ((Λ.w i).high n) {Λ.k.up z}).Has p Q → (x • Λ.τ ∘ₗ shift (y • Λ.k.tips + Λ.k.up g)) Q.obj.chi =
      t ((tw _ R g).obj ((onLines X).cx Λ.k.dom ((tw _ R (x • ⟨_, Λ.k.point⟩ : Deg Λ.H')).obj Q))) - t ((tw _ R g).obj ((onLines X).cx Λ.k.dom ((tw _ R 0).obj Q)))

structure SlopedWallSystem (N : ℕ) (z W : Deg H) (t : Generic.Test (X.self.all.axes H)) (Θ : Set P) (U : Deg H) (𝓦 : Set (P → ℝ)) (K a σ : ℝ) (S : ℕ) extends Ribs X W, toRibs.IsSlopedWallSystem N z t Θ U 𝓦 K a σ S

variable {P₀ : Type} [Divisors P₀] {d₀ m M : ℕ} {X₀ : Summit.Model P₀ d₀} {β : Type} [Finite β] {A : β → (convex P).Convex} [Grand.HasField m] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld m))] [NeZero M]
  [NeZero m] {pr : P → Graph.Pair m} {F : Tests.Global.Lattices m M → ℝ} {σ c r ι : ℝ} {ξ : β → Tests.Poly P} {π : P → P₀} {V z : P₀ → ℝ} {Q J : ℕ → P₀ → ℝ} {𝒞 : Cone P} {Z : P₀ × ℝ → ℝ}

variable (c r V z Z) in
def ribbonData (i : ℕ) : P₀ × ℝ → ℝ := Z + convexMajorant (strict (V - (i : ℝ) • z) r) + (c + 2 * r) • fun x => |x.2|

omit [Divisors P₀] in
theorem isLean_rib_of_isSloped (sloped : Robustness.ExactTestTheory.IsSloped Z c) (r0 : 0 ≤ r) (i) : IsLean (ribbonData c r V z Z i) 0 (2 * (c + 2 * r)) := fun x => by
  have u := sloped.2 x; have v : |r * x.2| = r * |x.2| := by rw [abs_mul, abs_of_nonneg r0]
  have w : |convexMajorant (strict (V - (i : ℝ) • z) r) x - convexMajorant (strict (V - (i : ℝ) • z) r) (x.1, 0)| ≤ 2 * |r * x.2| := by
    generalize V - (i : ℝ) • z = V; dsimp [convexMajorant, strict, posPart_def]; rw [mul_zero]; generalize r * x.2 = y; clear * -; grind
  rw [abs_le] at u w; dsimp [ribbonData]; rw [abs_zero]; constructor <;> linarith only [u.1, u.2, w.1, w.2, v]

set_option maxHeartbeats 4000000 in
theorem Factor.exists_slopedWallSystem (T : Factor X X₀ pr F σ π V z Q 𝒞) (Φ : Generic.PullbackFormula (V ∘ π)⁺ pr F σ) (ι0 : 0 < ι) (cZ : IsConvex Z) (sloped : Robustness.ExactTestTheory.IsSloped Z c)
    (steady : BoundsBandWeight X₀.line (fun H => T.r⁻¹ • lineTest d₀ T.ζ V T.r H) Q Z V (fun i => strict (V - (i : ℝ) • z) T.r) ι) (major : ∀ j, IsConvex (J j) ∧ V⁺ ≤ J j)
    (vars : ∀ k, ∀ u ∈ (ξ k).vars, u ∈ Deg (A k)) (N : ℕ) (N0 : 0 < N) (K) {b : ℝ} (b0 : 0 < b) : ∃ a > 0, ∃ S : ℕ, ι⁻¹ ≤ S ∧ ∀ᶠ j in atTop, ∀ B B' : (convex (P₀ × ℝ)).Convex, ∀ᶠ H in polars P, X.IsBig H.1 →
      (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ ⦃y W : Deg H⦄, y.1 = z ∘ π → W.1 = (V ∘ π)⁺ → ∃ Λ : Ribs X W, (B.1 ∘ Prod.map π id ∈ Deg Λ.H' ∧ B'.1 ∘ Prod.map π id ∈ Deg Λ.H') ∧
        Λ.τ = T.r⁻¹ • lineTest d (T.ζ.pull π) (V ∘ π) T.r Λ.H' ∧ (∀ i, (Λ.Ω i).1 = (S : ℝ) • ribbonData c T.r V z Z i ∘ Prod.map π id ∧
        (Λ.w i).K.1 = (strict (V - (i : ℝ) • z) T.r)⁺ ∘ Prod.map π id ∧ (Λ.D i).1 = (convexMajorant (V - (i : ℝ) • z) + convexMajorant V) ∘ π ∧ (Λ.F i).1 = fun p => Z (π p, 0) + J i (π p)) ∧
        ∀ k (q : ℚ), 0 < q → ∀ ⦃t L⦄ ⦃U : Deg H⦄, letI ξ' := (ξ k).rename ((q : ℝ) • ·); IsFinite X.self L Φ ξ' y W t → U.1 = b • Q j ∘ π + (q : ℝ) • (A k).1 →
          (Λ.turn ξ').IsSlopedWallSystem N y t (sharp pr) U ((· ∘ π) '' {u | u ∘ Prod.fst ∈ Deg B ∧ IsConvex u ∧ 0 ≤ u}) K a (S * (2 * (c + 2 * T.r))) S := by
  have r0 := T.pos; have c0 := sloped.1
  have lifted (k) : ∀ u ∈ ((ξ k).rename (· ∘ (Prod.fst : P × ℝ → P))).vars, u ∈ Deg ⟨_, convex_fst (A k).2⟩ := fun _ m =>
    let ⟨u, m, e⟩ := MvPolynomial.mem_vars_rename _ _ m; e ▸ (vars k u m).imp fun _ => .imp convex_fst convex_fst
  choose s s0 C C0 pushed using fun k => exists_bound_of_tail X.line X₀.line (Tests.Cox.const (d + 1) 0) (lifted k) K
  obtain ⟨⟨a, a0, bounds⟩, S, more, most, heavy⟩ := And.intro (steady b b0)
    (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (N : ℝ)).and ((eventually_all.2 (eventually_ge_atTop <| s ·)).and (eventually_ge_atTop ι⁻¹)))).exists
  obtain ⟨a', a'0, total⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k => eventually_ge_atTop (C k * a + (a + s k)))).exists
  have S0 := (inv_pos.2 ι0).trans_le heavy
  refine ⟨a', a'0, S, heavy, bounds.mono fun j bounds B B' => ?_⟩
  have like (k) {q : ℚ} (pos : 0 < q) : Stretches (ξ k) (A k) ((ξ k).rename ((q : ℝ) • ·)) ⟨(q : ℝ) • (A k).1, Divisors.smul_mem (Rat.cast_pos.2 pos).le (A k).2⟩ := ⟨q, Rat.cast_pos.2 pos, rfl, rfl⟩
  let G (i : ℕ) := strict (V - (i : ℝ) • z) T.r
  have concave (i : ℕ) : IsConvex (-(V - (i : ℝ) • z)) := (T.nef.2.1.add (T.nef.2.2.const_mul i.cast_nonneg)).congr fun _ => by dsimp; ring
  have roofs (i) := isConvex_roof_and_dominates (G := G i) (convex_strict (concave i) _)
  have rest : IsConvex fun x : P₀ × ℝ => Z x + (c + 2 * T.r) * |x.2| := cZ.add (convex_ends.const_mul (by positivity))
  have cΩ (i) : IsConvex (ribbonData c T.r V z Z i) := (rest.add (roofs i).1).congr fun _ => add_right_comm ..
  have cF (i) := (convex_mid cZ).add (major i).1
  obtain ⟨H₀, big₀, bounds, terms, mZ, ⟨mQ, mB, mB'⟩, mends, mG⟩ := Fibres.exists_big_polar X₀.line (bounds.and (T.vars.and (((eventually_deg cZ).and
    (eventually_deg (convex_fst (convex_mid cZ)))).and (((eventually_deg (convex_fst (T.polytope j))).and ((eventually_deg B.2).and (eventually_deg B'.2))).and ((eventually_deg convex_ends).and
      (eventually_countable_forall.2 fun i => (eventually_deg (roofs i).1).and ((eventually_deg (cΩ i)).and (eventually_deg (convex_fst (major i).1)))))))))
  obtain ⟨nearly, bounds⟩ := bounds big₀
  filter_upwards [eventually_above X ((eventually_deg (T.hom.line.isPull.convex H₀.2)).and (eventually_all.2 fun k => (eventually_deg (convex_fst (A k).2)).and <| eventually_countable_forall.2
    fun q : ℚ => eventually_slope X Φ T.units (ξ := (ξ k).rename ((q : ℝ) • ·)) T.ext (T.hom.isPull.convex T.nef.2.1) r0.le)), eventually_all.2 fun k => eventually_countable_forall.2
    fun q : {q : ℚ // 0 < q} => eventually_wide X Φ T.units (MvPolynomial.mem_supported.2 fun u m => div_of_deg ⟨u, (like k q.2).vars (vars k) u m⟩), eventually_countable_forall.2 fun i =>
      (eventually_deg (T.hom.isPull.convex ((isConvex_roof_and_dominates (concave i)).1.add (isConvex_roof_and_dominates T.nef.2.1).1))).and (eventually_deg (T.hom.isPull.convex (cF i)))]
    with H above kept mem big ⟨γ, γ0, large⟩ y W ey eW
  obtain ⟨H', ⟨dom₀, slope⟩, above⟩ := above big
  have pull {u} (m : u ∈ Deg H₀) : u ∘ Prod.map π id ∈ Deg H' := (T.hom.line.isPull.deg dom₀ ⟨u, m⟩).2
  have same {Y : X.line.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (x : ℝ) (E : (Y.all.axes H').Mod R) : (x • T.r⁻¹ • lineTest d₀ T.ζ V T.r H₀)
      (E.obj.chi ∘ T.hom.line.isPull.deg dom₀) = (x • T.r⁻¹ • lineTest d (T.ζ.pull π) (V ∘ π) T.r H') E.obj.chi :=
    congrArg (fun y => x * (T.r⁻¹ * y)) ((hilbertTest_pull T.hom.line dom₀ terms E).trans (by simp only [lineTest, Summit.Exact.Class.pull_pull]; rfl))
  have turn {ξ' : Tests.Poly P} (x : ℝ) (τ : Test H') (g) : x • turned d ξ' 0 τ ∘ₗ shift g = turned d ξ' g (x • τ) := by rw [twisted_shift, zero_add]; rfl
  have low (i : ℕ) : letI D := (convexMajorant (V - (i : ℝ) • z) + convexMajorant V) ∘ π; (convex P).Dominates D ((V - (i : ℝ) • z)⁺ ∘ π) ∧ (convex P).Dominates D (V ∘ π)⁺ :=
    have u := isConvex_roof_and_dominates (concave i); have v := isConvex_roof_and_dominates T.nef.2.1
    ⟨(u.2.mono ((add_sub_cancel_left _ (convexMajorant V)).symm ▸ v.1)).imp T.hom.isPull.convex T.hom.isPull.convex,
      (v.2.mono ((add_sub_cancel_right (convexMajorant (V - (i : ℝ) • z)) _).symm ▸ u.1)).imp T.hom.isPull.convex T.hom.isPull.convex⟩
  have high (i) {x : ℝ} (pos : 0 < x) (le : x ≤ S) : (convex _).Dominates (x⁻¹ • (S : ℝ) • ribbonData c T.r V z Z i ∘ Prod.map π id) ((G i)⁺ ∘ Prod.map π id) :=
    (one_smul ℝ (G i)⁺ ▸ dominates_of (E := x⁻¹ • (S : ℝ) • ribbonData c T.r V z Z i) (roofs i).2 zero_le_one (((rest.const_mul (div_pos S0 pos).le).add
      ((roofs i).1.const_mul (sub_nonneg.2 ((one_le_div pos).2 le)))).congr fun _ => by dsimp [ribbonData, G]; ring)).imp T.hom.line.isPull.convex T.hom.line.isPull.convex
  let Λ : Ribs X W := ⟨above, fun i => ⟨above, ⟨_, pull (mem_of_dominates (roofs i).2 (mG i).1)⟩, ⟨_, mem_of_dominates (low i).1 (mem i).1⟩, ⟨_, mem_of_dominates (low i).1 (mem i).1⟩,
    by ext; simp [G, strict], (inf_eq_right.2 (eW.ge.trans' fun _ => posPart_mono (α := ℝ) (sub_le_self _ (mul_nonneg i.cast_nonneg (T.nonneg _))))).symm⟩, fun i => ⟨_, (mem i).1⟩,
    fun i => ⟨_, (mem i).2⟩, fun i => (S : ℝ) • ⟨_, pull (mG i).2.1⟩, T.r⁻¹ • lineTest d (T.ζ.pull π) (V ∘ π) T.r H'⟩
  refine ⟨Λ, ⟨pull mB, pull mB'⟩, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun k q q0 t L U finite eU => ?_⟩
  obtain ⟨A', like, mA, eU⟩ : ∃ A', Stretches (ξ k) (A k) ((ξ k).rename ((q : ℝ) • ·)) A' ∧ A'.1 ∘ Prod.fst ∈ Deg H' ∧ U.1 = b • Q j ∘ π + A'.1 :=
    ⟨_, like k q0, Submodule.smul_mem _ (q : ℝ) (slope k).1, eU⟩
  replace slope := @(slope k).2 q; replace kept := @kept k ⟨q, q0⟩; dsimp only at kept
  generalize (ξ k).rename ((q : ℝ) • ·) = ξ' at like finite slope kept ⊢
  have alike : Stretches ((ξ k).rename (· ∘ (Prod.fst : P × ℝ → P))) ⟨_, convex_fst (A k).2⟩ (ξ'.rename (· ∘ Prod.fst)) ⟨_, convex_fst A'.2⟩ :=
    like.imp fun _ => .imp_right (.imp (fun e => by rw [e, MvPolynomial.rename_rename, MvPolynomial.rename_rename]; rfl) (congrArg (· ∘ Prod.fst)))
  obtain ⟨C', C'0, linear⟩ := exists_linear X.line X₀.line (Tests.Cox.const (d + 1) 0) (lifted k) K
  replace pushed := @pushed k _ _ alike; replace linear := @linear _ _ alike; replace lifted := alike.vars (lifted k); specialize s0 k; specialize C0 k; specialize most k; specialize total k
  generalize s k = s, C k = C at pushed s0 C0 most total
  have Ca := mul_pos C0 a0
  have cQ := (T.hom.isPull.convex (T.polytope j)).const_mul b0.le; have cU : Cvx U := show IsConvex U.1 from eU ▸ cQ.add A'.2
  refine ⟨big, ⟨by positivity, by positivity, mod_cast S0⟩, ⟨cU, fun i => T.hom.isPull.convex (cF i), fun i => (T.hom.line.isPull.convex (cΩ i)).const_mul S0.le,
      Set.forall_mem_insert.2 ⟨finite.unit, Set.forall_mem_image.2 fun _ k => ⟨T.hom.isPull.convex k.2.1, fun _ => k.2.2 _⟩⟩⟩,
    fun i x => (mul_zero (S : ℝ) ▸ (isLean_rib_of_isSloped (V := V) (z := z) sloped r0.le i).smul S0.le) (π x.1, x.2),
    fun i => Set.forall_mem_insert.2 ⟨(low i).1, Set.forall_mem_insert.2 ⟨(low i).1, Set.forall_mem_singleton.2 (by rw [eW]; exact (low i).2)⟩⟩,
    (high · (mod_cast N0) more), fun i => ⟨finite.supportCondition ▸ Φ.eff.2, fun _ => posPart_nonneg (G i) _⟩, fun i k l x => posPart_mono (by have := T.nonneg (π x.1); dsimp [G, strict] at this ⊢; gcongr),
    fun i x m => by simp [Λ, finite.supportCondition, T.finite.2 x m], fun κ κ0 => ?_, fun x g => turn (ξ' := ξ') x _ g ▸ ((nearly.smul _).push T.hom.line dom₀ (same _)).twisted _ (Fibres.deg_le mA <| lifted · ·) _,
    finite.natural, fun {_ _ _ _ _ _ _ _ _} => kept finite, fun {i n p} x v g R _ _ _ M am has => ?_⟩
  swap
  · have one := has_larger (W := above.up (n • W)) (has_one has (.inl rfl)) (fun _ => nsmul_nonneg (le_max_right ..) n) fun x => nsmul_le_nsmul_right ((Λ.w i).eq.trans_le inf_le_left) n x.1
    have key (x : ℝ) (e : Deg H') := slope finite above.dom ((T.fading.line T.finite.1).seesOnly _ (lt_min γ0 one_pos) (fun x => le_trans ((mul_add ..).trans_le (add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left ..) (Grand.Limit.majorant_pos x.1).le).trans (large x.1)) (mul_le_of_le_one_left (abs_nonneg _) (min_le_right ..)))) (above.le x))
      (fun x => (congrFun ey x.1).ge) (fun x => finite.unit.2 x.1) (convex_fst finite.unit.1)) (c := n) (Λ := x * T.r⁻¹) (a := x • ⟨_, above.point⟩) (K := n • (Λ.w i).K) g am (has_twist am one e)
      (Generic.kills_iff.2 ((has_twist am has e).kill _ ⟨_, .inr rfl, rfl⟩)) n.cast_nonneg ⟨nsmul_nonneg (fun _ => posPart_nonneg (G i) _) n, (Nat.cast_smul_eq_nsmul ℝ ..).ge.trans
        (smul_le_smul_of_nonneg_left (fun x => sup_le_sup_right (sub_le_sub_right (sub_le_self _ (mul_nonneg i.cast_nonneg (T.nonneg _))) _) _) n.cast_nonneg)⟩ (funext fun u => by
      change x * max u.2 0 = _ * max (T.r * u.2) 0
      rw [mul_assoc, mul_max_of_nonneg _ _ (inv_pos.2 r0).le, inv_mul_cancel_left₀ r0.ne', mul_zero])
    have move {e f u : Deg H'} (eq : e + f = u) : t ((tw _ R g).obj ((onLines X).cx above.dom ((tw _ R f).obj ((tw _ R e).obj M)))) = t ((tw _ R g).obj ((onLines X).cx above.dom ((tw _ R u).obj M))) :=
      finite.iso .polar (has_twist .polar ((onLines X).has_cx above.dom finite.unit.2 (finite.nonneg n) H.2 am (has_twist am (has_twist am one e) f)) g)
        ((tw _ R g).mapIso (Far.Line.direct_iso _ (Tests.Mods.twAdd M eq)).some)
    replace key (x v : ℝ) := (key x (v • ⟨_, above.point⟩)).trans (congrArg₂ (· - ·) (move (add_smul ..).symm) (move (add_zero _)))
    have flat : shift (v • above.tips) M.obj.chi = ((tw _ R ((2 * v) • ⟨_, above.point⟩ : Deg H')).obj M).obj.chi := funext fun e =>
      (chi_level M (((convex_snd (-v)).congr fun _ => by dsimp; clear * -; grind)) ((convex_snd v).congr fun _ => by dsimp; clear * -; grind)).trans (Frame.chi_shift ..).symm
    have h₁ := key x (2 * v); have h₂ := key (2 * v + x) 0; have h₃ := key (2 * v) 0; have h₄ := key x 0
    rw [zero_add, zero_smul] at h₂ h₃ h₄
    change (x • turned d ξ' 0 _ ∘ₗ shift (v • above.tips + above.up g)) _ = _
    rw [turn, add_comm, turned, ← twisted_shift, LinearMap.comp_apply, flat]
    have affine {p q r a b c e : ℝ} (h₁ : x * r * p = a - b) (h₂ : (2 * v + x) * r * q = a - c) (h₃ : 2 * v * r * q = b - c) (h₄ : x * r * q = e) : x * (r * p) = e := by linarith only [h₁, h₂, h₃, h₄]
    exact affine h₁ h₂ h₃ h₄
  obtain ⟨R, (R0 : 0 < R), -, (round : IsConvex (R • H'.1 - H₀.1 ∘ Prod.map π id))⟩ := ((eventually_gt_atTop 0).and ((IsAmple.polar (A := X.line.self.all.rich H')).eventually ⟨_, dom₀⟩)).exists
  obtain ⟨l, l0, bounds⟩ := bounds (κ / R) (by positivity)
  refine ⟨C' * l, by positivity, fun E long Δ Δ0 => ?_⟩
  replace long : (S : ℝ) ≤ E := mod_cast long; have E0 := S0.trans_le long
  refine (bounds (S / E) ⟨by positivity, (div_le_one E0).2 long⟩ (Δ / C) (by positivity)).mono fun i bounds k n p g late past twist => ?_
  have n0 (m) : (0 : ℝ) < n m := Nat.cast_pos.2 (late m).pos
  obtain ⟨q, eq⟩ : ∃ q : ℕ → Deg H₀, ∀ m x, (q m).1 x = b * Q j x.1 + κ / R * H₀.1 x + E * n m * (Z (x.1, 0) + J k x.1 + |x.2| + (S / E * (Z x + J k x.1) + S / E * convexMajorant (G i) x)) :=
    ⟨fun m => b • ⟨_, mQ⟩ + (κ / R) • (convex _).polar H₀ + (E * n m : ℝ) • (⟨_, mZ.2⟩ + ⟨_, (mG k).2.2⟩ + ⟨_, mends⟩ +
      ((S / E : ℝ) • (⟨_, mZ.1⟩ + ⟨_, (mG k).2.2⟩) + (S / E : ℝ) • ⟨_, (mG i).1⟩)), fun _ _ => rfl⟩
  have ample (m) : IsAmple (X₀.line.self.all.rich H₀) (q m) := ample_above (δ := κ / R) (by positivity) ((((convex_fst (T.polytope j)).const_mul b0.le).add ((((convex_fst (cF k)).add convex_ends).add
    (((cZ.add (convex_fst (major k).1)).add (roofs i).1).const_mul (div_pos S0 E0).le)).const_mul (mul_pos E0 (n0 m)).le)).congr fun _ => by rw [eq]; dsimp; ring)
  have thick (m) : (E * n m : ℝ) * (E : ℝ)⁻¹ = n m := by field_simp
  obtain ⟨deep, norm, edge⟩ := bounds (E : ℝ)⁻¹ ⟨by positivity, by grw [← heavy]; exact le_of_eq (by field_simp)⟩ (major k) (mG k).2.2 (N := fun m => E * n m) (q := q)
    (fun m => (Nat.one_le_cast.2 (late m).pos).trans (thick m).ge) ((tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (late · |>.le) tendsto_id)).const_mul_atTop E0) (ample · |>.nef)
    fun m => IsConvex.zero.congr fun _ => by rw [eq]; exact (sub_self _).symm
  have killer (m) : ((E * n m : ℝ) • (E : ℝ)⁻¹ • (G i)⁺) ∘ Prod.map π id = (n m • (Λ.w i).K).1 := by rw [smul_smul, thick, ← Nat.cast_smul_eq_nsmul ℝ]; rfl
  clear bounds slope kept
  have beyond (m) {u : Deg H'} (cv : Cvx (p m - Λ.least U κ E i k (n m) - u)) : IsConvex fun x => (Λ.ray E n p m).1 x - ((q m).1 (π x.1, x.2) + u.1 x + A'.1 x.1) :=
    (((isConvex_val cv).add (round.const_mul (div_pos κ0 R0).le)).add (T.hom.line.isPull.convex ((((convex_fst (cF k)).const_mul (sub_nonneg.2 long)).add
      (((convex_fst (convex_mid cZ)).add (convex_ends.const_mul (c := c + 2 * T.r) (by positivity))).const_mul S0.le)).const_mul (n0 m).le))).congr fun x => by
      change (p m).1 x - (U.1 x.1 + κ * H'.1 x + n m * (2 * E * (Z (π x.1, 0) + J k (π x.1)) + S * ribbonData c T.r V z Z i (π x.1, x.2))) - u.1 x + _ + _ = (p m).1 x + E * n m * |x.2| - _
      rw [eq, eU]; dsimp [Prod.map, ribbonData, G]; field_simp; ring
  have first (m) : IsConvex ((Λ.ray E n p m).1 - (q m).1 ∘ Prod.map π id) ∧ IsConvex ((Λ.ray E n p m).1 - A'.1 ∘ Prod.fst) ∧ _ :=
    have all := beyond m (u := 0) (past m).congr
    ⟨(all.add (convex_fst A'.2)).congr fun _ => by dsimp [Prod.map]; ring, (all.add (T.hom.line.isPull.convex (ample m).nef)).congr fun _ => by dsimp [Prod.map]; ring, twist m⟩
  have part (m) := ((past m).add (above.convex_up₂ cU)).add (((above.convex_up₂ (a := Λ.F k) (T.hom.isPull.convex (cF k))).smul zero_le_two).add above.convex_tips₂ |>.smul (mul_pos E0 (n0 m)).le)
  have hi (m) : IsAmple (X.line.self.all.rich H') (Λ.ray E n p m) := ⟨κ, κ0, show Cvx (_ - κ • Tests.Space.polar H') from
    ((part m).add ((Cvx.of (a := Λ.Ω i) ((T.hom.line.isPull.convex (cΩ i)).const_mul S0.le)).smul (n0 m).le)).congr⟩
  have cH := (Cvx.of (a := Tests.Space.polar H') H'.2).smul κ0.le
  have small (m) : AreSmall X.line.self (Λ.eqs i n m) (s⁻¹ • Λ.ray E n p m) := forall_eq.2 ⟨nsmul_nonneg (fun _ => posPart_nonneg (G i) _) _, _, rfl,
    ((Dom.smul (A := X.line.self.all.rich H') (h := s⁻¹ • Λ.Ω i) (g := (Λ.w i).K) (high i s0 most) (n0 m).le).congr rfl (Nat.cast_smul_eq_nsmul ..)).mono
      (nef_of <| (((part m).add cH).smul (inv_pos.2 s0).le).congr)⟩
  replace pushed {q D₀ D a} (deep : Deep X₀.line atTop (H := fun _ => H₀) (fun m => (E * n m : ℝ) • T.r⁻¹ • lineTest d₀ T.ζ V T.r H₀) D₀ q a) (a0) :=
    pushed T.hom.line dom₀ (p := Λ.ray E n p) (g := g) (D := D) (t := fun m => (E * n m : ℝ) • T.r⁻¹ • lineTest d (T.ζ.pull π) (V ∘ π) T.r H') deep a0 above.big fun _ _ E => same _ E
  rw [show (Λ.turn ξ').test E n g = _ from funext fun _ => turn ..]
  refine ⟨deep_le (pushed deep a0.le (fun m => ⟨ample m, hi m⟩) (.of_forall first) (.of_forall fun m => ⟨Set.forall_mem_singleton.2 (killer m), small m⟩)) (by linarith only [total, a0, s0]),
    linear T.hom.line dom₀ norm l0.le (fun _ _ _ _ _ => same _) (ample · |>.nef) first fun m =>
      forall_eq.2 ⟨smul_nonneg (by positivity) (smul_nonneg (by positivity) (posPart_nonneg _)), killer m⟩, fun u ⟨v, ⟨mv, cv, v0⟩, ev⟩ under => ?_⟩
  replace mv : v ∘ Prod.fst ∈ Deg H₀ := Fibres.deg_le mB mv
  have cu := convex_fst (T.hom.isPull.convex cv); have val (x) : (above.up u).1 x = v (π x.1) := (congrFun ev x.1).symm
  replace edge := edge (W := ⟨_, mv⟩) (u := a • ⟨_, mv⟩) (convex_fst cv) (v0 ·.1) (IsConvex.zero.congr fun _ => (sub_self _).symm)
  refine deep_le (pushed edge (div_pos Δ0 C0).le (fun m => ⟨(ample m).add ((convex_fst cv).const_mul a0.le), hi m⟩) (under.mono fun m l => ⟨?_, (first m).2⟩) (under.mono fun m l =>
    ⟨Set.forall_mem_insert.2 ⟨.inl (congrArg (· ∘ Prod.fst) ev), Set.forall_mem_singleton.2 (.inr (killer m))⟩,
      Set.forall_mem_insert.2 ⟨⟨fun x => (v0 _).trans (val x).ge, _, rfl, (Dom.refl (cu.congr (val · |>.symm))).mono ?_⟩, small m⟩⟩)) (mul_div_cancel₀ _ C0.ne').le
  · exact (((beyond m l).add (convex_fst A'.2)).add (cu.const_mul (c := a' - a) (by linarith only [total, Ca, s0]))).congr fun x => by
      rw [Submodule.coe_smul, Pi.smul_apply, val]; dsimp [Prod.map]; ring
  exact ((((beyond m l).add ((convex_fst A'.2).add (T.hom.line.isPull.convex (ample m).nef))).add (cu.const_mul (c := a' - s) (by linarith only [total, Ca, a0]))).const_mul (inv_pos.2 s0).le).congr fun x => by
    change _ = s⁻¹ * (Λ.ray E n p m).1 x - (above.up u).1 x
    rw [Submodule.coe_smul, Pi.smul_apply, val]; dsimp [Prod.map]; field_simp; ring

end FormsAsCovers.Summit.Prime.Strong
