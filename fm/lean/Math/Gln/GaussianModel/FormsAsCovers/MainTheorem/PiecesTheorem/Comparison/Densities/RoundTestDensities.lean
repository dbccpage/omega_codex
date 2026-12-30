import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.TiledModulesAgree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Densities.Cutoff
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.FiniteTestNatural
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.CoverTower
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.BandOrders
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.LargerBadSet

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple)
open Grand (HasField frank Chain)
open GaussianFoundations.Ideles (Place)
open FormsAsCovers.Period (Window Profile)
open FormsAsCovers.Close (flow)

variable {n N d : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [Graph.IsGauss (Grand.Fld n)] [NeZero N] [NeZero d] {P P' P₀ : Type} [Divisors P]
  [Divisors P'] [Divisors P₀] {U : ℝ → ℝ} {σ : ℝ} {W : GaussianFoundations.Flow}

theorem _root_.FormsAsCovers.Summit.Fibres.Finer.IsTimes.congr {𝒯 ρ ξ} {T : Tests.Sheaves P} {Z Z' b δ δ₀} (h : IsTimes (Y := W) 𝒯 ρ ξ σ T Z b δ δ₀) (e : Z' = Z) : IsTimes 𝒯 ρ ξ σ T Z' b δ δ₀ := e ▸ h

structure IsRoof (U : ℝ → ℝ) (σ : ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) U
  nonneg : 0 ≤ U
  near {t : ℝ} : U t ≠ 0 → |t - σ| < 1 / 64
  high : ∃ t, 1 < U t

theorem IsRoof.compact (h : IsRoof U σ) : HasCompactSupport U := .intro (isCompact_closedBall σ (1 / 64)) fun _ => not_imp_comm.1 (h.near · |>.le)

theorem IsRoof.exists_under (h : IsRoof U σ) {𝒯} (k : Period.IsDenseProfileMonoid (Z := W) 𝒯) : ∃ ψ ∈ 𝒯, ψ ≠ 0 ∧ IsPlateau ψ U ∧ Window (1 / 32) σ ψ ∧ ∀ y, U (W.pos y) - 1 ≤ ψ y := by
  have top : Profile (U ∘ W.pos) := ⟨fun _ => h.nonneg _, h.smooth.continuous.comp W.continuous_pos, .intro (Period.isCompact_abs_pos_sub_le (1 / 64) σ) fun _ => not_imp_comm.1 (h.near · |>.le)⟩
  have high : tsupport (fun y => max (U (W.pos y) - 1) 0) ⊆ {y | 1 ≤ U (W.pos y)} := closure_minimal (fun y m => by simp at m; exact m.le) (isClosed_le continuous_const top.2)
  obtain ⟨ψ, m, lo, hi⟩ := k.between (φ := fun y => max (U (W.pos y) - 1) 0) ⟨fun _ => le_max_right .., (top.2.sub continuous_const).max continuous_const,
    top.3.mono fun y m => (one_pos.trans_le (high (subset_tsupport _ m))).ne'⟩ top fun y m => max_lt (sub_one_lt _) (one_pos.trans_le (high m))
  have near {y} (n : ψ y ≠ 0) := h.near ((((k.profile m).1 y).lt_of_ne' n).trans_le (hi y)).ne'
  obtain ⟨t, big⟩ := h.high
  have ne : ψ (W.real t) ≠ 0 := (lt_of_lt_of_le (by simpa) (le_of_max_le_left (lo _))).ne'
  exact ⟨ψ, m, Function.ne_iff.2 ⟨_, ne⟩, ⟨h.smooth, h.compact, h.nonneg, hi, fun s w => ⟨top, fun n => abs_lt.2 (by
    constructor <;> linarith [abs_lt.1 (h.near n), abs_lt.1 (near ne), abs_lt.1 (w.near ne)])⟩⟩, ⟨k.profile m, (near · |>.trans (by norm_num))⟩, (le_of_max_le_left <| lo ·)⟩

variable (d U) in
def roofBand (c : P → Chain n) [HasPlainBands c] : P → ℝ := plain c fun s => (64 * (d + 1) : ℕ) * FormsAsCovers.Cover.GraphMeasures.turn n U s

variable {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

def HasCovers (D : Summit.Generic.Scale ℕ (Y.all.rich H)) (c : P → Chain (Graph.base n)) [HasPlainBands c] (c' : P' → Chain (Graph.base n)) (c₀ : P₀ → Chain (Graph.base n))
    (𝓤 : Set (P₀ → ℝ)) (ℓ : (P₀ → ℝ) →ₗ[ℝ] P → ℝ) (ℓ' : (P₀ → ℝ) →ₗ[ℝ] P' → ℝ) (τ : P' → (W → ℝ) →ₗ[ℝ] ℝ) (U : ℝ → ℝ) (σ : ℝ)
    (S : Finset (Place (Grand.Fld n))) (𝒮 : Submodule ℝ (W → ℝ)) : Prop := ∀ (K : Type) [Ring K] [Algebra ℚ K] [BigLength K] {A' : Type} [Ring A'] {F : Tests.Filtration (convex P') 2 A'}
  {O : Finer.Over (Y.all.deg H)} {y y'} {α : Acts F (Finer.fast c') (Finer.slow c') O (Y.all.cox H) y y'} {𝓡} (A : Language.Rich (O.axes (Y.all.axes H))), A.nef = (Y.all.cox H).nef →
  Both c c' c₀ 𝓤 ℓ ℓ' α 𝓡 → ∃ (ι : Type) (𝓑 : Period.Boxes (Grand.Fld n) W ι) (𝒯 : _) (C : Finer.Cover K α A 𝓡 𝓑 𝒯) (j : ι), C.IsFull ∧ C.order = τ ∧ HasDensity C D j (1 / 32) σ 𝒮 ∧
    (∀ p, Finer.fast c' p = 0 → 0 < Finer.slow c' p → zeros C.Ω p = 0) ∧ 𝓑.prime j ∉ S ∧ IsWide c (𝓑.prime j) (C.spot (𝓑.prime j)).wide ∧
    ∃ ψ ∈ 𝒯, Window (1 / 32) σ ψ ∧ (C.band ψ).1 = roofBand 2 U c ∧ ∀ y, ψ y ∈ Set.Icc (U (W.pos y) - 1) (U (W.pos y))

def IsTrueTest {Z : P → ℝ} {pr : P → Graph.Pair n} {f : Tests.Global.Lattices n N → ℝ} {s} (Φ : Summit.Generic.PullbackFormula Z pr f s) (D : Summit.Generic.Scale ℕ (Y.all.rich H)) : Prop :=
  ∃ (z B : Deg H) (ξ : _) (t : Summit.Generic.Test (Y.all.axes H)) (l : ℝ), B.1 = Z ∧ IsConvex z.1 ∧ 0 ≤ z.1 ∧ Summit.Generic.SeesOnly Y z (sharp pr) ∧
    (∀ i, ∃ b : ℕ, D.κ i = Summit.Generic.kind Y z (b • B)) ∧ ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], letI T := (Y.all.cox H).sheaves (Y.all.regular H) R
      (∃ β, T.IsTest (fun _ => True) β (T.op ξ Period.Local.euler)) ∧ Summit.Generic.Sums Y z Φ.1 ξ (t (R := R)) ∧ ∀ E : (Y.all.axes H).Mod R, D.t E = l⁻¹ * t E

variable (N) in
def IsSpecialTest (φ : RamanujanBound.Cusp.GA (frank n) (Grand.Fld n) → ℂ) (l : List ((P → Graph.Pair n) × ℂ)) (ρ : ℝ → ℝ) (c : P → Chain (Graph.base n))
    (D : Summit.Generic.Scale ℕ (Y.all.rich H)) : Prop := ∃ x : ℝ, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], letI T := (Y.all.cox H).sheaves (Y.all.regular H) R
  ∃ a χ, T.IsTest (fun _ => True) a χ ∧ ∀ 𝔭 : Place (Grand.Fld n), ↑N ∉ 𝔭.asIdeal → ∀ i (Q : (Y.all.axes H).Mod R), (D.κ i).Has (D.h i) Q →
    T.LiesOn (Summit.Cover.special c 𝔭) (Tests.Cox.ob Q) → D.t Q = x⁻¹ * weightTestProduct N φ l (Summit.Cover.special c 𝔭) ρ T χ (Tests.Cox.ob Q)

variable (d) in
theorem eventually_special {Z pr φ ρ s} (Φ : Summit.Generic.PullbackFormula (P := P) Z pr (weightOf (n := n) N φ ρ) s) (family : Infinity.True.IsFamily pr) (rank : 2 ≤ frank n) : ∀ᶠ H in polars P,
    ∀ {X : Summit.Model P d} {Y : X.Over} (D : Summit.Generic.Scale ℕ (Y.all.rich H)), IsTrueTest Φ D → IsSpecialTest N φ [(pr, 1)] ρ (pr · |>.det) D := by
  filter_upwards [eventually_countable_forall.2 fun 𝔭 : {𝔭 : Place (Grand.Fld n) // ↑N ∉ 𝔭.asIdeal} => Φ.sums_special d (isSpecial family rank 𝔭.2)] with H sums
  rintro X Y D ⟨z, B, ξ, t, l, rfl, cz, z0, sees, kinds, all⟩
  refine ⟨l, fun R _ _ _ => ?_⟩
  obtain ⟨⟨a, test⟩, sum, value⟩ := all R
  refine ⟨a, _, test, fun 𝔭 good i Q has on => ?_⟩
  obtain ⟨b, e⟩ := kinds i
  rw [e] at has
  rw [value, sums ⟨𝔭, good⟩ cz z0 sees sum (Summit.Generic.isAway_of (D.ample i) has) (Summit.Generic.liesOn_of has Φ.eff.2) on]
  simp only [weightTestProduct, List.foldr, one_smul]; rfl

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Grand.Arith L] {Z : GaussianFoundations.Flow} {V : GaussianFoundations.Integers.Cover (Grand.thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels V (Grand.Fld n)}
  {Fr : GaussianFoundations.Ideles.DegOne (Grand.Fld n) → flow Λ} {α : Place (Grand.Fld n) → Fin (frank n) → ℂ} {φ : RamanujanBound.Cusp.GA (frank n) (Grand.Fld n) → ℂ}

variable (d) in
set_option maxHeartbeats 1600000 in
theorem exists_covers (abs : LanglandsGroupTheory.IsAbsolute V) (isTrue : Λ.IsTrue (Period.Fast.ordinary L n)) (frob : Close.AreFrobenius Λ Fr) (rank : 2 ≤ frank n) (tame : Tests.Cusp.IsTame N φ)
    (satake : ∀ᶠ v in cofinite, RamanujanBound.Statement.HasSatake v φ (α v)) (ramanujan : ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1) {m} {factors : List ((P → Graph.Pair n) × ℂ)}
    (m0 : factors.length ≤ m) (C : LieCover Λ) {L' : GaussianFoundations.Lin} [GaussianFoundations.World L']
    [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {R : GaussianFoundations.Integers.Realisation C.cover L'} {Fr' c'} (bands : Summit.Cover.Bands (P := P') (n := Graph.base n) R C.labels ∅ Fr' c')
    {c : P → Chain (Graph.base n)} [HasPlainBands c] (family : ∀ x ∈ factors, Infinity.True.IsFamily x.1 ∧ ∀ p, (x.1 p).det = c p) (chains : Graph.IsChains c) (chains' : Graph.IsChains c') {c₀ : P₀ → _} {ℓ ℓ'}
    (legs : ∀ 𝔭, InClass c₀ (Summit.Cover.leg c₀ 𝔭) (Graph.step 𝔭, 0)) (above : IsAbove c₀ c ℓ) (above' : IsAbove c₀ c' ℓ')
    (thetas : ∃ (Y : GaussianFoundations.Flow) (τ : P₀ → (Y → ℝ) →ₗ[ℝ] ℝ), Summit.Cover.Lies c₀ τ ∧ Summit.Cover.HasThetaClasses c₀ τ) {ρ} (cut : IsCutoff σ ρ) (roof : IsRoof U σ)
    (S) : ∃ 𝓤 ⊆ polar c₀, 𝓤.Countable ∧ ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over}
      (D : Summit.Generic.Scale ℕ (Y.all.rich H)), IsSpecialTest N φ factors ρ c D → HasCovers D c c' c₀ 𝓤 ℓ ℓ' bands.order U σ S
        (((recurrence ramanujan m).solutions (C.q ∘ Fr)).map (.mulLeft ℝ fun y => ρ ((flow C.labels).pos y) ^ factors.length)) := by
  have few := Ideal.finite_factors (I := .span {(N : NumberField.RingOfIntegers (Grand.Fld n))}) (by simp [NeZero.ne])
  obtain ⟨bad, main, sub, big⟩ := ((exists_density abs isTrue frob rank tame satake ramanujan).and ((eventually_ge_atTop S).and (eventually_ge_atTop few.toFinset))).exists
  have level (𝔭 : {𝔭 // 𝔭 ∉ bad}) : ↑N ∉ 𝔭.1.asIdeal := fun m => 𝔭.2 (big (by simpa using m))
  obtain ⟨ψ, mem, ne, plateau, window, low⟩ := roof.exists_under bands.supply
  obtain ⟨u, narrow, own⟩ := Finer.exists_narrow window.1.2 ne plateau
  obtain ⟨Y₀, τ₀, lies, thetas⟩ := thetas
  obtain ⟨𝓤, polar, countable, main⟩ := main C.restricts C.lie (bands.outside (empty_subset bad)) (U := u) (fun _ m => narrow.plateau (bands.supply.profile m)) chains' chains chains' legs above
    above' lies thetas (l := factors) (m := m) family m0 d 2
  refine ⟨𝓤, polar, countable, ?_⟩
  have := bands.countable.2
  filter_upwards [FormsAsCovers.Summit.Robustness.polars_values (main.and (eventually_countable_forall.2 fun 𝔭 =>
    eventually_isTimes family chains rank tame cut bands.supply narrow (64 * (2 + 1)) d (level 𝔭)))] with H main
  rintro X Y D ⟨l, test⟩ K _ _ _ A' _ F O y y' β 𝓡 A nef both
  obtain ⟨⟨main, times⟩, a, χ, test, value⟩ := And.intro (main Y K) (test K)
  obtain ⟨E, uses, dense⟩ := main (R := K) (Y.all.regular H) A rfl nef both
  obtain ⟨V, none⟩ : ∃ V : Tests.Cox.IsomorphismClass (O.axes (Y.all.axes H)) K, ∀ y, Annihilates₂ y V := by
    obtain ⟨E, zero⟩ := CategoryTheory.Limits.HasZeroObject.zero (C := (O.axes (Y.all.axes H)).Mod K)
    refine ⟨Tests.Cox.ob E, fun y => ?_⟩
    rw [Annihilates₂, ((CategoryTheory.ObjectProperty.ι _).map_isZero (zero.of_iso (Tests.Cox.outIso E))).eq_of_src (CategoryTheory.CategoryStruct.id (Tests.Cox.ob E).out.obj) 0]
    exact kills_zero
  obtain ⟨j, leg⟩ := (dense V (fun _ _ => none _) test).1
  have spot := uses.spot j.prime
  have special : (Y.all.cox H).ord (E.spot j.prime).leg ⊓ (Y.all.cox H).ord (E.spot j.prime).leg' = Summit.Cover.special c j.prime := congrArg₂ _ spot.1 spot.2.1
  replace times := times ⟨_, leg.2⟩ test
  obtain ⟨b, norm⟩ := times.left
  refine ⟨_, _, _, E, ⟨j, leg⟩, .of_lies E both.scalar uses.order uses.mild (bands.toGraphs.lies chains'.fixed), uses.order,
    ⟨_, _, (norm.smul l⁻¹).mono fun M k => (congrArg (((Y.all.cox H).sheaves (Y.all.regular H) K).LiesOn · M) special).mp k, fun i Q has on => ?_, fun V tied => ?_⟩, uses.corner, mt (sub ·) leg.2, spot.2.2, ψ, mem, window, own ▸ uses.band ψ mem, fun y => ⟨low y, plateau.2.2.2.1 y⟩⟩
  · exact value _ (level ⟨_, leg.2⟩) i Q has ((congrArg (((Y.all.cox H).sheaves (Y.all.regular H) K).LiesOn · (Tests.Cox.ob Q)) special).mp on)
  obtain ⟨g, cont, solves, has⟩ := (dense V tied test).2
  refine ⟨_, Submodule.smul_mem _ l⁻¹ ⟨g, (FormsAsCovers.Summit.Fibres.holds_onto _ C.surjective).1 solves.holds, rfl⟩, fun φ m w => ?_⟩
  obtain ⟨y, near, s, rep, lim⟩ := (E.system tied).has_mul (J := ⟨j, leg⟩) (reg := Y.all.regular H) (times.congr special) uses.band cont
    ((cut.1.continuous.comp (flow C.labels).continuous_pos).fun_pow _) (fun φ m => has _ φ m σ) m w
  exact ⟨y, near, s, rep, ((lim.const_mul l⁻¹).congr fun _ => by rw [map_smul, smul_eq_mul, mul_div]).trans_eq
    (by rw [← MeasureTheory.integral_const_mul]; simp [mul_left_comm l⁻¹])⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
