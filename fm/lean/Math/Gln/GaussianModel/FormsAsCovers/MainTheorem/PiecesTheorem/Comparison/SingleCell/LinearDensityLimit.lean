import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Densities.RoundTestDensities
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.TotalSpaceBands
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.LinearDensityMean
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.OrdinaryBoxes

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
variable {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Grand.Arith L] {Z : GaussianFoundations.Flow} {V : GaussianFoundations.Integers.Cover (Grand.thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels V (Grand.Fld n)}
  {Fr : GaussianFoundations.Ideles.DegOne (Grand.Fld n) → flow Λ} {α : Place (Grand.Fld n) → Fin (frank n) → ℂ} {φ : RamanujanBound.Cusp.GA (frank n) (Grand.Fld n) → ℂ}

def HasLinearDensities (D : Summit.Generic.Scale ℕ (Y.all.rich H)) (c : P → Chain (Graph.base n)) [HasPlainBands c] (c' : P' → Chain (Graph.base n)) (c₀ : P₀ → Chain (Graph.base n))
    (𝓤 : Set (P₀ → ℝ)) (ℓ : (P₀ → ℝ) →ₗ[ℝ] P → ℝ) (ℓ' : (P₀ → ℝ) →ₗ[ℝ] P' → ℝ) (τ : P' → (W → ℝ) →ₗ[ℝ] ℝ) (U : ℝ → ℝ) (σ : ℝ)
    (S : Finset (Place (Grand.Fld n))) (𝒮 : Submodule ℝ (W → ℝ)) (cut : W → ℝ) (lin : (Deg H → ℝ) →ₗ[ℝ] W → ℝ) : Prop :=
  ∀ (K : Type) [Ring K] [Algebra ℚ K] [BigLength K] {A' : Type} [Ring A'] {F : Tests.Filtration (convex P') 2 A'}
  {O : Finer.Over (Y.all.deg H)} {y y'} {α : Acts F (Finer.fast c') (Finer.slow c') O (Y.all.cox H) y y'} {𝓡} (A : Language.Rich (O.axes (Y.all.axes H))), A.nef = (Y.all.cox H).nef →
  Both c c' c₀ 𝓤 ℓ ℓ' α 𝓡 → ∃ (ι : Type) (𝓑 : Period.Boxes (Grand.Fld n) W ι) (𝒯 : _) (C : Finer.Cover K α A 𝓡 𝓑 𝒯) (j : ι), C.IsFull ∧ C.order = τ ∧ HasLinear C D j (1 / 32) σ 𝒮 cut lin ∧
    (∀ p, Finer.fast c' p = 0 → 0 < Finer.slow c' p → zeros C.Ω p = 0) ∧ 𝓑.prime j ∉ S ∧ IsWide c (𝓑.prime j) (C.spot (𝓑.prime j)).wide ∧
    ∃ ψ ∈ 𝒯, Window (1 / 32) σ ψ ∧ (C.band ψ).1 = roofBand 2 U c ∧ ∀ y, ψ y ∈ Set.Icc (U (W.pos y) - 1) (U (W.pos y))

theorem HasLinearDensities.congr {D : Summit.Generic.Scale ℕ (Y.all.rich H)} {c : P → Chain (Graph.base n)} [HasPlainBands c] {c' : P' → _} {c₀ : P₀ → _} {W : GaussianFoundations.Flow} {𝓤 ℓ ℓ₁ ℓ' U σ S cut lin}
    {τ : P' → (W → ℝ) →ₗ[ℝ] ℝ} {𝒮} (h : HasLinearDensities D c c' c₀ 𝓤 ℓ ℓ' τ U σ S 𝒮 cut lin) (e : ∀ E g, InClass c₀ E g → ℓ E = ℓ₁ E) : HasLinearDensities D c c' c₀ 𝓤 ℓ₁ ℓ' τ U σ S 𝒮 cut lin := by
  intro K _ _ _ A' _ F O y y' β 𝓡 A nef both
  apply h <;> first | exact nef | exact ⟨both.1, both.2, fun x m k => both.3 x m (k.trans (e _ _ x))⟩

variable (N) in
def IsLinearTest (φ : RamanujanBound.Cusp.GA (frank n) (Grand.Fld n) → ℂ) (l : List ((P → Graph.Pair n) × ℂ)) (ρ : ℝ → ℝ) (c : P → Chain (Graph.base n)) (lines : List (P → ℝ)) (x : ℝ)
    (Λ : Module.End ℝ (Deg H → ℝ)) (D : Summit.Generic.Scale ℕ (Y.all.rich H)) : Prop := ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
  letI T := (Y.all.cox H).sheaves (Y.all.regular H) R
  ∃ a b χ, T.IsTest (fun _ => True) a χ ∧ (∀ M, Summit.Near.hilbertOf (T := T) H χ M = Λ (Tests.Cox.IsomorphismClass.out M).obj.chi) ∧ T.IsTest (fun _ => True) b (T.op (Fibres.points lines) χ) ∧
    ∀ 𝔭 : Place (Grand.Fld n), ↑N ∉ 𝔭.asIdeal → ∀ i (Q : (Y.all.axes H).Mod R), (D.κ i).Has (D.h i) Q → T.LiesOn (Summit.Cover.special c 𝔭) (Tests.Cox.ob Q) →
      D.t Q = x⁻¹ * weightTestProduct N φ l (Summit.Cover.special c 𝔭) ρ T (T.op (Fibres.points lines) χ) (Tests.Cox.ob Q)

variable (d) in
set_option maxHeartbeats 3200000 in
theorem exists_linears (abs : LanglandsGroupTheory.IsAbsolute V) (isTrue : Λ.IsTrue (Period.Fast.ordinary L n)) (frob : Close.AreFrobenius Λ Fr) (rank : 2 ≤ frank n) (tame : Tests.Cusp.IsTame N φ)
    (satake : ∀ᶠ v in cofinite, RamanujanBound.Statement.HasSatake v φ (α v)) (ramanujan : ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1) {m} :
    ∀ᶠ bad in atTop, ∀ {factors : List ((P → Graph.Pair n) × ℂ)}, factors.length ≤ m → ∀ (C : LieCover Λ) {L' : GaussianFoundations.Lin} [GaussianFoundations.World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L']
      {R : GaussianFoundations.Integers.Realisation C.cover L'} {c'} (bands : BandsOnBase (P := P') (n := Graph.base n) R C.labels bad c') {c : P → Chain (Graph.base n)} [HasPlainBands c],
      (∀ x ∈ factors, Infinity.True.IsFamily x.1 ∧ ∀ p, (x.1 p).det = c p) → Graph.IsChains c → Graph.IsChains c' → ∀ {c₀ : P₀ → _} {ℓ ℓ'},
      (∀ 𝔭, InClass c₀ (Summit.Cover.leg c₀ 𝔭) (Graph.step 𝔭, 0)) → IsAbove c₀ c ℓ → IsAbove c₀ c' ℓ' →
    ∀ {τ₀ : P₀ → (flow C.labels → ℝ) →ₗ[ℝ] ℝ}, Summit.Cover.Lies c₀ τ₀ → Summit.Cover.HasThetaClasses c₀ τ₀ →
    ∀ {top : Period.Base ((FormsAsCovers.Cover.boxes (n := Graph.base n) R C.labels).only bands.legs) (Period.total P) bands.profiles} {τ}, FormsAsCovers.Cover.GraphMeasures.HasOrders c τ top →
      Fibres.HasDegrees top (Finer.slow c) → (∀ p, (c p).z = 0 → ∀ θ ∈ Summit.Cover.mild _, τ p θ = ℓ (τ₀ · θ) p) →
      (∀ p, (c' p).z = 0 → ∀ θ ∈ Summit.Cover.mild _, bands.order p θ = ℓ' (τ₀ · θ) p) →
      (∀ J, ∃ f, InClass c₀ f (1, 0) ∧ top.fibre J = ℓ f ∧ bands.fibre J = ℓ' f) → letI 𝒮 := (recurrence ramanujan m).solutions (C.q ∘ Fr)
    ∀ {lines δ}, IsRule (n := n) N d φ top factors lines 𝒮 δ → ∀ {σ U ρ}, IsCutoff σ ρ → IsRoof U σ → ∃ 𝓤 ⊆ polar c₀, 𝓤.Countable ∧ ∀ᶠ H in polars P,
      ∀ {X : Summit.Model P d} {Y : X.Over} (D : Summit.Generic.Scale ℕ (Y.all.rich H)) {x T}, IsLinearTest N φ factors ρ c lines x T D →
        HasLinearDensities D c c' c₀ 𝓤 ℓ ℓ' bands.order U σ bad 𝒮 (fun y => x⁻¹ * ρ ((flow C.labels).pos y) ^ factors.length) (δ H ∘ₗ T) := by
  have few := Ideal.finite_factors (I := .span {(N : NumberField.RingOfIntegers (Grand.Fld n))}) (by simp [NeZero.ne])
  filter_upwards [exists_lowDensity abs isTrue frob rank tame satake ramanujan, eventually_ge_atTop few.toFinset]
  intro bad main big factors m0 C L' _ _ _ R c' bands c _ family chains chains' c₀ ℓ ℓ' legs above above' τ₀ lies thetas top τ orders degrees pull pull' fibres lines δ rule σ U ρ cut roof
  have level (𝔭 : {𝔭 // 𝔭 ∉ bad}) : ↑N ∉ 𝔭.1.asIdeal := fun m => 𝔭.2 (big (by simpa using m))
  obtain ⟨ψ, mem, ne, plateau, window, low⟩ := roof.exists_under bands.supply
  obtain ⟨u, narrow, own⟩ := Finer.exists_narrow window.1.2 ne plateau
  obtain ⟨𝓤, polar, countable, main⟩ := main C.restricts C.lie bands (U := u) (fun _ m => narrow.plateau (bands.supply.profile m)) chains' chains chains' legs above
    above' lies thetas (l := factors) (m := m) family m0 d 2
  choose f cls below beside using fibres
  choose 𝓥 polar' count ordinary using fun i : bands.legs × bands.profiles => exists_ordinary lies thetas above' pull' chains above orders degrees pull i.1 (cls i.1) (below i.1) i.2.2
  have := bands.countable.2; have := bands.countable.1.to_subtype
  refine ⟨𝓤 ∪ ⋃ i, 𝓥 i, Set.union_subset polar (Set.iUnion_subset polar'), countable.union (Set.countable_iUnion count), ?_⟩
  filter_upwards [FormsAsCovers.Summit.Robustness.polars_values (main.and (eventually_countable_forall.2 fun 𝔭 =>
    eventually_isTimes family chains rank tame cut bands.supply narrow (64 * (2 + 1)) d (level 𝔭))),
    FormsAsCovers.Summit.Robustness.polars_values (rule.density.and (eventually_theories_of_rich (eventually_countable_forall.2 ordinary)))] with H main more
  intro X Y D l T test K _ _ _ A' _ F O y y' β 𝓡 A nef both
  obtain ⟨⟨main, times⟩, ⟨linear, ordinary⟩, _, a, χ, plain, hilbert, test, value⟩ := And.intro (main Y K) (And.intro (more Y K) (test K))
  obtain ⟨E, uses, dense⟩ := main (R := K) (Y.all.regular H) A rfl nef ⟨both.1, both.2, fun x m => both.3 x (.inl m)⟩
  obtain ⟨V, none⟩ : ∃ V : Tests.Cox.IsomorphismClass (O.axes (Y.all.axes H)) K, ∀ y, Annihilates₂ y V := by
    obtain ⟨E, zero⟩ := CategoryTheory.Limits.HasZeroObject.zero (C := (O.axes (Y.all.axes H)).Mod K)
    refine ⟨Tests.Cox.ob E, fun y => ?_⟩
    rw [Annihilates₂, ((CategoryTheory.ObjectProperty.ι _).map_isZero (zero.of_iso (Tests.Cox.outIso E))).eq_of_src (CategoryTheory.CategoryStruct.id (Tests.Cox.ob E).out.obj) 0]
    exact kills_zero
  obtain ⟨j, leg⟩ := (dense V (fun _ _ => none _) test).1
  have spot := uses.spot j.prime
  have special : (Y.all.cox H).ord (E.spot j.prime).leg ⊓ (Y.all.cox H).ord (E.spot j.prime).leg' = Summit.Cover.special c j.prime := congrArg₂ _ spot.1 spot.2.1
  replace times := times ⟨_, bands.good j leg⟩ test
  obtain ⟨⟨b, norm⟩, b₀, norm₀⟩ := And.intro times.left times.right
  choose! g cont solves has using fun V tied => (dense V tied test).2
  refine ⟨_, _, _, E, ⟨j, leg⟩, .of_lies E both.scalar uses.order uses.mild bands.lies, uses.order,
    ⟨fun _ => rule.mem _ _, _, _, (norm.smul l⁻¹).mono fun M k => (congrArg (((Y.all.cox H).sheaves (Y.all.regular H) K).LiesOn · M) special).mp k, fun i Q has on => ?_, g,
      fun V tied => ⟨(FormsAsCovers.Summit.Fibres.holds_onto _ C.surjective).1 (solves V tied).holds, fun φ m w => ?_⟩, fun θ m w h ν am lim μ ε pos => ?_⟩,
    uses.corner, bands.good j leg, spot.2.2, ψ, mem, window, own ▸ uses.band ψ mem, fun y => ⟨low y, plateau.2.2.2.1 y⟩⟩
  · exact value _ (level ⟨_, bands.good j leg⟩) i Q has ((congrArg (((Y.all.cox H).sheaves (Y.all.regular H) K).LiesOn · (Tests.Cox.ob Q)) special).mp on)
  · obtain ⟨y, near, s, rep, lim⟩ := (E.system tied).has_mul (J := ⟨j, leg⟩) (reg := Y.all.regular H) (times.congr special) uses.band (cont V tied)
      ((cut.1.continuous.comp (flow C.labels).continuous_pos).fun_pow _) (fun φ m => has V tied _ φ m σ) m w
    exact ⟨y, near, s, rep, ((lim.const_mul l⁻¹).congr fun _ => by rw [map_smul, smul_eq_mul, mul_div]).trans_eq
      (by rw [← MeasureTheory.integral_const_mul]; simp [mul_left_comm l⁻¹, mul_assoc])⟩
  have same : top.special j.prime = Summit.Cover.special c j.prime := congr($(orders.legs.1) j.prime ⊓ $(orders.legs.2) j.prime)
  refine (ordinary (⟨j, leg⟩, ⟨θ, m⟩) (Y.all.regular H) E rfl both (fun _ k => .inr (Set.mem_iUnion_of_mem _ k)) uses (beside _) (U := sections β) am lim
    (fun g p => .inl ⟨_, ⟨g, 1, Y.all.one p, isUnit_one, rfl⟩, (ite_eq_left p).symm⟩) μ b₀ ε pos).mono fun p near V light => ?_
  have eq := (linear (H := H) (Submodule.ext fun _ => (Tests.Cox.mem_div _).trans ⟨fun ⟨g, e⟩ => e ▸ g.2, fun m => ⟨⟨_, m⟩, rfl⟩⟩) plain
    (light.isSteady (am.add (nsmul_mem (nef.ge (Set.mem_of_eq_of_mem (s := (Period.total P).Convex) both.poles.1
      (FormsAsCovers.Period.Plain.leg_convex chains.fixed (unit_fast chains) j.prime).2.2)) _)) lim fun s m => .inl ⟨s, m, rfl⟩)).2.eq
    ⟨j, leg⟩ trivial θ m σ ⟨w.1, (w.near · |>.trans (by norm_num))⟩
  rw [hilbert] at eq; erw [same] at eq
  exact (congrArg (|_ - ·|) eq).ge.trans (near light (by erw [same]; exact norm₀) (has _ light.tied _ θ m σ w))

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
