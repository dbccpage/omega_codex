import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.UnitPoleReplacement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.ClearingPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.PolesAndEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.CommonModulus
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.TopModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.SolutionBound

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Yoneda Main
open Robustness.Covers (Cvx)

theorem _root_.FormsAsCovers.Summit.Prime.Inner.Folding.IsFraction.mono {B : Prime.Ground} {P ρ : Type} [Limit.Divisors P] {d} {X : Summit.Model P d} {Y : X.Over} {H} {A : B.Tame tripleUltrafilter} [Fintype ρ]
    [DecidableEq ρ] {deg : ρ → Deg H} {R : Inner Y H A} {F : R.Folding deg} {h} {p : R.Poles h} {𝓞 𝓠 x} (k : F.IsFraction p 𝓞 x) (le : 𝓞 ⊆ 𝓠) : F.IsFraction p 𝓠 x :=
  let ⟨i, l, M, f, c, e, u, m, k⟩ := k; ⟨i, l, M, f, c, e, u, le m, k⟩

theorem RegularPieceModule.isThin {P F : Type} [Limit.Divisors P] [OpField F] {d s : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H} [Consts Y.C F] [Serves Y.C F] {Ξ : Exchange Y.C F} {T : NearSectionPair H Ξ}
    {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {K : Products.GradedSubmodules M} {ω o h} {U : Piece N K ω o h s} {j} (Λ : RegularPieceModule U j) (c : B.Cell tripleUltrafilter)
    {S Ψ G g : Deg H} {V θ ε 𝓩} (slim : Λ.inner.IsSlim S Ψ V θ ε) (θ0 : 0 < θ) (cΨ : Cvx Ψ) (cG : Cvx G) (cv : Cvx g) (le : Cvx (S - (G + g)))
    {r : ℕ} (r0 : 0 < r) (each : ∀ Z ∈ 𝓩, (∀ x ≥ (0 : ℝ), ∃ y, (Λ.inner.allPoles N.splits).Mem (x • Z) y) ∧ X.Effective (r • (Ψ.1 - Z.1))) :
    ((Λ.inner.under (.root Y)).twist cv).IsThin N.splits (j.comp (CompatibleModelChange.root Y).j) G 𝓩 V (θ / 2) ε (Λ.inner.twist cv).Loses := by
  have few {a} (k : Cvx a) : Λ.inner.n a ≤ Λ.inner.length a + 1 := by
    rw [Inner.length, Sites.rk_one Λ.R k]; exact (Nat.cast_le.2 (Λ.bed.few k)).trans (Nat.ceil_lt_add_one (QuaternionForms.Mx.rk_nonneg _)).le
  have sound : (Λ.inner.twist cv).IsSound j := ⟨Λ.bed.big,
    fun c e ε p => (Λ.bed.thick c (e + g) ε p).mono fun _ k m a b t x y j => k m _ _ t (by simpa using x) (by rw [y, add_right_comm]) (j.twist cv),
    ⟨Λ.based.1, Λ.based.2, Λ.based.3, fun u j => Λ.based.conj u (j · |>.twist cv)⟩, 1, zero_le_one, fun _ k => (few (Cvx.add k cv)).trans (one_mul _).ge⟩
  exact slim.isThin (π := Λ.inner.allPoles N.splits) θ0 cΨ cG cv le c ((sound.source N.splits).under (.root Y) sound.based.mem)
    (fun _ k => ⟨congrArg QuaternionForms.Mx.rk (Λ.inner.under_one _), few (k.add cv)⟩) (fun _ _ => Inner.rk_mono Λ.regular) r0 each

variable {G : Given} {C : Choices G} {Q H} (F : C.Frame Q H) {A : C.base.counted.Atlas} {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)} {𝔽 : CoverField C.L} [Summit.Closed.IsCover 𝔽]
  {B : Footing C.toScene A 𝔽} {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]

set_option maxHeartbeats 1600000 in
theorem Footing.Flows.exists_spanning {Y : C.top.Over} {i home times} {Φ : Floor (Y := Y.flat) (i := i) H f home 𝔽} (flows : B.Flows times Φ) {z : Zone (Weil C.L) Γ} {rows shared count apart inf ω o h s}
    {M : Y.flat.Mod H} {Z : Products.GradedSubmodules M} (V : Piece (Φ.sites z (rows := rows) (shared := shared) count apart inf) Z ω o h s) (high : Cvx (o - Φ.baseComparison₃.deg 1)) (liftingCondition : IsFed M) :
    ∃ (Ω : Type) (_ : OpField Ω) (φ : Φ.U.F →ₒ Ω) (W : Yoneda.Plane _ φ Φ.baseComparison₃.reserved), Sites.IsSpanning (Φ.sites z count apart inf) W V.Q o :=
  let ⟨_, big, low⟩ := exists_polarisation Φ.base
  Φ.exists_spanning V (by obtain ⟨ρ, pos, _, _, _, _, _, rfl, -⟩ := flows; exact (B.flows ρ pos).2) big low high liftingCondition

variable (C) in
noncomputable def beforeFlow : C.Top → ℝ := C.base.pull (Yoneda.poles (marked C.holds) (1, 1)) ∘ C.place 0

variable (C) in
set_option maxHeartbeats 1600000 in
theorem below_beforeFlow : Strong.Below C.top ((C.fast + C.slow) ∘ C.place 0) (beforeFlow C) := by
  refine ⟨1, (Model.Effective.of_convex (((Summit.Near.Top.lifting C 0).hom.some.isPull.convex ((Strong.convex_half C 0 (-1)).add (Strong.convex_half C 1 (-1)))).add
    ((C.convex_legs.1.add C.convex_legs.2).const_mul (sub_nonneg.2 (Real.log_le_sub_one_of_pos two_pos))))).mono fun q => ?_⟩
  have eq : beforeFlow C q = _ := Total.pull_poles C.target.square.full (1, 1) _
  simp only [one_nsmul, Pi.sub_apply, Function.comp_apply, eq, Total.half_eq]
  dsimp [Choices.fast, Choices.slow]; linarith only

set_option maxHeartbeats 1600000 in
theorem Footing.Flows.beforeFlow {Y : C.top.Over} {i home} {Φ : Floor (Y := Y.flat) (i := i) H f home 𝔽} (flows : B.Flows (fun ρ => (.log (ρ 0), .log (ρ 1))) Φ) :
    (Φ.baseComparison₃.deg (Φ.guest.s.exp⁻¹, Φ.guest.t.exp⁻¹)).1 = beforeFlow C := by
  obtain ⟨ρ, pos, U, Λ, dom, E, line, e, times⟩ := flows
  have z (j) : (0 : ℝ) < ρ j := Rat.cast_pos.2 (pos j)
  rw [(Prod.mk.inj times).1, (Prod.mk.inj times).2, Real.exp_log (z 0), Real.exp_log (z 1)]
  clear times; subst e
  change C.base.pull (Yoneda.poles ((marked (W := C.base.counted) (C.holds.restrict B.le B.𝓣)).flow ρ) ((ρ 0 : ℝ)⁻¹, (ρ 1 : ℝ)⁻¹)) ∘ C.place 0 = _
  rw [poles_flow _ (pos · |>.le), inv_mul_cancel₀ (z 0).ne', inv_mul_cancel₀ (z 1).ne']; rfl

theorem Footing.Flows.below {Y : C.top.Over} {i home} {Φ : Floor (Y := Y.flat) (i := i) H f home 𝔽} (flows : B.Flows (fun ρ => (.log (ρ 0), .log (ρ 1))) Φ) :
    Strong.Below C.top (Term.beforeFlow C) (Φ.baseComparison₃.deg 1) := by
  obtain ⟨r, large⟩ := exists_nat_ge (max Φ.guest.s.exp Φ.guest.t.exp)
  have := Φ.baseComparison₃.nonneg (v := r • (Φ.guest.s.exp⁻¹, Φ.guest.t.exp⁻¹) - 1) (by simpa [Prod.le_def, le_mul_inv_iff₀ (Real.exp_pos _)] using large)
  rw [map_sub, map_nsmul, Submodule.coe_sub, Submodule.coe_smul_of_tower, flows.beforeFlow] at this
  exact ⟨r, .of_nonneg this⟩

variable (B f Γ) in
set_option maxHeartbeats 1600000 in
theorem Job.eventually_isThin {E : Products.Lat.Stage F.frame} {κ₀} (𝒮 : Settled (groundConsts f) κ₀ E) {h : Ends.Ready 𝒮.stage} {ν ν'} (J : Job h ν ν') (pos : J.g.Pos)
    (big : ∀ n, C.top.IsBig (F.frame.deg 1 n)) : ∀ᶠ K : ℝ in atTop, ∃ V, ∃ S ∈ F.frame.𝒰, ∀ ε > 0, ∃ θ > 0, ∀ n ∈ S,
    ∀ {z : Zone (Weil C.L) Γ} {rows shared count apart inf} {κ : Type} [Fintype κ] {t γ D α b k} {i : Op (Far.Const C.L) →ₒ (𝒮.stage.Y n).C} {home : ClosureSquareData i} {Φ : Floor H f home 𝔽}
      (T : J.Data z (rows := rows) (shared := shared) count apart inf κ t γ D α b n Φ) {𝓩} {r : ℕ} {p g : Deg H} (cv : Cvx g), B.Flows (Y := (𝒮.Z n).base) (fun ρ => (.log (ρ 0), .log (ρ 1))) Φ →
      Φ.Fits F.frame z count apart inf k n α (J.β n) J.L.f → (home.ground z count apart).Cell tripleUltrafilter → 0 < r → Cvx p ∧ Cvx (K • F.frame.deg 1 n - (p + g)) →
      (∀ Z ∈ 𝓩, (∀ x ≥ (0 : ℝ), ∃ y, (T.bed.inner.allPoles (Φ.sites z count apart inf).splits).Mem (x • Z) y) ∧ C.top.Effective (r • (beforeFlow C - Z.1))) →
      ∃ L, ((T.bed.inner.under (.root _)).twist cv).IsThin (Φ.sites z count apart inf).splits (((emb (Bunch (𝒮.stage.Y n).C) (Op home.Ω)).comp Bunch.incl).comp (CompatibleModelChange.root _).j) p 𝓩 V θ ε L := by
  refine (J.eventually_isSlim pos big f 𝔽).mono fun K => .imp fun V => .imp fun S => .imp_right fun all ε ε0 => ?_
  obtain ⟨θ, θ0, all⟩ := all ε ε0
  refine ⟨_, half_pos θ0, ?_⟩
  intro n mem z rows shared count apart inf κ _ t γ D α b k i home Φ T 𝓩 r p g cv flows fits c r0 le each
  have spans := flows.exists_spanning T.V T.high (isFed (((𝒮.stage.pow ν').pow ν).isTame.regular n))
  choose _ _ _ _ spans using spans
  exact ⟨_, T.bed.isThin c (all n mem T fits spans.pencils) θ0 (Φ.baseComparison₃.isConvex (Prod.mk_le_mk.2 ⟨by positivity, by positivity⟩)) le.1 cv le.2 r0
    (by rw [flows.beforeFlow]; exact each)⟩

variable (f 𝔽 Γ) in
set_option maxHeartbeats 1600000 in
theorem eventually_cleared (K : ℕ → ℕ) {t : ℚ≥0} (t0 : 0 < t) {o : ℕ → C.Top → ℝ} (low : ∀ L, Strong.Below C.top ((C.fast + C.slow) ∘ C.place 0) (o L)) : ∀ᶠ n in F.frame.𝒰,
    ∀ {z : Zone (Weil C.L) Γ} {rows shared count apart inf α β k} {Y : C.top.Over} {i : Op (Far.Const C.L) →ₒ Y.C} {home : ClosureSquareData i} {Φ : Floor H f home 𝔽}, α < (β + 1) ^ 3 → β ≤ K (F.L n) →
      Φ.Fits F.frame z (rows := rows) (shared := shared) count apart inf k n α β t → C.top.Effective ((Φ.baseComparison₃.deg 1).1 - o (F.L n)) := by
  choose r eff using low
  have u0 := legUnit_pos; replace t0 : (0 : ℝ) < t := mod_cast t0
  have late {x : ℝ} (z : 0 < x) : ∀ᶠ n in F.frame.𝒰, (K (F.L n) + 1) ^ 3 * r (F.L n) ≤ x * F.N n :=
    F.lim.eventually (p := fun y => (K y.1 + 1) ^ 3 * r y.1 ≤ x * y.2) (eventually_curry_iff.2 (.of_forall fun L => (tendsto_id.const_mul_atTop z).eventually_ge_atTop ((K L + 1) ^ 3 * r L)))
  filter_upwards [late u0, late (mul_pos t0 u0), F.between.1.eventually_le_const one_pos] with n slow fast less z rows shared count apart inf α β k Y i home Φ lt le s
  replace less := (div_le_one (F.pos n).2.1).1 less
  replace slow : r (F.L n) ≤ (α + 1 : ℝ)⁻¹ * (legUnit * ⌈Real.exp (F.L n / 9)⌉₊ * F.N n) := (le_inv_mul_iff₀ (by positivity)).2 <| by
    have := (F.pos n).1
    grw [show (α + 1 : ℝ) ≤ (β + 1) ^ 3 from mod_cast lt, le, slow, ← Nat.one_le_ceil_iff.2 (Real.exp_pos _), Nat.cast_one, mul_one]
  replace fast : r (F.L n) ≤ (β + 1 : ℝ)⁻¹ * (t * legUnit * F.N' n) := (le_inv_mul_iff₀ (by positivity)).2 <| by
    grw [le, ← less, ← fast]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by simp) three_ne_zero) (Nat.cast_nonneg _)
  have sum : s.Λ ((1 : ℕ), (1 : ℕ)) = (α + 1 : ℝ)⁻¹ • F.frame.slow.deg n + (β + 1 : ℝ)⁻¹ • F.frame.deg (Products.Lat.Dir.fast.by t) n := by
    rw [← s.slow, ← s.fast, inv_smul_smul₀ (by positivity), inv_smul_smul₀ (by positivity), ← map_add]; simp
  have flat := (s.same 1 1).2.2
  rw [sum, Nat.cast_one, show Φ.baseComparison₃.legs true (1, 1) = Φ.baseComparison₃.deg 1 from rfl] at flat
  generalize Φ.baseComparison₃.deg 1 = v at flat
  refine ((eff (F.L n)).add (.of_convex (flat.add ((C.convex_legs.1.const_mul (sub_nonneg.2 fast)).add (C.convex_legs.2.const_mul (sub_nonneg.2 slow)))))).mono fun q => le_of_eq ?_
  simp only [Products.Lat.Frame.deg_by, Products.Lat.Frame.dir, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower, F.fast, F.slow]
  simp [NNRat.smul_def]; ring

variable (B f Γ) in
set_option maxHeartbeats 1600000 in
theorem Job.eventually_polar {E : Products.Lat.Stage F.frame} {κ₀} (𝒮 : Settled (groundConsts f) κ₀ E) {h : Ends.Ready 𝒮.stage} {ν ν'} (J : Job h ν ν')
    (slow : ∃ K : ℕ → ℕ, ∀ n, J.β n ≤ K (F.L n)) {few : ℕ} {Z : ℕ → Fin few → Deg H} (low : ∀ L i, Strong.Below C.top (beforeFlow C) (Z L i)) :
    ∀ᶠ n in F.frame.𝒰, ∀ {z : Zone (Weil C.L) Γ} {rows shared count apart inf} {κ : Type} [Fintype κ] {θ γ D steps b divides times} {i : Op (Far.Const C.L) →ₒ (𝒮.stage.Y n).C}
      {home : ClosureSquareData i} {Φ : Floor H f home 𝔽} (T : J.Data z (rows := rows) (shared := shared) count apart inf κ θ γ D steps b n Φ) {letters k t η α r} {a : Fin few → _},
      B.Flows (Y := (𝒮.Z n).base) times Φ → Φ.Fits F.frame z count apart inf divides n steps (J.β n) J.L.f → shared.Infinite ∧ few + few ≤ letters ∧ 0 ≤ η ∧ steps < (J.β n + 1) ^ 3 →
      (∀ i, (T.V.G.under (.root _)).IsFraction (T.V.poles.under (.root _)) {0, Z (F.L n) i} (a i) ∧ Lies (rows ∪ shared) (a i)) →
      Prime.Decide (home.tame z count apart) (fun _ : Unit => T.V.plain T.V.poles) t (fun _ => a) (2 * η) α k {()} r →
      ∃ a : Fin letters → _, (∀ i, a i ∈ T.V.letters T.V.poles ∧ Lies (rows ∪ shared) (a i)) ∧
        Prime.Decide (home.tame z count apart) (fun _ : Unit => T.V.plain T.V.poles) t (fun _ => a) η α k {()} r := by
  obtain ⟨K, slow⟩ := slow
  filter_upwards [eventually_all.2 fun i => eventually_cleared F f 𝔽 Γ K J.legs.2.2 ((below_beforeFlow C).trans <| low · i)] with n eff
  intro z rows shared count apart inf κ _ θ γ D steps b divides times i home Φ T letters k t η α r a flows fits ⟨many, le, η0, lt⟩ each decide
  have spans := flows.exists_spanning T.V T.high (isFed (((𝒮.stage.pow ν').pow ν).isTame.regular n))
  choose _ _ _ _ spans using spans
  refine T.V.exists_polar_letters (p := T.V.poles) (𝓞 := {u : Deg H | C.top.Effective (Φ.baseComparison₃.deg 1 - u).1}) spans T.fair.unit (·.2.1) many (fun _ => id) le
    (fun i => (each i).imp_left fun k => (Inner.Folding.IsFraction.of_under _ k).mono ?_) @decide η0
  rintro _ (rfl | rfl)
  exacts [show C.top.Effective _ from (sub_zero (Φ.baseComparison₃.deg 1)).symm ▸ .of_nonneg (Φ.baseComparison₃.nonneg zero_le_one), eff i lt (slow n) fits]

end FormsAsCovers.Summit.Prime.Term
