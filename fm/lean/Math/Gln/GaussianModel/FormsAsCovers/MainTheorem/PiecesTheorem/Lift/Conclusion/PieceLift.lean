import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.ThreeTestsExist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.KernelRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.TestCondition

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset Summit.Prime.Strong Robustness Robustness.Ranks Fibres NumberField Generic
open FormsAsCovers.Tests.Cox (IsomorphismClass.out)
open GaussianFoundations.Laurent (Op)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Generic (kind reach PullbackFormula Sums SeesOnly)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (groundMap)
open FormsAsCovers.Summit.Far.Lift (numbers huge)
open FormsAsCovers.Shear (tw twAdd twZero)
open Split (nef_of)


local notation "Cvx" => Grand.Limit.IsConvex

open Yoneda GaussianFoundations GaussianFoundations.Laurent Grand.Variety in
set_option maxHeartbeats 800000 in
theorem _root_.FormsAsCovers.Summit.Prime.Term.Piece.exists_cut {P F : Type} [Divisors P] [OpField F] {d} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H} [Consts Y.C F] [Serves Y.C F]
    {𝕊 : Yoneda.Exchange Y.C F} {𝕋 : NearSectionPair H 𝕊} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites 𝕋 A} {M : Y.Mod H} {U : Products.GradedSubmodules M} {w o h s} (V : Term.Piece N U w o h s) (b : Bool) :
    ∃ cut, #cut = cond b 0 d + 1 ∧ IsCut V.G cut (V.row b) ∧ ∀ i ∈ cut, w.deg d h i = b.toNat • w.q • h := by
  have inj : (w.edge d b).Injective := w.edge_injective b
  have key {a b : Finset (Fin (d + 1)) × w.Idx → Deg H} (e : a = b) (G : V.inner.Folding a) {s x} (k : IsCut (e ▸ G : V.inner.Folding b) s x) : IsCut G s x := by subst e; exact k
  refine ⟨univ.map ⟨_, inj⟩, by simp, key (w.deg_eq (d := d) h) V.G ⟨Ends.cut (w.edge d b), rfl, (Term.cut_eq inj).trans (by simp)⟩,
    forall_mem_map.2 fun _ _ => ?_⟩
  cases b <;> simp [Term.Windows.edge, Term.Windows.deg, Term.Windows.first, Term.Windows.stride]

variable (d : ℕ) [NeZero d] (n L : ℕ) [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero L] [NeZero n]

variable {n L} in
set_option maxHeartbeats 800000 in
theorem eventually_finite {P : Type} [Divisors P] {Z φ σ} {pr : P → Graph.Pair n} (Φ : PullbackFormula (N := L) Z pr φ σ) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {z W u : Deg H} {N : ℝ} {l : List (P → ℝ)}
    {t : Generic.Test (X.self.all.axes H)}, letI ξ := (Fibres.points l).rename ((N : ℝ) • ·); W.1 = Z → Cvx z.1 → 0 ≤ z.1 → SeesOnly X.self z (sharp pr) → Spans u N l → Cvx u.1 →
      (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Sums X.self z Φ.1 ξ (t (R := R))) → ∃ L, Strong.IsFinite X.self L Φ ξ z W t := by
  filter_upwards [natural_of_any d Φ, Φ.within.comap Deg] with H natural within X z W u N l t supportCondition cz pz sees spans cv sums
  obtain ⟨⟨⟨L, bounded⟩, natural⟩, v, -, eq⟩ := And.intro (natural (Y := X.self) (t := t) supportCondition cz pz sees sums) (spans.exists_vars (X := X) cv)
  exact ⟨L, within, by rw [eq]; exact MvPolynomial.mem_supported.2 fun _ m => let ⟨i, _, e⟩ := MvPolynomial.mem_vars_rename _ _ m; e ▸ (v i).2,
    ⟨cz, pz⟩, supportCondition, sums, bounded, natural⟩

open Yoneda GaussianFoundations GaussianFoundations.Laurent Grand.Variety in
set_option maxHeartbeats 6400000 in
theorem exists_whole (K₁ : ℕ) : ∃ b K o T q J : ℕ, K₁ ≤ K ∧ 0 < J ∧ ∀ K₀ ≥ Generic.reach d, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Rays.lag d + (d + 2) ∣ N →
    ∃ j > 0, ∃ (rim r₀ : ℕ) (G₀ : ℝ), ∀ ℓ ≥ (0 : ℝ), ∀ α > 0, ∃ r T₁ : ℕ, ∃ γ₁ > 0, ∀ γ ∈ Set.Icc 0 1, ∀ L₁, ∀ L₀ > (0 : ℝ), ∀ k ≥ (0 : ℝ), ∀ x₀ B₃ ε₀ : ℝ, ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0,
    ∀ ρ₂ > 0, ∀ᶠ δ₂ in 𝓝[>] 0,
    ∀ {P : Type} [Divisors P] {Z φ ψ σ σ'} {pr pr' : P → Graph.Pair n} (Φ₁ : PullbackFormula (N := L) Z pr φ σ) (Φ₂ : PullbackFormula (N := L) Z pr' ψ σ'), ∀ᶠ H in polars P, ∀ {F ι : Type} [OpField F] [Countable ι]
      {X : Summit.Model P d} {Y : X.Over} [Consts Y.C F] [Serves Y.C F] {𝕊 : Yoneda.Exchange Y.C F} {𝕋 : NearSectionPair H 𝕊} {B : Ground} {A : B.Tame tripleUltrafilter} {𝒩 : Sites 𝕋 A} {M : Y.Mod H}
      {U : Products.GradedSubmodules M} {w o₁ h size} {V : Term.Piece 𝒩 U w o₁ h size} {f} {Λ : Term.RegularPieceModule V f} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {aim : Λ.AdaptedRay N}
      {p row W₀ C l ε₁ E C₁} (test : (V.tuple p).Test (𝒮 := tripleUltrafilter) C₁) (ours : aim.PieceTestData p row W₀ K₀ C l ε₁ E test.t) (O : Frame (V.tuple p)) {ξ L₂ t s τ B₂ ε x 𝓑 sec} {ω : Term.Terms P} {a : ℕ}
      {z W g g₀ v e y W' : Deg H} {S : Setting p z W aim.Θ.Φ g J} {𝒰 : Ultrafilter ι} {π} (map : 𝒰.map π = tripleUltrafilter) (c : B.Cell 𝒰) {cut : Bool → Finset _} {ends : Bool → Deg H} {u₁ val u e₁ e₂ e₃},
      letI I : Sizes := ⟨o, T, q, K, δ⟩; letI long := aim.Θ.𝔹.h + e; letI g₁ := g₀ + (Rays.lag d + (2 * d + 3)) • e
      B.SplitsAt 𝒰 → Λ.inner.IsLean 𝓑 → ours.IsLargeOrder Φ₁ ξ g₀ x ω → (ω.L₀ = L₀ ∧ ω.γ = γ ∧ ω.L = L₁) ∧ y.1 ∈ ω.𝓦 ∧ ω.a ≤ a →
      (0 < E ∧ x ∈ Set.Icc 0 x₀ ∧ |ε| ≤ ε₀) ∧ (K₀ + 2 * d + 2 ≤ W₀ ∧ K₀ + 2 * d + 2 ≤ a) ∧ j ≤ W₀ → aim.Θ.𝔹.h = (Rays.lag d + (d + 2)) • v → Cvx e.1 ∧ 0 ≤ e.1 ∧ Cvx (e.1 - ω.D) →
      Dom (X.self.all.rich H) (k • long) g₁ → Strong.IsFinite X.self L₂ Φ₁ ξ aim.Θ.z aim.Θ.W t → HasFull X aim.Θ.z aim.Θ.W long t L₀ →
      TestTriple X Φ₁ Φ₂ aim.Θ.z W long g (shifted t g₁) s τ (L₀ * cost d k) B₂ B₃ → huge d * |ε| * B₂ ≤ 1 → (∀ s ∈ injective X.self H, S.T.ev s ∈ injective X.self H) →
      aim.Θ.W = W ∧ aim.Θ.z ≤ z ∧ Cvx (aim.Θ.Φ - aim.Θ.z).1 → (∀ m, S.D.n' m = (b + 1) * S.D.n m ∧ S.D.n' m ≤ aim.Θ.β * (m + 1) ∧ S.D.w m + 1 = N * (aim.Θ.β * (m + 1))) →
      (∀ b, IsCut V.G (cut b) (O.row b) ∧ ∀ i ∈ cut b, w.deg d h i = ends b) → Rays.Edge.HasTinyBoundary X aim.Θ.𝔹.h aim.Θ.Φ (T₁ * a) y →
      Rays.Edge.Divided V.inner aim.Θ.𝔹.h (j • aim.Θ.𝔹.h + ours.S.o) T₁ γ₁ y W' sec → (∀ i, S.Sees { I with δ := δ₂ } false g (ends i) g (d + (numbers d).o)) →
      S.Sees I true (long + g) ours.S.o long (Generic.reach d) →
      (∀ Θ : Ray X.self H N, Same (X.self.all.axes H) Θ.𝔹 → Θ.𝔹.h = long ∧ Θ.z = aim.Θ.z ∧ Θ.W = aim.Θ.W ∧ Θ.β = aim.Θ.β →
        BracketHypotheses I ours.S.o aim.Θ Θ S K₀ (Rays.lag d) j rim (r₀, r) v e W' sec ℓ ∧
          TestValueConditions Θ S (c.along π map) I δ₂ (shifted t g₁) s τ ours.S.o ends ρ ρ₂ u₁ val u e₁ e₂ e₃) →
      ∃ (c' : B.Cell 𝒰) (Z : _), c.Embeds c' ∧ (V.tuple p).IsLift c' map Z ∧ letI y (b) := #(cut b) * (Interior.rank V.inner (ends b) (ends b) - S.length ε (ends b) (val b) / (2 * (d + 1)))
        |O.tilt (c'.along π map) (Ground.Cell.limit Z) - (y true - O.l * y false)| ≤ (#(cut true) + 4 * #(cut false)) * 
          ((ρ₂ + |ε| * (B₂ * ((Scale.slack d + 1) * ρ₂) + e₂) / huge d) / (2 * (d + 1))) ∧
        E * test.t (c'.along π map) ⊥ Z + x * ((∑ k, ((numbers d).z k).re * u₁ k + ε * u - (weightNorm d * e₁ + |ε| * e₃)) / (huge d * (2 * (d + 1)))) ≤
          E * test.t (c'.along π map) ⊥ ⊤ + G₀ * (γ * ℓ) + 3 * α := by
  obtain ⟨o₁, b, w₁, e₀, C₀, one, joined⟩ := exists_joined d n L
  obtain ⟨K, o, T, q, J, sizes, large, -, lift⟩ := exists_lift_le d o₁ w₁ (e₀ + Generic.reach d + K₁) one
  obtain ⟨C₂, C0, joined⟩ := joined sizes (by omega)
  refine ⟨b, K, o, T, q, J, by omega, by have := reach_pos d; omega, fun K₀ big => (Term.eventually_long d K₀).mono fun N long _ dvd => ?_⟩
  obtain ⟨j, j0, rim, r₀, G₀, -, lift⟩ := lift K₀ (K₀ + 2 * d + 2) (Rays.lag d) N N (by omega)
  refine ⟨j, j0, rim, r₀, G₀ + (K₀ + 2 * d + 2 : ℕ) + (18 * K₀ ^ 2 + 1), fun ℓ ℓ0 α α0 => ?_⟩
  obtain ⟨r, T₁, γ₁, pos, lift⟩ := lift ℓ ℓ0 α α0
  refine ⟨r, T₁, γ₁, pos, fun γ γ0 L₁ L₀ L0 k k0 x₀ B₃ ε₀ => ?_⟩
  have l0 := mul_pos L0 (cost_twist_constant_pos d k); have h0 := Far.Lift.huge_pos (r := d)
  obtain ⟨κ, heavy⟩ := exists_gt (firstNorm d (L₀ * cost d k) B₃ ε₀)
  have κ0 := l0.trans (sup_lt_iff.1 heavy).1
  have tiny (x : ℝ) {y : ℝ} (p : 0 < y) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), x * δ ≤ y :=
    (((continuous_const_mul x).tendsto' 0 0 (mul_zero x)).mono_left nhdsWithin_le_nhds).eventually_le_const p
  obtain ⟨u, eu⟩ : ∃ u, u = (κ + (weightNorm d * (cost d (d + (numbers d).o) * (L₀ * cost d k)) + ε₀ * B₃) * |Scale.slack d + 1| / huge d) / (2 * (d + 1)) := ⟨_, rfl⟩
  filter_upwards [eventually_mem_nhdsWithin, tiny (x₀ * |u|) α0] with ρ (ρ0 : 0 < ρ) small
  filter_upwards [eventually_mem_nhdsWithin.and (tiny C₂ ρ0), lift γ γ0 (18 * K₀ ^ 2 + 1) L₁ (x₀ * (L₀ * cost d k)) ρ ρ0] with δ first lift ρ₂ pos
  filter_upwards [eventually_mem_nhdsWithin.and (tiny C₂ pos), lift ρ₂ pos] with δ₂ second lift P _ Z _ _ _ _ pr pr' Φ₁ Φ₂
  filter_upwards [joined Φ₁ Φ₂, Link.sums_unique d Φ₁] with H joined unique
  intro F ι _ _ X Y _ _ 𝕊 𝕋 B A 𝒩 M U w _ h _ V f Λ _ _ aim p row W₀ _ _ _ E _ test ours O ξ _ t s τ B₂ ε x 𝓑 sec ω a z W g g₀ v e y W' S 𝒰 π map c cut ends u₁ val u₃ e₁ e₂ e₃
    splits lean gauged ⟨⟨eL, eγ, eL'⟩, edge⟩ ⟨⟨E0, ratio, eε⟩, room⟩ step ce dom finite full sixPartsOrZero bound halves ⟨eW, pole⟩ depths cuts rim divided sees middle rest
  subst eL eγ eL'
  have B0 := sixPartsOrZero.double.1
  have am : IsAmple (X.self.all.rich H) (aim.Θ.𝔹.h + e) := IsAmple.add (A := X.self.all.rich H) aim.Θ.ample.1 ce.1
  have same {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {t' h} {b : ℕ} {K : (X.self.all.axes H).Mod R} (sums : Sums X.self aim.Θ.z Φ₁.1 ξ t') (am : IsAmple (X.self.all.rich H) h)
      (has : (kind X.self aim.Θ.z (b • aim.Θ.W)).Has h K) : t' K = t K :=
    unique finite.unit.1 finite.unit.2 (sixPartsOrZero.sees finite.unit.1 le_rfl).1 sums (finite.sums R) (isAway_of am has) (finite.supportCondition ▸ liesOn_of has (finite.supportCondition ▸ Φ₁.eff.2))
  obtain ⟨𝔹⟩ := Term.nonempty_scalars (Y := X.self) am
  obtain ⟨Θ, along, ⟨e𝔹, ez, supportCondition, eΦ, eβ, -⟩, twists, fit, gauges⟩ := long ours Φ₁ ξ g₀ gauged E0.ne' finite ce
    (fun _ _ k _ _ am cv R _ _ _ _ has => same (k.sums R) am has ▸ full.2 cv has) dom ⟨k0, L0, le_rfl⟩ 𝔹
  have deg : Θ.𝔹.h = aim.Θ.𝔹.h + e := e𝔹 ▸ 𝔹.deg
  obtain ⟨plan, worths⟩ := rest Θ (e𝔹 ▸ 𝔹.same) ⟨deg, ez, supportCondition, eβ⟩
  obtain rfl := supportCondition.trans eW
  rw [← deg] at sixPartsOrZero middle; rw [← ez] at sixPartsOrZero pole
  obtain ⟨values⟩ := joined (κ := κ) sixPartsOrZero bound (lt_of_le_of_lt (by simp only [firstNorm, abs_div]; grw [eε.trans (le_abs_self _)]) heavy) halves
    (fun m => ⟨(depths m).1, eβ ▸ (depths m).2.1, by rw [Θ.on.degree, (depths m).2.2, eΦ, eβ]⟩) (ez ▸ finite.unit.1) ⟨pole.1, pole.2, l0⟩ (fun m R _ _ _ K has => by
      obtain ⟨t', sums, eq⟩ := twists R
      rw [Θ.on.kind, ez, supportCondition] at has
      exact (same sums (Θ.D.ample m) (First.has_tw (Θ.D.ample m) has _)).symm.trans (eq K)) ⟨first, second⟩ sees middle worths
  obtain ⟨-, one, unit, eq⟩ := along.poles.2
  obtain rfl : one = 1 := Subtype.ext (eq.trans (map_one _))
  obtain ⟨c', Z, embeds, isLift, tilt, le⟩ := lift (x * (ω.L₀ * cost d k)) ⟨mul_nonneg ratio.1 l0.le, mul_le_mul_of_nonneg_right ratio.2 l0.le⟩ (F := V.G) (𝔸 := Term.Windows.root aim.𝔸)
    (first := (w.first · • h)) (E := ours.S) along test O map c splits rfl (fun _ _ => .imp fun _ k => ⟨k.1, k.2.1, k.2.2.1, fun a m => k.2.2.2 a (ours.tuple.1 m)⟩)
    (fun c => ⟨∅, by simp, by simp, (Inner.Folding.Term.isSub_all 𝒩.splits c).mono (by simp), fun _ _ _ _ => le_top⟩) E0 room unit lean (fit step dvd) cuts (gauges edge) rim divided plan values
  refine ⟨c', Z, embeds, isLift, tilt, ?_⟩
  have loss : x * u * ρ ≤ α := (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_abs_self u) ratio.1).trans (mul_le_mul_of_nonneg_right ratio.2 (abs_nonneg u))) ρ0.le).trans small
  have : 0 ≤ weightNorm d := sum_nonneg fun _ _ => abs_nonneg _
  have := cost_twist_constant_pos d k; have := cost_twist_constant_pos d (d + (numbers d).o); have := ratio.1
  replace loss : x * ((κ + (weightNorm d * (cost d (d + (numbers d).o) * (ω.L₀ * cost d k)) + |ε| * B₃) * (Scale.slack d + 1) / huge d) / (2 * (d + 1))) * ρ ≤ α := by
    grw [← loss, eu, ← eε, ← le_abs_self (Scale.slack d + 1)]
  have key {a b c p q r : ℝ} (le : a + p ≤ b + c + 2 * α) (loss : r ≤ α) (eq : q = p + r) : a + q ≤ b + c + 3 * α := by linarith only [le, eq, loss]
  exact key le loss (by field)

end FormsAsCovers.Summit.Prime.Lift
