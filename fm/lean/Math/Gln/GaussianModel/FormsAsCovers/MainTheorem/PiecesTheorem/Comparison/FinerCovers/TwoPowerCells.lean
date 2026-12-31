import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RichAlgebra.SubquotientHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.EventualTwistsOfGerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.Towers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Divisors.PulledBackBands
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tilings.LimitOfTilings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.AllCovers.EventualLieCovers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.RatioBounds

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)
open scoped Grand.Volume

theorem eventually_all_divides {L : Lin} [World L] [Arith L] {F : CoverField L} [Closed.IsCover F] {P : Type} {d} [Graph.Meets d P] {W : Counted P} (𝓜 : F.Moderate) {𝓣 : F.Two}
    (H : W.Holds 𝓣) :
    ∀ᶠ A in W.models, ∀ ε > 0, ∃ C, Prime.Yoneda.Divides H A ε C := by
  choose C _ h using fun k : ℕ => FormsAsCovers.Summit.Closed.uniform_divides (F := F) (W := W) (𝓣 := 𝓣) 𝓜 (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
  refine (eventually_countable_forall.2 (h · H)).mono fun A h ε pos => ?_
  obtain ⟨k, lt⟩ := exists_nat_one_div_lt pos
  refine ⟨C k, fun Y n m s p Ω _ _ _ _ _ σ g x small U few => ?_⟩
  have := h k Y n m s p g small U few
  grw [← lt.le]; exact this

variable {G : Main.Given} {𝕊 : Main.Scene G} {F : CoverField 𝕊.L} [Closed.IsCover F] {le : F.field ≤ 𝕊.surface.F.field} {𝓣 : F.Two} {V} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 V} {a : 𝕊.T.IsFull}
  {A : (𝕊.T.toBase a).counted.Atlas} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {π} {f : A.model.Lower X π} {r : Fin 2 → ℚ} (p : Prime.Weight 𝕊.Λ)

variable (𝓣 d) in
set_option maxHeartbeats 800000 in
open FibreRefinement in
theorem eventually_covers (u : Main.Upper 𝕊) {𝒩} (coarse : IsCoarse a le 𝒩) {N} [NeZero N] {φ} (tame : Tests.Cusp.IsTame N φ)
    (satake : ∀ᶠ v in cofinite, RamanujanBound.Statement.HasSatake v φ (G.α v)) {m} {l : List ((P → Graph.Pair G.n) × ℂ)} (m0 : l.length ≤ m) {pr : P → Graph.Pair G.n} [HasPlainBands (pr · |>.det)]
    (family : ∀ x ∈ l, Infinity.True.IsFamily x.1 ∧ ∀ p, (x.1 p).det = (pr p).det)
    (chains : Graph.IsChains (pr · |>.det)) {ℓ} (above : IsAbove (chainOf (chained 𝕊.T a)) (pr · |>.det) ℓ) {ρ σ roof} (cut : IsCutoff σ ρ) (isRoof : IsRoof roof σ)
    (bad) : ∀ᶠ A in (𝕊.T.toBase a).counted.models, ∃ 𝓤, IsMatched le 𝓣 A 𝒩 𝓤 ∧ ∀ᶠ K in polars P,
    ∀ {X : Summit.Model P d} {Y : X.Over} (𝔻 : Summit.Generic.Scale ℕ (Y.all.rich K)), IsSpecialTest N φ l ρ (pr · |>.det) 𝔻 → ∀ j, ∃ 𝓥 ⊆ 𝓤,
      HasCovers (n := G.n) (P₀ := Only (unitsWithPowersOfTwo a 𝒩)) 𝔻 (pr · |>.det) (chainOf (u.hom.link a u.full).base) (chainOf (chained 𝕊.T a)) 𝓥 ℓ ((u.hom.link a u.full).pull ∘ₗ lowering a)
        (u.bands j).order roof σ bad (((recurrence (G.bad.eventually_cofinite_notMem.mono G.ramanujan) m).solutions ((u.D j).q ∘ 𝕊.Fr)).map
          (.mulLeft ℝ ((ρ · ^ l.length) ∘ (FormsAsCovers.Close.flow (u.D j).labels).pos))) := by
  choose 𝓥 polar count covers using fun j => FibreRefinement.exists_covers (P₀ := Only (unitsWithPowersOfTwo a 𝒩)) d 𝕊.abs 𝕊.isTrue 𝕊.frob G.two_le tame satake
    (G.bad.eventually_cofinite_notMem.mono G.ramanujan) m0 (u.D j) (u.bands j) family chains (isChains_link ..) coarse.legs (above.only _) ((isAbove_link u.hom a u.full).only _)
    coarse.thetas cut isRoof bad
  exact (coarse.eventually_matched 𝓣 (Set.countable_iUnion count) (Set.iUnion_subset polar)).mono fun A k =>
    ⟨_, k, (eventually_countable_forall.2 covers).mono fun K k X Y 𝔻 test j => ⟨_, Set.subset_iUnion 𝓥 j, k j 𝔻 test⟩⟩

variable {p} {K : (convex P).Convex} {i : Laurent.Op (Far.Const 𝕊.L) →ₒ Y.C} {M : ClosureSquareData i} {U : ConstantCompositum (toFn ((marked (W := (𝕊.T.toBase a).counted) (a.holds.restrict le 𝓣)).flow r) f Y)}
  (E : M.CompositumEmbedding U.change) (Λ : (Prime.Yoneda.thin U.change B).Layout) (h : IsBase ((marked (W := (𝕊.T.toBase a).counted) (a.holds.restrict le 𝓣)).flow r) B A)
  (dom : ∀ v, π (Prime.Yoneda.poles ((marked (W := (𝕊.T.toBase a).counted) (a.holds.restrict le 𝓣)).flow r) v) ∈ Deg K) {rows shared : Set Site} {count : (rows ∪ shared).Countable}
  {apart : Disjoint rows shared} {𝓐 : (M.ground p.zone count apart).Tame tripleUltrafilter} (host : Host 𝓐 Λ.exchange.toTwin) (placing : Placing (M.ground p.zone count apart) (h.baseComparison₂ U Λ dom))

set_option maxHeartbeats 1600000 in
open FibreRefinement in
theorem exists_served (u : Main.Upper 𝕊) (level : ∀ᶠ j in atTop, ∃ Ψ, p.ψ = Ψ ∘ (u.D j).q) {𝒩 𝓤} (matched : IsMatched le 𝓣 A 𝒩 𝓤)
    (halved : AbsorbsPowersOfHalf (W := (𝕊.T.toBase a).counted) (a.holds.restrict le 𝓣) A) (fixes : ∀ s, Fixes B s) (pos : ∀ j, 0 < r j) (times : E.s = .log (r 0) ∧ E.t = .log (r 1))
    (same : host.ψ = E.ψ) (annex : ∀ {H' : (u.hom.link a u.full).base.counted.Holds u.𝓣} {A'}, IsBase ((marked H').flow r) u.B A' → Nonempty (FinerBase H' u.B A' r Y M))
    (rich : HasUnits X) (K0 : 0 ≤ K.1) {c} [HasPlainBands c] (above : IsAbove (chainOf (chained 𝕊.T a)) c (f.isPull.linear ∘ₗ lowering a)) {𝔻 : Summit.Generic.Scale ℕ (Y.all.rich K)}
    {roof bad e σ s} (ray : FibreRefinement.IsSuited 𝔻 c roof bad e (lengths 𝕊.L G.n r).1 (FormsAsCovers.Near.Diagonal.scale 𝕊.L / r 1)) (isRoof : IsRoof roof σ) (s0 : 0 < s)
    (least : ∃ t ∈ Set.Icc s 6, ∀ j, M.hosts.BandEquationsMatch p.zone u.B (u.D j).labels (u.s j) t)
    (high : ∀ v, p.ψ v ≠ 0 → (Prime.exists_index 𝕊.Λ).choose * p.ψ v ≤ s * (fdeg G.n * (roof ((FormsAsCovers.Close.flow 𝕊.Λ).pos v) - 1))) {ℛ : FormsAsCovers.Close.Recurrence (Grand.Fld G.n)} {ρ : ℝ → ℝ}
    (cont : Continuous ρ) {cell : Bool → (M.ground p.zone count apart).Cell tripleUltrafilter} (power : ∀ b, (cell b).IsPower) {k : ℕ} (k0 : 0 < k)
    (below : ∀ b m, (M.hosts.banded p.zone).Below (k / 2) m ((cell b).slow m)) :
    letI 𝒮 (j) := (ℛ.solutions ((u.D j).q ∘ 𝕊.Fr)).map (.mulLeft ℝ (ρ ∘ (FormsAsCovers.Close.flow (u.D j).labels).pos)); letI c' := chainOf (u.hom.link a u.full).base
    (∀ j, ∃ 𝓥 ⊆ 𝓤, HasCovers (n := G.n) (P₀ := Only (unitsWithPowersOfTwo a 𝒩)) 𝔻 c c' (chainOf (chained 𝕊.T a)) 𝓥 (f.isPull.linear ∘ₗ lowering a) ((u.hom.link a u.full).pull ∘ₗ lowering a)
      (u.bands j).order roof σ bad (𝒮 j)) →
    (∀ᶠ m in 𝔻.𝒰, ∃ᶠ j in atTop, ∀ g ∈ 𝒮 j,
      letI mean (b) := MeasureTheory.integral ((M.hosts.banded p.zone).length ((cell b).slow m)) (g <| (u.D j).q <| p.graph ·); mean true = mean false) →
    ∃ (A' : _) (N : FinerBase (W' := (u.hom.link a u.full).base.counted) (u.full.holds.restrict le_rfl u.𝓣) u.B A' r Y M) (𝒥 : Joint B N E) (R : _) (_ : Variety.Serves N.toOver.C U.F),
      (∀ ε > 0, ∃ C, Prime.Yoneda.Divides (W := (u.hom.link a u.full).base.counted) (u.full.holds.restrict le_rfl u.𝓣) A' ε C) ∧
      IsServed p c' host placing 𝒥 R ray σ (u.bands · |>.order) 𝒮 cell k := by
  intro covers equal
  obtain ⟨t, least, ties⟩ := least
  have t0 := s0.trans_le least.1
  have one := eventually_tilings (W' := (u.hom.link a u.full).base.counted) (chainOf (u.hom.link a u.full).base) (u.full.holds.restrict le_rfl u.𝓣) u.B host placing same u.fixes
    (u.bands · |>.order) t0 ties (fun j _ k => by exact u.tights j k) (Set.countable_range cell) (Set.forall_mem_range.2 power)
  have two := Counted.aligned_le (eventually_all_divides (W := (u.hom.link a u.full).base.counted) u.surface.moderate (u.full.holds.restrict le_rfl u.𝓣))
  have three := eventually_joint (W' := (u.hom.link a u.full).base.counted) (u.full.holds.restrict le_rfl u.𝓣) u.B host placing (le.trans u.hom.surface.le) pos times fixes halved
  obtain ⟨A', tilings, div, joint, base, f', link⟩ :=
    (one.and (Eventually.and two (three.and ((u.hom.eventually_flowed a u.full le_rfl u.B pos).and ((u.hom.link a u.full).eventually_hom A))))).exists
  obtain ⟨N⟩ := annex base
  obtain ⟨𝒥, R, pencils⟩ := joint N
  have serves := Joint.serves N U
  refine ⟨A', N, 𝒥, R, serves, div, pencils, fun off _ t => matched.nonempty_subquotient_hypotheses 𝒥 R link fixes rich K0 above ray isRoof off t covers,
    areLegs_of_eq_zerosOf h U Λ dom (zerosOf_poles (f := f) pos above ray.poles), rich, ?_, k0, ⟨t, ⟨t0, (ties 0).le⟩, fun v ne => ?_, fun b m γ γ0 =>
      (level.and <| u.exhausts.eventually_twist p M.hosts ((M.hosts.banded p.zone).term (cell b) m) (below b m) (half_pos γ0)).mono fun j fine =>
        tilings 𝒥 R _ ⟨b, rfl⟩ (below b m) (mul_div_cancel₀ _ two_ne_zero).le j fine.1 ⟨_, half_lt_self γ0, fine.2⟩⟩, equal⟩
  · rintro j _ ⟨g, m, rfl⟩; exact (cont.comp (Flow.continuous_pos _)).mul m.1
  exact (high v ne).trans (mul_le_mul_of_nonneg_right least.1 (nonneg_of_mul_nonneg_right ((mul_nonneg (NNReal.coe_nonneg _) (p.nonneg v)).trans (high v ne)) s0))

end FormsAsCovers.Summit.Fibres.Finer
