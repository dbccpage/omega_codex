import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.LabelMeans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.PieceTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.KernelEquation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Solutions.GeometricTerms

set_option backward.isDefEq.respectTransparency false
noncomputable section
theorem FormsAsCovers.Summit.Prime.CellChoice.one_le_unit {d N K : ℕ} [NeZero d] [NeZero N] {C : ℝ} (C0 : 0 ≤ C) : 1 ≤ unit d N K C := by
  rw [unit, add_assoc _ C]; refine le_add_of_le_of_nonneg (one_le_pow₀ (mod_cast by omega)) ?_
  have := one_pos.trans_le (one_le_loss (d := d) (K := K));  positivity

namespace FormsAsCovers.Summit.Prime.Term
open Filter Topology
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Powers Closed
open Fibres.Finer.FibreRefinement (DensityRay IsEmbeddedBoundedField IsPencilRay Solves densityMeasureCostConstant)
open Yoneda (Sites NearSectionPair)
local notation "Cvx" => Grand.Limit.IsConvex

section
variable {P F Ω : Type} [Limit.Divisors P] [OpField F] [OpField Ω] {d s n : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F]
  {𝕊 : Yoneda.Exchange Y.C F} {T : NearSectionPair H 𝕊} {B : Ground} {A A' : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows} {o h : Deg H} {V : Piece N Z ω o h s}
  {j : Y.C →ₒ B.E} {Λ : RegularPieceModule V j}

variable (A') in
structure RegularPieceModule.AdaptedRay.IsTied [NeZero n] (a : Λ.AdaptedRay n) {φ : F →ₒ Ω} (line : Yoneda.Standard 𝕊 φ T.reserved) (c : B.Cell tripleUltrafilter) (k : ℕ) (u v : Deg H) (θ : ℕ → ℕ → Transport.Test H) : Prop where
  ray : IsPencilRay T a.Ξ.ray u v
  fit : Fibres.Finer.FibreRefinement.AllFit (k • h + o) T
  plane : ∃ (Ω : Type) (_ : OpField Ω) (ψ : F →ₒ Ω) (Γ : Yoneda.Plane 𝕊 ψ T.reserved) (𝓢 : Subring (Yoneda.Up Γ.E)) (loc : 𝓢 →+* N.splits.ring) (Φ : _) (e : _) (cost cost' : ℝ),
    IsEmbeddedBoundedField Γ N loc A' Φ e ∧ Sites.Agree (ω.level d · • h) V.R line Γ e Φ ∧ Fibres.Finer.FibreRefinement.TiedOnGerms (k • h + o) Γ N loc c a.Ξ.ray.D a.Ξ.ray.𝔹.h u v θ cost cost'

theorem solves_recast {ψ : F →ₒ Ω} {Γ : Yoneda.Plane 𝕊 ψ T.reserved} {𝓢 : Subring (Yoneda.Up Γ.E)} {loc : 𝓢 →+* N.splits.ring} {Φ ι} (field : IsEmbeddedBoundedField Γ N loc A' Φ ι) {ρ : Type}
    [Fintype ρ] [DecidableEq ρ] {deg deg' : ρ → Deg H} (σ : Yoneda.Scaled M N o deg) (e : deg = deg') {V : Y.Mod H} {L : Model.Over.Flat fun _ => V} {k : Deg H → ℕ}
    {R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (k a)} [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {p : (Sites.inner σ.R).Poles N.splits} {π : (Sites.inner R).Map (Sites.inner σ.R)}
    {g : V ⟶ σ.Q} (r) {Z} (mat : NearSectionPair.IsMatrix g (R _ (σ.G.isConvex r)).1.1 (σ.R _ (σ.G.isConvex r)).1.1 Z) (val : (π.app (deg r)).map A.ι =
      ((σ.R _ (σ.G.isConvex r)).U.map (emb _ (Yoneda.Up F)) * Z * (R _ (σ.G.isConvex r)).V.map (emb _ (Yoneda.Up F))).map N.Φ)
    (consts : ∀ u : _ → B.E, (∀ q, u q ∈ B.consts) → UltraPower.mk tripleUltrafilter u ∈ Set.range A'.ι) {D z q ζ ε δ U} (cuts : σ.G.Cuts p D z) (low : A.ι z ∈ Set.range A'.ι)
    (pin : ‖z * q‖ ≤ ζ ∧ 1 - ‖z‖ ≤ ‖q‖ + ζ) {β : Type} [Fintype β] {y : Matrix _ β (Yoneda.Up Γ.E)}
    (near : Γ.Nears (fun _ : Unit => (σ.R _ ((recast σ e).G.isConvex r)).1.1) (Sites.family T σ.L (deg' r) o U) (Mx.img y) ε)
    (close : Yoneda.Close δ (Sites.line (recast σ e).G r q) (Mx.img (y.map Φ))) : Solves Γ σ.L ι (R _ (σ.G.isConvex r)) g (· ∈ σ.G.zeros p D π z (deg r)) U (2 * ζ + δ + ε) := by
  subst e; exact field.solves σ.G r mat val consts cuts low pin near close

abbrev ratInner (j : Y.C →ₒ B.E) (mem : ∀ x, j x ∈ B.consts) (consts : ∀ u : _ → B.E, (∀ q, u q ∈ B.consts) → UltraPower.mk tripleUltrafilter u ∈ Set.range A'.ι) : Algebra ℚ (Op A'.L) :=
  FormsAsCovers.Graph.JointVariety.ratAlgebra <| (RingEquiv.ofLeftInverse (f := A'.ι.toRingHom) (Function.leftInverse_invFun A'.ι.injective)).symm.toRingHom.comp <|
    (((UltraPower.diag tripleUltrafilter).comp j).toRingHom.comp (algebraMap ℚ Y.C)).codRestrict _ fun x => consts _ fun _ => mem (algebraMap ℚ Y.C x)

theorem read_le {E E₀ η τ l x y x' y' γ δ δ' b : ℝ} (one : 1 ≤ E) (large : E₀ ≤ E) (pos : 0 ≤ η) (near : |τ - ((-1 : ℤˣ) : ℤ) * l * (x - y)| ≤ E₀ * η)
    (p : |l / E * (x - x')| ≤ γ + l / E * δ) (q : |l / E * (y - y')| ≤ γ + l / E * δ') (le : η + 2 * γ ≤ b) : |-τ / E - l / E * (x' - y')| ≤ b + l / E * (δ + δ') := by
  have E0 := one_pos.trans_le one
  replace near : |(τ + l * (x - y)) / E| ≤ η := by rw [abs_div, abs_of_pos E0, div_le_iff₀' E0]; grw [← large]; simpa using near
  rw [show -τ / E - l / E * (x' - y') = l / E * (x - x') - l / E * (y - y') - (τ + l * (x - y)) / E by ring]
  grw [abs_sub, abs_sub, p, q, near]; linarith only [le]

def quotientValueConstCost (d : ℕ) [NeZero d] : ℝ := 3 + 144 * (3 * (d + 2) + roundingConstCost d)

end

set_option maxHeartbeats 6400000 in
theorem eventually_reads (d K : ℕ) [NeZero d] (wide : Generic.reach d ≤ K + 2 * d + 2) {C : ℝ} (C0 : 0 ≤ C) : ∀ᶠ N : ℕ in atTop, ∀ᶠ W : ℕ in atTop, ∀ᶠ E : ℝ in atTop,
    ∀ [NeZero N] {P ι : Type} [Limit.Divisors P] {X : Model P d} {H} {F : Products.Lat.Frame ι X H} {𝔼 : Products.Lat.Stage F} {h : Ends.Ready 𝔼} {ν ν'} {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀]
    {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {𝕎 : Counted P₀} {A : 𝕎.Atlas} {pull} {f : A.model.Lower X pull} {𝔽 : CoverField 𝕃} [IsCover 𝔽] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {z : Zone (Weil 𝕃) Γ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart inf} {J : Job h ν ν'} {κ : Type} [Fintype κ]
    {θ₀ γ₀ D steps b n i} {home : Yoneda.ClosureSquareData i} {Φ : Floor (Y := 𝔼.Y n) H f home 𝔽} {T : J.Data z count apart inf κ θ₀ γ₀ D steps b n Φ} [Generic.HasStandard (X.self.all.axes H)]
    [Generic.HasStandard ((𝔼.Y n).all.axes H)] {A' : (home.ground z count apart).Tame tripleUltrafilter} [Algebra ℚ (Op (home.tame z count apart).L)] [Algebra ℚ (Op A'.L)]
    [∀ (c : (home.ground z count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {aim : T.bed.AdaptedRay N} {C₁} (t : (T.V.tuple T.V.poles).Test C₁) {k l ε c u v θ a}
    (ω : DensityRay X aim.Ξ.ray.D.𝒰 (J.ω.step • J.𝔥 n) u v θ a) {σ : SitedFieldEmbedding A'.L (home.tame z count apart).L} {U} {e e₀ δ y₀ y₁ δ₀ δ₁ : ℝ}
    {Ω : Type} [OpField Ω] {ψ : _ →ₒ Ω} {line : Yoneda.Standard Φ.Λ.exchange ψ Φ.baseComparison₃.reserved},
    aim.PieceTestData T.V.poles k W K C l ε E t.t → aim.IsTied A' line c k u v θ → (∀ i, ∃ u v : ℕ, ω.u i + ω.p i = u ∧ ω.u i = v) →
    (∀ m ∈ Finset.Icc 1 W, ∃ i, J.ω.start i = m * J.ω.step + k) → (∀ v ≥ 0, Ends.IsBase (d := d) (J.𝔥 n) (Φ.baseComparison₃.deg v)) →
    (∀ x, (emb (Yoneda.Bunch (𝔼.Y n).C) (Op home.Ω)).comp Yoneda.Bunch.incl x ∈ (home.ground z count apart).consts) →
    (∀ x, (home.tame z count apart).ι (OpHom.ofFEmb σ x) = A'.ι x) → (∀ u : _ → _, (∀ q, u q ∈ (home.ground z count apart).consts) → UltraPower.mk tripleUltrafilter u ∈ Set.range A'.ι) →
    ε ∈ Set.Ioc 0 1 → 0 ≤ l → l * ((∑ r, |Generic.twistWeights d (d + 2) r|) * (a * densityMeasureCostConstant d + a)) ≤ 1 → (T.V.tuple T.V.poles).IsSub U → σ.range U →
    (T.V.plain T.V.poles).irr ⊤ + ε ≤ δ → (T.V.tuple T.V.poles).irr U ≤ e → 8 * J.ζ ≤ e → e₀ ≤ e → T.GivesAll ω k e₀ y₀ δ₀ →
    (U = ⊤ ∧ y₁ = 0 ∧ δ₁ = 0 ∨ T.Pins ω k line U e y₁ δ₁) → |t.val c U - l / E * (y₀ - y₁)| ≤ 2 * quotientValueConstCost d * (e + δ) + l / E * (δ₀ + δ₁) := by
  filter_upwards [Inner.Folding.eventually_valued d K wide C0] with N ⟨W₀, E₀, valued⟩
  filter_upwards [eventually_ge_atTop W₀, eventually_all.2 fun r : Fin (d + 1) => eventually_ge_atTop (Fibres.Finer.FibreRefinement.measureCount d (d + 2 + r.1))] with W wide long
  filter_upwards [eventually_ge_atTop E₀, eventually_ge_atTop 1] with E large one
  intro _ P ι _ X H F 𝔼 h ν ν' P₀ _ 𝕃 _ _ 𝕎 A pull f 𝔽 _ Γ _ _ _ _ _ z rows shared count apart inf J κ _ θ₀ γ₀ D steps b n i home Φ T _ _ A' _ _ _ aim C₁ t k l ε c u v θ a ω σ U e e₀ δ y₀ y₁ δ₀ δ₁
    _ _ _ _ ours tied whole starts base mem val consts small l0 tiny ⟨_, sub⟩ low slack irr ζ first gives second
  obtain ⟨U, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 low
  obtain ⟨S, x, ker, kernel⟩ := Inner.Folding.exists_kernel_in sub
  obtain ⟨Ω, _, ψ, 𝓦, 𝓢, loc, Ψ, ι, cost, cost', field, agree, germs⟩ := tied.plane
  obtain ⟨g, onto, matrix⟩ := T.bed.matrix
  obtain ⟨μ, same⟩ := ours.meters c (ours.O c)
  have taut : Model.Over.IsTaut T.bed.E.M := T.bed.eq ▸ T.V.isBed.2.1
  have own : ours.S.tuple.IsKernel S (OpHom.ofFEmb σ x) := ⟨kernel.1, kernel.2, kernel.3, fun x m => kernel.4 x (ours.tuple.1 m)⟩
  have cuts : T.V.G.Cuts T.V.poles S (OpHom.ofFEmb σ x) := ⟨(kernel.2.mono_left Set.subset_union_left).subset_compl_right, kernel.3, fun x m l => keeps_ker.1 (kernel.4 x m l)⟩
  have splits := (Φ.sites z count apart inf).splits
  have i₀ := ours.S.tuple.kernel_zero.irr_nonneg' splits c
  have irrs : ours.S.tuple.irr = (T.V.plain T.V.poles).irr := by unfold Tuple.irr; rw [ours.tuple.2]
  rw [Tuple.ker_zero', irrs] at i₀
  have e0 : 0 < e := by linarith only [ζ, J.pos.2.1]
  have δ0 : 0 ≤ δ := by linarith only [i₀, slack, small.1]
  have double : (T.V.plain T.V.poles).irr (σ U) ≤ 2 * e := by
    have half : (J.s + 2 : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (le_add_of_nonneg_left J.s.cast_nonneg)
    replace irr := ((T.V.termSharedConstants T.V.poles).irr_eq ((T.V.termSharedConstants T.V.poles).isSub_iff.1 ⟨_, sub⟩)).ge.trans irr
    have pos := own.irr_nonneg' splits c; rw [irrs, ker] at pos
    linarith only [irr, mul_le_mul_of_nonneg_right half pos, mul_nonneg (show 0 ≤ (J.s + 2 : ℝ)⁻¹ by positivity) (rk_nonneg (σ U))]
  have step : aim.Ξ.ray.𝔹.h = J.ω.step • J.𝔥 n := (congrArg (·.h) aim.axes).trans aim.𝔸.deg
  have a0 := ω.pos; have c0 := roundingConstCost_nonneg (d := d)
  have start : Cvx (Ends.corner F J.g n (Φ.baseComparison₃.legs true)).1 := by rw [← sub_add_cancel (Ends.corner ..)]; exact T.high.add (Φ.baseComparison₃.isConvex zero_le_one)
  obtain ⟨y, values, zero, near⟩ := valued ours.S T.bed.π aim.Ξ μ (ours.ρ c) (φ := OpHom.ofFEmb σ) (η := 3 * (e + δ)) { ω with norm := by rw [step]; exact ω.norm }
    (by rw [ours.twist]; exact germs) whole tied.ray field (by rw [ours.twist]; exact tied.fit) start (by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one (CellChoice.unit_pos C0), mul_assoc]
      exact le_trans (by gcongr; exact le_add_of_nonneg_right a0.le) (tiny.trans (CellChoice.one_le_unit C0))) taut T.bed.E.regular (aim.ready c) mem wide (congrArg (·.app) ours.map) val
    (Inner.Folding.isOver_one _ val consts fun a k => let ⟨_, m, e⟩ := matrix a k; Inner.Folding.map_within field.within m taut T.V.taut e) ⟨x, rfl⟩ own cuts small l0
    (by rw [irrs, ker]; linarith only [double, slack, e0, δ0]) (-1)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (3 * (d + 2) + roundingConstCost d) * (e + δ) := ⟨_, rfl⟩
  have big : (d + 2) * (3 * (e + δ)) ≤ γ ∧ roundingConstCost d * e ≤ 144 * γ ∧ 6 * e ≤ γ := by
    have := d.cast_nonneg (α := ℝ); rw [hγ]; and_intros <;> nlinarith only [e0, δ0, c0, this, mul_nonneg c0 δ0, mul_nonneg c0 e0.le, mul_nonneg this δ0, mul_nonneg this e0.le]
  have key (s : Bool) {Z e' y' δ'} (gives : T.Gives ω k Z e' y' δ') (le : e' ≤ e) (solves : ∀ r, Solves 𝓦 T.V.L ι (T.bed.R _ (T.V.G.isConvex r)) g
      (· ∈ T.V.G.zeros T.V.poles S T.bed.π (cond s (OpHom.ofFEmb σ x) 1) _) Z γ) : |l / E * (∑ r, Generic.twistWeights d (d + 2) r * y s r - y')| ≤ 144 * γ + l / E * δ' := by
    have worthy := values s T.V.L g T.V.taut onto γ big.1
    simp only [show aim.Θ.𝔹.h = _ from step, ours.twist] at worthy
    have γ0 : 0 ≤ γ := by linarith only [big.2.2, e0]
    grw [abs_mul, abs_of_nonneg (by positivity), gives (144 * γ) (by grw [le, big.2.1]) ?_ worthy, mul_add, ← add_mul, ← mul_assoc _ _ (144 * γ), ← mul_assoc (l / E), div_mul_eq_mul_div l, tiny,
      div_le_self zero_le_one one, one_mul]
    intro r m o a p eq
    obtain ⟨w, first⟩ := starts m (Finset.Icc_subset_Icc (by omega) (long r) o)
    obtain rfl : a = J.ω.first (.inl w) • J.𝔥 n + (∅ : Finset (Fin (d + 1))).card • J.ω.stride (.inl w) • J.𝔥 n := by
      rw [eq, Windows.first, Sum.elim_inl, first, Finset.card_empty]; module
    exact solves (∅, .inl w)
  replace gives := key false gives first fun r => let ⟨_, m, e⟩ := matrix _ (T.V.G.isConvex r); field.solves_one T.V.G r m e consts cuts.out (by linarith only [big.2.2, e0])
  replace second : |l / E * (∑ r, Generic.twistWeights d (d + 2) r * y true r - y₁)| ≤ 144 * γ + l / E * δ₁ := by
    obtain ⟨top, rfl, rfl⟩ | ⟨U', _, _, G, close, gives⟩ := second
    · rw [zero (norm_eq_zero.1 (by have := Op.rk_ker (x := OpHom.ofFEmb σ x); rw [ker, top, rk_top] at this; simpa using this.symm))]
      simp; linarith only [big.2.2, e0]
    have : ∀ a, IsLat (𝔼.Y n).flat.C ((h.all ν ν' n).obj a) := (((h.stage.pow ν').pow ν).isTame.plain n).space
    have : Yoneda.IsChain (𝔼.Y n) (J.ω.level d · • J.𝔥 n) := 
      Ends.isChain (J.ample n).2.1.nef (fun c => ((base 1 zero_le_one).2.2 c).imp fun p => (Φ.baseComparison₃.nonneg zero_le_one p).trans_lt) _
    have : Fact (Sites.Injects T.V.cast.R) := ⟨T.fair.injects⟩
    obtain ⟨q, -, range, -⟩ := Op.exists_proj (exists_isCompl U').choose_spec
    obtain ⟨j, gives, nears⟩ := (gives.and (eventually_all.2 fun r => G.nears F.big (h.taut_pow ν ν' n) (J.follows n).2 (J.ample n).2.1.nef (J.ample n).2.1 base agree range r
      (ε := γ / 2 - 8 * J.ζ) (by linarith only [big.2.2, ζ, e0]))).exists
    refine key true gives le_rfl fun r => ?_
    obtain ⟨⟨_, m, val'⟩, _, _, _, near, line⟩ := And.intro (matrix _ (T.V.G.isConvex r)) (nears r)
    rw [show γ = 2 * (8 * J.ζ) + (γ / 2 - 8 * J.ζ) + (γ / 2 - 8 * J.ζ) by ring]
    rw [← range, ← ker, dist_eq_rk] at close
    refine solves_recast field T.V.toScaled (J.ω.deg_eq _) r m val' consts cuts ⟨x, (val x).symm⟩ ?_ near line
    dsimp only [cond]; rw [FormsAsCovers.Hall.norm_mul_eq_excess_range_ker, ← Op.rk_ker, ← Op.rk_range, exc, sup_comm]
    constructor <;> linarith only [close, rk_mono (inf_le_left (a := (OpHom.ofFEmb σ x).ker) (b := q.range)), rk_mono (inf_le_right (a := (OpHom.ofFEmb σ x).ker) (b := q.range)),
      rk_mono (le_sup_left (a := (OpHom.ofFEmb σ x).ker) (b := q.range))]
  have value : t.val c (σ U) = t.t c ⊥ (c.space ((home.tame z count apart).ι (OpHom.ofFEmb σ x))) := by
    rw [← t.on_limit .bot (kernel.cellKoszulLength_bot_eq_irr_ker splits c).1 bot_le, c.limit_space _ splits, ← ker, ← Ground.Cell.map_emb, Op.ker_map]
    exact congrArg (t.on c · _) Maass.ultralimit_bot.symm
  simp only [mul_sub (Generic.twistWeights ..), Finset.sum_sub_distrib, same] at near
  rw [value, ours.eq]; exact read_le one large (by positivity) near gives second (by rw [quotientValueConstCost, hγ]; linarith only [e0, δ0])

end FormsAsCovers.Summit.Prime.Term
