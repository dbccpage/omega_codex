import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.FunctionalsAndRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.CommonChoices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.LineTestCondition

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Summit.Main
open GaussianFoundations.Laurent (Op)
open Grand.Limit (Divisors majorant)
open Transport (IsAmple)
open Rays (IsLow Rank)

section
variable {P ι : Type} [Divisors P] [Fintype ι] {d N : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {ε δ : ℝ}

omit [NeZero d] in
theorem Spreads.mono {Good K n h Φ} {g : ι → Deg H} {𝕋 τ} (k : Spreads (X := X) Good K n N ε h Φ g 𝕋 τ) (pos : 0 < N) (le : ε ≤ δ) : Spreads Good K n N δ h Φ g 𝕋 τ :=
  k.imp fun _ => .imp fun _ => .imp_right fun k M _ η m z u c => (k z u c).trans <| by
    obtain ⟨_, -, c⟩ := c.exists
    have : 0 ≤ m := (add_nonneg (RamanujanBound.len_nonneg _) z.le).trans (c 1 ⟨le_rfl, pos⟩)
    gcongr

def _root_.FormsAsCovers.Summit.Prime.CellChoice.StrongRankData.ofErrorLe {D : Generic.Scale ℕ (X.self.all.rich H)} {B : Prime.Ground} {f} {c : B.Cell tripleUltrafilter} [∀ m, Algebra ℚ (Op (c.Λ m).L)] {O : CellChoice f c} {C l L Φ}
    (μ : O.StrongRankData N D C l L ε Φ) (pos : 0 ≤ C) (le : ε ≤ δ) : O.StrongRankData N D C l L δ Φ :=
  { μ with close := fun u v _ _ a b c d e => (μ.close u v a b c d e).imp (·.trans (by gcongr)) fun k s => (k s).mono fun _ k => k.trans (by gcongr) }

open GaussianFoundations GaussianFoundations.Laurent Grand.Variety Yoneda in
def Gauging {m k : ℕ} [Grand.HasField m] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld m))] [NeZero k] [NeZero m] {pr : P → Graph.Pair m} {φ : Tests.Global.Lattices m k → ℝ}
    {σ supportCondition} (R : Generic.PullbackFormula supportCondition pr φ σ) (ξ : Tests.Poly P) (D : Generic.Scale ℕ (X.self.all.rich H)) (z W Φ g : Deg H) (β K : ℕ) (ratio : ℝ) (ω : Term.Terms P)
    (p : ∀ 𝕋, Rank (X := X) H 𝕋 → Prop) : Prop := ∀ {n : ℕ} [NeZero n] {F : Type} [OpField F] {s : ℕ} {Y : X.Over} [Consts Y.C F] [Serves Y.C F] {𝕊 : Exchange Y.C F} {T : NearSectionPair H 𝕊}
  {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {w o h} {V : Term.Piece N Z w o h s} {j} {Λ : Term.RegularPieceModule V j} [Algebra ℚ (Op A.L)]
  [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {aim : Λ.AdaptedRay n} {π row count C l ε E t} (x : aim.PieceTestData π row count K C l ε E t),
    D = aim.Θ.D → Φ = aim.Θ.Φ → β = aim.Θ.β → aim.Θ.z = z ∧ aim.Θ.W = W → (∀ c, p _ (x.τ (x.O c).𝕋 (-1))) → x.IsLargeOrder R ξ g ratio ω
end

variable {G : Given} {C : Choices G} [C.HasGrids] {A : C.base.counted.Atlas} {H : (convex C.Top).Convex}

def Gauges (S : C.Shared A) (s : ℚ) (a : Fin 2 → Choices.signs) (Ψ : ℕ → C.T.P → ℝ) (Q : C.Top → ℝ) (z W : Deg H) (K : ℕ → Deg H)
    (Good : ℕ → ℝ → Rays.Rows (C.dim + 1) 2 → Deg H → (ℕ → Deg H) → Deg H → ∀ 𝕋, Rank (X := C.top) H 𝕋 → Prop) (N m ν : ℕ) (y ε : ℝ) (ω : Term.Terms C.Top) : Prop :=
  ∀ ⦃h : Deg H⦄ (q : ℚ), 0 < q → IsAmple (C.top.self.all.rich H) h → (∃ δ > (0 : ℝ), δ • H.1 ≤ h.1) → Grand.Limit.IsConvex (h.1 - (4 : ℝ) • (Q + (q / ν : ℝ) • C.farPoints 1)) →
    letI ξ := (Fibres.points (C.factorParameters a (some 1)).lines).rename ((q : ℝ) • ·); (q / ν : ℝ) • C.farPoints 1 ≤ h.1 → ∀ i, ∃ base : Deg H, ((∃ u, Sinks C u ∧ base.1 = u ∘ C.place 0) ∧ (S.supportCondition s).Opens C.top (C.place 0) z base ∧
      (S.supportCondition s).Suits C.top (C.place 0) z W base) ∧ Grand.Limit.IsConvex (base.1 - Ψ i ∘ C.place 0) ∧ ∃ L, ∀ ⦃D : Generic.Scale ℕ (C.top.self.all.rich H)⦄ ⦃Φ β M l g⦄,
    D.IsOn z W h Φ β M → 0 < β → 0 < M → 0 ≤ Φ.1 → Robustness.Covers.Cvx Φ → Grand.Limit.IsConvex (Φ - base).1 → IsLow h (g + m • h) (2 * m) →
    Twists D z g (C.chosenFactorData s 1 (a 1).1).1 ξ l → ∃ (rows : _ → Deg H) (i : ℕ), (∀ p, IsLow h (rows p) (C.dim + 3 : ℕ)) ∧
    (∀ m, Transport.AreSmall C.top.self {((β * (m + 1)) • K i).1} ((N : ℝ)⁻¹ • D.h m)) ∧
    ∀ x, |x| ≤ y → ∃ p, Gauging (C.chosenFactorData s 1 (a 1).1) ξ D z W Φ g β N (x / (3 * N)) ω p ∧
      (∀ 𝕋 τ, p 𝕋 τ → Robustness.Ranks.IsRank (hyperfilter ℕ) (L := fun m => Robustness.Values.stage (𝕋 m) (D.ample m) (Rays.bare C.top.self H)) N τ) ∧
    ∀ ε' ≥ ε, ∀ {B : Prime.Ground} {f} {c : B.Cell tripleUltrafilter} [∀ m, Algebra ℚ (Op (c.Λ m).L)] (O : CellChoice (Y := C.top.self) f c),
      ∃ μ : O.StrongRankData N D (18 * N ^ 2 + 1) (x * l / (3 * N)) L ε' Φ, Spreads (Good β x) (fun _ => K i) (fun m => β * (m + 1)) N ε h (fun m => (M * (β * (m + 1))) • Φ) rows O.𝕋 (μ.τ (-1)) ∧
        p O.𝕋 (μ.τ (-1))

set_option maxHeartbeats 6400000 in
variable (G) in
theorem exists_gauged : ∃ Θ : Choices G → Robustness.Polytopes.Thetas G.n, (∀ C A, Θ { C with atlases := A } = Θ C) ∧ ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids],
    ∃ o M N₁ N₂ : ℕ, ∀ {A : C.base.counted.Atlas} (g : A.model.Hom C.total C.base.pull) (S : C.Shared A) (s : ℚ) (a) {Ψ : ℕ → C.T.P → ℝ}, g.change = C.base.hom.change →
    (∀ k, Summit.Exact.IsBase C.o (C.pr · |>.det) 0 (Ψ k)) → ∃ R K : ℕ, (0 < R ∧ 0 < K) ∧ ∀ᶠ c : ℝ in atTop, ∀ᶠ N : ℕ in atTop, ∀ᶠ T : ℕ in atTop, ∀ m : ℕ, ∀ ν > (0 : ℕ), ∃ b, ∃ y > 0, ∀ α > 0,
    ∀ᶠ j in atTop, ∃ (D : C.T.P → ℝ) (L : ℝ → ℝ → ℝ → ℝ), Grand.Limit.IsConvex D ∧ ∃ (ι : Type) (_ : Finite ι), ∃ η > 0, ∃ ω : ℝ → ℝ, (∀ B, 0 < ω B) ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
    ∀ (t L₀ γ : ℝ) (B : (convex (C.T.P × ℝ)).Convex), t ∈ Set.Ioc 0 1 ∧ 0 < L₀ ∧ γ ∈ Set.Ioc 0 1 → ∃ V : ℕ → C.T.P → ℝ,
    (∀ l, (Robustness.Good.IsSolid C (V l) ∧ ∃ a > (0 : ℝ), Robustness.Good.tameSize C ≤ a • V l) ∧ (∃ c : ℝ, V l ≤ c • Robustness.Good.tameSize C) ∧
      ∃ c : ℝ, Grand.Limit.IsConvex (c • V l + (C.bandData.B s - (l : ℝ) • C.fast)⁺)) ∧
    ∀ᶠ H : (convex _).Convex in Fibres.polars C.Top, C.top.IsBig H.1 →
    (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ ⦃z W : Deg H⦄, z.1 = C.fast ∘ C.place 0 → W.1 = (C.bandData.B s ∘ C.place 0)⁺ → ∃ (q : Deg H) (Z 𝒦 : ℕ → Deg H) 
      (Good : ℕ → ℝ → Rays.Rows (C.dim + 1) 2 → Deg H → (ℕ → Deg H) → Deg H → ∀ 𝕋, Rank (X := C.top) H 𝕋 → Prop),
      (q.1 = C.polytope (Θ C) K j ∘ C.place 1 + (C.nearLine 1 ⊔ 0) ∧ ∀ l, (Z l).1 = V l ∘ C.place 0 ∧ (𝒦 l).1 = (C.bandData.B s - (l : ℝ) • C.fast)⁺ ∘ C.place 0) ∧
      (∀ ⦃β x p h Φ g 𝕋 ρ⦄ ⦃R : ℕ → Deg H⦄ (am : ∀ m, IsAmple (C.top.self.all.rich H) (R m)), Good β x p h Φ g 𝕋 ρ → (h + Φ ·) = R →
        Robustness.Ranks.IsRank (hyperfilter ℕ) (L := fun m => Robustness.Values.stage (𝕋 m) (am m) (Rays.bare C.top.self H)) N ρ) ∧
      Gauges S s a Ψ ((Θ C).Q (fun p => (C.pr p).chain) j ∘ C.place 1) z W 𝒦 Good N m ν y ε
        ⟨b, L₀, γ, L t L₀ γ, t • D ∘ C.place 1, (· ∘ C.place 1) '' {u | u ∘ Prod.fst ∈ Deg B ∧ Grand.Limit.IsConvex u ∧ 0 ≤ u}⟩ ∧ ∀ β > 0, ∀ x, |x| ≤ y → ∀ p, Rays.Likens ι (Robustness.Degrees.coords C.dim N₁ N₂)
        (Term.bareRing S.B.holds (g.lower.trans C.lower)) ((R : ℝ) • q) q Z 𝒦 (fun m => β * (m + 1)) N M o T (T + T : ℕ) ε c η α ω (Good β x p) := by
  obtain ⟨Θ, early, keeled⟩ := Robustness.Good.exists_keeled G
  refine ⟨Θ, early, ?_⟩
  filter_upwards [keeled, eventually_slopedWallSystem G] with C keeled keels _
  obtain ⟨J, likens, terms, gauged⟩ := ((exists_likens C.dim).and ((exists_term C.dim).and (Term.eventually_gauged C.dim))).exists
  obtain ⟨o, M, N₁, N₂, keeled⟩ := keeled J
  refine ⟨o + (2 * C.dim + 3), M, N₁, N₂, fun {A} g S s a Ψ usual base => ?_⟩
  obtain ⟨Ω, F, σ, ribs, keels⟩ := keels (Θ C) (S.supportCondition s) 1 (a 1).1 (a 1).2
  obtain ⟨R, K, pos, keeled⟩ := keeled 1 (a 1).1 ribs
  refine ⟨R, K, pos, keeled.mono fun c keeled => ?_⟩
  filter_upwards [likens o, terms, gauged, eventually_gt_atTop M] with N likens terms gauged long
  filter_upwards [likens] with T likens m ν ν0
  replace ν0 : (0 : ℝ) < ν := mod_cast ν0
  have N0 := Nat.zero_lt_of_lt long
  obtain ⟨k, k₁, k₂, k₃⟩ := ((eventually_ge_atTop (m : ℝ)).and ((eventually_ge_atTop ((C.dim + 3 : ℕ) : ℝ)).and (eventually_ge_atTop ((Rays.lag C.dim + (2 * C.dim + 3) : ℕ) : ℝ)))).exists
  let line (i : Fin 2) := Summit.Near.Top.unit C (![3, 2] i) ⊔ 0
  have plus (i) : FormsAsCovers.Summit.Near.IsPlus (line i) := FormsAsCovers.Summit.Near.isPlus_point ((Summit.Near.Top.boxes C).unit _)
  have both : ∑ i, line i = C.farPoints 1 := Fin.sum_univ_two _
  have points : Fibres.points (C.factorParameters a (some 1)).lines = ∏ i, .X (line i) := (congrArg (MvPolynomial.X (line 0) * ·) (mul_one (MvPolynomial.X (line 1)))).trans (Fin.prod_univ_two (MvPolynomial.X <| line ·)).symm
  have part (t : Finset (Fin 2)) : FormsAsCovers.Summit.Near.IsPlus (∑ i ∈ t, line i) := Finset.sum_induction _ _ (fun _ _ => .add) ⟨.zero, le_rfl⟩ fun i _ => plus i
  have rest (t : Finset (Fin 2)) : FormsAsCovers.Summit.Near.IsPlus (C.farPoints 1 - ∑ i ∈ t, line i) := by rw [← both, ← Finset.sum_compl_add_sum t, add_sub_cancel_right]; exact part _
  obtain ⟨b, b0, E₀, keels⟩ := keels (C.chosenFactorData s 1 (a 1).1) (ξ := (cond · (∏ i, .X (line i)) 1)) 
    (A := (cond · ⟨(ν : ℝ)⁻¹ • C.farPoints 1, ((Summit.Near.Top.plus_far C 1).smul (inv_pos.2 ν0).le).1⟩ 0))
    (Bool.forall_bool.2 ⟨by simp, fun u k => by
      classical
      obtain ⟨i, -, k⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_prod _ k)
      rw [MvPolynomial.vars_X, Finset.mem_singleton] at k
      rw [k, ← Submodule.smul_mem_iff _ (inv_pos.2 ν0).ne']
      exact Term.mem_deg ((plus i).smul (inv_pos.2 ν0).le).1 (((Finset.sum_singleton line i ▸ rest {i}).smul (inv_pos.2 ν0).le).1.congr fun _ => mul_sub ..)⟩) N N0 (twistStepBound C.dim o k) 1 one_pos
  obtain ⟨w, spreads⟩ := exists_spreads C.dim 2 m ν
  obtain ⟨y, ⟨y₁, y₂⟩, (y0 : 0 < y)⟩ := (((Robustness.Degrees.eventually_times (2 * (b + N)) one_pos).and
    (eventually_all.2 fun p => (Robustness.Degrees.eventually_times (|w p| * b) one_pos).and (Robustness.Degrees.eventually_times |w p| one_pos))).and self_mem_nhdsWithin).exists
  have small {x} (l : |x| ≤ y) (p) : |w p * -x| * b ≤ 1 := by grw [abs_mul, abs_neg, l]; linarith only [(y₂ p).1]
  have short {x} (l : |x| ≤ y) (p) : |w p * -x| ≤ 1 := by grw [abs_mul, abs_neg, l]; exact (y₂ p).2.le
  refine ⟨2 * (b + N), y, y0, fun α α0 => ?_⟩
  obtain ⟨δ, -, keeled⟩ := keeled α α0 E₀
  filter_upwards [keeled, keels] with j ⟨ι, _, η, η0, ω, ω0, B₀, keeled⟩ ⟨D₀, l₁, cD, keels⟩
  choose! L₁ gauges using gauged k b l₁
  refine ⟨(Rays.lag C.dim + 2 : ℝ) • D₀, L₁, cD.const_mul (by positivity), ι, ‹_›, η, η0, ω, ω0, fun ε range t₀ L₂ γ B wish => ?_⟩
  have large {ε : ℝ} (z : 0 < ε) (t : ℝ) := (tendsto_natCast_atTop_atTop.const_mul_atTop z).eventually_ge_atTop t
  obtain ⟨E, ⟨V, solid, keeled⟩, wide, E₁, E₂, E₃⟩ := (keeled.and_eventually ((eventually_ge_atTop E₀).and ((large range.1 (8 * N ^ 2 * (E₀ * σ + 1))).and
    ((large range.1 (4 * (Rays.lag C.dim + o + 2) * max δ (E₀ * σ + 1))).and (large wish.2.2.1 (8 * N ^ 2 * (E₀ * σ + 2))))))).exists
  have inside {B B' : (convex (C.T.P × ℝ)).Convex} {u} (k : u ∈ Deg B) : u ∈ Deg (B + B') := (Summit.IsPull.deg (pull := id) ⟨fun p => .inl ⟨p, fun _ => rfl⟩, id⟩
    (Term.mem_deg (H := B + B') B.2 (Grand.Limit.IsConvex.congr B'.2 fun _ => (add_sub_cancel_left ..).symm)) ⟨u, k⟩).2
  refine ⟨V, solid, ?_⟩
  have hull : Grand.Limit.IsConvex ((Θ C).Q (fun p => (C.pr p).chain) j ∘ C.place 1) := (Summit.Near.Top.lifting C 1).hom.some.isPull.convex
    (Robustness.Polytopes.isHull_hull (C.T.isShtukas C.atlases.one).units ((Θ C).finite j) ((Θ C).nonempty j) _).convex
  have mem {u : C.Top → ℝ} (c : Grand.Limit.IsConvex u) := Fibres.polars_mem (FormsAsCovers.Tests.Space.mem_div (Y := convex _) c)
  filter_upwards [keeled, keels (B₀ + B) base, mem hull, eventually_all.2 (mem <| plus · |>.1)] with H keeled keels mQ mL big major z W ez eW
  have := Fact.mk big
  obtain ⟨q, Z, ⟨eq, eZ⟩, decides⟩ := keeled major
  obtain ⟨Λ, dom, is, bases, keels⟩ := keels big major ez eW
  replace dom := ((Summit.Near.Top.lifting C 1).hom.some.line.isPull.deg dom ⟨_, inside ((convex _).polar B₀).2⟩).2
  obtain ⟨t₁, -, -, first⟩ := keels false 1 one_pos
  replace first := (first (U := ⟨_, mQ⟩) (by simp)).1
  rw [Bool.cond_false, Ribs.turn_one] at first
  let Γ : SlopedWallSystem N z W t₁ _ ⟨_, mQ⟩ _ (twistStepBound C.dim o k) b _ E₀ := ⟨Λ, first⟩
  obtain ⟨power⟩ := C.two.line.line.hasPower
  choose exists_shift_rep grounded wheel using StrongRankDescent.exists_grounded (X := C.top) power
  have point := FormsAsCovers.Summit.Near.isPlus_point (Summit.Near.Top.unit_near C 1)
  have cq : Robustness.Covers.Cvx q := .of (eq ▸ (hull.const_mul K.cast_nonneg).add point.1)
  have q0 : 0 ≤ q.1 := eq ▸ add_nonneg (fun _ => mul_nonneg K.cast_nonneg ((Θ C).Q_nonneg _ j _)) point.2
  have high : Robustness.Covers.Cvx ((R : ℝ) • q - ⟨_, mQ⟩) := ((hull.const_mul (sub_nonneg.2 (Nat.one_le_cast.2 (Nat.mul_pos pos.1 pos.2)))).add (point.1.const_mul R.cast_nonneg)).congr fun p => by
    simp only [Submodule.coe_sub, Submodule.coe_smul, eq]; dsimp; push_cast; ring
  have cZ (l) : Robustness.Covers.Cvx (Z l) ∧ 0 ≤ (Z l).1 := ⟨.of (eZ l ▸ (Summit.Near.Top.lifting C 0).hom.some.isPull.convex (solid l).1.1.convex),
    eZ l ▸ fun p => let ⟨_, z, k⟩ := (solid l).1.2; nonneg_of_mul_nonneg_right ((Robustness.Good.tameSize_mem _).1.trans (k (C.place 0 p))) z⟩
  refine ⟨q, Z, fun i => Λ.k.mid (Λ.w i).K, fun β x p => Γ.IsGood E (max δ (E₀ * σ + 1)) (fun m => β * (m + 1)) J o exists_shift_rep (w p * -x), ⟨eq, fun l => ⟨eZ l, funext fun p => ?_⟩⟩,
    by rintro _ _ _ _ _ _ _ _ _ am ⟨-, _, _, _, _, _, -, -, -, k⟩ rfl; exact k.1 am, ?_,
    fun β β0 x l p => likens (Λ := Γ) (decides Γ dom is long.le high usual S.B _ (short l p))
      ⟨cq.smul R.cast_nonneg, smul_nonneg R.cast_nonneg q0⟩ cZ ⟨wide, le_sup_left, k₂, E₂⟩ ⟨range.2, small l p⟩ (fun m => Nat.le_mul_of_pos_left _ β0) grounded⟩
  · refine (congrFun (is.2.2 l).2 (p, 0)).trans (congrArg (max · 0) ?_)
    simp only [strict, Prod.map, id, mul_zero, max_self, sub_zero]
    exact congrArg₂ (fun x y : ℝ => x - l * y) (C.bandData.base s (C.T.det_twin _ 1 0)) (congrArg Grand.Chain.z (C.T.det_twin _ 1 0))
  intro h r₁ r0 am eff above below i
  obtain ⟨r, er⟩ : ∃ r : ℚ, (r₁ / ν : ℝ) = r := ⟨r₁ / ν, by simp⟩
  rw [er] at above below
  have r0' : (0 : ℝ) < r := er ▸ div_pos (mod_cast r0) ν0
  let u (i) : Deg H := (r : ℝ) • ⟨_, mL i⟩
  have sum (t : Finset (Fin 2)) : (∑ i ∈ t, u i).1 = (r : ℝ) • ∑ i ∈ t, line i := by simp [u, Finset.smul_sum]
  have own : IsLow h h 1 := .self am.nef ((smul_nonneg r0'.le (Summit.Near.Top.plus_far C 1).2).trans below)
  have lows (t) : IsLow h (∑ i ∈ t, u i) 1 := ⟨⟨.of (sum t ▸ (part t).1.const_mul r0'.le), (((above.add (hull.const_mul zero_le_four)).add
    ((Summit.Near.Top.plus_far C 1).1.const_mul (mul_pos three_pos r0').le)).add ((rest t).1.const_mul r0'.le)).congr fun _ => by rw [Submodule.coe_sub, sum]; dsimp; ring⟩,
    sum t ▸ smul_nonneg r0'.le (part t).2, by rw [sum, one_smul]; exact (smul_le_smul_of_nonneg_left (sub_nonneg.1 (rest t).2) r0'.le).trans below⟩
  have legs (i) : Fibres.Finer.FibreRefinement.IsLeg C.top (u i).1 := by
    obtain ⟨n, φ, e⟩ := Summit.Near.Top.inChart_unit C (![3, 2] i)
    exact ⟨n, r • φ, funext fun p => by simp [u, line, ← e, map_rat_smul, Rat.smul_def, mul_max_of_nonneg _ _ r0'.le]⟩
  obtain ⟨t, rooted, tested, keel⟩ := keels true r₁ r0
  have eU : (⟨_, mQ⟩ + ∑ i, u i : Deg H).1 = (1 : ℝ) • (Θ C).Q (fun p => (C.pr p).chain) j ∘ C.place 1 + (r₁ : ℝ) • (ν : ℝ)⁻¹ • C.farPoints 1 := by
    rw [Submodule.coe_add, sum, both, one_smul, ← er, div_eq_mul_inv, mul_smul]
  obtain ⟨keel, rounds⟩ := keel eU
  obtain ⟨far, -, gauges⟩ := gauges _ wish.1 _ wish.2.1 _ wish.2.2 ⟨_, keel⟩ k₃ ⟨wide, E₃⟩ rounds
  obtain ⟨L₀, L0, round⟩ := exists_round rooted.finite.choose_spec.bounded am
  obtain ⟨κ, κ0, L, e, e0, serves⟩ := terms (h := h) ⟨_, keel⟩ ⟨m.cast_nonneg.trans k₁, range⟩ ⟨wide, E₁⟩ am eff (.of (by rw [Submodule.coe_sub, Submodule.coe_smul, eU, one_smul, smul_smul, ← div_eq_mul_inv, er]; exact above)) L0 round
  obtain ⟨l, ⟨serves, gauges⟩, work, work'⟩ := ((serves.and (gauges κ κ0)).and (((first.work κ κ0).choose_spec.2 E wide 1 one_pos).and ((keel.work κ κ0).choose_spec.2 E wide 1 one_pos))).exists
  obtain ⟨Φ₀, ⟨sinks, more, -⟩, suits, tall⟩ := bases l i (e + (4 * far + 2 * N + 2)) (by positivity)
  have wall : Robustness.Covers.Cvx (Λ.D l) := have k := first.low l W (by simp); ((Grand.Limit.IsConvex.add k.1 k.2).const_mul one_half_pos.le).congr fun _ => by dsimp; ring
  have other := ((first.nef.2.1 0).add (show Robustness.Covers.Cvx (Λ.k.mid (Λ.Ω l)) from Summit.Line.isConvex_middle (first.nef.2.2.1 l))).add (.of (first.nef.2.2.2 z.1 (.inl rfl)).1)
  refine ⟨Φ₀, ⟨sinks, suits⟩, more, L, fun D Φ β M' l' v on β0 M0 Φ0 cΦ beyond low twists => ?_⟩
  obtain ⟨rows, few, spreads⟩ := spreads own low lows legs
  have tops {c : ℝ} (le : c ≤ e + (4 * far + 2 * N + 2)) : Robustness.Covers.Cvx (Φ - c • (Λ.F 0 + Λ.k.mid (Λ.Ω l) + Λ.D l + z)) :=
    (((Robustness.Covers.Cvx.of beyond).add (.of tall)).add ((other.add wall).smul (sub_nonneg.2 le))).congr
  rw [points] at twists ⊢
  obtain ⟨turn, ray, ⟨holds, longer⟩, meters⟩ := serves on β0 M0 Φ0 (tops (le_add_of_nonneg_right (by positivity)))
    (have w := own.1.1.smul (sub_nonneg.2 k₁); show Robustness.Covers.In k h v from ⟨(w.add low.1.1).congr, (w.add low.1.2).congr⟩) (tested on eff Φ0 twists)
  refine ⟨rows, l, few, holds.toBears.thin, fun x tiny => ?_⟩
  have ratio : |x| * (2 * (b + N)) ≤ 1 := by grw [tiny]; linarith only [y₁]
  have less : |x| * b ≤ 1 := by linarith only [ratio, show (0 : ℝ) ≤ (b + 2 * N) * |x| by positivity]
  refine ⟨fun 𝕋 => SlopedWallSystem.Reads E l J ⟨_, keel⟩ (fun m => β * (m + 1)) D.h ray D.𝒰 (𝕋 := 𝕋) (exists_shift_rep <| 𝕋 ·)
    ((((-1 : ℤˣ) : ℤ) * x) • Ribs.test _ E (fun m => β * (m + 1)) (SlopedWallSystem.twist E ⟨_, keel⟩ (fun m => β * (m + 1)) o v D.h)), ?_,
    fun _ _ k => on.filter ▸ k.1 D.ample, fun ε' loose _ _ _ _ O => ?_⟩
  · unfold Gauging; intros; rename_i ours e₁ e₂ e₃ same reads
    subst e₁ e₂ e₃
    exact fun _ _ _ _ _ a b c d e f => gauges ours _ _ _ same rooted.finite.choose_spec twists
      (((tops (c := 1) (by linarith only [e0, show (0 : ℝ) ≤ 4 * far + 2 * N by positivity])).add other).congr (b := _ - Λ.D l)) ratio (@tested _) turn
      (List.forall_mem_cons.2 ⟨holds, List.forall_mem_singleton.2 (longer _ (tops (le_add_of_nonneg_left e0)))⟩) (fun c => ⟨_, fun _ => wheel _, reads c⟩) a b
      (c.imp_right (·.congr fun _ => by dsimp; ring)) d e (f.imp_left (.imp fun _ => .imp_left (.imp_left (add_comm B B₀ ▸ inside ·))))
  obtain ⟨ρ, meters, μ, eμ⟩ := meters x ratio O (T := (exists_shift_rep <| O.𝕋 ·)) fun _ => (wheel _).some
  have read := meters.reads (holds.toBears.deep (x := ((-1 : ℤˣ) : ℤ) * x) work' (on.filter ▸ Nat.hyperfilter_le_atTop) (by simpa using less)
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)) (holds.toBears.dom_twist holds.half o (m.cast_nonneg.trans k₁) turn le_rfl))
  rw [← congrFun eμ (-1)] at read
  have degree := funext on.degree
  replace eμ : μ.τ (-1) = ρ (-x • Ribs.test _ E (fun m => β * (m + 1)) (SlopedWallSystem.twist E ⟨_, keel⟩ (fun m => β * (m + 1)) o v fun m => h + (M' * (β * (m + 1))) • Φ)) :=
    (congrFun eμ _).trans (congrArg ρ (by rw [← degree]; simp))
  rw [degree] at holds; rw [degree, on.filter] at meters
  refine ⟨μ.ofErrorLe (by positivity) loose, (congrArg (Spreads _ _ _ _ _ _ _ _ _) eμ).mpr (Spreads.mono (spreads Γ keel (T := exists_shift_rep) (by simp [u, ← er, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ ν0.ne']) holds meters work work'
    ⟨(lows .univ).1.1.congr (add_sub_cancel_left ..).symm, le_sup_right, k₁, k₂⟩
    (fun m => ⟨(cΦ.smul (M' * (β * (m + 1))).cast_nonneg).congr, nsmul_nonneg Φ0 _⟩)
    ⟨by rwa [abs_neg], small tiny⟩) N0 (div_le_self range.1.le (mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)))), read⟩

end FormsAsCovers.Summit.Prime.Strong
