import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Solutions.Exhaustion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GroundModelTerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TermStructure

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Model Model.Over Yoneda Tests.Filtration
local notation "Cvx" => Grand.Limit.IsConvex
variable {B : Ground} {P : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {o h z W Φ : Deg H}
local notation "𝐡" => Tests.Space.polar H
namespace Term

open FormsAsCovers.Summit.Fibres.Finer (AreLevel)

section
variable {G : Main.Given} {𝕊 : Main.Scene G} (p : Weight 𝕊.Λ) {P : Type} [Limit.Divisors P] {d s : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex}
  {A : 𝕊.base.counted.Atlas} {pull} {f : A.model.Lower X pull} {i : Op (Far.Const 𝕊.L) →ₒ Y.C} {home : Yoneda.ClosureSquareData i} {Φ : Floor H f home 𝕊.surface.F} {rows shared : Set Site}
  {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {inf : rows.Infinite} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows} {o h : Deg H}

def Piece.IsSolved (V : Piece (Φ.sites p.zone count apart inf) Z ω o h s) {q C} (t : (V.tuple q).Test C) (δ : ℝ) : Prop :=
  ∀ [(home.tame p.zone count apart).IsNormal] (D : LieCover 𝕊.Λ) (x cl), (V.tuple q).IsSub x →
    home.hosts.isGeneric.algebraic 𝕊.surface.F tripleUltrafilter cl ((home.hosts.isGeneric.whole tripleUltrafilter).incl x) →
    (home.tame p.zone count apart).Fixes (p.group home.hosts D ⊓ (V.tuple q).group) x → p.Solved 𝕊.Fr home.hosts 𝕊.recurrence t δ x

set_option maxHeartbeats 800000 in
theorem exhaust_of {S Q} {tower : Main.Tower 𝕊 S} (obeys : tower.Obeys Q) {K : Type} [OpField K] {i : Op (Far.Const 𝕊.L) →ₒ K} {home : Yoneda.ClosureSquareData i} (closed)
    {V : ℕ → Tuple (home.tame p.zone count apart)} (O : ∀ l, (FormsAsCovers.Summit.Closed.tames home.hosts p.zone count apart closed tripleUltrafilter).Over (V l) 𝕊.surface.F)
    (group : ∀ l, (V l).group = (home.hosts.action p.zone).fixing (Closed.square 𝕊.surface.F home.k home.σ)) (splits : (home.ground p.zone count apart).SplitsAt tripleUltrafilter) {C δ} (pos : 0 ≤ C)
    {t : ∀ l, (V l).Test C} (solved : ∀ l [(home.tame p.zone count apart).IsNormal] (D : LieCover 𝕊.Λ) (x cl), (V l).IsSub x →
      home.hosts.isGeneric.algebraic 𝕊.surface.F tripleUltrafilter cl ((home.hosts.isGeneric.whole tripleUltrafilter).incl x) →
      (home.tame p.zone count apart).Fixes (p.group home.hosts D ⊓ (V l).group) x → p.Solved 𝕊.Fr home.hosts 𝕊.recurrence (t l) δ x) :
    haveI := (FormsAsCovers.Summit.Closed.tames home.hosts p.zone count apart closed tripleUltrafilter).isNormal; Exhaust (A := home.tame p.zone count apart) (V := V) (O · |>.closure) t δ := by
  have := (FormsAsCovers.Summit.Closed.tames home.hosts p.zone count apart closed tripleUltrafilter).isNormal
  refine p.exhaust (Fr := 𝕊.Fr) home.hosts 𝕊.abs (h := 𝕊.recurrence) (F := tower.towerLevels.C) (fun D f k => (tower.solutions D).exists.imp fun _ l => (l f k).imp fun _ => And.right) splits pos
    (fun l => ?_) fun l D x sub => solved l D _ closed sub ?_
  · rw [group]; exact ⟨(home.hosts.action p.zone).isClosed_fixing _, fun i _ m => (obeys.exhausts.mem_fixing p home.hosts).1 m i⟩
  exact (congrArg (home.hosts.isGeneric.algebraic 𝕊.surface.F tripleUltrafilter closed ·) ((Closed.tames home.hosts p.zone count apart closed tripleUltrafilter).emb_lift
    (home.hosts.isGeneric.algebraic_le 𝕊.surface.F tripleUltrafilter closed) x)).mpr ((home.hosts.isGeneric.algebraic 𝕊.surface.F tripleUltrafilter closed).incl_mem x)

end

set_option maxHeartbeats 1200000 in
theorem eventually_isSolved (d K : ℕ) [NeZero d] (wide : Generic.reach d ≤ K + 2 * d + 2) {C : ℝ} (C0 : 0 ≤ C) : ∀ᶠ n : ℕ in atTop, ∀ᶠ W : ℕ in atTop, ∀ᶠ E : ℝ in atTop, ∀ [NeZero n]
    {G : Main.Given} {𝕊 : Main.Scene G} {U : ℕ → Main.Upper 𝕊} (p : Weight 𝕊.Λ) {P : Type} [Limit.Divisors P] {s : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex}
    [Generic.HasStandard (X.self.all.axes H)] [Generic.HasStandard (Y.all.axes H)] {A : 𝕊.base.counted.Atlas} {pull} {f : A.model.Lower X pull} {i : Op (Far.Const 𝕊.L) →ₒ Y.C}
    {home : Yoneda.ClosureSquareData i} {Φ : Floor H f home 𝕊.surface.F} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart inf} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω : Windows}
    {o h : Deg H} {V : Piece (Φ.sites p.zone count apart inf) Z ω o h s} {j j₀} {q : V.inner.Poles (Φ.sites p.zone count apart inf).splits}
    (Λ : RegularPieceModule V j) {𝔸 : Ends.Scalars X.self (ω.step • h)} {Θ : Strong.Ray X.self H n} (Ξ : Θ.Above Y)
    [Algebra ℚ (Op (home.tame p.zone count apart).L)] [∀ (c : (home.ground p.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
    (S : Inner.Folding.Term (𝔸 := Windows.root 𝔸) (g := (ω.first · • h)) (V.G.under (.root Y)) (q.under (.root Y)) (Λ.inner.under (.root Y)) j₀ Θ W) {l L ε δ C₁ : ℝ}
    {O : ∀ c, CellChoice j₀ c} (μ : ∀ c, (O c).StrongRankData K Θ.D C l L ε Θ.Φ) (ρ : ∀ c, (S.weak (O c)).FiniteModuleReading (K + 2 * d + 2)) (t : (V.tuple q).Test C₁),
    (∀ cell, AreLevel p cell → ∀ k, Inner.Folding.AgreeOver (Φ.sites p.zone count apart inf) o Ξ.ray (home.inner (U k).surface.F p.zone count apart) cell) →
    (∀ D : LieCover 𝕊.Λ, ∀ᶠ k in atTop, D.cover.field ≤ (U k).surface.F.field) → (∃ (D : LieCover 𝕊.Λ) (Ψ : _), p.ψ = Ψ ∘ D.q) →
    Λ.inner.IsReady (Φ.sites p.zone count apart inf).splits j Ξ.ray → (∀ x, j x ∈ (home.ground p.zone count apart).consts) →
    S.tuple.ops ⊆ (V.plain q).ops ∧ S.tuple.d = (V.plain q).d → S.π = Λ.π.under (.root Y) → ε ∈ Set.Ioc 0 1 → 0 ≤ l →
    (∀ c x y, t.t c x y = -(μ c).τ (-1) ((ρ c).mod (S.sub (O c) y) (S.sub (O c) x)) / E) → 2 ≤ C₁ → (V.plain q).irr ⊤ + ε ≤ δ → V.IsSolved p t δ := by
  refine (Inner.Folding.eventually_solved d K wide C0).mono fun n ⟨W₀, E₀, main⟩ => (eventually_ge_atTop W₀).mono fun W wide => (eventually_ge_atTop E₀).mono ?_
  rintro E large _ G 𝕊 U p P _ s X Y H _ _ A pull f i home Φ rows shared count apart inf M Z ω o h V j j₀ q Λ 𝔸 Θ Ξ _ _ S l L ε δ C₁ O μ ρ t agree cofinal ⟨_, _, level⟩ ready consts ops same
    small l0 eq two irr _ D x cl sub alg fixed c c' a b equal
  rw [V.group_eq] at fixed
  obtain ⟨k, mem⟩ := Fibres.Finer.exists_inner cofinal p home count apart level alg fixed
  specialize agree (cond · c c') ⟨Bool.rec b a, fun D g k u m => (equal D g k u m).symm⟩ k
  obtain ⟨val, range, const⟩ := home.inner_spec (F' := (U k).surface.F) p.zone count apart
  obtain ⟨⟨_, _, _, _, _, _, _, -, field, -⟩, _, -, matrix⟩ := And.intro agree.plane Λ.matrix
  have taut : Model.Over.IsTaut Λ.E.M := Λ.eq ▸ V.isBed.2.1
  have : Algebra ℚ (Op (home.inner (U k).surface.F p.zone count apart).L) := FormsAsCovers.Graph.JointVariety.ratAlgebra <|
    (RingEquiv.ofLeftInverse (f := (home.inner (U k).surface.F p.zone count apart).ι.toRingHom) (Function.leftInverse_invFun (home.inner _ p.zone count apart).ι.injective)).symm.toRingHom.comp <|
      (((UltraPower.diag tripleUltrafilter).comp j).toRingHom.comp (algebraMap ℚ Y.C)).codRestrict _ fun x => const _ fun _ => consts (algebraMap ℚ Y.C x)
  exact main S Λ.π Ξ μ ρ (D := V.termSharedConstants q) t agree taut Λ.E.regular ready consts wide (congrArg (·.app) same) val
    (Inner.Folding.isOver_one _ val const fun a k => let ⟨_, m, e⟩ := matrix a k; Inner.Folding.map_within field.within m taut V.taut e) small l0 ops.1 ops.2 (fun _ => id) eq large two irr sub
    (range x mem)

end FormsAsCovers.Summit.Prime.Term
