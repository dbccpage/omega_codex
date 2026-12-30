import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.LastClausesDefs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.TermData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.ExactEventualTerms

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
namespace FormsAsCovers.Summit.Main.AssembledFrameData
open Filter Topology Choices GaussianFoundations.Laurent Grand Grand.Variety
open GaussianFoundations (Lin Site)
open Grand.Limit (IsConvex majorant)
open Prime.Term (TestConstants Query Floor)
open Prime.Rays (IsLow Likens)
open Robustness.Covers (Cvx)
attribute [local instance] Prime.Settled.field
variable {G : Given} {C : Choices G} [C.HasGrids] {𝔸 : C.base.counted.Atlas} {Q H} {F : C.Frame Q H} {g : 𝔸.model.Hom C.total C.base.pull} {κ a π size letters y K ε cost η}
  {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} {δ : Dials} {m : ℝ} {P : 𝔅.Placing δ m} {S : C.Shared 𝔸} {s : ℚ} {w : Prime.Weight C.Λ} {rows shared : Set Site}
  {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {ρ ι : Type} [Fintype ρ]
open Summit.Prime Prime.Strong Prime.Inner.Folding Prime.Term

theorem upon_eq {K P : Type} [OpField K] [Algebra ℚ K] [Limit.Divisors P] {d} {X : Summit.Model P d} {e : X.k →ₒ K} (Z Z' : Upon X e) : Z.base.flat.change.j = Z'.base.flat.change.j := by
  obtain ⟨_, ⟨i, _, _⟩, (p : i = e)⟩ := Z; obtain ⟨_, ⟨j, _, _⟩, (q : j = e)⟩ := Z'; subst p q; rfl

variable (𝔅) in
abbrev scalars (n : F.ι) (x : C.top.k) : Op 𝔅.home.Ω :=
  Variety.emb (Yoneda.Bunch (𝔅.𝕊.stage.Y n).C) _ (Yoneda.Bunch.incl (UltraPower.diag Variety.late (UltraPower.diag Variety.late ((𝔅.𝕊.Z n).base.flat.change.j x))))

theorem consts_eq (n n') : 𝔅.consts n = 𝔅.consts n' ∧ ∀ x, 𝔅.scalars n x = 𝔅.scalars n' x := have e := upon_eq (𝔅.𝕊.Z n) (𝔅.𝕊.Z n')
  ⟨congrArg (fun j => ((Variety.emb (Yoneda.Bunch (𝔅.𝕊.stage.Y n).C) (Op 𝔅.home.Ω)).comp Yoneda.Bunch.incl).comp (UltraPower.map Variety.late (UltraPower.map Variety.late j))) e,
    fun x => congrArg (fun j : C.top.k →ₒ _ => Variety.emb (Yoneda.Bunch (𝔅.𝕊.stage.Y n).C) (Op 𝔅.home.Ω) (Yoneda.Bunch.incl (UltraPower.diag Variety.late (UltraPower.diag Variety.late (j x))))) e⟩

theorem wall_le {x y : ℝ} {i : ℕ} (z : 0 ≤ y) : x⁺ ≤ (x - i • y)⁺ + i * y := nsmul_eq_mul i y ▸ sup_le (sub_le_iff_le_add.1 (le_posPart _)) (by positivity)

omit [C.HasGrids] [Fintype ρ] in
theorem Likeness.nonneg (ℓ : Likeness C H s ρ) (i) : 0 ≤ (ℓ.K i).1 := (ℓ.wall i).symm ▸ fun _ => posPart_nonneg (α := ℝ) _

variable (P) in
abbrev Placing.tick (x : Query.Task P.place) (n : F.ι) : Deg H := (x.job 𝔅.late).𝔥 n

variable {x : Query.Task P.place} (t : P.Term S s w count apart x)

def Placing.Term.IsThin (D V θ ε : ℝ) : Prop := t.T.bed.IsThin (beforeFlow C) ((D * (2 ^ π.Δ.i : ℕ) + P.k x.toSpot : ℝ) • P.tick x t.n) V θ ε

variable [NeZero δ.N] [Algebra ℚ (Op (𝔅.home.tame w.zone count apart).L)] [∀ (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

theorem Placing.Term.exists_bundle {ℓ : Likeness C H s ρ} {M u n R} (owns : ℓ.ArisesFromRankFunctions M t u) (roomy : P.IsRoomy) (stock : S.B.AbsorbsExponent) (large : ∃ δ > (0 : ℝ), δ • majorant ≤ H.1)
    (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) (base : ∀ i, Robustness.Along.IsBase (Y := C.top.self) (ℓ.Z i) (ground g) R (within 𝔸 (vertices C))) (le : n ≤ δ.W) (E0 : δ.E ≠ 0) (n₀ splits) :
    ∃ (b : Bundle δ.N δ.W H (𝔅.home.tame w.zone count apart) splits (𝕏 := C.top) (𝔅.consts n₀)) (𝓞 U : _),
      b.IsSet (t.T.V.plain t.T.V.poles) 𝓞 (Robustness.Along.exps (ground g) (within 𝔸 (vertices C))) (bareHom S.B.holds (ground g))
        (fun x => QuaternionForms.move (Yoneda.spectators (𝔅.home.ground w.zone count apart)).1 (Term.value S.B.holds (ground g) 𝔅.home (𝔅.scalars n₀) x)) (beforeFlow C) U ℓ.Z ℓ.K ℓ.β ∧
      Nonempty (b.Probe ℓ.Good ℓ.K ℓ.β n M δ.K ℓ.ε δ.E u) ∧ b.Θ.𝔹.h = 2 ^ π.Δ.i • P.tick x t.n ∧ (∀ ⦃D V θ ε⦄, t.IsThin D V θ ε → b.IsThin 𝓞 (beforeFlow C) D V θ ε) ∧
      ∀ ⦃𝓠 a⦄, b.F.IsFraction b.p 𝓠 a → (t.T.V.G.under (.root _)).IsFraction (t.T.V.poles.under (.root _)) 𝓠 a :=
  have wide := (exists_polarisation t.Φ.base).choose_spec
  RegularPieceModule.AdaptedRay.exists_bundle (a := t.aim) owns c (t.T.bed.isLean (t.flows.undoes.isMonomial w.zone count apart t.inf stock wide.1 wide.2)) t.T.poles (Yoneda.Placing.site_eq _)
    (funext (consts_eq (𝔅 := 𝔅) t.n n₀).2 ▸ t.flows.undoes.obeys t.T.bed) large (Weak.isConvex_of_ample ((x.job 𝔅.late).ample t.n).2.1) (roomy.early x.toSpot) (P.places x.toSpot).start le E0
    ⟨(t.Φ.baseComparison₃.nonneg (Prod.mk_le_mk.2 ⟨(inv_pos.2 (Real.exp_pos _)).le, (inv_pos.2 (Real.exp_pos _)).le⟩)).trans_eq t.flows.beforeFlow, t.flows.below⟩
    (ℓ.low.imp fun _ => .imp_right (.imp_left (below_floor t.flows).trans)) (fun i => ⟨(base i).isFilled.onBase, (base i).cvx⟩)
    (fun i => ⟨ℓ.nonneg i, ℓ.dom i, fun p => (congrFun t.aimed.supportCondition p).trans_le ((wall_le (i := i) (C.pr (C.place 0 p)).det.z_nonneg).trans
      (congrArg₂ (fun x y : ℝ => x + i * y) (congrFun (ℓ.wall i) p) (congrFun t.aimed.unit p)).ge)⟩)
    ⟨_, (congrArg (Generic.HasNarrowDenominators C.top · _) t.aimed.unit).mpr (fading_top C 0).2⟩ (consts_eq t.n n₀).1 splits

end FormsAsCovers.Summit.Main.AssembledFrameData
