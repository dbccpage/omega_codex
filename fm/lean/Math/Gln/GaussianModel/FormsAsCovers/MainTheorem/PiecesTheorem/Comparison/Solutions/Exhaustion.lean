import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.AgreementTheorem
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.SolvedSubmodules

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)
open scoped Grand.Volume
open FibreRefinement (LocalTestData)

section
variable {L : Lin} [World L] [Arith L] {F : CoverField L} {P P₀ : Type} [Divisors P] {d : ℕ} [NeZero d] [Graph.Meets 1 P₀] {X : Summit.Model P d} {Y : X.Over} {W : Counted P₀}
  {H : Marked F W} {𝓣 : F.Two} {V} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 V} {A : W.Atlas} {π} {f : A.model.Lower X π} {K : (Summit.convex P).Convex} {h : Prime.Yoneda.IsBase H B A}
  {U : ConstantCompositum (toFn H f Y)} {Λ : (Prime.Yoneda.thin U.change B).Layout} {dom : ∀ v, π (Prime.Yoneda.poles H v) ∈ Deg K} {C : Prime.Ground} {T T' : C.Tame tripleUltrafilter}
  {N : Sites (h.baseComparison₂ U Λ dom) T}

set_option maxHeartbeats 200000 in
theorem Agrees.agreeOver {n} {Θ : Prime.Strong.Ray Y K n} {cell} (k : Agrees N T' cell Θ.D Θ.𝔹.h) (clears : (h.baseComparison₂ U Λ dom).Clears) (big : X.IsBig K) {o Φ z z' : Deg K} {e} {t : ℕ}
    (high : Limit.IsConvex (o - (h.baseComparison₂ U Λ dom).deg 1).1) (legs : z.1 = π (zerosOf H (1, 0)) ∧ z'.1 = π (zerosOf H (0, 1))) (slant : FibreRefinement.Slant X Φ.1 z.1 z'.1 e)
    (ray : Θ.Φ = Φ + t • (z + z')) (axes : ∃ y, Products.Lat.Divides Y y Θ.𝔹.h (d • Θ.𝔹.h.1) ∧ ∀ i, Θ.𝔹.x i = Y.all.of Θ.𝔹.h (y i)) :
    Prime.Inner.Folding.AgreeOver N o Θ T' cell := by
  obtain ⟨Ω, _, φ, Γ, 𝓢, loc, cost, pencils, field, agree⟩ := k
  obtain ⟨-, x, δ, slow⟩ : Summit.Generic.IsPencil Y.flat ((h.baseComparison₂ U Λ dom).deg (0, 1)) := by simpa [axis] using h.isPencil U Λ dom Y.flat 1 one_pos
  have start : Limit.IsConvex o.1 := sub_add_cancel o _ ▸ high.add ((h.baseComparison₂ U Λ dom).isConvex zero_le_one)
  have fit := FibreRefinement.allFit Γ N (h.hasPencils U Λ dom) pencils (isLeg_deg_fst_and_snd h U Λ dom) big slow high
  refine ⟨⟨Ω, _, φ, Γ, 𝓢, loc, cost, agree o start fit, field, pencils⟩, clears, ⟨fit, big, start⟩, fun w => ?_, axes⟩
  rw [show w • Θ.Φ = FibreRefinement.twists Φ z z' (w • ((1, t, t) : ℝ × ℝ × ℝ)) by rw [map_nsmul, ray]; simp [FibreRefinement.twists, Nat.cast_smul_eq_nsmul, add_assoc]]
  exact slant.exists_effective (areLegs_of_eq_zerosOf h U Λ dom legs) (nsmul_nonneg (by simp [Prod.le_def]) w)

end

variable {G : Main.Given} {𝕊 : Main.Scene G} {U : ℕ → Main.Upper 𝕊} (cofinal : ∀ C : LieCover 𝕊.Λ, ∀ᶠ k in atTop, C.cover.field ≤ (U k).surface.F.field) (p : Prime.Weight 𝕊.Λ)
  {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {i : Laurent.Op (Far.Const 𝕊.L) →ₒ Y.C}
  (M : ClosureSquareData i) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared)

include cofinal in
set_option maxHeartbeats 200000 in
theorem exists_inner [(M.tame p.zone count apart).IsNormal] {C D : LieCover 𝕊.Λ} {Ψ} (level : p.ψ = Ψ ∘ C.q) {Z cl}
    (alg : M.hosts.isGeneric.algebraic 𝕊.surface.F tripleUltrafilter cl ((M.hosts.isGeneric.whole tripleUltrafilter).incl Z))
    (fixed : (M.tame p.zone count apart).Fixes (p.group M.hosts D ⊓ (M.hosts.action p.zone).fixing (Closed.square 𝕊.surface.F M.k M.σ)) Z) :
    ∃ j, M.hosts.isGeneric.inner (U j).surface.F tripleUltrafilter ((M.hosts.isGeneric.whole tripleUltrafilter).incl Z) := by
  obtain ⟨j, a, b⟩ := ((cofinal C).and (cofinal D)).exists
  have mono {F : CoverField 𝕊.L} (l : F.field ≤ (U j).surface.F.field) : Closed.square F M.k M.σ ≤ Closed.square (U j).surface.F M.k M.σ := sup_le_sup_left ((Galois.SitedFieldEmbedding.range_le _).2 fun _ _ _ => by
    rw [← Closed.toClosure_finer l]; exact (M.σ.comp (Closed.toClosure _)).range_self _) _
  have anti {F} (l) : (M.hosts.action p.zone).fixing (Closed.square (U j).surface.F M.k M.σ) ≤ (M.hosts.action p.zone).fixing (Closed.square F M.k M.σ) :=
    fun _ m _ _ _ k => m (@mono F l _ _ _ k)
  have below := le_inf (anti (F := .of D.cover) b) (anti (U j).hom.surface.le)
  have same := p.fixedBy_above M.hosts level (mono (F := .of C.cover) a)
  have closed := (M.hosts.action p.zone).isClosed_fixing (Closed.square (U j).surface.F M.k M.σ)
  generalize (M.hosts.action p.zone).fixing (Closed.square (U j).surface.F M.k M.σ) = V at below same closed
  exact ⟨j, ClosureSquareData.mem_inner (M := M) (F := 𝕊.surface.F) (F' := (U j).surface.F) (V := V) (Z := Z) (cl := cl) p.zone count apart (U j).hom.surface.le closed same alg fun g m => fixed g (below <| m ·)⟩

theorem hasUnits_top (C : Main.Choices G) : HasUnits C.top := ((hasUnits_square C.atlases.above).line.line.line.line.line.line).over _

end FormsAsCovers.Summit.Fibres.Finer
