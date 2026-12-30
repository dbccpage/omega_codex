import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.HullComparison
import Gln.GaussianModel.RankTwo.BaseChange.Slopes.HullsDetermineHeights
import Gln.GaussianModel.RankTwo.BaseChange.Values.FunctionField

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Complete E] [Complete k] [Complete k'] {V : Variety E (Fin 2)} {S : Surf E} {T : Surf k} {T' : Surf k'}
  {f : SitedFieldEmbedding E k} {ι : Type} [Finite ι]

def Change.cancel (e : Change V T.V) (e' : Change V T'.V) (σ : PartialFieldEmb T.V.field (Fun k')) (comm : ∀ {ι : Type} [Finite ι] {X : E.Sub ι}, V.field X → σ (e X) = e' X)
    (const : ∀ {ι : Type} [Finite ι] {X : (Fun k).Sub ι}, T.V.const X → T'.V.const (σ X))
    (hull : ∀ {ι : Type} [Finite ι] {N A : (Fun k).Sub ι} {Λ : ℝ}, T.V.const N → T.V.field A → 0 ≤ Λ → Maass.rawHull T'.V.const Λ (σ N) (σ A) = Maass.rawHull T.V.const Λ N A) :
    Change T.V T'.V :=
  have field {ι : Type} [Finite ι] {X : (Fun k).Sub ι} : T.V.field X → T'.V.field (σ X) :=
    e.mem_of_generate σ (fun _ _ _ c => T'.V.le (const c)) fun _ _ _ x => comm x ▸ e'.field x
  .ofSkew σ const field (fun c h => e'.generate c fun _ _ _ x => comm x ▸ h _ _ (e.field x)) hull fun {A u v} i a p q => by
    refine tendsto_nhds_unique_of_eventuallyEq (T'.tendsto_hull i (field a) q p.le) (T.tendsto_hull i a q p.le) ((eventually_gt_atTop 0).mono fun b z => ?_)
    dsimp only; rw [σ.rk_eq a]
    obtain r | r := (exc_nonneg ⊤ A).eq_or_lt
    · simp [top_unique (excess_eq_zero₂.1 r.symm)]
    have x := Sys.over_sys.2 ⟨T.V.const.top, a, r⟩
    have y := x.map σ T.V.le (fun _ => const) fun _ => field
    have key (P : Sys E) (o : P.Over V.const V.field) (Λ) (l : 0 ≤ Λ) :
        (e'.sys P * (Maass.sys ⊤ A).map σ.toPPoint).hull T'.V.const Λ = (e.sys P * Maass.sys ⊤ A).hull T.V.const Λ := by
      have w := (e.over_sys o).mul x
      rw [← show (e.sys P).map σ.toPPoint = e'.sys P from (Sys.map_sys _ (e.field (V.le o.source)) (e.field o.kernel)).trans
        (congrArg₂ _ (comm (V.le o.source)) (comm o.kernel)), ← Sys.map_mul _ T.V.le (e.over_sys o) x]
      exact (Sys.hull_sys ..).trans (congrArg₂ _ (hull w.source w.kernel l) (σ.exc_apply_apply (T.V.le w.source) w.kernel))
    have w j : 0 < Function.update (fun _ => b) i v j := by rw [Function.update_apply]; positivity
    have l : 0 ≤ (v + u) * b := by positivity
    rw [← (e.hull_le_hull e' x y (fun P o Λ l => (key P o Λ l).le) w l).antisymm (e'.hull_le_hull e y x (fun P o Λ l => (key P o Λ l).ge) w l),
      Sys.map_sys _ T.V.field.top a]
    simp

@[simp] theorem Change.cancel_toPartialFieldEmb (e : Change V T.V) (e' : Change V T'.V) (σ a b c) : (e.cancel e' σ @a @b @c).toPartialFieldEmb = σ := rfl

omit [Complete E] [Complete k] in
@[simp] theorem Fun.point_toPoint (f : SitedFieldEmbedding E k) (Y : (Fun E).Sub ι) : Fun.point f.toPoint Y = Fun.map f Y := by obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp

omit [Complete E] [Complete k] [Complete k'] in
theorem Fun.point_map {x : Point k k'} {f' : SitedFieldEmbedding E k'} (e : x.comp f.toPoint = f'.toPoint) (Y : (Fun E).Sub ι) : Fun.point x (Fun.map f Y) = Fun.map f' Y := by
  obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
  simpa using congrArg (fun z : Point E k' => ulim (hyperfilter ℕ) fun n => z (y n)) e

theorem Surf.const_point (x : Point k k') {Y : (Fun k).Sub ι} (c : T.V.const Y) : T'.V.const (Fun.point x Y) := by
  rw [Surf.const_eq, SitedFieldEmbedding.range_apply] at c ⊢
  obtain ⟨Y, rfl⟩ := c
  exact ⟨x Y, (Point.uprod_udiag (fun _ => x) Y).symm⟩

namespace Surf.IsChange
variable (h : S.IsChange T f)

@[irreducible] def toChange : Change S.V T.V := h.choose

theorem toChange_apply (Y : (Fun E).Sub ι) : h.toChange Y = Fun.map f Y := by unfold toChange; rw [h.choose_spec]; rfl

theorem toChange_sys (X) : h.toChange.sys X = Fun.sys f.toPoint X := by simp [Sys.map, toChange_apply]

end Surf.IsChange
end RankTwoForms
