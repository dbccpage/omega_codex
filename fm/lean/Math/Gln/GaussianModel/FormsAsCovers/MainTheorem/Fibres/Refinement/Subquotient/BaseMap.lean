import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.TotalSpaceBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SurfaceMonomials

noncomputable section
namespace FormsAsCovers.Summit
open Filter

namespace Counted.Base
open Grand Grand.Limit FormsAsCovers.Graph

variable {P P' : Type} {d d' e e' : ℕ} [Meets d P] [Meets d' P'] {W : Counted P} {W' : Counted P'} {π : (P → ℝ) → P' → ℝ}

variable (π) in
structure Link (B : W.Base e) (B' : W'.Base e') where
  hom : B.source.Hom B'.source
  isPull : IsPull π
  le : π majorant ≤ majorant ∧ π weak ≤ weak
  val (ψ) : (B'.val · (hom.exp ψ)) = π (B.val · ψ)

namespace Link
variable {B : W.Base e} {B' : W'.Base e'} (f : Link π B B') {v : P → ℝ}

include f in
theorem isLimit (h : IsLimit B.val v) : IsLimit B'.val (π v) := fun ε pos => by
  obtain ⟨Δ, q, l⟩ := h ε pos
  refine ⟨_, q.comp f.hom.exp, fun p => ?_⟩
  obtain ⟨x, k⟩ | k := f.isPull.1 p
  · rw [k, show (B'.val p).comp f.hom.exp = B.val x from AddMonoidHom.ext fun ψ => (congrFun (f.val ψ) p).trans (k _)]
    exact (l x).trans (mul_le_mul_of_nonneg_left ((k _).ge.trans (f.le.2 p)) pos.le)
  rw [k, show (B'.val p).comp f.hom.exp = 0 from AddMonoidHom.ext fun ψ => (congrFun (f.val ψ) p).trans (k _)]
  obtain ⟨s, ne, rfl⟩ := q
  simpa using (mul_pos pos (weak_pos p)).le

abbrev base : W'.Base e' := { B' with
  size := B'.size ⊔ π B.size
  convex := Divisors.sup_mem B'.convex (f.isPull.convex B.convex)
  nonneg := le_sup_of_le_left B'.nonneg
  le := sup_le B'.le ((f.isPull.monotone B.le).trans f.le.1)
  limit ε pos := let ⟨_, a, x⟩ := B'.limit ε pos; let ⟨_, b, y⟩ := f.isLimit B.limit ε pos
    ⟨_, a.sup b, fun p => (abs_max_sub_max_le_max ..).trans (max_le (x p) (y p))⟩
  bound ψ := let ⟨M, l⟩ := B'.bound ψ; ⟨|M|, fun p => (l p).trans (mul_le_mul (le_abs_self M) le_sup_left (B'.nonneg p) (abs_nonneg M))⟩ }

def pull : (B.Place → ℝ) →ₗ[ℝ] f.base.Place → ℝ := .funLeft ℝ ℝ Place.val ∘ₗ f.isPull.linear ∘ₗ B.pull

theorem pull_apply (u p) : f.pull u p = π (B.pull u) p.1 := rfl

theorem pulls : IsPull f.pull := by
  refine ⟨fun p => ?_, fun {u} c => ?_⟩
  · obtain ⟨x, k⟩ | k := f.isPull.1 p.1
    exacts [(B.isPull.1 x).imp (.imp fun _ h u => (k _).trans (h u)) fun h u => (k _).trans (h u), .inr fun _ => k _]
  obtain ⟨c, lim, M, l⟩ := isConvex_iff.1 c
  refine Descends.isConvex (B := f.base) ⟨f.isPull.convex c, f.isLimit lim, |M|, fun p => ?_⟩
  obtain ⟨x, k⟩ | k := f.isPull.1 p <;> rw [k]
  exacts [(l x).trans (mul_le_mul (le_abs_self M) (le_sup_of_le_right (k _).ge) (B.nonneg x) (abs_nonneg M)), abs_zero.trans_le (mul_nonneg (abs_nonneg M) (f.base.nonneg p))]

theorem eventually_hom (A : B.counted.Atlas) : ∀ᶠ A' in f.base.counted.aligned, ∃ g : A.model.Hom A'.model f.pull, g.change = f.hom.change :=
  (A.eventually_maps (W' := f.base.counted) f.hom).mono fun _ h => ⟨Atlas.hom h f.pulls
    (fun ψ => funext fun p => (congrFun (f.val ψ) p.1).trans (congrArg (π · p.1) (descends_unit ψ).pull_eq.symm))
    ⟨1, one_pos, fun p => ((f.isPull.monotone (b := weak) (fun x => B.cases x (fun q => (pull_val q).le) fun x z => (pull_zero z).trans_le (weak_pos x).le) p.1).trans
      (f.le.2 p.1)).trans (one_mul _).ge⟩, rfl⟩

end Link
end Counted.Base

namespace Total
open GaussianFoundations GaussianFoundations.Galois Maass Grand FormsAsCovers.Powers FormsAsCovers.Period FormsAsCovers.Cover.Model NumberField
open FormsAsCovers.Cover.ClassField (sqMap)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S₀ S : Surface L n}

set_option maxHeartbeats 800000 in
theorem Surface.Hom.exists_low (f : S₀.Hom S) {T₀ : Core 𝓖 𝓗 S₀} {T : Core 𝓖 𝓗 S} (same : T₀.ground = T.ground) (a : T₀.IsFull) (b : T.IsFull) : ∃ g : a.source.Hom b.source,
    (∀ ψ, b.hom.exp (g.exp ψ) = f.exp 𝓖 𝓗 (a.hom.exp ψ)) ∧ ∀ {ι : Type} [Finite ι] (A : S₀.F.Sq.Sub ι), g.emb (a.holds.emb A) = b.holds.emb (sqMap f.le A) := by
  obtain ⟨_, _, G, C₀⟩ := T₀
  obtain ⟨_, _, _, C⟩ := T
  cases same
  have le : a.host.field ≤ b.host.field := iSup_mono fun
    | some _ => le_rfl
    | none => (SitedFieldEmbedding.range_le _).2 fun _ _ A => (SitedFieldEmbedding.range_apply _).2 ⟨sqMap f.le A, toField_sqMap f.le G.B A⟩
  let e : a.source.E →+ b.source.E := .mk' (fun v j => f.onFactor 𝓖 𝓗 (Core.lower j) (v j)) fun _ _ => funext fun _ => map_add ..
  have single (j ψ) : e (Pi.single j ψ) = Pi.single j (f.onFactor 𝓖 𝓗 (Core.lower j) ψ) :=
    funext (Pi.apply_single (fun j => f.onFactor 𝓖 𝓗 (Core.lower j)) (fun _ => map_zero _) j ψ)
  have square {ι : Type} [Finite ι] (A : S₀.F.Sq.Sub ι) : SubField.inclusion le (a.holds.emb A) = b.holds.emb (sqMap f.le A) :=
    Host.ext _ ((SubField.incl_inclusion ..).trans ((a.has.incl_emb none A).trans ((toField_sqMap f.le G.B A).symm.trans (b.has.incl_emb none _).symm)))
  have maps : Compositum.Maps (SubField.inclusion le) a.source.𝓚 b.source.𝓚 e := ⟨fun m => (Host.consts_iff _).2 (by simpa using (Host.consts_iff _).1 m),
    fun _ X => Host.ext _ ((SubField.incl_inclusion le _).trans ((a.host.incl_scale _ X).trans ((congrArg _ (SubField.incl_inclusion le X).symm).trans (b.host.incl_scale _ _).symm))), fun
      | some _ => ⟨some (), _, _, maps_id _, fun A => Host.ext _ ((SubField.incl_inclusion ..).trans ((a.has.incl_emb (some ()) A).trans (b.has.incl_emb (some ()) A).symm)), single (some ())⟩
      | none => ⟨none, _, _, f.maps, square, single none⟩⟩
  refine ⟨.ofMaps maps (.piMap fun _ => f.onFactor_injective _) fun A ⟨C, _, k⟩ =>
    ⟨_, SitedFieldEmbedding.range_self _ C, .trans (Host.ext _ ((SubField.incl_inclusion le _).trans (by simp))) k⟩, fun ψ => ?_, square⟩
  refine DFunLike.congr_fun (f := b.hom.exp.comp e) (g := (f.exp 𝓖 𝓗).comp a.hom.exp) (AddMonoidHom.functions_ext _ _ _ fun j ψ => ?_) ψ
  exact ((congrArg b.hom.exp (single j ψ)).trans (Square.expMap_single (g := Core.lower) ..)).trans
    ((congrArg (f.exp 𝓖 𝓗) (Square.expMap_single (g := Core.lower) ..)).trans (f.exp_single ..)).symm

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {T₀ : Total 𝓖 𝓗 S₀} {T : Total 𝓖 𝓗 S} (f : T₀.Hom T) (a : T₀.IsFull) (b : T.IsFull)

def Hom.link : (T₀.toBase a).Link f.pull (Far.Wild.Base.chained T b) := have h := f.surface.exists_low f.ground a b
  ⟨h.choose, f.isPull, forall_and.1 fun p => by
    obtain ⟨-, k⟩ | ⟨q, -, k, l⟩ := f.pull_cases p <;> rw [k, k]; exacts [⟨(Limit.majorant_pos p).le, (FormsAsCovers.Graph.weak_pos p).le⟩, l],
    fun ψ => funext fun p => (congrArg (T.val p) (h.choose_spec.1 ψ)).trans (f.val_exp p _)⟩

theorem Hom.link_emb {ι : Type} [Finite ι] (A : S₀.F.Sq.Sub ι) : (f.link a b).hom.emb (a.holds.emb A) = b.holds.emb (sqMap f.surface.le A) :=
  (f.surface.exists_low f.ground a b).choose_spec.2 A

end Total
end FormsAsCovers.Summit
