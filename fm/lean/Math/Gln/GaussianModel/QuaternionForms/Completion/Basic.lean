import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Defs
import Gln.GaussianModel.QuaternionForms.Completion.Defs

noncomputable section
namespace QuaternionForms.Translations.Place
open GaussianFoundations.Laurent Set Function MeasureTheory Global
open GaussianFoundations (Flow)
open scoped PowerSeries
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} (o : α.Place)

def var : Var (.id (Const L)) := ⟨o.z.hom, by simp⟩

@[simp] theorem var_apply (a) : o.var a = o.z a := rfl

def orbit : Set (RankType (Entire L)) := range fun σ => α.tp σ o.z.tp

namespace Germ
variable {o} (A : o.Germ)

def const : Const L →ₒ Const A.F where
  toFun q := .mk (A.ι q) (A.mem_consts.2 ⟨q, q.mem, rfl⟩)
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  norm_map' q := A.ι.rank_map q

@[simp] theorem coe_const (q) : (A.const q : A.F) = A.ι q := rfl
theorem surjective_const : Surjective A.const := fun q => let ⟨a, m, e⟩ := A.mem_consts.1 q.mem; ⟨.mk a m, Const.ext e⟩

def base : Const L →ᵣ 𝒪 A.F := (𝒪.ofConst A.F).comp A.const.toNHom

@[simp] theorem coe_base (q) : (A.base q : A.F) = A.ι q := rfl

def y : Var A.base where
  hom := {
    toFun a := .mk (A.ι a) (A.finite.2 (by simp))
    map_one' := by ext; simp
    map_zero' := by ext; simp
    map_mul' _ _ := by ext; simp
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp }
  const _ := rfl

@[simp] theorem coe_y (a) : (A.y a : A.F) = A.ι a := rfl

def origin : Var A.base := o.var.map A.base A.base

@[simp] theorem origin_apply (a) : A.origin a = A.base (o.z a) := rfl

def Normal (Γ : Ideals α) : Prop := ∀ P : Profile Z, Len ⊤ (Γ.of P A.y A.origin) = .ofReal (P.comap (Cocompact.incl o.D)).mass

def Jets (Γ : Ideals α) (T : SeriesSpace A.F) : Prop := ∀ χ, Joint (fun a => T.actOver (𝒪.ofConst A.F) (A.y a)) A.y χ → ∀ (P : Profile Z) (s : ℝ),
  .ofReal s * .ofReal (P.comap (Cocompact.incl o.D)).mass ≤ ⨆ N : ℕ, SLen ⊤ (RIdeal.push χ (Γ.I P) ⊔ deep s ⊔ img (PowerSeries.X ^ N))

end Germ
end QuaternionForms.Translations.Place
