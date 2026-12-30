import Gln.GaussianModel.QuaternionForms.GlobalCurve.Defs

noncomputable section
namespace QuaternionForms.Global
open GaussianFoundations.Laurent Set Function MeasureTheory
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries
variable {L B B' : Type} [CField L] [NRing B] [NRing B'] {Z : Flow} {c : Const L →ᵣ B} {α : Translations L Z}

instance hasConst_entire : HasConst (Entire L) := ⟨_, _, _, (entire L).serves⟩

@[simp] theorem move_one (x : Var c) : α.move 1 x = x := Var.ext (by simp)
@[simp] theorem move_move (σ τ : Z) (x : Var c) : α.move σ (α.move τ x) = α.move (σ * τ) x := Var.ext (by simp [α.ent_mul])

theorem Var.map_pair {c' : Const L →ᵣ B'} {x y : Var c} (φ : B →ᵣ B') (x' y' : Var c') (f : Two L) (l : ∀ a, φ (x a) = x' a := by simp)
    (r : ∀ a, φ (y a) = y' a := by simp) : φ (x.pair y f) = x'.pair y' f :=
  DFunLike.congr_fun (Two.hom_ext (φ := φ.comp (x.pair y)) (by simpa) (by simpa)) f

def Ideals.of (Γ : Ideals α) (P : Profile Z) (x y : Var c) : RIdeal B := RIdeal.push (x.pair y) (Γ.I P)

namespace Line
variable (T : Line L)

def fibre : Act (Entire L) (Const L) := (Series.constantCoeffHom Unit (Const L)).toAct.comp T.act

@[simp] theorem fibre_apply (a) : T.fibre a = PowerSeries.constantCoeff (T.act a) := rfl
instance : T.fibre.Unital := ⟨by simp⟩

structure Parts where
  toFun : Set (RankType (Entire L)) → (Const L)⟦X⟧
  univ : toFun .univ = 1
  mul {V W} : MeasurableSet V → MeasurableSet W → toFun V * toFun W = toFun (V ∩ W)
  add {V W} : MeasurableSet V → MeasurableSet W → Disjoint V W → toFun V + toFun W = toFun (V ∪ W)
  constantCoeff {V} : MeasurableSet V → PowerSeries.constantCoeff (toFun V) = T.fibre.event V
  smul (V) {g : 𝔖} : g • T.act = T.act → g • toFun V = toFun V
  commute (V) {a} : a ⫫ T.act → Commute (toFun V) (T.act a)

instance : CoeFun T.Parts fun _ => Set (RankType (Entire L)) → (Const L)⟦X⟧ := ⟨Parts.toFun⟩

variable {T} in
def Parts.order (e : T.Parts) (a : Entire L) (V : Set (RankType (Entire L))) : ℝ≥0∞ := .ofReal T.unit * SRk (img (e V)) (img (T.act a))

end Line
end QuaternionForms.Global
