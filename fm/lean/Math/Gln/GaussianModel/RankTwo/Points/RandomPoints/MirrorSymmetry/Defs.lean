import Gln.GaussianModel.RankTwo.Points.RandomPoints.Defs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Definable
import Gln.GaussianModel.RankTwo.Points.Values.Symmetry
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.ReducedTests

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Lin.Sub Filter Topology Equiv ValuedField

variable {E K : Lin} [Tensor E] [Tensor K] {α ι κ : Type} [Finite α] [Finite ι] [Finite κ] {n : ℕ} {θ : ℝ}

variable (E n ι) in
abbrev PointExpr := Expr (⊤ : SubField E).toClass (fun _ : Perm Site × Fin n × Member => Unit) ι

namespace PointExpr
variable (e : PointExpr E ι n) (e' : PointExpr E κ n) (j : SitedFieldEmbedding E K) (A : Fin n → Member → K.Sub Unit)

def value : K.Sub ι := e.eval (j.toPartialFieldEmb ⊤).toPHom fun g => perm g.1 (A g.2.1 g.2.2)

theorem value_eq : e.value j A = (j e.K).relImage (blockOf A.uncurry (e.g · |>.1) (e.g · |>.2)) := rfl

def const (C : E.Sub ι) : PointExpr E ι n := (Expr.exists_const _ (X := C) trivial).choose
def prod : PointExpr E (ι ⊕ κ) n := (e.exists_prod e').choose
def block (p : α → Perm Site) (x : α → Fin n × Member) : PointExpr E (Σ _ : α, Unit) n := ⟨α, fun a => (p a, x a), relOfMat 1, trivial⟩

@[simp] theorem value_const (C : E.Sub ι) : (const C).value j A = j C := (Expr.exists_const (C := (⊤ : SubField E).toClass) _ (X := C) trivial).choose_spec ..
@[simp] theorem value_prod : (e.prod e').value j A = (e.value j A).prod (e'.value j A) := (e.exists_prod e').choose_spec ..
@[simp] theorem value_block (p : α → Perm Site) (x) : (block p x).value j A = blockOf A.uncurry p x := by
  change (j (relOfMat 1)).relImage (blockOf A.uncurry p x) = _; simp

end PointExpr

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}

namespace Far
variable (F : Far W) {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

structure Statistic (T : F.K.Sub ι → β) : Prop where
  congr {X X'} : SameReducedTests 1 X X' → T X' = T X
  measurable {P : Type} {A : (F.I → P) → F.K.Sub ι} : F.limit.Definable A → Measurable fun z => T (A z)

namespace Statistic
variable {F} (M : Mat ι κ) {T : F.K.Sub ι → β} {U : F.K.Sub ι → γ}

theorem test (p : 0 < θ) : F.Statistic (test θ M) := ⟨fun h => by simpa using h.test_eq M p, (·.measurable_test M)⟩
theorem rk_map : F.Statistic fun X => rk (X.map M) := ⟨(·.rk_map M), fun h => (h.map M).measurable_rk⟩
theorem rk_map_red : F.Statistic fun X => rk ((ValuedField.red X).map M) := ⟨(·.rk_map_red M), (·.measurable_rk_map_red M)⟩
theorem comp (h : F.Statistic T) {φ : β → γ} (m : Measurable φ) : F.Statistic fun X => φ (T X) := ⟨fun s => congrArg φ (h.congr s), fun d => m.comp (h.measurable d)⟩
theorem prod (h : F.Statistic T) (k : F.Statistic U) : F.Statistic fun X => (T X, U X) :=
  ⟨fun s => Prod.ext (h.congr s) (k.congr s), fun d => (h.measurable d).prodMk (k.measurable d)⟩
theorem pi {α : Type*} {T : α → F.K.Sub ι → β} (h : ∀ a, F.Statistic (T a)) : F.Statistic fun X a => T a X :=
  ⟨fun s => funext fun a => (h a).congr s, fun d => measurable_pi_iff.2 fun a => (h a).measurable d⟩

end Statistic

variable (Y : Rules W) (f : SitedFieldEmbedding S.const.lin F.K) (e : PointExpr S.const.lin ι n)

abbrev eval (z : Fin n → F.Pt) : F.K.Sub ι := e.value f fun k => F.value Y (z k)

abbrev evalBy (σ : Symmetry S) (z : Fin n → F.Pt) : F.K.Sub ι := e.value (f.comp σ.const) fun k m => F.value Y (z k) (σ.member m)

structure Symmetric : Prop where
  scaleLeg : ∀ᶠ z in (F.w.pow n).ae, ∀ t : Leg, SameReducedTests t (F.eval Y f e z) (F.evalBy Y f e (.act S (.ofLegs t t)) z)
  mirror {β : Type} [MeasurableSpace β] {T : F.K.Sub ι → β} (Φ : (Fin n → Lattices.Lat) → β → ℝ) : F.Statistic T → Measurable Φ.uncurry →
    (Bdd fun x : _ × _ => Φ x.1 (T x.2)) →
    (F.w.pow n fun z => Φ (fun k => F.plane (z k)) (T (F.evalBy Y f e (.mirror S) z))) = F.w.pow n fun z => Φ (fun k => F.plane (z k)) (T (F.eval Y f e z))

variable {F Y f e} in
theorem Symmetric.scale (h : F.Symmetric Y f e) : ∀ᶠ z in (F.w.pow n).ae, ∀ t > 0, SameReducedTests t (F.eval Y f e z) (F.evalBy Y f e (.act S (.of t t)) z) :=
  h.scaleLeg.mono fun _ k t p => by simpa only [Leg.coe_real p] using! k (.real t)

def IsFine : Prop := Tendsto (fun i => (F.p i, F.v i)) F.𝒰 (most W.primes)

end Far

structure Symmetries {Y : Coordinate W} (R : S.Realises Y) : Prop where
  typical {ι : Type} [Finite ι] {n} (e : PointExpr S.const.lin ι n) : ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → F.Symmetric Y.toRules f e
  fine : ∀ᶠ F in typicalFar W, F.IsFine → ∀ f, F.Embeds R f → ∀ {ι : Type} [Finite ι] {n} (e : PointExpr S.const.lin ι n), F.Symmetric Y.toRules f e

end RankTwoForms.Points
