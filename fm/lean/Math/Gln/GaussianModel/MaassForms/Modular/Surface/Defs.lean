import Gln.GaussianModel.MaassForms.Lamination.Tree.Divisors
import Gln.GaussianModel.MaassForms.Line.Plane
import Gln.GaussianModel.MaassForms.Curve.Defs

noncomputable section
namespace Maass.Modular
open GaussianFoundations Adelic Lamination Line Filter Topology Matrix MeasureTheory
open scoped MatrixGroups CompactlySupported

variable {ℓ : ℕ} [Fact ℓ.Prime]

abbrev Shape := C_c(Fin 2 → ℝ, ℝ)

theorem isClopen_integral : IsClopen (Line.integral ℓ : Set (Plane ℓ)) :=
  have o : IsOpen (Line.integral ℓ : Set (Plane ℓ)) := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_univ.prod (isOpen_box one_ne_zero)
  ⟨AddSubgroup.isClosed_of_isOpen _ o, o⟩

variable (ℓ) in
def Shape.div (φ : Shape) : Div ℓ :=
  divisor ((Line.integral ℓ : Set (Plane ℓ)).indicator fun u => max (φ fun i => (u i).1) 0) (Set.indicator_nonneg (by simp))
    (isClopen_integral.continuous_indicator ((map_continuous φ).comp (by fun_prop) |>.max continuous_const)) <| by
    refine .intro ((φ.hasCompactSupport.prod (isCompact_univ_pi fun _ : Fin 2 => isCompact_Zhat (ℓ := ℓ))).image
      (f := fun p i => (p.1 i, p.2 i)) (by fun_prop)) fun u h => Set.indicator_apply_eq_zero.2 fun m => ?_
    rw [image_eq_zero_of_notMem_tsupport fun n => h ⟨(_, fun i => (u i).2), ⟨n, fun i _ => (m i trivial).2⟩, rfl⟩, max_self]

def Under (δ η : ℝ) (φ ψ : Shape) : Prop := ∀ u v, 0 < φ u → dist u v ≤ δ → φ u + η ≤ ψ v

structure Fits (R s : ℝ) (φ : Shape) : Prop where
  nonneg (u) : 0 ≤ φ u
  le (u) : φ u ≤ s
  norm_le (u) : φ u ≠ 0 → ‖u‖ ≤ R

structure IsThin (R δ η : ℝ) (β : Profile (𝔾 ℓ)) : Prop where
  δ_pos : 0 < δ
  δ_le : δ ≤ R
  η_pos : 0 < η
  le (g) : β g ≤ η / 2
  moves (g) : 0 < β g → ∃ r, ∃ κ ∈ U ℓ 1, g = real r * κ ∧ ∀ v, ‖v‖ ≤ 2 * R ∨ ‖r.1 *ᵥ v‖ ≤ 2 * R → dist (r.1 *ᵥ v) v ≤ δ / 2

variable {k : Lin} [Tensor k] [Complete k] {Z : InvariantVertexPoints ℓ} {ι : Type} [Fintype ι]

def onLine (T : Frame k (Shift ℓ) (Plane ℓ)) (g : GL (Fin 2) (𝔸 ℓ)) (A : ι → Shape) (Y : ι → k.Sub Unit) : k.Sub Unit :=
  T.K 0 ⊓ Finset.univ.inf fun i => T.K (pull g (Shape.div ℓ (A i))) ⊔ Y i

structure Surface (T : Frame k (𝔾 ℓ) Z.Pt) (R s : ℝ) where
  unit : ℝ
  sites : Set Site
  van (φ : Shape) : k.Sub Unit
  fn : k.Sub Unit
  unit_pos : 0 < unit
  countable : sites.Countable
  disjoint : Disjoint T.sites sites
  on_van (φ) : On sites (van φ)
  van_sup (φ ψ) : van (φ ⊔ ψ) = van φ ⊓ van ψ
  rk_van {φ} : Fits R s φ → rk (van φ) = rk (van 0) - unit * ∫ u, φ u
  on_fn : On (T.sites ∪ sites) fn
  fn_le : fn ≤ T.K 0 ⊓ van 0

namespace Surface
variable {T : Frame k (𝔾 ℓ) Z.Pt} {R s : ℝ} (𝒮 : Surface T R s)

def obey (E : Divisor (𝔾 ℓ) Z.Pt) (φ : ι → Shape) (Y : ι → k.Sub Unit) : k.Sub Unit :=
  𝒮.fn ⊓ Finset.univ.inf fun i => 𝒮.van (φ i) ⊔ T.K E ⊔ Y i

structure Fibre (E B : Divisor (𝔾 ℓ) Z.Pt) (T' : Frame k (Shift ℓ) (Plane ℓ)) (g : GL (Fin 2) (𝔸 ℓ)) (δ η : ℝ) (Q : Shape) (S : Set Site) : Prop where
  rk_le {ι : Type} [Fintype ι] {φ A : ι → Shape} {Y} : (∀ i, Fits R s (φ i) ∧ Under δ η (A i) (φ i) ∧ (∀ u, 0 < Q u → φ i u = 0) ∧ On S (Y i)) →
    exc (𝒮.obey (E + B) φ Y ⊓ T.K E) (T.K (E + B)) ≤ T.unit * 𝒮.unit * B.mass * (rk (onLine T' g A Y) / T'.unit)
  exc_le {ι κ : Type} [Fintype ι] [Fintype κ] {φ A : ι → Shape} {φ' A' : κ → Shape} {Y Y'} :
    (∀ i, Fits R s (φ i) ∧ Under δ η (A i) (φ i) ∧ (∀ u, 0 < Q u → φ i u = 0) ∧ On S (Y i)) →
    (∀ j, Fits R s (φ' j) ∧ Under δ η (φ' j) (A' j) ∧ (∀ u, 0 < Q u → A' j u = 0) ∧ On S (Y' j)) →
      exc (𝒮.obey (E + B) φ Y ⊓ T.K E) (𝒮.obey (E + B) φ' Y') ≤ T.unit * 𝒮.unit * B.mass * (exc (onLine T' g A Y) (onLine T' g A' Y') / T'.unit)

end Surface

def HasSurface (C : Curve k (𝔾 ℓ) Z.Pt) {I : Type} (z : I → Z) (Λ : I → Curve k (Shift ℓ) (Plane ℓ)) (c : ℝ) : Prop :=
  ∀ {R s w : ℝ} {P : Shape} {S : Set Site}, 0 < R → 0 < s → c * s < w → Fits R s P → S.Countable →
    ∃ T ∈ C.frames, ∃ 𝒮 : Surface T R s, T.width = w ∧ Disjoint S (T.sites ∪ 𝒮.sites) ∧ T.unit * 𝒮.unit * ((w - c * s) * ∫ u, P u) ≤ rk 𝒮.fn ∧
      ∀ (i) (g : AdelicGLRationalDet ℓ) (E) {β δ η Q D}, IsThin R δ η β → Under δ η P Q → 0 ≤ Q → (∫ u, Q u) + η < D →
        ∃ T' ∈ (Λ i).frames, T'.width = D ∧ Disjoint S T'.sites ∧ 𝒮.Fibre E (β.about (pt (cls g) (z i))) T' g δ η Q S

end Maass.Modular
