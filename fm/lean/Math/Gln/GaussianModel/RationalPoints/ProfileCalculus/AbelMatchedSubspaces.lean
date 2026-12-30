import Gln.GaussianModel.RationalPoints.ProfileCalculus.KernelValue
import Gln.GaussianModel.RationalPoints.Scalars.Matrix

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Rules Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z}

inductive Matched (F G : Axis c) (R : Z → ℝ) (w : ℝ) : ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι → Prop
  | off {ι : Type} [Finite ι] {N : L.Sub ι} : On F.sitesᶜ N → On G.sitesᶜ N →
    Matched F G R w (N ⊓ (F.K R ⊓ F.T (w + mass R)).pow ι) (N ⊓ (G.T w).pow ι)
  | Γ {ι : Type} [Finite ι] {Y : L.Sub ι} : F.Off Y → G.Off Y →
    Matched F G R w (F.Γ Y ⊓ (F.K R ⊓ F.T (w + mass R)).pow ι) (G.Γ Y ⊓ (G.T w).pow ι)
  | K {φ : Z → ℝ} : Profile R → Profile φ → Matched F G R w (F.K (R + φ) ⊓ F.T (w + mass R)) (G.K φ ⊓ G.T w)
  | value {y : c.Point} {φ : Z → ℝ} : y.General → Profile φ → Matched F G R w (F.value y φ ⊓ (F.K R ⊓ F.T (w + mass R))) (G.value y φ ⊓ G.T w)
  | inf_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X X' : L.Sub ι} {Y Y' : L.Sub κ} :
    Matched F G R w X X' → Matched F G R w Y Y' → Matched F G R w (X ⊓ Y.comap f) (X' ⊓ Y'.comap f)
  | map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X X' : L.Sub ι} : Matched F G R w X X' → Matched F G R w (X.map f) (X'.map f)
  | lim {ι : Type} [Finite ι] {Y Y' : ℕ → L.Sub ι} {X X' : L.Sub ι} : (∀ n, Matched F G R w (Y n) (Y' n)) →
    Tendsto Y atTop (𝓝 X) → Tendsto Y' atTop (𝓝 X') → Matched F G R w X X'

namespace Matched
variable {F G : Axis c} {R : Z → ℝ} {w : ℝ} {X X' Y Y' : L.Sub ι}

theorem top : Matched F G R w ((F.K R ⊓ F.T (w + mass R)).pow ι) ((G.T w).pow ι) := by
  simpa only [top_inf_eq] using off (F := F) (G := G) (R := R) (w := w) (N := (⊤ : L.Sub ι)) (Class.top _) (Class.top _)

theorem bot : Matched F G R w (⊥ : L.Sub ι) ⊥ := by
  simpa only [bot_inf_eq] using off (F := F) (G := G) (R := R) (w := w) (N := (⊥ : L.Sub ι)) (Class.bot _) (Class.bot _)

theorem le (h : Matched F G R w X X') : X ≤ (F.K R ⊓ F.T (w + mass R)).pow ι ∧ X' ≤ (G.T w).pow ι := by
  induction h with
  | off | Γ | value => simp only [pow_unit, inf_le_right, and_self]
  | K r p => simpa using inf_le_of_left_le (F.K_anti r (r.add p) (le_add_of_nonneg_right p.1))
  | inf_comap _ _ _ h => exact h.imp inf_le_of_left_le inf_le_of_left_le
  | map f _ h => exact ⟨map_le_iff.2 (h.1.trans (pow_le_comap _ f)), map_le_iff.2 (h.2.trans (pow_le_comap _ f))⟩
  | lim _ t t' h => exact ⟨le_of_tendsto' t fun n => (h n).1, le_of_tendsto' t' fun n => (h n).2⟩

theorem inf (h : Matched F G R w X X') (k : Matched F G R w Y Y') : Matched F G R w (X ⊓ Y) (X' ⊓ Y') := by simpa using h.inf_comap 1 k
theorem prod {Y Y' : L.Sub κ} (h : Matched F G R w X X') (k : Matched F G R w Y Y') : Matched F G R w (X.prod Y) (X'.prod Y') := by
  have m := (top.inf_comap (.fst (κ := κ)) h).inf_comap .snd k
  have e {X : L.Sub ι} {Y : L.Sub κ} {Q : L.Sub Unit} (l : X ≤ Q.pow ι) (l' : Y ≤ Q.pow κ) : Q.pow _ ⊓ X.comap .fst ⊓ Y.comap .snd = X.prod Y :=
    (inf_assoc ..).trans (inf_eq_right.2 fun _ m => mem_pow.2 (Sum.rec (mem_pow.1 (l (mem_prod.1 m).1)) (mem_pow.1 (l' (mem_prod.1 m).2))))
  rwa [e h.le.1 k.le.1, e h.le.2 k.le.2] at m

theorem sup (h : Matched F G R w X X') (k : Matched F G R w Y Y') : Matched F G R w (X ⊔ Y) (X' ⊔ Y') := by
  simp only [Lin.Sub.sup_eq_map]; exact (h.prod k).map _

theorem inf_off (h : Matched F G R w X X') (o : On F.sitesᶜ Y) (o' : On G.sitesᶜ Y) : Matched F G R w (X ⊓ Y) (X' ⊓ Y) := by
  have := h.le.1; have := h.le.2
  convert h.inf (off o o') using 1 <;> order

variable {k : Type} [Field k] [Module k L.M] [Scalars k L]

omit [Sheaves L] [Places L] in
private theorem matched_scalarMap_eq_map_snd {Q : L.Sub Unit} (f : Matrix κ ι k) (l : X ≤ Q.pow ι) : X.scalarMap₂ f = (X.prod (Q.pow κ) ⊓ (Lin.Map.ofMatrix f).graph).map .snd := by
  ext y; rw [mem_map_snd, mem_scalarMap]
  refine exists_congr fun x => ?_
  have m := fun h : x ∈ X => pow_le_scalarComap f Q (l h)
  simp [Lin.Sub.Rel, Lin.Map.mem_graph] at m ⊢; rintro rfl; exact m

theorem matched_scalarMap (h : Matched F G R w X X') (f : Matrix κ ι k) : Matched F G R w (X.scalarMap₂ f) (X'.scalarMap₂ f) := by
  convert ((h.prod top).inf_off ((On _).hasMap_ofMatrix f) ((On _).hasMap_ofMatrix f)).map .snd using 1
  exacts [matched_scalarMap_eq_map_snd f h.le.1, matched_scalarMap_eq_map_snd f h.le.2]

theorem inf_kcomap {Y Y' : L.Sub κ} (h : Matched F G R w X X') (m : Matched F G R w Y Y') (f : Matrix κ ι k) :
    Matched F G R w (X ⊓ Y.scalarComap f) (X' ⊓ Y'.scalarComap f) := by
  convert ((h.prod m).inf_off ((On _).hasMap_ofMatrix f) ((On _).hasMap_ofMatrix f)).map .fst using 1 <;>
    (ext; rw [mem_map_fst]; simp [Lin.Sub.Rel, Lin.Map.mem_graph])

end Matched
end GaussianFoundations.Points
