import Gln.Reciprocity.FontaineMazur.Windows.Laws
import Gln.Reciprocity.FontaineMazur.Registers.Point

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P F}

open Registers

variable {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {a : κ → DigitProfile} {f : Ω → κ → 𝓞 F} {E E' : SampleSpace → Ω}

omit [Finite Ω] [Nonempty Ω] in
theorem AlwaysFull.of_uniform (h : AlwaysFull X a (f ∘ E)) (hE : Uniform E) (hE' : Uniform E') : AlwaysFull X a (f ∘ E') := by
  obtain ⟨g, rfl⟩ := hE.exists_smul_eq hE'
  exact h.perm g

theorem ReceivesPaths.window_add_of_obtuse (W : ReceivesPaths X G V) {U T : SampleSpace → κ → 𝓞 F} {Z : SampleSpace → α} {t : ℝ≥0}
    (h : AlwaysFull X a U) (hZ : IsLocal Z) (factors : T.FactorsThrough Z) (le : a ≤ t • 1) (obtuse : ∀ u, ⟪path X a U u, info X Z⟫ ≤ 0) :
    AlwaysFull X a (U + T) ∧ W.window a (U + T) ∔ t • info _ Z = W.window a U ∔ t • info _ Z := by
  have hT := hZ.of_factorsThrough factors
  have eq (u) := (h.full u).digitPoint_add_coneAdd_of_absorbsTranslation (X.absorbsTranslation_info hZ factors (dilate_le_smul le u)) hT
    ((EuclideanCone.inner_smul_right ..).trans_le (mul_nonpos_of_nonneg_of_nonpos t.2 (obtuse u)))
  have full : AlwaysFull X a (U + T) := ⟨h.oneDigit, fun u => (hasFullNorm_and_reduce_eq (h.full u).isCompactlySupported (h.isLocal.add hT)
    (by rw [← dist_coneAdd_self _ (t • info X Z), eq, dist_coneAdd_self, (h.full u).norm_sq_eq])).1⟩
  have tame := (isTame_info (X := X) Z).smul t
  rw [← W.point_info hZ, ← W.point_smul (isTame_info Z), window, window, ← W.point_coneAdd h.isTame tame, ← W.point_coneAdd full.isTame tame]
  exact ⟨full, congrArg W.point (funext eq)⟩

namespace ReceivesPaths

variable (W : ReceivesPaths X G V)

open Classical in
def windowPoint (a : κ → DigitProfile) (f : Ω → κ → 𝓞 F) : Point G Ω :=
  if h : AlwaysFull X a (f ∘ (Placement.std Ω 0).get) then
    haveI := W.isCentered_window h
    .mk _ (.of_dependsOnVar ((W.dependsOnVar_window h).mono fun _ _ e => congrArg f e)) else 0

variable (h : AlwaysFull X a (f ∘ E)) (hE : Uniform E)
include h hE

theorem windowPoint_filt : (W.windowPoint a f).filt = W.window a (f ∘ (Placement.std Ω 0).get) := by
  rw [windowPoint, dif_pos (h.of_uniform hE (Placement.uniform _))]; rfl

theorem windowPoint_read (Q : Placement Ω) : (W.windowPoint a f).read Q = W.window a (f ∘ Q.get) :=
  Point.read_eq _ _ (fun Q => W.window a (f ∘ Q.get)) (W.windowPoint_filt h hE) fun g Q => W.smul_window (h.of_uniform hE Q.uniform) g

theorem relabel_windowPoint (e : Ω ≃ Ω') : (W.windowPoint a f).relabel e = W.windowPoint a (f ∘ e.symm) := Point.ext_read fun Q => by
  rw [Point.relabel_read, W.windowPoint_read h hE,
    W.windowPoint_read (f := f ∘ e.symm) (h.of_uniform hE (Q.map e.symm).uniform) Q.uniform]
  rfl

theorem sum_windowPoint_zero : (W.windowPoint a f).sum (0 : Point G Ω') = W.windowPoint a (f ∘ Prod.fst) := Point.ext_read fun Q => by
  rw [Point.sum_read, Point.zero_read, coneAdd_zero, W.windowPoint_read h hE,
    W.windowPoint_read (f := f ∘ Prod.fst) (h.of_uniform hE Q.fst.uniform) Q.uniform]
  rfl

end ReceivesPaths

end FontaineMazurTheory.Window
