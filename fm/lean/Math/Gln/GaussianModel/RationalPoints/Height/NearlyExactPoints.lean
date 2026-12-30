import Gln.GaussianModel.RationalPoints.Elliptic.Sites.Basic
import Gln.GaussianModel.RationalPoints.Scalars.Basic

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Filter Topology
variable {k : Type} [Field k] {ι κ X Y : Type} {I J : Type*} [Finite ι] [Finite κ] [Variety k X] [Variety k Y] {L : Lin} [World L] [Module k L.M] [Scalars k L]

def loss (f : Matrix κ ι k) (A : L.Sub ι) : ℝ := ht A - ht (A ⊓ scalarKer f) - ht (A.scalarMap₂ f)

theorem loss_nonneg (f : Matrix κ ι k) {A : L.Sub ι} (h : Bdl A) : 0 ≤ loss f A := by rw [loss]; linarith [ht_kexact f h]

structure NearExact (P : I → LPoint X L) (e : I → ℝ) : Prop where
  bdl (i) : (P i).In Bdl
  nonneg (i) : 0 ≤ e i
  loss_le {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E : X → Submodule k (ι → k)} {F} : Subbundle E → Subbundle F →
    (∀ p, (E p).map (actₗ k f) = F p) → ∃ C, ∀ i, loss f (P i E) ≤ C * e i

structure LPoint.Exact (P : LPoint X L) : Prop where
  bdl : P.In Bdl
  loss_eq {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E : X → Submodule k (ι → k)} {F} : Subbundle E → Subbundle F →
    (∀ p, (E p).map (actₗ k f) = F p) → loss f (P E) = 0

variable [Ground k] {P : I → LPoint X L} {e e' : I → ℝ} {E : X → Submodule k (ι → k)} {F : X → Submodule k (κ → k)}

theorem LPoint.Exact.nearExact {P : LPoint X L} (h : P.Exact) : NearExact (fun _ : Unit => P) fun _ => 0 :=
  ⟨fun _ => h.bdl, fun _ => le_rfl, fun f _ _ a b c => ⟨0, by simp [h.loss_eq f a b c]⟩⟩

namespace NearExact

theorem comp (h : NearExact P e) (u : J → I) : NearExact (fun j => P (u j)) fun j => e (u j) :=
  ⟨fun _ => h.bdl _, fun _ => h.nonneg _, fun f _ _ a b c => (h.loss_le f a b c).imp fun _ h _ => h _⟩

theorem mono (h : NearExact P e) (l : ∀ i, e i ≤ e' i) : NearExact P e' :=
  ⟨h.bdl, fun i => (h.nonneg i).trans (l i), fun f _ _ a b c => let ⟨C, hC⟩ := h.loss_le f a b c
    ⟨|C|, fun i => (hC i).trans (mul_le_mul (le_abs_self C) (l i) (h.nonneg i) (abs_nonneg C))⟩⟩

theorem map (h : NearExact P e) {φ : X → Y} (m : Morphism φ) : NearExact (fun i => (P i).map φ) e :=
  ⟨fun i => (h.bdl i).map m, h.nonneg, fun f _ _ a b c => by simpa [a] using h.loss_le f (m.pull a) (m.pull b) fun _ => c _⟩

theorem exact (h : NearExact P e) {i} (z : e i = 0) : (P i).Exact :=
  ⟨h.bdl i, fun f _ _ a b c => let ⟨_, l⟩ := h.loss_le f a b c; le_antisymm (by simpa [z] using l i) (loss_nonneg f ((h.bdl i).mem _))⟩

theorem isBigO (h : NearExact P e) (f : Matrix κ ι k) (a : Subbundle E) (b : Subbundle F) (c : ∀ p, (E p).map (actₗ k f) = F p) (l : Filter I) :
    (fun i => loss f (P i E)) =O[l] e :=
  let ⟨C, hC⟩ := h.loss_le f a b c
  .of_bound C (.of_forall fun i => by rw [Real.norm_of_nonneg (loss_nonneg f ((h.bdl i).mem _)), Real.norm_of_nonneg (h.nonneg i)]; exact hC i)

theorem tendsto (h : NearExact P e) {l : Filter I} (z : Tendsto e l (𝓝 0)) (f : Matrix κ ι k) (a : Subbundle E) (b : Subbundle F)
    (c : ∀ p, (E p).map (actₗ k f) = F p) : Tendsto (fun i => loss f (P i E)) l (𝓝 0) := (h.isBigO f a b c l).trans_tendsto z

omit [Ground k] in
theorem of_seq (h : ∀ u : ℕ → I, NearExact (fun n => P (u n)) fun n => e (u n)) : NearExact P e := by
  refine ⟨fun i => (h fun _ => i).bdl 0, fun i => (h fun _ => i).nonneg 0, fun f _ _ a b c => ?_⟩
  by_contra! n
  choose u hu using n
  obtain ⟨C, hC⟩ := (h (u ·)).loss_le f a b c
  exact (hu _).not_ge ((hC ⌈C⌉₊).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) ((h (u ·)).nonneg _)))

end NearExact

theorem LPoint.Exact.map {P : LPoint X L} (h : P.Exact) {φ : X → Y} (m : Morphism φ) : (P.map φ).Exact := (h.nearExact.map m).exact (i := ()) rfl

end GaussianFoundations.Points
