import Gln.GaussianModel.RationalPoints.SquareVolumes.GenericValues
import Gln.GaussianModel.RationalPoints.SharpPoints.Slopes
import Gln.GaussianModel.RationalPoints.SharpPoints.ContinuousPoints
import Gln.GaussianModel.RationalPoints.Elliptic.Sites.RankPreservation

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter Herm Point ComplexConjugate
variable {k : Type} [Field k] [Ground k] {I ι κ σ τ : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] {L L' : Lin} [World L] [World L'] [Sheaves L]
  [Places L] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L'] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k] {Λ : Flat c L'}
  [Λ.emb.KeepsScalars k] {E : (σ → M k) → Submodule k (ι → k)} {P : σ → Point k L'} {Q : τ → Point k L'}

variable (Λ) in
structure SharpOver (P : Point k L') : Prop extends P.Sharp where
  mem : Λ.K (P line)

variable (Λ) in
structure Sharps (P : σ → Point k L') : Prop where
  sharp (j) : SharpOver Λ (P j)
  on_distinct_sites : OnDistinctSites P

section
variable {P Q : Point k L'}

theorem sharp_of_const (h : Λ.C (P line)) : SharpOver Λ P := ⟨sharp_of_neutral (Λ.C_le_neutral h), Λ.C_le_K h⟩

theorem pairing_const (h : Neutral (P line)) (b : Bdl (Q line)) : P.pairing Q = 0 ∧ Q.pairing P = 0 := by
  have e : P.cls = 0 := by simpa [naive, h.2] using (sharp_of_neutral h).naive_eq.symm
  simp [← Point.inner_cls h.1 b, ← Point.inner_cls b h.1, e]

theorem SharpOver.over (h : SharpOver Λ P) : P.Over Λ.K := over_iff.2 ⟨h.mem, h.isBundleLine⟩
theorem SharpOver.copy (h : SharpOver Λ P) (g) : SharpOver Λ (P.copy g) := ⟨h.toSharp.copy g, by simpa using Λ.K_perm g h.mem⟩
theorem SharpOver.tr (h : SharpOver Λ P) (z) : SharpOver Λ (Λ.move z P) := ⟨h.toSharp.push (Λ.dilates z) h.mem, (Λ.over_move z h.over).mem _⟩

end

namespace Sharps
variable (h : Sharps Λ P)
include h

theorem comp {e : τ → σ} (i : e.Injective) : Sharps Λ (P ∘ e) := ⟨fun _ => h.sharp _, fun _ _ n => h.on_distinct_sites (i.ne n)⟩
theorem mem (E : (σ → M k) → Submodule k (ι → k)) : Λ.K (Point.pi P E) := (h.on_distinct_sites.joint.pi_in fun j => (h.sharp j).mem).mem E
theorem bundle_pi (E : (σ → M k) → Submodule k (ι → k)) : Bdl (Point.pi P E) := (h.on_distinct_sites.joint.pi_in fun j => (h.sharp j).isBundleLine).mem E
theorem on {S} (o : ∀ j, On S (P j line)) (E : (σ → M k) → Submodule k (ι → k)) : On S (Point.pi P E) := (h.on_distinct_sites.joint.pi_in o).mem E
theorem off {F : Axis c} (o : ∀ j, On F.sitesᶜ (P j line)) (E : (σ → M k) → Submodule k (ι → k)) : Λ.Off F (Point.pi P E) := ⟨h.mem E, h.bundle_pi E, h.on o E⟩

theorem degree_eq (N) : (degree P N : ℂ) = ∑ j, ∑ l, (N j l : ℂ) * (P j).pairing (P l) := by
  rw [Sharp.degree_eq fun j => (h.sharp j).toSharp, ← Complex.conj_eq_iff_re]
  nth_rw 1 [Finset.sum_comm]
  simp [conj_pairing (h.sharp _).isBundleLine (h.sharp _).isBundleLine, ← GaussianInt.toComplex_star]

theorem degree_tr (z N) : degree (fun j => Λ.move z (P j)) N = Z.exp z.lim * degree P N := by
  rw [Sharp.degree_eq fun j => (h.sharp j).toSharp, Sharp.degree_eq fun j => ((h.sharp j).tr z).toSharp, ← Complex.re_ofReal_mul]
  simp only [(Λ.dilates z).pairing (h.sharp _).mem (h.sharp _).isBundleLine (h.sharp _).mem (h.sharp _).isBundleLine, Finset.mul_sum, mul_left_comm]

theorem slopes (E : (σ → M k) → Submodule k (ι → k)) : ∃ a, SlopesGe 0 ⊥ (Point.pi P E) a :=
  (Sharp.slopesGe (fun j => (h.sharp j).toSharp) h.on_distinct_sites E).exists.elim fun _ h => ⟨_, h⟩

theorem h0_eq (b : Subbundle E) {N} (e : Vect.of E = .L k (-N)) (t) : h0 ⊥ (Point.pi P E) t = max (t - degree P N) 0 :=
  Sharp.h0_sub (fun j => (h.sharp j).toSharp) h.on_distinct_sites b e t

theorem ht_exact (f : Matrix κ ι k) {F} (b : Subbundle E) (b' : Subbundle F) (e : ∀ p, (E p).map (actₗ k f) = F p) :
    ht (Point.pi P E) = ht (Point.pi P E ⊓ scalarKer f) + ht (Point.pi P F) := by
  have := (Sharp.exact_pi (fun j => (h.sharp j).toSharp) h.on_distinct_sites).loss_eq f b b' e
  rw [loss, ← LPoint.image _ f b b' e] at this; linarith

end Sharps

theorem Sharps.left (h : Sharps Λ (Sum.elim P Q)) : Sharps Λ P := h.comp Sum.inl_injective
theorem Sharps.right (h : Sharps Λ (Sum.elim P Q)) : Sharps Λ Q := h.comp Sum.inr_injective
theorem Sharps.swap (h : Sharps Λ (Sum.elim P Q)) : Sharps Λ (Sum.elim Q P) := by simpa using h.comp Sum.swap_leftInverse.injective

theorem Sharps.tr (h : Sharps Λ (Sum.elim P Q)) (z) : Sharps Λ (Sum.elim P fun j => Λ.move z (Q j)) :=
  have on {S} : ∀ a, On S (Sum.elim P Q a line) → On S (Sum.elim P (fun j => Λ.move z (Q j)) a line) :=
    Sum.forall.2 ⟨fun _ => id, fun j o => by rw [Sum.elim_inr, Λ.move_apply (h.right.sharp j).over]; exact Λ.on_tr z (h.right.sharp j).mem o⟩
  ⟨Sum.forall.2 ⟨h.left.sharp, fun j => (h.right.sharp j).tr z⟩, fun a b n => (h.on_distinct_sites n).imp fun _ => .imp (on a) (on b)⟩

end GaussianFoundations.Points.Square
