import Gln.GaussianModel.RationalPoints.Construction.Transport.Modules.ScaleCompatibility
import Gln.GaussianModel.RationalPoints.Construction.Reading.Defs
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Basic
import Gln.GaussianModel.RationalPoints.Construction.Fourier.FourierMukai

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Modules Construction.Fourier
variable {k : Type} [Field k] [Ground k] [CharZero k] {L : Lin} [Ranked L] [Module k L.M] [Linear k L] {n : ℕ} [NeZero n]

@[simps] def toTors (p : torsion k n) : Tors k := ⟨p, isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, NeZero.pos n, p.2⟩⟩

namespace Lines
variable (Λ : Lines k L)

def reading {Z : Flow} {S : Zeros.Spectrum Z} {E : Type} [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] {W : FlatSheaf k (Fin 2 → E) L}
    (fin : ∀ i x H, ((Λ.axis i).scale H).ValuesInClass (W.Fin x)) (axis : ∀ i x, x i = 0 → ∀ H, ((Λ.axis i).scale H).ValuesInClass (W.Neutral x))
    (diff : ∀ x, x 0 = x 1 → ∀ H, (Λ.diff.scale H).ValuesInClass (W.Neutral x)) : FlatSheafReading Unit W :=
  .ofPair Λ.divisible (fun H i x => mem_axis (fin i x) H) (fun H i x h => mem_axis (axis i x h) H) fun H x h => mem_diff (diff x h) H

variable {Λ} {S : Values k L} {H K : ℕ+}

theorem mem_transforms {i} {β ι : Type} [Finite β] [Finite ι] (c : S.Covers ((Λ.axis i).scale H) n) (e : β × torsion k n ≃ ι) {ξ : β → LineBundle (M k)}
    (pos : ∀ b, 0 < (ξ b).deg) (lt : ∀ b, (ξ b).deg < n ^ 2) {E : (Fin 2 → M k) → Submodule k (ι → k)} (s : Subbundle E)
    (h : ∀ p v, v ∈ E p ↔ ∀ b, (fun a => v (e (b, a))) ∈ transform (ξ b) n ((K : ℕ) • p i)) {x} :
    x ∈ Λ.divisible.div (H * 2 * K) E ↔ ∀ b, (fun a => x (e (b, a))) ∈ S (ξ b) toTors := by
  classical
  have r b := finrank_transform (pos b) (lt b)
  have t b : Subbundle fun p : Fin 2 → M k => transform (ξ b) n ((K : ℕ) • p i) := by
    obtain ⟨f, q⟩ := exists_select k fun a => e (b, a)
    refine s.map f (fun p => le_antisymm ?_ fun v m => ⟨fun j => if (e.symm j).1 = b then v (e.symm j).2 else 0, (h ..).2 fun a => ?_, by simp [q]⟩)
      fun _ _ => Nat.cast_injective ((r b _).trans (r b _).symm)
    · rintro _ ⟨v, m, rfl⟩; simpa [q] using (h p v).1 m b
    · by_cases e : a = b <;> simp [e, m, ← Pi.zero_def]
  have l b : S (ξ b) toTors = Λ.pair (H * K) fun p => transform (ξ b) n ((K : ℕ) • p i) := by
    refine eq_of_le_of_rk_le ((Λ.axis i).le_point (φ := fun p => (K : ℕ) • p i) H c (NeZero.ne n) (by fun_prop) ?_ (pos b) (z := toTors)
      (fun a => Subtype.ext a.2) (t b) fun _ => by simp only [transform, twist, toTors_coe, le_refl]) ?_
    · rw [← (Λ.pair _).nsmul_point (φ := fun p : Fin 2 → M k => p i), pair_axis, Tower.smul_point]
    · rw [LPoint.rk_eq _ (t b) 0, S.rk_eq (z := toTors (n := n)) (r b ((K : ℕ) • (0 : Fin 2 → M k) i)).symm (by zify; rw [r]; exact pos b)
        (fun _ _ e => Subtype.ext (by simpa using congrArg Subtype.val e)) (by rw [card_torsion]; zify; rw [r]; exact (lt b).le)]; simp
  obtain ⟨f, q⟩ := exists_select k e
  rw [mul_right_comm, div_two, LPoint.comap_eq _ f (.subbundle_familySum t) s (by simpa [q] using h), LPoint.apply_dpi_eq_pi _ t]
  simp [q, l]

variable {ξ : LineBundle (Fin 2 → M k)} {Q : Herm (Fin 2)} {x : torsion k n × torsion k n → L.M}

theorem mem_P₁ (c : S.Covers ((Λ.axis 0).scale H) n) (h : ξ.HasMatrix Q) (pos : 0 < (Q 0 0).re) (lt : 2 * (Q 0 0).re < n ^ 2) (s : Subbundle (P₁ ξ n K)) :
    x ∈ Λ.divisible.div (H * 2 * K) (P₁ ξ n K) ↔ ∀ b, (fun a => x (a, b)) ∈ S (row b.1 ξ) toTors :=
  mem_transforms c (.prodComm ..) (by simpa [deg_row h]) (by simpa [deg_row h]) s fun _ _ => Fourier.mem_P₁

theorem mem_P₂ (c : S.Covers ((Λ.axis 1).scale H) n) (h : ξ.HasMatrix Q) (pos : 0 < (Q 1 1).re) (lt : 2 * (Q 1 1).re < n ^ 2) (s : Subbundle (P₂ ξ n K)) :
    x ∈ Λ.divisible.div (H * 2 * K) (P₂ ξ n K) ↔ ∀ a, (fun b => x (a, b)) ∈ S (column a.1 ξ) toTors :=
  mem_transforms c (.refl _) (by simpa [deg_column h]) (by simpa [deg_column h]) s fun _ _ => Fourier.mem_P₂

end Lines
end GaussianFoundations.Points.Construction
