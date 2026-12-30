import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Barycentres
import Gln.GaussianModel.Foundations.ChargedBits.NearlyNonpositiveDegrees

noncomputable section
namespace Maass.HardSubspace₂.Copies
open GaussianFoundations GaussianFoundations.Flag Lin.Sub MeasureTheory Filter

section
variable {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {P : α → Prop} {a A F : GaussianFoundations.Flag α} {X : α} {t : ℝ}

def gain (a : GaussianFoundations.Flag α) (t : ℝ) (X : α) : ℝ := a.meanOn X - t * rk X

theorem integrates_gain (a : GaussianFoundations.Flag α) (t X) : Integrates (fun s => rk (a (s + t) ⊓ X) - if s ≤ 0 then rk X else 0) (gain a t X) :=
  ((a.shift (-t)).integrates_meanOn X).congr (by simp) (by rw [← pair_ind, pair_shift_left]; simp [gain, sub_eq_add_neg])

theorem gain_step (A : GaussianFoundations.Flag α) (t X) : gain A t X ≤ gain A t (A t) ∧ (gain A t (A t) ≤ gain A t X → X ≤ A t) := by
  have l s : rk (A (s + t) ⊓ X) - (if s ≤ 0 then rk X else 0) ≤ rk (A (s + t) ⊓ A t) - if s ≤ 0 then rk (A t) else 0 := by
    split_ifs
    · rw [inf_eq_right.2 (A.antitone (by linarith))]; simpa using rk_mono inf_le_right
    · rw [inf_eq_left.2 (A.antitone (by linarith))]; simpa using rk_mono inf_le_left
  refine ⟨(integrates_gain ..).le (integrates_gain ..) l, fun h => ge_of_tendsto (A.tendsto_lt t) (eventually_nhdsWithin_of_forall fun s m => ?_)⟩
  obtain ⟨u, e, k, k'⟩ := (Measure.dense_of_ae ((integrates_gain ..).ae_eq (integrates_gain ..) l h)).exists_between (sub_neg.2 m)
  simp only [Set.mem_ofPred_eq, k'.le, ↓reduceIte, inf_eq_right.2 (A.antitone (add_le_of_nonpos_left k'.le))] at e
  exact (excess_eq_zero₂ (b := A (u + t)).1 (by rw [excess_eq_rank_sub_rank_inf₂, inf_comm]; linarith)).trans (A.antitone (by linarith))

structure Nearest (P : α → Prop) (a A : GaussianFoundations.Flag α) : Prop where
  lat : IsLat P
  mem : A.In P
  le {F : GaussianFoundations.Flag α} : F.In P → d2 a A ^ 2 + d2 A F ^ 2 ≤ d2 a F ^ 2

theorem exists_nearest [CompleteSpace α] (h : IsLat P) (c : IsClosed {X | P X}) (a) : ∃ A, Nearest P a A :=
  let ⟨A, m, l⟩ := Motives.Curved.Strong.exists_min (F := fun x : Sq α => dist ⟨a⟩ x ^ 2) (C := {x | x.1.In P}) (fun _ _ => d2_mid_sq_le ..)
    (by fun_prop) (fun _ => sq_nonneg _) (fun _ x _ y => In.mid x y h c) ((isClosed_in c).preimage Sq.continuous_val) ⟨⟨0⟩, h.zero⟩
  ⟨A.1, h, m, l ⟨_⟩⟩

namespace Nearest
variable (h : Nearest P a A)
include h

theorem pair_eq : pair a A = ‖A‖ ^ 2 := by
  have u := h.le h.lat.zero
  have v := h.le (h.mem.smul h.lat 2)
  simp only [d2_sq, pair_smul_right _ _ zero_le_two, GaussianFoundations.Flag.norm_smul _ zero_le_two] at u v; simp at u v; linarith

theorem pair_le (m : F.In P) : pair a F ≤ pair A F := by
  have := h.le m; simp only [d2_sq, h.pair_eq] at this; linarith

theorem mean_eq : A.mean = a.mean :=
  le_antisymm (by simpa using h.pair_le (h.lat.const (-1))) (by simpa using h.pair_le (h.lat.const 1))

theorem gain_le (m : P X) (t) : gain a t X ≤ gain A t X := by simpa [gain] using h.pair_le (h.lat.ind m)

theorem gain_eq (t) : gain a t (A t) = gain A t (A t) :=
  congrArg (· - _) <| A.in_of_ae (isClosed_eq a.continuous_meanOn A.continuous_meanOn) (((integrates_pair a A).ae_eq (integrates_pair A A)
    (fun t => by simpa [h.mean_eq, gain] using h.gain_le (h.mem t) 0) (by simp [h.pair_eq])).mono (by simp [h.mean_eq])) t

theorem shift (c) : Nearest P (a.shift c) (A.shift c) :=
  ⟨h.lat, h.mem.shift c, fun m => by simpa [← d2_shift _ (GaussianFoundations.Flag.shift _ (-c)) c] using h.le (m.shift (-c))⟩

end Nearest
end

variable {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ]

def Lowers (f : Mat ι κ) (l : ℝ) (a : GaussianFoundations.Flag (L.Sub ι)) (b : GaussianFoundations.Flag (L.Sub κ)) : Prop := ∀ t, a t ≤ (b (t - l)).comap f

theorem Nearest.lowers {P : L.Sub ι → Prop} {Q : L.Sub κ → Prop} {a A b B f l} (h : Nearest P a A) (k : Nearest Q b B) (m : Lowers f l a b)
    (c : ∀ X Z, P X → Q Z → P (X ⊓ Z.comap f) ∧ Q (X.map f ⊔ Z)) : Lowers f l A B := fun t => by
  replace k := k.shift l
  simp only [Lowers, ← shift_apply] at m ⊢
  generalize b.shift l = b, B.shift l = B at *
  obtain ⟨p, q⟩ := c _ _ (h.mem t) (k.mem t)
  have := ((integrates_gain a t (A t)).add (integrates_gain b t (B t))).le
    ((integrates_gain a t (A t ⊓ (B t).comap f)).add (integrates_gain b t ((A t).map f ⊔ B t))) fun s => by
      simp only [inf_comm (a _), inf_comm (b _)]
      split_ifs <;> linarith [TestsBoundedBy.tilt_fibre (m (s + t)) (A t) (B t), TestsBoundedBy.rank_fibre f (A t) (B t)]
  refine map_le_iff.1 ((le_sup_left (b := B t)).trans ((gain_step B t _).2 ?_))
  linarith [h.gain_eq t, k.gain_eq t, h.gain_le p t, k.gain_le q t, (gain_step A t (A t ⊓ (B t).comap f)).1]

end Maass.HardSubspace₂.Copies
