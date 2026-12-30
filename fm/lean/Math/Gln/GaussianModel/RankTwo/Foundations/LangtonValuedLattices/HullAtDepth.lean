import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Exponent
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Hull

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {M J X Y : K.Mod ι} {N R : K.Sub ι} {A A' : P → K.Sub ι} {s t θ Λ Λ' : ℝ}

namespace Weight

variable (w : Weight P)

def gain (Λ : ℝ) (A : P → K.Sub ι) (M J : K.Mod ι) : ℝ := Λ * w.lenShare (fun z => J ⊔ sub (A z)) M - len M J

theorem lenShare_target_add (A : P → K.Sub ι) (i : X ≤ J) (j : J ≤ M) (v : M ≲ X := by within) :
    w.lenShare (fun z => J ⊔ sub (A z)) M + w.lenShare (fun z => X ⊔ sub (A z)) J = w.lenShare (fun z => X ⊔ sub (A z)) M := by
  simpa only [sup_right_comm X, sup_of_le_right i, eq_sub_iff_add_eq] using w.lenShare_quot j fun z => X ⊔ sub (A z)

theorem gain_add (Λ : ℝ) (A : P → K.Sub ι) (i : X ≤ J) (j : J ≤ M) (v : M ≲ X := by within) : w.gain Λ A M J + w.gain Λ A J X = w.gain Λ A M X := by
  simp only [gain, ← w.lenShare_target_add A i j, ← len_add i j v]; ring

theorem gain_twist (Λ : ℝ) (A : P → K.Sub ι) (t) (M J : K.Mod ι) (v : M ≲ J := by within) : w.gain Λ A (twist t M) (twist t J) = w.gain Λ A M J := by
  simp [gain, len_twist t M J, ← w.lenShare_twist t (fun z => J ⊔ sub (A z)) M]

theorem gain_sup_le (Λ : ℝ) (A : P → K.Sub ι) (X Y : K.Mod ι) (v : X ≲ Y := by within) (l : 0 ≤ Λ := by positivity) :
    w.gain Λ A (X ⊔ Y) Y ≤ w.gain Λ A X (X ⊓ Y) := by
  grw [gain, gain, w.lenShare_sup_of_le fun _ => le_sup_left, len_sup, len_inf,
    w.lenShare_mono (fun z => sup_le_sup_right (inf_le_right (a := X) (b := Y)) (sub (A z))) (le_refl X)]

theorem gain_mono (p : Λ ≤ Λ') (A : P → K.Sub ι) (M J : K.Mod ι) (v : M ≲ J := by within) : w.gain Λ A M J ≤ w.gain Λ' A M J :=
  sub_le_sub_right (mul_le_mul_of_nonneg_right p (w.lenShare_nonneg _ _)) _

theorem gain_le (Λ : ℝ) (A : P → K.Sub ι) (i : twist θ M ≤ J) (l : 0 ≤ Λ := by positivity) : w.gain Λ A M J ≤ w.lengthDeficit Λ M (vanish M A fun _ => θ) := by
  simpa only [gain, vanish_apply, sup_right_comm (twist θ M), sup_of_le_right i, sub_le_iff_le_add'] using w.mul_lenShare_quot_le Λ M J (vanish M A fun _ => θ)

variable {w} in
theorem IsLenMinimiser.twist_le (h : w.IsLenMinimiser Λ M (vanish M A fun _ => θ) J) (p : 0 ≤ θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    twist θ M ≤ J := h.le_of_lenShare (ValuedField.twist_le M p) (w.lenShare_eq_zero (by simp))

variable {w} in
theorem IsLenMinimiser.gain_eq (h : w.IsLenMinimiser Λ M (vanish M A fun _ => θ) J) (p : 0 ≤ θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    w.gain Λ A M J = w.lengthDeficit Λ M (vanish M A fun _ => θ) := by
  rw [h.lengthDeficit_eq]; simp only [gain, vanish_apply, sup_right_comm (twist θ M), sup_of_le_right (h.twist_le p l)]

theorem lengthDeficit_add_le (Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (a : 0 ≤ t) (b : t ≤ θ) (p : 0 ≤ s) (l : 0 ≤ Λ := by positivity) :
    w.lengthDeficit Λ M (vanish M A fun _ => θ + s) + w.lengthDeficit Λ M (vanish M A fun _ => t) ≤
      w.lengthDeficit Λ M (vanish M A fun _ => θ) + w.lengthDeficit Λ M (vanish M A fun _ => t + s) := by
  have := a.trans b
  obtain ⟨X, (x : w.IsLenMinimiser ..), -⟩ := w.exists_isLenMinimiser Λ M (vanish M A fun _ => t)
  obtain ⟨Y, (y : w.IsLenMinimiser ..), -⟩ := w.exists_isLenMinimiser Λ M (vanish M A fun _ => θ + s)
  have := x.le; have := y.le; have i := x.twist_le; have j := y.twist_le
  have e := w.gain_twist Λ A s X (X ⊓ twist (-s) Y)
  rw [Hom.map_inf, twist_twist, add_neg_cancel, twist_zero] at e
  linarith [x.gain_eq, y.gain_eq, w.gain_sup_le Λ A (twist s X) Y, w.gain_add Λ A le_sup_right (sup_le ((twist_le X p).trans x.le) y.le),
    w.gain_add Λ A (inf_le_left (b := twist (-s) Y)) x.le,
    w.gain_le Λ A (show twist (t + s) M ≤ twist s X ⊔ Y from le_sup_of_le_left (by rwa [add_comm, ← twist_twist, twist_le_twist_iff])),
    w.gain_le Λ A (show twist θ M ≤ X ⊓ twist (-s) Y from le_inf ((twist_le_twist b le_rfl).trans i) (by rwa [← twist_le_iff, twist_twist, add_comm]))]

theorem lenHull_vanish_zero (Λ : ℝ) (i : Y ≤ M) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.lenHull Λ Y (vanish M A fun _ => 0) = 0 :=
  ((w.lenHull_le_len Λ Y (Z := M) (B := vanish M A fun _ => 0) fun _ => le_vanish (le_refl 0)).trans_eq (len_of_le i)).antisymm (w.lenHull_nonneg _ _)

theorem convexOn_lenHull (Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (b : M ≲ ball 0 := by within) (l : 0 ≤ Λ := by positivity) :
    ConvexOn ℝ (Set.Ici 0) fun θ => w.lenHull Λ M (vanish M A fun _ => θ) :=
  convexOn_of_monotone_midpoint (convex_Ici 0) (fun _ _ _ _ h => w.lenHull_mono le_rfl le_rfl fun _ => vanish_le_vanish h) fun x (p : 0 ≤ x) t q => by
    have := w.lengthDeficit_add_le Λ M A p (le_add_of_nonneg_right q) q
    simp (disch := first | assumption | positivity) only [lengthDeficit, lenShare_vanish_const] at this; linarith

theorem lenHull_add_le (Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (p : 0 ≤ θ) (q : 0 ≤ s) (b : M ≲ ball 0 := by within) (l : 0 ≤ Λ := by positivity) :
    w.lenHull Λ M (vanish M A fun _ => θ) + w.lenHull Λ M (vanish M A fun _ => s) ≤ w.lenHull Λ M (vanish M A fun _ => θ + s) := by
  have := w.lengthDeficit_add_le Λ M A le_rfl p q
  simp (disch := first | assumption | positivity) only [lengthDeficit, lenShare_vanish_const, zero_add] at this
  linarith [w.lenHull_vanish_zero Λ (le_refl M) A]

theorem mul_hullAt (θ Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (p : 0 < θ := by positivity) :
    θ * w.hullAt θ Λ M A = w.lenHull Λ M (vanish M A fun _ => θ) := mul_div_cancel₀ _ p.ne'

theorem mul_deficitAt (θ Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (p : 0 < θ := by positivity) :
    θ * w.deficitAt θ Λ M A = w.lengthDeficit Λ M (vanish M A fun _ => θ) := mul_div_cancel₀ _ p.ne'

theorem deficitAt_eq (θ Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (p : 0 < θ := by positivity) (b : M ≲ ball 0 := by within) :
    w.deficitAt θ Λ M A = Λ * w.share A (span M) - w.hullAt θ Λ M A := by
  rw [← w.shareAt_self θ M A, deficitAt, lengthDeficit, shareAt, hullAt]; ring

@[gcongr] theorem hullAt_mono (h : s ≤ θ) (k : Λ ≤ Λ') (M : K.Mod ι) (A : P → K.Sub ι) (p : 0 < s := by positivity) (b : M ≲ ball 0 := by within)
    (l : 0 ≤ Λ := by positivity) : w.hullAt s Λ M A ≤ w.hullAt θ Λ' M A := by
  have q := p.trans_le h
  refine .trans ?_ (div_le_div_of_nonneg_right (w.lenHull_mono k le_rfl fun _ => le_rfl) q.le)
  simpa [hullAt, w.lenHull_vanish_zero Λ (le_refl M) A] using (w.convexOn_lenHull Λ M A).secant_mono (a := 0) (le_refl (0 : ℝ)) p.le q.le p.ne' q.ne' h

theorem deficitAt_anti (h : s ≤ θ) (Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (p : 0 < s := by positivity) (b : M ≲ ball 0 := by within)
    (l : 0 ≤ Λ := by positivity) : w.deficitAt θ Λ M A ≤ w.deficitAt s Λ M A := by
  grw [w.deficitAt_eq θ Λ M A (p.trans_le h), w.deficitAt_eq s Λ M A, w.hullAt_mono h (le_refl Λ) M A]

theorem deficitAt_mono (θ : ℝ) (k : Λ' ≤ Λ) (M : K.Mod ι) (a : ∀ z, A z ≤ A' z) (p : 0 ≤ θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    w.deficitAt θ Λ' M A' ≤ w.deficitAt θ Λ M A := div_le_div_of_nonneg_right (w.lengthDeficit_mono k fun _ => vanish_mono le_rfl a fun _ => le_rfl) p

theorem deficitAt_restrict_le (U : Set P) (θ Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (p : 0 ≤ θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    (w.restrict U).deficitAt θ Λ M A ≤ w.deficitAt θ Λ M A := div_le_div_of_nonneg_right (w.lengthDeficit_restrict_le U Λ M _) p

theorem deficitAt_nonneg (θ Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (p : 0 ≤ θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    0 ≤ w.deficitAt θ Λ M A := div_nonneg (w.lengthDeficit_nonneg _ _ _) p

theorem hullAt_nonneg (θ Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (p : 0 ≤ θ := by positivity) (l : 0 ≤ Λ := by positivity) : 0 ≤ w.hullAt θ Λ M A :=
  div_nonneg (w.lenHull_nonneg _ _) p

theorem hullAt_le (θ Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (R : K.Sub ι) (p : 0 < θ := by positivity) (b : M ≲ ball 0 := by within)
    (l : 0 ≤ Λ := by positivity) : w.hullAt θ Λ M A ≤ exc (span M) R + Λ * w.shareAt θ M A (M ⊓ sub R) := by
  have i := twist_le M p.le
  grw [hullAt, w.lenHull_le_inf Λ M _ (twist θ M ⊔ sub R), len_target M R p.le, sup_comm, ← inf_sup_assoc_of_le _ i, w.lenShare_sup_of_le (by simp),
    shareAt, add_div, mul_div_cancel_left₀ _ p.ne', mul_div_assoc]

theorem hullAt_le_hull (θ Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (p : 0 < θ := by positivity) (b : M ≲ ball 0 := by within)
    (l : 0 ≤ Λ := by positivity) : w.hullAt θ Λ M A ≤ w.hull Λ (span M) A := w.le_hull fun R => by
  grw [w.hullAt_le θ Λ M A R, w.shareAt_le_share θ inf_le_left A, w.share_le_share A (span_le_iff.2 inf_le_right)]

theorem deficit_le_deficitAt (θ Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (p : 0 < θ := by positivity) (b : M ≲ ball 0 := by within)
    (l : 0 ≤ Λ := by positivity) : w.deficit Λ (span M) A ≤ w.deficitAt θ Λ M A := by grw [w.deficitAt_eq θ Λ M A, w.hullAt_le_hull θ Λ M A, deficit]

@[simp] theorem hullAt_twist (t θ Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) : w.hullAt θ Λ (twist t M) A = w.hullAt θ Λ M A := by
  simp [hullAt, ← w.lenHull_twist t Λ M (vanish M A fun _ => θ)]

@[simp] theorem hullAt_move (g) (θ Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) : w.hullAt θ Λ (move g M) (fun z => perm g (A z)) = w.hullAt θ Λ M A := by
  simp only [hullAt, ← w.lenHull_move g Λ M, move_vanish]

theorem hullAt_inf_kernel (θ Λ : ℝ) (i : M ≤ sub N) (A : P → K.Sub ι) : w.hullAt θ Λ M (fun z => N ⊓ A z) = w.hullAt θ Λ M A :=
  congrArg (· / θ) (w.lenHull_congr fun _ => inf_vanish i i)

theorem hullAt_lat (θ Λ : ℝ) (a : ∀ z, A z ≤ N) : w.hullAt θ Λ (lat N) A = w.lenHull Λ (lat N) (vanish (ball 0) A fun _ => θ) / θ :=
  congrArg (· / θ) (w.lenHull_congr fun z => inf_vanish_lat (lat_le_sub N) (a z))

theorem lenHull_le_hullAt (θ Λ : ℝ) (i : Y ≤ M) (A : P → K.Sub ι) (p : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    w.lenHull Λ Y (vanish M A fun _ => θ) ≤ θ * w.hullAt θ Λ Y A :=
  (w.lenHull_mono le_rfl le_rfl fun _ => vanish_mono i (fun _ => le_rfl) fun _ => le_rfl).trans_eq (w.mul_hullAt θ Λ Y A).symm

end Weight
end RankTwoForms
