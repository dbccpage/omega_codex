import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullAtDepth

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {M J Y : K.Mod ι} {R : K.Sub ι} {A : P → K.Sub ι} {m : P → ℝ}
  {k θ Θ η η' Λ : ℝ}

namespace Weight

variable (w : Weight P)

theorem lengthDeficit_vanish_le (Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (o : θ ≤ Θ) (h : ∀ z, m z ≤ Θ) (p : 0 < θ := by positivity)
    (b : M ≲ ball 0 := by within) (l : 0 ≤ Λ := by positivity) : w.lengthDeficit Λ M (vanish M A m) ≤ Θ * w.deficitAt θ Λ M A := by
  have := p.trans_le o
  grw [← w.deficitAt_anti o Λ M A, w.mul_deficitAt Θ Λ M A]
  exact w.lengthDeficit_mono le_rfl fun z => vanish_le_vanish (h z)

theorem mul_exponent_le (Λ : ℝ) (A : P → K.Sub ι) (o : θ ≤ Θ) (i : twist Θ M ≤ J) (p : 0 < θ := by positivity) (b : M ≲ ball 0 := by within)
    (l : 0 ≤ Λ := by positivity) : Λ * w.lenShare (fun z => J ⊔ sub (A z)) M ≤ len M J + Θ * w.deficitAt θ Λ M A :=
  sub_le_iff_le_add'.1 ((w.gain_le Λ A i).trans (w.lengthDeficit_vanish_le Λ M A o fun _ => le_rfl))

theorem le_len_deep (Λ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (o : θ ≤ Θ) (h : ∀ z, m z ∈ Set.Icc 0 Θ) (p : 0 < θ := by positivity)
    (b : M ≲ ball 0 := by within) (l : 0 ≤ Λ := by positivity) :
    Λ * (w fun z => m z * exc (span M) (A z)) ≤ len M (w.deep M A m) + Θ * w.deficitAt θ Λ M A := by
  have := Bdd.of_mem h
  grw [← w.lengthDeficit_vanish_le Λ M A o fun z => (h z).2, ← w.lenHull_le_len_lenKer Λ (le_refl M) (vanish M A m), lengthDeficit,
    w.lenShare_vanish_self M A fun z => (h z).1, add_sub_cancel]

theorem len_le_values (Λ : ℝ) (r : w.share A R = 0) (o : θ ≤ Θ) (i : Y ≤ M) (p : 0 < θ := by positivity) (b : M ≲ ball 0 := by within)
    (l : 0 ≤ Λ := by positivity) :
    len Y (twist Θ M ⊔ sub R) ≤ Θ * (exc (span M) R - w.hullAt θ Λ M A) + Λ * w.lenShare (vanish M A fun _ => Θ) Y := by
  have q := p.trans_le o
  have j := twist_le M q.le
  have := w.lenHull_le_inf Λ M (vanish M A fun _ => Θ) (Y ⊔ (twist Θ M ⊔ sub R))
  grw [inf_comm, sup_inf_assoc_of_le _ i, sup_inf_assoc_of_le _ j, w.lenShare_sup_le _ Y _, sup_comm _ (_ ⊓ M), w.lenShare_sup_of_le (by simp),
    w.lenShare_vanish_of_share r inf_le_left] at this
  grw [w.hullAt_mono o (le_refl Λ) M A]
  linarith [len_eq_of_le_left i (twist Θ M ⊔ sub R), len_target M R q.le, w.mul_hullAt Θ Λ M A]

theorem len_le_values' (Λ : ℝ) (r : w.share A R = 0) (o : θ ≤ Θ) (i : twist Θ Y ≤ M) (p : 0 < θ := by positivity) (b : M ≲ ball 0 := by within)
    (l : 0 ≤ Λ := by positivity) : len Y (M ⊔ sub R) ≤ Θ * (exc (span M) R - w.hullAt θ Λ M A) + Λ * w.lenShare (fun z => M ⊔ sub (A z)) Y := by
  have := w.len_le_values Λ r o i
  rw [w.lenShare_vanish_twist M A _ Θ Y, len_twist_left Θ Y _] at this
  simpa [vanish_def] using this

theorem deficitAt_le_of_le (θ Λ : ℝ) (A : P → K.Sub ι) (i : twist k M ≤ J) (j : J ≤ M) (p : 0 < θ := by positivity) (q : 0 ≤ k := by positivity)
    (b : M ≲ ball 0 := by within) (l : 0 ≤ Λ := by positivity) : θ * w.deficitAt θ Λ J A ≤ (θ + k) * w.deficitAt θ Λ M A + len M J := by
  have x := w.isLenMinimiser Λ J (vanish J A fun _ => θ)
  have a := (w.gain_le Λ A (twist_twist θ k M ▸ ((twist θ).mono i).trans x.twist_le)).trans
    (w.lengthDeficit_vanish_le Λ M A (le_add_of_nonneg_right q) (fun _ => le_rfl) p)
  rw [← w.gain_add Λ A x.le j (by within [x.within]), x.gain_eq, gain] at a
  linarith [w.mul_deficitAt θ Λ J A, mul_nonneg l (w.lenShare_nonneg (fun z => J ⊔ sub (A z)) M)]

variable {w}

theorem balanced_iff (p : 0 < θ := by positivity) (b : M ≲ ball 0 := by within) :
    w.Balanced θ η Λ M A ↔ w.deficitAt θ Λ M A ≤ η * (Λ * w.share A (span M)) := by
  rw [Balanced, w.deficitAt_eq θ Λ M A]; constructor <;> intro <;> linarith

theorem balanced_iff_corank (p : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) :
    w.Balanced θ η Λ M A ↔ ∀ J ≤ M, twist θ M ≤ J → Λ * ((1 - η) * w.share A (span M) - w.shareAt θ M A J) ≤ len M J / θ := by
  simp only [Balanced, hullAt, le_div_iff₀ p]
  refine ⟨fun h J j i => ?_, fun h => w.le_lenHull_of_le (by simp) (twist_le M p.le) fun J j i _ => ?_⟩
  · linear_combination h + w.lenHull_le Λ (vanish M A fun _ => θ) j - Λ * w.mul_shareAt M A J p
  · linear_combination h J j i + Λ * w.mul_shareAt M A J p

theorem Balanced.mono (h : w.Balanced θ η Λ M A) (o : θ ≤ Θ) (e : η ≤ η') (p : 0 < θ := by positivity) (b : M ≲ ball 0 := by within)
    (l : 0 ≤ Λ := by positivity) : w.Balanced Θ η' Λ M A := by
  have := w.share_nonneg A (span M)
  grw [Balanced, ← e, ← w.hullAt_mono o (le_refl Λ) M A]; exact h

@[simp] theorem balanced_twist : w.Balanced θ η Λ (twist k M) A ↔ w.Balanced θ η Λ M A := by simp [Balanced]

@[simp] theorem balanced_move {g} : w.Balanced θ η Λ (move g M) (fun z => perm g (A z)) ↔ w.Balanced θ η Λ M A := by simp [Balanced]

end Weight
end RankTwoForms
