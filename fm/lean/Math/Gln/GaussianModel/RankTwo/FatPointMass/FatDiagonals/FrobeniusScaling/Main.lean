import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.FrobeniusScaling.Heights

namespace RankTwoForms.GenericSurface
open GaussianFoundations GaussianFoundations.Galois Maass Filter Diagonals.Scale

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω)

theorem hull_diagonal {X : Sys Ω} {a : Fin 2 → ℝ} {s Λ : ℝ} (x : X.Over S.const ⊤) (p : 0 < s) (a0 : ∀ i, 0 < a i) (l : 0 ≤ Λ) :
    S.hull ((S.act (.of s s)).sysMap X) (fun i => s * a i) (s ^ 2 * Λ) = s ^ 2 * S.hull X a Λ := hull_act S p (by simp [p]) x a0 l

theorem rational_diagonal {I : Type} {𝓕 𝓖 : Varieties (fun _ : I => Ω) (Fin 2)} {s : I → ℝ} {X : I → Sys Ω} (f : ∀ n, 𝓕.term n = S.variety)
    (g : ∀ n, 𝓖.term n = S.variety) (u : 𝓖.𝒰 = 𝓕.𝒰) (e : ∀ n, 𝓖.unit n = s n * 𝓕.unit n) (x : 𝓕.Rational X) :
    𝓖.Rational (fun n => (S.act (.of (s n) (s n))).sysMap (X n)) ∧
      ∑ i, 𝓖.deg (fun n => (S.act (.of (s n) (s n))).sysMap (X n)) i ≤ ∑ i, 𝓕.deg X i := by
  set Y := fun n => (S.act (.of (s n) (s n))).sysMap (X n)
  have o := (S.over_family f).1 x.over
  have y : 𝓖.Over Y := (S.over_family g).2 (by rw [u]; exact o.mono fun _ => S.over_act.2)
  have p (n) : 0 < s n := (pos_iff_pos_of_mul_pos (e n ▸ 𝓖.unit_pos n)).2 (𝓕.unit_pos n)
  have h (Λ) (l : 0 < Λ) : ∑ i, 𝓖.tilt Y i Λ ≤ ∑ i, 𝓕.deg X i := le_of_forall_pos_le_add fun ε z => by
    obtain ⟨τ, t, h⟩ := exists_tilt_act_le S l z
    refine (le_of_tendsto_of_tendsto (u ▸ tendsto_finsetSum _ fun i _ => y.tendsto_tilt i l.le)
      ((tendsto_finsetSum .univ fun i _ => x.over.tendsto_tilt i t).add_const ε) (o.mono fun n o => ?_)).trans ?_
    · beta_reduce; rw [f n, g n, e]; exact h (𝓕.unit_pos n) (by simp [p]) o
    · gcongr with i; exact x.over.tilt_le_of_nat (x.tilt_le i) t
  have r := (y.rational (a := fun _ => ∑ i, 𝓕.deg X i) fun i Λ => (y.tilt_mono i Λ.cast_nonneg (lt_add_one _).le).trans <|
    (Finset.single_le_sum (fun i _ => y.tilt_nonneg i (by positivity)) (Finset.mem_univ i)).trans (h _ (by positivity))).1
  exact ⟨r, le_of_tendsto (tendsto_finsetSum _ fun i _ => r.tendsto_deg i) ((eventually_gt_atTop 0).mono h)⟩

end RankTwoForms.GenericSurface
