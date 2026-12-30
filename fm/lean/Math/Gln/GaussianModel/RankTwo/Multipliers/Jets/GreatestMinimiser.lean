import Gln.GaussianModel.MaassForms.Variety.Hull.Main

namespace RankTwoForms.Jets
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k : SubField Ω} {k' : SubField Ω'} {N A M B Q : Ω.Sub Unit} {N' A' K' : Ω'.Sub Unit} {Λ c : ℝ} {S : Set Site}

theorem exists_perm_fix (s : S.Countable) (e : sys N A = sys M B) (n : On Sᶜ N) (a : On Sᶜ A) (m : On Sᶜ M) (b : On Sᶜ B) :
    ∃ g : Perm Site, (∀ x ∈ S, g x = x) ∧ perm g N = M ∧ perm g A = B := by
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  rw [on_perm] at m b
  obtain ⟨U, u, x, y⟩ := Sys.exists_sites N A
  obtain ⟨f, p, q⟩ := Site.exists_glue₂ (T := U ∩ (Sᶜ ∩ g ⁻¹' Sᶜ)) s (u.mono Set.inter_subset_left) 1 g (by grind) (by simp; grind)
  exact ⟨f, p, On.congr (On.inter x (On.inter n m)) q, On.congr (On.inter y (On.inter a b)) q⟩

variable [Complete Ω] [Complete Ω']

theorem le_excess_minimiser (n : k N) (l : 0 < Λ) (h : ∀ t, 0 ≤ t → rawHull k t N A ≤ rawHull k Λ N A + (t - Λ) * c) : c ≤ exc (minimiser k Λ N A) A := by
  obtain ⟨t, mono, mem, lim⟩ := exists_seq_strictMono_tendsto' l
  have m (j) := isMinimiser n (mem j).1.le A
  have T := tendsto_iInf_of_antitone (X := fun j => minimiser k (t j) N A) fun i j e => minimiser_mono n n (mem i).1.le (mono.monotone e) le_rfl le_rfl
  have s := ((continuous_excess₃ continuous_id (continuous_const (y := A))).tendsto _).comp T
  have r := ((continuous_excess₃ (continuous_const (y := N)) continuous_id).tendsto _).comp T
  have M := isMinimiser_of_le n l.le (k.iInf_mem fun j => (m j).mem) (iInf_le_of_le 0 (m 0).le) <| le_of_tendsto' (r.add (lim.mul s)) fun j =>
    (m j).eq.ge.trans (unnormalisedHull_mono (mem j).1.le (mem j).2.le le_rfl le_rfl)
  refine (ge_of_tendsto' s fun j => ?_).trans (excess_mono₃ M.le_minimiser le_rfl)
  have := (m j).tangent l.le
  exact le_of_mul_le_mul_left (by dsimp; linarith [h _ (mem j).1.le]) (sub_pos.2 (mem j).2)

theorem minimiser_eq (m : IsMinimiser k' Λ N' A' K') (n : k N) (l : 0 < Λ) (p : 0 < c) (h : ∀ t, 0 ≤ t → rawHull k' t N' A' = rawHull k t N A * c)
    (e : exc K' A' = exc (minimiser k Λ N A) A * c) : minimiser k' Λ N' A' = K' := by
  have g := isMinimiser m.source l.le A'
  have := le_excess_minimiser (A := A) (c := exc (minimiser k' Λ N' A') A' / c) n l fun t z => le_of_mul_le_mul_right (by
    have := g.tangent z
    rw [h _ z, h _ l.le] at this
    exact this.trans_eq (by field_simp)) p
  rw [div_le_iff₀ p, ← e] at this
  have e := g.eq.symm.trans m.eq
  rw [excess_of_ge₂ g.le, excess_of_ge₂ m.le] at e
  exact (eq_of_le_of_rk_le m.le_minimiser (by nlinarith)).symm

theorem minimiser_inf (r : k.Rich) (c : k N) (q : k Q) (l : 0 < Λ) (n : On S N) (a : On S A) (o : On Sᶜ Q) :
    minimiser k Λ (N ⊓ Q) A = minimiser k Λ N A ⊓ Q := by
  have i := on_minimiser (k := k) l.le n a
  obtain z | z := (rk_nonneg Q).eq_or_lt
  · obtain rfl := rk_eq_zero.1 z.symm
    simpa using (isMinimiser (k.inf c q) l.le A).le
  exact minimiser_eq ((isMinimiser c l.le A).inf_const r q n a i o) c l z (fun _ t => unnormalisedHull_inf_const r t c q n a o) (excess_inf_eq_mul_rk₂ i a o)

end RankTwoForms.Jets
