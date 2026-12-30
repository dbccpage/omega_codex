import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.IsogenySumTwist

noncomputable section

universe u

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p Γ A}

theorem HasWeights.lat {s : Finset ℤ} {N : ℕ → SemilinearOperatorModule.{u} S} (h : HasWeights s N) {d : Type} [Fintype d] (ρ : Γ → Matrix d d ℤ_[p]) (k : ℕ)
    (z : ∀ n, d → (N n).X) (kill : ∀ n, ∀ a ∈ S.J k n, ∀ x : (N n).X, a • x = 0)
    (act : ∀ n g l, (N n).act g (z n l) = ∑ a, algebraMap ℤ_[p] A (ρ g a l) • z n a)
    (inj : ∃ e : ℕ, ∀ n (b : d → A), ∑ l, b l • z n l = 0 → ∀ l, (p : A) ^ e * b l ∈ S.J k n) : HasWeights s (S.lat ρ k) := by
  let q : ∀ n, d → (A ⧸ S.J k n) →ₗ[A] (N n).X := fun n l =>
    Submodule.liftQ (S.J k n) (LinearMap.toSpanSingleton A _ (z n l)) fun a ha => kill n a ha _
  let F : ∀ n, (d → A ⧸ S.J k n) →ₗ[A] (N n).X := fun n => ∑ l, q n l ∘ₗ LinearMap.proj l
  have hF : ∀ n (b : d → A), F n (fun l => Ideal.Quotient.mk _ (b l)) = ∑ l, b l • z n l := fun n b => by
    simp only [F, LinearMap.sum_apply]
    rfl
  have sj : ∀ n (x : d → A ⧸ S.J k n), ∃ b : d → A, x = fun l => Ideal.Quotient.mk _ (b l) := fun n x => by
    choose b hb using fun l => Ideal.Quotient.mk_surjective (x l)
    exact ⟨b, funext fun l => (hb l).symm⟩
  refine h.comap (fun n => ⟨F n, fun g x => ?_⟩) ?_
  · obtain ⟨b, rfl⟩ := sj n x
    have e : (S.lat ρ k n).act g (fun l => Ideal.Quotient.mk _ (b l)) =
        fun a => Ideal.Quotient.mk (S.J k n) (∑ l, algebraMap ℤ_[p] A (ρ g a l) * S.σ g (b l)) := by
      funext a
      rw [map_sum]
      rfl
    refine (congrArg (F n) e).trans ((hF n _).trans (Eq.trans ?_ (congrArg ((N n).act g) (hF n b)).symm))
    simp only [map_sum, LinearMap.map_smulₛₗ, act, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  · obtain ⟨e, he⟩ := inj
    refine ⟨e, fun n x hx => ?_⟩
    obtain ⟨b, rfl⟩ := sj n x
    funext l
    exact Ideal.Quotient.eq_zero_iff_mem.2 (he n b ((hF n b).symm.trans hx) l)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
