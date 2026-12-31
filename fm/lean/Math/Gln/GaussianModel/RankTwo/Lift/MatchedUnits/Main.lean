import Gln.GaussianModel.RankTwo.Lift.MatchedUnits.EquationUnit
import Gln.GaussianModel.RankTwo.Lift.MatchedUnits.Division

noncomputable section

namespace RankTwoForms.Lift

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Kit Kit.Data Amb Match

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {N M V Q : Amb K P} {Θ e ρ w : ℝ} {g X : K.Mod Unit} {S : Set Site}

namespace Match.Wide

variable (c : Wide 𝒦 V Q ρ w) (u : 𝒦.Divisor Θ e (M * Q) S g) (n : 𝒦.Late N) (m : 𝒦.Plain M) (d : Disjoint N.sites S)
  (d' : Disjoint M.sites Q.sites)
include c u n m d d'

theorem multiples (θ) : N.source * g ≤ (N * M * Q).source ∧ (N * M * V).share 𝒦.γ θ (N.source * g) = (M * V).share 𝒦.γ θ g := by
  obtain ⟨_, -, _, _, l, -⟩ := u
  have := c.rod; have := c.matrix.subset
  rw [mul_assoc N, mul_assoc N]
  exact ⟨by amb, share_source_mul _ N (M * V) θ g (l := l.trans (c.source_le m.valid d'))⟩

theorem near (f : 𝒦.Frame (N * M * V)) (k : M.gen < N.gen) (h : 1 ≤ 2 * Θ) (b : ∀ i, 2 * (2 * Θ) ≤ N.deg i) (t : w ≤ M.tot)
    (l : X ≤ (N * M * Q).source) : 𝒦.length (N * M * Q) X (N.source * g ⊔ 𝒦.jet (N * M * Q) (2 * Θ)) ≤
      2 * Θ ^ 2 * (M.tot - w) + 32 * Θ ^ 3 + 4 * Θ * e * N.tot +
        𝒦.H ^ 2 * ((N * M * V).share 𝒦.γ (2 * Θ) X + (M * V).share 𝒦.γ (2 * Θ) g) + 5 * (𝒦.H ^ 3 * 𝒦.η) := by
  obtain ⟨a, s⟩ := c.multiples u n m d d' (2 * Θ)
  obtain ⟨_, -, _, _, _, -, -, ga⟩ := u
  have := c.rod; have q := c.matrix.const
  have d₁ : Disjoint (N * M).sites Q.sites := by sites
  have f₁ : 𝒦.Frame (N * M) := by amb
  have f₂ := f₁.mul_const q d₁
  have b₁ (i) : 2 * (2 * Θ) ≤ (N * M).deg i := by degs [b i]
  have h₁ := fill 𝒦 N (M * Q) (2 * Θ) g (f := mul_assoc N M Q ▸ f₂)
  rw [← mul_assoc N, mul_tot, q.tot] at h₁
  have j := f₂.jet_le h
  have i := c.source_le f₁.valid d₁
  have h₂ := length_source 𝒦 (N * M * Q) X (N.source * g ⊔ 𝒦.jet (N * M * Q) (2 * Θ))
  have h₃ := c.equations f₁ f d₁ h b₁ (by degs) (sup_le l (sup_le a j)) (by within)
  have h₄ := (share_sup_le 𝒦.γ _ (2 * Θ) _ _ f.valid (l.trans i) ((sup_le a j).trans i)).trans <| add_le_add le_rfl <|
    (share_sup_le 𝒦.γ _ (2 * Θ) _ _ f.valid (a.trans i) (j.trans i)).trans (add_le_add s.le (c.share_jet f₁ d₁ h b₁))
  have h₅ : Θ * N.tot * (M * Q).deficit 𝒦.γ (2 * Θ) g ≤ Θ * N.tot * e :=
    mul_le_mul_of_nonneg_left (by rw [deficit_eq]; linarith) (mul_nonneg (by linarith) n.valid.tot_nonneg)
  linarith [mul_le_mul_of_nonneg_left h₄ (sq_nonneg 𝒦.H), 𝒦.η_le 3, 𝒦.error_mono (by norm_num : 2 ≤ 3)]

end Match.Wide

variable (𝒦) in
theorem Kit.hasMatched : 𝒦.HasMatched := by
  refine fun {e ν} r p => ⟨fun i => (p.u i).divisor r, fun {N} i n g s d => ?_⟩
  obtain ⟨t, _, _, _, -⟩ := r.bounds
  replace s : N.size ≤ 𝒦.H / 2 := s
  have d₁ : Disjoint ((p.u i).S ∪ (p.u i).T) ((p.u !i).S ∪ (p.u !i).T) := by cases i; exacts [p.disjoint.symm, p.disjoint]
  have d₂ (i) : Disjoint N.sites ((p.u i).S ∪ p.G.Q.sites ∪ (p.u i).T) := by unfold Pair.sites at d; cases i <;> sites
  rw [show p.amb N = N * (p.u !i).amb * (p.u i).amb * p.G.Q by cases i; exacts [rfl, congrArg (· * _) (mul_right_comm ..)]]
  have all (i) := And.intro (d₂ i) <| (fun u : 𝒦.Equation ν p.G i => And.intro (u.divisor r) <| And.intro u.equation_amb_admissible.plain <| And.intro u.gen_amb_eq_one <|
    And.intro (u.size_ambient_le_div_twenty r) <| And.intro (a := u.amb.sites ⊆ u.S) u.subset <| And.intro u.apart <| And.intro u.apart' (u.share_V r)) (p.u i)
  obtain ⟨⟨_, u, m, _, _, _, _, _, s₁⟩, _, u', m', _, _, _, _, _, s₂⟩ := And.intro (all i) (all !i)
  have c := r.wide p.G
  have := r.size_block p.G
  have tot := (p.u i).tot_amb_eq_add
  have := (p.u !i).tot_amb_eq_add
  have b := (p.u !i).le_deg r
  unfold Pair.multiples
  rw [show (p.u !!i).amb = (p.u i).amb by cases i <;> rfl]
  clear all d d₂
  generalize (p.u i).amb = M at *
  generalize (p.u !i).amb = M' at *
  generalize p.G.Q = Q at *
  have := c.rod; have := c.matrix.subset
  obtain ⟨a, s₃⟩ := c.multiples (N := N * M) u' (by amb) m' (by sites) (by sites) (2 * ν.Θ)
  rw [mul_right_comm N] at a s₃
  refine (c.near (N := N * M') u (by amb) m (by sites) (by sites) (by amb) (by degs) (by linarith) (fun j => by degs [b j]) (by linarith) a).trans ?_
  rw [s₃, mul_tot, tot, ‹M'.tot = _›]
  have : ν.Θ ^ 2 * ν.m = 16 * ν.Θ ^ 4 := by unfold Numbers.m Numbers.θ; ring
  linarith [mul_le_mul_of_nonneg_left (add_le_add s₂ s₁) (sq_nonneg 𝒦.H), r.error_le 3,
    pow_le_pow_right₀ (by linarith : 1 ≤ ν.Θ) (by norm_num : 3 ≤ 4),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) (by linarith : 1 ≤ ν.Θ)) (by linarith : 1 ≤ ν.d)]

end RankTwoForms.Lift
