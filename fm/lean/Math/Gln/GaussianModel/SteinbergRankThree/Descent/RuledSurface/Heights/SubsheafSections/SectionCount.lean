import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.SubsheafSections.Kernel

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Hulls RankTwoForms.Slopes
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {ξ : V.Cl} {A A' M S Z : Ω.Sub Unit} {P : Sys Ω} {κ e y ε ε' Λ Λ' : ℝ}

theorem RaisesSlopes.weaken (h : RaisesSlopes ξ A y Λ ε) (l : Λ' ≤ Λ) (e : ε ≤ ε') : RaisesSlopes ξ A y Λ' ε' := fun Y G u v m a b f i t s k => by
  have : rk A ≤ 1 := by simpa using rk_le_card A
  exact le_trans (by gcongr) (h ⟨a.1, a.2.trans l⟩ ⟨b.1, b.2.trans l⟩ f i t s k)

theorem Counts.weaken (h : Counts ξ Z A S y Λ ε) (l : Λ' ≤ Λ) : Counts ξ Z A S y Λ' ε :=
  { h with raisesSlopes_quotient := h.raisesSlopes_quotient.weaken l le_rfl, count := le_trans (by gcongr; simp) h.count }

theorem Completes.exists_counts (h : V.Completes ξ M A A') (eq : sys M A = P) (n : Nef ξ) (z : V.Sheaf Z) (p : V.Finite P) (κ0 : 0 < κ) (l : 0 ≤ Λ)
    (e0 : 0 ≤ e) (u : RaisesSlopes ξ A' y Λ (3 * e)) (degree : ξ ⬝ V.cls P ≤ y + e)
    (full : ∀ Y : Sys Ω, Y.IsSub V.const P → κ * (y - 2 * e) * P.rank ≤ P.size - Y.size + κ * (ξ ⬝ V.chern Y))
    (cost : letI W := sys ⊤ Z * P; Z ≠ ⊤ → W.raw V.const (κ * Λ) ≤ κ * (ξ ⬝ V.chern W + e * W.rank)) : ∃ A S, Counts ξ Z A S y Λ (5 * e) := by
  obtain ⟨R, c, oZ, -⟩ := Sys.exists_sites Z Z
  obtain ⟨M, A, A', rfl, h, u, ⟨oM, oA⟩, oA'⟩ : ∃ M A A', sys M A = P ∧ V.Completes ξ M A A' ∧ RaisesSlopes ξ A' y Λ (3 * e) ∧
      (On Rᶜ M ∧ On Rᶜ A) ∧ On Rᶜ A' := by
    obtain ⟨g, -, o⟩ := exists_perm_off c ((On Rᶜ).top (L := Ω) (ι := Unit)) ((M.prod A).prod A')
    exact ⟨_, _, _, by simpa, h.copy g, u.copy g, by simpa only [Lax.map_prod, class_prod_iff] using o⟩
  obtain ⟨m, -, r⟩ := Sys.over_sys.1 p.over
  have z1 : 0 ≤ 1 - rk Z := by simpa using rk_le_card Z
  have i := On.indep_compl oZ oA'
  obtain ⟨S, s⟩ : ∃ S, IsMinimiser V.const (κ * Λ) M (Z ⊔ A) S := ⟨_, isMinimiser m (by positivity) _⟩
  have ker : exc S (Z ⊔ A') = exc S (Z ⊔ A) := by
    have le : S ≤ ⊤ ⊓ M := by simpa using s.le
    rw [← excess_inf_right_of_le₂ le, kernel_inf_sup (On R).top oZ oM oA', h.inf, ← kernel_inf_sup (On R).top oZ oM oA, excess_inf_right_of_le₂ le]
  have a : rawHull V.const (κ * Λ) M (Z ⊔ A) ≤ κ * exc M A * (ξ ⬝ V.poles Z + (1 - rk Z) * (ξ ⬝ V.cls (sys M A) + e)) := by
    by_cases t : Z = ⊤
    · simp [t, poles_const V.const.top, unnormalisedHull_eq_zero m s.nonneg le_top]
    have := cost t
    rw [chern, cls_mul (z.finite t) p, Sys.rank_mul, sys_mul (On R).top oZ oM oA] at this
    simp only [poles, chern, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, top_inf_eq, dot_smul, dot_add, show exc ⊤ Z = 1 - rk Z by simp [exc]] at this ⊢
    linarith
  have b := full _ (Sys.isSub_sys s.mem s.le A)
  rw [chern_subsystem p s.mem s.le, show S ⊓ A = S ⊓ A' by have := h.inf; have := s.le; order, Sys.size_sys, Sys.size_sys, Sys.rank_sys] at b
  rw [s.eq, excess_of_ge₂ s.le] at a
  have d := h.height
  grw [chern, dot_smul, Sys.rank_sys, degree] at d
  refine ⟨A', S, h.sheaf, by linarith [h.rank], i, s.mem, by rw [h.rank]; nlinarith only [d, r, e0], u.weaken le_rfl (by linarith), le_of_mul_le_mul_left ?_ κ0⟩
  rw [h.rank, ker]
  linear_combination a + b + κ * (poles_inf_le n s.mem h.sheaf + d) + κ * exc M A * ((1 - rk Z) * degree + 2 * e * rk_nonneg Z)

end SteinbergRankThree.Hodge.Variety
