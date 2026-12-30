import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.Basic
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.ConePolynomials

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.NefGradedModule
open Filter RegularModule
open scoped Nat
universe u
variable {M : Weights} {R : Type u} [Ring R] [Length R] {P Q : NefGradedModule M R} {n m : ℕ} {c : AddSubmonoid M.Λ} {μ : M.nef}

theorem Regular.model (p : P.Regular) (f : ∀ a, P.length a ≠ ⊤) : Nonempty (Model P.hilbert) :=
  exists_model M.exists_nef M.nef_le fun μ ⟨n, s, h⟩ =>
    ⟨M.net_nef h, n, fun a => Fits.euler (fits (μ := ⟨μ, M.net_nef h⟩) (M.net_mem h) a) f (p a ⟨μ, _⟩ s h)⟩

theorem Grows.pow_eq_zero (g : P.Grows c n) (X : Model P.hilbert) (k : μ.1 ∈ c) : (X.χ μ - 1) ^ (n + 1) = 0 :=
  X.pow_eq_zero fun a => let ⟨C, h⟩ := g a μ k; ⟨|C|, h.mono fun k l => (abs_of_nonneg ENNReal.toReal_nonneg).trans_le <|
    ENNReal.toReal_le_of_le_ofReal (by positivity) (l.trans (by gcongr; exact le_abs_self C))⟩

theorem Grows.prod_eq_zero (g : P.Grows c n) (X : Model P.hilbert) (l : n < m) {μ : Fin m → M.Λ}
    (k : ∀ i, μ i ∈ AddSubgroup.closure ((c ⊓ M.nef : AddSubmonoid _) : Set M.Λ)) : ∏ i, (X.χ (μ i) - 1) = 0 :=
  char_prod_eq_zero (N := c ⊓ M.nef) X.χ (fun μ k => pow_eq_zero_of_le l (g.pow_eq_zero X (μ := ⟨μ, k.2⟩) k.1)) k

theorem Regular.exists_extension (p : P.Regular) (f : ∀ a, P.length a ≠ ⊤) : ∃ F : M.Λ → ℝ, (∀ a : M.nef, F a = P.hilbert a) ∧
    ∀ c ≤ M.nef, ∀ n, P.Grows c n → ∀ m > n, ∀ μ : Fin m → M.Λ, (∀ i, μ i ∈ AddSubgroup.closure (c : Set M.Λ)) →
      ∀ x, ∑ I : Finset (Fin m), (-1) ^ (m - I.card) * F (x + ∑ i ∈ I, μ i) = 0 := by
  obtain ⟨X⟩ := p.model f
  refine ⟨fun x => X.l (X.χ x), X.eq, fun c o n g m l μ k x => ?_⟩
  rw [difference_eq, g.prod_eq_zero X l (by rwa [inf_of_le_left o]), mul_zero, map_zero]

theorem Regular.difference_eq_zero (p : P.Regular) (f : ∀ a, P.length a ≠ ⊤) {c m} (g : P.Grows c n) (l : n < m) (a) (μ : Fin m → M.nef)
    (k : ∀ i, (μ i).1 ∈ c) : ∑ I : Finset (Fin m), (-1) ^ (m - I.card) * P.hilbert (a + ∑ i ∈ I, μ i) = 0 := by
  obtain ⟨X⟩ := p.model f
  simp [← X.eq, difference_eq, g.prod_eq_zero X l (μ := (μ ·)) fun i => AddSubgroup.subset_closure ⟨k i, (μ i).2⟩]

theorem Regular.eventually_le (p : P.Regular) (f : ∀ a, P.length a ≠ ⊤) (g : P.Grows c n) (a) (k : μ.1 ∈ c) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, P.hilbert (a + k • μ) ≤ C * k ^ n := by
  obtain ⟨X⟩ := p.model f
  obtain ⟨C, h⟩ := (X.tendsto (g.pow_eq_zero X k) a).bddAbove_range
  refine ⟨C / n !, (eventually_gt_atTop 0).mono fun k o => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← div_le_iff₀ (by positivity)]; exact h ⟨k, rfl⟩

theorem Good.prod (h : P.Good) (k : Q.Good) : (P.prod Q).Good := by
  have e (a) : (P.prod Q).length a = .ofReal (P.hilbert a + Q.hilbert a) := by
    rw [hilbert, hilbert, ENNReal.ofReal_add (by simp) (by simp), ENNReal.ofReal_toReal (h.finite a), ENNReal.ofReal_toReal (k.finite a)]
    simpa [length] using len_prod (⊤ : Submodule R (P.obj a)) (⊤ : Submodule R (Q.obj a))
  refine ⟨h.regular.prod k.regular, by simp [e], ?_, fun c a μ m => ?_⟩
  · have z {P : NefGradedModule M R} (h : P.Supported M.unit) : ∀ᶠ n : ℕ in atTop, ∀ a b : M.nef, b - a = M.wt (n • M.unit) → P.act a b 1 = 0 := by
      obtain ⟨n, h⟩ := h
      refine (eventually_ge_atTop n).mono fun m l a b e => LinearMap.ext fun x => ?_
      obtain ⟨m, rfl⟩ := exists_add_of_le l
      have o (n : ℕ) := M.one_mem_wt (nsmul_nonneg M.unit_nonneg n)
      rw [← mul_one 1, ← P.act_act (b := a + n • ⟨M.wt M.unit, M.unit_nef⟩) (by simpa [← sub_sub, e, add_smul] using o m) (by simpa using o n), h a _ (by simp)]
      simp
    exact ((z h.torsion).and (z k.torsion)).exists.imp fun n z a b e => by simp [z.1 a b e, z.2 a b e]
  · obtain ⟨C, x⟩ := h.regular.eventually_le h.finite (h.grows c) a m
    obtain ⟨D, y⟩ := k.regular.eventually_le k.finite (k.grows c) a m
    exact ⟨C + D, (x.and y).frequently.mono fun k l => (e _).trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩

end SteinbergRankThree.Bundles.Curves.NefGradedModule
