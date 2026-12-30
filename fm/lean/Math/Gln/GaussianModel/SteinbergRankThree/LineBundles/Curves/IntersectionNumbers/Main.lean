import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.CoprimeSections

namespace SteinbergRankThree.Bundles.Curves
open Forms
universe u
variable {M : Weights} {R : Type u} [Ring R] [Length R] {c : AddSubmonoid M.Λ} {P : NefGradedModule M R} {A B : P.Sub} {f g : M.nef → ℝ} {o : M.Λ}

theorem NefGradedModule.Sub.IsFormula.quartic (h : A.IsFormula) (p : P.Good) (k : c ∈ M.cones) : A.hilbert ∈ quartic c := quartic_hilbert h p k

theorem NefGradedModule.Sub.IsFormula.isForm (h : A.IsFormula) (h' : B.IsFormula) (p : P.Good) (k : c ∈ M.cones) (l : ∀ a, B.obj a ≤ A.obj a)
    {I : Set (M.S × M.Λ)} (m : ∀ s ∈ I, s.2 ∈ AddSubgroup.closure (c : Set M.Λ))
    (e : ∀ s ∈ I, ∀ a b : M.nef, b - a = s.2 → ∀ x ∈ A.obj a, P.act a b s.1 x ∈ B.obj b) (o) : M.IsForm c I (form c o (A.hilbert - B.hilbert)) where
  swap _ _ := AddMonoidHom.ext (form_swap _ _ _)
  swap' := form_swap₂ _
  unit n g := Kills.form_eq_zero (fun s i => ⟨m s i, e s i⟩) h h' p k l n g o
  apart {_ _ μ ν} m n g := by
    let V := LinearMap.ker (⟨⟨(form c o · μ ν), by simp⟩, by simp⟩ : (M.nef → ℝ) →ₗ[ℝ] M.Λ →+ ℝ)
    have this {A : P.Sub} (h : A.IsFormula) := hilbert_mem (V := V) (fun x => x.apart k m n g o) h p
    exact V.sub_mem (this h) (this h')

theorem NefGradedModule.Sub.IsFormula.form_nonneg (h : A.IsFormula) (p : P.Good) (k : c ∈ M.cones) {μ : Fin 3 → M.Λ} (m : ∀ i, μ i ∈ c) (l : o - ∑ i, μ i ∈ c) :
    0 ≤ form c o (P.hilbert - A.hilbert) (μ 0) (μ 1) (μ 2) := by
  obtain ⟨N, -, X, Y, x, y, i, -, e⟩ := exists_images h p
  choose ν n using fun i => exists_cone k (m i)
  obtain ⟨a, l⟩ := exists_cone k l
  rw [e, map_sub, sub_eq_iff_eq_add.1 l, Fin.sum_univ_three, n, n, n]
  exact sub_nonneg.2 (x.form_le k y i ..)

theorem NefGradedModule.Sub.IsFormula.form_add_principal (h : A.IsFormula) (p : P.Good) (k : c ∈ M.cones) {s μ} (m : μ ∈ AddSubgroup.closure (c : Set M.Λ))
    (g : M.Generates c {(s, μ)}) (o) : form c (o + μ) A.hilbert = form c o A.hilbert := by
  have z (o) : form c o A.hilbert μ = 0 := by
    simpa using Kills.form_eq_zero (I := ∅) (s := s) (fun _ => False.elim) h (.bot p) p k bot_le m (by simpa) o
  rw [form_add, add_eq_left]; ext x y w
  simpa [form_add, z o, top_swap x μ] using congr($(z (o + x)) y w)

theorem NefGradedModule.Good.form_eq (p : P.Good) (k : c ∈ M.cones) {μ : Fin 3 → M.Λ} (m : ∀ i, μ i ∈ c) (l : o - ∑ i, μ i ∈ c) :
    form c o P.hilbert (μ 0) (μ 1) (μ 2) = central P.hilbert o μ := by
  choose ν n using fun i => exists_cone k (m i)
  obtain ⟨a, l⟩ := exists_cone k l
  have d (x f) : fwdDiff x (pull c f) = pull c (fwdDiff (total Sys.deg x).1 f) := by ext; simp [fwdDiff]
  have h : Approx P.hilbert (pull c P.hilbert) := by
    refine ⟨?_, by simp⟩
    simp only [mem_poly_succ, d]
    exact fun x y z u v => funext fun q => (diffs_ofFn _ (fun i => (total Sys.deg (![v, u, z, y, x] i)).1) _).trans
      (p.regular.difference_eq_zero p.finite (p.grows k) (by simp) _ _ fun _ => (total Sys.deg _).2)
  have e : central P.hilbert o μ = diffs P.hilbert (.ofFn fun i => (2 • ν i).1) a / 8 := by
    rw [diffs_ofFn, central, l]; congr! 3 with I
    have : (a : M.Λ) + 2 • ∑ i ∈ I, μ i = (a.1 + ∑ i ∈ I, (2 • ν i).1).1 := by simp [n, Finset.smul_sum]
    simp only [this, SetLike.coe_mem, dite_true]
  have t := diff_three (p := pull c P.hilbert) {.full a} {.full (2 • ν 0)} {.full (2 • ν 1)} {.full (2 • ν 2)}
  simp only [d, ← h.third.eq, ← (h.fourth _).eq, ← h.top_weight, weight_eq, map_add, total_singleton, Sys.full_deg, pull_apply] at t
  rw [e, show diffs P.hilbert (.ofFn fun i => (2 • ν i).1) a = _ from t, h.eq.2, sub_eq_iff_eq_add.1 l]
  simp only [Fin.sum_univ_three, n, two_nsmul, AddSubmonoid.coe_add, map_add, AddMonoidHom.add_apply]; ring

theorem NefGradedModule.Good.difference_nonneg (p : P.Good) {n : ℕ} (a : M.nef) (μ : Fin n → M.nef) :
    0 ≤ ∑ I : Finset (Fin n), (-1) ^ (n - I.card) * P.hilbert (a + ∑ i ∈ I, μ i) := by
  have := short p
  simpa [Function.comp_def, diffs_ofFn] using (least_nonneg ..).trans_eq (least_bot (c := ⊤) p.regular (.ofFn fun i => .full ⟨μ i, trivial⟩) a)

end SteinbergRankThree.Bundles.Curves
