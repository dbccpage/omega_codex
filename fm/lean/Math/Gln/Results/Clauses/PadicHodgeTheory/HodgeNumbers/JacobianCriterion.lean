import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Steps

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace MainClauses.ArithmeticGeometry.Hodge

namespace Homog

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ}

theorem scale {F : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (form : F.IsHomogeneous m) (y : Fin (n + 1) → Ω) (t : Ω) :
    aeval (fun l => y l * t) F = aeval y F * t ^ m :=
  ReciprocityAllWeights.EtaleCohomologyOfVarieties.HomogeneousCoordinates.eval₂_scale form (algebraMap k Ω) y t

theorem exists_form (i : Fin (n + 1)) (G : MvPolynomial (Fin (n + 1)) k) {N : ℕ} (hN : G.totalDegree ≤ N) :
    ∃ H q : MvPolynomial (Fin (n + 1)) k, H.IsHomogeneous N ∧ H = G + (X i - 1) * q := by
  have h : (X i - 1 : MvPolynomial (Fin (n + 1)) k) ∣
      (∑ j ∈ Finset.range (G.totalDegree + 1), X i ^ (N - j) * homogeneousComponent j G) -
        ∑ j ∈ Finset.range (G.totalDegree + 1), homogeneousComponent j G := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    rw [← sub_one_mul]
    exact (sub_one_dvd_pow_sub_one _ _).mul_right _
  rw [sum_homogeneousComponent] at h
  obtain ⟨q, hq⟩ := h
  refine ⟨_, q, IsHomogeneous.sum _ _ _ fun j hj => ?_, eq_add_of_sub_eq' hq⟩
  have hj' : N - j + j = N := by
    have := Finset.mem_range.mp hj
    omega
  have := (isHomogeneous_X_pow (R := k) i (N - j)).mul (homogeneousComponent_isHomogeneous j G)
  rwa [hj'] at this

theorem form_eq_zero (i : Fin (n + 1)) {F q : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (form : F.IsHomogeneous m)
    (h : F = (X i - 1) * q) : F = 0 := by
  let K := FractionRing (MvPolynomial (Fin (n + 1)) k)
  let ι : MvPolynomial (Fin (n + 1)) k →ₐ[k] K := IsScalarTower.toAlgHom k _ K
  have inj : Function.Injective ι := IsFractionRing.injective (MvPolynomial (Fin (n + 1)) k) K
  have ne : ι (X i) ≠ 0 := fun e => X_ne_zero (R := k) i (inj (e.trans (map_zero ι).symm))
  have h1 := scale form (fun l => ι (X l)) (ι (X i))⁻¹
  have h2 : aeval (fun l => ι (X l) * (ι (X i))⁻¹) F = 0 := by
    rw [h, map_mul, map_sub, aeval_X, map_one, mul_inv_cancel₀ ne, sub_self, zero_mul]
  rw [h2, ← comp_aeval_apply, aeval_X_left_apply] at h1
  have h3 := (mul_eq_zero.mp h1.symm).resolve_right (pow_ne_zero _ (inv_ne_zero ne))
  exact inj (h3.trans (map_zero ι).symm)

theorem grad_mul (y : Fin (n + 1) → Ω) (p q : MvPolynomial (Fin (n + 1)) k) :
    polynomialGradientAt y (p * q) = aeval y q • polynomialGradientAt y p + aeval y p • polynomialGradientAt y q := by
  funext j
  simp only [polynomialGradientAt, pderiv_mul, map_add, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem grad_add (y : Fin (n + 1) → Ω) (p q : MvPolynomial (Fin (n + 1)) k) :
    polynomialGradientAt y (p + q) = polynomialGradientAt y p + polynomialGradientAt y q := by
  funext j
  simp only [polynomialGradientAt, map_add, Pi.add_apply]

theorem grad_scale {F : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (form : F.IsHomogeneous m) (y : Fin (n + 1) → Ω) (t : Ω) :
    polynomialGradientAt (fun l => y l * t) F = t ^ (m - 1) • polynomialGradientAt y F := by
  funext j
  simp only [polynomialGradientAt, Pi.smul_apply, smul_eq_mul]
  rw [scale form.pderiv, mul_comm]

theorem euler {F : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (form : F.IsHomogeneous m) (y : Fin (n + 1) → Ω) :
    ∑ j, y j * polynomialGradientAt y F j = m • aeval y F := by
  have := congrArg (aeval y) form.sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_nsmul, polynomialGradientAt] using this

theorem euler_chart (i : Fin (n + 1)) (y : Fin (n + 1) → Ω) :
    ∑ j, y j * polynomialGradientAt y (X i - 1 : MvPolynomial (Fin (n + 1)) k) j = y i := by
  have h : polynomialGradientAt y (X i - 1 : MvPolynomial (Fin (n + 1)) k) = polynomialGradientAt y (X i : MvPolynomial (Fin (n + 1)) k) := by
    funext j
    simp only [polynomialGradientAt, map_sub, Derivation.map_one_eq_zero, sub_zero]
  rw [h, euler (isHomogeneous_X k i), one_smul, aeval_X]

theorem clear (i : Fin (n + 1)) {c : ℕ} (f : Fin c → MvPolynomial (Fin (n + 1)) k) (hf : ∀ j, ∃ m, (f j).IsHomogeneous m)
    {g w : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (hg : g.IsHomogeneous m)
    (h : w * g ∈ Ideal.span (insert (X i - 1) (Set.range f))) :
    ∃ (w' q : MvPolynomial (Fin (n + 1)) k) (N : ℕ), w'.IsHomogeneous N ∧ w' = w + (X i - 1) * q ∧ w' * g ∈ Ideal.span (Set.range f) := by
  choose e he using hf
  obtain ⟨a, z, hz, eq⟩ := Ideal.mem_span_insert.mp h
  obtain ⟨b, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
  obtain ⟨N, hw, hb⟩ : ∃ N, w.totalDegree + m ≤ N ∧ ∀ j, (b j).totalDegree + e j ≤ N :=
    ⟨w.totalDegree + m + ∑ j, ((b j).totalDegree + e j), Nat.le_add_right _ _, fun j =>
      (Finset.single_le_sum (f := fun j => (b j).totalDegree + e j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _)⟩
  obtain ⟨w', q, hw', eqw⟩ := exists_form i w (N := N - m) (by omega)
  have hb' (j : Fin c) := exists_form i (b j) (N := N - e j) (by have := hb j; omega)
  choose b' r hb' eqb using hb'
  refine ⟨w', q, _, hw', eqw, Ideal.mem_span_range_iff_exists_fun.mpr ⟨b', ?_⟩⟩
  have form : (w' * g - ∑ j, b' j * f j).IsHomogeneous N := by
    refine IsHomogeneous.sub ?_ (IsHomogeneous.sum _ _ _ fun j _ => ?_)
    · have := hw'.mul hg
      rwa [show N - m + m = N by omega] at this
    · have := (hb' j).mul (he j)
      rwa [show N - e j + e j = N by have := hb j; omega] at this
  refine (sub_eq_zero.mp (form_eq_zero i (q := a + q * g - ∑ j, r j * f j) form ?_)).symm
  have hs : ∑ j, b' j * f j = ∑ j, b j * f j + (X i - 1) * ∑ j, r j * f j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eqb j]
    ring
  rw [hs, eqw]
  linear_combination eq

end Homog

open Homog in
theorem s_homogeneous : St_homogeneous := by
  intro conormal k A Ω _ _ _ _ _ n d u ψ i x S surj smooth ui xi hx hS hsat
  obtain ⟨rank, gen⟩ := conormal k A Ω (n + 1) d u ψ surj smooth
  obtain ⟨y, hy⟩ : ∃ y : Fin (n + 1) → Ω, y = fun l => ψ (u l) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = x i := ⟨_, rfl⟩
  rw [← ht] at xi hx
  have ex : x = fun l => y l * t := by
    funext l
    rw [hy]
    exact (hx l).symm
  have val (F : MvPolynomial (Fin (n + 1)) k) (hF : aeval u F = 0) : aeval y F = 0 := by
    rw [hy, ← comp_aeval_apply, hF, map_zero]
  have yi : y i = 1 := by
    rw [hy]
    exact (congrArg ψ ui).trans (map_one ψ)
  rw [← hy] at rank gen
  have chart : aeval u (X i - 1 : MvPolynomial (Fin (n + 1)) k) = 0 := by
    rw [map_sub, aeval_X, map_one, ui, sub_self]
  have mem (G : MvPolynomial (Fin (n + 1)) k) (hG : aeval u G = 0) :
      polynomialGradientAt y G ∈ Submodule.span Ω (polynomialGradientAt y '' S) ⊔ Submodule.span Ω {polynomialGradientAt y (X i - 1 : MvPolynomial (Fin (n + 1)) k)} := by
    obtain ⟨H, q, form, eq⟩ := exists_form i G le_rfl
    have hH : aeval u H = 0 := by rw [eq, map_add, map_mul, hG, chart, zero_mul, add_zero]
    obtain ⟨a, M, ha, hM⟩ := hsat H _ form hH
    have h1 : polynomialGradientAt y (C a * X i ^ M * H) = algebraMap k Ω a • polynomialGradientAt y H := by
      rw [grad_mul, val H hH, zero_smul, zero_add, map_mul, map_pow, aeval_C, aeval_X, yi, one_pow, mul_one]
    have h2 : polynomialGradientAt y H ∈ Submodule.span Ω (polynomialGradientAt y '' S) := by
      rw [← Submodule.smul_mem_iff _ ((_root_.map_ne_zero (algebraMap k Ω)).mpr ha), ← h1]
      exact Submodule.subset_span ⟨_, hM, rfl⟩
    have h3 : polynomialGradientAt y G = polynomialGradientAt y H - aeval y q • polynomialGradientAt y (X i - 1 : MvPolynomial (Fin (n + 1)) k) := by
      rw [eq, grad_add, grad_mul, val _ chart, zero_smul, add_zero, add_sub_cancel_right]
    rw [h3]
    exact sub_mem (Submodule.mem_sup_left h2)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have split : Submodule.span Ω (polynomialGradientAt y '' {F : MvPolynomial (Fin (n + 1)) k | aeval u F = 0}) =
      Submodule.span Ω (polynomialGradientAt y '' S) ⊔ Submodule.span Ω {polynomialGradientAt y (X i - 1 : MvPolynomial (Fin (n + 1)) k)} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (Submodule.span_mono (Set.image_mono fun F hF => (hS F hF).2))
      (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨_, chart, rfl⟩)))
    rintro _ ⟨G, hG, rfl⟩
    exact mem G hG
  have orth (v : Fin (n + 1) → Ω) (hv : v ∈ Submodule.span Ω (polynomialGradientAt y '' S)) : ∑ j, y j * v j = 0 := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨F, hF, rfl⟩ := hv
      obtain ⟨⟨m, form⟩, zero⟩ := hS F hF
      rw [euler form, val F zero, smul_zero]
    | zero => simp
    | add v w _ _ hv hw => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv, hw, add_zero]
    | smul a v _ hv => simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, hv, mul_zero]
  have out : polynomialGradientAt y (X i - 1 : MvPolynomial (Fin (n + 1)) k) ∉ Submodule.span Ω (polynomialGradientAt y '' S) := fun h => by
    have := orth _ h
    rw [euler_chart, yi] at this
    exact one_ne_zero this
  rw [split, Submodule.finrank_sup_span_singleton out] at rank
  obtain ⟨v, hv, span, indep⟩ := Submodule.exists_fun_fin_finrank_span_eq Ω (polynomialGradientAt y '' S)
  choose f hf hfv using hv
  have forms := fun j => (hS _ (hf j)).1
  refine ⟨_, ?_, f, hf, ?_, fun g hg => ?_⟩
  · omega
  · choose e he using forms
    have h := indep.units_smul fun j => Units.mk0 (t ^ (e j - 1)) (pow_ne_zero _ xi)
    convert h using 1
    funext j
    rw [ex, grad_scale (he j), hfv j]
    rfl
  · obtain ⟨⟨m, form⟩, zero⟩ := hS g hg
    obtain ⟨w, hw, rel⟩ := gen (insert (X i - 1) (Set.range f)) (by
      rintro F (rfl | ⟨j, rfl⟩)
      · exact chart
      · exact (hS _ (hf j)).2) (fun G hG => by
      have le : Submodule.span Ω (polynomialGradientAt y '' S) ⊔ Submodule.span Ω {polynomialGradientAt y (X i - 1 : MvPolynomial (Fin (n + 1)) k)} ≤
          Submodule.span Ω (polynomialGradientAt y '' insert (X i - 1) (Set.range f)) := by
        refine sup_le (span.symm.le.trans (Submodule.span_mono ?_))
          (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨_, Set.mem_insert _ _, rfl⟩))
        rintro _ ⟨j, rfl⟩
        exact ⟨f j, Set.mem_insert_of_mem _ ⟨j, rfl⟩, hfv j⟩
      exact le (mem G hG)) g zero
    obtain ⟨w', q, N, hw', eq, rel'⟩ := clear i f forms form rel
    refine ⟨w', ?_, rel'⟩
    rw [ex, scale hw']
    refine mul_ne_zero ?_ (pow_ne_zero _ xi)
    rwa [eq, map_add, map_mul, val _ chart, zero_mul, add_zero]

end MainClauses.ArithmeticGeometry.Hodge
