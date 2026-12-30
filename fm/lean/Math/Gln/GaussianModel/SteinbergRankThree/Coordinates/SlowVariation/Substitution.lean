import Gln.GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.IntegralSubstitution
import Gln.GaussianModel.SteinbergRankThree.Labels.Jets.CauchyBounds

noncomputable section

namespace SteinbergRankThree.Coordinates
open Half MvPolynomial Filter Topology
open scoped NNReal

variable [Datum] {P J : Type} [Leaf P] {𝕜 𝕜₀ : Coef} {Z Z' : P → Hs} {y : P}

theorem isFn_coef₃ {f : P → Pol Cl} (h : Graded 𝕜 y 0 0 f) (hZ : IsFn 𝕜 Z) (m k) : IsFn 𝕜 fun x => coef₃ (Z x).vec m k (f x) := by
  simp only [coef₃, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, newton, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  refine .sum fun i _ => .mul (.prod fun j _ => .mul (.prod fun _ _ => Hs.isFn_form hZ _) (.prod fun _ _ => Hs.isFn_form_inv hZ _)) ?_
  simpa [coeff_zero_shifted] using ((h.shifted (v := fun x j => dot (Z x).vec (node m (i j))) fun j => Hs.isFn_form hZ _).2 0).1

theorem isFn_jetsAt {ζ : P → Fin 3 → Cl} (hZ : IsFn 𝕜₀ Z) (hζ : IsFn 𝕜₀ ζ) (m a α k) : IsFn 𝕜₀ fun x => jetsAt (Z x).vec (ζ x) m a α k :=
  let ⟨y⟩ := (denseRange_coord (P := P)).nonempty
  (((graded_binom₃ (y := y) hZ m k).shifted (isFn_site hZ hζ a)).2 α).1

theorem eventually_hasBoundedDistortion (hZ : IsFn 𝕜 Z) (ρ : ℕ) : ∀ᶠ B in atTop, ∀ x ∈ region P ρ, HasBoundedDistortion (Z x).vec B :=
  let ⟨ρ', h⟩ := exists_mapsTo_region hZ ρ
  let ⟨B, k⟩ := exists_hasBoundedDistortion_region ρ'
  (eventually_ge_atTop B).mono fun _ l x m => (k _ (h x m)).mono l

theorem eventually_norm_shift_le {ζ : P → Fin 3 → Cl} (hζ : IsFn 𝕜 ζ) (ρ : ℕ) : ∀ᶠ B in atTop, ∀ x ∈ region P ρ, ∀ j, ‖ζ x j‖ ≤ B :=
  let ⟨ρ', h⟩ := exists_mapsTo_region hζ ρ
  (eventually_ge_atTop ((ℓ ^ ρ' : ℝ≥0) : ℝ)).mono fun _ l x m j => le_trans (mem_region_line.1 (mem_region_pi.1 (h x m) j)) l

theorem exists_jetsAt_le {ζ : P → Fin 3 → Cl} (hZ : IsFn 𝕜₀ Z) (hζ : IsFn 𝕜₀ ζ) (ρ : ℕ) : ∃ C ≥ 0, ∀ x ∈ region P ρ, ∀ (m d : ℕ) (α),
    ∀ a ∈ matricesWithRowsInSubgroup m, ∀ k ∈ cube (d * ℓ ^ (3 * m)), ‖jetsAt (Z x).vec (ζ x) m a α k‖ ≤ Real.exp (C * (m + d)) := by
  obtain ⟨B, b, z, s⟩ := ((eventually_ge_atTop 1).and ((eventually_hasBoundedDistortion hZ ρ).and (eventually_norm_shift_le hζ ρ))).exists
  obtain ⟨c, p, h⟩ := exists_binom₃_le (zero_le_one.trans b)
  exact ⟨c, p, fun x r m d α a l k n => (norm_jetsAt_le b (s x r) l α k).trans (h _ (z x r) m d k n).1⟩

theorem eventually_norm_sub_le {f : P → Cl} (h : IsFn 𝕜 f) (ρ : ℕ) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ r in 𝓝 (0 : ℝ≥0), ∀ y ∈ region P ρ, ∀ x ∈ disc y r, ‖f x - f y‖ ≤ δ := by
  lift δ to ℝ≥0 using p.le
  obtain ⟨n, b⟩ := h.exists_bound
  have t (c : ℝ≥0) : Tendsto (· * c) (𝓝 0) (𝓝 0) := (continuous_mul_const c).tendsto' _ _ (zero_mul c)
  filter_upwards [(t (ℓ ^ (ρ + 1))).eventually_le_const one_pos, (t (ℓ ^ (ρ + 1) * ℓ ^ (n * (ρ + 1)))).eventually_le_const (u := δ) p] with r a s y m
  obtain ⟨𝕜', k, l⟩ := ((Coef.eventually_mem (f y)).and (eventually_ge_atTop 𝕜)).exists
  have z : ZeroJet 𝕜' y 1 (f · - f y) := .of_eq_zero ((h.mono l).sub (isFn_const k)) (sub_self _)
  have e := ell_pos
  have o : (ℓ ^ (ρ + 1) : ℝ≥0)⁻¹ * height y < 1 := by
    grw [mem_region_iff_height.1 m, inv_mul_lt_one₀ (by positivity)]; exact pow_lt_pow_right₀ one_lt_ell ρ.lt_succ_self
  have c := (z.1.cauchy (B := ℓ ^ (n * (ρ + 1))) o).1 fun x d => by
    grw [sub_eq_add_neg, IsUltrametricDist.nnnorm_add_le_max, nnnorm_neg, b ρ y m, b ρ x (disc_subset_of_region m d), max_self]
  rw [show r = (ℓ ^ (ρ + 1) : ℝ≥0)⁻¹ * (r * ℓ ^ (ρ + 1)) by field_simp]
  refine (z.1.cauchy (B := δ) (by grw [a, mul_one, o])).2 fun α => ?_
  obtain d | d := eq_or_ne α.degree 0
  · simp [z.2 α (by simp [d])]
  · grw [mul_pow, ← mul_assoc, c, pow_le_of_le_one zero_le a d, mul_comm, mul_assoc, s]

theorem zeroJet_test (hZ : IsFn 𝕜 Z) (hZ' : IsFn 𝕜 Z') (q : Z y = Z' y) {m n d e : ℕ} (h : d + n * ℓ ^ (3 * m) ≤ e) {k} (c : k ∈ cube d)
    (L : P → Pol Cl →ₗ[Cl] Cl) (a : ∀ f, Graded 𝕜 y 0 0 f → IsFn 𝕜 fun x => L x (f x)) (z : ∀ x, ∀ f ∈ below Cl e, L x f = 0) :
    ZeroJet 𝕜 y n fun x => L x (subst (Z x).vec (Z' x).vec m (binom₃ (Z x).vec m k)) := by
  refine ((isMotion_subst hZ hZ' q m).plain (graded_binom₃ hZ m k)).test L fun α => ?_
  by_cases! l : ∃ j, e ≤ α j
  · exact ((graded_binom₃ hZ m k).zeroJet_subst hZ hZ' q (fun x => binom₃_mem_below fun j => Nat.cast_lt.2 (mem_cube.1 c j))
      (h.trans l.choose_spec)).mul_right (a _ ((graded_monomial α).mono (by simp)))
  · simp [z _ (monomial α 1) (mem_below.2 (by simpa [coeff_monomial]))]

theorem zeroJet_expand (hZ : IsFn 𝕜 Z) (hZ' : IsFn 𝕜 Z') (q : Z y = Z' y) {m n d e : ℕ} (h : d + n * ℓ ^ (3 * m) ≤ e) {k} (c : k ∈ cube d)
    (L : P → Pol Cl →ₗ[Cl] Cl) (a : ∀ f, Graded 𝕜 y 0 0 f → IsFn 𝕜 fun x => L x (f x)) : ZeroJet 𝕜 y n fun x =>
      ∑ l ∈ cube e, L x (binom₃ (Z' x).vec m l) * coef₃ (Z' x).vec m l (subst (Z x).vec (Z' x).vec m (binom₃ (Z x).vec m k)) -
        L x (subst (Z x).vec (Z' x).vec m (binom₃ (Z x).vec m k)) := by
  refine (zeroJet_test hZ hZ' q h c (fun x => L x ∘ₗ (truncateBinomials (Z' x).vec m e - 1)) (fun f g => ?_) fun x f b => ?_).congr fun x => ?_
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, truncateBinomials, LinearMap.sum_apply, LinearMap.smulRight_apply, Module.End.one_apply]
    exact a _ (.sub (.sum fun l _ => ((graded_binom₃ hZ' m _).smul (.of_isFn (isFn_coef₃ g hZ' m _))).mono (by simp)) g)
  · simp [(exists_hasBoundedDistortion (Z' x).indep).choose_spec.truncateBinomials_eq b]
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, truncateBinomials, LinearMap.sum_apply, LinearMap.smulRight_apply, Module.End.one_apply, map_sub,
      map_sum, map_smul, smul_eq_mul, sub_left_inj]
    refine Finset.sum_nbij (fun l j => l j) (fun l _ => mem_cube.2 fun j => by simpa using (l j).2)
      (fun _ _ _ _ h => funext fun j => Fin.ext (congrFun h j)) (fun l h => ⟨fun j => ⟨l j, by simpa using mem_cube.1 h j⟩, by simp⟩)
      fun _ _ => mul_comm ..

theorem nonempty_substitution {ζ ζ' : J → P → Fin 3 → Cl} {r : ℝ≥0} {B c : ℝ} {m : ℕ} (b : 1 ≤ B) (hZ : IsFn 𝕜 Z) (hZ' : IsFn 𝕜 Z')
    (hζ : ∀ j, IsFn 𝕜 (ζ j)) (hζ' : ∀ j, IsFn 𝕜 (ζ' j)) (q : Z y = Z' y) (q' : ∀ j, ζ j y = ζ' j y)
    (hc : ∀ z : Fin 3 → Cl, HasBoundedDistortion z B → ∀ d : ℕ, ∀ k ∈ cube (d * ℓ ^ (3 * m)), size z m (fun _ => B) (binom₃ z m k) ≤ Real.exp (c * (m + d)) ∧
      ∀ f, ‖coef₃ z m k f‖ ≤ Real.exp (c * (m + d)) * size z m 1 f)
    (h : ∀ x ∈ disc y r, HasBoundedDistortion (Z x).vec B ∧ HasBoundedDistortion (Z' x).vec B ∧ Close B (Z x).vec (Z' x).vec ∧ Close B (Z' x).vec (Z x).vec ∧
      (∀ j i, ‖ζ' j x i‖ ≤ B) ∧ ∀ j i, ‖ζ' j x i - ζ j x i‖ ≤ 1) : Nonempty (Substitution 𝕜 y r (2 * c) m Z Z' ζ ζ') := by
  have S := isMotion_subst hZ hZ' q m
  have T (j a) := S.recentre (isFn_site hZ (hζ j) a) (isFn_site hZ' (hζ' j) a) (by rw [q, q'])
  have p : 0 ≤ B := by positivity
  have o {z f} : size (F := Cl) z m 1 f ≤ size z m (fun _ => B) f := size_mono zero_le_one fun _ => b
  refine ⟨{
    map x := .of fun l k => coef₃ (Z' x).vec m l (subst (Z x).vec (Z' x).vec m (binom₃ (Z x).vec m k))
    inv n x := .of fun k l => coef₃ (Z x).vec m k (approxInvSubst (Z x).vec (Z' x).vec m n (binom₃ (Z' x).vec m l))
    change j a x := .of fun α β =>
      (recentre (site (Z x).vec a + ζ j x) (site (Z' x).vec a + ζ' j x) (subst (Z x).vec (Z' x).vec m) (monomial β 1)).coeff α
    isFn_map l k := ?_, map_self := ?_, map_le d x u l s k t := ?_, map_zero n d k s l t := ?_, isFn_inv n k l := ?_
    inv_le n d x u k s l t := ?_, inv_map {n d e} l k' k s := ?_, isFn_change j a α β := ?_, change_self j a := ?_
    change_le j α β a l x u := ?_, change_zero j a {n α β} l := ?_, comm j a {n d e} l {α s} u k t := ?_ }⟩ <;> try simp only [Matrix.of_apply]
  · exact isFn_coef₃ (S.plain (graded_binom₃ hZ m k)) hZ' m l
  · ext l k; simp [q, (exists_hasBoundedDistortion (Z' y).indep).choose_spec.coef₃_binom₃, Matrix.one_apply]
  · obtain ⟨z, z', v, -⟩ := h x u
    grw [(hc _ z' d l s).2, v.size_le p, o, (hc _ z d k t).1, ← Real.exp_add, two_mul, add_mul]
  · obtain ⟨j, t⟩ := not_forall.1 (mem_cube.not.1 t)
    exact zeroJet_test hZ hZ' q le_rfl s (fun x => coef₃ (Z' x).vec m l) (fun f g => isFn_coef₃ g hZ' m l) fun x f b =>
      (exists_hasBoundedDistortion (Z' x).indep).choose_spec.coef₃_eq_zero b (Nat.cast_le.2 (not_lt.1 t))
  · exact isFn_coef₃ ((graded_binom₃ hZ' m l).approxInvSubst hZ hZ' q m n) hZ m k
  · obtain ⟨z, z', v, v', -⟩ := h x u
    grw [(hc _ z d k s).2, v.size_approxInvSubst_le v' p, o, (hc _ z' d l t).1, ← Real.exp_add, two_mul, add_mul]
  · have e := zeroJet_expand hZ hZ' q l s (fun x => coef₃ (Z x).vec m k' ∘ₗ approxInvSubst (Z x).vec (Z' x).vec m n) fun f g =>
      isFn_coef₃ (g.approxInvSubst hZ hZ' q m n) hZ m k'
    have g := ((isMotion_subst hZ' hZ q.symm m).comp S).pow (graded_binom₃ hZ m k) n
    refine (e.sub (g.test (fun x => coef₃ (Z x).vec m k') fun α =>
      ((g.2 α).mono (by simp)).mul_right (isFn_coef₃ (y := y) ((graded_monomial α).mono (by simp)) hZ m k'))).congr fun x => ?_
    simp only [LinearMap.comp_apply, approxInvSubst_subst, substRoundTripError, map_sub, (exists_hasBoundedDistortion (Z x).indep).choose_spec.coef₃_binom₃, Matrix.one_apply]
    ring
  · exact (((T j a).plain (graded_monomial β)).2 α).1
  · ext α β; simp only [Matrix.of_apply, (T j a).2, coeff_monomial, Matrix.one_apply, eq_comm]
  · obtain ⟨-, -, v, -, s, t⟩ := h x u
    grw [norm_coeff_le_gauss_one, v m a l _ _ (s j) (t j)]
    exact (gauss_le_iff zero_le_one).2 fun α => by rw [coeff_monomial]; split_ifs <;> simp
  · exact (T j a).zeroJet l
  · have e := zeroJet_expand hZ hZ' q l t (fun x => lcoeff _ α ∘ₗ (shifted (site (Z' x).vec a + ζ' j x)).toLinearMap) fun f g =>
      ((g.shifted (isFn_site hZ' (hζ' j) a)).2 α).1
    have g := (graded_binom₃ (y := y) hZ m k).shifted (isFn_site hZ (hζ j) a)
    let L (x) := lcoeff _ α ∘ₗ (recentre (site (Z x).vec a + ζ j x) (site (Z' x).vec a + ζ' j x) (subst (Z x).vec (Z' x).vec m)).toLinearMap
    refine (e.add (g.test (fun x => L x - ∑ β ∈ s, L x (monomial β 1) • lcoeff _ β) fun β => ?_)).congr fun x => ?_
    · by_cases i : β ∈ s
      · simp [coeff_monomial, i]
      · simpa [coeff_monomial, i, L] using ((T j a).zeroJet (not_lt.1 (mt (u β) i))).mul_left (g.2 β).1
    · simp [L, recentre_shifted, jetsAt]

theorem exists_substitution [Finite J] {ζ : J → P → Fin 3 → Cl} (hZ : IsFn 𝕜₀ Z) (hζ : ∀ j, IsFn 𝕜₀ (ζ j)) (ρ : ℕ) :
    ∃ r > (0 : ℝ≥0), r * ℓ ^ ρ < 1 ∧ ∃ C ≥ (0 : ℝ), ∀ y ∈ region P ρ, ∀ 𝕜 ≥ 𝕜₀, 𝕜.Has y → ∀ m,
      Nonempty (Substitution 𝕜 y r C m Z (fun _ => Z y) ζ fun j _ => ζ j y) ∧
      Nonempty (Substitution 𝕜 y r C m (fun _ => Z y) Z (fun j _ => ζ j y) ζ) := by
  obtain ⟨B, b, z, s⟩ := ((eventually_ge_atTop 1).and ((eventually_hasBoundedDistortion hZ ρ).and
    (eventually_all.2 fun j => eventually_norm_shift_le (hζ j) ρ))).exists
  obtain ⟨c, p, h⟩ := exists_binom₃_le (zero_le_one.trans b)
  obtain ⟨δ, d, k⟩ := exists_close b
  have e := ell_pos
  obtain ⟨r, pos, l, u, v⟩ := ((eventually_le_nhds (by positivity : 0 < (ℓ ^ (ρ + 1) : ℝ≥0)⁻¹)).and
    ((eventually_all.2 fun i => eventually_norm_sub_le ((Hs.isFn_vec i).comp hZ) ρ d).and
      (eventually_all.2 fun j => eventually_all.2 fun i => eventually_norm_sub_le ((isFn_apply i).comp (hζ j)) ρ one_pos))).exists_gt
  refine ⟨r, pos, ?_, 2 * c, by positivity, fun y n 𝕜 a t m => ?_⟩
  · grw [l, inv_mul_lt_one₀ (by positivity)]; exact pow_lt_pow_right₀ one_lt_ell ρ.lt_succ_self
  replace hZ := hZ.mono a
  replace hζ := fun j => (hζ j).mono a
  have f : IsFn 𝕜 fun _ : P => Z y := isFn_point (hZ.has t)
  have g (j) : IsFn 𝕜 fun _ : P => ζ j y := isFn_point ((hζ j).has t)
  have i {x} (o : x ∈ disc y r) : x ∈ region P ρ := disc_subset_of_region n fun i => (o i).trans l
  have k₁ {x} (o : x ∈ disc y r) := k (Z x).vec _ (z y n) (u · y n x o)
  have k₂ {x} (o : x ∈ disc y r) := k (Z y).vec _ (z x (i o)) fun i => (norm_sub_rev ..).trans_le (u i y n x o)
  exact ⟨nonempty_substitution b hZ f hζ g rfl (fun _ => rfl) (h · · m) fun x o =>
      ⟨z x (i o), z y n, k₁ o, k₂ o, (s · y n), fun j i => (norm_sub_rev ..).trans_le (v j i y n x o)⟩,
    nonempty_substitution b f hZ g hζ rfl (fun _ => rfl) (h · · m) fun x o => ⟨z y n, z x (i o), k₂ o, k₁ o, (s · x (i o)), (v · · y n x o)⟩⟩

end SteinbergRankThree.Coordinates
