import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.Families
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.Parameters

namespace RamanujanBound.Formal

theorem Chart.isIntegral_pow {k R ι : Type*} [Field k] [CommRing R] [Algebra k R] {g g' : ι → R} {b : R} {m : ℕ} (pos : 0 < m)
    (h : IsIntegral (Algebra.adjoin k (.range g)) b) (e : ∀ i, g i ^ m = g' i) : IsIntegral (Algebra.adjoin k (.range g')) b := by
  obtain rfl : (g · ^ m) = g' := funext e
  let A := Algebra.adjoin k (.range (g · ^ m))
  have l : Algebra.adjoin k (.range g) ≤ (integralClosure A R).restrictScalars k := Algebra.adjoin_le <| Set.range_subset_iff.2 fun i =>
    IsIntegral.of_pow pos (isIntegral_algebraMap (x := (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : A)))
  exact isIntegral_trans (A := integralClosure A R) b (h.map_of_comp_eq (Subalgebra.inclusion l).toRingHom (.id R) rfl)

theorem Chart.onCone_pow {k Z : Type} [Field k] (n m : ℕ) (b : Z → k) : onCone n b ^ m = onCone (m * n) (b · ^ m) :=
  funext fun z => by simp [onCone, mul_comm]

namespace Space

open TopologicalSpace Filter IsLocalRing

variable {k : Type} [Field k] {p : ℕ} (𝔛 : Space k p) {U V : Opens 𝔛.Z} {e : ℕ} {x : Fin (𝔛.r + 1) → ∀ U, 𝔛.O U}

structure IsFiniteMap (e : ℕ) (x : Fin (𝔛.r + 1) → ∀ U, 𝔛.O U) : Prop where
  pos : 0 < e
  family (i : Fin (𝔛.r + 1)) : 𝔛.IsFamily e (x i)
  integral : ∀ n > 0, ∀ b, 𝔛.Regular n b → IsIntegral (Algebra.adjoin k (.range fun i => onCone e fun z => 𝔛.value z (x i))) (onCone n b)

variable {𝔛} in
theorem IsFiniteMap.pow (h : 𝔛.IsFiniteMap e x) {m : ℕ} (pos : 0 < m) : 𝔛.IsFiniteMap (m * e) fun i => x i ^ m :=
  ⟨Nat.mul_pos pos h.pos, fun i => (h.family i).pow m, fun n hn b r =>
    Chart.isIntegral_pow pos (h.integral n hn b r) fun i => by simp only [Chart.onCone_pow, map_pow]⟩

variable {𝔛} in
theorem IsFiniteMap.exists_finset (h : 𝔛.IsFiniteMap e x) {n : ℕ} (pos : 0 < n) {b : 𝔛.Z → k} (r : 𝔛.Regular n b) (z : 𝔛.Z) :
    ∃ T : Finset k, ∀ y t, (∀ i, 𝔛.value y (x i) * t ^ e = 𝔛.value z (x i)) → b y * t ^ n ∈ T := by
  classical
  obtain ⟨P, m, E⟩ := h.integral n pos b r
  let ψ (y) (t : k) := (Polynomial.aeval (R := k) t).comp (Pi.evalAlgHom k (fun _ : 𝔛.Z => Polynomial k) y)
  let A := Algebra.adjoin k (.range fun i => onCone e fun z => 𝔛.value z (x i))
  refine ⟨(P.map ((ψ z 1).comp A.val).toRingHom).roots.toFinset, fun y t H => ?_⟩
  have : (ψ z 1).comp A.val = (ψ y t).comp A.val := AlgHom.adjoin_ext (by rintro _ ⟨i, rfl⟩; simp [ψ, onCone, H])
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (m.map _).ne_zero, this, Polynomial.IsRoot, Polynomial.eval_map,
    show b y * t ^ n = ψ y t (onCone n b) by simp [ψ, onCone]]
  exact (P.hom_eval₂ _ (ψ y t).toRingHom _).symm.trans ((congrArg _ E).trans (map_zero _))

variable [IsAlgClosed k]

variable {𝔛} in
theorem IsFiniteMap.covers (h : 𝔛.IsFiniteMap e x) (z : 𝔛.Z) : ∃ i, 𝔛.value z (x i) ≠ 0 := by
  by_contra! no
  obtain ⟨n, pos, b, r, V, -, -, v, E⟩ := 𝔛.ample (Opens.mem_top z)
  obtain ⟨T, m⟩ := h.exists_finset pos r z
  obtain ⟨a, out⟩ := Infinite.exists_notMem_finset T
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq (a / b z) pos
  exact out (by simpa only [e, mul_div_cancel₀ _ ((E z).1 v)] using m z t (by simp [no]))

variable [hp : Fact p.Prime] [CharP k p]

theorem exists_finiteMap : ∃ e x, 𝔛.IsFiniteMap e x := by
  obtain ⟨e, pos, f, r, h⟩ := 𝔛.finite
  obtain ⟨j, H⟩ := (eventually_all.2 fun i => 𝔛.eventually_family (r i)).exists
  choose x hx E using H
  refine ⟨_, x, Nat.mul_pos (pow_pos hp.out.pos j) pos, hx, fun n hn b r => ?_⟩
  exact Chart.isIntegral_pow (pow_pos hp.out.pos j) (h n hn b r) fun i => by simp only [Chart.onCone_pow, E]

variable {𝔛} in
theorem IsFiniteMap.isParameters (h : 𝔛.IsFiniteMap e x) (c : 𝔛.IsChart U) {z : 𝔛.Z} (u : z ∈ U) {i : Fin (𝔛.r + 1)}
    (n : 𝔛.value z (x i) ≠ 0) : IsParameters (Sum.elim (𝔛.tAt z) fun j : Fin 𝔛.r =>
      𝔛.series u (x (i.succAbove j) U) * (𝔛.series u (x i U))⁻¹ - .C (𝔛.value z (x (i.succAbove j)) / 𝔛.value z (x i))) := by
  classical
  refine ⟨by simp [𝔛.d_eq, add_comm], ?_⟩
  have ev (j y) (u : y ∈ U) := (h.family j).ev c u
  rw [Set.Sum.elim_range, Ideal.span_union]
  refine le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (sup_le (𝔛.idealAt_le z)
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Chart.mem_maximalIdeal.2 (by simp [ev, div_eq_mul_inv]))))) ?_
  suffices ∀ J, 𝔛.idealAt z ≤ J → (∀ j, 𝔛.series u (x j U - (𝔛.value z (x j) / 𝔛.value z (x i)) • x i U) ∈ J) → maximalIdeal _ ≤ J.radical by
    refine this _ le_sup_left (i.succAboveCases (by simp [n]) fun j => Ideal.mem_sup_right ?_)
    refine Ideal.mem_of_dvd _ ⟨𝔛.series u (x i U), ?_⟩ (Ideal.subset_span (Set.mem_range_self j))
    rw [sub_mul, mul_assoc, MvPowerSeries.inv_mul_cancel _ (by simpa [ev]), map_sub, map_smul, mul_one, MvPowerSeries.smul_eq_C_mul]
  refine fun J le hJ φ hφ => Chart.mem_of_forall_pow (maximalIdeal_le_jacobson _) fun N => ?_
  obtain ⟨d, b, pos, hb, c', v, l⟩ := 𝔛.exists_support (U := U ⊓ 𝔛.support (x i)) ⟨u, (h.family i).mem_support.2 n⟩
  obtain ⟨g, hg⟩ := (𝔛.isTaylor c' v).dense φ (N + 1)
  refine Submodule.mem_sup.2 ⟨𝔛.series₀ v g, ?_, _, neg_mem (Ideal.pow_le_pow_right N.le_succ hg), by ring⟩
  have g₀ : 𝔛.ev v g = 0 := by simpa using Chart.mem_maximalIdeal.1 (add_mem (Ideal.pow_le_self N.succ_ne_zero hg) hφ)
  obtain ⟨m, hm, a, ha, E⟩ := ((eventually_gt_atTop 0).and (𝔛.eventually_extend hb c' g.2)).exists
  obtain ⟨A, hA⟩ := h.exists_finset (Nat.mul_pos hm pos) (IsFamily.regular (b := a) (by simpa using ha)) z
  obtain ⟨B, hB⟩ := h.exists_finset pos hb.regular z
  let T := (Finset.image₂ (· / · ^ m) A B).erase 0
  rw [← Ideal.unit_mul_mem_iff_mem (y := 𝔛.series₀ v (∏ t ∈ T, (g - algebraMap k _ t))), ← map_mul, ← Ideal.mem_comap, Ideal.comap_radical]
  swap
  · rw [map_prod]
    exact IsUnit.prod_iff.2 fun t m => MvPowerSeries.isUnit_iff_constantCoeff.2 (by simpa [g₀, ← MvPowerSeries.c_eq_algebraMap] using Finset.ne_of_mem_erase m)
  refine 𝔛.mem_radical c' (Ideal.map_le_iff_le_comap.1 ((𝔛.map_ideal₀ c' v).trans_le le)) fun y w H => ?_
  have ny := (h.family i).mem_support.1 (l w).2
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (𝔛.value z (x i) / 𝔛.value y (x i)) h.pos
  have t₀ : t ≠ 0 := ne_zero_pow h.pos.ne' (ht ▸ div_ne_zero n ny)
  have fibre (j) : 𝔛.value y (x j) * t ^ e = 𝔛.value z (x j) := by
    obtain ⟨f, s, -, hs, e⟩ := 𝔛.exists_eq_mul_unit c' (𝔛.res_mem (l.trans inf_le_left)
      (sub_mem ((h.family j).mem c) (Submodule.smul_mem _ (𝔛.value z (x j) / 𝔛.value z (x i)) ((h.family i).mem c))))
    have f₀ : 𝔛.ev w f = 0 := H ((J.mul_unit_mem_iff_mem (hs.map (𝔛.series v))).1 (by rw [series₀_apply, ← map_mul, ← e, series_res]; exact hJ j))
    have : 𝔛.value y (x j) = 𝔛.value z (x j) / 𝔛.value z (x i) * 𝔛.value y (x i) := by simpa [f₀, ev, sub_eq_zero] using congrArg (𝔛.ev w) e
    rw [this, ht]; field_simp
  have : 𝔛.value y b ^ m * 𝔛.ev w g = 𝔛.value y a := by simpa [sub_eq_zero, ha.ev c', hb.ev c'] using 𝔛.ev_eq_zero c' w E
  rw [← ev₀_apply, map_mul, map_prod, mul_eq_zero]
  refine or_iff_not_imp_right.2 fun ne => Finset.prod_eq_zero (i := 𝔛.ev w g) (Finset.mem_erase.2 ⟨ne, ?_⟩) (by simp)
  have nb := hb.mem_support.1 w
  exact Finset.mem_image₂.2 ⟨_, hA y t fibre, _, hB y t fibre, by rw [← this, mul_pow, pow_mul']; field_simp⟩

theorem mem_of_t_mul (c : 𝔛.IsChart U) {j : Fin 𝔛.c} {n : ℤ} {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n)
    (h : 𝔛.t U j * f ∈ Ideal.span (𝔛.t U '' Set.Iio j)) : f ∈ Ideal.span (𝔛.t U '' Set.Iio j) := by
  refine 𝔛.mem_of_series c (𝔛.isHomogeneous_span c _) m fun z u => ?_
  obtain ⟨e, x, hx⟩ := 𝔛.exists_finiteMap
  obtain ⟨w, P⟩ : ∃ w : Fin 𝔛.r → _, IsParameters (Sum.elim (𝔛.tAt z) w) := ⟨_, hx.isParameters c u (hx.covers z).choose_spec⟩
  have P : IsParameters (Sum.elim (𝔛.series u ∘ 𝔛.t U) w) := ⟨P.card, by
    simp only [← P.radical, Set.Sum.elim_range, Ideal.span_union]
    rw [Set.range_comp, ← Ideal.map_span, ← ideal, 𝔛.map_ideal_series c u, idealAt]⟩
  have := P.mem_of_mul (s := .inl '' Set.Iio j) (j := .inl j) (f := 𝔛.series u f) (by simp)
  have h := Ideal.mem_map_of_mem (𝔛.series u) h
  simp only [Ideal.map_span, Set.image_image, map_mul] at this h ⊢
  exact this h

end Space

end RamanujanBound.Formal
