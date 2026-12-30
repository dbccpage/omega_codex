import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalNorms

namespace SteinbergRankThree.Hasse
open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem denseRange_places : DenseRange fun (a : K) (v : Place K) => algebraMap K (v.adicCompletion K) a := fun y => by
  classical
  refine mem_closure_iff_nhds.2 fun U h => ?_
  rw [nhds_pi, mem_pi'] at h
  obtain ⟨S, V, m, sub⟩ := h
  choose ε pos ball using fun v => Metric.mem_nhds_iff.1 (m v)
  obtain ⟨M, M0, hM⟩ := exists_nat_small S (ε := fun v => (‖y v‖ + 1)⁻¹) fun v => by positivity
  obtain ⟨N, N0, hN⟩ := exists_nat_small S pos
  obtain ⟨a, h⟩ := exists_int_congr (y := fun v => if v ∈ S then M * y v else 0) (fun v => by
    split_ifs with m
    · rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (hM v m).le (norm_nonneg _)).trans (inv_mul_le_one_of_le₀ (by simp) (by positivity))
    · simp) (mul_ne_zero M0 N0)
  refine ⟨_, sub fun v (m : v ∈ S) => ball v (mem_ball_iff_norm'.2 (lt_of_le_of_lt ?_ (hN v m))), (a : K) / M, rfl⟩
  have z : (M : v.adicCompletion K) ≠ 0 := by rw [← map_natCast (algebraMap K _), map_ne_zero]; simpa
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 z)
  simpa only [← norm_mul, mul_sub, map_div₀, map_natCast, mul_div_cancel₀ _ z, m, ite_true, Nat.cast_mul] using h v

theorem exists_denominator {y : K} (h : ∀ v : Place K, (N : 𝓞 K) ∈ v.asIdeal → ‖algebraMap K (v.adicCompletion K) y‖ ≤ 1) :
    ∃ a b : 𝓞 K, y * (1 + N * b) = a := by
  let I : Ideal (𝓞 K) := (1 : Submodule (𝓞 K) K).comap (LinearMap.toSpanSingleton _ _ y)
  have : I ⊔ .span {(N : 𝓞 K)} = ⊤ := by
    by_contra n
    obtain ⟨P, m, le⟩ := Ideal.exists_le_maximal _ n
    let v : Place K := ⟨P, m.isPrime, NeZero.ne P⟩
    obtain ⟨a, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer y (by
      rw [← v.valuedAdicCompletion_eq_valuation']
      exact (norm_le_zpow_iff (n := 0)).1 ((h v (le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))).trans_eq (zpow_zero _).symm))
    exact d.2 (le (Ideal.mem_sup_left (Submodule.mem_one.2 ⟨a, by simp [← e, Algebra.smul_def, mul_comm]⟩)))
  obtain ⟨s, m, _, k, e⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 this)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 k
  obtain ⟨a, f⟩ := Submodule.mem_one.1 m
  exact ⟨a, -b, by simp [f, eq_sub_of_add_eq e, Algebra.smul_def]; ring⟩

end

variable [Datum]

theorem exists_near {a : E} (a0 : a ≠ 0) {N : ℕ} (N0 : N ≠ 0) : ∃ (d : D) (t : 𝓞 E), a * divisionReducedNorm d = 1 + N * t := by
  choose x hx using fun v => reducedNorm_surjective_place v (algebraMap E _ a⁻¹)
  let f (v : Place E) (y : Fin 9 → ∀ v : Place E, v.adicCompletion E) := ‖(algebraMap E _ a * reducedNorm₂ (Alg.coords.symm (y · v)) - 1) / N‖
  obtain ⟨c, hc⟩ := (DenseRange.piMap fun _ : Fin 9 => denseRange_places (K := E)).exists_mem_open
    ((eventually_cofinite.1 (eventually_norm_nat (K := E) N0)).isOpen_biInter fun v _ =>
      isOpen_lt (f := f v) (by fun_prop) (continuous_const (y := 1)))
    ⟨fun i v => Alg.coords (x v) i, Set.mem_iInter₂.2 fun v _ => by
      simp only [Set.mem_ofPred, f, ContinuousLinearEquiv.symm_apply_apply, hx, ← map_mul, mul_inv_cancel₀ a0, map_one]; simp⟩
  let d := basisD.equivFun.symm c
  obtain ⟨u, b, e⟩ := exists_denominator (N := N) (y := (a * divisionReducedNorm d - 1) / N) fun v m => by
    have lt : f v _ < 1 := Set.mem_iInter₂.1 hc v (by simpa only [Set.mem_ofPred, map_natCast, RingOfIntegers.coe_eq_algebraMap] using ((norm_int_lt_iff v _).2 m).ne)
    have : Alg.of (v.adicCompletion E) d = Alg.coords.symm fun i => algebraMap E _ (c i) :=
      (ContinuousLinearEquiv.eq_symm_apply _).2 (funext fun i => by
        rw [Alg.coords_apply, Alg.repr_of, ← basisD.equivFun_apply, LinearEquiv.apply_symm_apply])
    rw [map_div₀, map_sub, map_mul, map_one, map_natCast, ← reducedNorm_of, this]
    exact lt.le
  refine ⟨d * algebraMap E D (1 + N * b), u * (1 + N * b) ^ 2 + b * (3 + 3 * N * b + (N * b) ^ 2), ?_⟩
  rw [map_mul, divisionReducedNorm_algebraMap]
  simp [← e, map_ofNat]; field_simp; ring

end SteinbergRankThree.Hasse
