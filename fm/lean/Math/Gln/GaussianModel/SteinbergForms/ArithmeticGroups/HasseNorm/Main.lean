import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.LocalNorms
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdelesAwayFromPrimes
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling.HasseNormTheorem

noncomputable section
namespace SteinbergForms.Hasse
open NumberField IsDedekindDomain Filter Module TensorProduct
open GaussianFoundations.Ideles hiding ord
set_option linter.unusedSectionVars false

variable {F K : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K] {b : F}

theorem exists_norm [IsCyclic Gal(K/F)] (h : ∀ v, IsNormAt K v b) : ∃ x : K, Algebra.norm F x = b := by
  obtain rfl | z := eq_or_ne b 0
  · exact ⟨0, by simp⟩
  obtain ⟨L⟩ : Nonempty (GaussianFoundations.Artin.Level F K) := inferInstance
  have hasse := @SteinbergRankThree.Hasse.exists_norm F K _ _ _ _ _ _ _ L
  have l := L.one_lt_pow
  generalize L.r ^ 6 = N at hasse l
  have n : (N : F) ≠ 0 := Nat.cast_ne_zero.2 l.ne_bot
  have p (v : Place F) := norm_pos_iff.2 ((map_ne_zero (algebraMap F (v.adicCompletion F))).2 (div_ne_zero n z))
  obtain ⟨x, near⟩ := exists_norm_near (finite_over F l.ne_bot) (fun v _ => (h v).inv) p
  obtain ⟨u, d, e⟩ := SteinbergRankThree.Hasse.exists_denominator (N := N) (y := (Algebra.norm F x - b⁻¹) / (N / b)) fun v m => by
    rw [map_div₀, norm_div, map_sub, div_le_one (p v)]; exact (near v m).le
  obtain ⟨k, f⟩ := Nat.exists_eq_add_one.2 (finrank_pos (R := F) (M := K))
  obtain ⟨t, y, c, e⟩ : ∃ (t : 𝓞 F) (y : K), (N : 𝓞 F) ∣ t - 1 ∧ (t : F) = b * Algebra.norm F y := by
    refine ⟨(1 + N * (d + u)) * (1 + N * d) ^ k, x * algebraMap F K (1 + N * d), ?_, ?_⟩
    · rw [← Ideal.Quotient.eq_zero_iff_dvd]; simp [-map_natCast]
    · rw [map_mul, Algebra.norm_algebraMap, f]; simp [← e]; field_simp; ring
  have t0 := (GaussianFoundations.Artin.away_span c).ne_zero l
  obtain ⟨I, i⟩ := exists_relNorm (K := K) (t := t) (by simpa using t0) fun v => e ▸ ((h v).mul (.norm y)).dvd
  obtain ⟨w, f⟩ := hasse c (fun φ => (not_real φ).elim) i
  rw [← Algebra.norm_eq_prod_automorphisms, algebraMap.coe_inj] at f
  exact ⟨w * y⁻¹, by rw [map_mul, Algebra.norm_inv, f, e, mul_inv_cancel_right₀ (right_ne_zero_of_mul (e ▸ t0))]⟩

variable {S : Finset (Place F)}

theorem exists_away (a : mixedEmbedding.mixedSpace F) (c : ∀ v : Place F, v.adicCompletion F) (h : ∀ᶠ v in cofinite, ‖c v‖ ≤ 1) :
    ∃ z : Away S, Away.inf z = a ∧ ∀ v h, Away.fin v h z = c v :=
  ⟨Away.proj S (withArch a (0, ⟨c, h.mono fun _ => mem_integers.2⟩)), (Away.inf_proj _).trans (arch_withArch ..), fun _ h => (Away.fin_proj h _).trans (ev_withArch ..)⟩

theorem exists_arch_root (b : F) {n : ℕ} (h : 0 < n) : ∃ y, y ^ n = mixedEmbedding F b := by
  choose y e using fun w => IsAlgClosed.exists_pow_nat_eq ((mixedEmbedding F b).2 w) h
  exact ⟨(0, y), Prod.ext (funext fun w => (not_real (InfinitePlace.embedding_of_isReal w.2)).elim) (funext e)⟩

theorem isNorm_away : IsNorm K (Away S) b ↔ ∀ v ∉ S, IsNormAt K v b := by
  refine ⟨fun h v m => h.map ⟨Away.fin v m, Away.fin_algebraMap m⟩, fun h => ?_⟩
  obtain rfl | z := eq_or_ne b 0
  · simpa using IsNorm.norm (F := F) (R := Away S) (0 : K)
  let w := integralBasis K
  have sp : Submodule.span F (.range w) = ⊤ := Submodule.span_eq_top_of_span_eq_top ℚ F _ w.span_eq
  have (v : Place F) : ∃ c : _ → v.adicCompletion F, (v ∉ S → Algebra.norm (v.adicCompletion F) (∑ i, c i ⊗ₜ[F] w i) = algebraMap F _ b) ∧
      (Unramified K v ∧ ‖algebraMap F (v.adicCompletion F) b‖ = 1 → ∀ i, ‖c i‖ ≤ 1) := by
    by_cases u : Unramified K v ∧ ‖algebraMap F (v.adicCompletion F) b‖ = 1
    · exact (u.1.exists_integral u.2).imp fun _ k => ⟨fun _ => k.2, fun _ => k.1⟩
    by_cases m : v ∈ S
    · exact ⟨0, absurd m, (absurd · u)⟩
    obtain ⟨t, e⟩ := h v m
    obtain ⟨c, rfl⟩ := exists_eq_sum sp t
    exact ⟨c, fun _ => e, (absurd · u)⟩
  choose c e int using this
  let : Algebra F (mixedEmbedding.mixedSpace F) := (mixedEmbedding F).toAlgebra
  obtain ⟨t, f⟩ := IsNorm.of_pow (K := K) (b := b) (exists_arch_root b (finrank_pos (R := F) (M := K))).choose_spec
  obtain ⟨a, rfl⟩ := exists_eq_sum sp t
  obtain ⟨r, r0, u⟩ := exists_unramified F K
  choose y ya yc using fun i => exists_away (S := S) (a i) (c · i) <| by
    filter_upwards [(finite_over F r0).compl_mem_cofinite, eventually_norm_eq_one z] with v p q using int v ⟨u v p, q⟩ i
  refine ⟨∑ i, y i ⊗ₜ w i, Away.ext_fin ?_ fun v m => ?_⟩
  · refine (norm_map ⟨Away.inf, Away.inf_algebraMap⟩ _).symm.trans (.trans (.trans ?_ f) (Away.inf_algebraMap b).symm)
    simp [ya]
  · refine (norm_map ⟨Away.fin v m, Away.fin_algebraMap m⟩ _).symm.trans (.trans (.trans ?_ (e v m)) (Away.fin_algebraMap m b).symm)
    simp [yc]

end SteinbergForms.Hasse
