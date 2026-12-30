import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Torus
import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.ConjugationClosed
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Kronecker

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open Filter Topology Set Relations ComplexConjugate

theorem div_norm_mem_of_neat {A : Submonoid ℂ} {p : ℕ} (neat : HasNoRootOfUnityRatio A) (prime : p.Prime) (mem : ↑p ∈ A) : ∃ B : Submonoid ℂ, HasNoRootOfUnityRatio B ∧
    ∀ a, (∀ τ : ℂ ≃+* ℂ, τ a ∈ A) → IsIntegral ℤ a → ∀ m : ℕ, ‖a‖ ^ 2 = p ^ m → a / ‖a‖ ∈ B := by
  let W : Submonoid ℂ := ⟨⟨{a | (∀ τ : ℂ ≃+* ℂ, τ a ∈ A) ∧ IsIntegral ℤ a ∧ ∃ m : ℕ, ‖a‖ ^ 2 = p ^ m}, fun ⟨a, b, m, c⟩ ⟨d, e, n, f⟩ =>
    ⟨fun τ => by simpa using mul_mem (a τ) (d τ), b.mul e, m + n, by rw [norm_mul, mul_pow, c, f, pow_add]⟩⟩, by simp, isIntegral_one, 0, by simp⟩
  have ne {a} : a ∈ W → a ≠ 0 := by rintro ⟨-, -, m, e⟩ rfl; simp [eq_comm, prime.ne_zero] at e
  have key {z} {n : ℕ} (pos : 0 < n) (h : z ∈ W) (e : z ^ n = ‖z‖ ^ n) : z = ‖z‖ := by
    obtain ⟨all, int, m, norm⟩ := h
    have sq : z ^ 2 = (p ^ m : ℕ) := by
      rw [sq]; nth_rw 2 [← show conj z = z from neat n pos (all starRingAut) (all 1) (by simp only [← map_pow, e]; simp)]
      rw [Complex.mul_conj']; exact mod_cast norm
    obtain ⟨a, rfl⟩ := Rankin.exists_int int fun τ => neat 2 two_pos (all τ) (all 1) (by simp only [← map_pow, sq, map_natCast])
    obtain ⟨j, -, eq⟩ := (Nat.dvd_prime_pow prime (i := a.natAbs) (m := m)).1 (Int.dvd_natCast.1 ⟨a, by rw [← pow_two]; exact mod_cast sq.symm⟩)
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact neat 2 two_pos (all 1) (by simpa [eq] using pow_mem mem j) (by simp [← Complex.ofReal_pow]; simp)
  refine ⟨W.map (⟨⟨fun a => a / ‖a‖, by simp⟩, by simp [div_mul_div_comm]⟩ : ℂ →* ℂ), ?_, fun a x y m z => ⟨a, ⟨x, y, m, z⟩, rfl⟩⟩
  rintro n pos _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩ (e : (a / ‖a‖) ^ n = (b / ‖b‖) ^ n)
  have na := ne i
  have nb := ne j
  have ratio : a * conj b / ‖a * conj b‖ = a / ‖a‖ / (b / ‖b‖) := by
    rw [div_eq_mul_inv _ (b / _), Complex.inv_eq_conj (by simp [nb])]; simp [div_mul_div_comm]
  have := key pos (mul_mem i (show conj b ∈ W from ⟨fun τ => j.1 (τ * starRingAut), j.2.1.map (starRingEnd ℂ).toIntAlgHom, by simpa using j.2.2⟩))
    (eq_of_div_eq_one (by rw [← div_pow, ratio, div_pow, e]; simp [nb]))
  exact eq_of_div_eq_one (ratio.symm.trans ((div_eq_one_iff_eq (by simp [na, nb])).2 this))

theorem exists_roots {B : Submonoid ℂ} (neat : HasNoRootOfUnityRatio B) {s : Set ℂ} (fin : s.Finite) (h : ∀ a ∈ s, a ∈ B ∧ ‖a‖ = 1) {e : ℕ} (pos : 0 < e) :
    ∃ f : Filter ℕ, f.NeBot ∧ ∀ a ∈ s, Tendsto (fun n => (a ^ n) ^ e) f (𝓝 a) := by
  have := fin.fintype
  choose x eq using fun a : s => (AddCircle.homeomorphCircle one_ne_zero).surjective ⟨a, mem_sphere_zero_iff_norm.2 (h a a.2).2⟩
  replace eq (a) : circleCharacter (x a) = a := by rw [circleCharacter, ← AddCircle.homeomorphCircle_apply one_ne_zero, eq]
  have pow (n : ℕ) (y) : circleCharacter (n • y) = circleCharacter y ^ n := mod_cast wave_zsmul_eq_zpow n y
  have free {m : s → ℤ} (z : ∑ j, m j • e • x j = 0) : ∑ j, m j • x j = 0 := by
    have mem (m : s → ℕ) : circleCharacter (∑ j, m j • x j) ∈ B := circleCharacter_sum (fun j => m j • x j) ▸ prod_mem fun j _ => by rw [pow, eq]; exact pow_mem (h j j.2).1 _
    simp only [smul_comm (m _) e, ← Finset.smul_sum] at z
    rw [show ∑ j, m j • x j = ∑ j, (m j).toNat • x j - ∑ j, (-m j).toNat • x j by
      simp only [← Finset.sum_sub_distrib, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]] at z ⊢
    rw [smul_sub, sub_eq_zero] at z
    exact sub_eq_zero.2 (AddCircle.injective_toCircle one_ne_zero (Circle.ext (neat e pos (mem _) (mem _) (by simp only [← circleCharacter.eq_1, ← pow, z]))))
  have : x ∈ closure (range fun n : ℕ => n • e • x) := closure_range_zsmul_eq_nsmul (e • x) ▸ Metric.mem_closure_range_iff.2 fun ε small => by
    obtain ⟨G, near, big⟩ := ((kronecker Unit s).and ((tendsto_natCast_atTop_atTop.atTop_mul_const small).eventually_gt_atTop 1)).exists
    obtain ⟨Q, pos, zero⟩ := ((eventually_gt_atTop 0).and ((finite_Icc (-(G ^ 3) : s → ℤ) (G ^ 3)).eventually_all
      (p := fun m (Q : ℕ) => Q * ‖∑ j, m j • e • x j‖ < 1 → ∑ j, m j • e • x j = 0).2 fun m _ => by
        by_cases z : ∑ j, m j • e • x j = 0
        · simp [z]
        exact ((tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.2 z)).eventually_ge_atTop 1).mono fun _ a b => (a.not_gt b).elim)).exists
    obtain ⟨q, -, le⟩ := near (fun _ => e • x) x Q pos fun m a b => free (zero m ⟨fun j => (abs_le.1 (a j)).1, fun j => (abs_le.1 (a j)).2⟩ (b ()))
    exact ⟨q (), (dist_pi_lt_iff small).2 fun j => by simpa [dist_comm] using lt_of_mul_lt_mul_left ((le j).trans_lt big) G.cast_nonneg⟩
  refine ⟨(𝓝 x).comap fun n : ℕ => n • e • x, comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 this), fun a m => ?_⟩
  have c : Continuous fun y : s → UnitAddCircle => circleCharacter (y ⟨a, m⟩) := 
    (show Continuous circleCharacter from AddCircle.continuous_toCircle.subtype_val).comp (continuous_apply _)
  simpa only [Function.comp_def, Pi.smul_apply, pow, eq, pow_right_comm a e] using (c.tendsto x).comp (tendsto_comap (f := fun n : ℕ => n • e • x))

open scoped Matrix.Norms.L2Operator in
theorem tendsto_powers_of_roots {d e : ℕ} {A : Matrix.unitaryGroup (Fin d) ℂ} {f : Filter ℕ}
    (h : ∀ a ∈ A.1.charpoly.roots, Tendsto (fun n => (a ^ n) ^ e) f (𝓝 a)) : Tendsto (fun n => (A ^ n) ^ e) f (𝓝 A) := by
  have := tendsto_cfc_fun (a := A.1) (l := f) (F := fun n (a : ℂ) => (a ^ n) ^ e) (f := id) (Metric.tendstoUniformlyOn_iff.2 fun ε pos =>
    A.1.finite_spectrum.eventually_all.2 fun a m => by
      simpa [dist_comm] using Metric.tendsto_nhds.1 (h a ((Polynomial.mem_roots A.1.charpoly_monic.ne_zero).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 m))) ε pos)
    (.of_forall (by fun_prop))
  simp only [← pow_mul, cfc_pow_id (R := ℂ) A.1, cfc_id ℂ A.1] at this ⊢
  exact tendsto_subtype_rng.2 this

theorem preconnected_of_powers {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G} (compact : IsCompact (K : Set G))
    (h : ∀ e > 0, ↑K ⊆ closure ((· ^ (e : ℕ)) '' (K : Set G))) : IsPreconnected (K : Set G) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 compact
  suffices ∀ W : Set K, IsClopen W → 1 ∈ W → W = univ from isPreconnected_iff_preconnectedSpace.2 <| preconnectedSpace_iff_clopen.2 fun (W : Set K) c =>
    (em' (1 ∈ W)).imp (fun n => compl_univ_iff.1 (this _ c.compl n)) (this W c)
  intro W c m
  obtain ⟨N, sub⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one c m
  have dense : DenseRange fun g : K => g ^ N.1.1.index := Subtype.dense_iff.2 <| (h _ (Nat.pos_of_ne_zero (N.1.1.index_ne_zero_of_finite))).trans <|
    closure_mono (image_subset_iff.2 fun g m => ⟨_, ⟨⟨g, m⟩, rfl⟩, rfl⟩)
  exact eq_univ_of_forall fun g => dense.induction_on g c.1 fun g => sub (N.1.1.pow_index_mem g)

end GaussianFoundations.SlidingFunctions.Packets
