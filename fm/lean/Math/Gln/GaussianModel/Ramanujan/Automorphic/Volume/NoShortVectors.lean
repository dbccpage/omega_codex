import Gln.GaussianModel.Ramanujan.Automorphic.Volume.Torus

set_option backward.isDefEq.respectTransparency false
namespace RamanujanBound.Cusp.Volume
open NumberField GaussianFoundations.Ideles Matrix Automorphic.Tate
open scoped Classical Topology
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {r s : ℝ}

theorem mul_mem_cube {x y : Adele E} (p : x ∈ cube E r) (q : y ∈ cube E s) : x * y ∈ cube E (r * s) := by
  simpa using mul_mem_small (N := 1) (r := r) (by simpa) q

theorem norm_arch_sum {x : Fin n → Adele E} (p : ∀ i, ‖arch (x i)‖ ≤ r) : ‖arch (∑ i, x i)‖ ≤ n * r := by
  simpa using norm_sum_le_of_le .univ fun i _ => p i

theorem dot_mem_cube {x y : Fin n → Adele E} (p : ∀ i, x i ∈ cube E r) (q : ∀ i, y i ∈ cube E s) : x ⬝ᵥ y ∈ cube E (n * (r * s)) :=
  ⟨norm_arch_sum fun i => (mul_mem_cube (p i) (q i)).1, sum_mem fun i _ => mul_mem (p i).2 (q i).2⟩

theorem norm_arch_nat (k : ℕ) (x : Adele E) : ‖arch (k * x : Adele E)‖ = k * ‖arch x‖ := by
  rw [← nsmul_eq_mul, map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul]

variable (n E)

theorem dirichlet (p : 0 < r) : ∃ K : ℕ, 0 < K ∧ ∀ y : Fin n → Adele E, ∃ k ≤ K, 0 < k ∧ ∃ x, ∀ i, (k : Adele E) * y i - rat x i ∈ cube E r := by
  obtain ⟨R, -, h⟩ := exists_domain_subset E
  obtain ⟨T, -, c⟩ := (isCompact_cube (K := E) (r := R)).elim_nhds_subcover (fun z => (· - z) ⁻¹' cube E (r / 2)) fun z _ =>
    (continuous_sub_right z).tendsto' z 0 (sub_self z) (cube_mem_nhds (half_pos p))
  have (z : Adele E) : ∃ (a : E) (t : T), z + algebraMap E _ a - t ∈ cube E (r / 2) := by
    obtain ⟨a, m, -⟩ := existsUnique_add_mem_domain z
    exact ⟨a, by simpa using c (h m)⟩
  choose a t m using this
  refine ⟨Fintype.card (Fin n → T) + 1, by omega, fun y => ?_⟩
  obtain ⟨j, k, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (k : Fin (Fintype.card (Fin n → T) + 1)) i => t (k.1 * y i)) (by simp)
  wlog l : j < k generalizing j k
  · exact this k j ne.symm e.symm (by omega)
  refine ⟨k - j, by omega, by omega, fun i => a (j.1 * y i) - a (k.1 * y i), fun i => ?_⟩
  convert sub_mem_cube (m (k.1 * y i)) (m (j.1 * y i)) using 1
  · simp
  · rw [congrFun e i, Nat.cast_sub l.le, rat_apply, map_sub]; ring

variable {n E} in
structure Round (c : GA n E) : Prop where
  small (i j) : c i j ∈ cube E 1
  fin (x) : (∀ i, ‖arch (rat x i)‖ ≤ (2 * (n + 1) : ℝ)⁻¹) → (∀ j, (rat x ᵥ* c.1) j ∈ integral E) → x = 0
  inf (x) : (∀ i, rat x i ∈ integral E) → (∀ j, ‖arch ((rat x ᵥ* c.1) j)‖ ≤ 2⁻¹) → x = 0

theorem bounded_inverse : ∃ K : ℕ, ∀ c : GA n E, Round c → ∀ i j, ∃ k ≤ K, 0 < k ∧ k * c⁻¹ i j ∈ cube E (K * K) := by
  let r : ℝ := (2 * (n + 1))⁻¹
  have p : 0 < r := by positivity
  obtain ⟨K, pK, d⟩ := dirichlet n E p
  refine ⟨K, fun c h i j => ?_⟩
  have key (s : Adele E) : ∃ k ≤ K, 0 < k ∧ ∃ x : Fin n → E, (∀ j, k * (s * c⁻¹ i j) - rat x j ∈ cube E r) ∧
      ∀ j, k * (s * (1 : Matrix _ _ (Adele E)) i j) - (rat x ᵥ* c.1) j ∈ cube E (n * r) := by
    obtain ⟨k, l, o, x, m⟩ := d fun j => s * c⁻¹ i j
    refine ⟨k, l, o, x, m, fun j => ?_⟩
    rw [← c.inv_mul]
    simpa only [dotProduct, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, mul_one, vecMul, mul_apply] using
      dot_mem_cube m (h.small · j)
  generalize c⁻¹ = b at key
  have : ‖arch (b i j)‖ ≤ K := by
    obtain ⟨k, l, o, x, m, m'⟩ := key (withArch (algebraMap ℝ _ (r / K)) 0)
    have e (z : Adele E) : ‖arch ((k : Adele E) * (withArch (algebraMap ℝ _ (r / K)) 0 * z))‖ = k * (r / K * ‖arch z‖) := by
      rw [norm_arch_nat, map_mul, arch_withArch, ← Algebra.smul_def, norm_smul_of_nonneg (by positivity)]
    obtain rfl := h.inf x (fun j v => by simpa using (m j).2 v) fun j => by
      have o : ‖arch ((1 : Matrix _ _ (Adele E)) i j)‖ ≤ 1 := by
        rw [one_apply]; split_ifs <;> simp [norm_le_iff_normAtPlace, -norm_one]
      have := (m' j).1
      rw [map_sub, norm_sub_rev] at this
      grw [norm_le_norm_add_const_of_dist_le ((dist_eq_norm ..).trans_le this), e, o, l]
      exact le_of_eq (by simp only [r]; field)
    have := (m j).1
    rw [map_zero, Pi.zero_apply, sub_zero, e] at this
    grw [← (Nat.one_le_cast (α := ℝ)).2 o] at this
    field_simp at this
    exact this
  obtain ⟨k, l, o, x, m, m'⟩ := key (withArch 0 1)
  obtain rfl := h.fin x (fun j => by simpa [r] using (m j).1) fun j => by
    refine sub_sub_cancel _ ((rat x ᵥ* c.1) j) ▸ sub_mem (mul_mem (natCast_mem _ k) fun v => ?_) (m' j).2
    rw [one_apply]; split_ifs <;> simp
  exact ⟨k, l, o, by grw [norm_arch_nat, this, l], fun v => by simpa using (m j).2 v⟩

theorem exists_round : ∃ C : Set (GA n E), IsCompact C ∧ ∀ c, Round c → c ∈ C := by
  obtain ⟨K, h⟩ := bounded_inverse n E
  have := (((Set.finite_Iic K).image fun k : ℕ => algebraMap E (Adele E) k⁻¹).isCompact.mul (isCompact_cube (r := K * K))).matrix
    (m := Fin n) (n := Fin n)
  refine ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage
    ((isCompact_cube (r := 1)).matrix.prod (this.image MulOpposite.continuous_op)), fun c o => ⟨o.small, c⁻¹.1, fun i j => ?_, rfl⟩⟩
  obtain ⟨k, l, p, m⟩ := h c o i j
  refine ⟨_, ⟨k, l, rfl⟩, _, m, ?_⟩
  beta_reduce
  rw [← mul_assoc, ← map_natCast (algebraMap E (Adele E)), ← map_mul, inv_mul_cancel₀ (mod_cast p.ne'), map_one, one_mul]

end RamanujanBound.Cusp.Volume
