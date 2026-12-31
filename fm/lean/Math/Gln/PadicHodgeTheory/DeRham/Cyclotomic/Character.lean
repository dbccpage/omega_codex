import Gln.PadicHodgeTheory.DeRham.Cyclotomic.AlgebraicIntegers

noncomputable section

namespace DeRhamLocal

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

namespace ChiAux

theorem val_toZModPow (x : ℤ_[p]) (n : ℕ) : (PadicInt.toZModPow n x).val = x.appr n := by
  have : PadicInt.toZModPow n x = (x.appr n : ZMod (p ^ n)) := rfl
  rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (PadicInt.appr_lt x n)]

theorem norm_le_iff_dvd (x : ℤ_[p]) (n : ℕ) : ‖x‖ ≤ 𝐪 ^ n ↔ (p : ℤ_[p]) ^ n ∣ x := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  simp

theorem q_pos : 0 < 𝐪 := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem norm_cyclotomicCharSubOne (g : PadicAbsoluteGaloisGroup₃ p) : ‖cyclotomicCharSubOne g‖ = ‖(chi p g : ℤ_[p]) - 1‖ := by
  rw [PadicInt.norm_def]; simp [cyclotomicCharSubOne]

theorem norm_cyclotomicCharSubOne_sub (g g' : PadicAbsoluteGaloisGroup₃ p) :
    ‖cyclotomicCharSubOne g - cyclotomicCharSubOne g'‖ = ‖(chi p g : ℤ_[p]) - (chi p g' : ℤ_[p])‖ := by
  rw [PadicInt.norm_def]; simp [cyclotomicCharSubOne]

theorem eps_pow_eq_iff (n a b : ℕ) :
    (eps p).1 n ^ a = (eps p).1 n ^ b ↔ (a : ZMod (p ^ n)) = (b : ZMod (p ^ n)) := by
  have hp : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hf : IsOfFinOrder ((eps p).1 n) := (eps_prim n).isOfFinOrder hp
  rw [ZMod.natCast_eq_natCast_iff, hf.pow_eq_pow_iff_modEq, ← (eps_prim n).eq_orderOf]

theorem exists_pow_dvd {u v : ℤ_[p]} {k : ℕ} (two : 2 ≤ k) (hu : IsUnit u) {a : ℤ_[p]} (ha : IsUnit a)
    (e : u = 1 + (p : ℤ_[p]) ^ k * a) (hv : (p : ℤ_[p]) ^ k ∣ v - 1) (i : ℕ) :
    ∃ n : ℕ, (p : ℤ_[p]) ^ (k + i) ∣ u ^ n - v := by
  have hp : p.Prime := Fact.out
  induction i with
  | zero => exact ⟨0, by simpa using dvd_sub_comm.1 hv⟩
  | succ i ih =>
    obtain ⟨n, c, hc⟩ := ih
    obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (u := (p : ℤ_[p]) ^ k) (v := (p : ℤ_[p])) hp
      (dvd_pow_self _ (by omega)) (by
        rw [← pow_succ', ← pow_succ, ← pow_mul]
        exact pow_dvd_pow _ (by nlinarith [hp.two_le])) a i
    obtain ⟨b, hb⟩ := ((hu.pow n).mul ha).exists_right_inv
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 (-c * b))
    set m := (-c * b).appr 1
    obtain ⟨j, hj⟩ : ∃ j, k + i = j + 1 := ⟨k + i - 1, by omega⟩
    rw [← e, ← pow_add, add_comm i k] at hy
    obtain ⟨w, hw⟩ : ∃ w, (1 + (p : ℤ_[p]) ^ (k + i) * (a + p * y)) ^ m =
        1 + m * ((p : ℤ_[p]) ^ (k + i) * (a + p * y)) + ((p : ℤ_[p]) ^ (k + i) * (a + p * y)) ^ 2 * w := by
      generalize (p : ℤ_[p]) ^ (k + i) * (a + p * y) = t
      generalize m = r
      induction r with
      | zero => exact ⟨0, by simp⟩
      | succ r ih =>
        obtain ⟨w, hw⟩ := ih
        exact ⟨w + r + t * w, by rw [pow_succ, hw]; push_cast; ring⟩
    refine ⟨n + p ^ i * m, u ^ n * (m * y - z * a + (p : ℤ_[p]) ^ j * (a + p * y) ^ 2 * w), ?_⟩
    have hm : (m : ℤ_[p]) = -c * b - p * z := by linear_combination -hz
    rw [pow_add u, pow_mul u, hy, hw, ← add_assoc k, hj]
    rw [hj] at hc
    linear_combination hc + (p : ℤ_[p]) ^ (j + 1) * u ^ n * a * hm - (p : ℤ_[p]) ^ (j + 1) * c * hb

theorem norm_pow_le (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    {x : PadicAlgCl p} (hx : x ∈ K) (lt : ‖x‖ < 1) : ‖x‖ ^ Module.finrank ℚ_[p] K ≤ 𝐪 := by
  have hi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hd : 0 < (minpoly ℚ_[p] x).natDegree := minpoly.natDegree_pos hi
  have hD : (minpoly ℚ_[p] x).natDegree ≤ Module.finrank ℚ_[p] K := by
    have := minpoly.natDegree_le (A := ℚ_[p]) (⟨x, hx⟩ : K)
    rwa [IntermediateField.minpoly_eq] at this
  have e : ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
    rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
      Real.rpow_inv_natCast_pow (norm_nonneg _) hd.ne']
  refine (pow_le_pow_of_le_one (norm_nonneg _) lt.le hD).trans ?_
  have h1 : ‖(minpoly ℚ_[p] x).coeff 0‖ < 1 := e ▸ pow_lt_one₀ (norm_nonneg _) lt hd.ne'
  rw [e]
  have := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one ((minpoly ℚ_[p] x).coeff 0) 0).1 (by simpa using h1)
  simpa using this

end ChiAux

open ChiAux

theorem smul_eps (g : PadicAbsoluteGaloisGroup₃ p) (n : ℕ) : g • (eps p).1 n = (eps p).1 n ^ (chi p g : ℤ_[p]).appr n := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have (i : ℕ) : HasEnoughRootsOfUnity (PadicAlgCl p) (p ^ i) :=
    ⟨⟨_, (eps_prim i).map_of_injective (f := (integralClosure ℤ_[p] (PadicAlgCl p)).val)
      Subtype.val_injective⟩, rootsOfUnity.isCyclic _ _⟩
  apply Subtype.ext
  rw [← val_toZModPow]
  exact cyclotomicCharacter.spec p (n := n) (MulSemiringAction.toRingAut _ (PadicAlgCl p) g)
    ((eps p).1 n : PadicAlgCl p) (congrArg Subtype.val (eps_prim n).pow_eq_one)
theorem smul_eps_eq_iff (g : PadicAbsoluteGaloisGroup₃ p) (n : ℕ) : g • (eps p).1 n = (eps p).1 n ↔ ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ n := by
  rw [norm_cyclotomicCharSubOne, norm_le_iff_dvd, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero, map_one, smul_eps]
  have := eps_pow_eq_iff (p := p) n ((chi p g : ℤ_[p]).appr n) 1
  rw [pow_one, Nat.cast_one] at this
  exact this
theorem mem_ker_chi {g : PadicAbsoluteGaloisGroup₃ p} : g ∈ (chi p).ker ↔ ∀ n, g • (eps p).1 n = (eps p).1 n := by
  simp_rw [smul_eps_eq_iff, norm_cyclotomicCharSubOne, MonoidHom.mem_ker]
  constructor
  · intro h n
    simp [h]
  · intro h
    have := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (q_pos (p := p)).le q_lt_one) h
    exact Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 this))
theorem continuous_cyclotomicCharSubOne : Continuous (cyclotomicCharSubOne : PadicAbsoluteGaloisGroup₃ p → ℚ_[p]) := by
  have h1 : Continuous (chi p) := cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)
  have h2 : Continuous fun g => (chi p g : ℤ_[p]) := Units.continuous_val.comp h1
  have h3 : Continuous fun x : ℤ_[p] => (x : ℚ_[p]) := continuous_subtype_val
  exact (h3.comp h2).sub continuous_const
theorem exists_exponent (y : Perfection (PadicAlgClIntegers₃ p) p) (h : y.1 0 = 1) :
    ∃ κ : ℤ_[p], ∀ n, y.1 n = (eps p).1 n ^ κ.appr n := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h1 (n : ℕ) : y.1 n ^ p ^ n = 1 := by
    induction n with
    | zero => simpa using h
    | succ n ih => rw [pow_succ', pow_mul, y.2 n, ih]
  choose a _ ha using fun n => (eps_prim (p := p) n).eq_pow_of_pow_eq_one (h1 n)
  have hi (i : ℕ) : (p : ℤ) ^ i ∣ (a (i + 1) : ℤ) - a i := by
    have : (eps p).1 i ^ a i = (eps p).1 i ^ a (i + 1) := by
      rw [ha, ← y.2 i, ← ha, ← (eps p).2 i, pow_right_comm]
    rw [eps_pow_eq_iff, ZMod.natCast_eq_natCast_iff] at this
    exact_mod_cast this.dvd
  refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun i => (a i : ℤ)) p hi),
    fun n => ?_⟩
  rw [← ha, eps_pow_eq_iff]
  have := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun i => (a i : ℤ)) p hi n
  rw [Int.cast_natCast] at this
  exact this.symm
theorem exists_norm_cyclotomicCharSubOne_eq_pow {U : Set (PadicAbsoluteGaloisGroup₃ p)} (h : U ∈ 𝓝 (1 : PadicAbsoluteGaloisGroup₃ p)) (k₀ : ℕ) :
    ∃ γ ∈ U, ∃ k, k₀ ≤ k ∧ ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k := by
  have hp : p.Prime := Fact.out
  obtain ⟨K, fin, hK⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1
    (inter_mem h (stabilizer_mem_nhds {(eps p).1 k₀}))
  by_contra! H
  have ker : ∀ g ∈ K.fixingSubgroup, g ∈ (chi p).ker := by
    intro g hg
    by_contra hne
    have ne : (chi p g : ℤ_[p]) - 1 ≠ 0 := fun e => hne (Units.ext (sub_eq_zero.1 e))
    have e : ‖cyclotomicCharSubOne g‖ = 𝐪 ^ ((chi p g : ℤ_[p]) - 1).valuation := by
      rw [norm_cyclotomicCharSubOne, PadicInt.norm_eq_zpow_neg_valuation ne]; simp
    refine H g (hK hg).1 _ ?_ e
    have := (smul_eps_eq_iff g k₀).1 ((hK hg).2 _ (Finset.mem_singleton_self _))
    rw [e] at this
    exact (pow_le_pow_iff_right_of_lt_one₀ q_pos q_lt_one).1 this
  set D := Module.finrank ℚ_[p] K
  have mem : (((eps p).1 (D + 1) : PadicAlgClIntegers₃ p) : PadicAlgCl p) ∈ K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    rintro ⟨g, hg⟩
    exact congrArg Subtype.val (mem_ker_chi.1 (ker g hg) (D + 1))
  have nm : ‖(((eps p).1 (D + 1) : PadicAlgClIntegers₃ p) : PadicAlgCl p) - 1‖ =
      𝐪 ^ (1 / (((p : ℝ) - 1) * (p : ℝ) ^ D)) := by
    rw [← norm_primitiveRoot_sub_one (eps_prim (D + 1)), ← PadicComplex.norm_extends]
    congr 1
    exact (map_sub (algebraMap (PadicAlgCl p) ℂ_[p]) _ _).trans (by rw [map_one]; rfl)
  have two : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hD : (D : ℝ) < (p : ℝ) ^ D := by exact_mod_cast Nat.lt_pow_self hp.one_lt
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have big : (D : ℝ) < ((p : ℝ) - 1) * (p : ℝ) ^ D := by nlinarith
  have pos : 0 < ((p : ℝ) - 1) * (p : ℝ) ^ D := hD0.trans_lt big
  have := norm_pow_le K (K.sub_mem mem K.one_mem)
    (nm ▸ Real.rpow_lt_one q_pos.le q_lt_one (one_div_pos.2 pos))
  rw [nm, ← Real.rpow_natCast, ← Real.rpow_mul q_pos.le] at this
  refine absurd this (not_le.2 ?_)
  conv_lhs => rw [← Real.rpow_one 𝐪]
  refine Real.rpow_lt_rpow_of_exponent_gt q_pos q_lt_one ?_
  rw [one_div_mul_eq_div, div_lt_one pos]
  exact big
theorem exists_near_of_chi {T : Type*} [PseudoMetricSpace T] {f : PadicAbsoluteGaloisGroup₃ p → T} (cont : Continuous f)
    (h : ∀ g g', chi p g = chi p g' → f g = f g') {η : ℝ} (pos : 0 < η) :
    ∃ δ > 0, ∀ g g', ‖cyclotomicCharSubOne g - cyclotomicCharSubOne g'‖ ≤ δ → dist (f g) (f g') ≤ η := by
  have cl : IsClosed {x : PadicAbsoluteGaloisGroup₃ p × PadicAbsoluteGaloisGroup₃ p | η ≤ dist (f x.1) (f x.2)} :=
    isClosed_le continuous_const ((cont.comp continuous_fst).dist (cont.comp continuous_snd))
  obtain ⟨δ, hδ, H⟩ := cl.isCompact.exists_forall_le' (f := fun x => ‖cyclotomicCharSubOne x.1 - cyclotomicCharSubOne x.2‖) (a := 0)
    ((continuous_cyclotomicCharSubOne.comp continuous_fst).sub (continuous_cyclotomicCharSubOne.comp continuous_snd)).norm.continuousOn
    (fun x hx => by
      rw [norm_cyclotomicCharSubOne_sub, norm_pos_iff, sub_ne_zero]
      intro e
      have : η ≤ dist (f x.1) (f x.2) := hx
      rw [h _ _ (Units.ext e), dist_self] at this
      exact absurd pos (not_lt.2 this))
  refine ⟨δ / 2, half_pos hδ, fun g g' le => ?_⟩
  by_contra! lt
  have : δ ≤ ‖cyclotomicCharSubOne g - cyclotomicCharSubOne g'‖ := H (g, g') lt.le
  linarith
theorem exists_pow_near {γ σ : PadicAbsoluteGaloisGroup₃ p} {k : ℕ} (two : 2 ≤ k) (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (hσ : ‖cyclotomicCharSubOne σ‖ ≤ 𝐪 ^ k)
    {η : ℝ} (pos : 0 < η) : ∃ n : ℕ, ‖cyclotomicCharSubOne (γ ^ n) - cyclotomicCharSubOne σ‖ ≤ η := by
  rw [norm_cyclotomicCharSubOne] at hγ hσ
  obtain ⟨a, ha⟩ := (norm_le_iff_dvd _ _).1 hγ.le
  have hu : IsUnit a := by
    rw [ha, norm_mul, norm_pow, PadicInt.norm_p] at hγ
    exact PadicInt.isUnit_iff.2 ((mul_eq_left₀ (pow_pos q_pos k).ne').1 hγ)
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one pos (q_lt_one (p := p))
  obtain ⟨n, hn⟩ := exists_pow_dvd two (chi p γ).isUnit hu (sub_eq_iff_eq_add'.1 ha)
    ((norm_le_iff_dvd _ _).1 hσ) i
  refine ⟨n, ?_⟩
  rw [norm_cyclotomicCharSubOne_sub, map_pow, Units.val_pow_eq_pow_val]
  exact ((norm_le_iff_dvd _ i).2 ((pow_dvd_pow _ (Nat.le_add_left i k)).trans hn)).trans hi.le

end DeRhamLocal
