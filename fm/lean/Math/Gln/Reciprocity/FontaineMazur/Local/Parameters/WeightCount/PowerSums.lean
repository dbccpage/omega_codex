import Mathlib

noncomputable section

open Filter Polynomial
open scoped ComplexConjugate Classical

namespace FontaineMazurTheory.Local.Parameters.Count

variable {ω a β : ℂ} {E E' : Multiset ℂ} {f : ℕ}

theorem exists_coeff (ne : ω ≠ 0) : ∃ c : (ℕ → ℂ) →ₗ[ℂ] ℂ, (∀ u v, (∀ j > 0, u j = v j) → c u = c v) ∧
    ∀ β, c (β ^ ·) = if ω = β then 1 else 0 := by
  have ind : LinearIndependent ℂ fun (β : ℂ) (j : ℕ) => β ^ j :=
    (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ (powersHom ℂ).injective
  obtain ⟨g, inv⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 ind)
  refine ⟨(ω⁻¹ • Finsupp.lapply ω ∘ₗ g) ∘ₗ LinearMap.funLeft ℂ ℂ Nat.succ,
    fun u v e => congrArg (ω⁻¹ * g · ω) (funext fun j => e _ j.succ_pos), fun β => ?_⟩
  have : g (fun j => β ^ (j + 1)) = .single β β := by
    simpa [pow_succ', Pi.smul_def] using DFunLike.congr_fun inv (.single β β)
  change ω⁻¹ * g (fun j => β ^ (j + 1)) ω = _
  rw [this, Finsupp.single_apply]
  grind

def coeff (ne : ω ≠ 0) : (ℕ → ℂ) →ₗ[ℂ] ℂ := (exists_coeff ne).choose

theorem coeff_congr (ne : ω ≠ 0) {u v : ℕ → ℂ} (h : ∀ j > 0, u j = v j) : coeff ne u = coeff ne v := (exists_coeff ne).choose_spec.1 u v h

def powers (E : Multiset ℂ) (j : ℕ) : ℂ := (E.map (· ^ j)).sum

theorem coeff_powers (ne : ω ≠ 0) (E : Multiset ℂ) : coeff ne (powers E) = E.count ω := by
  induction E using Multiset.induction with
  | empty => simpa using show coeff ne (powers 0) = 0 from map_zero _
  | cons β E ih =>
    rw [show powers (β ::ₘ E) = powers E + (β ^ ·) by ext; simp [powers, add_comm], map_add, ih, coeff, (exists_coeff ne).choose_spec.2]
    simp [Multiset.count_cons]

theorem coeff_mul_powers (ne : ω ≠ 0) (ha : a ≠ 0) (E : Multiset ℂ) : coeff ne (fun j => a ^ j * powers E j) = E.count (ω / a) := by
  rw [← Multiset.count_map_eq_count' (a * ·) _ (mul_right_injective₀ ha), mul_div_cancel₀ _ ha, ← coeff_powers ne]
  exact coeff_congr ne fun j _ => by simp [powers, mul_pow, Multiset.sum_map_mul_left]

abbrev flip (β : ℂ) : ℂ := (conj β)⁻¹

theorem flip_unit (h : ‖ω‖ = 1) : flip ω = ω := by rw [flip, ← Complex.inv_eq_conj h, inv_inv]

theorem flip_mul (a β : ℂ) : flip (a * β) = flip a * flip β := by rw [flip, map_mul, mul_inv]

theorem count_flip (h : E.map flip = E) (β : ℂ) : E.count (flip β) = E.count β := by
  rw [← Multiset.count_map_eq_count' flip E (Function.Involutive.injective fun _ => by simp [flip]) β, h]

theorem powers_roots (pos : 0 < f) (E : Multiset ℂ) (j : ℕ) :
    powers (E.bind (nthRoots f)) j = if f ∣ j then f * powers E (j / f) else 0 := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ f := ⟨_, Complex.isPrimitiveRoot_exp f pos.ne'⟩
  have each (β : ℂ) : ((nthRoots f β).map (· ^ j)).sum = if f ∣ j then f * β ^ (j / f) else 0 := by
    obtain ⟨γ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq β pos
    rw [hζ.nthRoots_eq rfl, Multiset.map_map]
    change ∑ k ∈ Finset.range f, (ζ ^ k * γ) ^ j = _
    simp only [mul_pow, pow_right_comm ζ _ j, ← Finset.sum_mul]
    split_ifs with h
    · rw [(hζ.pow_eq_one_iff_dvd j).2 h, ← pow_mul, Nat.mul_div_cancel' h]; simp
    · rw [geom_sum_eq (mt (hζ.dvd_of_pow_eq_one j) h), pow_right_comm, hζ.pow_eq_one]; simp
  simp only [powers, Multiset.map_bind, Multiset.sum_bind, each]
  split_ifs <;> simp [Multiset.sum_map_mul_left]

theorem card_roots (pos : 0 < f) (E : Multiset ℂ) : (E.bind (nthRoots f)).card = f * E.card := by
  have zero (E : Multiset ℂ) : powers E 0 = E.card := by simp [powers]
  have := powers_roots pos E 0
  rw [if_pos (dvd_zero f), Nat.zero_div, zero, zero] at this
  exact_mod_cast this

theorem flip_roots (pos : 0 < f) (h : E.map flip = E) : (E.bind (nthRoots f)).map flip = E.bind (nthRoots f) := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ f := ⟨_, Complex.isPrimitiveRoot_exp f pos.ne'⟩
  conv_rhs => rw [← h, Multiset.bind_map]
  refine (Multiset.map_bind ..).trans (Multiset.bind_congr fun β _ => ?_)
  obtain ⟨γ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq β pos
  rw [hζ.nthRoots_eq rfl, hζ.nthRoots_eq (α := flip γ) (by simp [flip]), Multiset.map_map]
  exact Multiset.map_congr rfl fun k _ => by rw [Function.comp_apply, flip_mul, flip_unit (by simp [hζ.norm'_eq_one pos.ne'])]

variable {ι : Type} [Fintype ι] {c : ι → ℝ} {R R' : ι → Multiset ℂ} {q : ℝ}

variable (c R) in
def mass (β : ℂ) : ℝ := ∑ x, c x * (R x).count β

theorem coeff_mul_sum (ne : ω ≠ 0) (ha : a ≠ 0) : coeff ne (fun j => a ^ j * ∑ x, c x * powers (R x) j) = mass c R (ω / a) := by
  rw [coeff_congr ne (v := ∑ x, (c x : ℂ) • fun j => a ^ j * powers (R x) j) fun j _ => by simp [Finset.mul_sum, mul_left_comm]]
  simp only [map_sum, map_smul, coeff_mul_powers ne ha]
  simp [mass]

theorem sum_eq_of_le (nonneg : ∀ x, 0 ≤ c x) (hq : 1 < q) (card : ∀ x, (R x).card = (R' x).card)
    (symm : ∀ x, (R x).map flip = R x) (symm' : ∀ x, (R' x).map flip = R' x) (int : ∀ x, ∀ β ∈ R x, ∃ k : ℤ, ‖β‖ = q ^ k)
    (le : ∀ (i : ℕ) (ω : ℂ), ‖ω‖ = 1 →
      mass c R (ω * q ^ i) - mass c R (ω / q ^ (i + 2)) ≤ mass c R' (ω * q ^ i) - mass c R' (ω / q ^ (i + 2))) (j : ℕ) :
    ∑ x, c x * powers (R x) j = ∑ x, c x * powers (R' x) j := by
  have q0 := one_pos.trans hq
  obtain ⟨s, hs⟩ := Finite.exists_le fun x => (R x).toFinset ∪ (R' x).toFinset
  have out {β} (h : ∀ x, β ∉ R x) : mass c R β ≤ mass c R' β :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by simp [h x]) (nonneg x)
  have turn {R : ι → Multiset ℂ} (h : ∀ x, (R x).map flip = R x) {ω : ℂ} (one : ‖ω‖ = 1) (i : ℕ) :
      mass c R (ω / q ^ i) = mass c R (ω * q ^ i) := Finset.sum_congr rfl fun x _ => by
    rw [← count_flip (h x) (ω * _), flip_mul, flip_unit one]; simp [flip, div_eq_mul_inv]
  have up {ω : ℂ} (one : ‖ω‖ = 1) (i : ℕ) : mass c R (ω * q ^ i) ≤ mass c R' (ω * q ^ i) := by
    obtain ⟨n, far⟩ := eventually_atTop.1 ((eventually_all_finset s).2 fun β _ =>
      (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ne_atTop ‖β‖)
    refine Nat.strong_decreasing_induction (P := fun i => mass c R (ω * q ^ i) ≤ mass c R' (ω * q ^ i))
      ⟨n, fun i h => out fun x m => far i h.le _ (hs x (Finset.mem_union_left _ (Multiset.mem_toFinset.2 m))) ?_⟩ (fun i ih => ?_) i
    · simp [one, abs_of_pos q0]
    · linarith [le i ω one, ih (i + 2) (by omega), turn symm one (i + 2), turn symm' one (i + 2)]
  have all β : mass c R β ≤ mass c R' β := by
    by_cases! h : ∀ x, β ∉ R x
    · exact out h
    obtain ⟨k, e⟩ := int _ β h.choose_spec
    obtain ⟨ω, one, rfl⟩ : ∃ ω : ℂ, ‖ω‖ = 1 ∧ β = ω * q ^ k :=
      ⟨β / q ^ k, by simpa [e, abs_of_pos q0] using (zpow_pos q0 k).ne', (div_mul_cancel₀ _ (zpow_ne_zero _ (mod_cast q0.ne'))).symm⟩
    obtain ⟨i, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using up one i
    · simpa [← div_eq_mul_inv, turn symm one, turn symm' one] using up one i
  have sum {R : ι → Multiset ℂ} (sub : ∀ x, (R x).toFinset ⊆ s) j : ∑ x, c x * powers (R x) j = ∑ β ∈ s, mass c R β * β ^ j := by
    simp only [mass, Complex.ofReal_sum, Finset.sum_mul]
    refine .trans (Finset.sum_congr rfl fun x _ => ?_) Finset.sum_comm
    rw [powers, Finset.sum_multiset_map_count, Finset.sum_subset (sub x) (by simp +contextual), Finset.mul_sum]
    simp [mul_assoc]
  have a := sum fun x => Finset.union_subset_left (hs x)
  have b := sum fun x => Finset.union_subset_right (hs x)
  have total : ∑ β ∈ s, mass c R β = ∑ β ∈ s, mass c R' β := Complex.ofReal_injective <| by
    simpa using (a 0).symm.trans (.trans (by simp [powers, card]) (b 0))
  rw [a, b]
  exact Finset.sum_congr rfl fun β m => by rw [(Finset.sum_eq_sum_iff_of_le fun β _ => all β).1 total β m]

end FontaineMazurTheory.Local.Parameters.Count
