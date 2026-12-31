import Gln.GaussianModel.RankTwo.Planes.Markings.GaussianTails

noncomputable section
namespace RankTwoForms.Planes.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Readings.Values Finset
open Maass.Legs.Patterns (tail)
variable {L : Lin} [World L] (R : SitedCharts L 2 ℕ) {ι κ α : Type} [Fintype ι] [Fintype κ] {T : ℕ}

def place : ι ↪ ℕ := (nonempty_embedding_nat ι).some

def std (c : ι → ℝ) : L.SubspaceFlag := R.q ((Finsupp.equivFunOnFinite.symm c).embDomain place)

section
variable (c d : ι → ℝ)
theorem pair_std : pair (std R c) (std R d) = ∑ i, c i * d i := by
  rw [std, std, R.pair_q, Finsupp.sum_embDomain, Finsupp.sum_fintype] <;> simp
theorem std_add : std R (c + d) = std R c + std R d := additive_of_pair (by simp [pair_std, mul_add, sum_add_distrib]) c d
theorem std_smul {t : ℝ} (p : 0 ≤ t) : std R (t • c) = t • std R c := (linear_of_pair (dotProductBilin ℝ ℝ) (pair_std R)).2 t p c
theorem rk_std {v} (p : 0 < v) (e : ∑ i, c i ^ 2 = v) (t) : rk (std R c t) = tail (t / √v) :=
  rk_of_law p (by rw [std, R.law_q, Finsupp.sum_embDomain, Finsupp.sum_fintype] <;> simp [e]) t
theorem on_std {S : Set ι} (h : ∀ i, c i ≠ 0 → i ∈ S) (t) : On (place.trans R.site '' S) (std R c t) :=
  On.mono (R.on_q _ t) (by simpa [Set.subset_def] using h)
end

def bit (z : ZMod (2 ^ T)) (l : Fin T) : Fin 2 := finTwoEquiv.symm (z.val.testBit l)

theorem two_pow_eq {m} (l : T ≤ m) : (2 : ZMod (2 ^ T)) ^ m = 0 := pow_eq_zero_of_le l (by exact_mod_cast ZMod.natCast_self (2 ^ T))

theorem bit_eq_iff (a b : ZMod (2 ^ T)) (m) : (∀ l : Fin T, l.1 < m → bit a l = bit b l) ↔ 2 ^ m ∣ b - a := by
  wlog l : m ≤ T generalizing m
  · simpa [two_pow_eq le_rfl, two_pow_eq (not_le.1 l).le, fun i : Fin T => i.2.trans (not_le.1 l)] using this T le_rfl
  trans a.val ≡ b.val [MOD 2 ^ m]
  · simp only [Nat.ModEq, Nat.eq_iff_testBit_eq, Nat.testBit_mod_two_pow, bit, Equiv.apply_eq_iff_eq, Fin.forall_iff]
    exact forall_congr' fun i => by by_cases h : i < m <;> simp [h, fun h : i < m => h.trans_le l]
  refine ⟨fun h => by simpa using map_dvd (Int.castRingHom (ZMod (2 ^ T))) h.dvd, fun h => ?_⟩
  have := map_dvd (ZMod.castHom (pow_dvd_pow 2 l) (ZMod (2 ^ m))) h
  rw [map_pow, map_ofNat, two_pow_eq le_rfl, zero_dvd_iff, map_sub, sub_eq_zero] at this
  exact (ZMod.natCast_eq_natCast_iff ..).1 (by simpa using this.symm)

variable {k k' : (ℕ → Fin 2) → κ → ZMod (2 ^ T)} {γ γ' : Gate ℕ (Fin 2)}

def Shows (γ : Gate ℕ (Fin 2)) (k : (ℕ → Fin 2) → κ → ZMod (2 ^ T)) : Prop := ∀ x (i : κ × Fin T), γ.1 x (place i) = bit (k x i.1) i.2

theorem exists_shows (s : Samples k) : ∃ γ, Shows γ k := by
  have b : Function.Bijective fun (z : κ → ZMod (2 ^ T)) (i : κ × Fin T) => bit (z i.1) i.2 :=
    (Nat.bijective_iff_injective_and_card _).2 ⟨fun z w e => funext fun r => by
      simpa [two_pow_eq le_rfl, sub_eq_zero] using (bit_eq_iff (w r) (z r) T).1 fun l _ => congrFun e.symm (r, l), by simp [Nat.card_fun, ← pow_mul']⟩
  obtain ⟨γ, h⟩ := Samples.exists_gate_comp_eq_of_samples (π := fun x (i : κ × Fin T) => x (place i)) (.of_reads (.of_digits (T := univ.map (place (ι := κ × Fin T)))
    fun x y => by simp [funext_iff, Set.EqOn]; grind) (by simp [Nat.card_fun])) (s.comp (.equiv (.ofBijective _ b)))
  exact ⟨γ, fun x => congrFun (h x)⟩

theorem Shows.eqOn (h : Shows γ k) (S : Set (κ × Fin T)) (x y) :
    (place '' S).EqOn (γ.1 x) (γ.1 y) ↔ ∀ r l, (r, l) ∈ S → bit (k x r) l = bit (k y r) l := by
  simp only [Set.EqOn, Set.forall_mem_image, h _ _, Prod.forall]

theorem Shows.flag_eq (h : Shows γ k) (P : κ → Prop) [DecidablePred P] {f : _ → α} (e : ∀ x y, f x = f y ↔ ∀ r, P r → k x r = k y r) :
    R.flag f = R.gate γ⁻¹ • std R fun i : κ × Fin T => if P i.1 then 1 else 0 := by
  rw [R.flag_eq (γ := γ) (T := .map place {i : κ × Fin T | P i.1}) fun x y => by
    have b (a b : ZMod (2 ^ T)) : (∀ l, bit a l = bit b l) ↔ b = a := by simpa [two_pow_eq le_rfl, sub_eq_zero] using bit_eq_iff a b T
    rw [coe_map, h.eqOn, e]; exact forall_congr' fun r => by rw [eq_comm, ← b]; simpa using forall_comm]
  congr 2; ext j
  by_cases m : j ∈ Set.range (place (ι := κ × Fin T))
  · obtain ⟨i, rfl⟩ := m; simp [ones_apply]
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ m, ones_of_notMem fun k => m (coe_map_subset_range _ _ k)]

theorem Shows.gate_inv_smul_std_eq (h : Shows γ k) (h' : Shows γ' k') (d : κ → ℕ)
    (e : ∀ n x y, (∀ r, 2 ^ (T + 1 + d r - n) ∣ k y r - k x r) ↔ ∀ r, 2 ^ (T + 1 + d r - n) ∣ k' y r - k' x r) :
    R.gate γ⁻¹ • std R (fun i : κ × Fin T => T - i.2 + d i.1) = R.gate γ'⁻¹ • std R fun i : κ × Fin T => T - i.2 + d i.1 := by
  refine R.gate_inv_smul_q_eq_of_eqOn_iff fun τ x y => ?_
  generalize s : {i | τ ≤ Finsupp.embDomain place (Finsupp.equivFunOnFinite.symm fun i : κ × Fin T => (T - i.2 + d i.1 : ℝ)) i} = S
  rcases le_or_gt τ 0 with l | l
  · obtain rfl : S = .univ := s ▸ Set.eq_univ_of_forall fun j => l.trans (by
      by_cases m : j ∈ Set.range (place (ι := κ × Fin T))
      · obtain ⟨i, rfl⟩ := m; simpa using add_nonneg (sub_nonneg.2 (Nat.cast_le.2 i.2.2.le)) (Nat.cast_nonneg (α := ℝ) (d i.1))
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ m])
    simp
  obtain rfl : S = place '' {i : κ × Fin T | i.2.1 < T + 1 + d i.1 - ⌈τ⌉₊} := s ▸ Set.ext fun j => by
    by_cases m : j ∈ Set.range (place (ι := κ × Fin T))
    · obtain ⟨i, rfl⟩ := m
      rw [place.injective.mem_set_image]
      trans ⌈τ⌉₊ ≤ T - i.2 + d i.1
      exacts [by simp, by have := i.2.2; simp only [Set.mem_ofPred_eq]; lia]
    · exact iff_of_false (by simpa [Finsupp.embDomain_of_notMem_range _ _ _ m]) fun k => m (Set.image_subset_range _ _ k)
  simp only [h.eqOn, h'.eqOn, Set.mem_ofPred_eq, bit_eq_iff, e]

end RankTwoForms.Planes.Marks
