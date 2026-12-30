import Gln.GaussianModel.QuaternionForms.Threefold.MooreDeterminant

noncomputable section
namespace QuaternionForms.Walls.Circles
open Finset Function Equiv

variable {n : ℕ} (ρ : Perm (Fin n)) {j k : Fin n}

def cycleMinima : Finset (Fin n) := {j | ∀ k, ρ.SameCycle j k → j ≤ k}

def orbit (j : Fin n) : List (Fin n) := List.iterate ρ j (minimalPeriod ρ j)

theorem period_pos (j) : 0 < minimalPeriod ρ j := minimalPeriod_pos_of_mem_periodicPts (ρ.injective.mem_periodicPts j)

theorem nodup_orbit (j) : (orbit ρ j).Nodup := by
  rw [orbit, ← List.range_map_iterate]
  exact List.nodup_range.map_on fun a p b q => iterate_injOn_Iio_minimalPeriod (List.mem_range.1 p) (List.mem_range.1 q)

@[simp] theorem mem_orbit : k ∈ orbit ρ j ↔ ρ.SameCycle j k := by
  refine List.mem_iterate.trans ⟨fun ⟨m, _, e⟩ => ⟨m, e.symm⟩, fun h => ?_⟩
  obtain ⟨m, e⟩ := h.exists_nat_pow_eq
  exact ⟨_, Nat.mod_lt m (period_pos ρ j), e.symm.trans iterate_mod_minimalPeriod_eq.symm⟩

theorem card_orbit (j) : #(orbit ρ j).toFinset = minimalPeriod ρ j := (List.toFinset_card_of_nodup (nodup_orbit ρ j)).trans (List.length_iterate ..)

theorem exists_leader (k) : ∃ j ∈ cycleMinima ρ, ρ.SameCycle j k := by
  obtain ⟨j, m, h⟩ := exists_min_image {j | ρ.SameCycle j k} id ⟨k, by simp [Perm.SameCycle.refl]⟩
  simp only [mem_filter_univ, cycleMinima] at m h ⊢
  exact ⟨j, fun l e => h l (e.symm.trans m), m⟩

theorem leader_eq (a : j ∈ cycleMinima ρ) (b : k ∈ cycleMinima ρ) (h : ρ.SameCycle j k) : j = k :=
  le_antisymm ((mem_filter.1 a).2 k h) ((mem_filter.1 b).2 j h.symm)

theorem disjoint_orbit (a : j ∈ cycleMinima ρ) (b : k ∈ cycleMinima ρ) (h : j ≠ k) : Disjoint (orbit ρ j).toFinset (orbit ρ k).toFinset := by
  simp only [disjoint_left, List.mem_toFinset, mem_orbit]
  exact fun l p q => h (leader_eq ρ a b (p.trans q.symm))

theorem biUnion_orbit : (cycleMinima ρ).biUnion (fun j => (orbit ρ j).toFinset) = univ := eq_univ_of_forall (by simpa using exists_leader ρ)

theorem sign_eq : ρ.sign = ∏ j ∈ cycleMinima ρ, (-1) ^ (minimalPeriod ρ j - 1) := by
  have m {j} (h : (-1 : ℤˣ) ^ (minimalPeriod ρ j - 1) ≠ 1) : ρ j ≠ j := fun e => h (by simp [minimalPeriod_eq_one_iff_isFixedPt.2 e])
  have v {j} (h : ρ j ≠ j) : (-1 : ℤˣ) ^ (minimalPeriod ρ j - 1) = -(-1) ^ #(ρ.cycleOf j).support := by
    rw [show (ρ.cycleOf j).support = (orbit ρ j).toFinset by ext; rw [Perm.mem_support_cycleOf_iff' h]; simp, card_orbit,
      ← pow_sub_one_mul (period_pos ρ j).ne']
    simp
  rw [Perm.sign_of_cycleType', Perm.cycleType_def, Multiset.map_map]
  refine (prod_bij_ne_one (fun j _ _ => ρ.cycleOf j) (fun j _ h => Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 (m h)))
    (fun j a p k b q e => leader_eq ρ a b ?_) (fun c a p => ?_) fun j _ h => v (m h)).symm
  · rw [← Perm.mem_support_cycleOf_iff' (m p), e, Perm.mem_support_cycleOf_iff' (m q)]
  · obtain ⟨k, b⟩ := (Perm.mem_cycleFactorsFinset_iff.1 a).1.nonempty_support
    obtain ⟨j, l, h⟩ := exists_leader ρ k
    obtain rfl := (Perm.cycle_is_cycleOf b a).trans h.cycleOf_eq.symm
    exact ⟨j, l, (v (Perm.mem_support.1 (Perm.cycleOf_mem_cycleFactorsFinset_iff.1 a))).trans_ne p, rfl⟩

theorem card_invariant : #{S : Fin n → Bool | ∀ j, S (ρ j) = S j} = 2 ^ #(cycleMinima ρ) := by
  choose l m h using exists_leader ρ
  rw [show 2 ^ #(cycleMinima ρ) = #(univ : Finset (cycleMinima ρ → Bool)) by simp]
  refine card_nbij' (fun S j => S j) (fun S j => S ⟨l j, m j⟩) (by simp) (fun S _ => ?_) (fun S a => funext fun j => ?_) fun S _ => funext fun j => ?_
  · exact mem_filter.2 ⟨mem_univ _, fun j => congrArg S (Subtype.ext (leader_eq ρ (m _) (m _) ((h _).of_apply_right.trans (h j).symm)))⟩
  · obtain ⟨i, e⟩ := (h j).exists_nat_pow_eq
    exact (congrFun (iterate_invariant (f := ρ) (g := S) (funext (mem_filter.1 a).2) i) (l j)).symm.trans (congrArg S e)
  · exact congrArg S (Subtype.ext (leader_eq ρ (m _) j.2 (h _)))

theorem shift_spec [NeZero n] : cycleMinima (.addRight (1 : Fin n)) = {0} ∧ minimalPeriod (Equiv.addRight (1 : Fin n)) 0 = n ∧
    List.iterate (Equiv.addRight (1 : Fin n)) 0 n = .finRange n := by
  have i (k) : ((Equiv.addRight (1 : Fin n))^[k] 0).val = k % n := by
    induction k with
    | zero => simp
    | succ k e => rw [iterate_succ_apply', ← Nat.mod_add_mod, ← e]; exact Nat.add_mod_mod ..
  have v (k : Fin n) : (Equiv.addRight (1 : Fin n))^[k] 0 = k := Fin.ext ((i k).trans (Nat.mod_eq_of_lt k.2))
  have z : 0 ∈ cycleMinima (.addRight (1 : Fin n)) := by simp [cycleMinima]
  refine ⟨eq_singleton_iff_unique_mem.2 ⟨z, fun k m => (leader_eq _ z m ⟨k.val, v k⟩).symm⟩, Nat.dvd_right_iff_eq.1 fun k => ?_,
    List.ext_getElem (by simp) fun k a b => ?_⟩
  · rw [← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, Fin.ext_iff, i, Nat.dvd_iff_mod_eq_zero, Fin.val_zero]
  · rw [List.getElem_iterate, List.getElem_finRange]
    exact v ⟨k, by simpa using b⟩

def turn (S : Fin n → Bool) (x : Fin n → Fin n × Fin n) (i : Fin n) : Fin n × Fin n := if S i then (x i).swap else x i

def Oriented (x : Fin n → Fin n × Fin n) : Prop := (Injective fun i => (x i).1) ∧ Injective fun i => (x i).2

theorem sum_graphs (F : (Fin n → Fin n × Fin n) → ℝ) (inv : ∀ S x, F (turn S x) = F x)
    (legs : ∀ x, F x ≠ 0 → ∀ j, #{i | (x i).1 = j} + #{i | (x i).2 = j} ≤ 2) :
    ∑ x, F x = ∑ σ : Perm (Fin n), ∑ ρ : Perm (Fin n), (∏ j ∈ cycleMinima ρ, 2 ^ (minimalPeriod ρ j - 1)) * F fun i => (ρ.symm (σ.symm i), σ.symm i) := by
  classical
  let N (x : Fin n → Fin n × Fin n) := #{S | Oriented (turn S x)}
  have Nt (S x) : N (turn S x) = N x := card_bijective (fun T i => T i ^^ S i) (Involutive.bijective fun T => by simp) fun T => by
    simp only [mem_filter_univ]
    refine Eq.to_iff (congrArg _ (funext fun i => ?_))
    cases a : T i <;> cases b : S i <;> simp [turn, a, b]
  have pos (x) (z : F x ≠ 0) : N x ≠ 0 := by
    obtain ⟨a, inj, m⟩ := (all_card_le_biUnion_card_iff_exists_injective fun i => {(x i).1, (x i).2}).1 fun A => by
      let T := A.biUnion fun i => {(x i).1, (x i).2}
      have k (a : Fin n → Fin n) (m : ∀ i, a i = (x i).1 ∨ a i = (x i).2) : #A ≤ ∑ j ∈ T, #{i | a i = j} := by
        rw [card_eq_sum_card_fiberwise (f := a) (t := T) fun i h => mem_biUnion.2 ⟨i, h, by simpa using m i⟩]
        gcongr
        simp
      have := sum_le_card_nsmul T _ _ fun j _ => legs x z j
      rw [sum_add_distrib, smul_eq_mul] at this
      show _ ≤ #T
      linarith [k _ fun _ => .inl rfl, k _ fun _ => .inr rfl]
    let S (i) : Bool := a i ≠ (x i).1
    have e (i) : (turn S x i).1 = a i := by have := m i; simp only [turn, S, Prod.swap]; clear * - this; grind
    refine card_ne_zero.2 ⟨S, mem_filter.2 ⟨mem_univ _, by simpa only [e], fun i k h => ?_⟩⟩
    have := legs _ (inv S x ▸ z) (turn S x k).2
    obtain ⟨l, u⟩ := Finite.injective_iff_surjective.1 inj (turn S x k).2
    have p : 0 < #{i | (turn S x i).1 = (turn S x k).2} := card_pos.2 ⟨l, by simp [e, u]⟩
    exact (card_le_one (s := {i | (turn S x i).2 = (turn S x k).2})).1 (by omega) i (by simpa using h) k (by simp)
  let G (x) := if Oriented x then F x / N x else 0
  have one (x) : F x = ∑ S, G (turn S x) := by
    simp only [G, inv, Nt, ← sum_filter, sum_const, nsmul_eq_mul]
    by_cases z : F x = 0
    · simp [z]
    · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (pos x z))).symm
  have two (S) : ∑ x, G (turn S x) = ∑ x, G x := (Involutive.bijective fun x => funext fun i => by cases a : S i <;> simp [turn, a]).sum_comp G
  rw [sum_congr rfl fun x _ => one x, sum_comm, ← Fintype.sum_prod_type' (α₁ := Perm _)]
  simp only [two, sum_const]
  rw [← sum_filter, smul_sum]
  refine (sum_bij (fun p _ i => (p.2.symm (p.1.symm i), p.1.symm i)) ?_ ?_ ?_ ?_).symm
  · exact fun p _ => mem_filter.2 ⟨mem_univ _, p.2.symm.injective.comp p.1.symm.injective, p.1.symm.injective⟩
  · rintro ⟨σ, ρ⟩ - ⟨σ', ρ'⟩ - e
    obtain rfl : σ = σ' := symm_bijective.1 (Equiv.ext fun i => congrArg Prod.snd (congrFun e i))
    exact congrArg _ (symm_bijective.1 (Equiv.ext fun i => by simpa using congrFun e (σ i)))
  · intro x m
    obtain ⟨a, b⟩ := (mem_filter.1 m).2
    obtain ⟨a, p⟩ : ∃ a : Perm _, ∀ i, a i = (x i).1 := ⟨.ofBijective _ a.bijective_of_finite, fun _ => rfl⟩
    obtain ⟨b, q⟩ : ∃ b : Perm _, ∀ i, b i = (x i).2 := ⟨.ofBijective _ b.bijective_of_finite, fun _ => rfl⟩
    exact ⟨(b.symm, a.symm.trans b), mem_univ _, funext fun i => Prod.ext (by simp [← p]) (q i)⟩
  rintro ⟨σ, ρ⟩ -
  have c : N (fun i => (ρ.symm (σ.symm i), σ.symm i)) = 2 ^ #(cycleMinima ρ) := by
    refine (card_bijective (· ∘ ρ.trans σ) (ρ.trans σ).bijective.comp_right fun S => ?_).trans (card_invariant ρ)
    rw [mem_filter_univ, mem_filter_univ, Oriented]
    refine (and_congr ((ρ.trans σ).injective_comp _) ((ρ.trans σ).injective_comp _)).symm.trans ?_
    simp only [Injective, turn, comp_apply, trans_apply, symm_apply_apply, Prod.swap]
    refine ⟨fun ⟨a, b⟩ j => ?_, fun h => ⟨fun j k => ?_, fun j k => ?_⟩⟩
    · replace a := @a j (ρ j); replace b := @b j (ρ j); clear * - a b; grind
    all_goals have a := h j; have b := h k; have c : ρ j = ρ k ↔ j = k := ρ.injective.eq_iff; clear * - a b c; grind
  have s : ∏ j ∈ cycleMinima ρ, (2 : ℝ) ^ (minimalPeriod ρ j - 1) * 2 = 2 ^ n := by
    simp only [pow_sub_one_mul (period_pos ρ _).ne', prod_pow_eq_pow_sum]
    simp only [← card_orbit, ← card_biUnion fun j a k b => disjoint_orbit ρ (j := j) (k := k) a b, biUnion_orbit, card_univ, Fintype.card_fin]
  simp only [c, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← s, prod_mul_distrib, prod_const]
  field_simp

end QuaternionForms.Walls.Circles
