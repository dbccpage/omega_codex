import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.AlgebraicIntegers

noncomputable section
namespace SteinbergForms.Abelian.QPlace
open Reduction IsLocalRing NumberField
open scoped NNReal

@[simps] def ofEmb {C : Type*} [NormedField C] [IsUltrametricDist C] (e : Qbar →+* C) (p : ℕ) [Fact p.Prime] (h : ‖(p : C)‖ < 1) (K : Finset Qbar) : QPlace :=
  ⟨p, Fact.out, NormedField.valuation.comap e, by simpa [← NNReal.coe_lt_one] using h, K⟩

theorem exists_normal (s : Finset Qbar) : ∃ K, s ⊆ K ∧ ∀ σ : Qbar →+* Qbar, ∀ x ∈ K, σ x ∈ K := by
  refine ⟨(s.finite_toSet.biUnion fun x _ => finite_conj x).toFinset, fun x m => by simpa using ⟨x, m, .id _, rfl⟩, fun σ x m => ?_⟩
  obtain ⟨y, i, τ, rfl⟩ : ∃ y ∈ s, ∃ τ : Qbar →+* Qbar, τ y = x := by simpa using m
  simpa using ⟨y, i, σ.comp τ, rfl⟩

variable (P : QPlace)

theorem res_eq_zero {x : P.ring} : P.res x = 0 ↔ P.v x < 1 := (residue_eq_zero_iff x).trans P.not_isUnit_iff

theorem res_eq_res {x y : P.ring} : P.res x = P.res y ↔ P.v (x - y) < 1 := by rw [← sub_eq_zero, ← map_sub]; exact P.res_eq_zero

instance : CharP P.Res P.p := (CharP.charP_iff_prime_eq_zero P.prime).2 (map_natCast P.res _ ▸ P.res_eq_zero.2 P.v_lt)

theorem mem_ring_of_mem {x : Qbar} (h : x ∈ Subfield.closure (P.K : Set Qbar)) (l : P.v x ≤ 1) : x ∈ P.ring :=
  P.mem_ring.2 ⟨l, fun σ i => σ.eqOn_field_closure (g := .id _) i.fix h⟩

theorem eq_of_pow_eq {x y : Qbar} {k : ℕ} (c : k.Coprime P.p) (u : P.v y = 1) (e : x ^ k = y ^ k) (l : P.v (x - y) < 1) : x = y := by
  lift x to P.v.valuationSubring using ((P.v.map_eq_of_sub_lt (l.trans_eq u.symm)).trans u).le
  lift y to P.v.valuationSubring using u.le
  have z := geom_sum₂_mul x y k
  rw [show x ^ k = y ^ k from Subtype.ext e, sub_self, mul_eq_zero, sub_eq_zero] at z
  refine congrArg _ (z.resolve_left fun z => ?_)
  replace z := congrArg (residue _) z
  simp only [map_sum, map_mul, map_pow, sub_eq_zero.1 ((map_sub ..).symm.trans (P.residue_eq_zero (x := x - y) |>.2 l)), geom_sum₂_self, map_zero] at z
  exact mul_ne_zero (by simpa using (P.residue_eq_zero (x := k)).not.2 (P.v_natCast_eq.2 c).not_lt) (pow_ne_zero _ (P.residue_eq_zero.not.2 u.not_lt)) z

theorem ne_zero_of_coprime {k : ℕ} (c : k.Coprime P.p) : k ≠ 0 := by rintro rfl; exact P.prime.ne_one (by simpa using c)

theorem mem_ring_of_pow {x : Qbar} {k : ℕ} (c : k.Coprime P.p) (h : x ^ k = 1) : x ∈ P.ring :=
  have u : P.v x = 1 := (pow_eq_one_iff_of_nonneg zero_le (P.ne_zero_of_coprime c)).1 (by rw [← map_pow, h, map_one])
  P.mem_ring.2 ⟨u.le, fun σ i => P.eq_of_pow_eq c u (by rw [← map_pow, h, map_one]) (i.near x u.le)⟩

theorem exists_frobenius : ∃ σ, P.Frobenius 1 σ := by
  have : CharP (ResidueField P.v.valuationSubring) P.p := (CharP.charP_iff_prime_eq_zero P.prime).2 (map_natCast (residue P.v.valuationSubring) _ ▸ (P.residue_eq_zero (x := P.p)).2 P.v_lt)
  obtain ⟨σ, h⟩ := exists_comp ℚ P.chi ((frobenius _ P.p).comp P.chi) fun y x e => by
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff (algebraMap ℚ Qbar).toIntAlgHom (RingHom.injective _) (x := x)).1 (by convert y.isIntegral_coe; exact e))
    obtain rfl : n = y := RingOfIntegers.ext (by simpa using e)
    rw [map_intCast, map_intCast]
  exact ⟨σ, fun _ => P.near_of_integers fun y => (h y).trans (by simp [frobenius_def])⟩

variable {P} {k l : ℕ} {σ τ : Qbar →+* Qbar}

theorem Frobenius.v_eq (h : P.Frobenius k σ) (x) : P.v (σ x) = P.v x := by
  have le := P.le_of_integer (.id _) σ fun x l => by simpa using P.v.map_add_le (h x l).le ((map_pow P.v x (P.p ^ k)).trans_le (pow_le_one' l _))
  obtain rfl | n := eq_or_ne x 0
  · simp
  exact (le x).antisymm ((inv_le_inv₀ (by simpa [zero_lt_iff]) (by simpa [zero_lt_iff])).1 (by simpa using le x⁻¹))

theorem Frobenius.comp (h : P.Frobenius k σ) (h' : P.Frobenius l τ) : P.Frobenius (k + l) (σ.comp τ) := fun x le => by
  simpa [pow_add, pow_mul'] using P.v.map_add_lt ((h.v_eq _).trans_lt (h' x le)) (h _ ((map_pow P.v x (P.p ^ l)).trans_le (pow_le_one' le _)))

theorem Inertia.v_eq (h : P.Inertia σ) (x) : P.v (σ x) = P.v x := Frobenius.v_eq (k := 0) (fun x l => by simpa using h.near x l) x

theorem Frobenius.mem_ring (h : P.Frobenius k σ) (n : ∀ x ∈ P.K, σ x ∈ P.K) {x} (m : x ∈ P.ring) : σ x ∈ P.ring := by
  rw [QPlace.mem_ring] at m ⊢
  refine ⟨h.v_eq x ▸ m.1, fun τ i => ?_⟩
  let e := RingEquiv.ofBijective σ ⟨σ.injective, surjective σ⟩
  refine e.symm_apply_eq.1 (m.2 (e.symm.toRingHom.comp (τ.comp σ)) ⟨fun y j => e.symm_apply_eq.2 (i.fix _ (n y j)), fun y l => ?_⟩)
  rw [← h.v_eq, map_sub]
  exact (congrArg (fun z => P.v (z - σ y)) (e.apply_symm_apply _)).trans_lt (i.near (σ y) (by rwa [h.v_eq]))

variable (P)

theorem exists_frobenius_fix (s : Finset Qbar) : ∃ k > 0, ∃ σ, P.Frobenius k σ ∧ ∀ x ∈ s, σ x = x := by
  obtain ⟨σ, h⟩ := P.exists_frobenius
  obtain ⟨a, b, l, e⟩ := (Set.Finite.pi fun x : s => finite_conj x).exists_lt_map_eq_of_forall_mem (f := fun (n : ℕ) (x : s) => (σ ^ n) x) (by exact fun n x _ => ⟨_, rfl⟩)
  obtain ⟨k, p, rfl⟩ := exists_pos_add_of_lt' l
  refine ⟨k, p, σ ^ k, Nat.rec (fun x _ => by simp) (fun n ih => ih.comp h) k, fun x m => (σ ^ a).injective ?_⟩
  simpa [pow_add] using (congrFun e ⟨x, m⟩).symm

theorem exists_pow_eq_self (x : P.Res) : ∃ k > 0, x ^ P.p ^ k = x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  obtain ⟨k, p, σ, h, e⟩ := P.exists_frobenius_fix {x.1}
  exact ⟨k, p, (map_pow P.res ..).symm.trans (P.res_eq_res.2 (by simpa [e] using h x (P.v_le x))).symm⟩

theorem exists_near {x : Qbar} (l : P.v x ≤ 1) : ∃ y : P.ring, P.v (x - y) < 1 := by
  obtain u | l := l.eq_or_lt
  swap; · exact ⟨0, by simpa⟩
  obtain ⟨k, p, σ, h, e⟩ := P.exists_frobenius_fix {x}
  obtain ⟨n, eq⟩ := Nat.exists_eq_add_one.2 (pow_pos P.prime.pos k)
  have c : n.Coprime P.p := (Nat.coprime_pow_right_iff p ..).1 (by simp [eq])
  have z := Nat.pos_of_ne_zero (P.ne_zero_of_coprime c)
  have lt := h x u.le
  rw [e x (by simp), eq, P.v.map_sub_swap, pow_succ, ← sub_one_mul, map_mul, u, mul_one] at lt
  have split := (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (Polynomial.monic_X_pow_sub_C (1 : Qbar) z.ne') x
  contrapose! lt
  rw [show x ^ n - 1 = _ from .trans (by simp) split, map_multiset_prod, Multiset.map_map]
  refine Multiset.one_le_prod_of_one_le (Multiset.forall_mem_map_iff.2 fun y m => lt ⟨y, P.mem_ring_of_pow c ((Polynomial.mem_nthRoots z).1 m)⟩)

instance : IsAlgClosed P.Res := .of_exists_root _ fun p m i => by
  obtain ⟨f, rfl, d, k⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective P.res residue_surjective p) m
  let j : P.ring →+* P.v.integer := Subring.inclusion inf_le_left
  obtain ⟨x, e⟩ := IsAlgClosed.exists_aeval_eq_zero Qbar (f.map j) (k.degree_map j ▸ d ▸ (Polynomial.degree_pos_of_irreducible i).ne')
  lift x to P.v.integer using (Valuation.integer.integers P.v).mem_of_integral ⟨_, k.map j, e⟩
  obtain ⟨y, l⟩ := P.exists_near x.2
  obtain ⟨c, h⟩ := (f.map j).sub_dvd_eval_sub x (j y)
  rw [show (f.map j).eval x = 0 from (Polynomial.aeval_algebraMap_eq_zero_iff Qbar x _).1 e, Polynomial.eval_map_apply, zero_sub] at h
  refine ⟨P.res y, (Polynomial.eval_map_apply ..).trans (P.res_eq_zero.2 (lt_of_le_of_lt ?_ l))⟩
  exact (P.v.map_neg _).ge.trans (congr(P.v $h).le.trans ((map_mul P.v ..).trans_le (mul_le_of_le_one_right' c.2)))

theorem dvd_of_le {x y : P.ring} (l : P.v y ≤ P.v x) : x ∣ y := by
  by_cases z : x.1 = 0
  · simp [show y = 0 by simpa [z] using l]
  exact ⟨⟨y / x, P.mem_ring.2 ⟨by simpa using div_le_one_of_le₀ l zero_le, fun σ i => by simp [(P.mem_ring.1 x.2).2 σ i, (P.mem_ring.1 y.2).2 σ i]⟩⟩,
    Subtype.ext (mul_div_cancel₀ _ z).symm⟩

instance : IsDiscreteValuationRing P.ring := by
  let F := IntermediateField.adjoin ℚ (P.K : Set Qbar)
  have : NumberField F := { to_finiteDimensional := by convert IntermediateField.finiteDimensional_adjoin (S := (P.K : Set Qbar)) fun x _ => (isAlgebraic.1 x).isIntegral }
  obtain ⟨π, lt, max⟩ : ∃ π : P.ring, P.v π < 1 ∧ ∀ x : P.ring, P.v x < 1 → P.v x ≤ P.v π := by
    obtain ⟨π, lt, max⟩ := P.exists_largest (algebraMap F Qbar)
    refine ⟨⟨π, P.mem_ring_of_mem (Subfield.closure_le.2 (Set.union_subset (Set.range_subset_iff.2 fun r => by simp) Subfield.subset_closure) π.2) lt.le⟩, lt, fun x l => ?_⟩
    obtain ⟨k, e⟩ := P.exists_v_algebraMap F fun σ n => (P.mem_ring.1 x.2).2 σ ⟨fun y m => σ.commutes ⟨y, IntermediateField.subset_adjoin _ _ m⟩, n⟩
    exact e ▸ max k (e.trans_lt l)
  have eq : maximalIdeal P.ring = .span {π} := le_antisymm (fun x m => Ideal.mem_span_singleton.2 (P.dvd_of_le (max x (P.not_isUnit_iff.1 m))))
    ((Ideal.span_singleton_le_iff_mem _).2 (P.not_isUnit_iff.2 lt))
  refine .ofHasUnitMulPowIrreducibleFactorization ⟨π, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π
    (by rintro rfl; simpa using P.v_pos.trans_le (max P.p P.v_lt)) eq, fun {x} z => ?_⟩
  obtain ⟨n, l⟩ := NNReal.exists_pow_lt_of_lt_one (a := P.v x) (by simpa [zero_lt_iff]) lt
  clear z
  induction n generalizing x with
  | zero => exact ((P.v_le x).not_gt (by simpa using l)).elim
  | succ n ih =>
    by_cases u : IsUnit x
    · exact ⟨0, by simpa using (associated_one_iff_isUnit.2 u).symm⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 (eq.le u)
    obtain ⟨k, a⟩ := ih (x := y) (lt_of_mul_lt_mul_left' (a := P.v π) (by simpa [pow_succ'] using l))
    exact ⟨k + 1, pow_succ' π k ▸ a.mul_left π⟩

variable {P}

def Frobenius.restrict (h : P.Frobenius k σ) (n : ∀ x ∈ P.K, σ x ∈ P.K) : P.ring →+* P.ring := σ.restrict _ _ fun _ => h.mem_ring n

@[simp] theorem Frobenius.coe_restrict (h : P.Frobenius k σ) (n x) : (h.restrict n x).1 = σ x := rfl

theorem Frobenius.res_restrict (h : P.Frobenius k σ) (n x) : P.res (h.restrict n x) = P.res x ^ P.p ^ k :=
  (P.res_eq_res.2 (h x (P.v_le x))).trans (map_pow P.res x _)

theorem eventually_le (x : Qbar) : ∀ᶠ P : QPlace in .comap p .atTop, P.v x ≤ 1 := by
  obtain ⟨N, z, i⟩ := exists_denom x
  filter_upwards [Filter.tendsto_comap.eventually_gt_atTop N] with P l
  simpa [P.v_natCast_eq.2 (Nat.coprime_of_lt_prime z.ne' l P.prime).symm] using P.v_le_of_isIntegral i

theorem eventually_eq {x : Qbar} (n : x ≠ 0) : ∀ᶠ P : QPlace in .comap p .atTop, P.v x = 1 := by
  filter_upwards [eventually_le x, eventually_le x⁻¹] with P a b using a.antisymm ((P.v.one_le_val_iff n).2 b)

theorem eventually_mem (x : Qbar) : ∀ᶠ P : QPlace in .comap p .atTop, x ∈ P.ring := by
  filter_upwards [eventually_le x, (finite_conj x).eventually_all.2 fun y _ => Filter.eventually_all.2 (eventually_eq (x := y - x))] with P a b
  exact P.mem_ring.2 ⟨a, fun σ i => sub_eq_zero.1 (not_not.1 fun n => (i.near x a).ne (b _ ⟨σ, rfl⟩ n))⟩

theorem exists_bound {Q : QPlace → Prop} (h : ∀ᶠ P in .comap p .atTop, Q P) : ∃ N, ∀ P : QPlace, N < P.p → Q P :=
  (Filter.eventually_atTop.1 (Filter.eventually_comap.1 h)).imp fun _ h P l => h _ l.le P rfl

theorem eventually_mem_ring (x : Qbar) : ∃ N, ∀ P : QPlace, N < P.p → x ∈ P.ring := exists_bound (eventually_mem x)

theorem eventually_unramified (K : Finset Qbar) : ∃ N, ∀ P : QPlace, P.K ⊆ K → N < P.p → P.Unramified := by
  refine (exists_bound (K.eventually_all.2 fun x _ => eventually_mem x)).imp fun N h P sub l => le_antisymm (fun x m => Ideal.mem_span_singleton.2 (P.dvd_of_le ?_))
    ((Ideal.span_singleton_le_iff_mem _).2 (P.not_isUnit_iff.2 P.v_lt))
  obtain ⟨r, e⟩ := P.exists_v_algebraMap ℚ fun σ n => (P.mem_ring.1 x.2).2 σ ⟨fun y m => ((QPlace.mem_ring _).1 (h { P with K := ∅ } l y (sub m))).2 σ ⟨by simp, n⟩, n⟩
  have lt := P.not_isUnit_iff.1 m
  rw [← e] at lt ⊢
  obtain ⟨a, b, one, k⟩ := P.exists_integers (algebraMap ℚ Qbar) lt.le
  obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective a
  have : P.v (algebraMap ℚ Qbar r) = P.v n.natAbs := by
    rw [← mul_one (P.v _), ← one, ← map_mul, ← map_mul, k, eq_intCast]
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp
  rw [this] at lt ⊢
  obtain ⟨j, e⟩ := P.v_natCast_lt.1 lt
  rw [e, Nat.cast_mul, map_mul]; exact mul_le_of_le_one_right' (P.v_nat_le j)

end SteinbergForms.Abelian.QPlace
