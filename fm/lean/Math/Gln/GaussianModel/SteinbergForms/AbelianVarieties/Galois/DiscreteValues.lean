import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.FieldOfDefinition

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Matrix Module Filter
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

namespace Galois
open Torus

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {σ : ℂ ≃+* ℂ} {A : Torus V ι} {Λ : Submodule ℤ V}
  {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

theorem exists_discrete_fixed (P : QPlace) : ∃ r : NNReal, 1 < r ∧ ∀ y ≠ 0, (∀ τ, P.Inertia τ → τ y = y) → ∃ k : ℤ, P.v y = r ^ k := by
  obtain ⟨w, i⟩ := IsDiscreteValuationRing.exists_irreducible P.ring
  refine ⟨(P.v w)⁻¹, (one_lt_inv₀ (by simpa [pos_iff_ne_zero] using i.ne_zero)).2 (P.not_isUnit_iff.1 i.1), fun y n h => ?_⟩
  wlog l : P.v y ≤ 1 generalizing y
  · obtain ⟨k, e⟩ := this y⁻¹ (inv_ne_zero n) (by simpa using h) (by simpa using inv_le_one_of_one_le₀ (le_of_not_ge l))
    exact ⟨-k, by rw [_root_.zpow_neg, ← e]; simp⟩
  obtain ⟨k, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨y, P.mem_ring.2 ⟨l, h⟩⟩ : P.ring)) (fun e => n (congrArg Subtype.val e)) i
  exact ⟨-k, by simpa [P.isUnit_iff.1 u.isUnit] using congr(P.v $(e).1)⟩

theorem exists_fixed_pow (P : QPlace) {k : ℕ} {σ} (h : P.Frobenius k σ) {q j : ℕ} (p : q.Prime) (n : q ≠ P.p) {x : Qbar} (z : x ≠ 0)
    (c : ∀ τ, P.Inertia τ → σ (τ x) = τ (σ x) ∧ τ^[q ^ j] x = x) : ∃ y, (∀ τ, P.Inertia τ → τ y = y) ∧ P.v y = P.v x ^ (P.p ^ k - 1) := by
  have v {τ} (i : P.Inertia τ) := QPlace.Frobenius.v_eq (P := P) (k := 0) (σ := τ) (by simpa [QPlace.Frobenius] using i.2)
  let I : Subgroup (Qbar ≃+* Qbar) :=
    { carrier := {τ | P.Inertia τ}
      one_mem' := ⟨fun _ _ => rfl, by simp⟩
      mul_mem' {s t} a b := ⟨fun x m => (congrArg s (b.1 x m)).trans (a.1 x m), fun x l => by simpa using P.v.map_add_lt (a.2 _ ((v b x).trans_le l)) (b.2 x l)⟩
      inv_mem' {s} a := ⟨fun x m => s.symm_apply_eq.2 (a.1 x m).symm, fun x l => by
        rw [P.v.map_sub_swap]; simpa using a.2 (s.symm x) (by rw [← v a]; simpa using l)⟩ }
  have : Algebra.IsAlgebraic ℚ Qbar := by convert AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨N, l, m⟩ := QPlace.exists_normal {x}
  have : Fintype (MulAction.orbit I x) := (N.finite_toSet.subset (Set.range_subset_iff.2 fun τ : I => m τ.1 x (l (by simp)))).fintype
  have := Fact.mk p
  let ρ := MulAction.toPermHom I (MulAction.orbit I x)
  have g : IsPGroup q ρ.range := fun ⟨_, τ, e⟩ => ⟨j, by
    subst e; ext ⟨_, s, rfl⟩
    have : (s⁻¹ * τ * s⁻¹⁻¹) ^ q ^ j • x = x := (smul_iterate_apply ..).symm.trans (c _ (s⁻¹ * τ * s⁻¹⁻¹).2).2
    rw [conj_pow, inv_inv, mul_smul, mul_smul, inv_smul_eq_iff] at this
    rw [Subgroup.coe_pow, ← map_pow]; exact this⟩
  obtain ⟨i, e⟩ := g.card_orbit (⟨x, MulAction.mem_orbit_self x⟩ : MulAction.orbit I x)
  rw [Set.eq_univ_of_forall (s := MulAction.orbit ρ.range _) fun ⟨_, τ, e⟩ => ⟨⟨_, τ, rfl⟩, Subtype.ext e⟩, Nat.card_univ, Nat.card_eq_fintype_card] at e
  refine ⟨∑ y : MulAction.orbit I x, y.1 ^ (P.p ^ k - 1), fun τ i => ?_, ?_⟩
  · simp only [map_sum, map_pow]; exact (ρ ⟨.ofBijective τ (Algebra.IsAlgebraic.algHom_bijective τ.toRatAlgHom), i⟩).bijective.sum_comp (·.1 ^ _)
  have u (y : MulAction.orbit I x) : P.v ((y.1 / x) ^ (P.p ^ k - 1) - 1) < 1 := by
    obtain ⟨τ, i, e⟩ : ∃ τ, P.Inertia τ ∧ τ x = y := let ⟨τ, e⟩ := y.2; ⟨_, τ.2, e⟩
    have o : P.v (τ x / x) = 1 := by simp [v i, z]
    have s : P.v (σ x / x) = 1 := by simp [h.v_eq, z]
    have t : P.v (τ x / σ x * (τ (σ x / x) - σ x / x)) < 1 := by rw [map_mul, show P.v (τ x / σ x) = 1 by simp [v i, h.v_eq, z], one_mul]; exact i.2 _ s.le
    rw [← mul_one (P.v _), ← e]; nth_rw 1 [← o]
    rw [← map_mul, sub_mul, pow_sub_one_mul (pow_ne_zero _ P.prime.ne_zero)]
    convert P.v.map_sub_lt t (h _ o.le) using 2
    have := (map_ne_zero σ).2 z; have := (map_ne_zero τ).2 z
    simp only [map_div₀, (c τ i).1]; field_simp; ring
  have o := P.v_natCast_eq.2 (((Nat.coprime_primes p P.prime).2 n).pow_left i)
  have := P.v.map_eq_of_sub_lt (x := (q ^ i : ℕ)) (y := (∑ y : MulAction.orbit I x, y.1 ^ (P.p ^ k - 1)) / x ^ (P.p ^ k - 1)) <| by
    rw [o]; simpa [e, Finset.sum_div, div_pow] using P.v.map_sum_lt (s := .univ) one_ne_zero fun y _ => u y
  rw [o, map_div₀, map_pow] at this; exact eq_of_div_eq_one this

theorem iterate_fixed {T : Type*} [AddCommGroup T] {q N : ℕ} (d : q ∣ N) (ρ : AddMonoid.End T) (h : ∀ x, N • x = 0 → ρ x = x) (j : ℕ) (x : T)
    (e : (N * q ^ j) • x = 0) : (ρ ^ q ^ j) x = x := by
  induction j generalizing x with
  | zero => simpa using h x (by simpa using e)
  | succ j ih =>
    have a : q • ((ρ ^ q ^ j) x - x) = 0 := by rw [nsmul_sub, ← map_nsmul, ih _ (by rwa [← mul_smul, mul_assoc]), sub_self]
    have b := ih _ (addOrderOf_dvd_iff_nsmul_eq_zero.1 ((addOrderOf_dvd_of_nsmul_eq_zero a).trans (d.mul_right _)))
    rw [pow_succ, pow_mul]; generalize ρ ^ q ^ j = ρ at a b
    have c (k : ℕ) : (ρ ^ k) x = x + k • (ρ x - x) := by
      induction k with
      | zero => simp
      | succ k h => rw [pow_succ']; change ρ ((ρ ^ k) x) = _; rw [h, map_add, map_nsmul, b, succ_nsmul]; abel
    rw [c, a, add_zero]

variable [Λ.IsLattice ℚ] [A.Algebraic] {F : V → MvPowerSeries ι Qbar}

theorem map_eq_of_rel {σ} (c : A.Conjugate Λ σ A Λ) (i : c.cls = .id) (a : A.Ample Λ H) (m : F ∈ A.Θ Λ H) (z : (F 0).map σ = F 0) {k : ℕ} (p : 0 < k) {x y}
    (r : c.Rel x y) (t : k • k • x ∈ Λ) : (F (k • x)).map σ = F (k • y) := by
  obtain ⟨τ, e⟩ := exists_extension σ
  obtain ⟨L, _, h⟩ := exists_lattice_smul Λ (q := (k : ℚ)⁻¹) (by positivity)
  have l : L ≤ Λ := fun x m => by simpa [← Nat.cast_smul_eq_nsmul ℚ, p.ne'] using nsmul_mem ((h x).1 m) k
  have q := periods_nsmul (L := L) (k := k) (by simp [h, ← Nat.cast_smul_eq_nsmul ℚ, p.ne']) ((c.rel_iff e x y).1 r)
  rw [smul_neg, ← map_nsmul] at q
  obtain ⟨f, m, j⟩ := exists_hasJet m
  have u := const_spec q (a.mono l) f (theta_mono l m)
  rw [const_one q (a.mono l) fun w n => by simpa [p.ne'] using a.even _ t _ ((h w).1 n), one_smul, ← c.cls_eq e H a, i,
    ← j.origin.unique (g := twist τ f) (by simpa [z] using hasTaylor_twist e a m j 0)] at u
  exact series_map_injective toC ((hasTaylor_twist e a m j _).taylor_eq.symm.trans (u ▸ (j _).taylor_eq))

theorem _root_.SteinbergForms.Abelian.Torus.exists_discrete (a : A.Ample Λ H) (m : F ∈ A.Θ Λ H) (P : QPlace) {q : ℕ} (p : q.Prime) (n : q ≠ P.p) (L : Submodule ℤ V) [L.IsLattice ℚ] :
    ∃ r : NNReal, 1 < r ∧ ∀ b (j : ℕ), q ^ j • b ∈ L → constantCoeff (F b) ≠ 0 → ∃ k : ℤ, P.v (constantCoeff (F b)) = r ^ k := by
  have := p.pos
  obtain ⟨N, _, l⟩ := exists_nsmul_le Λ L
  obtain ⟨s, o⟩ := overNumberField a m 0
  obtain ⟨K, ⟨self, comm⟩, fix, sub⟩ := (((eventually_self A Λ).and (eventually_comm A Λ)).and
    (((finite_torsion Λ (k := N * N * q) (by positivity)).eventually_all.2 fun x _ => eventually_fixed A Λ x).and (eventually_ge_atTop s))).exists
  obtain ⟨k, z, σ, fr, u⟩ := P.exists_frobenius_fix K
  obtain ⟨r, one, disc⟩ := exists_discrete_fixed { P with K }
  have Q := Nat.sub_pos_of_lt (Nat.one_lt_pow z.ne' P.prime.one_lt)
  refine ⟨r ^ ((P.p ^ k - 1 : ℕ) : ℝ)⁻¹, NNReal.one_lt_rpow one (by positivity), fun b j t z => ?_⟩
  obtain ⟨y, fixed, e⟩ := exists_fixed_pow { P with K } (j := j + j) fr p n z fun τ i => by
    obtain ⟨M, e⟩ : ∃ M, M = N * q ^ j := ⟨_, rfl⟩
    have pos : 0 < M := by rw [e]; positivity
    obtain ⟨x, rfl⟩ : ∃ x, M • x = b := ⟨(M : ℚ)⁻¹ • b, by simp [← Nat.cast_smul_eq_nsmul ℚ, pos.ne']⟩
    replace t : M • M • Λ.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 (by simpa only [← mul_smul N, ← e] using l _ t)
    have key {σ : Qbar →+* Qbar} (u : ∀ x ∈ K, σ x = x) (c : A.Conjugate Λ σ A Λ) (i : c.cls = .id) {x y} (r : Λ.mkQ y = c.addr (Λ.mkQ x)) (t : M • M • Λ.mkQ x = 0) :
        σ (constantCoeff (F (M • x))) = constantCoeff (F (M • y)) ∧ M • M • Λ.mkQ y = 0 :=
      ⟨congrArg constantCoeff (map_eq_of_rel c i a m (MvPowerSeries.ext fun d => RingHom.eqOn_field_closure (f := σ) (g := .id _) (fun x m => u x (sub m)) (o d)) pos r.symm
        ((Submodule.Quotient.mk_eq_zero _).1 t)), by rw [r, ← map_nsmul, ← map_nsmul, t, map_zero]⟩
    obtain ⟨⟨c, v⟩, d, w⟩ := And.intro (self σ u) (self τ i.1)
    choose R h using Λ.mkQ_surjective
    have s := key u c v (h _) t; have s' := key i.1 d w (h _) t
    refine ⟨by rw [s.1, s'.1, (key u c v (h _) s'.2).1, (key i.1 d w (h _) s.2).1, h, h, comm σ τ u i.1], ?_⟩
    have it (k) (p : 0 < k) (y) (r : Λ.mkQ y = d.addr^[k] (Λ.mkQ x)) : τ^[k] (constantCoeff (F (M • x))) = constantCoeff (F (M • y)) ∧ M • M • Λ.mkQ y = 0 := by
      induction k, p using Nat.le_induction generalizing y with
      | base => exact key i.1 d w r t
      | succ k _ ih => rw [Function.iterate_succ_apply'] at r ⊢; rw [(ih _ (h _)).1]; exact key i.1 d w (by rwa [h]) (ih _ (h _)).2
    exact (it _ (by positivity) x (iterate_fixed (dvd_mul_left q _) d.addr.toAddMonoidHom (fun x m => fix x m τ i.1 d) (j + j) _ (by
      rw [show N * N * q * q ^ (j + j) = q * (M * M) by rw [e]; ring, mul_smul, mul_smul, t, smul_zero])).symm).1
  obtain ⟨i, h⟩ := disc y (P.v.ne_zero_iff.1 (by simp [e, z])) fixed
  refine ⟨i, (pow_left_inj₀ zero_le zero_le Q.ne').1 (e.symm.trans (h.trans ?_))⟩
  rw [← zpow_natCast, zpow_comm, zpow_natCast, NNReal.rpow_inv_natCast_pow _ Q.ne']

end Galois
end SteinbergForms.Abelian
