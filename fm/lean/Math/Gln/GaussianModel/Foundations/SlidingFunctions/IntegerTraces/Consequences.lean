import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.Ideals

namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Polynomial Matrix
namespace Traces
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ p : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {σ : GalQ} {M : Coefs ℓ}

theorem norm_det (σ : k.fixingSubgroup) : ‖(S.ρ σ).det‖ = 1 := by
  have : CompactSpace k.fixingSubgroup := isCompact_iff_compactSpace.1 k.fixingSubgroup_isClosed.isCompact
  obtain ⟨C, c⟩ := (isCompact_range (map_continuous S.ρ).matrix_det.norm).bddAbove
  have l (σ) : ‖(S.ρ σ).det‖ ≤ 1 := not_lt.1 fun l => let ⟨n, h⟩ := pow_unbounded_of_one_lt C l; h.not_ge (c ⟨σ ^ n, by simp⟩)
  have e : ‖(S.ρ σ).det‖ * ‖(S.ρ σ⁻¹).det‖ = 1 := by rw [← norm_mul, ← det_mul, ← map_mul]; simp
  nlinarith [l σ, l σ⁻¹, norm_nonneg (S.ρ σ).det]

theorem aeval_eq_zero (o : M.IsModuleOfSystem S) {P : ℤ[X]}
    (h : ∀ x : GalQ ⧸ k.fixingSubgroup, ∃ m, aeval (S.ρ ⟨x.out⁻¹ * σ * x.out⁻¹⁻¹, m⟩) P = 0) : aeval (M.act σ) P = 0 := by
  refine toLin'.map_eq_zero_iff.1 (LinearMap.ext_on_range M.span_f fun g => M.faithful _ fun τ => PadicInt.coe_eq_zero.1 ?_)
  have e (j : ℕ) : (M.type 0 ᵥ* M.act τ ⬝ᵥ (M.act σ ^ j) *ᵥ M.act g *ᵥ M.f : ℤ_[ℓ]) = S.f (τ * σ ^ j * g) := by
    rw [← o]; simp [Coefs.form, dotProduct_mulVec, mul_assoc]
  simp only [toLin'_apply, aeval_eq_sum_range, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul]
  simp only [zsmul_eq_mul, PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_intCast, e]
  obtain ⟨m, z⟩ := h g
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul k.fixingSubgroup g
  generalize Quotient.out (g : GalQ ⧸ k.fixingSubgroup) = y at m z e
  set b : k.fixingSubgroup := ⟨_, m⟩
  have e (j : ℕ) : τ * σ ^ j * g = τ * y * ↑(b ^ j * a⁻¹) := by
    rw [Subgroup.coe_mul, Subgroup.coe_pow, conj_pow]; simp [e, mul_assoc]
  simp only [e]
  by_cases n : τ * y ∈ k.fixingSubgroup
  · have := congrArg (fun A => (S.ρ ⟨_, n⟩ * (A * S.ρ a⁻¹)).trace) z
    simp only [aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum, trace_smul, ← map_pow, ← map_mul,
      ← f_coe] at this
    simpa using this
  · exact Finset.sum_eq_zero fun j _ => by rw [f_eq_zero (mt (mul_mem_cancel_right (SetLike.coe_mem _)).1 n), mul_zero]

theorem exists_le_pow (C β : ℝ) : ∃ n : ℕ, ∀ p : ℕ, p.Prime → C * (p : ℝ) ^ β ≤ p ^ n := by
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt C one_lt_two
  refine ⟨n + ⌈β⌉₊, fun p hp => ?_⟩
  have l : (2 : ℝ) ≤ p := mod_cast hp.two_le
  rw [pow_add, ← Real.rpow_natCast _ ⌈β⌉₊]
  gcongr; exacts [by grw [h, l], by linarith, Nat.le_ceil β]

variable [Traces.Inputs] (h : IntegerTraces)
include h

theorem f_pow (g : S.Good p) (f : IsFrobMod p σ) (j : ℕ) :
    ∃ a : ℤ, S.f (σ ^ j) = a ∧ ∀ β, SmallTraces S.ρ β → |(a : ℝ)| ≤ S.r * ((p : ℝ) ^ β) ^ j := by
  obtain ⟨τ, f, i⟩ := f
  rw [f_congr g i]
  by_cases m : τ ^ j ∈ k.fixingSubgroup
  swap; · exact ⟨0, by simp [f_eq_zero m], fun _ _ => by simp only [Int.cast_zero, abs_zero]; positivity⟩
  obtain ⟨𝔭, o, s, -⟩ := Ideals.exists_selects g.prime f (inertia_le g)
  have s : Selects τ (𝔭 1) := by simpa using s 1
  have o := (o _).2 ⟨1, rfl⟩
  obtain ⟨j, rfl⟩ := s.pow_mem.1 m
  obtain ⟨Q, e, b⟩ := h k ℓ S (𝔭 1) ⟨p, g, (Ideals.natCast_mem g.prime).2 o⟩
  have e := e _ s.isFrobAt
  have q : Q.Monic := monic_of_injective (f := Int.castRingHom ℚ_[ℓ]) Int.cast_injective (e ▸ charpoly_monic _)
  have d : Q.natDegree = S.r := by rw [← q.natDegree_map (Int.castRingHom ℚ_[ℓ]), ← e]; simp
  refine ⟨_, .trans (by rw [trace_pow, pow_mul]) (Arithmetic.trace_eq_powerSum q e j), fun β t => ?_⟩
  rw [← Complex.norm_intCast, Arithmetic.cast_powerSum ℂ q]
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (((p : ℝ) ^ β) ^ (degOf (𝔭 1) * j)) ?_).trans_eq ?_)
  · simp only [Multiset.forall_mem_map_iff]
    intro z r
    grw [norm_pow, b β t z r, Ideals.normOf_eq, o, pow_mul, Real.rpow_pow_comm p.cast_nonneg, Nat.cast_pow]
  · simp [IsAlgClosed.card_aroots_eq_natDegree, d]

theorem charpoly_pow {j : ℕ} (g : S.Good p) (f : IsFrobMod p σ) (m : σ ^ j ∈ k.fixingSubgroup) : ∃ Q : ℤ[X],
    (S.ρ ⟨_, m⟩).charpoly = Q.map (Int.castRingHom _) ∧ ∀ β, SmallTraces S.ρ β → ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ ((p : ℝ) ^ β) ^ j :=
  have := g.prime.pos
  exists_poly fun β t => Fractions.charpoly (by positivity) <| .of_int (C := S.r) (by positivity) fun i =>
    (f_pow h g f (j * i)).imp fun a h => by simpa only [trace_pow, pow_mul] using And.intro h.1 (h.2 β t)

theorem induced {I n : Type} [Fintype I] [Fintype n] [DecidableEq n] (γ : I → GalQ) {A : Matrix n n ℚ_[ℓ]} (g : S.Good p) (f : IsFrobMod p σ)
    (t : ∀ j : ℕ, (A ^ j).trace = ∑ i, S.f (γ i * σ ^ j * (γ i)⁻¹)) :
    ∃ Q : ℤ[X], A.charpoly = Q.map (Int.castRingHom _) ∧ ∀ β, SmallTraces S.ρ β → ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ (p : ℝ) ^ β := by
  have := g.prime.pos
  refine exists_poly fun β s => Fractions.charpoly (by positivity) <| .of_int (C := ∑ _ : I, S.r) (by positivity) fun j => ?_
  choose a e l using fun i => f_pow h g (f.conj (γ i)) j
  refine ⟨∑ i, a i, by simp only [t, Int.cast_sum, ← e, conj_pow], ?_⟩
  rw [Int.cast_sum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => l i β s)

theorem integral_of (o : M.IsModuleOfSystem S) (i : M.IsIntegral M.f) : M.Integral := by
  refine ⟨i, ?_⟩
  have := Subgroup.quotient_finite_of_isOpen _ k.fixingSubgroup_isOpen
  have := Fintype.ofFinite (GalQ ⧸ k.fixingSubgroup)
  have := k.fixingSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨d, d0, m⟩ : ∃ d > 0, ∀ σ : GalQ, σ ^ d ∈ k.fixingSubgroup := ⟨k.fixingSubgroup.normalCore.index,
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun σ => Subgroup.normalCore_le _ (Subgroup.pow_index_mem _ σ)⟩
  obtain ⟨β, s⟩ := S.small
  obtain ⟨b, hb⟩ := exists_le_pow 1 β
  let n := Fintype.card (GalQ ⧸ k.fixingSubgroup) * S.r
  refine ⟨max (n * d) (b * d * n + n), fun p g' => ?_⟩
  have g := (Links.coefs_good o).1 g'
  obtain ⟨σ, f⟩ := exists_isFrobenius g.prime
  choose Q e r using fun x : GalQ ⧸ k.fixingSubgroup => charpoly_pow h g (f.mod.conj x.out⁻¹) (m _)
  have q (x) : (Q x).Monic := monic_of_injective (f := Int.castRingHom ℚ_[ℓ]) Int.cast_injective (e x ▸ charpoly_monic _)
  have mo := monic_prod_of_monic .univ Q fun x _ => q x
  have dg : (∏ x, Q x).natDegree = n := by
    simp [natDegree_prod_of_monic _ _ fun x _ => q x, ← (q _).natDegree_map (Int.castRingHom ℚ_[ℓ]), ← e, n]
  refine ⟨expand ℤ d (∏ x, Q x), by rw [natDegree_expand, dg]; exact le_max_left .., fun j => ?_, ?_, fun τ t => ?_⟩
  · rw [coeff_expand d0]
    split_ifs; swap; · simp
    have := coeff_le_of_roots_le (f := algebraMap ℤ ℂ) (B := (p ^ b) ^ d) (j / d) mo (IsAlgClosed.splits _) fun z hz => by
      obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 ((map_prod ..).symm.trans (mem_aroots.1 hz).2)
      grw [r x β s z (mem_aroots.2 ⟨(q x).ne_zero, hx⟩), ← hb p g.prime, one_mul]
    rw [coeff_map, eq_intCast, Complex.norm_intCast, dg] at this
    have l : ((p ^ b) ^ d) ^ (n - j / d) * n.choose (j / d) ≤ p ^ max (n * d) (b * d * n + n) := by
      refine le_trans ?_ (Nat.pow_le_pow_right g.prime.pos (le_max_right ..))
      rw [pow_add, ← pow_mul, ← pow_mul, ← mul_assoc]
      gcongr; exacts [g.prime.pos, Nat.sub_le .., (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_left g.prime.two_le _)]
    exact Int.cast_le.1 (by simpa using this.trans (by exact_mod_cast l : _ ≤ (p : ℝ) ^ max (n * d) (b * d * n + n)) : ((_ : ℤ) : ℝ) ≤ _)
  · rw [← Padic.norm_intCast_lt_one_iff, coeff_expand d0, ite_eq_left (dvd_zero d), Nat.zero_div, coeff_zero_prod, Int.cast_prod, norm_prod]
    exact (Finset.prod_eq_one fun x _ => by
      have := norm_det (S := S) ⟨_, m (x.out⁻¹ * σ * x.out⁻¹⁻¹)⟩
      rw [det_eq_sign_charpoly_coeff, e] at this; simpa using this).not_lt
  · have z : aeval (M.act σ) (expand ℤ d (∏ x, Q x)) = 0 := by
      rw [expand_aeval, ← map_pow]
      refine aeval_eq_zero o fun x => ?_
      rw [← conj_pow]
      exact ⟨m _, aeval_eq_zero_of_dvd_aeval_eq_zero (Finset.dvd_prod_of_mem Q (Finset.mem_univ x))
        (by rw [← aeval_map_algebraMap ℚ_[ℓ], algebraMap_int_eq, ← e, aeval_self_charpoly])⟩
    obtain ⟨c, e⟩ := f.mod.isConj M.act.toMonoidHom g'.unramified g.prime t.mod
    have e (j : ℕ) : M.act τ ^ j * c = c * M.act σ ^ j := (e.pow_right j).eq.symm
    rw [← c.mul_right_eq_zero] at z
    rw [← c.mul_left_eq_zero]
    simpa only [aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, e] using z

theorem isIntegral (o : M.IsModuleOfSystem S) (t : M.t = 0) : M.IsIntegral M.f := by
  obtain ⟨β, s⟩ := S.small
  refine (exists_le_pow S.r β).imp fun C c p σ g f i => ?_
  obtain rfl : i = 0 := Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)
  obtain ⟨a, e, l⟩ := f_pow h ((Links.coefs_good o).1 g) f.mod 1
  rw [pow_one, ← o] at e
  have e : M.form 0 σ ⬝ᵥ M.f = a := Subtype.ext (by simpa using e)
  simpa [Coefs.int, e] using (l β s).trans (by simpa using c p g.prime)

end Traces

theorem IntegerTraces.facts [Traces.Inputs] (h : IntegerTraces) : IntegerFacts := ⟨h, Traces.charpoly_pow h, Traces.f_pow h, Traces.induced h,
  Traces.integral_of h, fun o t => Traces.integral_of h o (Traces.isIntegral h o t)⟩

end GaussianFoundations.SlidingFunctions
