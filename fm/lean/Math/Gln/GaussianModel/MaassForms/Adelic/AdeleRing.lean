import Mathlib

noncomputable section
namespace Maass.Adelic
open Filter Topology
open scoped RestrictedProduct
variable (ℓ : ℕ)

abbrev Away := {p : ℕ // p.Prime ∧ p ≠ ℓ}
instance instFactPrimeValNatAndNe (p : Away ℓ) : Fact p.1.Prime := ⟨p.2.1⟩

instance instFactForallIsOpenPadicValNatAndPrimeNeCoeSubringSubring : Fact (∀ p : Away ℓ, IsOpen (PadicInt.subring p : Set ℚ_[p])) := ⟨fun p => by
  convert IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero; ext; simp⟩
instance instCompactSpaceSubtypePadicValNatAndPrimeNeMemSubringSubring (p : Away ℓ) : CompactSpace (PadicInt.subring p) := inferInstanceAs (CompactSpace ℤ_[p])

def Af : Type := Πʳ p : Away ℓ, [ℚ_[p], PadicInt.subring p]
deriving CommRing, TopologicalSpace, IsTopologicalRing, T2Space, LocallyCompactSpace

abbrev 𝔸 := ℝ × Af ℓ

variable {ℓ}

def ev (p : Away ℓ) : Af ℓ →+* ℚ_[p] := RestrictedProduct.evalRingHom (fun p : Away ℓ => ℚ_[p]) p
def Af.mk (x : ∀ p : Away ℓ, ℚ_[p]) (h : ∀ᶠ p in cofinite, ‖x p‖ ≤ 1) : Af ℓ := ⟨x, h⟩

@[simp] theorem ev_mk (x h) (p : Away ℓ) : ev p (.mk x h) = x p := rfl
@[ext] theorem Af.ext {x y : Af ℓ} (h : ∀ p, ev p x = ev p y) : x = y := Subtype.ext (funext h)
theorem Af.eventually (x : Af ℓ) : ∀ᶠ p in cofinite, ‖ev p x‖ ≤ 1 := x.2
@[fun_prop] theorem continuous_ev (p : Away ℓ) : Continuous (ev p) := RestrictedProduct.continuous_eval p

theorem eventually_norm_natCast {n : ℕ} (h : n ≠ 0) : ∀ᶠ p : Away ℓ in cofinite, ‖(n : ℚ_[p])‖ = 1 := by
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop n)] with p hp
  exact Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_of_lt_prime h hp p.2.1)

theorem eventually_norm_ratCast {q : ℚ} (h : q ≠ 0) : ∀ᶠ p : Away ℓ in cofinite, ‖(q : ℚ_[p])‖ = 1 := by
  filter_upwards [eventually_norm_natCast q.den_nz, eventually_norm_natCast (n := q.num.natAbs) (by simpa)] with p a b
  rw [Rat.cast_def, norm_div, a, div_one, ← b, norm_natAbs]

instance : Algebra ℚ (Af ℓ) := RingHom.toAlgebra
  { toFun q := .mk (fun _ => q) (by
      obtain rfl | h := eq_or_ne q 0
      · simp
      · exact (eventually_norm_ratCast h).mono fun _ => le_of_eq)
    map_one' := by ext; simp
    map_mul' _ _ := by ext; simp
    map_zero' := by ext; simp
    map_add' _ _ := by ext; simp }

@[simp] theorem ev_algebraMap (p : Away ℓ) (q : ℚ) : ev p (algebraMap ℚ _ q) = q := rfl
@[simp] theorem ev_smul (p : Away ℓ) (q : ℚ) (x) : ev p (q • x) = q * ev p x := rfl

instance : Infinite (Away ℓ) := (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton ℓ)).to_subtype
instance : Nontrivial (Af ℓ) := (ev (Classical.arbitrary _)).domain_nontrivial
instance : CharZero (Af ℓ) := (ev (Classical.arbitrary _)).charZero
instance : ContinuousConstSMul ℚ (Af ℓ) := ⟨fun q => continuous_const_mul (algebraMap ℚ (Af ℓ) q)⟩
instance : MeasurableSpace (Af ℓ) := borel _
instance : BorelSpace (Af ℓ) := ⟨rfl⟩

variable (ℓ) in
def box (M : ℚ) : AddSubgroup (Af ℓ) where
  carrier := {x | ∀ p : Away ℓ, ‖ev p x‖ ≤ ‖(M : ℚ_[p])‖}
  zero_mem' p := by simp only [map_zero, norm_zero, norm_nonneg]
  add_mem' a b p := by rw [map_add]; exact (Padic.nonarchimedean _ _).trans (max_le (a p) (b p))
  neg_mem' a p := by rw [map_neg, norm_neg]; exact a p

variable {M M' : ℚ} {x y : Af ℓ}
theorem mem_box : x ∈ box ℓ M ↔ ∀ p : Away ℓ, ‖ev p x‖ ≤ ‖(M : ℚ_[p])‖ := .rfl
theorem mem_box_one : x ∈ box ℓ 1 ↔ ∀ p, ‖ev p x‖ ≤ 1 := by simp only [mem_box, Rat.cast_one, norm_one]
@[simp] theorem self_mem_box : algebraMap ℚ _ M ∈ box ℓ M := fun _ => le_rfl
theorem mul_mem_box (a : x ∈ box ℓ M) (b : y ∈ box ℓ M') : x * y ∈ box ℓ (M * M') := fun p => by
  simp only [map_mul, Rat.cast_mul, norm_mul]; gcongr; exacts [a p, b p]

variable (ℓ) in
def Zhat : Subring (Af ℓ) where
  __ := box ℓ 1
  one_mem' := mem_box_one.2 (by simp)
  mul_mem' a b := by simpa using mul_mem_box (M := 1) (M' := 1) a b

theorem mem_Zhat : x ∈ Zhat ℓ ↔ x ∈ box ℓ 1 := .rfl
theorem Zhat_mul (a : x ∈ Zhat ℓ) (b : y ∈ box ℓ M) : x * y ∈ box ℓ M := by simpa using mul_mem_box a b
theorem mul_Zhat (a : x ∈ box ℓ M) (b : y ∈ Zhat ℓ) : x * y ∈ box ℓ M := mul_comm y x ▸ Zhat_mul b a

theorem mem_box_iff (h : M ≠ 0) : x ∈ box ℓ M ↔ M⁻¹ • x ∈ Zhat ℓ := by
  simp only [mem_Zhat, mem_box, ev_smul, Rat.cast_inv, norm_mul, norm_inv, Rat.cast_one, norm_one]
  exact forall_congr' fun p => (inv_mul_le_one₀ (norm_pos_iff.2 (Rat.cast_ne_zero.2 h))).symm

theorem box_anti {m n : ℕ} (h : m ∣ n) : box ℓ n ≤ box ℓ m := fun x a p => (a p).trans <| by
  obtain ⟨k, rfl⟩ := h
  push_cast; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ k)

theorem box_le_Zhat {n : ℕ} (h : x ∈ box ℓ n) : x ∈ Zhat ℓ := box_anti (one_dvd n) h

def Af.ofInt (x : ∀ p : Away ℓ, ℤ_[p]) : Af ℓ := .mk (fun p => x p) (.of_forall fun p => (x p).2)

@[simp] theorem ev_ofInt (x) (p : Away ℓ) : ev p (.ofInt x) = x p := rfl
theorem isOpenEmbedding_ofInt : IsOpenEmbedding (Af.ofInt (ℓ := ℓ)) :=
  RestrictedProduct.isOpenEmbedding_structureMap (A := fun p : Away ℓ => (PadicInt.subring p : Set ℚ_[p])) Fact.out
theorem range_ofInt : Set.range Af.ofInt = (Zhat ℓ : Set (Af ℓ)) :=
  Set.ext fun x => ⟨fun ⟨y, e⟩ => e ▸ mem_box_one.2 fun p => (y p).2, fun h => ⟨fun p => ⟨_, mem_box_one.1 h p⟩, rfl⟩⟩
theorem isOpen_Zhat : IsOpen (Zhat ℓ : Set (Af ℓ)) := range_ofInt ▸ isOpenEmbedding_ofInt.isOpen_range
theorem isCompact_Zhat : IsCompact (Zhat ℓ : Set (Af ℓ)) := range_ofInt ▸ isCompact_range isOpenEmbedding_ofInt.continuous

theorem coe_box (h : M ≠ 0) : (box ℓ M : Set (Af ℓ)) = Homeomorph.smulOfNeZero M⁻¹ (inv_ne_zero h) ⁻¹' Zhat ℓ := Set.ext fun _ => mem_box_iff h
theorem isOpen_box (h : M ≠ 0) : IsOpen (box ℓ M : Set (Af ℓ)) := by rw [coe_box h, Homeomorph.isOpen_preimage]; exact isOpen_Zhat
theorem isCompact_box (h : M ≠ 0) : IsCompact (box ℓ M : Set (Af ℓ)) := by rw [coe_box h, Homeomorph.isCompact_preimage]; exact isCompact_Zhat

theorem exists_small [Fact ℓ.Prime] (s : Finset (Away ℓ)) (ε : Away ℓ → ℝ) (h : ∀ p, 0 < ε p) :
    ∃ n : ℕ, ¬ℓ ∣ n ∧ (∀ p ∈ s, ‖(n : ℚ_[p])‖ < ε p) ∧ ∀ p ∉ s, ‖(n : ℚ_[p])‖ = 1 := by
  induction s using Finset.induction with
  | empty => exact ⟨1, (Fact.out : ℓ.Prime).not_dvd_one, by simp, by simp⟩
  | insert p s m ih =>
    obtain ⟨n, a, b, c⟩ := ih
    obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one (h p) (Padic.norm_p_lt_one (p := p))
    have e (q : Away ℓ) (h : q ≠ p) : ‖((n * p ^ k : ℕ) : ℚ_[q])‖ = ‖(n : ℚ_[q])‖ := by
      simp [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes q.2.1 p.2.1).2 (Subtype.coe_ne_coe.2 h))]
    have P : ℓ.Prime := Fact.out
    refine ⟨n * p ^ k, P.not_dvd_mul a fun d => p.2.2 ((Nat.prime_dvd_prime_iff_eq P p.2.1).1 (P.dvd_of_dvd_pow d)).symm, ?_, fun q h => ?_⟩
    · refine Finset.forall_mem_insert .. |>.2 ⟨?_, fun q h => (e q (by grind)).trans_lt (b q h)⟩
      rwa [Nat.cast_mul, norm_mul, c p m, one_mul, Nat.cast_pow, norm_pow]
    · rw [e q (by grind), c q (by grind)]

theorem exists_box_subset [Fact ℓ.Prime] {s : Set (Af ℓ)} (h : s ∈ 𝓝 0) : ∃ n : ℕ, ¬ℓ ∣ n ∧ ↑(box ℓ n) ⊆ s := by
  have := isOpenEmbedding_ofInt.continuous.tendsto' 0 0 (by ext; simp) h
  rw [mem_map, nhds_pi, mem_pi'] at this
  obtain ⟨I, t, a, b⟩ := this
  choose ε e l using fun p => Metric.mem_nhds_iff.1 (a p)
  obtain ⟨n, c, d, -⟩ := exists_small I ε e
  refine ⟨n, c, fun x m => ?_⟩
  obtain ⟨y, rfl⟩ := range_ofInt.ge (box_le_Zhat m)
  exact b fun p i => l p (mem_ball_zero_iff.2 ((m p).trans_lt (by simpa using d p i)))

theorem exists_mul_mem [Fact ℓ.Prime] (x : Af ℓ) : ∃ n : ℕ, ¬ℓ ∣ n ∧ n * x ∈ Zhat ℓ :=
  (exists_box_subset ((continuous_mul_const x).tendsto' 0 0 (zero_mul x) (isOpen_Zhat.mem_nhds (zero_mem _)))).imp fun n h =>
    ⟨h.1, by simpa using h.2 self_mem_box⟩

instance [Fact ℓ.Prime] : SecondCountableTopology (Af ℓ) := by
  let f (q : {q : ℚ // q ≠ 0}) := Homeomorph.smulOfNeZero q.1 q.2 ∘ Af.ofInt (ℓ := ℓ)
  have o q : IsOpenEmbedding (f q) := (Homeomorph.isOpenEmbedding _).comp isOpenEmbedding_ofInt
  have _i q : SecondCountableTopology (Set.range (f q)) := (o q).toHomeomorph.symm.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (fun q => (o q).isOpen_range) (Set.iUnion_eq_univ_iff.2 fun x => ?_)
  obtain ⟨n, a, b⟩ := exists_mul_mem x
  obtain ⟨y, e⟩ := range_ofInt.ge b
  have z : n ≠ 0 := by rintro rfl; simp at a
  exact ⟨⟨(n : ℚ)⁻¹, by simpa⟩, y, by ext; simp [f, e, z]⟩

end Maass.Adelic
