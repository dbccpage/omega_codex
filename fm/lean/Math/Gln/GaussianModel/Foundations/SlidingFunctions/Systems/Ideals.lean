import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Basic

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open GaussianFoundations.Motives GaussianFoundations.Motives.Arithmetic NumberField IsDedekindDomain Module
open scoped Pointwise Classical
variable {𝔓 𝔔 : Ideal (𝓞 Qbar)} {p n m j : ℕ} {σ τ g : GalQ}

def Raises (𝔓 : Ideal (𝓞 Qbar)) (n : ℕ) (σ : GalQ) : Prop := ∀ x, σ • x - x ^ n ∈ 𝔓

theorem raises_iff : Raises 𝔓 n σ ↔ ∀ x, Ideal.Quotient.mk 𝔓 (σ • x) = Ideal.Quotient.mk 𝔓 x ^ n := by simp only [Raises, ← map_pow, Ideal.Quotient.eq]

namespace Raises

theorem pow (h : Raises 𝔓 n σ) (j : ℕ) : Raises 𝔓 (n ^ j) (σ ^ j) := by
  rw [raises_iff] at *
  induction j with
  | zero => simp
  | succ j ih => intro x; rw [pow_succ', mul_smul, h, ih, pow_succ, pow_mul]

theorem conj (h : Raises 𝔓 n σ) (g : GalQ) : Raises (g • 𝔓) n (g * σ * g⁻¹) := conj_mem h g

variable [𝔓.IsPrime]

theorem smul_eq (h : Raises 𝔓 n σ) (z : n ≠ 0) : σ • 𝔓 = 𝔓 := by
  rw [smul_eq_iff_eq_inv_smul]; ext x
  rw [Ideal.mem_inv_pointwise_smul_iff, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, raises_iff.1 h, pow_eq_zero_iff z]

theorem div (h : Raises 𝔓 n σ) (k : Raises 𝔓 n τ) (x) : (σ⁻¹ * τ) • x - x ∈ 𝔓 := by
  rw [raises_iff] at h k
  refine Ideal.Quotient.eq_zero_iff_mem.1 (eq_zero_of_pow_eq_zero (n := n) ?_)
  rw [← h, smul_sub, mul_smul, smul_inv_smul, map_sub, h, k, sub_self]

theorem cyclo {ℓ : ℕ} [l : Fact ℓ.Prime] (h : Raises 𝔓 n σ) (q : p.Prime) (ne : p ≠ ℓ) (m : (p : 𝓞 Qbar) ∈ 𝔓) :
    (cyclotomicCharacter Qbar ℓ σ.toRingEquiv).1 = n := by
  refine PadicInt.ext_of_toZModPow.1 fun j => ?_
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (ℓ ^ j)
  let x := z.toInteger
  have o : x ^ ℓ ^ j = 1 := z.toInteger_isPrimitiveRoot.pow_eq_one
  have : σ • x = x ^ n := by
    have := geom_sum₂_mul (σ • x) (x ^ n) (ℓ ^ j)
    rw [← smul_pow', pow_right_comm x n (ℓ ^ j), o, smul_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero] at this
    refine this.resolve_left fun e => ?_
    have : CharP (𝓞 Qbar ⧸ 𝔓) p := (CharP.charP_iff_prime_eq_zero q).2 (Ideal.Quotient.eq_zero_iff_mem.2 m)
    replace e := congrArg (Ideal.Quotient.mk 𝔓) e
    simp [raises_iff.1 h, geom_sum₂_self, ((IsUnit.of_pow_eq_one o (NeZero.ne _)).map (Ideal.Quotient.mk 𝔓)).ne_zero, CharP.cast_eq_zero_iff _ p,
      Nat.prime_dvd_prime_iff_eq q l.out, ne] at e
  have e := (cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ z.pow_eq_one).symm.trans (show σ ζ = ζ ^ n from congrArg Subtype.val this)
  rw [(z.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← z.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at e
  simpa using e

end Raises

namespace Proof

theorem finite_field {F : Type} [Field F] [Finite F] [CharP F p] (q : p.Prime) (c : Nat.card F = p ^ n) : (∀ j, (∀ x : F, x ^ p ^ j = x) ↔ n ∣ j) ∧
    ∀ {R : Type} [CommRing R] [IsDomain R] (φ ψ : F →+* R), ∃ j, ∀ x, ψ x = φ x ^ p ^ j := by
  have := Fact.mk q
  let _ := ZMod.algebra F p
  let fr := FiniteField.frobeniusAlgHom (ZMod p) F
  have e (j : ℕ) x : (fr ^ j) x = x ^ p ^ j := by rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]
  have d : finrank (ZMod p) F = n := Nat.pow_right_injective q.two_le (by simpa [c] using (natCard_eq_pow_finrank (K := ZMod p) (V := F)).symm)
  refine ⟨fun j => ?_, fun {R} _ _ φ ψ => ?_⟩
  · simp only [← d, ← FiniteField.orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one, AlgHom.ext_iff, ← e]; rfl
  have := charP_of_injective_ringHom φ.injective p
  let _ := ZMod.algebra R p
  let a (φ : F →+* R) : F →ₐ[ZMod p] R := ⟨φ, RingHom.congr_fun (Subsingleton.elim (φ.comp (algebraMap ..)) _)⟩
  obtain ⟨j, h⟩ := (Function.Injective.bijective_of_nat_card_le (f := fun j : Fin (finrank (ZMod p) F) => (a φ).comp (fr ^ j.1))
    (fun i j h => (FiniteField.bijective_frobeniusAlgHom_pow _ F).1 (AlgHom.ext fun x => φ.injective congr($h x)))
    (by simpa using card_algHom_le_finrank (ZMod p) F R)).2 (a ψ)
  exact ⟨j, fun x => by rw [← map_pow, ← e]; exact congr($h x).symm⟩

variable {k : IntermediateField ℚ Qbar} [NumberField k] (𝔭 : HeightOneSpectrum (𝓞 k))
attribute [local instance] Ideal.Quotient.field

theorem residue : (primeOf 𝔭).Prime ∧ 0 < degOf 𝔭 ∧ normOf 𝔭 = primeOf 𝔭 ^ degOf 𝔭 ∧ CharP (𝓞 k ⧸ 𝔭.asIdeal) (primeOf 𝔭) := by
  let _ := Fintype.ofFinite (𝓞 k ⧸ 𝔭.asIdeal)
  obtain ⟨p, c, n, q, e⟩ := FiniteField.card' (𝓞 k ⧸ 𝔭.asIdeal)
  replace e : normOf 𝔭 = p ^ n.1 := (Nat.card_eq_fintype_card (α := 𝓞 k ⧸ 𝔭.asIdeal)).trans e
  rw [degOf, primeOf, e, q.pow_minFac n.2.ne', Nat.log_pow q.one_lt]
  exact ⟨q, n.2, rfl, c⟩

theorem natCast_mem (q : p.Prime) : (p : 𝓞 k) ∈ 𝔭.asIdeal ↔ primeOf 𝔭 = p := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, (residue 𝔭).2.2.2.cast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq (residue 𝔭).1 q]

theorem primeOf_mem (𝔓 : Ideal (𝓞 Qbar)) [𝔓.LiesOver 𝔭.asIdeal] : (primeOf 𝔭 : 𝓞 Qbar) ∈ 𝔓 := by
  simpa using (𝔓.mem_of_liesOver 𝔭.asIdeal _).1 ((natCast_mem 𝔭 (residue 𝔭).1).2 rfl)

theorem exists_over : ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭.asIdeal :=
  (Ideal.exists_maximal_ideal_liesOver_of_isIntegral 𝔭.asIdeal).imp fun _ h => ⟨h.1.isPrime, h.2⟩

variable (k) in
theorem exists_under [𝔓.IsPrime] (q : p.Prime) (m : (p : 𝓞 Qbar) ∈ 𝔓) : ∃ 𝔭 : HeightOneSpectrum (𝓞 k), primeOf 𝔭 = p ∧ 𝔓.LiesOver 𝔭.asIdeal :=
  have : (p : 𝓞 k) ∈ 𝔓.under (𝓞 k) := by simpa [Ideal.mem_under]
  ⟨⟨𝔓.under _, inferInstance, fun e => by simp [e, q.ne_zero] at this⟩, (natCast_mem _ q).1 this, ⟨rfl⟩⟩

theorem mem_idealsOver : 𝔭 ∈ idealsOver k p ↔ primeOf 𝔭 = p := by
  suffices {𝔭 : HeightOneSpectrum (𝓞 k) | primeOf 𝔭 = p}.Finite by simp [idealsOver, this]
  obtain rfl | z := eq_or_ne p 0
  · simp [(residue _).1.ne_zero]
  exact (Ideal.finite_factors (I := .span {(p : 𝓞 k)}) (by simpa)).subset fun 𝔭 e => Ideal.dvd_span_singleton.2 ((natCast_mem 𝔭 (e ▸ (residue 𝔭).1)).2 e)

omit [NumberField k] in
theorem smul_integer (m : g ∈ k.fixingSubgroup) (y : 𝓞 k) : g • algebraMap _ (𝓞 Qbar) y = algebraMap _ _ y := Subtype.ext (m y.1)

omit [NumberField k] in
theorem liesOver_smul (m : g ∈ k.fixingSubgroup) (h : 𝔓.LiesOver 𝔭.asIdeal) : (g • 𝔓).LiesOver 𝔭.asIdeal :=
  ⟨h.1.trans (Ideal.ext fun y => by simp [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_integer (inv_mem m)])⟩

section
variable (𝔓) [𝔓.IsPrime] [𝔓.LiesOver 𝔭.asIdeal]
include 𝔭

theorem exists_raises (h : ∀ y : 𝓞 k, g • algebraMap _ (𝓞 Qbar) y - algebraMap _ _ y ^ primeOf 𝔭 ^ j ∈ 𝔓) :
    ∃ σ ∈ k.fixingSubgroup, Raises 𝔓 (primeOf 𝔭 ^ j) (g * σ) := by
  obtain ⟨ψ, s, e⟩ := exists_pow_hom (residue 𝔭).1 (primeOf_mem 𝔭 𝔓) j
  obtain ⟨σ, m, i⟩ := exists_comp_eq (InfiniteGalois.fixingSubgroup_isClosed k) (φ := (Ideal.Quotient.mk 𝔓).comp (MulSemiringAction.toRingHom _ _ g))
    (Ideal.Quotient.mk_surjective.comp (MulAction.surjective g)) s fun x i => by
      rw [e]; exact Ideal.Quotient.eq.2 (h ⟨⟨x, (InfiniteGalois.fixedField_fixingSubgroup k).le fun g => congrArg Subtype.val (i g g.2)⟩,
        (isIntegral_algebraMap_iff (B := Qbar)).1 x.2⟩)
  exact ⟨σ, m, raises_iff.2 (by simpa [e, mul_smul] using i)⟩

theorem dvd_iff : degOf 𝔭 ∣ j ↔ ∃ σ ∈ k.fixingSubgroup, Raises 𝔓 (primeOf 𝔭 ^ j) σ := by
  obtain ⟨q, -, e, _⟩ := residue 𝔭
  rw [← (finite_field (F := 𝓞 k ⧸ 𝔭.asIdeal) q e).1, Ideal.Quotient.mk_surjective.forall]
  conv_lhs => intro y; rw [eq_comm, ← map_pow, Ideal.Quotient.eq, 𝔓.mem_of_liesOver 𝔭.asIdeal, map_sub, map_pow]
  exact ⟨fun h => by simpa using exists_raises 𝔓 𝔭 (g := 1) (by simpa), fun ⟨σ, m, h⟩ y => by simpa [smul_integer m] using h (algebraMap _ _ y)⟩

theorem exists_raises_mul (h : (g⁻¹ • 𝔓).LiesOver 𝔭.asIdeal) : ∃ j, ∃ σ ∈ k.fixingSubgroup, Raises 𝔓 (primeOf 𝔭 ^ j) (g * σ) := by
  obtain ⟨q, -, e, _⟩ := residue 𝔭
  obtain ⟨j, i⟩ := (finite_field (F := 𝓞 k ⧸ 𝔭.asIdeal) q e).2 (algebraMap _ (𝓞 Qbar ⧸ 𝔓))
    (Ideal.Quotient.lift _ ((Ideal.Quotient.mk 𝔓).comp ((MulSemiringAction.toRingHom _ _ g).comp (algebraMap ..))) fun y m =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_inv_pointwise_smul_iff.1 (h.1.le m)))
  exact ⟨j, exists_raises 𝔓 𝔭 fun y => Ideal.Quotient.eq.1 (i (Ideal.Quotient.mk _ y))⟩

theorem exists_smul_over [𝔔.IsPrime] (h : 𝔔.LiesOver 𝔭.asIdeal) : ∃ σ ∈ k.fixingSubgroup, σ • 𝔓 = 𝔔 := by
  obtain ⟨g, rfl⟩ := exists_smul_prime (residue 𝔭).1 (primeOf_mem 𝔭 𝔓) (primeOf_mem 𝔭 𝔔)
  obtain ⟨j, σ, m, r⟩ := exists_raises_mul 𝔓 𝔭 (g := g⁻¹) (by rwa [inv_inv])
  exact ⟨σ, m, by rw [← inv_smul_eq_iff, ← mul_smul, r.smul_eq (pow_ne_zero _ (residue 𝔭).1.ne_zero)]⟩

theorem selects (h : Raises 𝔓 (primeOf 𝔭) τ) (l : inertia (primeOf 𝔭) ≤ k.fixingSubgroup) : Selects τ 𝔭 := by
  refine ⟨⟨𝔓, ‹_›, primeOf_mem 𝔭 𝔓, h⟩, fun {j} => ?_, 𝔓, ‹_›, ‹_›, (residue 𝔭).2.2.1 ▸ h.pow _⟩
  rw [dvd_iff 𝔓]
  exact ⟨fun m => ⟨_, m, h.pow j⟩, fun ⟨σ, m, r⟩ => (Subgroup.mul_mem_cancel_left _ (inv_mem m)).1 (l (InInertia.mem ⟨𝔓, ‹_›, primeOf_mem 𝔭 𝔓, r.div (h.pow j)⟩))⟩

end

theorem exists_conj {σ τ : k.fixingSubgroup} : IsFrobAt 𝔭 σ → IsFrobAt 𝔭 τ → ∃ g, InInertiaAt 𝔭 ((g * σ * g⁻¹)⁻¹ * τ) := fun ⟨𝔓, _, _, s⟩ ⟨𝔔, q, o, t⟩ => by
  obtain ⟨g, m, rfl⟩ := exists_smul_over 𝔓 𝔭 o
  exact ⟨⟨g, m⟩, _, q, o, (Raises.conj s g).div t⟩

theorem exists_selects (q : p.Prime) (h : IsFrobenius p τ) (l : inertia p ≤ k.fixingSubgroup) : ∃ 𝔭 : GalQ → HeightOneSpectrum (𝓞 k),
    (∀ 𝔮, primeOf 𝔮 = p ↔ ∃ g, 𝔭 g = 𝔮) ∧ (∀ g, Selects (g⁻¹ * τ * g) (𝔭 g)) ∧ ∀ g g', 𝔭 g = 𝔭 g' ↔ ∃ j : ℕ, g⁻¹ * τ ^ j * g' ∈ k.fixingSubgroup := by
  obtain ⟨𝔓, _, m, (h : Raises 𝔓 p τ)⟩ := h
  choose 𝔭 e o using fun g : GalQ => exists_under k q (natCast_mem_smul m g⁻¹)
  have eq {g 𝔮} (h : (g⁻¹ • 𝔓).LiesOver 𝔮.asIdeal) : 𝔭 g = 𝔮 := HeightOneSpectrum.ext ((o g).1.trans h.1.symm)
  refine ⟨𝔭, fun 𝔮 => ⟨?_, fun ⟨g, h⟩ => h ▸ e g⟩, fun g => selects (g⁻¹ • 𝔓) _ (by simpa [e] using h.conj g⁻¹) (by rwa [e]),
    fun g g' => ⟨fun i => ?_, fun ⟨j, i⟩ => eq ?_⟩⟩
  · rintro rfl
    obtain ⟨𝔔, _, i⟩ := exists_over 𝔮
    obtain ⟨g, rfl⟩ := exists_smul_prime q m (primeOf_mem 𝔮 𝔔)
    exact ⟨g⁻¹, eq (by rwa [inv_inv])⟩
  · obtain ⟨j, σ, i, r⟩ := exists_raises_mul (g'⁻¹ • 𝔓) (𝔭 g') (g := g'⁻¹ * g) (by simpa [mul_smul, i] using o g)
    rw [e] at r
    exact ⟨j, by simpa [mul_assoc] using mul_mem i (l (InInertia.mem ⟨_, inferInstance, natCast_mem_smul m _, r.div ((h.pow j).conj _)⟩))⟩
  · simpa [mul_smul, (h.pow j).smul_eq (pow_ne_zero _ q.ne_zero)] using liesOver_smul _ i (o g')

theorem induce_pow {x} (q : p.Prime) (h : IsFrobenius p τ) (l : inertia p ≤ k.fixingSubgroup) (c : x ∈ classes ℂ k.fixingSubgroup) (i : inertia p ≤ kernel x) :
    induce k.fixingSubgroup ⊤ x (τ ^ j) = ∑ 𝔭 ∈ idealsOver k p with degOf 𝔭 ∣ j, degOf 𝔭 * x ((frobAt 𝔭).1 ^ (j / degOf 𝔭)) := by
  obtain ⟨𝔭, e, s, eq⟩ := exists_selects q h l
  have w (g : GalQ) (j : ℕ) : (g⁻¹ * τ * g) ^ j = g⁻¹ * τ ^ j * g := by simpa using conj_pow (a := g⁻¹)
  rw [induce_apply, ← Finset.sum_fiberwise_of_maps_to (g := 𝔭) fun g _ => (mem_idealsOver _).2 ((e _).2 ⟨g, rfl⟩), Finset.sum_filter]
  refine Finset.sum_congr rfl fun 𝔮 m => ?_
  obtain rfl := (mem_idealsOver _).1 m
  rw [← mul_ite_zero, ← nsmul_eq_mul]
  refine (Finset.sum_eq_card_nsmul fun g m => ?_).trans (congrArg (· • _) ?_)
  · have s := (Finset.mem_filter.1 m).2 ▸ s g
    rw [← w]; split_ifs with d
    · obtain ⟨u, 𝔓, _, _, m⟩ := exists_conj 𝔮 (Classical.epsilon_spec ⟨_, s.3⟩) s.3
      conv_lhs => rw [← Nat.mul_div_cancel' d, pow_mul]
      rw [IsGood.apply_pow ⟨q, q.ne_zero, i⟩ (τ := u * frobAt 𝔮 * u.1⁻¹) (InInertia.mem ⟨𝔓, ‹_›, primeOf_mem _ _, m⟩), conj_pow,
        ← c.2 _ (inv_mem u.2), inv_mul_cancel_left]
    · exact c.1 _ (mt s.2.1 d)
  obtain ⟨g, m⟩ := (e 𝔮).1 rfl
  choose r a b using fun j : ℕ => existsUnique_reps (σ := τ ^ j * g) (relIndex_ne_zero k.fixingSubgroup ⊤) trivial
  have mod i j : r i = r j ↔ i ≡ j [MOD degOf 𝔮] := by
    wlog le : i ≤ j generalizing i j
    · rw [eq_comm, Nat.ModEq.comm, this j i (le_of_not_ge le)]
    obtain ⟨j, rfl⟩ := exists_add_of_le le
    rw [Nat.left_modEq_add_iff, ← m, ← (s g).2, w, ← Subgroup.mul_mem_cancel_left _ (a i).2,
      show (r i)⁻¹ * (τ ^ i * g) * (g⁻¹ * τ ^ j * g) = (r i)⁻¹ * (τ ^ (i + j) * g) by group]
    exact ⟨fun e => e ▸ (a _).2, fun h => b _ _ ⟨(a i).1, h⟩⟩
  refine (Finset.card_bij (s := .range _) (fun j _ => r j) (fun j _ => ?_) (fun i u j v e => ((mod i j).1 e).eq_of_lt_of_lt (by simpa using u) (by simpa using v))
    fun g' u => ?_).symm.trans (Finset.card_range _)
  · exact Finset.mem_filter.2 ⟨(a j).1, m ▸ (eq ..).2 ⟨j, (a j).2⟩⟩
  · rw [Finset.mem_filter, ← m, eq] at u
    obtain ⟨u, j, v⟩ := u
    exact ⟨j % degOf 𝔮, Finset.mem_range.2 (Nat.mod_lt _ (residue 𝔮).2.1), ((mod ..).2 (Nat.mod_modEq ..)).trans (b _ _ ⟨u, v⟩).symm⟩

end Proof

open Proof in
instance ideals {k : IntermediateField ℚ Qbar} [NumberField k] : Ideals k where
  prime_primeOf 𝔭 := (residue 𝔭).1
  degOf_pos 𝔭 := (residue 𝔭).2.1
  normOf_eq 𝔭 := (residue 𝔭).2.2.1
  natCast_mem := Proof.natCast_mem _
  mem_idealsOver := mem_idealsOver _
  sum_degOf_le p := by
    obtain e | ⟨𝔭, m⟩ := (idealsOver k p).eq_empty_or_nonempty
    · simp [e]
    have q : p.Prime := by rw [← (mem_idealsOver _).1 m]; exact (residue 𝔭).1
    have : ∏ 𝔭 ∈ idealsOver k p, 𝔭.asIdeal ∣ .span {(p : 𝓞 k)} :=
      Finset.prod_dvd_of_coprime (fun 𝔭 _ 𝔮 _ n => Ideal.isCoprime_of_isMaximal (mt HeightOneSpectrum.ext n))
        fun 𝔭 m => Ideal.dvd_span_singleton.2 ((Proof.natCast_mem 𝔭 q).2 ((mem_idealsOver _).1 m))
    replace := map_dvd Ideal.absNorm this
    have e 𝔭 (m : 𝔭 ∈ idealsOver k p) : 𝔭.asIdeal.absNorm = p ^ degOf 𝔭 := by rw [← (mem_idealsOver _).1 m, ← (residue 𝔭).2.2.1, normOf]
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank,
      Finset.prod_congr rfl e, Finset.prod_pow_eq_pow_sum] at this
    exact (Nat.pow_dvd_pow_iff_le_right q.one_lt).1 this
  isFrobAt_frobAt 𝔭 := by
    obtain ⟨𝔓, _, _⟩ := exists_over 𝔭
    obtain ⟨σ, m, r⟩ := (dvd_iff 𝔓 𝔭).1 dvd_rfl
    exact Classical.epsilon_spec (p := IsFrobAt 𝔭) ⟨⟨σ, m⟩, 𝔓, ‹_›, ‹_›, (residue 𝔭).2.2.1 ▸ r⟩
  isFrobAt_conj := fun ⟨_, _, o, h⟩ g => ⟨_, inferInstance, liesOver_smul _ g.2 o, conj_mem h g.1⟩
  isFrobAt_exists_conj := exists_conj _
  inInertiaAt_inInertia := fun ⟨𝔓, q, _, h⟩ => ⟨𝔓, q, primeOf_mem .., h⟩
  exists_inInertiaAt q := fun ⟨𝔓, i, m, h⟩ => (exists_under k q m).imp fun _ o => ⟨o.1, 𝔓, i, o.2, h⟩
  isFrobAt_exists_pow {𝔭 σ} := fun ⟨𝔓, i, _, h⟩ l => by
    obtain ⟨τ, t⟩ := exists_frobenius_at (residue 𝔭).1 (primeOf_mem 𝔭 𝔓)
    exact ⟨τ, selects 𝔓 𝔭 t l, InInertia.mem ⟨𝔓, i, primeOf_mem .., (Raises.pow t _).div ((residue 𝔭).2.2.1 ▸ h)⟩⟩
  exists_selects := exists_selects
  induce_pow q := fun ⟨τ, h, m⟩ l c i j => ((IsGood.induce ⟨q, q.ne_zero, i⟩).apply_pow m j).trans (induce_pow q h l c i)

variable {k : IntermediateField ℚ Qbar} [NumberField k]

theorem exists_degree_one (q : p.Prime) (h : IsFrobenius p σ) (m : σ ∈ k.fixingSubgroup) : ∃ 𝔭, normOf 𝔭 = p ∧ IsFrobAt 𝔭 ⟨σ, m⟩ := by
  obtain ⟨𝔓, i, a, h⟩ := h
  obtain ⟨𝔭, rfl, o⟩ := Proof.exists_under k q a
  have e := (Proof.residue 𝔭).2.2.1
  rw [Nat.dvd_one.1 ((Proof.dvd_iff 𝔓 𝔭).2 ⟨σ, m, by rwa [pow_one]⟩), pow_one] at e
  exact ⟨𝔭, e, 𝔓, i, o, e ▸ h⟩

theorem isFrobenius_normOf {𝔭} {σ : k.fixingSubgroup} : IsFrobAt 𝔭 σ → IsFrobenius (normOf 𝔭) σ := fun ⟨𝔓, i, _, h⟩ =>
  ⟨𝔓, i, by simpa [normOf] using (𝔓.mem_of_liesOver 𝔭.asIdeal _).1 𝔭.asIdeal.absNorm_mem, h⟩

end GaussianFoundations.SlidingFunctions.Systems
