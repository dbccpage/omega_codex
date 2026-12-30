import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Degree
import Gln.Reciprocity.FontaineMazur.Character.Galois.Inertia

open NumberField Polynomial Filter Topology

namespace FontaineMazurTheory.Local.Groups

theorem root_eq_of_sub_mem {R : Type*} [CommRing R] [IsDomain R] {I : Ideal R} {P : R[X]} {x y : R} (hx : P.eval x = 0)
    (hy : P.eval y = 0) (simple : P.derivative.eval x ∉ I) (h : y - x ∈ I) : y = x := by
  obtain ⟨k, e⟩ := P.binomExpansion x (y - x)
  rw [add_sub_cancel, hx, hy] at e
  by_contra ne
  have : P.derivative.eval x = -k * (y - x) := mul_right_cancel₀ (sub_ne_zero.2 ne) (by linear_combination -e)
  exact simple (this ▸ I.mul_mem_left _ h)

variable {Ω : Type} [Field Ω] [CharZero Ω] {q : ℕ} {P : ℤ[X]}

theorem splits_of_monic [IsAlgClosed Ω] {P : (𝓞 Ω)[X]} (monic : P.Monic) : P.Splits :=
  .of_splits_map_of_injective (i := algebraMap (𝓞 Ω) Ω) RingOfIntegers.coe_injective (IsAlgClosed.splits _) fun a ha =>
    ⟨⟨a, isIntegral_trans (R := ℤ) (A := 𝓞 Ω) a ⟨P, monic, by rw [← eval_map]; exact isRoot_of_mem_roots ha⟩⟩, rfl⟩

theorem aeval_smul_eq_zero {x : 𝓞 Ω} (h : aeval x P = 0) (g : Gal(Ω/ℚ)) : aeval (g • x) P = 0 := by
  rw [aeval_smul, h, smul_zero]

theorem smul_root_of_mem_inertia (hq : q.Prime) (separable : (P.map (Int.castRingHom (ZMod q))).Separable)
    {𝔔 : Ideal (𝓞 Ω)} [𝔔.IsPrime] (mem : (q : 𝓞 Ω) ∈ 𝔔) {g : Gal(Ω/ℚ)} (inert : g ∈ 𝔔.inertia Gal(Ω/ℚ)) {x : 𝓞 Ω}
    (root : aeval x P = 0) : g • x = x := by
  have : CharP (𝓞 Ω ⧸ 𝔔) q := (CharP.charP_iff_prime_eq_zero hq).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 mem)
  have reduce (P : ℤ[X]) : (P.map (Int.castRingHom (ZMod q))).eval₂ (ZMod.castHom dvd_rfl (𝓞 Ω ⧸ 𝔔))
      (Ideal.Quotient.mk 𝔔 x) = Ideal.Quotient.mk 𝔔 (aeval x P) := by
    rw [eval₂_map, aeval_def, hom_eval₂]
    congr 1
    exact RingHom.ext_int ..
  have simple := separable.eval₂_derivative_ne_zero _ ((reduce P).trans (by rw [root, map_zero]))
  rw [derivative_map, reduce, Ne, Ideal.Quotient.eq_zero_iff_mem] at simple
  exact root_eq_of_sub_mem (I := 𝔔) (P := P.map (algebraMap ℤ (𝓞 Ω))) (by rwa [eval_map_algebraMap])
    (by rw [eval_map_algebraMap, aeval_smul_eq_zero root]) (by rwa [derivative_map, eval_map_algebraMap]) (inert x)

variable [IsGalois ℚ Ω]

theorem eventually_smul_eq {s : Set (𝓞 Ω)} (finite : s.Finite) : ∀ᶠ g : Gal(Ω/ℚ) in 𝓝 1, ∀ x ∈ s, g • x = x :=
  finite.eventually_all.2 fun x _ => mem_of_superset
    ((stabilizer_isOpen_of_isIntegral (K := ℚ) (x : Ω)).mem_nhds (Subgroup.one_mem _)) fun _ h => RingOfIntegers.ext h

theorem exists_level_fixing {s : Set (𝓞 Ω)} (finite : s.Finite) : ∃ N : Level Ω, ∀ g ∈ N, ∀ x ∈ s, g • x = x := by
  obtain ⟨F, _, _, _, _, sub⟩ := Character.exists_field_ker_subset (eventually_smul_eq finite)
  exact ⟨.ofField Ω F, fun _ h => sub h⟩

variable (Ω) in
theorem exists_level_roots (hq : q.Prime) (monic : P.Monic) (separable : (P.map (Int.castRingHom (ZMod q))).Separable) :
    ∃ N : Level Ω, (∀ g, g ∈ N ↔ ∀ x : 𝓞 Ω, aeval x P = 0 → g • x = x) ∧
      ∀ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal → (q : 𝓞 Ω) ∈ 𝔔 → 𝔔.inertia Gal(Ω/ℚ) ≤ N.toSubgroup := by
  let H := fixingSubgroup Gal(Ω/ℚ) {x : 𝓞 Ω | aeval x P = 0}
  have iff (g) : g ∈ H ↔ ∀ x : 𝓞 Ω, aeval x P = 0 → g • x = x := mem_fixingSubgroup_iff _
  have finite : {x : 𝓞 Ω | aeval x P = 0}.Finite := (P.rootSet_finite (𝓞 Ω)).subset fun _ h => mem_rootSet.2 ⟨monic.ne_zero, h⟩
  refine ⟨⟨⟨H, H.isOpen_of_mem_nhds ((eventually_smul_eq finite).mono fun g => (iff g).2)⟩,
    ⟨fun n hn g => (iff _).2 fun x hx => ?_⟩⟩, iff,
    fun 𝔔 _ mem g inert => (iff g).2 fun _ => smul_root_of_mem_inertia hq separable mem inert⟩
  rw [mul_smul, mul_smul, (iff n).1 hn _ (aeval_smul_eq_zero hx _), smul_inv_smul]

theorem notMem_ramified_iff (hq : q.Prime) (N : Level Ω) : q ∉ Primes.ramified N.Fixed ↔
    ∀ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal → (q : 𝓞 Ω) ∈ 𝔔 → 𝔔.inertia Gal(Ω/ℚ) ≤ N.toSubgroup := by
  have iff {bad} : Character.inertiaOutside Ω bad ≤ N.toSubgroup ↔ Primes.ramified N.Fixed ⊆ bad := by
    rw [← Character.inertiaOutside_le_ker_iff (Ω := Ω) N.Fixed, N.ker_res]
  have good {p : ℕ} (hp : p.Prime) (h : p ∉ Primes.ramified N.Fixed) (𝔔 : Ideal (𝓞 Ω)) (max : 𝔔.IsMaximal) (mem : (p : 𝓞 Ω) ∈ 𝔔) :=
    (Character.inertia_le_inertiaOutside h hp max mem).trans (iff.2 subset_rfl)
  refine ⟨good hq, fun h bad => Finset.notMem_erase q (Primes.ramified N.Fixed) (iff.1 ?_ bad)⟩
  refine Character.inertiaOutside_le_of_isClosed N.toOpenSubgroup.isClosed fun p out hp => ?_
  obtain rfl | ne := eq_or_ne p q
  exacts [h, good hp fun m => out (Finset.mem_erase.2 ⟨ne, m⟩)]

end FontaineMazurTheory.Local.Groups
