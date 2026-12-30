import Mathlib

open Polynomial

namespace FontaineMazurTheory.DeRham.Kummer

variable {G R Q : Type} [Group G] [CommRing R] [CommRing Q] [MulSemiringAction G R]

variable (R) in
def invariants (J : Subgroup G) : Subring R where
  carrier := {a | ∀ g ∈ J, g • a = a}
  one_mem' := by simp
  zero_mem' := by simp
  mul_mem' ha hb g hg := by rw [smul_mul', ha g hg, hb g hg]
  add_mem' ha hb g hg := by rw [smul_add, ha g hg, hb g hg]
  neg_mem' ha g hg := by rw [smul_neg, ha g hg]

variable {J : Subgroup G}

theorem smul_eval₂_invariants {g : G} (hg : g ∈ J) (P : (invariants R J)[X]) (a : R) :
    g • P.eval₂ (Subring.subtype _) a = P.eval₂ (Subring.subtype _) (g • a) := by
  refine (hom_eval₂ P _ (MulSemiringAction.toRingHom G R g) a).trans ?_
  congr 1
  exact RingHom.ext fun b => b.2 g hg

theorem exists_map_invariants {P : R[X]} (h : ∀ g ∈ J, ∀ i, g • P.coeff i = P.coeff i) :
    ∃ P' : (invariants R J)[X], P'.map (Subring.subtype _) = P :=
  (mem_lifts _).1 <| (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, fun g hg => h g hg i⟩, rfl⟩

theorem exists_map_invariants' {P : R[X]} (h : ∀ g ∈ J, P.map (MulSemiringAction.toRingHom G R g) = P) :
    ∃ P' : (invariants R J)[X], P'.map (Subring.subtype _) = P :=
  exists_map_invariants fun g hg i => by simpa using congrArg (coeff · i) (h g hg)

theorem smul_mem_orbit_iff {α : Type} [MulAction G α] {a b : α} {g : G} (hg : g ∈ J) :
    (∃ k ∈ J, k • a = b) ↔ ∃ k ∈ J, k • a = g • b :=
  ⟨fun ⟨k, hk, e⟩ => ⟨g * k, mul_mem hg hk, by rw [mul_smul, e]⟩,
    fun ⟨k, hk, e⟩ => ⟨g⁻¹ * k, mul_mem (inv_mem hg) hk, by rw [mul_smul, e, inv_smul_smul]⟩⟩

variable [IsDomain R]

structure IsOrbitPoly (π : R) (τ : (invariants R J)[X]) (d : R) : Prop where
  monic : τ.Monic
  root : τ.eval₂ (Subring.subtype _) π = 0
  dvd : ∀ P, P.eval₂ (Subring.subtype _) π = 0 → τ ∣ P
  derivative_eq : τ.derivative.eval₂ (Subring.subtype _) π = d
  ne_zero : d ≠ 0
  sub_dvd : ∀ g ∈ J, g • π ≠ π → π - g • π ∣ d
  exists_eq : ∀ z : R, (∀ g ∈ J, g • π = π → g • z = z) →
    ∃ P : (invariants R J)[X], P.eval₂ (Subring.subtype _) π = d * z

variable (J) in
theorem exists_isOrbitPoly (fin : ∀ a : R, (Set.range fun g : G => g • a).Finite) (π : R) :
    ∃ (τ : (invariants R J)[X]) (d : R), IsOrbitPoly π τ d := by
  classical
  obtain ⟨s, hs⟩ := ((fin π).subset (t := {y | ∃ g ∈ J, g • π = y}) fun _ ⟨g, _, e⟩ => ⟨g, e⟩).exists_finset
  have self : π ∈ s := (hs _).2 ⟨1, one_mem _, one_smul ..⟩
  have stable {g} (hg : g ∈ J) (y) : y ∈ s ↔ g • y ∈ s := by rw [hs, hs]; exact smul_mem_orbit_iff hg
  obtain ⟨τ, e⟩ := exists_map_invariants' (J := J) (P := ∏ y ∈ s, (X - C y)) fun g hg => by
    rw [Polynomial.map_prod]
    exact Finset.prod_equiv (MulAction.toPerm g) (stable hg) (by simp)
  have monic : τ.Monic := monic_of_injective (Subring.subtype_injective _) (e ▸ monic_prod_X_sub_C _ _)
  refine ⟨τ, ∏ y ∈ s.erase π, (π - y), monic, ?_, fun P hP => ?_, ?_, ?_, fun g hg ne => ?_, fun z hz => ?_⟩
  · rw [← eval_map, e, eval_prod]
    exact Finset.prod_eq_zero self (by simp)
  · rw [← map_dvd_map _ (Subring.subtype_injective _) monic, e]
    by_cases zero : P.map (Subring.subtype _) = 0
    · simp [zero]
    refine (Multiset.prod_X_sub_C_dvd_iff_le_roots zero _).2 ((Multiset.le_iff_subset s.2).2 fun y hy => ?_)
    obtain ⟨g, hg, rfl⟩ := (hs y).1 hy
    rw [mem_roots zero, IsRoot, eval_map, ← smul_eval₂_invariants hg, hP, smul_zero]
  · rw [← eval_map, ← derivative_map, e]
    exact eval_multiset_prod_X_sub_C_derivative self
  · exact Finset.prod_ne_zero_iff.2 fun y hy => sub_ne_zero.2 (Finset.ne_of_mem_erase hy).symm
  · exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨ne, (stable hg _).1 self⟩)
  obtain ⟨t, ht⟩ := (((fin π).prod (fin z)).subset (t := {y | ∃ g ∈ J, g • (π, z) = y})
    fun _ ⟨g, _, e⟩ => e ▸ ⟨⟨g, rfl⟩, g, rfl⟩).exists_finset
  obtain ⟨P, e⟩ := exists_map_invariants' (J := J)
      (P := ∑ p ∈ t, (∏ y ∈ s.erase p.1, (X - C y)) * C p.2) fun g hg => by
    rw [Polynomial.map_sum]
    refine Finset.sum_equiv (MulAction.toPerm g) (fun _ => by rw [ht, ht]; exact smul_mem_orbit_iff hg)
      fun p _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_prod, map_C]
    congr 1
    exact Finset.prod_equiv (MulAction.toPerm g) (by simp [← stable hg]) (by simp)
  refine ⟨P, ?_⟩
  rw [← eval_map, e, eval_finsetSum, Finset.sum_eq_single_of_mem (π, z) ((ht _).2 ⟨1, one_mem _, one_smul ..⟩)]
  · simp [eval_prod]
  intro p hp ne
  obtain ⟨g, hg, rfl⟩ := (ht p).1 hp
  rw [eval_mul, eval_prod, Finset.prod_eq_zero (i := π) (Finset.mem_erase.2 ⟨fun h => ?_, self⟩) (by simp),
    zero_mul]
  exact ne (Prod.ext h.symm (hz g hg h.symm))

omit [IsDomain R]

theorem exists_extension_of_root {A B : Subring R} (le : A ≤ B) (π : B)
    (gen : ∀ b ∈ B, ∃ P : A[X], P.eval₂ A.subtype π = b) {τ : A[X]}
    (dvd : ∀ P, P.eval₂ A.subtype π = 0 → τ ∣ P) (f : A →+* Q) {c : Q} (root : τ.eval₂ f c = 0) :
    ∃ g : B →+* Q, (∀ a, g (Subring.inclusion le a) = f a) ∧ g π = c := by
  let φ := eval₂RingHom (Subring.inclusion le) π
  have coe (P) : (φ P : R) = P.eval₂ A.subtype π := hom_eval₂ P _ B.subtype _
  have surj : Function.Surjective φ := fun b => (gen b b.2).imp fun P h => Subtype.ext ((coe P).trans h)
  have ker : RingHom.ker φ ≤ RingHom.ker (eval₂RingHom f c) := fun P hP =>
    eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (dvd P ((coe P).symm.trans (congrArg Subtype.val hP))) root
  obtain ⟨g, hg⟩ : ∃ g : B →+* Q, ∀ P, g (φ P) = P.eval₂ f c :=
    ⟨φ.liftOfSurjective surj ⟨_, ker⟩, fun P => φ.liftOfRightInverse_comp_apply _ _ _ P⟩
  exact ⟨g, fun a => by simpa [φ] using hg (C a), by simpa [φ] using hg X⟩

theorem exists_extension_of_chain {A : ℕ → Subring R} (mono : Monotone A) (cover : ∀ a, ∃ n, a ∈ A n)
    (step : ∀ n (f : A n →+* Q), ∃ g : A (n + 1) →+* Q, ∀ a, g (Subring.inclusion (mono n.le_succ) a) = f a)
    (f : A 0 →+* Q) : ∃ g : R →+* Q, ∀ a : A 0, g a = f a := by
  choose next eq using step
  choose N hN using cover
  let F (n) : A n →+* Q := Nat.rec f next n
  have up {m n} (le : m ≤ n) (a : A m) : F n ⟨a, mono le a.2⟩ = F m a := by
    induction n, le using Nat.le_induction with
    | base => rfl
    | succ n le ih => exact (eq n (F n) ⟨a, _⟩).trans ih
  let g (a : R) : Q := F (N a) ⟨a, hN a⟩
  have key {n} (a : A n) : g a = F n a := (up (le_max_left (N a) n) _).symm.trans (up (le_max_right ..) a)
  have both (a b : R) : ∃ (n : ℕ) (a' b' : A n), a'.1 = a ∧ b'.1 = b :=
    ⟨max (N a) (N b), ⟨a, mono (le_max_left ..) (hN a)⟩, ⟨b, mono (le_max_right ..) (hN b)⟩, rfl, rfl⟩
  refine ⟨.mk' ⟨⟨g, (key (1 : A 0)).trans (map_one _)⟩, fun a b => ?_⟩ fun a b => ?_, key⟩ <;>
    obtain ⟨n, a, b, rfl, rfl⟩ := both a b
  · exact (key (a * b)).trans (by rw [map_mul, ← key, ← key])
  · exact (key (a + b)).trans (by rw [map_add, ← key, ← key]; rfl)

end FontaineMazurTheory.DeRham.Kummer
