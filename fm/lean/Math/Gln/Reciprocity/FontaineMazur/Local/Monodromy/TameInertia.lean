import Gln.Reciprocity.FontaineMazur.Character.Galois.Inertia

open NumberField Filter Topology

namespace FontaineMazurTheory.Local.Monodromy

section Ring

variable {R G : Type} [CommRing R] [Group G] [MulSemiringAction G R] {𝔓 : Ideal R} {σ σ' τ : G} {Q Q' q : ℕ}

def Raises (𝔓 : Ideal R) (σ : G) (Q : ℕ) : Prop := ∀ x : R, σ • x - x ^ Q ∈ 𝔓

theorem raises_iff : Raises 𝔓 σ Q ↔ ∀ x : R, Ideal.Quotient.mk 𝔓 (σ • x) = Ideal.Quotient.mk 𝔓 x ^ Q := by
  simp only [Raises, ← map_pow, Ideal.Quotient.eq]

theorem raises_one : Raises 𝔓 τ 1 ↔ τ ∈ 𝔓.inertia G := by simp only [Raises, pow_one]; rfl

theorem Raises.mul (h : Raises 𝔓 σ Q) (h' : Raises 𝔓 σ' Q') : Raises 𝔓 (σ * σ') (Q * Q') :=
  raises_iff.2 fun x => by rw [mul_smul, raises_iff.1 h, raises_iff.1 h', pow_mul']

theorem Raises.pow (h : Raises 𝔓 σ Q) : ∀ m : ℕ, Raises 𝔓 (σ ^ m) (Q ^ m)
  | 0 => by simp [Raises]
  | m + 1 => by simpa only [pow_succ] using (h.pow m).mul h

theorem Raises.mul_inv_mem (h : Raises 𝔓 σ Q) (h' : Raises 𝔓 σ' Q) : σ * σ'⁻¹ ∈ 𝔓.inertia G := fun x => by
  simpa [mul_smul] using sub_mem (h (σ'⁻¹ • x)) (h' (σ'⁻¹ • x))

theorem Raises.conj_mem (h : Raises 𝔓 σ Q) (hτ : τ ∈ 𝔓.inertia G) : σ * τ * σ⁻¹ ∈ 𝔓.inertia G :=
  (h.mul (raises_one.2 hτ)).mul_inv_mem (by rwa [mul_one])

theorem Raises.smul_mem_iff [𝔓.IsPrime] (h : Raises 𝔓 σ Q) (hQ : Q ≠ 0) {x : R} : σ • x ∈ 𝔓 ↔ x ∈ 𝔓 := by
  simp only [← Ideal.Quotient.eq_zero_iff_mem, raises_iff.1 h, pow_eq_zero_iff hQ]

theorem Raises.smul_mem_sq [𝔓.IsPrime] (h : Raises 𝔓 σ Q) (hQ : Q ≠ 0) {x : R} (hx : x ∈ 𝔓 * 𝔓) :
    σ • x ∈ 𝔓 * 𝔓 :=
  Submodule.mul_induction_on hx
    (fun a ha b hb => by
      rw [smul_mul']; exact Ideal.mul_mem_mul ((h.smul_mem_iff hQ).2 ha) ((h.smul_mem_iff hQ).2 hb))
    fun a b ha hb => by rw [smul_add]; exact add_mem ha hb

theorem smul_sub_mem_pow_succ [𝔓.IsPrime] (hτ : τ ∈ 𝔓.inertia G) (wild : ∀ x ∈ 𝔓, τ • x - x ∈ 𝔓 * 𝔓) :
    ∀ n, ∀ x ∈ 𝔓 ^ n, τ • x - x ∈ 𝔓 ^ (n + 1)
  | 0, x, _ => by simpa using hτ x
  | n + 1, x, hx => by
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [show τ • (a * b) - a * b = (τ • a - a) * τ • b + a * (τ • b - b) by rw [smul_mul']; ring, pow_succ]
      refine add_mem (Ideal.mul_mem_mul (smul_sub_mem_pow_succ hτ wild n a ha)
        (((raises_one.2 hτ).smul_mem_iff one_ne_zero).2 hb)) ?_
      rw [pow_succ, mul_assoc]
      exact Ideal.mul_mem_mul ha (wild b hb)
    · rw [smul_add, add_sub_add_comm]; exact add_mem ha hb

variable [IsDedekindDomain R] [prime : 𝔓.IsPrime]

variable (G) in
theorem exists_character (ne : 𝔓 ≠ ⊥) : ∃ θ : 𝔓.inertia G →* R ⧸ 𝔓,
    ∀ τ c, θ τ = Ideal.Quotient.mk 𝔓 c ↔ ∀ x ∈ 𝔓, τ.1 • x - c * x ∈ 𝔓 * 𝔓 := by
  obtain ⟨u, hu, hu'⟩ := 𝔓.exists_mem_pow_notMem_pow_succ ne prime.ne_top 1
  have gen x := Ideal.exists_mul_add_mem_pow_succ ne u x hu hu'
  have cancel {a} (h : a * u ∈ 𝔓 ^ (1 + 1)) := (Ideal.IsPrime.mul_mem_pow 𝔓 h).resolve_right hu'
  simp only [pow_succ, pow_zero, one_mul] at hu gen cancel
  have keeps (τ : 𝔓.inertia G) := raises_one.2 τ.2
  have ex (τ : 𝔓.inertia G) : ∃ c, ∀ x ∈ 𝔓, τ.1 • x - c * x ∈ 𝔓 * 𝔓 := by
    have mem := ((keeps τ).smul_mem_iff one_ne_zero).2 hu
    obtain ⟨c, e, he, eq⟩ := gen _ mem
    refine ⟨c, fun x hx => ?_⟩
    obtain ⟨d, e', he', rfl⟩ := gen x hx
    convert add_mem (add_mem (Ideal.mul_mem_mul mem (τ.2 d)) (Ideal.mul_mem_left _ d he))
      (sub_mem ((keeps τ).smul_mem_sq one_ne_zero he') (Ideal.mul_mem_left _ c he')) using 1
    rw [smul_add, smul_mul', ← eq]; ring
  choose c hc using ex
  have iff τ d : Ideal.Quotient.mk 𝔓 (c τ) = Ideal.Quotient.mk 𝔓 d ↔ ∀ x ∈ 𝔓, τ.1 • x - d * x ∈ 𝔓 * 𝔓 := by
    rw [Ideal.Quotient.eq]
    refine ⟨fun h x hx => ?_, fun h => cancel ?_⟩
    · convert add_mem (hc τ x hx) (Ideal.mul_mem_mul h hx) using 1; ring
    · convert sub_mem (h u hu) (hc τ u hu) using 1; ring
  refine ⟨⟨⟨fun τ => Ideal.Quotient.mk 𝔓 (c τ), (iff 1 1).2 (by simp)⟩,
    fun a b => (iff _ (c a * c b)).2 fun x hx => ?_⟩, iff⟩
  convert add_mem (hc a _ (((keeps b).smul_mem_iff one_ne_zero).2 hx)) (Ideal.mul_mem_left _ (c a) (hc b x hx)) using 1
  rw [Subgroup.coe_mul, mul_smul]; ring

variable (G) in
theorem exists_tameCharacter [Finite G] [FaithfulSMul G R] (ne : 𝔓 ≠ ⊥) (hq : q.Prime) (mem : (q : R) ∈ 𝔓) :
    ∃ θ : 𝔓.inertia G →* R ⧸ 𝔓, (∀ τ, θ τ = 1 → ∃ k, τ ^ q ^ k = 1) ∧
      ∀ {σ : G} {Q}, Raises 𝔓 σ Q → Q ≠ 0 → ∀ τ τ' : 𝔓.inertia G, τ' * σ = σ * τ → θ τ' = θ τ ^ Q := by
  obtain ⟨θ, hθ⟩ := exists_character G ne
  have triv (τ) (one : θ τ = 1) {m} (hm : ¬q ∣ m) (ord : τ ^ m = 1) : τ = 1 := by
    have : CharP (R ⧸ 𝔓) q := (CharP.charP_iff_prime_eq_zero hq).2 (Ideal.Quotient.eq_zero_iff_mem.2 mem)
    have unit : (m : R) ∉ 𝔓 := by rwa [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero_iff _ q]
    refine Subtype.ext (eq_of_smul_eq_smul fun x : R => ?_)
    rw [Subgroup.coe_one, one_smul, ← sub_eq_zero, ← Ideal.mem_bot, ← 𝔓.iInf_pow_eq_bot_of_isDomain prime.ne_top,
      Ideal.mem_iInf]
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have each (j : ℕ) := smul_sub_mem_pow_succ (τ ^ j).2 (by simpa using (hθ (τ ^ j) 1).1 (by simp [one])) n _ ih
      have zero : ∑ j ∈ Finset.range m, (τ ^ j).1 • (τ.1 • x - x) = 0 := by
        simp only [smul_sub, ← mul_smul, ← Subgroup.coe_mul, ← pow_succ]
        rw [Finset.sum_range_sub fun j => (τ ^ j).1 • x, ord, pow_zero, sub_self]
      have := sum_mem (t := Finset.range m) fun j _ => each j
      rw [Finset.sum_sub_distrib, zero, zero_sub, neg_mem_iff, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      exact (Ideal.IsPrime.mul_mem_pow 𝔓 this).resolve_left unit
  refine ⟨θ, fun τ one => ?_, fun {σ Q} h hQ τ τ' eq => ?_⟩
  · obtain ⟨k, m, hm, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos τ).ne' q hq.ne_one
    exact ⟨k, triv _ (by simp [one]) hm (by rw [← pow_mul, ← eq, pow_orderOf_eq_one])⟩
  · obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (θ τ)
    rw [← hc, ← raises_iff.1 h, hθ]
    refine (MulAction.surjective σ).forall.2 fun x hx => ?_
    rw [← mul_smul, eq, mul_smul, ← smul_mul', ← smul_sub]
    exact h.smul_mem_sq hQ ((hθ τ c).1 hc.symm x ((h.smul_mem_iff hQ).1 hx))

end Ring

variable {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] {q Q : ℕ}

structure IsInertia (q : ℕ) (I : Subgroup A) (σ : A) (Q : ℕ) : Prop where
  conj_mem : ∀ τ ∈ I, σ * τ * σ⁻¹ ∈ I
  exists_character : ∀ U ∈ 𝓝 (1 : A), ∃ (C : Type) (_ : Group C) (_ : Finite C) (_ : IsCyclic C) (θ : I →* C),
    (∀ τ, θ τ = 1 → ∃ k, τ.1 ^ q ^ k ∈ U) ∧ ∀ τ τ' : I, τ' * σ = σ * τ → θ τ' = θ τ ^ Q

theorem IsInertia.comap {i : A →* B} {I : Subgroup B} {σ : A} (h : IsInertia q I (i σ) Q) (hi : IsInducing i) :
    IsInertia q (I.comap i) σ Q where
  conj_mem τ hτ := by simpa using h.conj_mem _ hτ
  exists_character U hU := by
    rw [hi.nhds_eq_comap, map_one] at hU
    obtain ⟨V, hV, sub⟩ := hU
    obtain ⟨C, _, _, _, θ, ker, conj⟩ := h.exists_character V hV
    exact ⟨C, _, ‹_›, ‹_›, θ.comp (i.subgroupComap I), fun τ one => (ker _ one).imp fun k hk => sub (by rw [Set.mem_preimage, map_pow]; exact hk),
      fun τ τ' eq => conj _ _ (show i τ' * i σ = i σ * i τ by simpa using congrArg i eq)⟩

open Traces.Galois in
theorem Raises.isInertia {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {𝔔 : Ideal (𝓞 Ω)} [𝔔.IsPrime]
    {σ : Gal(Ω/ℚ)} (h : Raises 𝔔 σ Q) (hQ : Q ≠ 0) (hq : q.Prime) (mem : (q : 𝓞 Ω) ∈ 𝔔) :
    IsInertia q (𝔔.inertia Gal(Ω/ℚ)) σ Q where
  conj_mem _ := h.conj_mem
  exists_character U hU := by
    obtain ⟨F, _, _, _, _, sub⟩ := Character.exists_field_ker_subset hU
    have mem' : (q : 𝓞 F) ∈ 𝔔.under (𝓞 F) := by simpa using mem
    have ne : 𝔔.under (𝓞 F) ≠ ⊥ := fun eq => by simp [eq, hq.ne_zero] at mem'
    have down {g m} (hg : Raises 𝔔 g m) : Raises (𝔔.under (𝓞 F)) (restrict Ω F g) m := fun x => by
      rw [Ideal.mem_comap, map_sub, map_pow, algebraMap_restrict_smul]; exact hg _
    have : FaithfulSMul Gal(F/ℚ) (𝓞 F) := IsGaloisGroup.faithful ℤ
    have := Ideal.finiteQuotientOfFreeOfNeBot _ ne
    obtain ⟨θ, ker, conj⟩ := exists_tameCharacter Gal(F/ℚ) ne hq mem'
    let r : 𝔔.inertia Gal(Ω/ℚ) →* (𝔔.under (𝓞 F)).inertia Gal(F/ℚ) :=
      ((restrict Ω F).comp (Subgroup.subtype _)).codRestrict _ fun τ => raises_one.1 (down (raises_one.2 τ.2))
    refine ⟨(𝓞 F ⧸ 𝔔.under (𝓞 F))ˣ, inferInstance, inferInstance, inferInstance, (θ.comp r).toHomUnits,
      fun τ one => (ker (r τ) (congrArg Units.val one)).imp fun k hk => sub ?_,
      fun τ τ' eq => Units.ext (conj (down h) hQ (r τ) (r τ') ?_)⟩
    · exact (map_pow ..).trans (congrArg Subtype.val hk)
    · simpa [r] using congrArg (restrict Ω F) eq

end FontaineMazurTheory.Local.Monodromy
