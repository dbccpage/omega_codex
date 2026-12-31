import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.ResidueSets

noncomputable section

open Real Set PadicInt
open scoped Pointwise

namespace FontaineMazurTheory.DeRham.Algebraic.Register

theorem log_mono_nat {a b : ℕ} (h : a ≤ b) : log a ≤ log b := by
  obtain rfl | pos := a.eq_zero_or_pos
  · simpa using log_natCast_nonneg b
  · gcongr

theorem ncard_univ_pi {ι α : Type} [Fintype ι] (U : ι → Set α) : (univ.pi U).ncard = ∏ i, (U i).ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi U), Nat.card_pi]; rfl

section Doubling

variable {G G' ι : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype ι] {κ κ' : ℝ} {U : Set G}

theorem doubling_mono (h : Doubling κ U) (le : κ ≤ κ') : Doubling κ' U :=
  ⟨h.1, h.2.imp fun _ h => ⟨h.1.trans le, h.2⟩⟩

theorem doubling_nonneg (h : Doubling κ U) : 0 ≤ κ := (log_natCast_nonneg _).trans h.2.choose_spec.1

theorem doubling_zero (h : 0 ≤ κ) : Doubling κ ({0} : Set G) := ⟨rfl, {0}, by simpa, by simp⟩

theorem doubling_image (h : Doubling κ U) (f : G →+ G') : Doubling κ (f '' U) := by
  classical
  obtain ⟨zero, F, card, cover⟩ := h
  refine ⟨⟨0, zero, map_zero f⟩, F.image f, (log_mono_nat Finset.card_image_le).trans card, ?_⟩
  rw [← image_sub, Finset.coe_image, ← image_add]
  exact image_mono cover

theorem doubling_pi {U : ι → Set G} (h : ∀ i, Doubling κ (U i)) : Doubling (Fintype.card ι * κ) (univ.pi U) := by
  classical
  choose F card cover using fun i => (h i).2
  refine ⟨fun i _ => (h i).1, Fintype.piFinset F, ?_, ?_⟩
  · rw [Fintype.card_piFinset, Nat.cast_prod, log_prod fun i _ => ?_]
    · simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => card i
    · obtain ⟨x, hx, _⟩ := cover i (sub_mem_sub (h i).1 (h i).1)
      exact_mod_cast Finset.card_ne_zero_of_mem hx
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    choose f hf u hu e using fun i => cover i (sub_mem_sub (hx i trivial) (hy i trivial))
    exact ⟨f, by simpa using hf, u, fun i _ => hu i, funext e⟩

theorem doubling_Icc {T : ℤ} (h : 0 ≤ T) : Doubling 1 (Icc (-T) T) := by
  refine ⟨by simpa, {-T, T}, (log_mono_nat Finset.card_le_two).trans (by norm_num; linarith [log_two_lt_d9]), ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain le | le := le_total x y
  · exact ⟨-T, by simp, x - y + T, by grind, by ring⟩
  · exact ⟨T, by simp, x - y - T, by grind, by ring⟩

theorem log_ncard_sub_le (h : Doubling κ U) (finite : U.Finite) : log (U - U).ncard ≤ log U.ncard + κ := by
  obtain ⟨zero, F, card, cover⟩ := h
  obtain ⟨x, hx, _⟩ := cover (sub_mem_sub zero zero)
  have : (U - U).ncard ≤ F.card * U.ncard :=
    (ncard_le_ncard cover (F.finite_toSet.add finite)).trans (by simpa using natCard_add_le (s := (F : Set G)) (t := U))
  grw [log_mono_nat this, Nat.cast_mul, log_mul (mod_cast Finset.card_ne_zero_of_mem hx)
    (mod_cast ncard_ne_zero_of_mem zero finite), card, add_comm]

end Doubling

variable {ℓ m n : ℕ} [Fact ℓ.Prime]

theorem toZModPow_eq_iff {x y : ℤ_[ℓ]} : toZModPow n x = toZModPow n y ↔ (ℓ : ℤ_[ℓ]) ^ n ∣ x - y := by
  rw [← RingHom.sub_mem_ker_iff, ker_toZModPow, Ideal.mem_span_singleton]

theorem pow_dvd_of_dvd_mul {k : ℕ} {x z : ℤ_[ℓ]} (hz : ¬(ℓ : ℤ_[ℓ]) ^ m ∣ z) (h : (ℓ : ℤ_[ℓ]) ^ (k + m) ∣ x * z) :
    (ℓ : ℤ_[ℓ]) ^ k ∣ x := by
  rw [← mul_dvd_mul_iff_right (c := z) (by rintro rfl; simp at hz)]
  exact (mul_dvd_mul_left _ ((ValuationRing.dvd_total _ _).resolve_left hz)).trans (pow_add (ℓ : ℤ_[ℓ]) k m ▸ h)

def combine (ξ : Fin m → ℤ_[ℓ]) : (Fin m → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] ℤ_[ℓ] := Fintype.linearCombination _ ξ

def Generic (ξ : Fin m → ℤ_[ℓ]) (P : Set ℤ_[ℓ]) : Prop :=
  ∀ k, P.ncard ≤ ℓ ^ k → ∀ z : Fin m → ℤ_[ℓ], (∀ j, z j ∈ P) → (ℓ : ℤ_[ℓ]) ^ (m * (k + 2)) ∣ combine ξ z →
    ∀ j, (ℓ : ℤ_[ℓ]) ^ m ∣ z j

theorem exists_generic {ι : Type} [Fintype ι] (P : ι → Set ℤ_[ℓ]) (finite : ∀ i, (P i).Finite)
    (few : Fintype.card ι < 2 ^ m) : ∃ ξ : Fin m → ℤ_[ℓ], ∀ i, Generic ξ (P i) := by
  classical
  have two := (Fact.out : ℓ.Prime).two_le
  by_contra! bad
  let k i := Nat.clog ℓ (P i).ncard
  let Z i := (Fintype.piFinset fun _ : Fin m => (finite i).toFinset).filter fun z => ∃ j, ¬(ℓ : ℤ_[ℓ]) ^ m ∣ z j
  let K (x : Σ _ : ι, Fin m → ℤ_[ℓ]) : AddSubgroup (Fin m → ℤ_[ℓ]) :=
    (Submodule.comap (combine x.2) (Ideal.span {(ℓ : ℤ_[ℓ]) ^ (m * (k x.1 + 2))})).toAddSubgroup
  have mem {x ξ} : ξ ∈ K x ↔ (ℓ : ℤ_[ℓ]) ^ (m * (k x.1 + 2)) ∣ combine x.2 ξ := Ideal.mem_span_singleton
  have one := AddSubgroup.one_le_sum_inv_index_of_leftCoset_cover (H := K) (g := fun _ => 0)
    (s := Finset.univ.sigma Z) (eq_univ_of_forall fun ξ => by
      obtain ⟨i, h⟩ := bad ξ
      simp only [Generic, not_forall] at h
      obtain ⟨k', le, z, hz, dvd, h⟩ := h
      refine mem_iUnion₂.2 ⟨⟨i, z⟩, by simp [Z, hz, h], ?_⟩
      rw [zero_vadd, SetLike.mem_coe, mem]
      refine (pow_dvd_pow _ ?_).trans (dvd.trans (dvd_of_eq ?_))
      · gcongr; exact Nat.clog_le_of_le_pow le
      · simp [combine, Fintype.linearCombination_apply, mul_comm])
  have index i z (hz : z ∈ Z i) : ((K ⟨i, z⟩).index : ℚ)⁻¹ ≤ ((ℓ : ℚ) ^ (k i * m + m))⁻¹ := by
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hz).2
    have := mem.1 ((K ⟨i, z⟩).nsmul_index_mem (Pi.single j 1))
    rw [map_nsmul, combine, Fintype.linearCombination_apply_single, one_smul, nsmul_eq_mul,
      show m * (k i + 2) = k i * m + m + m by ring] at this
    have dvd := (pow_p_dvd_int_iff (p := ℓ) _ (K ⟨i, z⟩).index).1 (pow_dvd_of_dvd_mul hj this)
    obtain e | pos := (K ⟨i, z⟩).index.eq_zero_or_pos
    · simp [e]
    · gcongr; exact_mod_cast Nat.le_of_dvd pos (mod_cast dvd)
  have card i : (Z i).card ≤ ℓ ^ (k i * m) := by
    grw [Finset.card_filter_le, Fintype.card_piFinset_const, ← ncard_eq_toFinset_card _ (finite i), pow_mul]
    gcongr; exact Nat.le_pow_clog two _
  have each i : ∑ z ∈ Z i, ((K ⟨i, z⟩).index : ℚ)⁻¹ ≤ ((ℓ : ℚ) ^ m)⁻¹ := by
    grw [Finset.sum_le_card_nsmul _ _ _ (index i), nsmul_eq_mul, card i]
    push_cast; rw [pow_add]; field_simp; rfl
  grw [Finset.sum_sigma, Finset.sum_le_card_nsmul _ _ _ fun i _ => each i, nsmul_eq_mul,
    le_mul_inv_iff₀ (by positivity), one_mul] at one
  exact (few.trans_le (Nat.pow_le_pow_left two m)).not_ge (mod_cast one)

variable (ξ : Fin m → ℤ_[ℓ]) {U U' : Set ℤ_[ℓ]} {κ : ℝ} {a b : ℤ_[ℓ]}

variable (n) in
def residue : (Fin m → ℤ_[ℓ]) →+ ZMod (ℓ ^ n) := (toZModPow n).toAddMonoidHom.comp (combine ξ).toAddMonoidHom

theorem residue_apply (z) : residue n ξ z = toZModPow n (combine ξ z) := rfl

theorem residue_smul (a : ℤ_[ℓ]) (z) : residue n ξ (a • z) = toZModPow n a * residue n ξ z := by
  simp [residue_apply]

variable (n) in
def copies (U : Set ℤ_[ℓ]) : Set (ZMod (ℓ ^ n)) := residue n ξ '' univ.pi fun _ => U

theorem copies_mono (h : U ⊆ U') : copies n ξ U ⊆ copies n ξ U' := image_mono (pi_mono fun _ _ => h)

theorem log_copies_le (finite : U.Finite) : log (copies n ξ U).ncard ≤ m * log U.ncard := by
  grw [copies, log_mono_nat (ncard_image_le (Finite.pi fun _ => finite)), ncard_univ_pi]
  simp

theorem doubling_copies (h : Doubling κ U) : Doubling (m * κ) (copies n ξ U) :=
  doubling_image (by simpa using doubling_pi fun _ : Fin m => h) _

theorem gain_copies_le (near : (ℓ : ℤ_[ℓ]) ^ n ∣ a - b) (finite : U.Finite) (finite' : U'.Finite) :
    gain a (copies n ξ U) (copies n ξ U') ≤ m * log (U' + b • U).ncard - log (copies n ξ U').ncard := by
  grw [gain, ← log_copies_le (n := n) ξ (finite'.add finite.smul_set), toZModPow_eq_iff.2 near]
  refine sub_le_sub_right (log_mono_nat (ncard_le_ncard ?_)) _
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
  exact ⟨x + b • y, fun j hj => add_mem_add (hx j hj) (smul_mem_smul_set (hy j hj)), by simp [residue_smul]⟩

theorem gain_le_level (Ψ Ξ : Set (ZMod (ℓ ^ n))) : gain a Ψ Ξ ≤ n * log ℓ := by
  grw [gain, log_mono_nat (ncard_le_card (Ξ + _)), ← log_natCast_nonneg Ξ.ncard]
  simp

theorem exists_of_gain_lt {Ψ₀ Ψ Ξ : Set (ZMod (ℓ ^ n))} (le : Ψ₀ ⊆ Ψ) (zero : 0 ∈ Ψ₀) (zero' : 0 ∈ Ξ)
    (h : gain a Ψ Ξ < log Ψ₀.ncard) : ∃ x ∈ Ψ₀, ∃ y ∈ Ψ₀, x ≠ y ∧ toZModPow n a * (x - y) ∈ Ξ - Ξ := by
  contrapose! h
  have : (Ξ ×ˢ Ψ₀).ncard ≤ (Ξ + toZModPow n a • Ψ).ncard := by
    refine ncard_le_ncard_of_injOn (fun x => x.1 + toZModPow n a * x.2)
      (fun x hx => add_mem_add hx.1 (smul_mem_smul_set (le hx.2))) fun x hx y hy e => ?_
    have : x.2 = y.2 := by
      by_contra ne
      exact h _ hx.2 _ hy.2 ne ⟨_, hy.1, _, hx.1, by linear_combination -e⟩
    exact Prod.ext (by simpa [this] using e) this
  grw [gain, ← log_mono_nat this, ncard_prod, Nat.cast_mul, log_mul (mod_cast ncard_ne_zero_of_mem zero')
    (mod_cast ncard_ne_zero_of_mem zero)]
  simp

variable (n) in
structure Fits (U : Set ℤ_[ℓ]) : Prop where
  finite : U.Finite
  generic : Generic ξ (U - U)
  separated : ∀ x ∈ U - U, (ℓ : ℤ_[ℓ]) ^ m ∣ x → x = 0
  level : 2 * (m * (Nat.clog ℓ (U - U).ncard + 2)) ≤ n

namespace Fits

variable {ξ} (h : Fits n ξ U)
include h

theorem eq_of_dvd {x y} (hx : x ∈ univ.pi fun _ => U) (hy : y ∈ univ.pi fun _ => U)
    (dvd : (ℓ : ZMod (ℓ ^ n)) ^ (m * (Nat.clog ℓ (U - U).ncard + 2)) ∣ residue n ξ x - residue n ξ y) : x = y := by
  have mem j := sub_mem_sub (hx j trivial) (hy j trivial)
  refine funext fun j => sub_eq_zero.1 (h.separated _ (mem j)
    (h.generic _ (Nat.le_pow_clog (Fact.out : ℓ.Prime).two_le _) (x - y) mem ?_ j))
  obtain ⟨c, e⟩ := dvd
  obtain ⟨c, rfl⟩ := ZMod.ringHom_surjective (toZModPow n) c
  rw [← map_sub, residue_apply, ← map_natCast (toZModPow (p := ℓ) n), ← map_pow, ← map_mul, toZModPow_eq_iff] at e
  exact (dvd_sub_left (dvd_mul_right _ c)).1 ((pow_dvd_pow _ (by have := h.level; omega)).trans e)

theorem injOn : (univ.pi fun _ => U).InjOn (residue n ξ) := fun _ hx _ hy e => h.eq_of_dvd hx hy (by simp [e])

theorem log_copies : log (copies n ξ U).ncard = m * log U.ncard := by
  rw [copies, h.injOn.ncard_image, ncard_univ_pi]; simp

theorem isSeed {κ' : ℝ} (doubling : Doubling κ U) (le : m * (κ + 3 * log ℓ) ≤ κ') : IsSeed κ' (copies n ξ U) := by
  have two := (Fact.out : ℓ.Prime).two_le
  have pos : 0 < log ℓ := log_pos (mod_cast two)
  refine ⟨doubling_mono (doubling_copies ξ doubling) (le.trans' (by gcongr; linarith)), _, h.level, ?_, ?_⟩
  · have : Nat.clog ℓ (U - U).ncard * log ℓ ≤ log U.ncard + κ + log ℓ := by
      grw [← log_ncard_sub_le doubling h.finite, ← natCeil_logb_natCast, logb, (Nat.ceil_lt_add_one (by positivity)).le]
      field_simp; rfl
    rw [h.log_copies]; push_cast
    nlinarith [m.cast_nonneg (α := ℝ)]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ dvd
    rw [h.eq_of_dvd hx hy dvd]

end Fits

end FontaineMazurTheory.DeRham.Algebraic.Register
