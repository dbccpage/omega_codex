import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Cover.Uniformiser

noncomputable section

open Polynomial PeriodRingTheory

namespace FontaineMazurTheory.DeRham.Kummer

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem pow_eq_pow_of_natCast_eq {M : Type} [Monoid M] {ζ : M} {N i j : ℕ} (h : ζ ^ N = 1)
    (e : (i : ZMod N) = j) : ζ ^ i = ζ ^ j := by
  rw [pow_eq_pow_mod i h, pow_eq_pow_mod j h, (ZMod.natCast_eq_natCast_iff' ..).1 e]

theorem natCast_appr (a : ℤ_[ℓ]) (n : ℕ) : (a.appr n : ZMod (ℓ ^ n)) = a.toZModPow n := rfl

theorem pow_dvd_sub_iff_toZModPow {a b : ℤ_[ℓ]} {n : ℕ} :
    (ℓ : ℤ_[ℓ]) ^ n ∣ a - b ↔ a.toZModPow n = b.toZModPow n := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]

theorem isUnit_iff_not_dvd {a : ℤ_[ℓ]} : IsUnit a ↔ ¬(ℓ : ℤ_[ℓ]) ∣ a := by
  rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff, not_not]

namespace Family

variable {H : Subgroup (GalK ℚ_[ℓ])} (F : Family H)

def locallyConstant : Subring (F.Point → ℤ_[ℓ]) where
  carrier := {k | ∀ n : ℕ, ∃ f : F.S, ∀ s : F.Point, (ℓ : PadicAlgClosureIntegers₄ ℓ) ^ n ∣ s f - algebraMap ℤ_[ℓ] (PadicAlgClosureIntegers₄ ℓ) (k s)}
  zero_mem' _ := ⟨0, by simp⟩
  one_mem' _ := ⟨1, by simp⟩
  neg_mem' h n := let ⟨f, hf⟩ := h n; ⟨-f, fun s => by
    simpa only [Pi.neg_apply, map_neg, neg_sub'] using (hf s).neg_right⟩
  add_mem' h h' n := let ⟨f, hf⟩ := h n; let ⟨g, hg⟩ := h' n; ⟨f + g, fun s => by
    simpa only [Pi.add_apply, map_add, add_sub_add_comm] using (hf s).add (hg s)⟩
  mul_mem' h h' n := let ⟨f, hf⟩ := h n; let ⟨g, hg⟩ := h' n; ⟨f * g, fun s => by
    simpa only [Pi.mul_apply, map_mul] using dvd_mul_sub_mul (hf s) (hg s)⟩

variable {F} {k : F.Point → ℤ_[ℓ]}

theorem locallyConstant_of_mul (h : (fun s => ℓ * k s) ∈ F.locallyConstant) : k ∈ F.locallyConstant := fun n => by
  obtain ⟨f, hf⟩ := h (n + 1)
  simp only [map_mul, map_natCast, pow_succ'] at hf
  obtain ⟨g, rfl⟩ := F.dvd_of_forall f fun s =>
    (dvd_sub_left (dvd_mul_right ..)).1 (dvd_of_mul_right_dvd (hf s))
  exact ⟨g, fun s => (mul_dvd_mul_iff_left natCast_padicAlgClIntegers_ne_zero).1 <| by
    simpa only [map_mul, map_natCast, mul_sub] using hf s⟩

open Classical in
theorem locallyConstant_dvd (h : k ∈ F.locallyConstant) :
    (fun s => if (ℓ : ℤ_[ℓ]) ∣ k s then 1 else 0) ∈ F.locallyConstant := fun n => by
  obtain ⟨f, hf⟩ := sub_mem (one_mem _) (pow_mem (pow_mem h (ℓ ^ n).totient) n) n
  refine ⟨f, fun s => ?_⟩
  have : (ℓ : ℤ_[ℓ]) ^ n ∣ (1 - (k s ^ (ℓ ^ n).totient) ^ n) - if (ℓ : ℤ_[ℓ]) ∣ k s then 1 else 0 := by
    split_ifs with dvd
    · simpa using pow_dvd_pow_of_dvd (dvd.pow (Nat.totient_pos.2 (pow_pos (Fact.out : ℓ.Prime).pos n)).ne') n
    obtain ⟨u, hu⟩ := (isUnit_iff_not_dvd.2 dvd).map (PadicInt.toZModPow n)
    rw [sub_zero, pow_dvd_sub_iff_toZModPow, map_pow, map_pow, ← hu, ← Units.val_pow_eq_pow_val, ZMod.pow_totient]
    simp
  replace := _root_.map_dvd (algebraMap ℤ_[ℓ] (PadicAlgClosureIntegers₄ ℓ)) this
  rw [map_pow, map_natCast, map_sub] at this
  exact ((hf s).add this).trans (sub_add_sub_cancel ..).dvd

open Classical in
theorem locallyConstant_pow_dvd (h : k ∈ F.locallyConstant) (n : ℕ) :
    (fun s => if (ℓ : ℤ_[ℓ]) ^ n ∣ k s then 1 else 0) ∈ F.locallyConstant := by
  induction n generalizing k with
  | zero => simpa [Pi.one_def] using one_mem F.locallyConstant
  | succ n ih =>
    have (s : F.Point) : ∃ a, (if (ℓ : ℤ_[ℓ]) ∣ k s then 1 else 0) * k s = ℓ * a := by
      split_ifs with dvd
      exacts [dvd.mul_left 1, ⟨0, by simp⟩]
    choose k' e using this
    have := ih (k := k') (locallyConstant_of_mul (funext e ▸ mul_mem (locallyConstant_dvd h) h))
    convert mul_mem (locallyConstant_dvd h) this using 2 with s
    by_cases dvd : (ℓ : ℤ_[ℓ]) ∣ k s
    · have e : k s = ℓ * k' s := by simpa [dvd] using e s
      simp [e, pow_succ', mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero : (ℓ : ℤ_[ℓ]) ≠ 0)]
    · simp [dvd, mt (dvd_pow_self (ℓ : ℤ_[ℓ]) n.succ_ne_zero).trans dvd]

theorem constantsAreKummer_of_idempotents
    (lift : ∀ f : F.S, (ℓ : F.S) ∣ f * (f - 1) → ∃ e, F.x ∣ e * (e - 1) ∧ f ∣ e ∧ f - 1 ∣ e - 1) :
    F.ConstantsAreKummer := fun k (hk : k ∈ F.locallyConstant) n ζ hζ => by
  classical
  have (j : ZMod (ℓ ^ n)) : ∃ e, F.x ∣ e * (e - 1) ∧
      ∀ z : F.Sheet, z.point e = if (k z.point).toZModPow n = j then 1 else 0 := by
    obtain ⟨f, hf⟩ := locallyConstant_pow_dvd (sub_mem hk (natCast_mem _ j.val)) n 1
    simp only [pow_one, Pi.sub_apply, Pi.natCast_apply, pow_dvd_sub_iff_toZModPow, map_natCast,
      ZMod.natCast_zmod_val, apply_ite (algebraMap ℤ_[ℓ] (PadicAlgClosureIntegers₄ ℓ)), map_one, map_zero] at hf
    obtain ⟨e, idem, zero, one⟩ := lift f <| F.dvd_of_forall _ fun s => (hf s).trans (by split_ifs <;> simp)
    refine ⟨e, idem, fun z => ?_⟩
    have two : z.point e = 0 ∨ z.point e = 1 := by simpa [z.central, sub_eq_zero] using _root_.map_dvd z.point idem
    have no := isUnit_iff_dvd_one.not.1 (not_isUnit_natCast_padicAlgClIntegers (ℓ := ℓ))
    specialize hf z.point
    split_ifs at hf ⊢
    · exact two.resolve_left fun h => no (hf.trans (by simpa [h] using _root_.map_dvd z.point one))
    · exact two.resolve_right fun h => no (hf.trans (by simpa [h] using _root_.map_dvd z.point zero))
  choose e idem value using this
  let y := algebraMap (PadicAlgClosureIntegers₄ ℓ) F.S ζ
  let mk := Ideal.Quotient.mk (Ideal.span {F.x})
  have pow (j) (m : ℕ) : mk (1 + (y - 1) * e j) ^ m = mk (1 + (y ^ m - 1) * e j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, ← map_mul]
      exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((idem j).trans ⟨(y ^ m - 1) * (y - 1), by ring⟩))
  refine ⟨∏ j, (1 + (y - 1) * e j) ^ j.val, ?_, fun z => ?_⟩
  · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← Finset.prod_pow, map_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [pow_right_comm, map_pow, map_pow, pow, show y ^ ℓ ^ n = 1 by rw [← map_pow, hζ, map_one]]
    simp
  · rw [map_prod, Fintype.prod_eq_single ((k z.point).toZModPow n) fun j ne => by simp [value, ne.symm]]
    rw [map_pow, map_add, map_mul, map_sub, map_one, value, if_pos rfl, mul_one, add_sub_cancel, z.point.commutes]
    exact pow_eq_pow_of_natCast_eq hζ ((ZMod.natCast_zmod_val _).trans (natCast_appr ..).symm)

end Family

end FontaineMazurTheory.DeRham.Kummer
