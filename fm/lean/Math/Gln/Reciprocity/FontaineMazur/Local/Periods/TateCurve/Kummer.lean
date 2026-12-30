import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.Basis
import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.Defs

noncomputable section

open PeriodRingTheory Matrix FontaineMazurTheory.Inputs

namespace FontaineMazurTheory.Local.Periods.Tate

variable (ℓ : ℕ) [Fact ℓ.Prime] {L : Type} [Field L] [IsAlgClosed L]

theorem exists_roots (a : L) : ∃ x : ℕ → L, ∀ n, x (n + 1) ^ ℓ = x n ∧ x n ^ ℓ ^ n = a := by
  choose r hr using fun a : L => IsAlgClosed.exists_pow_nat_eq a (NeZero.pos ℓ)
  refine ⟨(r^[·] a), fun n => ⟨by simp only [Function.iterate_succ_apply', hr], ?_⟩⟩
  induction n with
  | zero => simp
  | succ n ih => simpa only [Function.iterate_succ_apply', pow_succ', pow_mul, hr] using ih

variable (L) in
theorem exists_primitiveRoots [CharZero L] : ∃ ζ : ℕ → L, ∀ n, IsPrimitiveRoot (ζ n) (ℓ ^ n) ∧ ζ (n + 1) ^ ℓ = ζ n := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L ℓ
  obtain ⟨y, hy⟩ := exists_roots ℓ z
  refine ⟨(y · ^ ℓ), fun n => ⟨(IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow (p := ℓ) (n := n) ?_ ?_)).pow
    (NeZero.pos _) (pow_succ' ℓ n), by simp only [hy]⟩⟩
  · rw [(hy n).2]; exact hz.ne_one (Fact.out : ℓ.Prime).one_lt
  · rw [pow_succ, pow_mul, (hy n).2, hz.pow_eq_one]

theorem exists_kummer_basis {q : ℕ} [Fact q.Prime] {M : Type} [AddCommGroup M] {a : ℚ_[q]} {φ : PadicAlgCl q → M}
    (ne : a ≠ 0) (lt : ‖a‖ < 1) (mul : ∀ u ≠ 0, ∀ v ≠ 0, φ (u * v) = φ u + φ v)
    (ker : ∀ u ≠ 0, φ u = 0 ↔ ∃ m : ℤ, u = algebraMap _ _ a ^ m) :
    ∃ (b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ M) (c : GalK ℚ_[q] → ℤ_[ℓ]), IsTateBasis b ∧ IsKummerCocycle c ∧
      ∀ (g : GalK ℚ_[q]) (f : M →+ M), (∀ u ≠ 0, f (φ u) = φ (g u)) →
        ∀ n v, f (b n v) = b n (!![(cyclo ℓ g : ℤ_[ℓ]), c g; 0, 1] *ᵥ v) := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoots ℓ (PadicAlgCl q)
  obtain ⟨x, hx⟩ := exists_roots ℓ (algebraMap _ (PadicAlgCl q) a)
  have a0 : algebraMap _ (PadicAlgCl q) a ≠ 0 := (map_ne_zero _).2 ne
  have ζ0 n : ζ n ≠ 0 := (hζ n).1.ne_zero (NeZero.ne _)
  have ζ1 n := (hζ n).1.pow_eq_one
  have x0 n : x n ≠ 0 := ne_zero_pow (NeZero.ne (ℓ ^ n)) ((hx n).2 ▸ a0)
  have each (g : GalK ℚ_[q]) : ∃ c : Unit → ℤ_[ℓ], ∀ n, g (x n) = ζ n ^ ((c ()).toZModPow n).val * x n := by
    refine exists_forall_residues (fun n v w e h => by rwa [← e]) (fun n v h => ?_) fun n => ?_
    · rw [← (hx n).1, map_pow, h, mul_pow, pow_right_comm, (hζ n).2, pow_eq_pow_of_modEq (val_succ_modEq ..) (ζ1 n)]
    · obtain ⟨i, lt, e⟩ := (hζ n).1.eq_pow_of_pow_eq_one (ξ := g (x n) / x n)
        (by rw [div_pow, ← map_pow, (hx n).2, g.commutes, div_self a0])
      exact ⟨fun _ => i, by rw [map_natCast, ZMod.val_cast_of_lt lt, e, div_mul_cancel₀ _ (x0 n)]⟩
  choose c hc using each
  have one : φ 1 = 0 := (ker 1 one_ne_zero).2 ⟨0, by simp⟩
  have pow {u} (h : u ≠ 0) (k : ℕ) : φ (u ^ k) = k • φ u := by
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ, mul _ (pow_ne_zero _ h) _ h, ih, succ_nsmul]
  have tζ n : ℓ ^ n • φ (ζ n) = 0 := by rw [← pow (ζ0 n), ζ1, one]
  have tx n : ℓ ^ n • φ (x n) = 0 := by rw [← pow (x0 n), (hx n).2]; exact (ker _ a0).2 ⟨1, by simp⟩
  let b n (v : Fin 2 → ℤ_[ℓ]) := ((v 0).toZModPow n).val • φ (ζ n) + ((v 1).toZModPow n).val • φ (x n)
  have eq n (v : Fin 2 → ℤ_[ℓ]) (i j : ℕ) (hi : (v 0).toZModPow n = i) (hj : (v 1).toZModPow n = j) :
      b n v = i • φ (ζ n) + j • φ (x n) := by
    simp only [b, hi, hj, ZMod.val_natCast]
    rw [← nsmul_eq_mod_nsmul _ (tζ n), ← nsmul_eq_mod_nsmul _ (tx n)]
  have add n v w : b n (v + w) = b n v + b n w := by
    rw [eq n (v + w) (((v 0).toZModPow n).val + ((w 0).toZModPow n).val)
      (((v 1).toZModPow n).val + ((w 1).toZModPow n).val) (by simp) (by simp)]
    simp only [b]; module
  refine ⟨fun n => .mk' (b n) (add n), (c · ()), ⟨fun n v => ?_, fun n v => ⟨fun h => ?_, fun h => by simp [b, h]⟩⟩,
    ⟨a, ζ, x, ne, lt, by simpa using (hx 0).2, fun n => ⟨(hζ n).1, (hζ n).2, (hx n).1, (hc · n)⟩⟩, fun g f hf n v => ?_⟩
  · simp only [AddMonoidHom.mk'_apply, b]
    rw [smul_add, smul_comm ℓ, smul_comm ℓ, ← pow (ζ0 _), ← pow (x0 _), (hζ n).2, (hx n).1,
      nsmul_eq_nsmul_of_modEq (val_succ_modEq ..) (tζ n), nsmul_eq_nsmul_of_modEq (val_succ_modEq ..) (tx n)]
  · simp only [AddMonoidHom.mk'_apply, b] at h
    rw [← pow (ζ0 n), ← pow (x0 n), ← mul _ (pow_ne_zero _ (ζ0 n)) _ (pow_ne_zero _ (x0 n)),
      ker _ (mul_ne_zero (pow_ne_zero _ (ζ0 n)) (pow_ne_zero _ (x0 n)))] at h
    obtain ⟨m, h⟩ := h
    have k := congrArg (‖· ^ ℓ ^ n‖) h
    simp only [mul_pow, pow_right_comm _ _ (ℓ ^ n), ζ1, (hx n).2, one_pow, one_mul, norm_pow, norm_zpow, norm_algebraMap'] at k
    rw [← zpow_natCast, ← zpow_natCast _ (ℓ ^ n), ← _root_.zpow_mul, zpow_right_inj₀ (norm_pos_iff.2 ne) lt.ne] at k
    have j0 : ((v 1).toZModPow n).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 (Dvd.intro_left m k.symm)) (ZMod.val_lt _)
    obtain rfl : m = 0 := by simpa [j0, NeZero.ne ℓ] using k
    rw [j0, pow_zero, mul_one, zpow_zero, (hζ n).1.pow_eq_one_iff_dvd] at h
    exact Fin.forall_fin_two.2 ⟨(ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)), (ZMod.val_eq_zero _).1 j0⟩
  · refine .trans ?_ (eq n _ (((cyclo ℓ g : ℤ_[ℓ]).toZModPow n).val * ((v 0).toZModPow n).val +
      ((c g ()).toZModPow n).val * ((v 1).toZModPow n).val) ((v 1).toZModPow n).val
      (by simp [mulVec, dotProduct]) (by simp [mulVec, dotProduct])).symm
    simp only [AddMonoidHom.mk'_apply, b, map_add, map_nsmul, hf _ (ζ0 n), hf _ (x0 n), hc, cyclo_spec g (ζ1 n),
      mul _ (pow_ne_zero _ (ζ0 n)) _ (x0 n), pow (ζ0 n)]
    module

end FontaineMazurTheory.Local.Periods.Tate
