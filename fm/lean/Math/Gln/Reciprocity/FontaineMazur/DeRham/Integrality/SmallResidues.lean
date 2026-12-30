import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.FrequencyAverage
import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Defs
import Gln.Reciprocity.FontaineMazur.Traces.Growth.DigitSets

noncomputable section

open Finset Real NumberField PadicInt FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Growth
open scoped Pointwise

namespace FontaineMazurTheory.DeRham.Integral

variable {E : Type} [Field E] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {h h' : ℝ}

theorem houseLE_natCast {d : ℕ} (le : log d ≤ h) : HouseLE (d : 𝓞 E) h := fun σ => by
  simpa using le_exp_of_log_le le

theorem exists_restrict (ι : E →+* ℚ_[ℓ]) : ∃ ι' : 𝓞 E →+* ℤ_[ℓ], ∀ b, (ι' b : ℚ_[ℓ]) = ι b := by
  refine ⟨(ι.comp (algebraMap (𝓞 E) E)).codRestrict (subring ℓ) fun b => ?_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ_[ℓ])).1 (map_isIntegral_int ι b.2).tower_top
  exact (congrArg (‖·‖) hy).ge.trans y.2

variable (ι : 𝓞 E →+* ℤ_[ℓ])

def IsRatio (a : ℤ_[ℓ]) (h : ℝ) : Prop := ∃ (d : ℕ) (b : 𝓞 E), 0 < d ∧ d * a = ι b ∧ log d ≤ h ∧ HouseLE b h

variable {ι} in
theorem IsRatio.natCast_mul {a : ℤ_[ℓ]} (f : IsRatio ι a h) (k : ℕ) (le : log k + h ≤ h') : IsRatio ι (k * a) h' := by
  obtain ⟨d, b, pos, eq, hd, hb⟩ := f
  exact ⟨d, k * b, pos, by simp [← eq, mul_left_comm], by linarith [log_natCast_nonneg k],
    ((houseLE_natCast le_rfl).mul hb).mono le⟩

variable {ι} in
theorem IsRatio.mono {a : ℤ_[ℓ]} (f : IsRatio ι a h) (le : h ≤ h') : IsRatio ι a h' := by
  simpa using f.natCast_mul 1 (h' := h') (by simpa)

theorem log_natCast_mono {a b : ℕ} (le : a ≤ b) : log a ≤ log b := by
  obtain rfl | pos := a.eq_zero_or_pos
  · simp [log_natCast_nonneg]
  exact log_le_log (mod_cast pos) (mod_cast le)

variable [NumberField E]

def Extends (K₀ : ℝ) : Prop := ∀ (n : ℕ) {A : Type} [AddCommGroup A] (s : 𝓞 E →+ A),
  ∃ (Z : ZMod (ℓ ^ n) → A) (K : Set A), Z 0 = 0 ∧ √(log K.ncard) ≤ K₀ ∧
    ∀ u u' z, HouseLE z (n * step E ℓ) → Z (u + u' + toZModPow n (ι z)) - Z u - Z u' - s z ∈ K

theorem exists_extends : ∃ K₀ ≥ 0, Extends ι K₀ := by
  obtain ⟨c, c0, full⟩ := exists_mem_ball ι
  obtain ⟨j, hj, -⟩ := exists_mul_step E ℓ (y := c + 3) (by linarith)
  refine ⟨√(log (ℓ ^ j : ℕ)), sqrt_nonneg _, fun n A _ s => ?_⟩
  choose lift small spec using full n
  let K := {x : 𝓞 E | HouseLE x (n * step E ℓ + c + 1 + 1) ∧ (ℓ : ℤ_[ℓ]) ^ n ∣ ι x}
  choose q hq using fun x : K => x.2.2
  have inj : Function.Injective fun x => toZModPow j (q x) := fun x y e => Subtype.ext <|
    x.2.1.eq_of_dvd ι (j := n + j) y.2.1
      (by rw [hq, hq, ← mul_sub, pow_add]; exact mul_dvd_mul_left _ (toZModPow_eq_iff.1 e)) (by push_cast; linarith)
  have := Finite.of_injective _ inj
  refine ⟨fun u => s (lift u - lift 0), (fun x => s (x + lift 0)) '' K, by simp, sqrt_le_sqrt (log_natCast_mono ?_),
    fun u u' z hz => ⟨lift (u + u' + toZModPow n (ι z)) - lift u - (lift u' + z),
      ⟨((small _).sub (small _)).sub ((small _).add (hz.mono (by linarith))), ?_⟩, by simp; abel⟩⟩
  · exact (Set.ncard_image_le K.toFinite).trans ((Nat.card_le_card_of_injective _ inj).trans (Nat.card_zmod _).le)
  · rw [map_sub, ← toZModPow_eq_iff]
    simp only [map_sub, map_add, spec]
    ring

theorem exists_digits_carry_le : ∃ c ≥ (0 : ℝ), ∃ C : ℝ, ∀ {n k : ℕ}, k ≤ n → ∃ S : Digits ℓ n, S.k = k ∧
    S.diff ⊆ ball ι n (k * step E ℓ + c) ∧
    ∀ {a h}, 1 ≤ h → IsRatio ι a h → S.carry (toZModPow n a • ball ι n (k * step E ℓ + c)) ≤ C * h := by
  classical
  obtain ⟨c, c0, full⟩ := exists_mem_ball ι
  have := degree_pos E
  have := step_pos E ℓ
  refine ⟨c + 1, by linarith, 1 + degree E * (c + 7 + step E ℓ), fun {n k} le => ?_⟩
  obtain ⟨S, rfl, sub⟩ := exists_digits ι le (full k)
  rw [add_assoc] at sub
  refine ⟨S, rfl, sub, fun {a h} one ⟨d, b, pos, eq, hd, hb⟩ => ?_⟩
  have bound := carry_le_of_subset_ball ι (S := S) (Y := c + 3 + h) (by linarith)
    (sub.trans (ball_mono ι (by linarith))) subset_rfl
  set K := S.carries (toZModPow n a • ball ι n (S.k * step E ℓ + (c + 1))) with hK
  set K' := S.carries (ball ι n (S.k * step E ℓ + (c + 3 + h))) with hK'
  have into {z} (top : z ∈ S.primePowerIdeal₂) (mem : z ∈ ball ι n (S.k * step E ℓ + (c + 3 + h))) : z ∈ K' :=
    ⟨top, by simpa using Set.add_mem_add (Set.add_mem_add S.zero_mem_diff S.zero_mem_diff) mem⟩
  have count : K.ncard ≤ d * K'.ncard := by
    simp only [Set.ncard_eq_toFinset_card']
    refine card_le_mul_card_image_of_maps_to (f := (d • ·)) (fun z hz => ?_) d fun y _ => ?_
    · obtain ⟨top, u, hu, _, ⟨_, ⟨x', hx', rfl⟩, rfl⟩, rfl⟩ := Set.mem_toFinset.1 hz
      obtain ⟨x, hx, rfl⟩ := add_subset_ball ι sub sub hu
      exact Set.mem_toFinset.2 (into (nsmul_mem top d) ⟨d * x + b * x',
        (((houseLE_natCast hd).mul hx).add ((hb.mul hx').mono (by linarith))).mono (by linarith),
        by simp [← eq]; ring⟩)
    · obtain e | ⟨z, hz⟩ := eq_empty_or_nonempty {z ∈ K.toFinset | d • z = y}
      · exact (congrArg card e).le.trans d.zero_le
      refine (card_le_card_of_injOn (· - z) (fun x hx => ?_) sub_left_injective.injOn).trans
        (IsAddCyclic.card_nsmul_eq_zero_le pos)
      exact mem_filter.2 ⟨mem_univ _, by rw [smul_sub, (mem_filter.1 hx).2, (mem_filter.1 hz).2, sub_self]⟩
  have ne : 0 < K'.ncard := (Set.ncard_pos).2 ⟨0, into (zero_mem _) ⟨0, houseLE_zero, by simp⟩⟩
  have main := log_natCast_mono count
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity), hK, hK', ← Digits.carry, ← Digits.carry] at main
  linear_combination main + hd + bound + degree E * (c + 6 + step E ℓ) * one

variable {ι} in
theorem Extends.exists_denominators {K₀ A₁ A₂ : ℝ} (ext : Extends ι K₀) {m n T : ℕ} [NeZero T]
    (ω : Module.Basis (Fin m) ℤ (𝓞 E)) {s : Finset ℕ} {α : ℕ → ℤ_[ℓ]} (ratio : ∀ q ∈ s, IsRatio ι (α q) (log T))
    (level : (#s + 2) * log T ≤ n * step E ℓ)
    (core : ∀ (N : ℕ) [NeZero N] (Z : ZMod (ℓ ^ n) → ZMod N) (z : ℕ → ZMod N) (K : Set (ZMod N)),
      √(log K.ncard) ≤ K₀ → (∀ q ∈ s, addOrderOf (z q) ≤ T) →
      (∀ q ∈ s, ∀ u u', ∀ e ≤ T, Z (u + u' + e * toZModPow n (α q)) - Z u - Z u' - e • z q ∈ K) →
      ∃ D, 0 < D ∧ rare s z D ≤ A₁ ∧ log D ≤ A₂) :
    ∃ (D : ℕ) (d : ℕ → ℕ), 0 < D ∧ log D ≤ m * A₂ ∧ (∀ q ∈ s, 0 < d q ∧ ∃ b, D * d q * α q = ι b) ∧
      ∑ q ∈ s, log q / q * log (d q) ≤ m * A₁ := by
  choose! d b pos eq hd hb using ratio
  obtain ⟨N, N0, dvd, size⟩ : ∃ N : ℕ, 0 < N ∧ (∀ q ∈ s, d q ∣ N) ∧ log N ≤ #s * log T :=
    ⟨∏ q ∈ s, d q, prod_pos pos, fun _ => dvd_prod_of_mem _, by
      rw [Nat.cast_prod, log_prod fun q hq => mod_cast (pos q hq).ne']
      simpa using sum_le_sum hd⟩
  have := NeZero.of_pos N0
  choose! k hk using dvd
  have eq' (q) (hq : q ∈ s) : ι (k q • b q) = N * α q := by rw [map_nsmul, ← eq q hq, hk q hq]; simp; ring
  let c (i) : 𝓞 E →+ ZMod N := (Int.castAddHom _).comp (ω.coord i).toAddMonoidHom
  have this (i) : ∃ D, 0 < D ∧ rare s (fun q => c i (k q • b q)) D ≤ A₁ ∧ log D ≤ A₂ := by
    obtain ⟨Z, K, -, small, carry⟩ := ext n (c i)
    refine core N (fun u => Z (N * u)) _ K small (fun q hq => ?_) fun q hq u u' e he => ?_
    · refine (addOrderOf_le_of_nsmul_eq_zero (pos q hq) ?_).trans
        (mod_cast (log_le_log_iff (mod_cast pos q hq) (mod_cast NeZero.pos T)).1 (hd q hq))
      rw [map_nsmul, smul_smul, ← hk q hq]
      simp
    have := carry (N * u) (N * u') (e • k q • b q) <| by
      simp only [nsmul_eq_mul]
      exact ((houseLE_natCast (log_natCast_mono he)).mul ((houseLE_natCast
        (log_natCast_mono (Nat.le_of_dvd N0 (Dvd.intro_left _ (hk q hq).symm)))).mul (hb q hq))).mono (by linarith)
    rw [map_nsmul ι, eq' q hq, map_nsmul (c i) e] at this
    convert this using 4
    simp; ring
  choose D D0 few small using this
  let o (q i) := addOrderOf (D i • c i (k q • b q))
  have o0 (q i) : 0 < o q i := addOrderOf_pos _
  have log_eq {f : Fin m → ℕ} (h : ∀ i, 0 < f i) : log (∏ i, f i : ℕ) = ∑ i, log (f i) := by
    rw [Nat.cast_prod, log_prod fun i _ => mod_cast (h i).ne']
  refine ⟨∏ i, D i, fun q => ∏ i, o q i, prod_pos fun i _ => D0 i, ?_, fun q hq => ⟨prod_pos fun i _ => o0 q i, ?_⟩, ?_⟩
  · rw [log_eq D0]
    simpa using sum_le_sum (s := univ) fun i _ => small i
  · have this (i) : (N : ℤ) ∣ ω.repr ((∏ i, o q i * D i) • k q • b q) i := by
      obtain ⟨t, ht⟩ := dvd_prod_of_mem (fun i => o q i * D i) (mem_univ i)
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (show c i _ = 0 from ?_)
      rw [map_nsmul, ht, mul_comm, mul_smul, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero]
    choose y hy using this
    have := congrArg ι (ω.sum_repr ((∏ i, o q i * D i) • k q • b q))
    simp only [hy, mul_smul, ← smul_sum] at this
    rw [map_zsmul, map_nsmul, eq' q hq, prod_mul_distrib, zsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Int.cast_natCast] at this
    exact ⟨∑ i, y i • ω i, mul_left_cancel₀ (Nat.cast_ne_zero.2 N0.ne') (by rw [this]; ring)⟩
  · simp only [log_eq (o0 _), mul_sum]
    exact sum_comm.le.trans ((sum_le_sum fun i _ => few i).trans (by simp))

end FontaineMazurTheory.DeRham.Integral
