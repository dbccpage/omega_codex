import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.FrobeniusRegularisation
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.RingHomExtension

set_option maxHeartbeats 400000

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

local notation "⟦" x "⟧ₜ" => WittVector.teichmuller p x

namespace LiftAux

theorem exists_frac {B F U E : Type} [CommRing B] [CommRing F] [CommRing U] [CommRing E] (r : B →+* F) (inj : Function.Injective r)
    (i : E →+* F) (t : B) (a : B →+* U) (unit : IsUnit (a t)) (onto : ∀ z, ∃ (k : ℕ) (b : B), r (t ^ k) * i z = r b) :
    ∃ α : E →+* U, ∀ z w b, r w * i z = r b → a w * α z = a b := by
  have units (k : ℕ) : IsUnit (a (t ^ k)) := by rw [map_pow]; exact unit.pow k
  have each (z : E) : ∃ u : U, ∀ w b, r w * i z = r b → a w * u = a b := by
    obtain ⟨k, b₀, e⟩ := onto z
    obtain ⟨u, hu⟩ := (units k).dvd (a := a b₀)
    refine ⟨u, fun w b h => (units k).mul_left_cancel ?_⟩
    have : w * b₀ = t ^ k * b := inj (by rw [map_mul, map_mul, ← e, ← h]; ring)
    rw [← map_mul, ← this, map_mul, hu]
    ring
  choose α hα using each
  refine ⟨⟨⟨⟨α, by simpa using hα 1 1 1 (by simp)⟩, fun z z' => ?_⟩, by simpa using hα 0 1 0 (by simp), fun z z' => ?_⟩, hα⟩
  all_goals
    obtain ⟨k, b, e⟩ := onto z
    obtain ⟨k', b', e'⟩ := onto z'
    refine ((units k).mul (units k')).mul_left_cancel ?_
  · have := hα (z * z') (t ^ k * t ^ k') (b * b') (by rw [map_mul, map_mul, map_mul, ← e, ← e']; ring)
    rw [map_mul, map_mul, ← hα _ _ _ e, ← hα _ _ _ e'] at this
    exact this.trans (by ring)
  · have := hα (z + z') (t ^ k * t ^ k') (t ^ k' * b + t ^ k * b') (by
      rw [map_mul, map_add, map_add, map_mul, map_mul, ← e, ← e']; ring)
    rw [map_mul, map_add, map_mul, map_mul, ← hα _ _ _ e, ← hα _ _ _ e'] at this
    exact this.trans (by ring)

variable (p) in
def rp : Bplus p →+* ExtendedRobbaField p := (res p : ExtendedRobbaInterval p →+* ExtendedRobbaField p).comp (Bplus p).val.toRingHom

variable (p) in
def jp : Ainf p →+* Bplus p := (ainfToRobbaInterval p).codRestrict (Bplus p) fun a =>
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin ⟨a, rfl⟩)

theorem norm_map_eq_norm_bplus (b : Bplus p) : ‖rp p b‖ = ‖b‖ := norm_res_eq b.2

theorem rp_injective_frobeniusFixedRing : Function.Injective (rp p) :=
  (injective_iff_map_eq_zero _).2 fun b h => norm_eq_zero.1 (by rw [← norm_map_eq_norm_bplus, h, norm_zero])

theorem norm_p : ‖(p : Bplus p)‖ = 𝐪 := by rw [← norm_map_eq_norm_bplus, map_natCast, norm_p_B]

theorem frobenius_cyclotomicPeriod₂ : frob p (tI p) = p * res p (tI p) := frob_logTeichmuller tiltNorm_epsFlat_sub_one_le

variable (p) in
def tp : Bplus p := ⟨tI p, mem_Bplus (k := 0) (by rw [frobenius_cyclotomicPeriod₂, zero_add, pow_one])⟩

theorem exists_num (z : FrobeniusFixedRing p) : ∃ (k : ℕ) (b : Bplus p), frob p b = p ^ k * rp p b ∧ rp p (tp p ^ k) * z = rp p b := by
  obtain ⟨k, b, fr, e⟩ := z.2
  have : frob p (tI p * b) = p ^ (k + 1) * res p (tI p * b) := by rw [map_mul, map_mul, frobenius_cyclotomicPeriod₂, fr]; ring
  refine ⟨k + 1, ⟨_, mem_Bplus this⟩, this, ?_⟩
  rw [map_pow]
  change res p (tI p) ^ (k + 1) * _ = res p (tI p * b)
  rw [map_mul, ← e]
  ring

theorem near (y : Bplus p) (k : ℕ) : ∃ (l : ℕ) (z : Bplus p) (x : Ainf p), p ^ l * z = jp p x ∧ ‖y - z‖ ≤ ‖(p : Bplus p)‖ ^ k := by
  rw [norm_p]
  obtain ⟨l, x, h⟩ := exists_near_Bplus y.2 (pow_pos (TiltAux.q_pos (p := p)) k)
  refine ⟨l, ((p : ℚ_[p]) ^ l)⁻¹ • jp p x, x, ?_, h⟩
  rw [← map_natCast (algebraMap ℚ_[p] (Bplus p)), ← map_pow, ← Algebra.smul_def,
    smul_inv_smul₀ (pow_ne_zero l (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]

theorem exists_equivariant_extension {T U : Type} [CommRing T] [CommRing U] (tf : ∀ x : T, p * x = 0 → x = 0) (haus : ∀ x : T, (∀ n, (p : T) ^ n ∣ x) → x = 0)
    (prec : ∀ x : ℕ → T, (∀ n, (p : T) ^ n ∣ x (n + 1) - x n) → ∃ L, ∀ n, (p : T) ^ n ∣ L - x n) (f : Ainf p →+* T)
    (dvd : (p : T) ∣ f ⟦pF p⟧ₜ) (κ : T →+* U) (unit : IsUnit (p : U)) :
    ∃ a : Bplus p →+* U, (∀ x, a (jp p x) = κ (f x)) ∧
      ∀ (s : Bplus p →+* Bplus p) (t : Ainf p → Ainf p) (e : T →+* T) (τ : U →+* U), (∀ y, ‖s y‖ ≤ ‖y‖) → (∀ x, s (jp p x) = jp p (t x)) →
        (∀ x, f (t x) = e (f x)) → (∀ z, τ (κ z) = κ (e z)) → ∀ y, a (s y) = τ (a y) := by
  have : NormOneClass (Bplus p) := ⟨by rw [← norm_map_eq_norm_bplus, map_one, norm_one]⟩
  have : NormMulClass (Bplus p) := ⟨fun a b => by rw [← norm_map_eq_norm_bplus, map_mul, norm_mul, norm_map_eq_norm_bplus, norm_map_eq_norm_bplus]⟩
  have unit' : IsUnit (p : Bplus p) := by
    rw [← map_natCast (algebraMap ℚ_[p] (Bplus p))]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).map _
  have le : Ideal.span {(p : Ainf p), ⟦pF p⟧ₜ} ≤ (Ideal.span {(p : T)}).comap f := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 (by rw [map_natCast]))
    · exact Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 dvd)
  obtain ⟨a, base, -, comm, -⟩ := LocalGlobalCompatibility.NormOfPrime.exists_from_ball (B := Bplus p) (p := p) unit' (by rw [norm_p]; exact TiltAux.q_lt_one) tf haus prec
    (jp p) norm_toInterval_le_one near f (fun x k h => by
      rw [norm_p] at h
      have := Ideal.mem_comap.1 (Ideal.le_comap_pow f k (Ideal.pow_right_mono le k (mem_pow_of_norm_le h)))
      rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this) κ unit
  exact ⟨a, base, comm⟩

end LiftAux

open LiftAux in
theorem exists_lift {T U : Type} [CommRing T] [CommRing U] (tf : ∀ x : T, p * x = 0 → x = 0) (haus : ∀ x : T, (∀ n, (p : T) ^ n ∣ x) → x = 0)
    (prec : ∀ x : ℕ → T, (∀ n, (p : T) ^ n ∣ x (n + 1) - x n) → ∃ L, ∀ n, (p : T) ^ n ∣ L - x n) (f : Ainf p →+* T)
    (dvd : (p : T) ∣ f ⟦pF p⟧ₜ) (κ : T →+* U) (unit : IsUnit (p : U)) (mu : ∀ n : ℕ, IsUnit (κ (f (⟦epsF p⟧ₜ ^ p ^ n - 1)))) :
    ∃ α : FrobeniusFixedRing p →+* U, (∀ c : ℤ_[p], α (algebraMap ℚ_[p] _ c) = κ (f (zW p c))) ∧
      (∀ (g : PadicAbsoluteGaloisGroup₃ p) (e : T →+* T) (τ : U →+* U), (∀ a, f (WittVector.map (flatMap g) a) = e (f a)) → (∀ z, τ (κ z) = κ (e z)) →
        ∀ z z' : FrobeniusFixedRing p, (z' : ExtendedRobbaField p) = g • (z : ExtendedRobbaField p) → α z' = τ (α z)) ∧
      ∀ (e : T →+* T) (τ : U →+* U), (∀ a, f (WittVector.frobenius a) = e (f a)) → (∀ z, τ (κ z) = κ (e z)) → ∀ z, τ (α z) = α z := by
  obtain ⟨a, base, comm⟩ := exists_equivariant_extension tf haus prec f dvd κ unit
  have ut : IsUnit (a (tp p)) := by
    obtain ⟨n, u, hu, e⟩ := exists_cyclotomicPeriod_mul_eq (p := p)
    have : tp p * ⟨u, hu⟩ = jp p (⟦epsF p⟧ₜ ^ p ^ n - 1) := Subtype.ext e
    have h := mu n
    rw [← base, ← this, map_mul] at h
    exact isUnit_of_mul_isUnit_left h
  obtain ⟨α, hα⟩ := exists_frac (rp p) rp_injective_frobeniusFixedRing (FrobeniusFixedRing p).val.toRingHom (tp p) a ut fun z =>
    (exists_num z).imp fun _ h => h.imp fun _ h => h.2
  replace hα : ∀ (z : FrobeniusFixedRing p) w b, rp p w * z = rp p b → a w * α z = a b := hα
  have move {s : Bplus p →+* Bplus p} {τ : U →+* U} (h : ∀ y, a (s y) = τ (a y)) {z z' : FrobeniusFixedRing p} {k : ℕ} {b : Bplus p}
      (e : rp p (tp p ^ k) * z = rp p b) (e' : rp p (s (tp p ^ k)) * z' = rp p (s b)) : α z' = τ (α z) := by
    have := hα _ _ _ e'
    rw [h, h, ← hα _ _ _ e, map_mul, map_pow] at this
    exact ((ut.pow k).map τ).mul_left_cancel this
  refine ⟨α, fun c => ?_, fun g e τ he hτ z z' h => ?_, fun e τ he hτ z => ?_⟩
  · have := hα (algebraMap ℚ_[p] _ c) 1 (jp p (zW p c)) (by rw [map_one, one_mul]; exact (jB_zW_eq_algebraMap c).symm)
    rwa [map_one, one_mul, base] at this
  · obtain ⟨s, hs⟩ : ∃ s : Bplus p →+* Bplus p, ∀ y, (s y : ExtendedRobbaInterval p) = robbaIntervalMap (.gal g) y :=
      ⟨((robbaIntervalMap (.gal g) : ExtendedRobbaInterval p →+* ExtendedRobbaInterval p).comp (Bplus p).val.toRingHom).codRestrict (Bplus p) fun y => smul_mem_Bplus g y.2, fun _ => rfl⟩
    have rs (y : Bplus p) : rp p (s y) = robbaMap (.gal g) (rp p y) := (congrArg (res p) (hs y)).trans (res_robbaIntervalMap _ _)
    obtain ⟨k, b, -, eq⟩ := exists_num z
    refine move (comm s _ e τ (fun y => ?_) (fun x => Subtype.ext ((hs _).trans (robbaIntervalMap_toInterval _ x))) he hτ) eq ?_
    · rw [← norm_map_eq_norm_bplus, rs, norm_robbaMap, norm_map_eq_norm_bplus]
    · rw [rs, rs, h, smul_eq_robbaMap, ← map_mul, eq]
  · obtain ⟨s, hs⟩ := exists_frob_Bplus (p := p)
    replace hs : ∀ y, rp p (s y) = frob p y := hs
    obtain ⟨k, b, fr, eq⟩ := exists_num z
    refine (move (comm s _ e τ (fun y => ?_) (fun x => rp_injective_frobeniusFixedRing (hs _)) he hτ) eq ?_).symm
    · rw [← norm_map_eq_norm_bplus, hs]
      exact le_max_right _ _
    · have : frob p (tp p) = p * rp p (tp p) := frobenius_cyclotomicPeriod₂
      rw [hs b, fr, ← eq, map_pow, map_pow, map_pow, hs, this]
      ring

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
