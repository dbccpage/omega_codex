import Gln.Reciprocity.FontaineMazur.WittVectors.Approximation

noncomputable section

open NumberField IsDedekindDomain FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods

namespace FontaineMazurTheory.Witt

open PeriodRingTheory (GalK Ainf fr)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {k : ℕ} {X X' Y Y' : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)} {x x' : Bmax ℓ} {O : Type} [CommRing O]

local notation "ι" => PeriodRingTheory.ιb ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "♯" => PeriodRingTheory.sharp ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)
local notation "bar" => Ideal.Quotient.mk (Ideal.span {(ℓ : PadicAlgClosureIntegers₄ ℓ)})

theorem map_frobenius {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (b : WittVector ℓ R) :
    WittVector.map f b.frobenius = (WittVector.map f b).frobenius := (WittVector.frobenius_isPoly ℓ).map f b

theorem map_mem_inside {θ : O →+* PadicAlgClosureIntegers₄ ℓ} {b : WittVector ℓ O} {J} : WittVector.map θ b ∈ inside ℓ k J ↔ b ∈ inside ℓ k (J.comap θ) := by
  simp [mem_inside]

theorem map_mem_admissible {θ : O →+* PadicAlgClosureIntegers₄ ℓ} {b : WittVector ℓ O} {J} :
    WittVector.map θ b ∈ admissible ℓ k J ↔ b ∈ admissible ℓ k (J.comap θ) := by simp [mem_admissible, ← map_mem_inside]

theorem ell_mem_openBall : (ℓ : PadicAlgClosureIntegers₄ ℓ) ∈ openBall ℓ := ball_le_openBall one_pos (ell_mem_ball le_rfl)

variable (ℓ k) in
abbrev half := vanishing k (ball ℓ 2⁻¹)

theorem one_le_half : vanishing k (ball ℓ 1) ≤ half ℓ k := vanishing_anti (by norm_num)

theorem half_le_inside : half ℓ k ≤ inside ℓ k (openBall ℓ) := fun _ h => (Vanishes.mono h (ball_le_openBall (by norm_num))).mem

theorem add_pow_mul_modEq (X Y : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)) : X + ℓ ^ k * Y ≡ X [SMOD vanishing k (ball ℓ 1)] :=
  SModEq.sub_mem.2 (add_sub_cancel_left X _ ▸ vanishes_of_mem (Ideal.mul_mem_right Y _ (pow_mem_inside (ell_mem_ball le_rfl))))

def Lifts (k : ℕ) (Y : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)) (x : Bmax ℓ) : Prop :=
  ∃ a, x - ι a ∈ Periods.deep ℓ ∧ WittVector.map bar Y = WittVector.map (PreTilt.coeff (k - 1)) a

theorem lifts_intCast (c : ℤ) : Lifts k (c : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)) c := ⟨c, by simp, by simp⟩

theorem lifts_natCast (c : ℕ) : Lifts k (c : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)) c := ⟨c, by simp, by simp⟩

theorem lifts_pow (n : ℕ) : Lifts k (ℓ ^ n : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)) (ℓ ^ n) := by
  simpa only [Nat.cast_pow] using lifts_natCast (ℓ := ℓ) (k := k) (ℓ ^ n)

namespace Lifts

theorem add : Lifts k Y x → Lifts k Y' x' → Lifts k (Y + Y') (x + x') := fun ⟨a, h, eq⟩ ⟨a', h', eq'⟩ =>
  ⟨a + a', by rw [map_add, add_sub_add_comm]; exact add_mem h h', by rw [map_add, map_add, eq, eq']⟩

theorem mul : Lifts k Y x → Lifts k Y' x' → Lifts k (Y * Y') (x * x') := fun ⟨a, h, eq⟩ ⟨a', h', eq'⟩ =>
  ⟨a * a', by rw [map_mul]; exact Ideal.mul_sub_mul_mem _ h h', by rw [map_mul, map_mul, eq, eq']⟩

theorem sub (h : Lifts k Y x) (h' : Lifts k Y' x') : Lifts k (Y - Y') (x - x') := by
  simpa [sub_eq_add_neg] using h.add ((lifts_intCast (-1)).mul h')

theorem congr (h : Lifts k Y x) (mem : x' - x ∈ Periods.deep ℓ) : Lifts k Y x' :=
  h.imp fun _ => .imp_left fun h => sub_add_sub_cancel x' x _ ▸ add_mem mem h

theorem frobenius : Lifts k Y x → Lifts k Y.frobenius (fr x) := fun ⟨a, h, eq⟩ =>
  ⟨a.frobenius, by rw [← show fr (ι a) = ι a.frobenius from PeriodRingTheory.fr_ιB a, ← map_sub]; exact fr_mem_deep h,
    by rw [map_frobenius, map_frobenius, eq]⟩

theorem smul (g : GalK ℚ_[ℓ]) : Lifts k Y x → Lifts k (conj g Y) (g • x) := fun ⟨a, h, eq⟩ =>
  ⟨conj g a, by rw [← PeriodRingTheory.smul_ιb, ← smul_sub]; exact smul_mem_deep g h,
    WittVector.ext fun i => (PeriodRingTheory.coeff_tiltMap (MulSemiringAction.toRingHom _ _ g) (congrArg (·.coeff i) eq)).symm⟩

theorem unique (h : Lifts k Y x) (h' : Lifts k Y' x) : Y ≡ Y' [SMOD vanishing k (ball ℓ 1)] := SModEq.sub_mem.2 fun i hi => by
  obtain ⟨a, mem, eq⟩ := h.sub h'
  have zero := PeriodRingTheory.coeff_eq_zero_iff.2 (norm_coeff_le (a := a) (by simpa using mem) i)
  have pow (m) : PreTilt.coeff (i + m) (a.coeff i) ^ ℓ ^ m = 0 := by
    induction m with
    | zero => simpa using zero
    | succ m ih => rwa [pow_succ', pow_mul, ← add_assoc, PreTilt.coeff_pow_p]
  rw [ball_one, ← Ideal.Quotient.eq_zero_iff_mem, map_pow, ← WittVector.map_coeff, eq, ← pow (k - 1 - i), Nat.add_sub_cancel' (by omega)]
  rfl

end Lifts

variable (k) in
theorem exists_lifts_of_isSmall (h : IsSmall x) : ∃ Y ∈ inside ℓ k (openBall ℓ), Lifts k Y x := by
  obtain ⟨a, small, mem⟩ := h
  obtain ⟨Y, eq⟩ := WittVector.map_surjective bar Ideal.Quotient.mk_surjective (WittVector.map (PreTilt.coeff (k - 1)) a)
  refine ⟨Y, mem_inside.2 fun i _ => ?_, a, mem, eq⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_ell_pos (ℓ := ℓ)) (ℓ ^ (k - 1))) (small i)
  rw [← norm_pow, ← map_pow] at hn
  refine Ideal.IsPrime.mem_of_pow_mem inferInstance n (ball_le_openBall one_pos ?_)
  rw [ball_one, ← Ideal.Quotient.eq_zero_iff_mem, map_pow, ← WittVector.map_coeff, eq, WittVector.map_coeff, ← map_pow]
  exact PeriodRingTheory.coeff_eq_zero_iff.2 hn.le

theorem exists_add_pow_mul {c c' : ℤ_[ℓ]} (h : c.toZModPow k = c'.toZModPow k) : ∃ z, c = c' + ℓ ^ k * z := by
  rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  exact h.imp fun _ => eq_add_of_sub_eq'

structure Represents (k : ℕ) (X : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)) (x : Bmax ℓ) : Prop where
  mem : X ∈ admissible ℓ k (openBall ℓ)
  exists_lifts : ∃ Y, Lifts k Y x ∧ X ≡ Y [SMOD half ℓ k]

theorem represents_algebraMap (c : ℤ_[ℓ]) : Represents k ((c.toZModPow k).val : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)) (algebraMap _ _ c) := by
  obtain ⟨z, eq⟩ := exists_add_pow_mul (k := k) (c := c) (c' := (c.toZModPow k).val) (by rw [map_natCast, ZMod.natCast_zmod_val])
  obtain ⟨Y, hY⟩ : ∃ Y, Lifts k Y (algebraMap _ (Bmax ℓ) z) := (WittVector.map_surjective bar Ideal.Quotient.mk_surjective _).imp fun _ h =>
    ⟨_, (sub_eq_zero.2 (algebraMap_int z)).symm ▸ zero_mem _, h⟩
  generalize (c.toZModPow k).val = m at eq ⊢
  exact ⟨natCast_mem .., _, by simpa [eq] using (lifts_natCast m).add ((lifts_pow k).mul hY), ((add_pow_mul_modEq _ Y).mono one_le_half).symm⟩

theorem represents_natCast (c : ℕ) : Represents k (c : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)) c := ⟨natCast_mem .., _, lifts_natCast c, .rfl⟩

namespace Represents

theorem add : Represents k X x → Represents k X' x' → Represents k (X + X') (x + x') :=
  fun ⟨m, _, h, eq⟩ ⟨m', _, h', eq'⟩ => ⟨add_mem m m', _, h.add h', eq.add eq'⟩

theorem mul : Represents k X x → Represents k X' x' → Represents k (X * X') (x * x') :=
  fun ⟨m, _, h, eq⟩ ⟨m', _, h', eq'⟩ => ⟨mul_mem m m', _, h.mul h', eq.mul eq'⟩

theorem frobenius : Represents k X x → Represents k X.frobenius (fr x) := fun ⟨m, Y, h, eq⟩ =>
  ⟨frobenius_mem_admissible ell_mem_openBall m, _, h.frobenius,
    SModEq.sub_mem.2 (map_sub WittVector.frobenius X Y ▸ frobenius_mem_vanishing (ell_mem_ball (by norm_num)) (SModEq.sub_mem.1 eq))⟩

theorem unique : Represents k X x → Represents k X' x → X ≡ X' [SMOD half ℓ k] :=
  fun ⟨_, _, h, eq⟩ ⟨_, _, h', eq'⟩ => (eq.trans ((h.unique h').mono one_le_half)).trans eq'.symm

theorem congr (h : Represents k X x) (mem : x' - x ∈ Periods.deep ℓ) : Represents k X x' := ⟨h.1, h.2.imp fun _ => .imp_left (·.congr mem)⟩

theorem of_modEq (h : Represents k X x) (eq : X' ≡ X [SMOD half ℓ k]) : Represents k X' x :=
  ⟨sub_add_cancel X' X ▸ add_mem (admissible_of_mem (half_le_inside (SModEq.sub_mem.1 eq))) h.1, h.2.imp fun _ => .imp_right eq.trans⟩

end Represents

def listed (k : ℕ) (θ : O →+* PadicAlgClosureIntegers₄ ℓ) : Subalgebra ℤ_[ℓ] (Bmax ℓ) where
  carrier := {x | ∃ b, Represents k (WittVector.map θ b) x}
  add_mem' := fun ⟨b, h⟩ ⟨b', h'⟩ => ⟨b + b', by rw [map_add]; exact h.add h'⟩
  mul_mem' := fun ⟨b, h⟩ ⟨b', h'⟩ => ⟨b * b', by rw [map_mul]; exact h.mul h'⟩
  algebraMap_mem' c := ⟨(c.toZModPow k).val, by rw [map_natCast]; exact represents_algebraMap c⟩

theorem mem_listed_of_isSmall (h : IsSmall x) : x ∈ listed k (.id _) :=
  (exists_lifts_of_isSmall k h).imp fun Y h => ⟨admissible_of_mem h.1, Y, h.2, .rfl⟩

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl ℓ) {n : Type} [Fintype n] [DecidableEq n]

variable (ℓ) in
def degreeBound (c k : ℕ) : ℕ := ℓ ^ (2 * ((3 + k + ℓ * k) * k) + k * c)

theorem exists_represents_conj {R : Gal(Ω/ℚ) →* Matrix n n ℤ_[ℓ]} (cont : Continuous R) {c : ℕ} (hc : Fintype.card n * Fintype.card n ≤ c)
    {Ψ : n → Bmax ℓ} (mem : ∀ a, Ψ a ∈ listed k (.id _)) (fixed : ∀ g a, ∑ b, R (Periods.restrict e g) a b • g • Ψ b = Ψ a) (a : n) :
    ∃ v : WittVector ℓ (𝓞 Ω), (∀ᶠ γ in narrow Ω (degreeBound ℓ c k), conj γ v = v) ∧
      ∀ γ, Represents k (WittVector.map (ringOfIntegersToZbar e) (conj γ v)) (∑ b, R γ⁻¹ a b • Ψ b) := by
  let R' : Gal(Ω/ℚ) →* Matrix n n (ZMod (ℓ ^ k)) := (PadicInt.toZModPow k).mapMatrix.toMonoidHom.comp R
  have residue : Continuous (PadicInt.toZModPow (p := ℓ) k) := continuous_of_continuousAt_zero _ <| tendsto_const_nhds.congr' <| by
    filter_upwards [Metric.closedBall_mem_nhds 0 (zpow_pos (Nat.cast_pos.2 hℓ.out.pos) (-k : ℤ))] with z hz
    rwa [map_zero, eq_comm, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← mem_closedBall_zero_iff]
  let N₀ : Level Ω := ⟨⟨R'.ker, (isOpen_discrete {1}).preimage (cont.matrix_map residue)⟩, R'.normal_ker⟩
  have index : R'.ker.index ≤ ℓ ^ (k * c) := by
    rw [← R'.ker_toHomUnits, Subgroup.index_ker]
    refine (Nat.card_le_card_of_injective _ (Matrix.of.symm.injective.comp (Units.val_injective.comp Subtype.val_injective))).trans ?_
    simpa [← pow_mul, mul_assoc] using Nat.pow_le_pow_right hℓ.out.pos (Nat.mul_le_mul_left k hc)
  have sum (z : n → ℤ_[ℓ]) : ∃ Y, Lifts k Y (∑ b, z b • Ψ b) ∧ Represents k Y (∑ b, z b • Ψ b) := by
    obtain ⟨_, h⟩ := (listed k (.id _)).sum_mem (t := .univ) fun b _ => Subalgebra.smul_mem _ (mem b) (z b)
    exact h.2.imp fun _ => .imp_right (h.of_modEq ·.symm)
  choose f lifts represents using sum
  refine (exists_approximation e (J := 3 + k + ℓ * k) ?_ N₀ ?_ (fun γ => f (R γ⁻¹ a)) (fun γ ν hν => ?_) fun g γ => (lifts _).unique ?_).imp
    fun v => .imp_right fun h γ => (represents _).of_modEq (h γ)
  · rw [pow_add, pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ k.lt_two_pow_self.le) (Nat.pow_le_pow_left ℓ.lt_two_pow_self.le _)
  · rw [degreeBound, pow_add, pow_mul ℓ 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left hℓ.out.two_le 2) _) index
  · have same : R' (γ * ν)⁻¹ = R' γ⁻¹ := by rw [mul_inv_rev, map_mul, R'.mem_ker.1 (inv_mem hν), one_mul]
    choose z hz using fun b => exists_add_pow_mul (c := R (γ * ν)⁻¹ a b) (c' := R γ⁻¹ a b) (congrFun₂ same a b)
    refine ((lifts _).unique ?_).trans (add_pow_mul_modEq _ (f z))
    convert (lifts _).add ((lifts_pow k).mul (lifts z)) using 1
    simp only [hz, Algebra.smul_def, map_add, map_mul, map_pow, map_natCast, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  convert (lifts _).smul g using 1
  conv_lhs => enter [2, b]; rw [← fixed g b]
  simp only [Finset.smul_sum, smul_smul, smul_comm g]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, ← map_mul, mul_inv_rev, inv_mul_cancel_right]

theorem exists_represents_period {ρ : Gal(Ω/ℚ) →* Matrix n n ℤ_[ℓ]} (cont : Continuous ρ) {c w : ℕ} (hc : Fintype.card n * Fintype.card n ≤ c)
    {Ψ : n → Bmax ℓ} (mem : ∀ a, Ψ a ∈ listed k (.id _)) (period : Periods.IsPeriod (fun g => ρ (Periods.restrict e g)) w Ψ) (a : n) :
    ∃ v : WittVector ℓ (𝓞 Ω), (∀ᶠ γ in narrow Ω (degreeBound ℓ c k), conj γ v = v) ∧
      ∀ γ, Represents k (WittVector.map (ringOfIntegersToZbar e) (conj γ v)) ((cyclo ℓ γ : ℤ_[ℓ]) ^ w • ∑ b, ρ γ⁻¹ a b • Ψ b) := by
  let R : Gal(Ω/ℚ) →* Matrix n n ℤ_[ℓ] := ⟨⟨fun γ => (cyclo ℓ γ⁻¹ : ℤ_[ℓ]) ^ w • ρ γ, by simp⟩, fun _ _ => by simp [smul_smul, mul_pow]⟩
  have apply (γ a b) : R γ a b = (cyclo ℓ γ⁻¹ : ℤ_[ℓ]) ^ w * ρ γ a b := rfl
  have χ : Continuous (cyclo ℓ : Gal(Ω/ℚ) → _) := cyclotomicCharacter.continuous ℓ ℚ Ω
  simpa only [apply, inv_inv, mul_smul, ← Finset.smul_sum] using exists_represents_conj e (R := R)
    (((Units.continuous_val.comp (χ.comp continuous_inv)).pow w).smul cont) hc mem (fun g a => by
      simp only [apply, mul_smul, ← Finset.smul_sum, period g a]
      simp [smul_smul, ← mul_pow]) a

theorem exists_represents_twoPiI {c : ℕ} (hc : 1 ≤ c) (k w : ℕ) : ∃ v : WittVector ℓ (𝓞 Ω), (∀ j, entries k v j ≠ 0) ∧
    (∀ᶠ γ in narrow Ω (degreeBound ℓ c k), conj γ v = v) ∧
      ∀ γ : Gal(Ω/ℚ), Represents k (WittVector.map (ringOfIntegersToZbar e) (conj γ v)) ((cyclo ℓ γ : ℤ_[ℓ]) ^ w • twoPiI ℓ ^ w) := by
  obtain ⟨v, fixed, h⟩ := exists_represents_period e (k := k) (n := Unit) (ρ := 1) (w := w) (Ψ := fun _ => twoPiI ℓ ^ w) continuous_const hc
    (fun _ => Subalgebra.pow_mem _ (mem_listed_of_isSmall (isSmall_twoPiI (ℓ := ℓ))) w) (fun g _ => by simp [smul_pow', smul_twoPiI, smul_pow]) ()
  obtain ⟨m, hm⟩ := (Filter.eventually_all.2 fun j => (Function.Injective.tendsto_cofinite (f := fun m : ℕ => entries k v j + ℓ ^ k * m)
    (by simp [Function.Injective, hℓ.out.ne_zero])).eventually (Filter.eventually_cofinite_ne 0)).exists
  refine ⟨v + ℓ ^ k * m, by simpa using hm, fixed.mono fun _ h => by simp [h], fun γ => ?_⟩
  simpa using (h γ).of_modEq ((add_pow_mul_modEq _ m).mono one_le_half)

end FontaineMazurTheory.Witt
