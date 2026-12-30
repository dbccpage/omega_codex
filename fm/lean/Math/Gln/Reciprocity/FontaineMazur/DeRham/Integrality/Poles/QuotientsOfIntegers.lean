import Gln.Reciprocity.FontaineMazur.Traces.Growth.DigitSets
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Eigenvalues

noncomputable section

open Real NumberField FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Growth

namespace FontaineMazurTheory.DeRham.Integral.Poles

variable {E : Type} [Field E] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (ι : 𝓞 E →+* ℤ_[ℓ]) {a b : ℤ_[ℓ]}
  {u h u' h' : ℝ} {w y : 𝓞 E}

def IsQuotient (a : ℤ_[ℓ]) (u h : ℝ) : Prop := ∃ z y, z ≠ 0 ∧ a * ι z = ι y ∧ HouseLE z u ∧ HouseLE y h

def IsUnitQuotient (a : ℤ_[ℓ]) (u h : ℝ) : Prop :=
  ∃ z y, IsUnit (ι z) ∧ a * ι z = ι y ∧ HouseLE z u ∧ HouseLE y h

variable {ι}

theorem houseLE_natCast (n : ℕ) : HouseLE (n : 𝓞 E) (log n) := fun σ => by
  simpa using le_exp_log n

theorem houseLE_pow (hy : HouseLE y h) (n : ℕ) : HouseLE (y ^ n) (n * h) := by
  induction n with
  | zero => simpa using houseLE_one le_rfl
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul hy

theorem IsQuotient.mono (q : IsQuotient ι a u h) (hu : u ≤ u') (hh : h ≤ h') : IsQuotient ι a u' h' :=
  let ⟨z, y, ne, eq, hz, hy⟩ := q; ⟨z, y, ne, eq, hz.mono hu, hy.mono hh⟩

theorem IsUnitQuotient.mono (q : IsUnitQuotient ι a u h) (hu : u ≤ u') (hh : h ≤ h') :
    IsUnitQuotient ι a u' h' :=
  let ⟨z, y, ne, eq, hz, hy⟩ := q; ⟨z, y, ne, eq, hz.mono hu, hy.mono hh⟩

theorem IsQuotient.enlarge (q : IsQuotient ι a h h) (le : h ≤ h') : IsQuotient ι a h' h' := q.mono le le

theorem isQuotient_map (hy : HouseLE y h) : IsQuotient ι (ι y) 0 h :=
  ⟨1, y, one_ne_zero, by simp, houseLE_one le_rfl, hy⟩

theorem IsQuotient.mul (q : IsQuotient ι a u h) (q' : IsQuotient ι b u' h') :
    IsQuotient ι (a * b) (u + u') (h + h') :=
  let ⟨z, y, ne, eq, hz, hy⟩ := q; let ⟨z', y', ne', eq', hz', hy'⟩ := q'
  ⟨z * z', y * y', mul_ne_zero ne ne', by simp only [map_mul, ← eq, ← eq']; ring, hz.mul hz', hy.mul hy'⟩

theorem IsQuotient.add (q : IsQuotient ι a h h) (q' : IsQuotient ι b h' h') :
    IsQuotient ι (a + b) (h + h' + 1) (h + h' + 1) :=
  let ⟨z, y, ne, eq, hz, hy⟩ := q; let ⟨z', y', ne', eq', hz', hy'⟩ := q'
  ⟨z * z', y * z' + z * y', mul_ne_zero ne ne', by simp only [map_mul, map_add, ← eq, ← eq']; ring,
    (hz.mul hz').mono (by linarith), (hy.mul hz').add (hz.mul hy')⟩

theorem IsQuotient.neg (q : IsQuotient ι a u h) : IsQuotient ι (-a) u h :=
  let ⟨z, y, ne, eq, hz, hy⟩ := q; ⟨z, -y, ne, by simp [eq], hz, hy.neg⟩

variable [NumberField E]

variable (ι) in
theorem map_ne (ne : w ≠ 0) : ι w ≠ 0 := (map_ne_zero_iff ι (Eigenvalues.injective_of_charZero ι)).2 ne

theorem IsQuotient.div (q : IsQuotient ι (a * b) u h) (q' : IsQuotient ι b u' h') (hb : b ≠ 0) :
    IsQuotient ι a (u + h') (h + u') :=
  let ⟨z, y, ne, eq, hz, hy⟩ := q; let ⟨z', y', ne', eq', hz', hy'⟩ := q'
  ⟨z * y', y * z', mul_ne_zero ne fun e => mul_ne_zero hb (map_ne ι ne') (by simp [eq', e]),
    by simp only [map_mul, ← eq, ← eq']; ring, hz.mul hy', hy.mul hz'⟩

theorem IsQuotient.houseLE (q : IsQuotient ι a h h) (eq : a * ι w = ι y) (hw : HouseLE w u) :
    HouseLE y (u + h + degree E * h) := by
  obtain ⟨z, y', ne, eq', hz, hy'⟩ := q
  have : y * z = w * y' := Eigenvalues.injective_of_charZero ι (by simp only [map_mul, ← eq, ← eq']; ring)
  exact hz.norm_div_le ι ne (hw.mul hy') (by rw [← this]; rfl)

theorem IsQuotient.exists_nat (q : IsQuotient ι a u h) :
    ∃ d : ℕ, 0 < d ∧ log d ≤ degree E * u ∧ ∃ y, a * d = ι y := by
  obtain ⟨z, y, ne, eq, hz, -⟩ := q
  obtain ⟨d, pos, ⟨k, hk⟩, le⟩ := hz.exists_dvd ne
  obtain ⟨σ⟩ : Nonempty (E →+* ℂ) := inferInstance
  refine ⟨d, pos, (log_le_iff_le_exp (mod_cast pos)).2 ?_, y * k, ?_⟩
  · grw [le σ, hz σ, ← exp_add]; exact exp_le_exp.2 (by linarith)
  · rw [← map_natCast ι, hk, map_mul, map_mul, ← eq, mul_assoc]

theorem isUnit_iff_not_dvd : IsUnit a ↔ ¬(ℓ : ℤ_[ℓ]) ∣ a := by
  rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff, not_not]

variable (ι)

theorem exists_cofactor : ∃ x, IsUnit (ι x) ∧ ∀ y, (ℓ : ℤ_[ℓ]) ∣ ι y → (ℓ : 𝓞 E) ∣ y * x := by
  obtain ⟨A, eq⟩ : (Ideal.span {(ℓ : ℤ_[ℓ])}).comap ι ∣ Ideal.span {(ℓ : 𝓞 E)} := by
    simp [Ideal.dvd_iff_le, Ideal.mem_span_singleton]
  obtain ⟨x, mem, unit⟩ : ∃ x ∈ A, ¬(ℓ : ℤ_[ℓ]) ∣ ι x := by
    by_contra! all
    have : Ideal.span {(ℓ : 𝓞 E)} ≤ (Ideal.span {(ℓ : ℤ_[ℓ]) * ℓ}).comap ι := by
      rw [eq, Ideal.mul_le]
      simp only [Ideal.mem_comap, Ideal.mem_span_singleton, map_mul]
      exact fun y hy x hx => mul_dvd_mul hy (all x hx)
    exact PadicInt.prime_p.not_unit (PadicInt.prime_p.squarefree (ℓ : ℤ_[ℓ])
      (by simpa [Ideal.mem_span_singleton] using this))
  exact ⟨x, isUnit_iff_not_dvd.2 unit, fun y hy => Ideal.mem_span_singleton.1
    (eq.ge (Ideal.mul_mem_mul (Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 hy)) mem))⟩

theorem exists_unit : ∃ C ≥ (1 : ℝ), ∀ d : ℕ, 0 < d → ∃ z, IsUnit (ι z) ∧ HouseLE z (C * log d) ∧
    ∀ a y, a * d = ι y → ∃ y', a * ι z = ι y' := by
  obtain ⟨x, unit, hx⟩ := exists_cofactor ι
  have logpos : 0 < log ℓ := log_pos (mod_cast hℓ.out.one_lt)
  obtain ⟨C, one, large⟩ := exists_ge_ge 1 (log (house (x : E)) / log ℓ)
  have small : HouseLE x (C * log ℓ) := (houseLE_iff.2 (le_exp_log _)).mono ((div_le_iff₀ logpos).1 large)
  refine ⟨C, one, fun d => ?_⟩
  induction d using Nat.strong_induction_on with | _ d ih =>
  intro pos
  by_cases dvd : ℓ ∣ d
  · obtain ⟨d, rfl⟩ := dvd
    have := hℓ.out.pos
    have pos : 0 < d := Nat.pos_of_mul_pos_left pos
    obtain ⟨z, hz, le, clear⟩ := ih d (lt_mul_left pos hℓ.out.one_lt) pos
    refine ⟨x * z, map_mul ι x z ▸ unit.mul hz, ?_, fun a y eq => ?_⟩
    · rw [Nat.cast_mul, log_mul (by positivity) (by positivity), mul_add]; exact small.mul le
    push_cast at eq
    obtain ⟨y', e⟩ := hx y ⟨a * d, by rw [← eq]; ring⟩
    replace e := congrArg ι e
    simp only [map_mul, map_natCast, ← mul_assoc] at e ⊢
    exact clear _ y' (mul_left_cancel₀ PadicInt.prime_p.ne_zero (by linear_combination e + ι x * eq))
  · refine ⟨d, ?_, (houseLE_natCast d).mono (le_mul_of_one_le_left (log_natCast_nonneg d) one),
      fun a y eq => ⟨y, by simpa⟩⟩
    rw [map_natCast, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact hℓ.out.coprime_iff_not_dvd.2 dvd

theorem exists_isUnitQuotient : ∃ C ≥ (0 : ℝ), ∀ {a h}, 0 ≤ h → IsQuotient ι a h h →
    IsUnitQuotient ι a (C * h) (C * h) := by
  obtain ⟨C, one, hC⟩ := exists_unit ι
  have k := degree_pos E
  refine ⟨C * degree E + 1 + degree E, by positivity, fun {a h} nonneg q => ?_⟩
  obtain ⟨d, pos, le, y, eq⟩ := q.exists_nat
  obtain ⟨z, unit, hz, clear⟩ := hC d pos
  obtain ⟨y, eq⟩ := clear a y eq
  replace hz := hz.mono (h' := C * (degree E * h)) (by gcongr)
  exact ⟨z, y, unit, eq, hz.mono (by nlinarith), (q.houseLE eq hz).mono (by linarith)⟩

theorem dvd_of_isIntegral {K : Type} [Field K] [CharZero K] (g : 𝓞 E →+* K) {x : K} (hx : IsIntegral ℤ x)
    (ne : w ≠ 0) (eq : x * g w = g y) : w ∣ y := by
  have inj := Eigenvalues.injective_of_charZero g
  obtain ⟨f, hf⟩ : ∃ f : E →+* K, ∀ z : 𝓞 E, f z = g z := ⟨_, IsFractionRing.lift_algebraMap inj⟩
  have : f (y / w) = x := by rw [map_div₀, hf, hf, ← eq, mul_div_cancel_right₀ _ ((map_ne_zero_iff g inj).2 ne)]
  rw [← this] at hx
  exact ⟨⟨_, (isIntegral_algHom_iff f.toIntAlgHom f.injective).1 hx⟩,
    RingOfIntegers.ext (mul_div_cancel₀ (y : E) (b := (w : E)) (by simpa using ne)).symm⟩

theorem dvd_of_pow_dvd {d J : ℕ} (ne : w ≠ 0) (pos : 0 < d) (dvd : w ^ J ∣ d * y ^ J)
    (lt : d ^ Module.finrank ℚ E < 2 ^ J) : w ∣ y := by
  have ne' : Ideal.span {w} ≠ 0 := by simpa using ne
  obtain ⟨A, B, G, coprime, hA, hB⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ ne' (Ideal.span {y})
  rw [← hA] at ne'
  rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.dvd_iff_le] at dvd ⊢
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, ← hA,
    ← hB, mul_pow, mul_pow, mul_left_comm, mul_dvd_mul_iff_left (pow_ne_zero _ (left_ne_zero_of_mul ne'))] at dvd
  have := map_dvd Ideal.absNorm (coprime.pow.dvd_of_dvd_mul_right dvd)
  rw [map_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this
  have small := lt_of_pow_lt_pow_left' _ ((Nat.le_of_dvd (by positivity) this).trans_lt lt)
  have := Ideal.absNorm_eq_zero_iff.not.2 (right_ne_zero_of_mul ne')
  rw [← hA, ← hB, Ideal.absNorm_eq_one_iff.1 (show A.absNorm = 1 by omega), Ideal.mul_top]
  exact dvd_mul_right ..

end FontaineMazurTheory.DeRham.Integral.Poles
