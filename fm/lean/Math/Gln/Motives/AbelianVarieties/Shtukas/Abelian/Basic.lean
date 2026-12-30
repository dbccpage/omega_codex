import Gln.Motives.Shtukas.AbelianVarieties.Statement.Moduli
import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes

noncomputable section
namespace ShtukaTheory.Abelian
open Matrix Filter Topology
open scoped ComplexConjugate

section Projective
variable {ι K K' : Type} [Field K] [Field K'] {P Q R P' Q' : ι → K} {v : AbsoluteValue K ℝ}

theorem Same.refl (h : P ≠ 0) : Same P P := ⟨h, 1, (one_smul _ _).symm⟩

theorem Same.exists_ne (h : Same P Q) : ∃ c : K, c ≠ 0 ∧ P = c • Q := by
  obtain ⟨n, c, rfl⟩ := h
  exact ⟨c, left_ne_zero_of_smul n, rfl⟩

theorem Same.symm (h : Same P Q) : Same Q P := by
  obtain ⟨c, hc, rfl⟩ := h.exists_ne
  exact ⟨right_ne_zero_of_smul h.1, c⁻¹, (inv_smul_smul₀ hc _).symm⟩

theorem Same.trans (h : Same P Q) (k : Same Q R) : Same P R := by
  obtain ⟨n, c, rfl⟩ := h
  obtain ⟨-, d, rfl⟩ := k
  exact ⟨n, c * d, smul_smul _ _ _⟩

theorem Same.map (h : Same P Q) (e : K →+* K') : Same (e ∘ P) (e ∘ Q) := by
  obtain ⟨n, c, rfl⟩ := h
  exact ⟨fun z => n (funext fun i => (map_eq_zero e).1 (congrFun z i)), e c, by ext; simp⟩

theorem same_iff : Same P Q ↔ P ≠ 0 ∧ Q ≠ 0 ∧ ∀ i j, P i * Q j = P j * Q i := by
  refine ⟨fun h => ⟨h.1, h.symm.1, fun i j => ?_⟩, fun ⟨a, b, h⟩ => ⟨a, ?_⟩⟩
  · obtain ⟨-, c, rfl⟩ := h
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 b
    have hj : Q j ≠ 0 := hj
    exact ⟨P j / Q j, funext fun i => by simp only [Pi.smul_apply, smul_eq_mul]; field_simp; exact h i j⟩

theorem Same.of_map (e : K →+* K') (h : Same (e ∘ P) (e ∘ Q)) : Same P Q := by
  obtain ⟨a, b, h⟩ := same_iff.1 h
  exact same_iff.2 ⟨fun z => a (by ext; simp [z]), fun z => b (by ext; simp [z]),
    fun i j => e.injective (by simpa using h i j)⟩

theorem HaveSameReduction.symm (h : HaveSameReduction v P Q) : HaveSameReduction v Q P := by
  obtain ⟨k, l, h⟩ := h
  exact ⟨l, k, fun i j => by simpa only [mul_comm] using h j i⟩

theorem HaveSameReduction.refl (h : P ≠ 0) : HaveSameReduction v P P := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨j, j, fun a b => by rw [mul_comm (P a), sub_self, map_zero]; exact mul_pos (v.pos hj) (v.pos hj)⟩

theorem Same.meet_left (e : Same P' P) (h : HaveSameReduction v P Q) : HaveSameReduction v P' Q := by
  obtain ⟨c, hc, rfl⟩ := e.exists_ne
  obtain ⟨k, l, h⟩ := h
  refine ⟨k, l, fun i j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub, map_mul]
  exact mul_lt_mul_of_pos_left (h i j) (v.pos hc)

theorem HaveSameReduction.congr (h : HaveSameReduction v P Q) (e : Same P P') (f : Same Q Q') : HaveSameReduction v P' Q' :=
  e.symm.meet_left (f.symm.meet_left h.symm).symm

theorem Same.meet (e : Same P Q) : HaveSameReduction v P Q := e.meet_left (.refl e.symm.1)

theorem HaveSameReduction.map {w : AbsoluteValue K' ℝ} (h : HaveSameReduction v P Q) (e : K →+* K') (he : ∀ a, w (e a) = v a) :
    HaveSameReduction w (e ∘ P) (e ∘ Q) := by
  obtain ⟨k, l, h⟩ := h
  exact ⟨k, l, fun i j => by
    simpa only [Function.comp_apply, ← map_mul e, ← map_sub e, he] using h i j⟩

theorem HaveSameReduction.ne_zero (h : HaveSameReduction v P Q) : P ≠ 0 := by
  rintro rfl
  obtain ⟨k, l, h⟩ := h
  simpa using h k k

theorem ultra_sub_lt (u : IsNonarchimedean v) {a b : K} {r : ℝ} (ha : v a < r) (hb : v b < r) : v (a - b) < r := by
  rw [sub_eq_add_neg]
  exact (u _ _).trans_lt (max_lt ha (by simpa))

theorem exists_normal [Finite ι] (v : AbsoluteValue K ℝ) (h : P ≠ 0) :
    ∃ P' k, Same P P' ∧ P' k = 1 ∧ ∀ i, v (P' i) ≤ 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have : Nonempty ι := ⟨j⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => v (P i)
  have n : P k ≠ 0 := v.pos_iff.1 ((v.pos hj).trans_le (hk j))
  exact ⟨fun i => P i / P k, k, ⟨h, P k, funext fun i => by simp [mul_div_cancel₀ _ n]⟩, div_self n,
    fun i => by rw [map_div₀]; exact div_le_one_of_le₀ (hk i) (v.nonneg _)⟩

theorem HaveSameReduction.minor_lt (h : HaveSameReduction v P Q) (a : ∀ i, v (P i) ≤ 1) (b : ∀ i, v (Q i) ≤ 1) (i j) :
    v (P i * Q j - P j * Q i) < 1 := by
  obtain ⟨k, l, h⟩ := h
  exact (h i j).trans_le ((mul_le_of_le_one_left (v.nonneg _) (a k)).trans (b l))

theorem HaveSameReduction.trans [Finite ι] (u : IsNonarchimedean v) (h : HaveSameReduction v P Q) (h' : HaveSameReduction v Q R) : HaveSameReduction v P R := by
  obtain ⟨P', a, sP, ha, hP⟩ := exists_normal v h.ne_zero
  obtain ⟨Q', b, sQ, hb, hQ⟩ := exists_normal v h'.ne_zero
  obtain ⟨R', c, sR, hc, hR⟩ := exists_normal v h'.symm.ne_zero
  have m := (h.congr sP sQ).minor_lt hP hQ
  have m' := (h'.congr sQ sR).minor_lt hQ hR
  have mul {x y : K} (hx : v x ≤ 1) (hy : v y < 1) : v (x * y) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) hx).trans_lt hy
  refine HaveSameReduction.congr ⟨a, c, fun i j => ?_⟩ sP.symm sR.symm
  rw [ha, hc, map_one, mul_one]
  convert ultra_sub_lt u (ultra_sub_lt u (mul (hR j) (m i b)) (mul (hR i) (m j b))) (mul (hP b) (m' j i)) using 2
  rw [hb]; ring

variable {x y z : ι → K}

theorem Near.refl (h : ∀ i, v (x i) ≤ 1) : Near v x x := fun i => ⟨h i, by simp⟩

theorem Near.left (h : Near v x y) (i) : v (x i) ≤ 1 := (h i).1

theorem Near.symm (u : IsNonarchimedean v) (h : Near v x y) : Near v y x := fun i => by
  have e : v (y i - x i) < 1 := by rw [v.map_sub]; exact (h i).2
  exact ⟨by simpa using (u (y i - x i) (x i)).trans (max_le e.le (h i).1), e⟩

theorem Near.trans (u : IsNonarchimedean v) (h : Near v x y) (k : Near v y z) : Near v x z := fun i =>
  ⟨(h i).1, by simpa using (u (x i - y i) (y i - z i)).trans_lt (max_lt (h i).2 (k i).2)⟩

end Projective

theorem _root_.ShtukaTheory.AlgebraicPrime.isPrimeOver (v : AlgebraicPrime) (h : v.p.Prime) : IsPrimeOver v.p v.abs :=
  ⟨h, AlgebraicPrime.isNonarchimedean h, AlgebraicPrime.abs_p h⟩

section Primes
variable {p q : ℕ} {v : AbsoluteValue Qbar ℝ} {σ : GalQ}

theorem IsFrob.lt_one_iff (u : IsNonarchimedean v) (h : IsFrob v q σ) (hq : q ≠ 0) (a : Qbar) :
    v (σ a) < 1 ↔ v a < 1 := by
  have key (a : Qbar) (ha : v a ≤ 1) : v (σ a) < 1 ↔ v a < 1 := by
    rw [← pow_lt_one_iff_of_nonneg (v.nonneg a) hq, ← map_pow]
    exact ⟨fun k => by simpa using ultra_sub_lt u k (h a ha),
      fun k => by simpa using (u _ _).trans_lt (max_lt (h a ha) k)⟩
  rcases le_or_gt (v a) 1 with ha | ha
  · exact key a ha
  have l : v a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ ha
  have := (key a⁻¹ l.le).2 l
  have n : σ a ≠ 0 := by
    rw [map_ne_zero]; rintro rfl; norm_num at ha
  rw [map_inv₀, map_inv₀, inv_lt_one₀ (v.pos n)] at this
  exact iff_of_false this.not_gt ha.not_gt

theorem IsFrob.abs_apply (hv : IsPrimeOver p v) (h : IsFrob v q σ) (hq : q ≠ 0) (a : Qbar) : v (σ a) = v a := by
  have e : v.IsEquiv (v.comp (f := (σ : Qbar →+* Qbar)) σ.injective) :=
    AbsoluteValue.isEquiv_iff_lt_one_iff.2 fun a => (h.lt_one_iff hv.ultra hq a).symm
  obtain ⟨c, -, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 e
  have e (a) : v a ^ c = v (σ a) := congrFun e a
  have one : (1 : ℝ) < p := by exact_mod_cast hv.prime.one_lt
  have := e p
  rw [map_natCast σ, hv.apply_eq] at this
  obtain rfl : c = 1 := (Real.rpow_right_inj (by positivity) (inv_lt_one_of_one_lt₀ one).ne).1
    (this.trans (Real.rpow_one _).symm)
  simpa using (e a).symm

theorem eventually_integral (a : Qbar) : ∀ᶠ p : ℕ in atTop, ∀ v : AlgebraicPrime, v.p = p → v.abs a ≤ 1 := by
  obtain ⟨n, hn, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a)).exists_integral_multiple
  filter_upwards [eventually_gt_atTop n.natAbs]
  rintro _ hp v rfl
  have pr := v.zero_or_prime.resolve_left (by omega)
  have := AlgebraicPrime.abs_le_one pr h
  rwa [zsmul_eq_mul, map_mul, AlgebraicPrime.abs_intCast_eq_one pr, one_mul] at this
  exact fun d => (Nat.le_of_dvd (by omega) (Int.natCast_dvd.1 d)).not_gt hp

theorem exists_integral {ι : Type} [Finite ι] (x : ι → Qbar) (n : ℕ) :
    ∃ p v, IsPrimeOver p v ∧ n ≤ p ∧ ∀ i, v (x i) ≤ 1 := by
  obtain ⟨N, h⟩ := eventually_atTop.1 (eventually_all.2 fun i => eventually_integral (x i))
  obtain ⟨p, le, hp⟩ := Nat.exists_infinite_primes (max N n)
  have e := AlgebraicPrime.base_p (.inr hp)
  exact ⟨_, _, (AlgebraicPrime.base p).isPrimeOver (by rwa [e]), by omega, fun i => h p (by omega) i _ e⟩

end Primes

variable {ℓ : ℕ} [Fact ℓ.Prime]

section Matrices
variable {ι κ ν : Type} [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
theorem coe_eq (A : Matrix ι κ ℤ_[ℓ]) : A.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = A.map PadicInt.Coe.ringHom := rfl

omit [Fintype ι] in
theorem coe_mul (A : Matrix ι κ ℤ_[ℓ]) (B : Matrix κ ν ℤ_[ℓ]) :
    (A * B).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = A.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) * B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) :=
  Matrix.map_mul (f := PadicInt.Coe.ringHom)

omit [Fintype ι] in
theorem coe_one [DecidableEq ι] : (1 : Matrix ι ι ℤ_[ℓ]).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = 1 := Matrix.map_one _ rfl rfl

omit [Fintype ι] in
theorem intMat_mul (R : Type) [Ring R] (A : Matrix ι κ ℤ) (B : Matrix κ ν ℤ) :
    intMat R (A * B) = intMat R A * intMat R B := Matrix.map_mul (f := Int.castRingHom R)

theorem norm_sub_le_of_torsion {A B : Matrix ι κ ℤ_[ℓ]} {j : ℕ} [DecidableEq κ] (i k)
    (h : ‖(A.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun l => (Pi.single (M := fun _ => ℤ) k 1 l : ℤ) / ℓ ^ j) -
      B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun l => (Pi.single (M := fun _ => ℤ) k 1 l : ℤ) / ℓ ^ j‖ ≤ 1) :
    ‖A i k - B i k‖ ≤ (ℓ : ℝ)⁻¹ ^ j := by
  have := (norm_le_pi_norm _ i).trans h
  have pos : (0 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  have e : (fun l => ((Pi.single (M := fun _ => ℤ) k 1 l : ℤ) / ℓ ^ j : ℚ_[ℓ])) = Pi.single k ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ := by
    ext l; by_cases e : l = k <;> simp [e]
  rw [e, Pi.sub_apply] at this
  simp only [mulVec, dotProduct_single] at this
  rwa [← sub_mul, ← div_eq_mul_inv, norm_div, norm_pow, Padic.norm_p, div_le_one (by positivity)] at this

theorem tendsto_inv_pow : Tendsto (fun j : ℕ => (ℓ : ℝ)⁻¹ ^ j) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt))

theorem ext_torsion {A B : Matrix ι κ ℤ_[ℓ]} (h : ∀ (a : κ → ℤ) (j : ℕ),
    ‖(A.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun l => a l / ℓ ^ j) - B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ fun l => a l / ℓ ^ j‖ ≤ 1) :
    A = B := by
  classical
  exact Matrix.ext fun i k => sub_eq_zero.1 <| norm_le_zero_iff.1 <|
    ge_of_tendsto' tendsto_inv_pow fun j => norm_sub_le_of_torsion i k (h _ j)

end Matrices

namespace Family
variable {g g' g'' : ℕ} {X : Family ℓ g} {Y : Family ℓ g'} {Z : Family ℓ g''}

theorem aeval_comp {K K' ι : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (e : K →+* K') (x : ι → K)
    (f : MvPolynomial ι ℚ) : MvPolynomial.aeval (e ∘ x) f = e (MvPolynomial.aeval x f) :=
  (MvPolynomial.comp_aeval_apply x e.toRatAlgHom f).symm

theorem on_map_iff {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {x : Fin X.m → K} (e : K →+* K') :
    X.IsPointOfBase (e ∘ x) ↔ X.IsPointOfBase x := by
  simp only [IsPointOfBase, aeval_comp, map_eq_zero]

theorem IsPointOfBase.map {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {x : Fin X.m → K} (h : X.IsPointOfBase x)
    (e : K →+* K') : X.IsPointOfBase (e ∘ x) := (on_map_iff e).2 h

theorem IsPointOfBase.gal {x : Fin X.m → Qbar} (h : X.IsPointOfBase x) (σ : GalQ) : X.IsPointOfBase (σ ∘ x) := h.map (σ : Qbar →+* Qbar)

namespace Basic
variable (B : X.Basic) {x y z : Fin X.m → Qbar} {p : ℕ} {v w : AbsoluteValue Qbar ℝ} {σ : GalQ}
include B

theorem torsion_ne (hx : X.IsPointOfBase x) (a) : X.torsion x a ≠ 0 := (B.gal_torsion 1 a hx).1

theorem red_self (hv : IsPrimeOver p v) (hp : X.p₀ ≤ p) (hx : X.IsPointOfBase x) (h : ∀ i, v (x i) ≤ 1) : X.red v x x = 1 :=
  ext_torsion fun a j => by
    rw [coe_one, one_mulVec]
    exact (B.red_torsion _ _ hv hp hx hx (.refl h)).1 (.refl (B.torsion_ne hx _))

theorem same_torsion (hx : X.IsPointOfBase x) {a b} : Same (X.torsion x a) (X.torsion x b) ↔ ‖a - b‖ ≤ 1 := by
  have key {p v} (hv : IsPrimeOver p v) (hp : X.p₀ ≤ p) (h : ∀ i, v (x i) ≤ 1) :
      HaveSameReduction v (X.torsion x a) (X.torsion x b) ↔ ‖a - b‖ ≤ 1 := by
    rw [B.red_torsion a b hv hp hx hx (.refl h), B.red_self hv hp hx h, coe_one, one_mulVec]
  refine ⟨fun h => ?_, fun h => same_iff.2 ⟨B.torsion_ne hx _, B.torsion_ne hx _, fun i j => ?_⟩⟩
  · obtain ⟨p, v, hv, hp, k⟩ := exists_integral x X.p₀
    exact (key hv hp k).1 h.meet
  · obtain ⟨p, v, hv, hp, k⟩ := exists_integral (Sum.elim (Sum.elim x fun _ : Unit =>
      (X.torsion x a i * X.torsion x b j - X.torsion x a j * X.torsion x b i)⁻¹)
      (Sum.elim (X.torsion x a) (X.torsion x b))) X.p₀
    have l := ((key hv hp fun i => k (.inl (.inl i))).2 h).minor_lt (fun i => k (.inr (.inl i)))
      (fun i => k (.inr (.inr i))) i j
    by_contra n
    have := k (.inl (.inr ()))
    rw [Sum.elim_inl, Sum.elim_inr, map_inv₀, inv_le_one₀ (v.pos (sub_ne_zero.2 n))] at this
    exact l.not_ge this

theorem gal_one (hx : X.IsPointOfBase x) : X.gal 1 x = 1 := ext_torsion fun a j => by
  rw [coe_one, one_mulVec]
  exact (B.same_torsion hx).1 (B.gal_torsion 1 _ hx).symm

theorem gal_mul (hx : X.IsPointOfBase x) (σ τ : GalQ) : X.gal (σ * τ) x = X.gal σ (τ ∘ x) * X.gal τ x := ext_torsion fun a j => by
  rw [coe_mul, ← mulVec_mulVec]
  exact (B.same_torsion (hx.gal (σ * τ))).1 <| (B.gal_torsion (σ * τ) _ hx).symm.trans <|
    ((B.gal_torsion τ _ hx).map (σ : Qbar →+* Qbar)).trans (B.gal_torsion σ _ (hx.gal τ))

theorem gal_inv_mul (hx : X.IsPointOfBase x) (σ : GalQ) : X.gal σ⁻¹ (σ ∘ x) * X.gal σ x = 1 := by
  rw [← B.gal_mul hx, inv_mul_cancel, B.gal_one hx]

theorem gal_mul_inv (hx : X.IsPointOfBase x) (σ : GalQ) : X.gal σ x * X.gal σ⁻¹ (σ ∘ x) = 1 :=
  mul_eq_one_comm.1 (B.gal_inv_mul hx σ)

theorem isUnit_gal (hx : X.IsPointOfBase x) (σ : GalQ) : IsUnit (X.gal σ x) := ⟨⟨_, _, B.gal_mul_inv hx σ, B.gal_inv_mul hx σ⟩, rfl⟩

omit B in
theorem _root_.ShtukaTheory.Abelian.eventually_fixed {ι : Type} [Finite ι] (x : ι → Qbar) : ∀ᶠ σ : GalQ in 𝓝 1, σ ∘ x = x := by
  have h (i) : ∀ᶠ σ : GalQ in 𝓝 1, σ (x i) = x i :=
    (stabilizer_isOpen_of_isIntegral (K := ℚ) (x i)).mem_nhds (one_mem _)
  exact (eventually_all.2 h).mono fun _ => funext

theorem continuous_gal (hx : X.IsPointOfBase x) : Continuous fun σ => X.gal σ x := by
  have one : Tendsto (fun σ => X.gal σ x) (𝓝 1) (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨j, hj⟩ := ((tendsto_inv_pow (ℓ := ℓ)).eventually_lt_const hε).exists
    set a : HomologyBasisIndex g → ℚ_[ℓ] := fun l => (Pi.single (M := fun _ => ℤ) k 1 l : ℤ) / ℓ ^ j
    filter_upwards [eventually_fixed x, eventually_fixed (X.torsion x a)] with σ e f
    have := (B.gal_torsion σ a hx).symm
    rw [e, f, B.same_torsion hx] at this
    rw [dist_eq_norm]
    exact (norm_sub_le_of_torsion i k (by rwa [coe_one, one_mulVec])).trans_lt hj
  refine continuous_iff_continuousAt.2 fun σ => ?_
  rw [ContinuousAt, ← map_mul_left_nhds_one σ, tendsto_map'_iff]
  refine (mul_one (X.gal σ x) ▸ one.const_mul (X.gal σ x)).congr' ?_
  filter_upwards [eventually_fixed x] with τ e
  simp [B.gal_mul hx, e]

theorem meet_red (hv : IsPrimeOver p v) (hp : X.p₀ ≤ p) (hx : X.IsPointOfBase x) (hy : X.IsPointOfBase y) (h : Near v x y) (a) :
    HaveSameReduction v (X.torsion x a) (X.torsion y ((X.red v x y).map (↑) *ᵥ a)) :=
  (B.red_torsion _ _ hv hp hx hy h).2 (by simp)

theorem red_trans (hv : IsPrimeOver p v) (hp : X.p₀ ≤ p) (hx : X.IsPointOfBase x) (hy : X.IsPointOfBase y) (hz : X.IsPointOfBase z) (h : Near v x y)
    (k : Near v y z) : X.red v x z = X.red v y z * X.red v x y := ext_torsion fun a j => by
  rw [coe_mul, ← mulVec_mulVec]
  exact (B.red_torsion _ _ hv hp hx hz (h.trans hv.ultra k)).1
    ((B.meet_red hv hp hx hy h _).trans hv.ultra (B.meet_red hv hp hy hz k _))

theorem red_mul_red (hv : IsPrimeOver p v) (hp : X.p₀ ≤ p) (hx : X.IsPointOfBase x) (hy : X.IsPointOfBase y) (h : Near v x y) :
    X.red v y x * X.red v x y = 1 := by
  rw [← B.red_trans hv hp hx hy hx h (h.symm hv.ultra), B.red_self hv hp hx h.left]

theorem red_gal (hv : IsPrimeOver p v) (hw : IsPrimeOver p w) (e : ∀ a, w (σ a) = v a) (hp : X.p₀ ≤ p) (hx : X.IsPointOfBase x)
    (hy : X.IsPointOfBase y) (h : Near v x y) : X.red w (σ ∘ x) (σ ∘ y) * X.gal σ x = X.gal σ y * X.red v x y :=
  ext_torsion fun a j => by
    rw [coe_mul, coe_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    refine (B.red_torsion _ _ hw hp (hx.gal σ) (hy.gal σ) fun i => ?_).1 <|
      ((B.meet_red hv hp hx hy h _).map (σ : Qbar →+* Qbar) e).congr (B.gal_torsion σ _ hx) (B.gal_torsion σ _ hy)
    simpa only [Function.comp_apply, ← map_sub σ, e] using h i

theorem gal_inertia (hv : IsPrimeOver p v) (hp : X.p₀ ≤ p) (hx : X.IsPointOfBase x) (h : ∀ i, v (x i) ≤ 1) (i : IsFrob v 1 σ) :
    Near v x (σ ∘ x) ∧ X.red v x (σ ∘ x) = X.gal σ x := by
  have n : Near v x (σ ∘ x) := fun k => ⟨h k, by rw [v.map_sub]; simpa using i _ (h k)⟩
  have key {P : Fin (X.n + 1) → Qbar} (hP : P ≠ 0) : HaveSameReduction v P (σ ∘ P) := by
    obtain ⟨Q, k, s, e, le⟩ := exists_normal v hP
    refine HaveSameReduction.congr ⟨k, k, fun a b => ?_⟩ s.symm (s.symm.map (σ : Qbar →+* Qbar))
    have m (a b) : v (Q a * (σ (Q b) - Q b ^ 1)) < 1 := by
      rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) (le a)).trans_lt (i _ (le b))
    convert ultra_sub_lt hv.ultra (m a b) (m b a) using 1
    · congr 1; simp only [Function.comp_apply, RingHom.coe_coe]; ring
    · simp [e]
  exact ⟨n, ext_torsion fun a j => (B.red_torsion _ _ hv hp hx (hx.gal σ) n).1 <|
    (key (B.torsion_ne hx _)).congr (.refl (B.torsion_ne hx _)) (B.gal_torsion σ _ hx)⟩

theorem gal_eq_one (hv : IsPrimeOver p v) (hp : X.p₀ ≤ p) (hx : X.IsPointOfBase x) (h : ∀ i, v (x i) ≤ 1) (i : IsFrob v 1 σ)
    (e : σ ∘ x = x) : X.gal σ x = 1 := by
  rw [← (B.gal_inertia hv hp hx h i).2, e, B.red_self hv hp hx h]

theorem betti_gal (hx : X.IsPointOfBase x) (e : Qbar →+* ℂ) (σ : GalQ) :
    X.betti (σ ∘ x) e = X.gal σ x * X.betti x (e.comp σ) := ext_torsion fun a j => by
  rw [coe_mul, ← mulVec_mulVec]
  exact (B.same_torsion (hx.gal σ)).1 <| .of_map e <| (B.betti_torsion e a j (hx.gal σ)).trans <|
    (B.betti_torsion (e.comp σ) a j hx).symm.trans ((B.gal_torsion σ _ hx).map e)

omit B in
theorem _root_.ShtukaTheory.Abelian.intMat_mulVec_div {ι κ R : Type} [Fintype κ] [Field R] (S : Matrix ι κ ℤ) (a : κ → ℤ) (c : R) :
    (intMat R S *ᵥ fun i => a i / c) = fun i => ((S *ᵥ a) i : ℤ) / c := by
  ext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

theorem betti_conj (hx : X.IsPointOfBase x) (e : Qbar →+* ℂ) : ∃ S : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ,
    (∀ a, ‖X.period (conj ∘ e ∘ x) (intMat ℝ S *ᵥ a)‖ = ‖X.period (e ∘ x) a‖) ∧
    X.betti x ((starRingEnd ℂ).comp e) * intMat ℤ_[ℓ] S = X.betti x e := by
  obtain ⟨S, h⟩ := B.theta_conj (hx.map e)
  refine ⟨S, fun a => (h a).1, ext_torsion fun a j => ?_⟩
  have k := (h fun i => a i / ℓ ^ j).2
  rw [intMat_mulVec_div] at k
  rw [coe_mul, ← mulVec_mulVec, show (intMat ℤ_[ℓ] S).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = intMat ℚ_[ℓ] S from rfl,
    intMat_mulVec_div]
  exact (B.same_torsion hx).1 <| .of_map ((starRingEnd ℂ).comp e) <| (B.betti_torsion _ _ j hx).trans <|
    k.symm.trans ((B.betti_torsion e a j hx).map (starRingEnd ℂ)).symm

theorem isUnit_betti (hx : X.IsPointOfBase x) (e : Qbar →+* ℂ) : IsUnit (X.betti x e) := by
  have zero (a : ℤ_[ℓ]) : PadicInt.toZMod a = 0 ↔ ¬ IsUnit a := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; rfl
  rw [isUnit_iff_isUnit_det]
  by_contra n
  rw [← zero, RingHom.map_det] at n
  obtain ⟨a, ha, h⟩ := exists_mulVec_eq_zero_iff.2 n
  obtain ⟨a, rfl⟩ := (ZMod.intCast_surjective (n := ℓ)).comp_left a
  have pos : (0 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  have s := (B.same_torsion hx (a := (X.betti x e).map (↑) *ᵥ fun i => a i / ℓ ^ 1)
    (b := (X.betti x e).map (↑) *ᵥ fun i => ((0 : HomologyBasisIndex g → ℤ) i : ℤ) / ℓ ^ 1)).2 <| by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 <| PadicInt.not_isUnit_iff.1 <|
      (zero (∑ k, X.betti x e i k * a k)).1 (by simpa [mulVec, dotProduct] using congrFun h i)
    have hc := congrArg PadicInt.Coe.ringHom hc
    simp only [map_sum, map_mul, map_intCast, map_natCast] at hc
    simp only [Pi.sub_apply, mulVec, dotProduct, coe_eq, map_apply, ← mul_div_assoc, ← Finset.sum_div, hc]
    simpa [(Fact.out : ℓ.Prime).ne_zero] using show ‖PadicInt.Coe.ringHom c‖ ≤ 1 from c.norm_le_one
  have := (B.theta_same _ _ (hx.map e)).1 <|
    (B.betti_torsion e a 1 hx).symm.trans ((s.map e).trans (B.betti_torsion e 0 1 hx))
  refine ha (funext fun i => ?_)
  obtain ⟨k, hk⟩ := this i
  have : a i = k * ℓ := by
    simp only [pow_one, Pi.zero_apply, Int.cast_zero, zero_div, sub_zero, div_eq_iff pos.ne'] at hk
    exact_mod_cast hk
  simp [this]

end Basic

namespace IsHomAt
variable {x : Fin X.m → Qbar} {y : Fin Y.m → Qbar} {z : Fin Z.m → Qbar} {e : Qbar →+* ℂ} {c d : ℝ}
  {u u' : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ_[ℓ]} {w : Matrix (HomologyBasisIndex g'') (HomologyBasisIndex g') ℤ_[ℓ]}

theorem nonneg (h : X.IsHomAt Y x y e c u) : 0 ≤ c := let ⟨_, L, a, _⟩ := h; (norm_nonneg L).trans a

theorem mono (h : X.IsHomAt Y x y e c u) (le : c ≤ d) : X.IsHomAt Y x y e d u :=
  let ⟨f, L, a, b⟩ := h; ⟨f, L, a.trans le, b⟩

theorem one : X.IsHomAt X x x e 1 1 := ⟨1, .id _ _, ContinuousLinearMap.norm_id_le, by simp, by simp⟩

theorem zero : X.IsHomAt Y x y e 0 0 := ⟨0, 0, by simp, by simp, by simp⟩

theorem mul (k : Y.IsHomAt Z y z e d w) (h : X.IsHomAt Y x y e c u) : X.IsHomAt Z x z e (d * c) (w * u) := by
  have := k.nonneg
  obtain ⟨f, L, a, b, h⟩ := h
  obtain ⟨f', L', a', b', h'⟩ := k
  refine ⟨f' * f, L'.comp L, (L'.opNorm_comp_le L).trans (by gcongr), fun t => ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, b, b', intMat_mul, mulVec_mulVec]
  · rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', intMat_mul, Matrix.mul_assoc]

theorem add (h : X.IsHomAt Y x y e c u) (k : X.IsHomAt Y x y e d u') : X.IsHomAt Y x y e (c + d) (u + u') := by
  obtain ⟨f, L, a, b, h⟩ := h
  obtain ⟨f', L', a', b', h'⟩ := k
  exact ⟨f + f', L + L', norm_add_le_of_le a a', fun t => by simp [Matrix.map_add, add_mulVec, b, b'],
    by simp [Matrix.map_add, Matrix.add_mul, Matrix.mul_add, h, h']⟩

theorem zsmul (h : X.IsHomAt Y x y e c u) (n : ℤ) : X.IsHomAt Y x y e (|(n : ℝ)| * c) (n • u) := by
  obtain ⟨f, L, a, b, h⟩ := h
  have m (R : Type) [Ring R] : intMat R (n • f) = n • intMat R f := by ext; simp
  refine ⟨n • f, n • L, (norm_zsmul_le n L).trans (by rw [Int.norm_eq_abs]; gcongr), fun t => ?_, ?_⟩
  · rw [m, smul_mulVec, map_zsmul, ← b]; rfl
  · rw [m, Matrix.smul_mul, Matrix.mul_smul, h]

theorem gal (B : X.Basic) (B' : Y.Basic) (hx : X.IsPointOfBase x) (hy : Y.IsPointOfBase y) {σ : GalQ} (h : X.IsHomAt Y x y (e.comp σ) c u) :
    X.IsHomAt Y (σ ∘ x) (σ ∘ y) e c (Y.gal σ y * u * X.gal σ⁻¹ (σ ∘ x)) := by
  obtain ⟨f, L, a, b, h⟩ := h
  refine ⟨f, L, a, b, ?_⟩
  rw [B.betti_gal hx, B'.betti_gal hy, Matrix.mul_assoc, ← Matrix.mul_assoc (X.gal _ _), B.gal_inv_mul hx,
    Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_assoc]

end IsHomAt
end Family
end ShtukaTheory.Abelian
