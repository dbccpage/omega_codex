import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Cover.Uniformiser

noncomputable section

open Polynomial PeriodRingTheory

namespace FontaineMazurTheory.DeRham.Kummer

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝐈" => inertia ℤ_[ℓ] ℚ_[ℓ]
local notation "𝐖" => invariants (PadicAlgClosureIntegers₄ ℓ) (inertia ℤ_[ℓ] ℚ_[ℓ])

structure IsEisenstein (τ : (PadicAlgClosureIntegers₄ ℓ)[X]) (π : PadicAlgClosureIntegers₄ ℓ) : Prop where
  fixed : ∀ g ∈ inertia ℤ_[ℓ] ℚ_[ℓ], ∀ i, g • τ.coeff i = τ.coeff i
  root : τ.eval π = 0
  not_isUnit : ¬IsUnit π
  dvd : τ.coeff 0 ∣ ℓ

theorem sub_dvd_eval₂_sub {A B : Type} [CommRing A] [CommRing B] (j : A →+* B) (P : A[X]) (a b : B) :
    a - b ∣ P.eval₂ j a - P.eval₂ j b := by
  simpa only [eval_map] using sub_dvd_eval_sub a b (P.map j)

theorem isEisenstein_cyclotomic {m : ℕ} {ζ : PadicAlgClosureIntegers₄ ℓ} (h : IsPrimitiveRoot ζ (ℓ ^ (m + 1))) :
    IsEisenstein ((cyclotomic (ℓ ^ (m + 1)) (PadicAlgClosureIntegers₄ ℓ)).comp (X + 1)) (ζ - 1) where
  fixed g _ i := (coeff_map (MulSemiringAction.toRingHom _ (PadicAlgClosureIntegers₄ ℓ) g) i).symm.trans (by simp [map_comp])
  root := by simpa using (h.isRoot_cyclotomic (pow_pos (Fact.out : ℓ.Prime).pos _)).eq_zero
  not_isUnit unit := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : ℓ.Prime) (ζ - 1) 1 (m + 1)
    rw [sub_add_cancel, h.pow_eq_one, one_pow] at hr
    exact not_isUnit_natCast_padicAlgClIntegers (isUnit_of_dvd_unit ⟨-(ζ - 1) * r, by linear_combination -hr⟩
      (unit.pow (ℓ ^ (m + 1))))
  dvd := by simp [coeff_zero_eq_eval_zero, eval_one_cyclotomic_prime_pow]

theorem IsEisenstein.exists_comp {τ μ : 𝐖[X]} {π ϖ d : PadicAlgClosureIntegers₄ ℓ} {U : Subgroup (GalK ℚ_[ℓ])}
    (h : IsEisenstein (τ.map (Subring.subtype _)) π) (mem : π ∈ invariants (PadicAlgClosureIntegers₄ ℓ) (U ⊓ 𝐈))
    (hϖ : IsUniformiser U ϖ) (hμ : IsOrbitPoly ϖ μ d) : ∃ f q : 𝐖[X], f.eval₂ (Subring.subtype _) ϖ = π ∧
      τ.comp f = μ * q ∧ IsUnit (q.eval₂ (Subring.subtype _) ϖ) := by
  obtain ⟨b, hb, rfl⟩ := hϖ.dvd π mem h.not_isUnit
  obtain ⟨P, rfl⟩ := hϖ.exists_eq hb
  obtain ⟨q, hq⟩ := hμ.dvd (τ.comp (X * P)) (by rw [eval₂_comp, eval₂_mul, eval₂_X, ← eval_map, h.root])
  refine ⟨X * P, q, by rw [eval₂_mul, eval₂_X], hq, ?_⟩
  have near (Q : 𝐖[X]) : ¬IsUnit ((Q.coeff 0).1 - Q.eval₂ (Subring.subtype _) ϖ) := fun unit =>
    hϖ.not_isUnit (isUnit_of_dvd_unit (by simpa using sub_dvd_eval₂_sub (Subring.subtype _) Q 0 ϖ) unit)
  have dvd := dvd_of_unramified (μ.coeff 0).2 (by simpa only [hμ.root, sub_zero] using near μ)
  have e : τ.coeff 0 = μ.coeff 0 * q.coeff 0 := by simpa [coeff_zero_eq_eval_zero] using congrArg (eval 0) hq
  have := h.dvd
  rw [coeff_map, e] at this
  refine (IsLocalRing.isUnit_or_isUnit_of_isUnit_add ?_).resolve_left (near q)
  rw [sub_add_cancel, isUnit_iff_dvd_one, ← mul_dvd_mul_iff_left natCast_padicAlgClIntegers_ne_zero, mul_one]
  exact (mul_dvd_mul_right dvd _).trans this

theorem exists_ramified_uniformiser {H₀ : Subgroup (GalK ℚ_[ℓ])} (h : IsOpen (H₀ : Set (GalK ℚ_[ℓ]))) :
    ∃ H ≤ H₀, IsOpen (H : Set (GalK ℚ_[ℓ])) ∧ ∃ (π d : PadicAlgClosureIntegers₄ ℓ) (τ : 𝐖[X]), IsUniformiser H π ∧
      IsOrbitPoly π τ d ∧ ¬IsUnit d := by
  obtain ⟨r, hr⟩ := MonicsSplit.exists_pow_eq (ℓ : PadicAlgClosureIntegers₄ ℓ) two_ne_zero
  have hH := h.inter (isOpen_stabilizer_padicAlgClIntegers r)
  obtain ⟨π, hπ⟩ := exists_isUniformiser (U := H₀ ⊓ MulAction.stabilizer _ r) hH
  obtain ⟨τ, d, hτ⟩ := exists_isOrbitPoly 𝐈 finite_orbit_padicAlgClosureIntegers π
  refine ⟨_, inf_le_left, hH, π, d, τ, hπ, hτ, fun unit => ?_⟩
  obtain ⟨c, rfl⟩ := dvd_of_unramified (a := r) (fun g hg => hπ.fixed (fun _ h => h.1.2) hg <| by_contra fun ne =>
    mem_inertia.1 hg π (IsUnit.sub_iff.1 (isUnit_of_dvd_unit (hτ.sub_dvd g hg ne) unit)))
    fun u => not_isUnit_natCast_padicAlgClIntegers (hr ▸ u.pow 2)
  exact not_isUnit_natCast_padicAlgClIntegers (isUnit_of_dvd_one
    ⟨c ^ 2, mul_left_cancel₀ natCast_padicAlgClIntegers_ne_zero (by linear_combination -hr)⟩)

variable {S : Type} [CommRing S] [IsDomain S] [MonicsSplit S] [Algebra (PadicAlgClosureIntegers₄ ℓ) S]

theorem exists_moving {x : S} (hℓ : (ℓ : S) ≠ 0) (hx : x ≠ 0) {H₀ : Subgroup (GalK ℚ_[ℓ])}
    (h : IsOpen (H₀ : Set (GalK ℚ_[ℓ]))) : ∃ H ≤ H₀, IsOpen (H : Set (GalK ℚ_[ℓ])) ∧
      ∃ (b : ℕ) (δ : S) (ι : PadicAlgClosureIntegers₄ ℓ →+* S ⧸ Ideal.span {(ℓ : S) ^ b * x}), (ℓ : S) ^ 2 ∣ δ ∧ δ ∣ (ℓ : S) ^ b ∧
        (∀ a ∈ invariants (PadicAlgClosureIntegers₄ ℓ) (H ⊓ 𝐈), ∃ f, ι a = Ideal.Quotient.mk _ f ∧ δ * x ∣ f - algebraMap _ S a) ∧
        ∀ τ π, IsEisenstein τ π → ∃ c e : S, ι π = Ideal.Quotient.mk _ c ∧
          aeval c τ = (ℓ : S) ^ b * x * e ∧ IsCoprime e ℓ := by
  obtain ⟨H, le, hH, π₀, d, τ₀, hπ₀, hτ₀, nonunit⟩ := exists_ramified_uniformiser h
  obtain ⟨m, hm⟩ := exists_dvd_pow_padicAlgClIntegers not_isUnit_natCast_padicAlgClIntegers hτ₀.ne_zero
  obtain ⟨n, hn⟩ := exists_dvd_pow_padicAlgClIntegers nonunit natCast_padicAlgClIntegers_ne_zero
  let i := algebraMap (PadicAlgClosureIntegers₄ ℓ) S
  let j : 𝐖 →+* S := i.comp (Subring.subtype _)
  have base (P : 𝐖[X]) (a) : P.eval₂ j (i a) = i (P.eval₂ (Subring.subtype _) a) := (hom_eval₂ ..).symm
  obtain ⟨q, hq⟩ : i d ∣ (ℓ : S) ^ m := by simpa only [map_pow, map_natCast] using _root_.map_dvd i hm
  replace hn : (ℓ : S) ∣ i d ^ n := by simpa only [map_pow, map_natCast] using _root_.map_dvd i hn
  let δ := (ℓ : S) ^ 2 * (i d * q ^ 2)
  obtain ⟨b, pos, hb⟩ : ∃ b ≠ 0, (ℓ : S) ^ b = δ * i d :=
    ⟨m + m + 2, by omega, by simp only [pow_add, hq, δ]; ring⟩
  let mk := Ideal.Quotient.mk (Ideal.span {(ℓ : S) ^ b * x})
  have eq {f g : S} : mk f = mk g ↔ (ℓ : S) ^ b * x ∣ f - g := Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  have first (c : S) (hc : mk c = mk (i π₀ + δ * x)) :
      ∃ e, τ₀.eval₂ j c = (ℓ : S) ^ b * x * e ∧ IsCoprime e ℓ := by
    obtain ⟨y, hy⟩ := eq.1 hc
    obtain rfl : c = i π₀ + δ * x * (1 + i d * y) := by linear_combination hy + x * y * hb
    obtain ⟨k, hk⟩ := binomExpansion (τ₀.map j) (i π₀) (δ * x * (1 + i d * y))
    simp only [derivative_map, eval_map, base, hτ₀.root, hτ₀.derivative_eq, map_zero] at hk
    refine ⟨(1 + i d * y) * (1 + ℓ * (k * ℓ * q ^ 2 * x * (1 + i d * y))), by rw [hk, hb]; simp only [δ]; ring,
      .mul_left ?_ (isCoprime_one_left.add_mul_left_left _)⟩
    exact (isCoprime_one_left.add_mul_left_left _).pow_right.of_isCoprime_of_dvd_right hn
  obtain ⟨f, const, moved⟩ := exists_extension_of_root (unramified_le H) ⟨π₀, hπ₀.mem⟩
    (fun _ => hπ₀.exists_eq) hτ₀.dvd (mk.comp j) (c := mk (i π₀ + δ * x)) <| by
      obtain ⟨e, he, -⟩ := first _ rfl
      rw [← hom_eval₂]
      exact (Ideal.Quotient.eq_zero_iff_dvd ..).2 ⟨e, he⟩
  obtain ⟨ι, hι⟩ := exists_extension hH f
  replace moved : ι π₀ = _ := (hι _).trans moved
  have key (P : 𝐖[X]) {a c} (h : ι a = mk c) : ι (P.eval₂ (Subring.subtype _) a) = mk (P.eval₂ j c) := by
    rw [hom_eval₂, hom_eval₂, h]
    congr 1
    exact RingHom.ext fun w => (hι _).trans (const w)
  refine ⟨H, le, hH, b, δ, ι, dvd_mul_right .., ⟨_, hb⟩, fun a ha => ?_, fun τ π hτ => ?_⟩
  · obtain ⟨P, rfl⟩ := hπ₀.exists_eq ha
    exact ⟨_, key P moved, by
      simpa only [base, add_sub_cancel_left] using sub_dvd_eval₂_sub j P (i π₀ + δ * x) (i π₀)⟩
  obtain ⟨τ, rfl⟩ := exists_map_invariants hτ.fixed
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformiser (U := H ⊓ MulAction.stabilizer _ π) (hH.inter (isOpen_stabilizer_padicAlgClIntegers π))
  obtain ⟨μ, _, hμ⟩ := exists_isOrbitPoly 𝐈 finite_orbit_padicAlgClosureIntegers ϖ
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (ι ϖ)
  replace hc := hc.symm
  obtain ⟨e, he⟩ := (Ideal.Quotient.eq_zero_iff_dvd ..).1 ((key μ hc).symm.trans (by rw [hμ.root, map_zero]))
  obtain ⟨f₁, h₁⟩ := hϖ.exists_eq (a := π₀) fun g hg => hπ₀.mem g ⟨hg.1.1, hg.2⟩
  obtain ⟨q₁, hq₁⟩ := hμ.dvd (τ₀.comp f₁) (by rw [eval₂_comp, h₁, hτ₀.root])
  obtain ⟨e₁, he₁, cop⟩ := first (f₁.eval₂ j c) (by rw [← key _ hc, h₁, moved])
  rw [← eval₂_comp, hq₁, eval₂_mul, he, mul_assoc] at he₁
  obtain rfl := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hℓ) hx) he₁
  obtain ⟨f₂, q₂, h₂, hq₂, unit⟩ := 
    hτ.exists_comp (U := H ⊓ MulAction.stabilizer _ π) (fun _ hg => hg.1.2) hϖ hμ
  refine ⟨f₂.eval₂ j c, e * q₂.eval₂ j c, h₂ ▸ key _ hc, ?_, cop.of_mul_left_left.mul_left ?_⟩
  · rw [← mul_assoc, ← he, ← eval₂_mul, ← hq₂, eval₂_comp]
    exact eval₂_map ..
  obtain ⟨v, hv⟩ := (key q₂ hc ▸ unit.map ι).exists_left_inv
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨y, hy⟩ := ((dvd_pow_self _ pos).mul_right _).trans ((eq (f := v * q₂.eval₂ j c) (g := 1)).1 hv)
  exact ⟨v, -y, by linear_combination hy⟩

end FontaineMazurTheory.DeRham.Kummer
