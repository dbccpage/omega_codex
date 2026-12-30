import Mathlib

noncomputable section

namespace SteinbergRankThree.Example

open Polynomial Module NumberField IsDedekindDomain

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] (σ : L →ₐ[F] L) (a : F) (o : ∀ x, σ (σ (σ x)) = x)

def twisted : L × L × L →ₗ[F] Matrix (Fin 3) (Fin 3) L where
  toFun := fun (x, y, z) => !![x, y, z; algebraMap F L a * σ z, σ x, σ y; algebraMap F L a * σ (σ y), algebraMap F L a * σ (σ z), σ (σ x)]
  map_add' := by simp [mul_add]
  map_smul' := by simp

include o

theorem twisted_mul (x y z u v w) : twisted σ a (x, y, z) * twisted σ a (u, v, w) = twisted σ a (x * u + algebraMap F L a * (y * σ w + z * σ (σ v)),
    x * v + y * σ u + algebraMap F L a * z * σ (σ w), x * w + y * σ v + z * σ (σ u)) := by
  simp [twisted, o]; and_intros <;> ring

def cyclic : Subalgebra F (Matrix (Fin 3) (Fin 3) L) := (twisted σ a).range.toSubalgebra ⟨(1, 0, 0), by simp [twisted, Matrix.one_fin_three]⟩ <| by
  rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; exact ⟨_, (twisted_mul σ a o ..).symm⟩

theorem det_twisted (n : ∀ x, x * σ x * σ (σ x) ≠ algebraMap F L a) {u} (h : (twisted σ a u).det = 0) : u = 0 := by
  have l {x y} (h : (twisted σ a (x, y, 0)).det = 0) : x = 0 ∧ y = 0 := by
    simp [twisted, Matrix.det_fin_three] at h
    obtain rfl | z := eq_or_ne y 0
    · simpa using h
    refine (n (-x / y) ?_).elim
    simp only [map_div₀, map_neg, div_mul_div_comm]; rw [div_eq_iff (by simpa)]; linear_combination -h
  obtain ⟨x, y, z⟩ := u
  obtain rfl | e := eq_or_ne z 0
  · simpa using l h
  have : (twisted σ a (x / z, y / z, 1)).det = 0 := by
    have := Matrix.det_mul (twisted σ a (z⁻¹, 0, 0)) (twisted σ a (x, y, z))
    rw [twisted_mul σ a o, h] at this; simpa [e, div_eq_inv_mul] using this
  generalize x / z = x, y / z = y at this
  have h := Matrix.det_mul (twisted σ a (-σ y, 1, 0)) (twisted σ a (x, y, 1))
  rw [twisted_mul σ a o, this] at h
  obtain ⟨p, q⟩ := l (by simpa using h)
  replace q := congr(σ (σ $q))
  simp [o] at q
  exact (n y (by linear_combination -p - σ y * q)).elim

theorem exists_cyclic (d : finrank F L = 3) {θ} (m : σ θ ≠ θ) (n : ∀ x, x * σ x * σ (σ x) ≠ algebraMap F L a) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra F D), Algebra.IsCentral F D ∧ finrank F D = 9 ∧ Nonempty (D →ₐ[F] Matrix (Fin 3) (Fin 3) L) := by
  have : FiniteDimensional F L := finite_of_finrank_eq_succ d
  have : NoZeroDivisors (cyclic σ a o) := ⟨by
    rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ h
    have : (twisted σ a u).det = 0 ∨ (twisted σ a v).det = 0 := by simpa using congr(($h).1.det)
    obtain h | h := this <;> simp [det_twisted σ a o n h, Subtype.ext_iff]⟩
  have := NoZeroDivisors.to_isDomain (cyclic σ a o)
  refine ⟨cyclic σ a o, divisionRingOfFiniteDimensional F _, (cyclic σ a o).algebra, ⟨?_⟩, ?_, ⟨(cyclic σ a o).val⟩⟩
  · rintro ⟨_, ⟨x, y, z⟩, rfl⟩ h
    have c u : twisted σ a u * twisted σ a (x, y, z) = twisted σ a (x, y, z) * twisted σ a u := congr($(Subalgebra.mem_center_iff.1 h ⟨_, u, rfl⟩).1)
    obtain rfl : y = 0 := by simpa [twisted, mul_comm θ, m.symm] using congr($(c (θ, 0, 0)) 0 1)
    obtain rfl : z = 0 := by
      simpa [twisted, mul_comm θ, show θ ≠ σ (σ θ) from fun e => m (by simpa [o] using congr(σ $e))] using congr($(c (θ, 0, 0)) 0 2)
    have f : x ∈ σ.equalizer (.id F L) := by simpa [twisted] using congr($(c (0, 1, 0)) 0 1)
    rw [((Subalgebra.isSimpleOrder_of_finrank_prime F L (d ▸ Nat.prime_three)).eq_bot_or_eq_top (σ.equalizer (.id F L))).resolve_right
      fun e => m (Algebra.eq_top_iff.1 e θ)] at f
    obtain ⟨r, rfl⟩ := f
    exact ⟨r, Subtype.ext (show algebraMap F _ r = _ by ext i j; fin_cases i <;> fin_cases j <;> simp [twisted, Matrix.algebraMap_matrix_apply])⟩
  · refine (LinearMap.finrank_range_of_inj (f := twisted σ a) fun u v h => congr(($h 0 0, $h 0 1, $h 0 2))).trans (by simp [d])

end

variable {F : Type} [Field F] {t : F}

def shanksCubic {R : Type} [CommRing R] (t x : R) : R := x ^ 3 - t * x ^ 2 - (t + 3) * x - 1

def normForm {R : Type} [CommRing R] (t x y z : R) : R :=
  !![x, y, z; z, x + (t + 3) * z, y + t * z; y + t * z, z + (t + 3) * (y + t * z), x + (t + 3) * z + t * (y + t * z)].det

theorem map_normForm {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t x y z) : f (normForm t x y z) = normForm (f t) (f x) (f y) (f z) := by
  simp [normForm, Matrix.det_fin_three, map_ofNat]

theorem exists_field (h : ∀ x, shanksCubic t x ≠ 0) : (∀ x : Fin 3 → F, normForm t (x 0) (x 1) (x 2) = 0 → x = 0) ∧
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (σ : L →ₐ[F] L), (∀ x, σ (σ (σ x)) = x) ∧ finrank F L = 3 ∧ (∃ θ, σ θ ≠ θ) ∧
      (∀ u, ∃ x : Fin 3 → F, u * σ u * σ (σ u) = algebraMap F L (normForm t (x 0) (x 1) (x 2))) ∧
      ∀ (K : Type) [Field K] [Algebra F K] (x : K), shanksCubic (algebraMap F K t) x = 0 → Nonempty (L →ₐ[F] K) := by
  obtain ⟨f, d, e⟩ : ∃ f : F[X], f.natDegree = 3 ∧ ∀ (K : Type) [CommRing K] [Algebra F K] (x : K), aeval x f = shanksCubic (algebraMap F K t) x :=
    ⟨shanksCubic (C t) X, by unfold shanksCubic; compute_degree!, by simp [shanksCubic, map_ofNat]⟩
  have i := Fact.mk (irreducible_of_degree_le_three_of_not_isRoot (p := f) (by simp [d]) fun x z => h x ((e F x).symm.trans z))
  let B := AdjoinRoot.powerBasis i.1.ne_zero
  let θ := AdjoinRoot.root f
  have r : shanksCubic (algebraMap F _ t) θ = 0 := by rw [← e]; simp [θ]
  unfold shanksCubic at r
  obtain ⟨σ, s⟩ : ∃ σ : AdjoinRoot f →ₐ[F] AdjoinRoot f, σ θ = θ ^ 2 - (algebraMap F _ t + 1) * θ - 2 :=
    ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId ..) (θ ^ 2 - (algebraMap F _ t + 1) * θ - 2) ((e ..).trans (by unfold shanksCubic; grind only)), by simp [θ]⟩
  have s' : σ (σ θ) = algebraMap F _ t - θ - σ θ := by simp only [s, map_sub, map_mul, map_pow, map_add, σ.commutes, map_one, map_ofNat]; grind only
  obtain ⟨b, E⟩ : ∃ b : (Fin 3 → F) ≃ₗ[F] AdjoinRoot f, ∀ x, b x = algebraMap F _ (x 0) + algebraMap F _ (x 1) * θ + algebraMap F _ (x 2) * θ ^ 2 :=
    ⟨(B.basis.reindex (finCongr d)).equivFun.symm, fun x => by
      simp only [Basis.equivFun_symm_apply, Basis.reindex_apply, B.basis_eq_pow]
      show ∑ i : Fin 3, x i • θ ^ i.1 = _
      simp [Fin.sum_univ_three, Algebra.smul_def]⟩
  have n x : b x * σ (b x) * σ (σ (b x)) = algebraMap F _ (normForm t (x 0) (x 1) (x 2)) := by
    simp only [E, map_add, map_mul, map_pow, σ.commutes, s', map_normForm]
    simp [normForm, Matrix.det_fin_three, s, -AdjoinRoot.algebraMap_eq]; clear s s' E e; grind only
  refine ⟨fun x z => by simpa [z] using n x, AdjoinRoot f, inferInstance, inferInstance, σ, fun x => ?_, B.finrank.trans d, ⟨θ, fun z => ?_⟩,
    b.surjective.forall.2 fun x => ⟨x, n x⟩, fun K _ _ x z => ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId ..) x ((e ..).trans z)⟩⟩
  · exact congr($(AdjoinRoot.algHom_ext (g₁ := σ.comp (σ.comp σ)) (g₂ := .id ..) (show σ (σ (σ θ)) = θ by
      simp only [s', map_sub, σ.commutes]; ring)) x)
  · simpa using b.map_eq_zero_iff.1 (show b ![-2, -t - 2, 1] = 0 by simp [E, map_ofNat, -AdjoinRoot.algebraMap_eq]; linear_combination z - s)

theorem exists_rootless (F : Type) [Field F] [Finite F] : ∃ t : F, ∀ x, shanksCubic t x ≠ 0 := by
  by_contra! h
  have : Function.Surjective fun x : F => (x ^ 3 - 3 * x - 1) / (x * (x + 1)) := fun t => (h t).imp fun x e => by unfold shanksCubic at e; grind
  simpa using Finite.injective_iff_surjective.2 this (a₁ := 0) (a₂ := -1)

theorem exists_padic_root {ℓ : ℕ} [Fact ℓ.Prime] {t : ℚ_[ℓ]} (h : 1 < ‖t‖) : ∃ x, shanksCubic t x = 0 := by
  have l : ‖t⁻¹‖ < 1 := by simpa using inv_lt_one_of_one_lt₀ h
  obtain ⟨u, l, e⟩ : ∃ u : ℤ_[ℓ], ‖u‖ < 1 ∧ u * t = 1 := ⟨⟨_, l.le⟩, l, inv_mul_cancel₀ (norm_pos_iff.1 (one_pos.trans h))⟩
  have n : ‖u * 3 + 1‖ = 1 := by
    have : ‖u * 3‖ < ‖(1 : ℤ_[ℓ])‖ := by grw [norm_mul, PadicInt.norm_le_one 3]; simpa
    rw [PadicInt.norm_add_eq_max_of_ne this.ne, max_eq_right this.le, norm_one]
  obtain ⟨x, z, -⟩ := hensels_lemma (F := C u * (1 + 3 * X - X ^ 3) + X + X ^ 2) (a := (0 : ℤ_[ℓ])) (by simpa [n])
  have := congrArg PadicInt.Coe.ringHom z
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X, aeval_C, map_zero] at this
  simp only [show ∀ x : ℤ_[ℓ], PadicInt.Coe.ringHom x = x from fun _ => rfl, Algebra.algebraMap_self_apply] at this
  exact ⟨x, by unfold shanksCubic; linear_combination -t * this + (1 + 3 * x - x ^ 3) * e⟩

theorem exists_place (E : Type) [Field E] [NumberField E] {n : ℕ} (h : 1 < n) : ∃ v : HeightOneSpectrum (𝓞 E), (n : 𝓞 E) ∈ v.asIdeal := by
  obtain ⟨I, p, m⟩ := exists_max_ideal_of_mem_nonunits (a := (n : 𝓞 E)) fun u => by
    have := Int.isUnit_iff.1 (IsUnit.of_map (algebraMap ℤ (𝓞 E)) (n : ℤ) (by simpa using u)); lia
  exact ⟨⟨I, p.isPrime, NeZero.ne I⟩, m⟩

theorem infinite_places (E : Type) [Field E] [NumberField E] : Infinite (HeightOneSpectrum (𝓞 E)) :=
  ⟨fun _ => Nat.infinite_setOfPred_prime <| (Set.finite_range fun v : HeightOneSpectrum (𝓞 E) => ringChar (𝓞 E ⧸ v.asIdeal)).subset fun _ p =>
    (exists_place E p.one_lt).imp fun _ h => CharP.ringChar_of_prime_eq_zero p (Ideal.Quotient.eq_zero_iff_mem.2 h)⟩

theorem exists_algebra {E : Type} [Field E] [NumberField E] {ℓ : ℕ} [P : Fact ℓ.Prime] (e : E →+* ℚ_[ℓ]) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra E D), Algebra.IsCentral E D ∧ finrank E D = 9 ∧
      ∃ m : D →+* Matrix (Fin 3) (Fin 3) ℚ_[ℓ], ∀ a, m (algebraMap E D a) = algebraMap _ _ (e a) := by
  obtain ⟨v, m⟩ := exists_place E (n := ℓ + 1) (by simp [P.1.pos])
  let O := (v.valuation E).valuationSubring
  let ρ := IsLocalRing.residue O
  have z (x : O) : ρ x = 0 ↔ v.valuation E x < 1 := (IsLocalRing.residue_eq_zero_iff x).trans (Valuation.mem_maximalIdeal_iff ..)
  let j : 𝓞 E →+* O := (algebraMap (𝓞 E) E).codRestrict O v.valuation_le_one
  have : Finite (IsLocalRing.ResidueField O) := .of_surjective (Ideal.Quotient.lift v.asIdeal (ρ.comp j) fun x h =>
    (z _).2 ((v.valuation_lt_one_iff_mem x).2 h)) <| IsLocalRing.residue_surjective.forall.2 fun x =>
      have ⟨y, h⟩ := v.exists_valuation_sub_lt_of_integer x.2 1
      ⟨y, sub_eq_zero.1 ((map_sub ρ (j y) x).symm.trans ((z _).2 h))⟩
  obtain ⟨t, r, l⟩ : ∃ t : O, (∀ x, shanksCubic (ρ t) x ≠ 0) ∧ 1 < ‖e t‖ := by
    obtain ⟨t, r⟩ := IsLocalRing.residue_surjective.exists.1 (exists_rootless (IsLocalRing.ResidueField O))
    obtain l | l := lt_or_ge 1 ‖e t‖
    · exact ⟨t, r, l⟩
    have a : ρ ℓ = -1 := eq_neg_of_add_eq_zero_left (by simpa using (z (j _)).2 ((v.valuation_lt_one_iff_mem _).2 m))
    obtain ⟨u, i⟩ := (IsUnit.of_map ρ (ℓ : O) (a ▸ isUnit_neg_one)).exists_right_inv
    refine ⟨t + 1 + u, by simpa [show ρ u = -1 by simpa [a, neg_eq_iff_eq_neg, -map_natCast] using congr(ρ $i)], ?_⟩
    have b : 1 < ‖e u‖ := by simpa [eq_inv_of_mul_eq_one_right (show ℓ * e u = 1 by simpa using congr(e $i))] using P.1.one_lt
    have c : ‖e t + 1‖ < ‖e u‖ := by grw [Padic.nonarchimedean, l]; simpa
    simp [Padic.add_eq_max_of_ne c.ne, b]
  obtain ⟨-, L, _, _, σ, o, d, ⟨θ, m⟩, n, f⟩ := exists_field (t := t.1) fun x h => by
    obtain ⟨x, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O x from ⟨shanksCubic (C t) X, by unfold shanksCubic; monicity!, by simpa [shanksCubic] using h⟩)
    exact r (ρ x) (by simpa [shanksCubic, map_ofNat] using congrArg ρ (show shanksCubic t x = 0 from Subtype.ext h))
  obtain ⟨a, u⟩ := v.valuation_exists_uniformizer E
  obtain ⟨D, _, _, c, d, ⟨φ⟩⟩ := exists_cyclic σ a o d m fun y h => by
    obtain ⟨x, n⟩ := n y
    obtain rfl := (algebraMap E L).injective (n.symm.trans h)
    obtain ⟨i, l⟩ := Finite.exists_max fun i => v.valuation E (x i)
    have n : x i ≠ 0 := fun z => by simp [z] at l; simp [l, normForm, Matrix.det_fin_three] at u; exact WithZero.exp_ne_zero u.symm
    let y j : O := ⟨x j / x i, by simpa [O] using div_le_one_of_le₀ (l j) zero_le⟩
    have k : v.valuation E (O.subtype (normForm t (y 0) (y 1) (y 2))) = 1 := (normForm t (y 0) (y 1) (y 2)).2.eq_of_not_lt fun h => by
      have := congrFun ((exists_field r).1 (ρ ∘ y) ((map_normForm ..).symm.trans ((z _).2 h))) i
      simp [z, y, n] at this
    rw [show normForm t.1 (x 0) (x 1) (x 2) = x i ^ 3 * O.subtype (normForm t (y 0) (y 1) (y 2)) by
      rw [map_normForm]; simp [normForm, Matrix.det_fin_three, y]; field_simp, map_mul, k] at u
    have := congrArg WithZero.log u
    simp at this; lia
  let := e.toAlgebra
  obtain ⟨x, z⟩ := exists_padic_root l
  obtain ⟨ψ⟩ := f ℚ_[ℓ] x z
  exact ⟨D, _, _, c, d, (ψ.mapMatrix.comp φ).toRingHom, (ψ.mapMatrix.comp φ).commutes⟩

end SteinbergRankThree.Example
