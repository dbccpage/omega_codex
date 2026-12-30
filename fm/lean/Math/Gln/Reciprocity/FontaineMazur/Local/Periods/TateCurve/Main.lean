import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.Kummer
import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.HasseBound
import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.Arithmetic

open NumberField Matrix Topology FontaineMazurTheory.Inputs WeierstrassCurve
open scoped Classical

namespace FontaineMazurTheory.Local.Periods

namespace Tate

variable {W : WeierstrassCurve ℤ} {L L' : Type} [Field L] [CharZero L] [Field L'] [CharZero L']

theorem mapPoints_injective (f : L →+* L') : Function.Injective (mapPoints W f) := Affine.Point.map_injective _

theorem mapPoints_comm {f : L →+* L'} {σ : L →+* L} {g : L' →+* L'} (h : ∀ x, f (σ x) = g (f x)) (P : Points W L) :
    mapPoints W f (mapPoints W σ P) = mapPoints W g (mapPoints W f P) := by
  simp only [mapPoints, Affine.Point.map_map]
  congr 2
  exact AlgHom.ext h

theorem eventually_mapPoints [IsGalois ℚ L] (g : Gal(L/ℚ)) (P : Points W L) :
    ∀ᶠ k : Gal(L/ℚ) in 𝓝 g, mapPoints W (k : L →+* L) P = mapPoints W (g : L →+* L) P := by
  have near (x : L) : ∀ᶠ k : Gal(L/ℚ) in 𝓝 g, k x = g x := by
    filter_upwards [((stabilizer_isOpen_of_isIntegral (K := ℚ) x).preimage (continuous_const_mul g⁻¹)).mem_nhds
      (by simp)] with k h using g.symm_apply_eq.1 h
  obtain _ | ⟨x, y, h⟩ := P
  · exact .of_forall fun _ => rfl
  · filter_upwards [near x, near y] with k hx hy
    simp [mapPoints, Affine.Point.map_some, hx, hy]

theorem goodReduction_of_equiv (ι : L ≃ₐ[ℚ] L') (h : GoodReduction L') : GoodReduction L := by
  intro W ℓ _ b hb σ A hA p hp ne good 𝔓 max mem
  let j := RingOfIntegers.mapRingEquiv ι.symm.toRingEquiv
  have comm x : j (ι.autCongr σ • x) = σ • j x := RingOfIntegers.ext (ι.symm_apply_apply _)
  have := h W ℓ _ (hb.map (mapPoints_injective (ι : L →+* L'))) (ι.autCongr σ) A
    (fun n v => (mapPoints_comm (by simp) _).symm.trans (congrArg _ (hA n v))) p hp ne good (𝔓.comap j)
    inferInstance (by simpa)
  simp only [Ideal.mem_comap, map_sub, map_pow, comm] at this
  exact ⟨fun k => this.1 fun _ => k _, fun k => this.2 fun _ => k _⟩

variable (L) in
theorem goodReduction [EllipticCurves] [IsGalois ℚ L] [IsAlgClosed L] : GoodReduction L :=
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsAlgClosure ℚ L := ⟨inferInstance, inferInstance⟩
  goodReduction_of_equiv (IsAlgClosure.equiv ℚ L (AlgebraicClosure ℚ)) EllipticCurves.goodReduction

end Tate

open Tate Character

structure IsCohomologyOf {ℓ : ℕ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [CharZero Ω] (W : WeierstrassCurve ℤ)
    (ρ : Gal(Ω/ℚ) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) : Prop where
  continuous : Continuous ρ
  span_eq : Submodule.span (PadicAlgCl ℓ) (Set.range fun g => (ρ g).map (algebraMap _ (PadicAlgCl ℓ))) = ⊤
  exists_bad : ∃ bad, (IsArithmetic bad ⊤ 1 fun g => algebraMap _ (PadicAlgCl ℓ) (ρ g).trace) ∧
    ∀ {p φ}, IsGoodFrobenius bad p φ →
      (ρ φ).trace = p + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point ∧ (ρ φ).det = p

variable [Inputs.EllipticCurves] (ℓ : ℕ) [Fact ℓ.Prime] {q : ℕ} [Fact q.Prime] {Ω : Type} [Field Ω] [CharZero Ω]
  [IsGalois ℚ Ω] [IsAlgClosed Ω] {W : WeierstrassCurve ℤ}

theorem exists_isCohomologyOf_of_basis (Δ0 : W.Δ ≠ 0) {b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ Points W Ω} (hb : IsTateBasis b) :
    ∃ ρ : Gal(Ω/ℚ) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ], IsCohomologyOf W ρ ∧ ∀ (g : Gal(Ω/ℚ)) (A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]),
      (∀ n v, mapPoints W (g : Ω →+* Ω) (b n v) = b n (A *ᵥ v)) → A.det • ρ g = A := by
  have card n := EllipticCurves.card_torsion W Ω (ℓ ^ n) Δ0 (NeZero.ne _)
  obtain ⟨ρ, cont, hρ⟩ := hb.exists_rep card (fun g : Gal(Ω/ℚ) => mapPoints W (g : Ω →+* Ω))
    (Affine.Point.map_id ·) (fun g k P => (Affine.Point.map_map k.toAlgHom g.toAlgHom P).symm) eventually_mapPoints
  let ρ' : Gal(Ω/ℚ) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ] :=
    ⟨⟨fun g => (ρ g⁻¹).adjugate, by simp⟩, fun _ _ => by simp [adjugate_mul_distrib]⟩
  have cont' : Continuous ρ' := (cont.comp continuous_inv).matrix_adjugate
  let bad := insert ℓ (insert 2 W.Δ.natAbs.primeFactors)
  have out {p : ℕ} (hp : p.Prime) (h : p ∉ bad) : p ≠ ℓ ∧ p ≠ 2 ∧ ¬(p : ℤ) ∣ W.Δ := by
    simpa [bad, hp, Δ0, Int.natCast_dvd] using h
  have red g {p} hp h := goodReduction Ω W ℓ b hb g _ (hρ g) p hp (out hp h).1 (out hp h).2.2
  have t' σ : (ρ' σ).trace = (ρ σ⁻¹).trace := by simp [ρ', adjugate_fin_two, trace_fin_two, add_comm]
  have ell : Tate.IsElliptic bad ((algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)).mapMatrix.toMonoidHom.comp ρ') := by
    refine ⟨Finset.mem_insert_self .., cont'.matrix_map
      ((continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp continuous_subtype_val), fun p good hp 𝔓 max mem σ hσ => ?_, ?_⟩
    · simp [ρ', (red σ⁻¹ hp good 𝔓 max mem).1 (Subgroup.inv_mem _ hσ)]
    · rintro p σ ⟨hp, good, 𝔓, max, mem, hσ⟩
      obtain ⟨t, d⟩ := (red σ⁻¹ hp good 𝔓 max mem).2 hσ
      have := Fact.mk hp
      have bound := hasse (by rw [ZMod.ringChar_zmod_n]; exact (out hp good).2.1) (W.map (Int.castRingHom (ZMod p)))
        (by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using (out hp good).2.2)
      rw [ZMod.card] at bound
      refine ⟨_, bound, (AddMonoidHom.map_trace (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) (ρ' σ)).symm.trans ?_,
        (RingHom.map_det _ (ρ' σ)).symm.trans ?_⟩
      · simp [t', t]
      · simp [ρ', det_adjugate, d]
  refine ⟨ρ', ⟨cont', ell.span_eq, bad, ?_, ?_⟩, fun g A hA => ?_⟩
  · simp only [AddMonoidHom.map_trace]
    exact ell.isArithmetic
  · rintro p σ ⟨hp, good, 𝔓, max, mem, hσ⟩
    obtain ⟨t, d⟩ := (red σ⁻¹ hp good 𝔓 max mem).2 hσ
    exact ⟨(t' σ).trans t, by simp [ρ', det_adjugate, d]⟩
  · obtain rfl : ρ g = A := hb.matrix_ext fun n v => by rw [← hρ, hA]
    rw [← smul_one_mul, ← mul_adjugate, mul_assoc]
    change _ * (_ * adjugate (ρ _)) = _
    rw [← adjugate_mul_distrib, ← map_mul, inv_mul_cancel, map_one, adjugate_one, mul_one]

variable (Ω) in
theorem exists_isCohomologyOf (Δ0 : W.Δ ≠ 0) : ∃ ρ : Gal(Ω/ℚ) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ], IsCohomologyOf W ρ :=
  have ⟨_, hb⟩ := exists_isTateBasis fun n => EllipticCurves.card_torsion W Ω (ℓ ^ n) Δ0 (NeZero.ne _)
  (exists_isCohomologyOf_of_basis ℓ Δ0 hb).imp fun _ => And.left

theorem exists_split_tateCurve (e : Ω →+* PadicAlgCl q) :
    ∃ (ρ : Gal(Ω/ℚ) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) (c : PeriodRingTheory.GalK ℚ_[q] → ℤ_[ℓ]), IsCohomologyOf ⟨1, 0, 0, 0, q⟩ ρ ∧
      IsKummerCocycle c ∧ ∀ g, (cyclo ℓ g : ℤ_[ℓ]) • ρ (restrict e g) = !![(cyclo ℓ g : ℤ_[ℓ]), c g; 0, 1] := by
  set W : WeierstrassCurve ℤ := ⟨1, 0, 0, 0, q⟩
  have hΔ : W.Δ = q * -(1 + 432 * q) := by simp only [W, Δ, b₂, b₄, b₆, b₈]; ring
  have hc₄ : W.c₄ = 1 := by simp [W, c₄, b₂, b₄]
  have Δ0 : W.Δ ≠ 0 := hΔ ▸ mul_ne_zero (NeZero.ne _) (by omega)
  obtain ⟨a, φ, a0, a1, mul, ker, equiv⟩ := EllipticCurves.uniformisation W q Δ0 ⟨_, hΔ⟩
    (by rw [hc₄]; exact_mod_cast (Fact.out : q.Prime).not_dvd_one) (by
      convert isSquare_one_add (Padic.norm_natCast_lt_one_iff.2 (dvd_mul_left q 216)) using 1
      simp only [hc₄, W, c₆, b₂, b₄, b₆]; push_cast; ring)
  obtain ⟨b', c, hb', hc, act⟩ := exists_kummer_basis ℓ a0 a1 mul ker
  obtain ⟨b, hb, same⟩ := hb'.exists_descent (fun n => EllipticCurves.card_torsion W _ _ Δ0 (NeZero.ne _))
    (fun n => EllipticCurves.card_torsion W Ω _ Δ0 (NeZero.ne _)) (mapPoints_injective e)
  obtain ⟨ρ, h, eq⟩ := exists_isCohomologyOf_of_basis ℓ Δ0 hb
  refine ⟨ρ, c, h, hc, fun g => .trans (by simp) (eq (restrict e g) _ fun n v => mapPoints_injective e ?_)⟩
  rw [same, ← act g _ (equiv g), ← same]
  exact mapPoints_comm (restrict_apply e g) _

theorem exists_isTateCurve (e : Ω →+* PadicAlgCl q) : ∃ ρ : Gal(Ω/ℚ) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ], IsTateCurve e ρ :=
  have ⟨ρ, c, h, hc, eq⟩ := exists_split_tateCurve ℓ e
  ⟨ρ, h.continuous, h.span_eq, h.exists_bad.imp fun _ => And.left, c, ⊤, hc, isOpen_univ, fun g _ => eq g⟩

end FontaineMazurTheory.Local.Periods
