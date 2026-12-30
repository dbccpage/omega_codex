import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.DeRhamTraces
import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.ConjugationAngles

set_option synthInstance.maxHeartbeats 200000

open NumberField

namespace FontaineMazurTheory.Weights

open Character Local.Parameters Local.Hodge Automorphy.Serre.Tate

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ w : ℕ} [Fact ℓ.Prime] {H : Subgroup Gal(Ω/ℚ)}
  {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {W : (Ω →+* PadicAlgCl ℓ) → Multiset ℤ} {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)}
  {σ : PadicAlgCl ℓ →+* ℂ} {Θ : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → Multiset ℤ}

variable [Inputs.EllipticCurves]

theorem IsTensorial.sum_eq [H.Normal] [Fintype (Gal(Ω/ℚ) ⧸ H)] (angles : IsTensorial 𝒮 σ Θ) (sys : ∀ σ : PadicAlgCl ℓ →+* ℂ, IsComplete σ 𝒮)
    (h : IsGeometricTrace H w τ W) (e : Ω →+* PadicAlgCl ℓ) :
    ∑ x : Gal(Ω/ℚ) ⧸ H, (W (e.comp x.out.toRingHom)).map (fun a : ℤ => 2 * a - w) = ∑ x : Gal(Ω/ℚ) ⧸ H, Θ (conjugateBy x.out τ) := by
  obtain ⟨bad, ar⟩ := h.arith
  have induced : ind H τ = ∑ x : Gal(Ω/ℚ) ⧸ H, conjugateBy x.out τ := funext fun g => by rw [Finset.sum_apply]; exact finsum_eq_sum_of_fintype _
  obtain ⟨P, belongs⟩ := (sys σ).exists_belongs ar.induce
  obtain ⟨k, weights, eq⟩ := exists_weights sys e ar.induce (fun γ => by
    simpa only [induced, Finset.sum_fn, mul_one] using
      Submodule.sum_mem _ (t := .univ) fun (x : Gal(Ω/ℚ) ⧸ H) _ => (h.conjugate x.out).deRham γ 1) belongs
  rw [angles.parameter ⟨_, ar.induce⟩ belongs] at eq
  rw [induced] at weights eq
  have total := weights.unique (.sum fun x => (h.conjugate x.out).weights e)
  have add := Finset.sum_induction_nonempty (fun x : Gal(Ω/ℚ) ⧸ H => (conjugateBy x.out τ, Θ (conjugateBy x.out τ))) (fun y => Arith H w y.1 ∧ Θ y.1 = y.2)
    (fun _ _ a b => ⟨a.1.add b.1, (angles.add a.1 b.1).trans (congrArg₂ _ a.2 b.2)⟩) Finset.univ_nonempty fun x _ => ⟨(h.conjugate _).arith, rfl⟩
  simp only [Prod.fst_sum, Prod.snd_sum] at add
  rw [← add.2, eq]
  exact ((congrArg _ total).trans (map_sum (Multiset.mapAddMonoidHom fun a : ℤ => 2 * a - w) _ _)).symm.trans (Multiset.map_map ..)

theorem IsTensorial.exists_conjugate (angles : IsTensorial 𝒮 σ Θ) (sys : ∀ σ : PadicAlgCl ℓ →+* ℂ, IsComplete σ 𝒮) (H : Subgroup Gal(Ω/ℚ)) [H.Normal]
    [H.FiniteIndex] (e : Ω →+* PadicAlgCl ℓ) :
    ∃ γ, ∀ {w τ W}, IsGeometricTrace H w τ W → (W e).map (fun a : ℤ => 2 * a - w) = Θ (conjugateBy γ τ) := by
  have := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ H)
  obtain ⟨y, eq⟩ := exists_eq_of_sums (ι := Gal(Ω/ℚ) ⧸ H) (fun A B => ∃ w τ W, IsGeometricTrace H w τ W ∧
      (fun x => (W (e.comp x.out.toRingHom)).map fun a : ℤ => 2 * a - w) = A ∧ (fun x => Θ (conjugateBy x.out τ)) = B)
    (by
      rintro _ _ _ _ ⟨w, τ, W, h, rfl, rfl⟩ ⟨w', τ', W', h', rfl, rfl⟩
      exact ⟨_, _, _, h.mul h', funext fun x => map_sums (fun a b => by push_cast; ring) _ _,
        funext fun x => angles.product (h.conjugate x.out).arith (h'.conjugate x.out).arith⟩)
    (by rintro _ _ ⟨w, τ, W, h, rfl, rfl⟩; exact angles.sum_eq sys h e) 1
  refine ⟨y.out, fun h => ?_⟩
  rw [← h.comp_eq ((QuotientGroup.eq_one_iff _).1 (QuotientGroup.out_eq' 1))]
  exact eq _ _ ⟨_, _, _, h, rfl, rfl⟩

theorem IsGeometricTrace.symmetric (h : IsGeometricTrace H w τ W) (sys : ∀ σ : PadicAlgCl ℓ →+* ℂ, IsComplete σ 𝒮)
    {ι : Ω →+* ℂ} {c : Gal(Ω/ℚ)} (hc : ComplexEmbedding.IsConj ι c) (e : Ω →+* PadicAlgCl ℓ) :
    W (e.comp c.toRingHom) = (W e).map fun a : ℤ => w - a := by
  obtain ⟨T, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h.arith.isOpen H.one_mem
  replace h := h.res (T := T.toSubgroup) sub T.isOpen
  have := h.arith.finiteIndex
  obtain ⟨σ⟩ : Nonempty (PadicAlgCl ℓ →+* ℂ) := nonempty_complexEmbedding ..
  obtain ⟨Θ, angles, symmetric⟩ := exists_symmetric_angles sys σ h.arith
  obtain ⟨γ, eq⟩ := angles.exists_conjugate sys T.toSubgroup e
  have := symmetric γ (hc.comp γ⁻¹)
  rw [inv_inv, inv_mul_cancel_right, conjugateBy_mul, ← eq h, ← eq (h.conjugate c)] at this
  refine Multiset.map_injective (f := fun a : ℤ => 2 * a - w) (fun a b eq => by simpa using eq) (this.trans ?_)
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => by simp only [Function.comp_apply]; ring

end FontaineMazurTheory.Weights
