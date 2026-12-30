import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.CosetRepresentatives
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section

open scoped Classical NumberField Matrix
open IsDedekindDomain Matrix
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂)

noncomputable section
namespace NormFunctor.IwahoriOrbitSum
open NormFunctor.PowerSubgroupFixedVectors NormFunctor.IwahoriNormalityHecke NormFunctor.CosetPairsTwist NormFunctor.DiagonalOrderFixedPair NormFunctor.TwistedFibreSums

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}

section orbits

def iwahoriOrbit (β : IwahoriCoset v m) : Set (IwahoriCoset v m) := {β' | ∃ u ∈ IwahoriSubgroup₃ v m, u • β = β'}

def monomialPointOfSet (S : Set (IwahoriCoset v m)) : Gv v m :=
  if h : ∃ n : Gv v m, Mon n ∧ (n : IwahoriCoset v m) ∈ S then h.choose else 1

def monomialOrbitRep (β : IwahoriCoset v m) : Gv v m := monomialPointOfSet (iwahoriOrbit β)

theorem mem_iwahoriOrbit_self (β : IwahoriCoset v m) : β ∈ iwahoriOrbit β := ⟨1, one_mem _, one_smul _ _⟩

theorem iwahoriOrbit_eq_of_mem {β β' : IwahoriCoset v m} (h : β' ∈ iwahoriOrbit β) : iwahoriOrbit β' = iwahoriOrbit β := by
  obtain ⟨u, hu, rfl⟩ := h
  ext γ
  constructor
  · rintro ⟨u', hu', rfl⟩; exact ⟨u' * u, mul_mem hu' hu, mul_smul _ _ _⟩
  · rintro ⟨u', hu', rfl⟩
    exact ⟨u' * u⁻¹, mul_mem hu' (inv_mem hu), by rw [mul_smul, inv_smul_smul]⟩

theorem rep_eq {β β' : IwahoriCoset v m} (h : β' ∈ iwahoriOrbit β) : monomialOrbitRep β' = monomialOrbitRep β := by
  rw [monomialOrbitRep, monomialOrbitRep, iwahoriOrbit_eq_of_mem h]

theorem rep_spec (β : IwahoriCoset v m) : Mon (monomialOrbitRep β) ∧ ((monomialOrbitRep β : Gv v m) : IwahoriCoset v m) ∈ iwahoriOrbit β := by
  have ex : ∃ n : Gv v m, Mon n ∧ (n : IwahoriCoset v m) ∈ iwahoriOrbit β := by
    induction β using QuotientGroup.induction_on with | H b => ?_
    obtain ⟨u, hu, n, hn, w, hw, rfl⟩ := TameTaylorWilesSystems.ParahoricHeckeTheory.bruhat (w := (Valued.v : Valuation (Fv v) _)) b
    refine ⟨n, hn, u⁻¹, inv_mem (mem_iwahori_of_mem_parahoric hu), ?_⟩
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    have := mem_iwahori_of_mem_parahoric hw
    simpa [mul_assoc] using this
  have e : monomialOrbitRep β = ex.choose := by rw [monomialOrbitRep, monomialPointOfSet, dif_pos ex]
  rw [e]; exact ex.choose_spec

theorem k_orb {h u : Gv v m} (hh : Mon h) (hu : u ∈ IwahoriSubgroup₃ v m) :
    ∃ k ∈ IwahoriPowerSubgroup v m M, u • (h : IwahoriCoset v m) = k • (h : IwahoriCoset v m) := by
  have hne : ∀ j, u.val j j ≠ 0 := fun j e => by
    have := diag_one hu j; rw [e, map_zero] at this; exact zero_ne_one this
  let t : Fin m → (Fv v)ˣ := fun j => Units.mk0 (u.val j j) (hne j)
  have ht : ∀ j, Valued.v (t j : Fv v) = 1 := fun j => diag_one hu j
  have hd := diagonal_units_mem_iwahori ht
  refine ⟨u * (TameTaylorWilesSystems.ParahoricHeckeTheory.dg t)⁻¹, mem_iwahoriPowerSubgroup_iff_isDiagonalPower.2 ⟨mul_mem hu (inv_mem hd), fun j => ⟨1, by simp, ?_⟩⟩, ?_⟩
  · rw [← map_inv, Units.val_mul, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂, Matrix.mul_diagonal]
    simp [t, hne j]
  · obtain ⟨π, hπ⟩ := (show TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ h from hh).conj
    have hc : h⁻¹ * TameTaylorWilesSystems.ParahoricHeckeTheory.dg t * h ∈ IwahoriSubgroup₃ v m := by
      have e : h⁻¹ * TameTaylorWilesSystems.ParahoricHeckeTheory.dg t * h = TameTaylorWilesSystems.ParahoricHeckeTheory.dg (t ∘ π) := Units.ext (by
        rw [Units.val_mul, Units.val_mul, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂, hπ]; rfl)
      rw [e]; exact diagonal_units_mem_iwahori fun j => ht _
    rw [MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul, QuotientGroup.eq]
    have e : (u * h)⁻¹ * (u * (TameTaylorWilesSystems.ParahoricHeckeTheory.dg t)⁻¹ * h) = (h⁻¹ * TameTaylorWilesSystems.ParahoricHeckeTheory.dg t * h)⁻¹ := by group
    rw [e]; exact inv_mem hc

end orbits

section sums
variable {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T (Gv v m) N)

theorem step_pairs (g g' : Gv v m) {x : N} (hx : x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M)) :
    hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g (hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g' x) =
      ∑ z ∈ pairs M g g', ρ z.2.out x := by
  have hm : x ∈ TameTaylorWilesSystems.Iso ρ (IwahoriPowerSubgroup v m M) 1 := by rwa [iso_eq]
  have := fin_k (M := M) g'
  have hy := heckeOperator_apply_mem_fixed ρ hx (U := IwahoriPowerSubgroup v m M) (V := IwahoriPowerSubgroup v m M) (g := g')
  rw [heckeOperator_iwahoriPower_eq_sum_cosets ρ g hy, heckeOperator_iwahoriPower_eq_sum_cosets ρ g' hx, pairs, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_image fun β _ β' _ e => smul_left_cancel _ (Prod.mk.inj e).2, map_sum]
    exact Finset.sum_congr rfl fun β _ => (TameTaylorWilesSystems.ParahoricHeckeTheory.cosetTranslate_smul hm _ _).symm
  · intro α _ α' _ hne
    refine Finset.disjoint_left.2 fun p hp hp' => hne ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨y', -, e⟩ := Finset.mem_image.1 hp'
    exact (Prod.mk.inj e).1.symm

def pSum (g g' : Gv v m) (x : N) (β : IwahoriCoset v m) : N :=
  ∑ z ∈ (pairs M g g').filter (fun z => projIwahoriCoset z.2 = β), ρ z.2.out x

theorem pSum_smul {g g' k : Gv v m} (hk : k ∈ IwahoriPowerSubgroup v m M) {x : N} (hx : x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M))
    (β : IwahoriCoset v m) : pSum (M := M) ρ g g' x (k • β) = ρ k (pSum (M := M) ρ g g' x β) := by
  have hm : x ∈ TameTaylorWilesSystems.Iso ρ (IwahoriPowerSubgroup v m M) 1 := by rwa [iso_eq]
  rw [pSum, pSum, map_sum]
  refine Finset.sum_nbij' (k⁻¹ • ·) (k • ·) ?_ ?_ (fun _ _ => smul_inv_smul k _)
    (fun _ _ => inv_smul_smul k _) ?_
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨pairs_K (inv_mem hk) hz.1, ?_⟩
    rw [Prod.smul_snd, projIwahoriCoset_smul, hz.2, inv_smul_smul]
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨pairs_K hk hz.1, by rw [Prod.smul_snd, projIwahoriCoset_smul, hz.2]⟩
  · intro z _
    show TameTaylorWilesSystems.ParahoricHeckeTheory.rb ρ _ x z.2 = ρ k (TameTaylorWilesSystems.ParahoricHeckeTheory.rb ρ _ x (k⁻¹ • z).2)
    rw [Prod.smul_snd, ← TameTaylorWilesSystems.ParahoricHeckeTheory.cosetTranslate_smul hm, smul_inv_smul]

theorem pSum_fiber (g g' h : Gv v m) (x : N) :
    pSum (M := M) ρ g g' x (h : IwahoriCoset v m) = ρ h (∑ z ∈ pairsOverIwahoriCoset M g g' h, translatedPairTerm ρ h x z) := by
  rw [pSum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [translatedPairTerm, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

def pairCosetImage (g g' : Gv v m) : Finset (IwahoriCoset v m) := (pairs M g g').image fun z => projIwahoriCoset z.2

theorem bset_iwahoriPowerSubgroup {g g' k : Gv v m} (hk : k ∈ IwahoriPowerSubgroup v m M) {β : IwahoriCoset v m} (hβ : β ∈ pairCosetImage (M := M) g g') :
    k • β ∈ pairCosetImage (M := M) g g' := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hβ
  exact Finset.mem_image.2 ⟨k • z, pairs_K hk hz, by rw [Prod.smul_snd, projIwahoriCoset_smul]⟩

theorem orbit_sum {g g' n : Gv v m} (hn : n ∈ (pairCosetImage (M := M) g g').image monomialOrbitRep) {x : N}
    (hx : x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M)) :
    ∑ β ∈ (pairCosetImage (M := M) g g').filter (fun β => monomialOrbitRep β = n), pSum (M := M) ρ g g' x β =
      hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) n (∑ z ∈ pairsOverIwahoriCoset M g g' n, translatedPairTerm ρ n x z) := by
  obtain ⟨β0, hβ0, hr0⟩ := Finset.mem_image.1 hn
  have hnm : Mon n := hr0 ▸ (rep_spec β0).1
  have hnmn : TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ n := hnm
  have hnI : ((n : Gv v m) : IwahoriCoset v m) ∈ iwahoriOrbit β0 := hr0 ▸ (rep_spec β0).2
  have hrn : monomialOrbitRep ((n : Gv v m) : IwahoriCoset v m) = n := by rw [rep_eq hnI, hr0]
  have hnB : ((n : Gv v m) : IwahoriCoset v m) ∈ pairCosetImage (M := M) g g' := by
    obtain ⟨u, hu, e⟩ := hnI
    obtain ⟨k, hk, e2⟩ := k_orb (M := M) hnm (inv_mem hu)
    have : β0 = k • ((n : Gv v m) : IwahoriCoset v m) := by rw [← e2, ← e, inv_smul_smul]
    have h2 := bset_iwahoriPowerSubgroup (inv_mem hk) hβ0
    rwa [this, inv_smul_smul] at h2
  have hy : (∑ z ∈ pairsOverIwahoriCoset M g g' n, translatedPairTerm ρ n x z) ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M) :=
    Submodule.sum_mem _ fun z hz => translatedPairTerm_mem_fixed ρ hx (Finset.mem_filter.1 hz).2
  have hmy : (∑ z ∈ pairsOverIwahoriCoset M g g' n, translatedPairTerm ρ n x z) ∈ TameTaylorWilesSystems.Iso ρ (IwahoriPowerSubgroup v m M) 1 := by rwa [iso_eq]
  rw [heckeOperator_iwahoriPower_eq_sum_cosets ρ n hy]
  symm
  refine Finset.sum_bij (fun γ _ => projIwahoriCoset γ) ?_ ?_ ?_ ?_
  · intro γ hγ
    obtain ⟨k, hk, rfl⟩ := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) γ).1 hγ
    rw [projIwahoriCoset_smul, projIwahoriCoset_mk, Finset.mem_filter]
    exact ⟨bset_iwahoriPowerSubgroup hk hnB, by rw [rep_eq ⟨k, iwahoriPowerSubgroup_le hk, rfl⟩, hrn]⟩
  · intro γ hγ γ' hγ' e
    obtain ⟨k, hk, rfl⟩ := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) γ).1 hγ
    obtain ⟨k', hk', rfl⟩ := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) γ').1 hγ'
    rw [projIwahoriCoset_smul, projIwahoriCoset_smul, projIwahoriCoset_mk, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul,
      smul_eq_mul, QuotientGroup.eq] at e
    rw [MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul, QuotientGroup.eq]
    have e2 : (k * n)⁻¹ * (k' * n) = n⁻¹ * (k⁻¹ * k') * n := by group
    rw [e2] at e ⊢
    exact monomial_conj_mem_iwahoriPowerSubgroup hnmn (mul_mem (inv_mem hk) hk') e
  · intro β hβ
    obtain ⟨hβB, hr⟩ := Finset.mem_filter.1 hβ
    obtain ⟨u, hu, e⟩ : ((n : Gv v m) : IwahoriCoset v m) ∈ iwahoriOrbit β := hr ▸ (rep_spec β).2
    obtain ⟨k, hk, e2⟩ := k_orb (M := M) hnm (inv_mem hu)
    refine ⟨k • ((n : Gv v m) : IwahoriPowerCoset v m M), (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) _).2 ⟨k, hk, rfl⟩, ?_⟩
    rw [projIwahoriCoset_smul, projIwahoriCoset_mk, ← e2, ← e, inv_smul_smul]
  · intro γ hγ
    obtain ⟨k, hk, rfl⟩ := (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset (fin_k _) γ).1 hγ
    rw [projIwahoriCoset_smul, projIwahoriCoset_mk, pSum_smul ρ hk hx, pSum_fiber]
    show TameTaylorWilesSystems.ParahoricHeckeTheory.rb ρ _ _ (k • ((n : Gv v m) : IwahoriPowerCoset v m M)) = _
    rw [TameTaylorWilesSystems.ParahoricHeckeTheory.cosetTranslate_smul hmy, TameTaylorWilesSystems.ParahoricHeckeTheory.rb_coset_eq_apply hmy]

end sums
end NormFunctor.IwahoriOrbitSum
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂)

noncomputable section
namespace NormFunctor.HoM
open NormFunctor.PowerSubgroupFixedVectors NormFunctor.IwahoriNormalityHecke NormFunctor.CosetPairsTwist NormFunctor.DiagonalOrderFixedPair NormFunctor.TwistedFibreSums NormFunctor.IwahoriOrbitSum

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}

theorem mem_H {g g' n : Gv v m} (hn : n ∈ (pairCosetImage (M := M) g g').image monomialOrbitRep) :
    Mon n ∧ monomialOrbitRep ((n : Gv v m) : IwahoriCoset v m) = n := by
  obtain ⟨β0, -, hr0⟩ := Finset.mem_image.1 hn
  have hnI : ((n : Gv v m) : IwahoriCoset v m) ∈ iwahoriOrbit β0 := hr0 ▸ (rep_spec β0).2
  exact ⟨hr0 ▸ (rep_spec β0).1, by rw [rep_eq hnI, hr0]⟩

theorem monomialOrbitRep_inv_mul_mem_iwahori {g g' : Gv v m} (hg : Mon g) (hg' : Mon g') :
    (monomialOrbitRep ((g * g' : Gv v m) : IwahoriCoset v m))⁻¹ * (g * g') ∈ IwahoriSubgroup₃ v m := by
  set n0 := monomialOrbitRep ((g * g' : Gv v m) : IwahoriCoset v m)
  obtain ⟨hn0, u, hu, e⟩ := rep_spec ((g * g' : Gv v m) : IwahoriCoset v m)
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq] at e
  have e' : n0⁻¹ * (u * (g * g')) ∈ IwahoriSubgroup₃ v m := by
    have := inv_mem e; simpa [mul_assoc] using this
  have hd : TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder Valued.v (fun i : Fin m => i.val) (u * (g * g')) :=
    TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder.of_eq (TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃.df (show TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ n0 from hn0) _) (QuotientGroup.eq.2 (mem_parahoric_of_mem_iwahori e'))
  have h2 := mem_iwahori_of_mem_parahoric (QuotientGroup.eq.1
    (TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder.uniq (mem_parahoric_of_mem_iwahori hu) (TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃.mul (show TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ g from hg) (show TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃ g' from hg')) hd))
  have e3 : n0⁻¹ * (g * g') = (n0⁻¹ * (u * (g * g'))) * ((u * (g * g'))⁻¹ * (g * g')) := by group
  rw [e3]; exact mul_mem e' h2

end NormFunctor.HoM

namespace NormFunctor.C
open NormFunctor.PowerSubgroupFixedVectors NormFunctor.IwahoriNormalityHecke NormFunctor.CosetPairsTwist NormFunctor.DiagonalOrderFixedPair NormFunctor.TwistedFibreSums NormFunctor.IwahoriOrbitSum NormFunctor.HoM

theorem proP_iwahoriHecke_mod_norms_one_place : ProPIwahoriHeckeModNormsOnePlace := by
  intro F _ _ v m M ϖ u T N _ _ _ ρ hT _ g g' hg hg' x hx
  set H := (pairCosetImage (M := M) g g').image monomialOrbitRep with hH
  set n0 := monomialOrbitRep ((g * g' : Gv v m) : IwahoriCoset v m) with hn0
  have hn0I := monomialOrbitRep_inv_mul_mem_iwahori hg hg'
  have hn0H : n0 ∈ H := Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨_, z0_mem g g', projIwahoriCoset_mk _⟩, rfl⟩
  have hn0c : ((g * g' : Gv v m) : IwahoriCoset v m) = ((n0 : Gv v m) : IwahoriCoset v m) := by
    refine (QuotientGroup.eq.2 ?_).symm; exact hn0I
  have e1 : hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g (hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g' x) =
      ∑ n ∈ H, hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) n (∑ z ∈ pairsOverIwahoriCoset M g g' n, translatedPairTerm ρ n x z) := by
    rw [step_pairs ρ g g' hx, ← Finset.sum_fiberwise_of_maps_to
      (g := fun z : IwahoriPowerCoset v m M × IwahoriPowerCoset v m M => projIwahoriCoset z.2) (t := pairCosetImage (M := M) g g')
      (fun z hz => Finset.mem_image_of_mem _ hz), ← Finset.sum_fiberwise_of_maps_to (g := monomialOrbitRep) (t := H)
      (fun β hβ => Finset.mem_image_of_mem _ hβ)]
    exact Finset.sum_congr rfl fun n hn => orbit_sum ρ hn hx
  have e2 : hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) (g * g') x =
      ∑ n ∈ H, hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) n
        (if ((g * g' : Gv v m) : IwahoriCoset v m) = (n : IwahoriCoset v m) then ρ (n⁻¹ * (g * g')) x else 0) := by
    rw [Finset.sum_eq_single n0]
    · rw [if_pos hn0c, ← heckeOperator_iwahoriPower_mul_right ρ hn0I n0 hx, mul_inv_cancel_left]
    · intro n hn hne
      rw [if_neg, map_zero]
      intro e
      refine hne ?_
      rw [← (mem_H hn).2, ← e]
    · intro h; exact absurd hn0H h
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun n hn => ?_
  rw [← map_sub]
  exact heckeOperator_monomial_mem_norms ρ (mem_H hn).1 hT.unit (fib_sum ρ hg hg' (mem_H hn).1 hT hx)

end NormFunctor.C
end
end
section

open scoped Classical NumberField
open IsDedekindDomain IsLocalRing
open TameTaylorWilesSystems (Fv)

noncomputable section
namespace NormFunctor.ResidueUnitGenerator

theorem grp_dvd {G : Type} [CommGroup G] [Finite G] [IsCyclic G] (M : ℕ) (hM : M ∣ Nat.card G) (hM0 : 0 < M)
    (g : G) (hgen : ∀ x : G, ∃ b : ℕ, ∃ h : G, x = g ^ b * h ^ M) (a : ℕ) (ha : ∃ h : G, g ^ a = h ^ M) :
    M ∣ a := by
  set H : Subgroup G := (powMonoidHom M : G →* G).range with hH
  have memH : ∀ h : G, h ^ M ∈ H := fun h => ⟨h, rfl⟩
  have hq : ∀ x : G ⧸ H, x ∈ Subgroup.zpowers (g : G ⧸ H) := by
    intro x
    induction x using QuotientGroup.induction_on with | H x => ?_
    obtain ⟨b, h, rfl⟩ := hgen x
    refine ⟨b, ?_⟩
    simp only [zpow_natCast]
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (memH h), mul_one, QuotientGroup.mk_pow]
  have ho := orderOf_eq_card_of_forall_mem_zpowers hq
  have c1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have c2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (powMonoidHom M : G →* G).ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (powMonoidHom M : G →* G)).toEquiv] at c2
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have e1 : Nat.card (G ⧸ H) = Nat.card (powMonoidHom M : G →* G).ker := by
    rw [← hH] at c2
    have : Nat.card (G ⧸ H) * Nat.card H = Nat.card (powMonoidHom M : G →* G).ker * Nat.card H := by
      rw [← c1, c2, mul_comm]
    exact Nat.eq_of_mul_eq_mul_right hHpos this
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := G)
  have oγ := orderOf_eq_card_of_forall_mem_zpowers hγ
  have hne : orderOf γ ≠ 0 := by rw [oγ]; exact Nat.card_pos.ne'
  have oc := orderOf_pow_orderOf_div hne (oγ ▸ hM)
  have le1 : Subgroup.zpowers (γ ^ (orderOf γ / M)) ≤ (powMonoidHom M : G →* G).ker := by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker, powMonoidHom_apply]
    have := pow_orderOf_eq_one (γ ^ (orderOf γ / M))
    rwa [oc] at this
  have le2 := Subgroup.card_le_of_le le1
  rw [Nat.card_zpowers, oc] at le2
  have d1 : orderOf (g : G ⧸ H) ∣ M := orderOf_dvd_of_pow_eq_one (by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact memH g)
  have eM : orderOf (g : G ⧸ H) = M :=
    le_antisymm (Nat.le_of_dvd hM0 d1) (by rw [ho, e1]; exact le2)
  obtain ⟨h, hh⟩ := ha
  rw [← eM]
  exact orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hh]; exact memH h)


section fld
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}

def residueOfIntegral (x : Fv v) (h : Valued.v x ≤ 1) : ResidueField (v.adicCompletionIntegers F) :=
  residue _ ⟨x, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 h⟩

theorem res_zero_iff (r : v.adicCompletionIntegers F) : residue _ r = 0 ↔ Valued.v (r : Fv v) < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    (HeightOneSpectrum.adicCompletionIntegers.integers F v).isUnit_iff_valuation_eq_one]
  have h1 : Valued.v (r : Fv v) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 r.2
  exact ⟨fun h => lt_of_le_of_ne h1 h, fun h => h.ne⟩

theorem residueOfIntegral_eq_iff {x y : Fv v} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    residueOfIntegral x hx = residueOfIntegral y hy ↔ Valued.v (x - y) < 1 := by
  rw [← sub_eq_zero, residueOfIntegral, residueOfIntegral, ← map_sub]
  exact res_zero_iff _

theorem residueOfIntegral_ne_zero {x : Fv v} (hx : Valued.v x = 1) : residueOfIntegral x hx.le ≠ 0 := by
  intro h
  have := (res_zero_iff _).1 h
  exact this.ne hx

theorem residueOfIntegral_mul {x y : Fv v} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) (hxy : Valued.v (x * y) ≤ 1) :
    residueOfIntegral (x * y) hxy = residueOfIntegral x hx * residueOfIntegral y hy := by
  rw [residueOfIntegral, residueOfIntegral, residueOfIntegral, ← map_mul]; rfl

theorem residueOfIntegral_pow {x : Fv v} (hx : Valued.v x ≤ 1) (n : ℕ) (hxn : Valued.v (x ^ n) ≤ 1) :
    residueOfIntegral (x ^ n) hxn = residueOfIntegral x hx ^ n := by
  rw [residueOfIntegral, residueOfIntegral, ← map_pow]; rfl

theorem pow_le {x : Fv v} (hx : Valued.v x = 1) (n : ℕ) : Valued.v (x ^ n) = 1 := by
  rw [map_pow, hx, one_pow]

theorem absNorm_ne_one : Ideal.absNorm v.asIdeal ≠ 1 := by
  rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top

theorem absNorm_ne_zero : Ideal.absNorm v.asIdeal ≠ 0 := by
  rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot

theorem dvd_of_pow {M : ℕ} {ϖ u : (Fv v)ˣ} (hT : TaylorWilesLocalData₂ M ϖ u) {a : ℕ} {y : Fv v} (hy : Valued.v y = 1)
    (h : Valued.v ((u : Fv v) ^ a - y ^ M) < 1) : M ∣ a := by
  have hcard : Nat.card (ResidueField (v.adicCompletionIntegers F)) = Ideal.absNorm v.asIdeal := AutomorphyLiftingStatement.card_res v
  have : Finite (ResidueField (v.adicCompletionIntegers F)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact absNorm_ne_zero)
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with e | e
    · have := hT.dvd; rw [e, zero_dvd_iff] at this
      exact absurd (by have := absNorm_ne_zero (v := v); omega) (absNorm_ne_one (v := v))
    · exact e
  have hu := hT.unit
  let ru : (ResidueField (v.adicCompletionIntegers F))ˣ := Units.mk0 _ (residueOfIntegral_ne_zero hu)
  have hdvd : M ∣ Nat.card (ResidueField (v.adicCompletionIntegers F))ˣ := by
    rw [Nat.card_units, hcard]; exact hT.dvd
  refine grp_dvd M hdvd hM0 ru (fun x => ?_) a ⟨Units.mk0 _ (residueOfIntegral_ne_zero hy), ?_⟩
  · obtain ⟨r, hr⟩ := residue_surjective (x : ResidueField (v.adicCompletionIntegers F))
    have h1 : Valued.v (r : Fv v) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 r.2
    have hr1 : Valued.v (r : Fv v) = 1 := by
      refine le_antisymm h1 (not_lt.1 fun e => x.ne_zero ?_)
      rw [← hr]; exact (res_zero_iff r).2 e
    obtain ⟨b, y', hy', hlt⟩ := hT.gen _ hr1
    refine ⟨b, Units.mk0 _ (residueOfIntegral_ne_zero hy'), Units.ext ?_⟩
    have e1 := (residueOfIntegral_eq_iff h1 (by rw [map_mul, pow_le hu, pow_le hy', one_mul])).2 hlt
    rw [residueOfIntegral_mul (pow_le hu b).le (pow_le hy' M).le, residueOfIntegral_pow hu.le, residueOfIntegral_pow hy'.le] at e1
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, ru]
    rw [← e1, ← hr]; rfl
  · refine Units.ext ?_
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, ru]
    rw [← residueOfIntegral_pow hu.le a (pow_le hu a).le, ← residueOfIntegral_pow hy.le M (pow_le hy M).le]
    exact (residueOfIntegral_eq_iff _ _).2 h


def residueUnit₄ (u : Fv v) : (ResidueField (v.adicCompletionIntegers F))ˣ :=
  if h : Valued.v u = 1 then Units.mk0 _ (residueOfIntegral_ne_zero h) else 1

theorem residueUnit_val₂ {u : Fv v} (h : Valued.v u = 1) : (residueUnit₄ u : ResidueField (v.adicCompletionIntegers F)) = residueOfIntegral u h.le := by
  rw [residueUnit₄, dif_pos h]; rfl

theorem finRes : Finite (ResidueField (v.adicCompletionIntegers F)) :=
  Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res v]; exact absNorm_ne_zero)

theorem unit_lift (x : (ResidueField (v.adicCompletionIntegers F))ˣ) :
    ∃ (y : Fv v) (h : Valued.v y = 1), (x : ResidueField (v.adicCompletionIntegers F)) = residueOfIntegral y h.le := by
  obtain ⟨r, hr⟩ := residue_surjective (x : ResidueField (v.adicCompletionIntegers F))
  have h1 : Valued.v (r : Fv v) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 r.2
  have hr1 : Valued.v (r : Fv v) = 1 := by
    refine le_antisymm h1 (not_lt.1 fun e => x.ne_zero ?_)
    rw [← hr]; exact (res_zero_iff r).2 e
  exact ⟨r, hr1, by rw [← hr]; rfl⟩

theorem unit_gen {M : ℕ} {ϖ u : (Fv v)ˣ} (hT : TaylorWilesLocalData₂ M ϖ u) (x : (ResidueField (v.adicCompletionIntegers F))ˣ) :
    ∃ (b : ℕ) (w : (ResidueField (v.adicCompletionIntegers F))ˣ), x = residueUnit₄ (u : Fv v) ^ b * w ^ M := by
  obtain ⟨y, hy1, hxy⟩ := unit_lift x
  obtain ⟨b, y', hy', hlt⟩ := hT.gen _ hy1
  refine ⟨b, Units.mk0 _ (residueOfIntegral_ne_zero hy'), Units.ext ?_⟩
  have e1 := (residueOfIntegral_eq_iff hy1.le (by rw [map_mul, pow_le hT.unit, pow_le hy', one_mul])).2 hlt
  rw [residueOfIntegral_mul (pow_le hT.unit b).le (pow_le hy' M).le, residueOfIntegral_pow hT.unit.le, residueOfIntegral_pow hy'.le] at e1
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, residueUnit_val₂ hT.unit]
  rw [hxy, e1]

theorem unit_dvd {M : ℕ} {ϖ u : (Fv v)ˣ} (hT : TaylorWilesLocalData₂ M ϖ u) (n : ℕ) (w : (ResidueField (v.adicCompletionIntegers F))ˣ)
    (h : residueUnit₄ (u : Fv v) ^ n = w ^ M) : M ∣ n := by
  obtain ⟨y, hy1, hwy⟩ := unit_lift w
  refine dvd_of_pow hT hy1 ?_
  rw [← residueOfIntegral_eq_iff (pow_le hT.unit n).le (pow_le hy1 M).le, residueOfIntegral_pow hT.unit.le, residueOfIntegral_pow hy1.le, ← hwy,
    ← residueUnit_val₂ hT.unit]
  have := congrArg Units.val h
  simpa only [Units.val_pow_eq_pow_val] using this

end fld
end NormFunctor.ResidueUnitGenerator
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂)

noncomputable section
namespace NormFunctor.FixedSubmoduleDiagonalResidue

section gen
variable {T 𝒢 N : Type} [CommRing T] [Group 𝒢] [AddCommGroup N] [Module T N] (ρ : Representation T 𝒢 N)

theorem mem_fixedSubmodule_iff₂ {J : Subgroup 𝒢} {x : N} : x ∈ fixedVectors₂ ρ J ↔ ∀ u ∈ J, ρ u x = x := by
  simp [fixedVectors₂, Submodule.mem_iInf, sub_eq_zero]

theorem fixedSubmodule_antitone {J J' : Subgroup 𝒢} (h : J ≤ J') : fixedVectors₂ ρ J' ≤ fixedVectors₂ ρ J := fun _ hx =>
  (mem_fixedSubmodule_iff₂ ρ).2 fun u hu => (mem_fixedSubmodule_iff₂ ρ).1 hx u (h hu)

def IsDoubleCosetTransversal₃ (U V : Subgroup 𝒢) (g : 𝒢) (X : Finset 𝒢) : Prop :=
  (∀ x ∈ X, x ∈ U) ∧ ∀ u ∈ U, ∃! x, x ∈ X ∧ g⁻¹ * (x⁻¹ * u) * g ∈ V

variable {U V : Subgroup 𝒢} {g : 𝒢} {X : Finset 𝒢}

theorem term_eq {x : N} (hx : x ∈ fixedVectors₂ ρ V) (y z : U) (h : y⁻¹ * z ∈ TameTaylorWilesSystems.cap U V g) :
    ρ ((z : 𝒢) * g) x = ρ ((y : 𝒢) * g) x := by
  have hk := TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.1 h
  have e : (z : 𝒢) * g = ((y : 𝒢) * g) * (g⁻¹ * ((y⁻¹ * z : U) : 𝒢) * g) := by
    simp [mul_assoc]
  rw [e, map_mul, Module.End.mul_apply, (mem_fixedSubmodule_iff₂ ρ).1 hx _ hk]

theorem fin_of_reps (hX : IsDoubleCosetTransversal₃ U V g X) : Finite (U ⧸ TameTaylorWilesSystems.cap U V g) := by
  refine Finite.of_surjective (fun x : X => (QuotientGroup.mk (⟨x, hX.1 x x.2⟩ : U) : U ⧸ TameTaylorWilesSystems.cap U V g)) ?_
  intro c
  induction c using QuotientGroup.induction_on with | H u => ?_
  obtain ⟨x, ⟨hxX, hx⟩, -⟩ := hX.2 u u.2
  exact ⟨⟨x, hxX⟩, QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 (by simpa using hx))⟩

theorem heckeOperator_eq_sum_quotient [Fintype (U ⧸ TameTaylorWilesSystems.cap U V g)] (x : N) :
    hkG ρ U V g x = ∑ c : U ⧸ TameTaylorWilesSystems.cap U V g, ρ ((c.out : 𝒢) * g) x := by
  rw [hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply]

theorem heckeOperator_eq_sum_of_transversal (hX : IsDoubleCosetTransversal₃ U V g X) {x : N} (hx : x ∈ fixedVectors₂ ρ V) :
    hkG ρ U V g x = ∑ y ∈ X, ρ (y * g) x := by
  have := fin_of_reps hX
  haveI := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  rw [heckeOperator_eq_sum_quotient]
  symm
  refine Finset.sum_bij (fun y hy => (QuotientGroup.mk (⟨y, hX.1 y hy⟩ : U) : U ⧸ TameTaylorWilesSystems.cap U V g))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x1 h1 x2 h2 e
    have e' := TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.1 (QuotientGroup.eq.1 e)
    obtain ⟨y, -, hy⟩ := hX.2 x2 (hX.1 x2 h2)
    have a1 := hy x1 ⟨h1, by simpa [mul_assoc] using e'⟩
    have a2 := hy x2 ⟨h2, by simpa using V.one_mem⟩
    rw [a1, a2]
  · intro c _
    induction c using QuotientGroup.induction_on with | H u => ?_
    obtain ⟨y, ⟨hyX, hy⟩, -⟩ := hX.2 u u.2
    exact ⟨y, hyX, QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 (by simpa using hy))⟩
  · intro y hy
    exact (term_eq ρ hx ⟨y, hX.1 y hy⟩ (Quotient.out (QuotientGroup.mk (⟨y, hX.1 y hy⟩ : U) : U ⧸ TameTaylorWilesSystems.cap U V g))
      (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm)).symm

theorem heckeOperator_mem_fixedSubmodule [Finite (U ⧸ TameTaylorWilesSystems.cap U V g)] {x : N} (hx : x ∈ fixedVectors₂ ρ V) : hkG ρ U V g x ∈ fixedVectors₂ ρ U := by
  haveI := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  let F : U → N := fun y => ρ ((y : 𝒢) * g) x
  have hF : ∀ y z : U, (QuotientGroup.mk y : U ⧸ TameTaylorWilesSystems.cap U V g) = QuotientGroup.mk z → F z = F y :=
    fun y z e => term_eq ρ hx y z (QuotientGroup.eq.1 e)
  rw [mem_fixedSubmodule_iff₂]; intro u hu
  rw [heckeOperator_eq_sum_quotient, map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : U)) _ _ fun c => ?_
  have e1 : F ((MulAction.toPerm (⟨u, hu⟩ : U) c).out) = F (⟨u, hu⟩ * c.out) := by
    apply hF
    rw [MulAction.toPerm_apply, QuotientGroup.out_eq']
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rfl
  have e3 : ρ u (ρ ((c.out : 𝒢) * g) x) = F (⟨u, hu⟩ * c.out) := by
    simp only [F, Subgroup.coe_mul, mul_assoc, map_mul (f := ρ) u, Module.End.mul_apply]
  rw [e3, ← e1]

theorem reps_in {L : Subgroup 𝒢} (hLU : L ≤ U) (hfin : Finite (U ⧸ TameTaylorWilesSystems.cap U V g))
    (hfac : ∀ u ∈ U, ∃ x ∈ L, g⁻¹ * (x⁻¹ * u) * g ∈ V) :
    ∃ X : Finset 𝒢, IsDoubleCosetTransversal₃ U V g X ∧ ∀ x ∈ X, x ∈ L := by
  haveI := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  choose nf hnN hnI using fun c : U ⧸ TameTaylorWilesSystems.cap U V g => hfac _ c.out.2
  have hout : ∀ (c : U ⧸ TameTaylorWilesSystems.cap U V g) (u : 𝒢) (hu : u ∈ U), c = QuotientGroup.mk ⟨u, hu⟩ →
      g⁻¹ * ((c.out : 𝒢)⁻¹ * u) * g ∈ V := by
    intro c u hu hc
    have h := QuotientGroup.eq.1 ((QuotientGroup.out_eq' c).trans hc)
    have := TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.1 h
    simpa [mul_assoc] using this
  refine ⟨Finset.univ.image nf, ⟨fun x hx => ?_, fun u hu => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx; exact hLU (hnN c)
  · obtain ⟨c, hc⟩ : ∃ c : U ⧸ TameTaylorWilesSystems.cap U V g, c = QuotientGroup.mk ⟨u, hu⟩ := ⟨_, rfl⟩
    refine ⟨nf c, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
    · have e : g⁻¹ * ((nf c)⁻¹ * u) * g =
          (g⁻¹ * ((nf c)⁻¹ * c.out) * g) * (g⁻¹ * ((c.out : 𝒢)⁻¹ * u) * g) := by group
      rw [e]; exact V.mul_mem (hnI c) (hout c u hu hc)
    · rintro x ⟨hx, hxu⟩
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hx
      have : c' = c := by
        rw [hc, ← QuotientGroup.out_eq' c']
        refine QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 ?_)
        have e : g⁻¹ * ((c'.out : 𝒢)⁻¹ * u) * g =
            (g⁻¹ * ((nf c')⁻¹ * c'.out) * g)⁻¹ * (g⁻¹ * ((nf c')⁻¹ * u) * g) := by group
        have h := V.mul_mem (V.inv_mem (hnI c')) hxu
        rw [← e] at h
        simpa [mul_assoc] using h
      rw [this]
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx; exact hnN c

theorem reps_ex (hfin : Finite (U ⧸ TameTaylorWilesSystems.cap U V g)) : ∃ X : Finset 𝒢, IsDoubleCosetTransversal₃ U V g X := by
  obtain ⟨X, hX, -⟩ := reps_in (L := U) (V := V) (g := g) le_rfl hfin
    fun u hu => ⟨u, hu, by simpa using V.one_mem⟩
  exact ⟨X, hX⟩

theorem fin_iff {U V : Subgroup 𝒢} {g : 𝒢} : Finite (U ⧸ TameTaylorWilesSystems.cap U V g) ↔
    (V.map (MulAut.conj g).toMonoidHom).relIndex U ≠ 0 := by
  rw [Subgroup.relIndex, Subgroup.index_ne_zero_iff_finite]; rfl

end gen

section prod
variable {T ι : Type} [CommRing T] [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] {N : Type} [AddCommGroup N]
  [Module T N] (ρ : Representation T (∀ i, G i) N)

def locR (i : ι) : Representation T (G i) N := MonoidHom.comp ρ (MonoidHom.mulSingle G i)

theorem reps_pi {J J' : ∀ i, Subgroup (G i)} {g : ∀ i, G i} {X : ∀ i, Finset (G i)}
    (hX : ∀ i, IsDoubleCosetTransversal₃ (J i) (J' i) (g i) (X i)) :
    IsDoubleCosetTransversal₃ (Subgroup.pi Set.univ J) (Subgroup.pi Set.univ J') g (Fintype.piFinset X) := by
  refine ⟨fun x hx i _ => (hX i).1 _ (Fintype.mem_piFinset.1 hx i), fun u hu => ?_⟩
  choose y hy hy' using fun i => (hX i).2 (u i) (hu i (Set.mem_univ i))
  refine ⟨y, ⟨Fintype.mem_piFinset.2 fun i => (hy i).1, fun i _ => (hy i).2⟩, ?_⟩
  rintro z ⟨hz, hzu⟩
  funext i
  exact hy' i _ ⟨Fintype.mem_piFinset.1 hz i, hzu i (Set.mem_univ i)⟩

theorem fin_pi {J J' : ∀ i, Subgroup (G i)} {g : ∀ i, G i} (h : ∀ i, Finite (J i ⧸ TameTaylorWilesSystems.cap (J i) (J' i) (g i))) :
    Finite (Subgroup.pi Set.univ J ⧸ TameTaylorWilesSystems.cap (Subgroup.pi Set.univ J) (Subgroup.pi Set.univ J') g) := by
  choose X hX using fun i => reps_ex (h i)
  exact fin_of_reps (reps_pi hX)

theorem heckeOperator_pi_eq_sum {J J' : ∀ i, Subgroup (G i)} {g : ∀ i, G i} {X : ∀ i, Finset (G i)}
    (hX : ∀ i, IsDoubleCosetTransversal₃ (J i) (J' i) (g i) (X i)) {x : N} (hx : x ∈ fixedVectors₂ ρ (Subgroup.pi Set.univ J')) :
    hkG ρ (Subgroup.pi Set.univ J) (Subgroup.pi Set.univ J') g x = ∑ f ∈ Fintype.piFinset X, ρ (f * g) x :=
  heckeOperator_eq_sum_of_transversal ρ (reps_pi hX) hx

theorem reps_self {G₀ : Type} [Group G₀] (U : Subgroup G₀) : IsDoubleCosetTransversal₃ U U 1 ({1} : Finset G₀) := by
  refine ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact U.one_mem, fun u hu => ⟨1, ⟨by simp, by simpa using hu⟩, ?_⟩⟩
  rintro y ⟨hy, -⟩
  exact Finset.mem_singleton.1 hy

theorem heckeOperator_pi_eq_comp_update {J J' : ∀ i, Subgroup (G i)} {g : ∀ i, G i}
    (hf : ∀ i, Finite (J i ⧸ TameTaylorWilesSystems.cap (J i) (J' i) (g i))) (i₀ : ι) {x : N}
    (hx : x ∈ fixedVectors₂ ρ (Subgroup.pi Set.univ J')) :
    hkG ρ (Subgroup.pi Set.univ J) (Subgroup.pi Set.univ J') g x =
      hkG (locR ρ i₀) (J i₀) (J' i₀) (g i₀)
        (hkG ρ (Subgroup.pi Set.univ (Function.update J i₀ (J' i₀))) (Subgroup.pi Set.univ J')
          (Function.update g i₀ 1) x) := by
  choose X hX using fun i => reps_ex (hf i)
  have hX' : ∀ i, IsDoubleCosetTransversal₃ (Function.update J i₀ (J' i₀) i) (J' i) (Function.update g i₀ 1 i)
      (Function.update X i₀ {1} i) := by
    intro i
    by_cases h : i = i₀
    · subst h; simpa using reps_self (J' i)
    · simpa [Function.update_of_ne h] using hX i
  have hfin := fin_of_reps (reps_pi hX')
  have hy := heckeOperator_mem_fixedSubmodule ρ hx (U := Subgroup.pi Set.univ (Function.update J i₀ (J' i₀))) (g := Function.update g i₀ 1)
  have hy' : hkG ρ (Subgroup.pi Set.univ (Function.update J i₀ (J' i₀))) (Subgroup.pi Set.univ J')
      (Function.update g i₀ 1) x ∈ fixedVectors₂ (locR ρ i₀) (J' i₀) := by
    refine (mem_fixedSubmodule_iff₂ _).2 fun u hu => (mem_fixedSubmodule_iff₂ ρ).1 hy _ fun i _ => ?_
    by_cases h : i = i₀
    · subst h; simpa using hu
    · simpa [Pi.mulSingle_eq_of_ne h] using Subgroup.one_mem _
  rw [heckeOperator_eq_sum_of_transversal _ (hX i₀) hy', heckeOperator_pi_eq_sum ρ hX hx, heckeOperator_pi_eq_sum ρ hX' hx]
  simp only [map_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun f _ => (f i₀, Function.update f i₀ 1)) (fun p _ => Function.update p.2 i₀ p.1)
    ?_ ?_ ?_ ?_ ?_
  · intro f hf'
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.1 hf' i₀, Fintype.mem_piFinset.2 fun i => ?_⟩
    by_cases h : i = i₀
    · subst h; simp
    · simpa [Function.update_of_ne h] using Fintype.mem_piFinset.1 hf' i
  · rintro ⟨a, f⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    refine Fintype.mem_piFinset.2 fun i => ?_
    by_cases h : i = i₀
    · subst h; simpa using h1
    · simpa [Function.update_of_ne h] using Fintype.mem_piFinset.1 h2 i
  · intro f _; simp
  · rintro ⟨a, f⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    have h3 : f i₀ = 1 := by simpa using Fintype.mem_piFinset.1 h2 i₀
    refine Prod.ext (by simp) ?_
    funext i
    by_cases h : i = i₀
    · subst h; simp [h3]
    · simp [Function.update_of_ne h]
  · intro f _
    simp only [locR, MonoidHom.comp_apply, MonoidHom.mulSingle_apply]
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    funext i
    by_cases h : i = i₀
    · subst h; simp
    · simp [Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]

end prod

section kone
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}

theorem mem_iwahori_iff₂ {x : Gv v m} : x ∈ IwahoriSubgroup₃ v m ↔ (∀ i j, Valued.v (x.val i j) ≤ 1 ∧
    Valued.v ((x⁻¹).val i j) ≤ 1) ∧ ∀ i j : Fin m, j < i → Valued.v (x.val i j) < 1 :=
  TameTaylorWilesSystems.DoubleCosetRepresentatives₅.memIw TameTaylorWilesSystems.finIdx

theorem diag_one {y : Gv v m} (hy : y ∈ IwahoriSubgroup₃ v m) (j : Fin m) : Valued.v (y.val j j) = 1 :=
  TameTaylorWilesSystems.DoubleCosetRepresentatives₅.diag_unit TameTaylorWilesSystems.finIdx hy j

theorem valuation_mul_lt_one_of_le_of_lt {a b : Fv v} (ha : Valued.v a ≤ 1) (hb : Valued.v b < 1) : Valued.v (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_mul_left ha _).trans_lt (by rwa [one_mul])

theorem valuation_mul_lt_one_of_lt_of_le {a b : Fv v} (ha : Valued.v a < 1) (hb : Valued.v b ≤ 1) : Valued.v (a * b) < 1 := by
  rw [mul_comm]; exact valuation_mul_lt_one_of_le_of_lt hb ha

theorem valuation_add_lt_one₂ {a b : Fv v} (ha : Valued.v a < 1) (hb : Valued.v b < 1) : Valued.v (a + b) < 1 :=
  Valuation.map_add_lt _ ha hb

theorem diag_mul {x y : Gv v m} (hx : x ∈ IwahoriSubgroup₃ v m) (hy : y ∈ IwahoriSubgroup₃ v m) (i : Fin m) :
    Valued.v ((x * y).val i i - x.val i i * y.val i i) < 1 := by
  have hx' := mem_iwahori_iff₂.1 hx
  have hy' := mem_iwahori_iff₂.1 hy
  have e : (x * y).val i i - x.val i i * y.val i i = ∑ k ∈ Finset.univ.erase i, x.val i k * y.val k i := by
    rw [Units.val_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  rw [e]
  refine Valuation.map_sum_lt _ one_ne_zero fun k hk => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with h | h
  · exact valuation_mul_lt_one_of_lt_of_le (hx'.2 i k h) (hy'.1 k i).1
  · exact valuation_mul_lt_one_of_le_of_lt (hx'.1 i k).1 (hy'.2 k i h)

theorem diag_inv {x : Gv v m} (hx : x ∈ IwahoriSubgroup₃ v m) (i : Fin m) :
    Valued.v ((x⁻¹).val i i * x.val i i - 1) < 1 := by
  have h := diag_mul ((IwahoriSubgroup₃ v m).inv_mem hx) hx i
  rw [inv_mul_cancel] at h
  have e : (1 : Gv v m).val i i = 1 := by simp
  rw [e, ← Valuation.map_neg] at h
  simpa using h

def DiagonalEntriesArePowers (M : ℕ) (g : Gv v m) : Prop := ∀ i, ∃ y : Fv v, Valued.v y = 1 ∧ Valued.v (g.val i i - y ^ M) < 1

theorem dp_congr {g h : Gv v m} (hg : DiagonalEntriesArePowers M g) (e : ∀ i, Valued.v (h.val i i - g.val i i) < 1) : DiagonalEntriesArePowers M h := by
  intro i
  obtain ⟨y, hy, hy'⟩ := hg i
  refine ⟨y, hy, ?_⟩
  have := valuation_add_lt_one₂ (e i) hy'
  simpa using this

theorem dp_one : DiagonalEntriesArePowers M (1 : Gv v m) := fun i => ⟨1, by simp, by simp⟩

theorem dp_mul {g h : Gv v m} (hg : g ∈ IwahoriSubgroup₃ v m) (hh : h ∈ IwahoriSubgroup₃ v m) (a : DiagonalEntriesArePowers M g) (b : DiagonalEntriesArePowers M h) : DiagonalEntriesArePowers M (g * h) := by
  intro i
  obtain ⟨y, hy, hy'⟩ := a i
  obtain ⟨z, hz, hz'⟩ := b i
  refine ⟨y * z, by rw [map_mul, hy, hz, one_mul], ?_⟩
  have e : (g * h).val i i - (y * z) ^ M = ((g * h).val i i - g.val i i * h.val i i) +
      (g.val i i * (h.val i i - z ^ M) + (g.val i i - y ^ M) * z ^ M) := by rw [mul_pow]; ring
  rw [e]
  refine valuation_add_lt_one₂ (diag_mul hg hh i) (valuation_add_lt_one₂ (valuation_mul_lt_one_of_le_of_lt (diag_one hg i).le hz') (valuation_mul_lt_one_of_lt_of_le hy' ?_))
  rw [map_pow, hz, one_pow]

theorem dp_inv {g : Gv v m} (hg : g ∈ IwahoriSubgroup₃ v m) (a : DiagonalEntriesArePowers M g) : DiagonalEntriesArePowers M g⁻¹ := by
  intro i
  obtain ⟨y, hy, hy'⟩ := a i
  have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy
  refine ⟨y⁻¹, by rw [map_inv₀, hy, inv_one], ?_⟩
  have hc : y ^ M * y⁻¹ ^ M = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow]
  have e : (g⁻¹).val i i - y⁻¹ ^ M = y⁻¹ ^ M * (((g⁻¹).val i i * g.val i i - 1) -
      (g⁻¹).val i i * (g.val i i - y ^ M)) := by
    linear_combination (-(g⁻¹).val i i) * hc
  have h1 : Valued.v (y⁻¹ ^ M) ≤ 1 := by rw [map_pow, map_inv₀, hy, inv_one, one_pow]
  rw [e, sub_eq_add_neg]
  exact valuation_mul_lt_one_of_le_of_lt h1 (valuation_add_lt_one₂ (diag_inv hg i) (by
    rw [Valuation.map_neg]; exact valuation_mul_lt_one_of_le_of_lt ((mem_iwahori_iff₂.1 ((IwahoriSubgroup₃ v m).inv_mem hg)).1 i i).1 hy'))

theorem mem_iwahoriPowerSubgroup_iff {g : Gv v m} : g ∈ IwahoriPowerSubgroup v m M ↔ g ∈ IwahoriSubgroup₃ v m ∧ DiagonalEntriesArePowers M g := by
  constructor
  · intro h
    refine Subgroup.closure_induction (p := fun g _ => g ∈ IwahoriSubgroup₃ v m ∧ DiagonalEntriesArePowers M g) (fun x hx => hx)
      ⟨(IwahoriSubgroup₃ v m).one_mem, dp_one⟩ (fun x y _ _ hx hy => ⟨(IwahoriSubgroup₃ v m).mul_mem hx.1 hy.1, dp_mul hx.1 hy.1 hx.2 hy.2⟩)
      (fun x _ hx => ⟨(IwahoriSubgroup₃ v m).inv_mem hx.1, dp_inv hx.1 hx.2⟩) h.2
  · exact fun h => ⟨h.1, Subgroup.subset_closure ⟨h.1, h.2⟩⟩

theorem iwahoriPowerSubgroup_le_iwahori : IwahoriPowerSubgroup v m M ≤ IwahoriSubgroup₃ v m := inf_le_left

theorem conj_mem_iwahoriPowerSubgroup {u g : Gv v m} (hu : u ∈ IwahoriSubgroup₃ v m) (hg : g ∈ IwahoriPowerSubgroup v m M) : u * g * u⁻¹ ∈ IwahoriPowerSubgroup v m M := by
  obtain ⟨hI, hD⟩ := mem_iwahoriPowerSubgroup_iff.1 hg
  have hui := (IwahoriSubgroup₃ v m).inv_mem hu
  have hug := (IwahoriSubgroup₃ v m).mul_mem hu hI
  refine mem_iwahoriPowerSubgroup_iff.2 ⟨(IwahoriSubgroup₃ v m).mul_mem hug hui, dp_congr hD fun i => ?_⟩
  have e : (u * g * u⁻¹).val i i - g.val i i = ((u * g * u⁻¹).val i i - (u * g).val i i * (u⁻¹).val i i) +
      (((u * g).val i i - u.val i i * g.val i i) * (u⁻¹).val i i +
        g.val i i * ((u⁻¹).val i i * u.val i i - 1)) := by ring
  rw [e]
  exact valuation_add_lt_one₂ (diag_mul hug hui i) (valuation_add_lt_one₂ (valuation_mul_lt_one_of_lt_of_le (diag_mul hu hI i) ((mem_iwahori_iff₂.1 hui).1 i i).1)
    (valuation_mul_lt_one_of_le_of_lt (diag_one hI i).le (diag_inv hu i)))

theorem mem_iwahoriPowerSubgroup_of_sub_one {g : Gv v m} (h : ∀ i j, Valued.v ((g.val - 1) i j) < 1) : g ∈ IwahoriPowerSubgroup v m M := by
  have hI : g ∈ IwahoriSubgroup₃ v m := by
    show g ∈ TameTaylorWilesSystems.Par v _
    rw [TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq]; exact TameTaylorWilesSystems.ParahoricHeckeTheory.near_one h
  refine mem_iwahoriPowerSubgroup_iff.2 ⟨hI, fun i => ⟨1, by simp, ?_⟩⟩
  simpa using h i i

theorem iwahori_le_maximalCompact₂ : IwahoriSubgroup₃ v m ≤ Kx v m := fun x hx => by
  rw [(TameTaylorWilesSystems.finIdx F v m (fun _ => 0) (fun _ => 0) 1).2.1 x]
  exact ⟨(mem_iwahori_iff₂.1 hx).1, fun i j h => absurd h (lt_irrefl _)⟩

theorem res_fin : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
  Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)

theorem res_eq {a b : v.adicCompletionIntegers F} (h : IsLocalRing.residue _ b = IsLocalRing.residue _ a) :
    Valued.v ((a : Fv v) - b) < 1 := by
  have h2 : a - b ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) :=
    (IsLocalRing.residue_eq_zero_iff _).1 (by rw [map_sub, h, sub_self])
  have h3 := (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (Fv v) _)) (a := a - b)).1 h2
  simpa using h3

theorem inv_mul_mem_iwahoriPowerSubgroup {x y : Gv v m} (hx : x ∈ IwahoriSubgroup₃ v m) (hy : y ∈ IwahoriSubgroup₃ v m)
    (h : ∀ i, Valued.v (y.val i i - x.val i i) < 1) : x⁻¹ * y ∈ IwahoriPowerSubgroup v m M := by
  have hxi := (IwahoriSubgroup₃ v m).inv_mem hx
  refine mem_iwahoriPowerSubgroup_iff.2 ⟨(IwahoriSubgroup₃ v m).mul_mem hxi hy, fun i => ⟨1, by simp, ?_⟩⟩
  have e2 : (x⁻¹ * y).val i i - 1 ^ M = ((x⁻¹ * y).val i i - (x⁻¹).val i i * y.val i i) +
      ((x⁻¹).val i i * (y.val i i - x.val i i) + ((x⁻¹).val i i * x.val i i - 1)) := by
    rw [one_pow]; ring
  rw [e2]
  exact valuation_add_lt_one₂ (diag_mul hxi hy i) (valuation_add_lt_one₂ (valuation_mul_lt_one_of_le_of_lt ((mem_iwahori_iff₂.1 hxi).1 i i).1 (h i)) (diag_inv hx i))

def diagonalResidue (x : IwahoriSubgroup₃ v m) (i : Fin m) : IsLocalRing.ResidueField (v.adicCompletionIntegers F) :=
  IsLocalRing.residue _ ⟨(x : Gv v m).val i i, ((mem_iwahori_iff₂.1 x.2).1 i i).1⟩

theorem diagonalResidue_eq {x y : IwahoriSubgroup₃ v m} {i : Fin m} (h : diagonalResidue x i = diagonalResidue y i) :
    Valued.v ((y : Gv v m).val i i - (x : Gv v m).val i i) < 1 :=
  res_eq (a := ⟨(y : Gv v m).val i i, ((mem_iwahori_iff₂.1 y.2).1 i i).1⟩)
    (b := ⟨(x : Gv v m).val i i, ((mem_iwahori_iff₂.1 x.2).1 i i).1⟩) h

theorem relIndex_iwahoriPowerSubgroup_ne_zero : (IwahoriPowerSubgroup v m M).relIndex (IwahoriSubgroup₃ v m) ≠ 0 := by
  have := res_fin (v := v)
  have h : Finite (IwahoriSubgroup₃ v m ⧸ (IwahoriPowerSubgroup v m M).subgroupOf (IwahoriSubgroup₃ v m)) :=
    TameTaylorWilesSystems.ParahoricHeckeTheory.finite_quot _ (diagonalResidue (v := v) (m := m)) fun x y e => Subgroup.mem_subgroupOf.2
      (inv_mul_mem_iwahoriPowerSubgroup x.2 y.2 fun i => diagonalResidue_eq (congrFun e i))
  exact Subgroup.index_ne_zero_iff_finite.2 h

theorem loc_fin {J J' : Subgroup (Gv v m)} (hJ : J ≤ Kx v m) (hJ' : IwahoriPowerSubgroup v m M ≤ J') (g : Gv v m) :
    Finite (J ⧸ TameTaylorWilesSystems.cap J J' g) := by
  rw [fin_iff]
  have h1 := fin_iff.1 (TameTaylorWilesSystems.finIdx F v m (fun _ => 0) (fun i => i.val) g).1
  have h2 : ((IwahoriPowerSubgroup v m M).map (MulAut.conj g).toMonoidHom).relIndex
      ((IwahoriSubgroup₃ v m).map (MulAut.conj g).toMonoidHom) ≠ 0 := by
    rw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective]
    exact relIndex_iwahoriPowerSubgroup_ne_zero
  have h3 := Subgroup.relIndex_ne_zero_trans h2 h1
  intro h4
  refine h3 (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.map_mono hJ') ?_)
  exact Subgroup.relIndex_eq_zero_of_le_right hJ h4

end kone
end NormFunctor.FixedSubmoduleDiagonalResidue

end
end
section

open scoped Classical NumberField
open IsDedekindDomain IsLocalRing
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃)

noncomputable section
namespace NormFunctor.IwahoriCosetClasses
open NormFunctor.ResidueUnitGenerator

section fld
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}

def discreteLogModPowers (M : ℕ) (u : Fv v) (t : (ResidueField (v.adicCompletionIntegers F))ˣ) : ZMod M :=
  if h : ∃ (b : ℕ) (w : (ResidueField (v.adicCompletionIntegers F))ˣ), t = residueUnit₄ u ^ b * w ^ M then
    ((Classical.choose h : ℕ) : ZMod M) else 0

variable {M : ℕ} {ϖ u : (Fv v)ˣ}

theorem pos_of (hT : TaylorWilesLocalData₂ M ϖ u) : 0 < M := by
  rcases Nat.eq_zero_or_pos M with e | e
  · have := hT.dvd; rw [e, zero_dvd_iff] at this
    exact absurd (by have := absNorm_ne_zero (v := v); omega) (absNorm_ne_one (v := v))
  · exact e

theorem discreteLogModPowers_eq (hT : TaylorWilesLocalData₂ M ϖ u) {t : (ResidueField (v.adicCompletionIntegers F))ˣ} {b : ℕ}
    {w : (ResidueField (v.adicCompletionIntegers F))ˣ} (h : t = residueUnit₄ (u : Fv v) ^ b * w ^ M) :
    discreteLogModPowers M (u : Fv v) t = b := by
  have hex : ∃ (b : ℕ) (w : (ResidueField (v.adicCompletionIntegers F))ˣ), t = residueUnit₄ (u : Fv v) ^ b * w ^ M :=
    ⟨b, w, h⟩
  rw [discreteLogModPowers, dif_pos hex]
  obtain ⟨w', hw'⟩ := Classical.choose_spec hex
  set a := Classical.choose hex
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by have := pos_of hT; omega⟩
  set R := residueUnit₄ (u : Fv v)
  have e1 : R ^ a = R ^ b * w ^ (M' + 1) * (w' ^ (M' + 1))⁻¹ :=
    eq_mul_inv_of_mul_eq (hw'.symm.trans h)
  have e2 : R ^ (a + b * M') = (R ^ b * w * w'⁻¹) ^ (M' + 1) := by
    rw [pow_add, pow_mul, e1, mul_pow, mul_pow, inv_pow, pow_succ (R ^ b)]
    simp only [mul_comm, mul_assoc, mul_left_comm]
  have hd := unit_dvd hT _ _ e2
  have : ((a + b * M' : ℕ) : ZMod (M' + 1)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hM : ((M' : ℕ) : ZMod (M' + 1)) = -1 := by
    rw [eq_neg_iff_add_eq_zero]; exact_mod_cast ZMod.natCast_self (M' + 1)
  push_cast at this
  rw [hM] at this
  linear_combination this

theorem discreteLogModPowers_mul (hT : TaylorWilesLocalData₂ M ϖ u) (t t' : (ResidueField (v.adicCompletionIntegers F))ˣ) :
    discreteLogModPowers M (u : Fv v) (t * t') = discreteLogModPowers M (u : Fv v) t + discreteLogModPowers M (u : Fv v) t' := by
  obtain ⟨b, w, hb⟩ := unit_gen hT t
  obtain ⟨b', w', hb'⟩ := unit_gen hT t'
  rw [discreteLogModPowers_eq hT hb, discreteLogModPowers_eq hT hb', discreteLogModPowers_eq hT (b := b + b') (w := w * w') (by
    rw [hb, hb', pow_add, mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm])]
  push_cast; rfl

theorem discreteLogModPowers_eq_zero_iff (hT : TaylorWilesLocalData₂ M ϖ u) (t : (ResidueField (v.adicCompletionIntegers F))ˣ) :
    discreteLogModPowers M (u : Fv v) t = 0 ↔ ∃ w, t = w ^ M := by
  constructor
  · intro h
    obtain ⟨b, w, hb⟩ := unit_gen hT t
    rw [discreteLogModPowers_eq hT hb, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨c, rfl⟩ := h
    exact ⟨residueUnit₄ (u : Fv v) ^ c * w, by rw [hb, mul_pow, ← pow_mul, mul_comm c M]⟩
  · rintro ⟨w, rfl⟩
    rw [discreteLogModPowers_eq hT (b := 0) (w := w) (by simp)]; simp

theorem clsK_one (hT : TaylorWilesLocalData₂ M ϖ u) : discreteLogModPowers M (u : Fv v) 1 = 0 :=
  (discreteLogModPowers_eq_zero_iff hT 1).2 ⟨1, by simp⟩

theorem clsK_gen (hT : TaylorWilesLocalData₂ M ϖ u) : discreteLogModPowers M (u : Fv v) (residueUnit₄ (u : Fv v)) = 1 := by
  rw [discreteLogModPowers_eq hT (b := 1) (w := 1) (by simp)]; simp


theorem residueUnit_mul {x y : Fv v} (hx : Valued.v x = 1) (hy : Valued.v y = 1) :
    residueUnit₄ (x * y) = residueUnit₄ x * residueUnit₄ y := by
  have hxy : Valued.v (x * y) = 1 := by rw [map_mul, hx, hy, one_mul]
  refine Units.ext ?_
  rw [Units.val_mul, residueUnit_val₂ hx, residueUnit_val₂ hy, residueUnit_val₂ hxy, residueOfIntegral_mul hx.le hy.le]

theorem residueUnit_eq_of_valuation_sub_lt_one {x y : Fv v} (hx : Valued.v x = 1) (hy : Valued.v y = 1) (h : Valued.v (x - y) < 1) :
    residueUnit₄ x = residueUnit₄ y :=
  Units.ext (by rw [residueUnit_val₂ hx, residueUnit_val₂ hy]; exact (residueOfIntegral_eq_iff _ _).2 h)

theorem residueUnit_one : residueUnit₄ (1 : Fv v) = 1 :=
  Units.ext (by rw [residueUnit_val₂ (by simp)]; rfl)

section mat
variable {m : ℕ}

def diagonalExponents₂ (M : ℕ) (u : Fv v) (g : Gv v m) : Fin m → ZMod M := fun i => discreteLogModPowers M u (residueUnit₄ (g.val i i))

theorem diagonalExponents_mul (hT : TaylorWilesLocalData₂ M ϖ u) {g h : Gv v m} (hg : g ∈ IwahoriSubgroup₃ v m) (hh : h ∈ IwahoriSubgroup₃ v m) :
    diagonalExponents₂ M (u : Fv v) (g * h) = diagonalExponents₂ M (u : Fv v) g + diagonalExponents₂ M (u : Fv v) h := by
  funext i
  have hgh := (IwahoriSubgroup₃ v m).mul_mem hg hh
  have e1 : Valued.v (g.val i i * h.val i i) = 1 := by
    rw [map_mul, FixedSubmoduleDiagonalResidue.diag_one hg, FixedSubmoduleDiagonalResidue.diag_one hh, one_mul]
  rw [Pi.add_apply, diagonalExponents₂, diagonalExponents₂, diagonalExponents₂, residueUnit_eq_of_valuation_sub_lt_one (FixedSubmoduleDiagonalResidue.diag_one hgh i) e1 (FixedSubmoduleDiagonalResidue.diag_mul hg hh i),
    residueUnit_mul (FixedSubmoduleDiagonalResidue.diag_one hg i) (FixedSubmoduleDiagonalResidue.diag_one hh i), discreteLogModPowers_mul hT]

theorem mem_iwahoriPowerSubgroup_iff_diagonalExponents_eq_zero (hT : TaylorWilesLocalData₂ M ϖ u) {g : Gv v m} (hg : g ∈ IwahoriSubgroup₃ v m) :
    g ∈ IwahoriPowerSubgroup v m M ↔ diagonalExponents₂ M (u : Fv v) g = 0 := by
  rw [FixedSubmoduleDiagonalResidue.mem_iwahoriPowerSubgroup_iff, and_iff_right hg, FixedSubmoduleDiagonalResidue.DiagonalEntriesArePowers]
  refine ⟨fun h => funext fun i => ?_, fun h i => ?_⟩
  · obtain ⟨y, hy, hlt⟩ := h i
    rw [Pi.zero_apply, diagonalExponents₂, discreteLogModPowers_eq_zero_iff hT]
    refine ⟨residueUnit₄ y, ?_⟩
    rw [residueUnit_eq_of_valuation_sub_lt_one (FixedSubmoduleDiagonalResidue.diag_one hg i) (pow_le hy M) hlt]
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, residueUnit_val₂ hy, residueUnit_val₂ (pow_le hy M), residueOfIntegral_pow hy.le]
  · have := congrFun h i
    rw [Pi.zero_apply, diagonalExponents₂, discreteLogModPowers_eq_zero_iff hT] at this
    obtain ⟨w, hw⟩ := this
    obtain ⟨y, hy, hwy⟩ := unit_lift w
    refine ⟨y, hy, (residueOfIntegral_eq_iff (FixedSubmoduleDiagonalResidue.diag_one hg i).le (pow_le hy M).le).1 ?_⟩
    have := congrArg Units.val hw
    rw [residueUnit_val₂ (FixedSubmoduleDiagonalResidue.diag_one hg i), Units.val_pow_eq_pow_val, hwy] at this
    rw [this, residueOfIntegral_pow hy.le]

theorem diagonalExponents_one (hT : TaylorWilesLocalData₂ M ϖ u) : diagonalExponents₂ M (u : Fv v) (1 : Gv v m) = 0 := by
  funext i
  rw [diagonalExponents₂, Pi.zero_apply]
  have : (1 : Gv v m).val i i = 1 := by simp
  rw [this, residueUnit_one, clsK_one hT]

theorem diagonalUnitAt_apply_diag (l i : Fin m) : (diagonalUnitAt u l).val i i = if i = l then (u : Fv v) else 1 := by
  simp [diagonalUnitAt, TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, Matrix.diagonal_apply_eq]
  split_ifs <;> simp

theorem diagonalExponents_diagonalUnitAt (hT : TaylorWilesLocalData₂ M ϖ u) (l : Fin m) : diagonalExponents₂ M (u : Fv v) (diagonalUnitAt u l) = Pi.single l 1 := by
  funext i
  rw [diagonalExponents₂, diagonalUnitAt_apply_diag]
  by_cases e : i = l
  · subst e; rw [if_pos rfl, Pi.single_eq_same, clsK_gen hT]
  · rw [if_neg e, Pi.single_eq_of_ne e, residueUnit_one, clsK_one hT]

end mat
end fld

section glob
variable {F : Type} [Field F] [NumberField F] {q m M : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {ϖ u : ∀ i, (Fv (w i))ˣ}

def diagonalExponentsPi (M : ℕ) (u : ∀ i, (Fv (w i))ˣ) (g : GQ w m) : Fin q × Fin m → ZMod M :=
  fun z => diagonalExponents₂ M (u z.1 : Fv (w z.1)) (g z.1) z.2

theorem diagonalExponentsPi_mul (hT : ∀ i, TaylorWilesLocalData₂ M (ϖ i) (u i)) {g h : GQ w m} (hg : g ∈ IwQ w m) (hh : h ∈ IwQ w m) :
    diagonalExponentsPi M u (g * h) = diagonalExponentsPi M u g + diagonalExponentsPi M u h := by
  funext z
  exact congrFun (diagonalExponents_mul (hT z.1) (hg z.1 (Set.mem_univ _)) (hh z.1 (Set.mem_univ _))) z.2

theorem iwahoriPowerSubgroupPi_iff (hT : ∀ i, TaylorWilesLocalData₂ M (ϖ i) (u i)) {g : GQ w m} (hg : g ∈ IwQ w m) :
    g ∈ IwahoriPowerSubgroupPi w m M ↔ diagonalExponentsPi M u g = 0 := by
  rw [Subgroup.mem_pi]
  refine ⟨fun h => funext fun z => ?_, fun h i _ => ?_⟩
  · exact congrFun ((mem_iwahoriPowerSubgroup_iff_diagonalExponents_eq_zero (hT z.1) (hg z.1 (Set.mem_univ _))).1 (h z.1 (Set.mem_univ _))) z.2
  · refine (mem_iwahoriPowerSubgroup_iff_diagonalExponents_eq_zero (hT i) (hg i (Set.mem_univ _))).2 (funext fun l => ?_)
    exact congrFun h (i, l)

theorem diagonalExponentsPi_diamondElementPi (hT : ∀ i, TaylorWilesLocalData₂ M (ϖ i) (u i)) (z : Fin q × Fin m) : diagonalExponentsPi M u (diamondElementPi u z) = Pi.single z 1 := by
  funext y
  simp only [diagonalExponentsPi, diamondElementPi]
  by_cases e : y.1 = z.1
  · obtain ⟨y1, y2⟩ := y
    obtain ⟨z1, z2⟩ := z
    simp only at e
    subst e
    rw [Pi.mulSingle_eq_same, diagonalExponents_diagonalUnitAt (hT y1)]
    by_cases e2 : y2 = z2
    · subst e2; simp
    · rw [Pi.single_eq_of_ne e2, Pi.single_eq_of_ne (fun h => e2 (Prod.ext_iff.1 h).2)]
  · rw [Pi.mulSingle_eq_of_ne e, diagonalExponents_one (hT y.1), Pi.single_eq_of_ne (fun h => e (by rw [h])),
      Pi.zero_apply]

end glob
end NormFunctor.IwahoriCosetClasses
end
end
section

open scoped Classical

noncomputable section
namespace NormFunctor.CoinducedFixedVectors
open NormFunctor.FixedSubmoduleDiagonalResidue

variable {T 𝒢 N : Type} [CommRing T] [Group 𝒢] [AddCommGroup N] [Module T N] (ρ : Representation T 𝒢 N)
  {A : Type} [CommRing A] (a : A →+* T) {K : Subgroup 𝒢} {κ : Type} (e : N ≃+ (K → κ → A))

structure CoHyp : Prop where
  smul : ∀ x v, e (a x • v) = x • e v
  actK : ∀ (k : K) v y, e (ρ k v) y = e v (y * k)

variable {ρ a e} (he : CoHyp ρ a e)
include he

theorem fix_iff {J : Subgroup 𝒢} (hJ : J ≤ K) {x : N} :
    x ∈ fixedVectors₂ ρ J ↔ ∀ (y j : K), (j : 𝒢) ∈ J → e x (y * j) = e x y := by
  rw [mem_fixedSubmodule_iff₂]
  constructor
  · intro h y j hj
    rw [← he.actK, h _ hj]
  · intro h g hg
    refine e.injective (funext fun y => ?_)
    have := he.actK ⟨g, hJ hg⟩ x y
    rw [this, h y ⟨g, hJ hg⟩ hg]

theorem mem_fixedVectors_iff_const {x : N} : x ∈ fixedVectors₂ ρ K ↔ ∀ y, e x y = e x 1 := by
  rw [fix_iff he le_rfl]
  refine ⟨fun h y => by simpa using h 1 y y.2, fun h y j _ => by rw [h, h y]⟩

theorem fix_of {J : Subgroup 𝒢} (hJ : J ≤ K) (f : K → κ → A) (hf : ∀ (y j : K), (j : 𝒢) ∈ J → f (y * j) = f y) :
    e.symm f ∈ fixedVectors₂ ρ J :=
  (fix_iff he hJ).2 fun y j hj => by rw [e.apply_symm_apply, hf y j hj]

theorem smul_iff [Finite A] {J : Subgroup 𝒢} (hJ : J ≤ K) (𝔠 : Ideal A) {x : N} (hx : x ∈ fixedVectors₂ ρ J) :
    x ∈ 𝔠.map a • fixedVectors₂ ρ J ↔ ∀ y k, e x y k ∈ 𝔠 := by
  constructor
  · intro h
    let P : Submodule T N :=
      { carrier := {x | ∀ t : T, ∀ y k, e (t • x) y k ∈ 𝔠}
        add_mem' := fun {x x'} hx hx' t y k => by
          rw [smul_add, map_add]; exact 𝔠.add_mem (hx t y k) (hx' t y k)
        zero_mem' := fun t y k => by simp
        smul_mem' := fun s x hx t y k => by rw [smul_smul]; exact hx _ y k }
    have hle : 𝔠.map a • fixedVectors₂ ρ J ≤ P := by
      rw [Submodule.smul_le]
      intro r hr n hn
      induction hr using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨c, hc, rfl⟩ := hr
        intro t y k
        rw [smul_comm, he.smul]
        exact 𝔠.mul_mem_right _ hc
      | zero => intro t y k; simp
      | add r r' _ _ h1 h2 =>
        intro t y k; rw [add_smul, smul_add, map_add]; exact 𝔠.add_mem (h1 t y k) (h2 t y k)
      | smul s r _ h1 =>
        intro t y k; rw [smul_eq_mul, mul_smul, smul_smul]; exact h1 _ y k
    intro y k
    simpa using hle h 1 y k
  · intro h
    have := Fintype.ofFinite 𝔠
    let xc : 𝔠 → N := fun c => e.symm fun y k => if e x y k = c then 1 else 0
    have hxc : ∀ c, xc c ∈ fixedVectors₂ ρ J := fun c => fix_of he hJ _ fun y j hj => by
      funext k; rw [(fix_iff he hJ).1 hx y j hj]
    have hsum : x = ∑ c : 𝔠, a c • xc c := by
      refine e.injective (funext fun y => funext fun k => ?_)
      rw [map_sum, Finset.sum_apply, Finset.sum_apply]
      simp only [he.smul, xc, e.apply_symm_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single ⟨e x y k, h y k⟩]
      · simp
      · intro c _ hc; rw [if_neg]; intro e'; exact hc (Subtype.ext e'.symm)
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hsum]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem_smul (Ideal.mem_map_of_mem a c.2) (hxc c)

theorem fixedVectors_isProductOfCopies : IsProductOfCopies a (fixedVectors₂ ρ K) := by
  let E : fixedVectors₂ ρ K ≃+ (κ → A) :=
    { toFun := fun x => e x 1
      invFun := fun f => ⟨e.symm (fun _ => f), fix_of he le_rfl _ (fun _ _ _ => rfl)⟩
      left_inv := fun x => Subtype.ext (e.injective (by
        rw [e.apply_symm_apply]; funext y; exact ((mem_fixedVectors_iff_const he).1 x.2 y).symm))
      right_inv := fun f => by simp
      map_add' := fun x y => by simp }
  exact ⟨κ, E, fun c x => by simp [E, he.smul]⟩

theorem heckeOperator_apply_functionModel {U V : Subgroup 𝒢} (hU : U ≤ K) {g : 𝒢} (hg : g ∈ K) [Fintype (U ⧸ TameTaylorWilesSystems.cap U V g)] (x : N) (y : K) :
    e (hkG ρ U V g x) y = ∑ c : U ⧸ TameTaylorWilesSystems.cap U V g, e x (y * ⟨(c.out : 𝒢) * g, K.mul_mem (hU c.out.2) hg⟩) := by
  rw [heckeOperator_eq_sum_quotient, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := he.actK ⟨(c.out : 𝒢) * g, K.mul_mem (hU c.out.2) hg⟩ x y
  exact this

end NormFunctor.CoinducedFixedVectors
end
end
section

open scoped Classical

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
noncomputable section
namespace NormFunctor.CharacterTraceInvariance
open NormFunctor.FixedSubmoduleDiagonalResidue NormFunctor.CoinducedFixedVectors

variable {𝒢 : Type} [Group 𝒢] {Δ : Type} [AddCommGroup Δ]

structure IsSurjectiveHomWithKernel (I K1 : Subgroup 𝒢) (χ : 𝒢 → Δ) : Prop where
  subI : K1 ≤ I
  addH : ∀ g ∈ I, ∀ h ∈ I, χ (g * h) = χ g + χ h
  kerH : ∀ g ∈ I, g ∈ K1 ↔ χ g = 0
  surjI : ∀ δ, ∃ g ∈ I, χ g = δ

section grp
variable {I K1 : Subgroup 𝒢} {χ : 𝒢 → Δ} (hχ : IsSurjectiveHomWithKernel I K1 χ)
include hχ

theorem chi_one : χ 1 = 0 := by
  have := hχ.addH 1 I.one_mem 1 I.one_mem
  rw [mul_one] at this
  exact left_eq_add.1 this

theorem chi_inv {g : 𝒢} (hg : g ∈ I) : χ g⁻¹ = -χ g := by
  have := hχ.addH g hg g⁻¹ (I.inv_mem hg)
  rw [mul_inv_cancel, chi_one hχ] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem conj_mem {h j : 𝒢} (hh : h ∈ I) (hj : j ∈ K1) : h⁻¹ * j * h ∈ K1 := by
  have hjI := hχ.subI hj
  have m1 : h⁻¹ * j ∈ I := I.mul_mem (I.inv_mem hh) hjI
  rw [hχ.kerH _ (I.mul_mem m1 hh), hχ.addH _ m1 _ hh, hχ.addH _ (I.inv_mem hh) _ hjI, chi_inv hχ hh,
    (hχ.kerH _ hjI).1 hj]
  abel

def quotientHomSection (δ : Δ) : 𝒢 := Classical.choose (hχ.surjI δ)
theorem sec_mem (δ : Δ) : quotientHomSection hχ δ ∈ I := (Classical.choose_spec (hχ.surjI δ)).1
theorem sec_chi (δ : Δ) : χ (quotientHomSection hχ δ) = δ := (Classical.choose_spec (hχ.surjI δ)).2

theorem inj_quot : Function.Injective fun c : I ⧸ TameTaylorWilesSystems.cap I K1 1 => χ (c.out : 𝒢) := by
  intro c c' h
  rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']
  refine QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 ?_)
  simp only [inv_one, one_mul, mul_one, Subgroup.coe_mul, InvMemClass.coe_inv]
  rw [hχ.kerH _ (I.mul_mem (I.inv_mem c.out.2) c'.out.2), hχ.addH _ (I.inv_mem c.out.2) _ c'.out.2,
    chi_inv hχ c.out.2]
  simp only at h
  rw [h]; abel

theorem surj_quot : Function.Surjective fun c : I ⧸ TameTaylorWilesSystems.cap I K1 1 => χ (c.out : 𝒢) := by
  intro δ
  refine ⟨QuotientGroup.mk ⟨quotientHomSection hχ δ, sec_mem hχ δ⟩, ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap I K1 1) (⟨quotientHomSection hχ δ, sec_mem hχ δ⟩ : I)
  simp only
  rw [hh]
  have hk := TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.1 h.2
  simp only [inv_one, one_mul, mul_one] at hk
  rw [Subgroup.coe_mul, hχ.addH _ (sec_mem hχ δ) _ (hχ.subI hk), sec_chi hχ, (hχ.kerH _ (hχ.subI hk)).1 hk, add_zero]

theorem fin_quot [Finite Δ] : Finite (I ⧸ TameTaylorWilesSystems.cap I K1 1) := Finite.of_injective _ (inj_quot hχ)

theorem sum_quot [Fintype Δ] [Fintype (I ⧸ TameTaylorWilesSystems.cap I K1 1)] {B : Type} [AddCommMonoid B] (f : Δ → B) :
    ∑ c : I ⧸ TameTaylorWilesSystems.cap I K1 1, f (χ (c.out : 𝒢)) = ∑ δ, f δ :=
  Function.Bijective.sum_comp ⟨inj_quot hχ, surj_quot hχ⟩ f

end grp

section mod
variable {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] {ρ : Representation T 𝒢 N}
  {A : Type} [CommRing A] {a : A →+* T} {K : Subgroup 𝒢} {κ : Type} {e : N ≃+ (K → κ → A)}
  (he : CoHyp ρ a e) {I K1 : Subgroup 𝒢} (hIK : I ≤ K) {χ : 𝒢 → Δ} (hχ : IsSurjectiveHomWithKernel I K1 χ)

def repK (I : Subgroup 𝒢) (y : K) : K := (QuotientGroup.mk y : K ⧸ I.subgroupOf K).out

theorem cosetRep_inv_mul_mem (y : K) : (repK I y : 𝒢)⁻¹ * y ∈ I := by
  have := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk y : K ⧸ I.subgroupOf K))
  rw [Subgroup.mem_subgroupOf] at this
  simpa [repK] using this

def cosetPosition (I : Subgroup 𝒢) (χ : 𝒢 → Δ) (y : K) : Δ := χ ((repK I y : 𝒢)⁻¹ * y)

include hIK hχ

def quotientHomSectionIn (δ : Δ) : K := ⟨quotientHomSection hχ δ, hIK (sec_mem hχ δ)⟩

theorem cosetRep_mul_of_mem (y j : K) (hj : (j : 𝒢) ∈ I) : repK I (y * j) = repK I y := by
  rw [repK, repK, QuotientGroup.mk_mul_of_mem _ ((Subgroup.mem_subgroupOf).2 hj)]

theorem cosetPosition_mul (y j : K) (hj : (j : 𝒢) ∈ I) : cosetPosition I χ (y * j) = cosetPosition I χ y + χ j := by
  rw [cosetPosition, cosetPosition, cosetRep_mul_of_mem hIK hχ y j hj, Subgroup.coe_mul, ← mul_assoc, hχ.addH _ (cosetRep_inv_mul_mem y) _ hj]

theorem cosetRep_out_mul_section (c : K ⧸ I.subgroupOf K) (δ : Δ) : repK I (c.out * quotientHomSectionIn hIK hχ δ) = c.out := by
  rw [cosetRep_mul_of_mem hIK hχ _ _ (sec_mem hχ δ), repK, QuotientGroup.out_eq']

theorem cosetPosition_out_mul_section (c : K ⧸ I.subgroupOf K) (δ : Δ) : cosetPosition I χ (c.out * quotientHomSectionIn hIK hχ δ) = δ := by
  rw [cosetPosition, cosetRep_out_mul_section hIK hχ]
  simp [quotientHomSectionIn, sec_chi hχ]

theorem mk_sec (c : K ⧸ I.subgroupOf K) (δ : Δ) :
    (QuotientGroup.mk (c.out * quotientHomSectionIn hIK hχ δ) : K ⧸ I.subgroupOf K) = c := by
  rw [QuotientGroup.mk_mul_of_mem _ ((Subgroup.mem_subgroupOf).2 (sec_mem hχ δ)), QuotientGroup.out_eq']

include he

theorem same {x : N} (hx : x ∈ fixedVectors₂ ρ K1) (y y' : K) (h1 : (y⁻¹ * y' : 𝒢) ∈ I) (h2 : χ (y⁻¹ * y' : 𝒢) = 0) :
    e x y' = e x y := by
  have e1 : y' = y * (y⁻¹ * y') := by group
  rw [e1]
  exact (fix_iff he (hχ.subI.trans hIK)).1 hx y _ ((hχ.kerH _ h1).2 (by simpa using h2))

theorem point {x : N} (hx : x ∈ fixedVectors₂ ρ K1) (y : K) :
    e x y = e x ((QuotientGroup.mk y : K ⧸ I.subgroupOf K).out * quotientHomSectionIn hIK hχ (cosetPosition I χ y)) := by
  refine same he hIK hχ hx _ _ ?_ ?_
  · simp only [quotientHomSectionIn, mul_inv_rev, Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc]
    exact I.mul_mem (I.inv_mem (sec_mem hχ _)) (cosetRep_inv_mul_mem y)
  · simp only [quotientHomSectionIn, mul_inv_rev, Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc]
    change χ ((quotientHomSection hχ (cosetPosition I χ y))⁻¹ * ((repK I y : 𝒢)⁻¹ * y)) = 0
    rw [hχ.addH _ (I.inv_mem (sec_mem hχ _)) _ (cosetRep_inv_mul_mem y), chi_inv hχ (sec_mem hχ _), sec_chi hχ]
    change -cosetPosition I χ y + cosetPosition I χ y = 0
    abel

theorem tr_val [Fintype Δ] [Fintype (I ⧸ TameTaylorWilesSystems.cap I K1 1)] {x : N} (hx : x ∈ fixedVectors₂ ρ K1) (y : K) :
    e (hkG ρ I K1 1 x) y = ∑ δ, e x ((QuotientGroup.mk y : K ⧸ I.subgroupOf K).out * quotientHomSectionIn hIK hχ δ) := by
  rw [heckeOperator_apply_functionModel he hIK K.one_mem]
  have e1 : ∀ c : I ⧸ TameTaylorWilesSystems.cap I K1 1, e x (y * ⟨(c.out : 𝒢) * 1, K.mul_mem (hIK c.out.2) K.one_mem⟩) =
      (fun δ => e x ((QuotientGroup.mk y : K ⧸ I.subgroupOf K).out * quotientHomSectionIn hIK hχ (cosetPosition I χ y + δ)))
        (χ (c.out : 𝒢)) := by
    intro c
    have hc : ((⟨(c.out : 𝒢) * 1, K.mul_mem (hIK c.out.2) K.one_mem⟩ : K) : 𝒢) ∈ I := by
      simpa using c.out.2
    rw [point he hIK hχ hx, cosetPosition_mul hIK hχ _ _ hc, QuotientGroup.mk_mul_of_mem _ ((Subgroup.mem_subgroupOf).2 hc)]
    simp
  rw [Finset.sum_congr rfl fun c _ => e1 c]
  refine (sum_quot hχ (fun δ => e x ((QuotientGroup.mk y : K ⧸ I.subgroupOf K).out *
    quotientHomSectionIn hIK hχ (cosetPosition I χ y + δ)))).trans ?_
  exact Fintype.sum_equiv (Equiv.addLeft (cosetPosition I χ y)) _ _ fun δ => rfl

theorem fix_conj {h : 𝒢} (hh : h ∈ I) {w : N} (hw : w ∈ fixedVectors₂ ρ K1) : ρ h w ∈ fixedVectors₂ ρ K1 := by
  rw [fix_iff he (hχ.subI.trans hIK)]
  intro y j hj
  have a1 := he.actK ⟨h, hIK hh⟩ w (y * j)
  have a2 := he.actK ⟨h, hIK hh⟩ w y
  simp only at a1 a2
  rw [a1, a2]
  have e1 : y * j * ⟨h, hIK hh⟩ = y * ⟨h, hIK hh⟩ * (⟨h, hIK hh⟩⁻¹ * j * ⟨h, hIK hh⟩) := by group
  rw [e1]
  exact (fix_iff he (hχ.subI.trans hIK)).1 hw _ _ (by simpa using conj_mem hχ hh hj)

theorem tr_inv [Fintype Δ] [Fintype (I ⧸ TameTaylorWilesSystems.cap I K1 1)] {h : 𝒢} (hh : h ∈ I) {w : N} (hw : w ∈ fixedVectors₂ ρ K1) :
    hkG ρ I K1 1 (ρ h w) = hkG ρ I K1 1 w := by
  refine e.injective (funext fun y => ?_)
  rw [tr_val he hIK hχ (fix_conj he hIK hχ hh hw), tr_val he hIK hχ hw]
  have e1 : ∀ δ, e (ρ h w) ((QuotientGroup.mk y : K ⧸ I.subgroupOf K).out * quotientHomSectionIn hIK hχ δ) =
      e w ((QuotientGroup.mk y : K ⧸ I.subgroupOf K).out * quotientHomSectionIn hIK hχ (δ + χ h)) := by
    intro δ
    have := he.actK ⟨h, hIK hh⟩ w ((QuotientGroup.mk y : K ⧸ I.subgroupOf K).out * quotientHomSectionIn hIK hχ δ)
    simp only at this
    rw [this]
    refine same he hIK hχ hw _ _ ?_ ?_
    · simp only [quotientHomSectionIn, mul_inv_rev, Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc, inv_mul_cancel_left]
      exact I.mul_mem (I.inv_mem (sec_mem hχ _)) (I.mul_mem (sec_mem hχ _) hh)
    · simp only [quotientHomSectionIn, mul_inv_rev, Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc, inv_mul_cancel_left]
      rw [hχ.addH _ (I.inv_mem (sec_mem hχ _)) _ (I.mul_mem (sec_mem hχ _) hh), hχ.addH _ (sec_mem hχ _) _ hh,
        chi_inv hχ (sec_mem hχ _), sec_chi hχ, sec_chi hχ]
      abel
  rw [Finset.sum_congr rfl fun δ _ => e1 δ]
  exact Fintype.sum_equiv (Equiv.addRight (χ h)) _ _ fun δ => rfl

end mod
end NormFunctor.CharacterTraceInvariance
end
end
section

open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.TraceSurjectivity
open NormFunctor.FixedSubmoduleDiagonalResidue NormFunctor.CoinducedFixedVectors NormFunctor.CharacterTraceInvariance

variable {𝒢 : Type} [Group 𝒢] {Δ : Type} [AddCommGroup Δ]
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] {ρ : Representation T 𝒢 N}
  {A : Type} [CommRing A] {a : A →+* T} {K : Subgroup 𝒢} {κ : Type} {e : N ≃+ (K → κ → A)}
  (he : CoHyp ρ a e) {I K1 : Subgroup 𝒢} (hIK : I ≤ K) {χ : 𝒢 → Δ} (hχ : IsSurjectiveHomWithKernel I K1 χ)
include he

theorem exists_heckeOperator_one_eq_of_mem_fixed [Finite (K ⧸ TameTaylorWilesSystems.cap K K1 1)] (hK1 : K1 ≤ K) {z : N} (hz : z ∈ fixedVectors₂ ρ K) :
    ∃ x ∈ fixedVectors₂ ρ K1, hkG ρ K K1 1 x = z := by
  have := Fintype.ofFinite (K ⧸ TameTaylorWilesSystems.cap K K1 1)
  have hx : e.symm (fun y => if (y : 𝒢) ∈ K1 then e z 1 else 0) ∈ fixedVectors₂ ρ K1 :=
    fix_of he hK1 _ fun y j hj => by
      simp only [Subgroup.coe_mul, K1.mul_mem_cancel_right hj]
  refine ⟨_, hx, e.injective (funext fun y => ?_)⟩
  rw [heckeOperator_apply_functionModel he le_rfl K.one_mem]
  simp only [e.apply_symm_apply, Subgroup.coe_mul, mul_one]
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap K K1 1) y⁻¹
  have hk := TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.1 h.2
  simp only [inv_one, one_mul, mul_one] at hk
  rw [Finset.sum_eq_single (QuotientGroup.mk y⁻¹ : K ⧸ TameTaylorWilesSystems.cap K K1 1)]
  · rw [if_pos (by rw [hh]; simpa using hk), (mem_fixedVectors_iff_const he).1 hz y]
  · intro c _ hc
    rw [if_neg]
    intro hm
    apply hc
    rw [← QuotientGroup.out_eq' c]
    refine QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 ?_)
    simpa [mul_inv_rev] using K1.inv_mem hm
  · intro h'; exact absurd (Finset.mem_univ _) h'

include hIK

theorem functionModel_apply_eq_apply_out_of_fixed {z : N} (hz : z ∈ fixedVectors₂ ρ I) (y : K) :
    e z y = e z (QuotientGroup.mk y : K ⧸ I.subgroupOf K).out := by
  have e1 : y = repK I y * ((repK I y)⁻¹ * y) := by group
  conv_lhs => rw [e1]
  exact (fix_iff he hIK).1 hz _ _ (by simpa using cosetRep_inv_mul_mem y)

include hχ

theorem tr_surj [Fintype Δ] [Fintype (I ⧸ TameTaylorWilesSystems.cap I K1 1)] {z : N} (hz : z ∈ fixedVectors₂ ρ I) :
    ∃ x ∈ fixedVectors₂ ρ K1, hkG ρ I K1 1 x = z := by
  have hx : e.symm (fun y => if cosetPosition I χ y = 0 then e z y else 0) ∈ fixedVectors₂ ρ K1 :=
    fix_of he (hχ.subI.trans hIK) _ fun y j hj => by
      rw [cosetPosition_mul hIK hχ y j (hχ.subI hj), (hχ.kerH _ (hχ.subI hj)).1 hj, add_zero,
        (fix_iff he hIK).1 hz y j (hχ.subI hj)]
  refine ⟨_, hx, e.injective (funext fun y => ?_)⟩
  rw [tr_val he hIK hχ hx y]
  simp only [e.apply_symm_apply, cosetPosition_out_mul_section hIK hχ]
  rw [Finset.sum_eq_single (0 : Δ) (fun δ _ h => if_neg h) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl,
    functionModel_apply_eq_apply_out_of_fixed he hIK hz y, functionModel_apply_eq_apply_out_of_fixed he hIK hz, mk_sec hIK hχ]

end NormFunctor.TraceSurjectivity
end
end
section

open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.TraceKernelCriterion
open NormFunctor.FixedSubmoduleDiagonalResidue NormFunctor.CoinducedFixedVectors NormFunctor.CharacterTraceInvariance NormFunctor.TraceSurjectivity

variable {𝒢 : Type} [Group 𝒢] {Δ : Type} [AddCommGroup Δ]
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] {ρ : Representation T 𝒢 N}
  {A : Type} [CommRing A] {a : A →+* T} {K : Subgroup 𝒢} {κ : Type} {e : N ≃+ (K → κ → A)}
  (he : CoHyp ρ a e) {I K1 : Subgroup 𝒢} (hIK : I ≤ K) {χ : 𝒢 → Δ} (hχ : IsSurjectiveHomWithKernel I K1 χ)
  {ι : Type} {d : ι → 𝒢} (hd : ∀ z, d z ∈ I)
  (hgen : ∀ δ, δ ∈ AddSubmonoid.closure (Set.range fun z => χ (d z)))
include he hIK hχ hd hgen

theorem all_I {h : 𝒢} (hh : h ∈ I) {w : N} (hw : w ∈ fixedVectors₂ ρ K1) :
    ρ h w - w ∈ ⨆ z, (fixedVectors₂ ρ K1).map (ρ (d z) - 1) := by
  set S := ⨆ z, (fixedVectors₂ ρ K1).map (ρ (d z) - 1)
  have key : ∀ δ, ∃ g ∈ I, χ g = δ ∧ ∀ w ∈ fixedVectors₂ ρ K1, ρ g w - w ∈ S := by
    intro δ
    induction hgen δ using AddSubmonoid.closure_induction with
    | mem δ hδ =>
      obtain ⟨z, rfl⟩ := hδ
      refine ⟨d z, hd z, rfl, fun w hw => ?_⟩
      have : ρ (d z) w - w = (ρ (d z) - 1) w := by simp
      rw [this]
      exact Submodule.mem_iSup_of_mem z (Submodule.mem_map_of_mem hw)
    | zero => exact ⟨1, I.one_mem, chi_one hχ, fun w _ => by simp⟩
    | add δ δ' _ _ h1 h2 =>
      obtain ⟨g, hg, hgc, hgS⟩ := h1
      obtain ⟨g', hg', hgc', hgS'⟩ := h2
      refine ⟨g * g', I.mul_mem hg hg', by rw [hχ.addH _ hg _ hg', hgc, hgc'], fun w hw => ?_⟩
      have : ρ (g * g') w - w = (ρ g (ρ g' w) - ρ g' w) + (ρ g' w - w) := by
        rw [map_mul, Module.End.mul_apply]; abel
      rw [this]
      exact S.add_mem (hgS _ (fix_conj he hIK hχ hg' hw)) (hgS' w hw)
  obtain ⟨g, hg, hgc, hgS⟩ := key (χ h)
  have hk : g⁻¹ * h ∈ K1 := by
    rw [hχ.kerH _ (I.mul_mem (I.inv_mem hg) hh), hχ.addH _ (I.inv_mem hg) _ hh, chi_inv hχ hg, hgc]; abel
  have e1 : ρ h w = ρ g w := by
    have : h = g * (g⁻¹ * h) := by group
    rw [this, map_mul, Module.End.mul_apply, (mem_fixedSubmodule_iff₂ ρ).1 hw _ hk]
  rw [e1]; exact hgS w hw

theorem tr_iff [Fintype Δ] [Finite A] [Fintype (I ⧸ TameTaylorWilesSystems.cap I K1 1)] (𝔠 : Ideal A) {x : N} (hx : x ∈ fixedVectors₂ ρ K1) :
    hkG ρ I K1 1 x ∈ 𝔠.map a • fixedVectors₂ ρ I ↔
      x ∈ 𝔠.map a • fixedVectors₂ ρ K1 ⊔ ⨆ z, (fixedVectors₂ ρ K1).map (ρ (d z) - 1) := by
  have hK1 : K1 ≤ K := hχ.subI.trans hIK
  constructor
  · intro h
    have htr : hkG ρ I K1 1 x ∈ fixedVectors₂ ρ I := heckeOperator_mem_fixedSubmodule ρ hx
    have hv := (smul_iff he hIK 𝔠 htr).1 h
    set X : K ⧸ I.subgroupOf K → Δ → κ → A := fun c δ => e x (c.out * quotientHomSectionIn hIK hχ δ)
    have hTr : ∀ y k, (∑ δ, X (QuotientGroup.mk y) δ) k ∈ 𝔠 := by
      intro y k
      have := hv y k
      rw [tr_val he hIK hχ hx] at this
      exact this
    set x0 := e.symm fun y => if cosetPosition I χ y = 0 then ∑ δ, X (QuotientGroup.mk y) δ else 0
    have hfix : ∀ F : K ⧸ I.subgroupOf K → κ → A,
        e.symm (fun y => if cosetPosition I χ y = 0 then F (QuotientGroup.mk y) else 0) ∈ fixedVectors₂ ρ K1 := by
      intro F
      refine fix_of he hK1 _ fun y j hj => ?_
      rw [cosetPosition_mul hIK hχ y j (hχ.subI hj), (hχ.kerH _ (hχ.subI hj)).1 hj, add_zero,
        QuotientGroup.mk_mul_of_mem _ ((Subgroup.mem_subgroupOf).2 (hχ.subI hj))]
    have h0 : x0 ∈ 𝔠.map a • fixedVectors₂ ρ K1 := by
      refine (smul_iff he hK1 𝔠 (hfix (fun c => ∑ δ, X c δ))).2 fun y k => ?_
      simp only [x0, e.apply_symm_apply]
      split_ifs
      · exact hTr y k
      · exact 𝔠.zero_mem
    set zδ : Δ → N := fun δ => e.symm fun y => if cosetPosition I χ y = 0 then X (QuotientGroup.mk y) δ else 0
    have hsum : x = x0 + ∑ δ, (ρ (quotientHomSection hχ (-δ)) (zδ δ) - zδ δ) := by
      refine e.injective (funext fun y => ?_)
      rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply]
      have a1 : ∀ δ, e (ρ (quotientHomSection hχ (-δ)) (zδ δ) - zδ δ) y =
          (if cosetPosition I χ y + -δ = 0 then X (QuotientGroup.mk y) δ else 0) -
            (if cosetPosition I χ y = 0 then X (QuotientGroup.mk y) δ else 0) := by
        intro δ
        rw [map_sub, Pi.sub_apply]
        have := he.actK (quotientHomSectionIn hIK hχ (-δ)) (zδ δ) y
        simp only [quotientHomSectionIn] at this
        rw [this]
        simp only [zδ, e.apply_symm_apply]
        have hs : ((quotientHomSectionIn hIK hχ (-δ) : K) : 𝒢) ∈ I := sec_mem hχ _
        rw [show (⟨quotientHomSection hχ (-δ), _⟩ : K) = quotientHomSectionIn hIK hχ (-δ) from rfl, cosetPosition_mul hIK hχ _ _ hs,
          QuotientGroup.mk_mul_of_mem _ ((Subgroup.mem_subgroupOf).2 hs)]
        simp [quotientHomSectionIn, sec_chi hχ]
      rw [Finset.sum_congr rfl fun δ _ => a1 δ, Finset.sum_sub_distrib]
      have s1 : ∑ δ, (if cosetPosition I χ y + -δ = 0 then X (QuotientGroup.mk y) δ else 0) =
          X (QuotientGroup.mk y) (cosetPosition I χ y) := by
        rw [Finset.sum_eq_single (cosetPosition I χ y)]
        · rw [if_pos (by abel)]
        · intro δ _ hδ; rw [if_neg]; intro h'; exact hδ (add_neg_eq_zero.1 h').symm
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have s2 : ∑ δ, (if cosetPosition I χ y = 0 then X (QuotientGroup.mk y) δ else 0) =
          if cosetPosition I χ y = 0 then ∑ δ, X (QuotientGroup.mk y) δ else 0 := by
        split_ifs <;> simp
      rw [s1, s2]
      simp only [x0, e.apply_symm_apply, X]
      rw [← point he hIK hχ hx y]
      abel
    rw [hsum]
    exact Submodule.add_mem_sup h0 (Submodule.sum_mem _ fun δ _ =>
      all_I he hIK hχ hd hgen (sec_mem hχ _) (hfix (fun c => X c δ)))
  · intro h
    obtain ⟨x1, h1, x2, h2, rfl⟩ := Submodule.mem_sup.1 h
    have hle : 𝔠.map a • fixedVectors₂ ρ K1 ≤ (𝔠.map a • fixedVectors₂ ρ I).comap (hkG ρ I K1 1) := by
      rw [Submodule.smul_le]
      intro r hr n hn
      rw [Submodule.mem_comap, map_smul]
      exact Submodule.smul_mem_smul hr (heckeOperator_mem_fixedSubmodule ρ hn)
    have hker : (⨆ z, (fixedVectors₂ ρ K1).map (ρ (d z) - 1)) ≤ LinearMap.ker (hkG ρ I K1 1) := by
      refine iSup_le fun z => Submodule.map_le_iff_le_comap.2 fun w hw => ?_
      rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, map_sub,
        tr_inv he hIK hχ (hd z) hw, sub_self]
    rw [map_add, LinearMap.mem_ker.1 (hker h2), add_zero]
    exact hle h1

end NormFunctor.TraceKernelCriterion
end
end
