import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.FieldExtension
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.AbstractSeparation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.Induction
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.StableSubspaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
section
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers
namespace PolarisationCharacter
open RegularReciprocity RegularReciprocity.St DworkFamily.St

variable {p n : ℕ} [Fact p.Prime]

def dotProductBilin₂ : (Fin n → Ql p) →ₗ[Ql p] (Fin n → Ql p) →ₗ[Ql p] Ql p :=
  Matrix.toLinearMap₂' (Ql p) (1 : Matrix (Fin n) (Fin n) (Ql p))

theorem dotProductBilin_apply (x y : Fin n → Ql p) : dotProductBilin₂ x y = x ⬝ᵥ y := by
  simp [dotProductBilin₂, Matrix.toLinearMap₂'_apply']

def perp (W : Submodule (Ql p) (Fin n → Ql p)) : Submodule (Ql p) (Fin n → Ql p) :=
  LinearMap.ker (dotProductBilin₂.flip.compl₂ W.subtype)

theorem mem_perp {W : Submodule (Ql p) (Fin n → Ql p)} {y : Fin n → Ql p} : y ∈ perp W ↔ ∀ w ∈ W, w ⬝ᵥ y = 0 := by
  simp only [perp, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.compl₂_apply, LinearMap.flip_apply,
    Submodule.subtype_apply, LinearMap.zero_apply, dotProductBilin_apply, Subtype.forall]

theorem finrank_perp (W : Submodule (Ql p) (Fin n → Ql p)) :
    n ≤ Module.finrank (Ql p) (perp W) + Module.finrank (Ql p) W := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (dotProductBilin₂.flip.compl₂ W.subtype)
  have h2 := Submodule.finrank_le (LinearMap.range (dotProductBilin₂.flip.compl₂ W.subtype))
  rw [Subspace.dual_finrank_eq] at h2
  simp only [Module.finrank_fin_fun] at h1
  rw [perp]; omega

theorem rep_inv {F : Fld} {ρ : Rep p n} (hρ : IsRep F ρ) {g : AbsGaloisRat} (hg : g ∈ Gal F) : ρ g⁻¹ = (ρ g)⁻¹ := by
  have h1 : ρ 1 = 1 := by
    have := hρ.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  have := hρ.1 g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, h1] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem dot_mulVec (x y : Fin n → Ql p) (A : Matrix (Fin n) (Fin n) (Ql p)) : x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

theorem semisimple_dual₂ {F : Fld} {ρ τ : Rep p n} (hρ : IsRep F ρ) (hs : IsSemisimpleOver F ρ) (hd : IsDual (Gal F) ρ τ) : IsSemisimpleOver F τ := by
  intro U hU
  have hUp : Stab F ρ (perp U) := by
    intro g hg y hy
    rw [mem_perp] at hy ⊢
    intro x hx
    rw [dot_mulVec]
    have : (ρ g).valᵀ = (τ g⁻¹).val := by rw [hd _ (inv_mem hg), rep_inv hρ hg, inv_inv]
    rw [this]
    exact hy _ (hU _ (inv_mem hg) x hx)
  obtain ⟨Z, hZ, hc⟩ := hs (perp U) hUp
  have hdis : U ⊓ perp Z = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxU, hxZ⟩ := Submodule.mem_inf.1 hx
    have hall : ∀ y, x ⬝ᵥ y = 0 := by
      intro y
      have hy : y ∈ perp U ⊔ Z := by rw [hc.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      rw [dotProduct_add, mem_perp.1 ha x hxU, dotProduct_comm, mem_perp.1 hxZ b hb, add_zero]
    refine (Submodule.mem_bot _).2 (funext fun i => ?_)
    have := hall (Pi.single i 1)
    rwa [dotProduct_single, mul_one] at this
  refine ⟨perp Z, fun g hg x hx => ?_, ?_, ?_⟩
  · rw [mem_perp] at hx ⊢
    intro z hz
    rw [dot_mulVec, hd _ hg, Matrix.transpose_transpose, ← rep_inv hρ hg]
    exact hx _ (hZ _ (inv_mem hg) z hz)
  · rw [disjoint_iff, hdis]
  · rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have e := Submodule.finrank_sup_add_finrank_inf_eq U (perp Z)
    rw [hdis, finrank_bot, add_zero] at e
    have h1 := finrank_perp U
    have h2 := finrank_perp Z
    have h3 := Submodule.finrank_add_eq_of_isCompl hc
    have h4 := Submodule.finrank_le (U ⊔ perp Z)
    simp only [Module.finrank_fin_fun] at h3 h4 ⊢
    omega

def polarisationChar (ι : Ql p ≃+* ℂ) (w : ℤ) (η : AbsGaloisRat → ℂˣ) : AbsGaloisRat → (Ql p)ˣ := fun g =>
  if h : eps p g ^ (-w) * ι.symm (η g) = 0 then 1 else Units.mk0 _ h

theorem polarisationChar_val (B : Basic) (ι : Ql p ≃+* ℂ) (w : ℤ) (η : AbsGaloisRat → ℂˣ) (g : AbsGaloisRat) :
    (polarisationChar ι w η g : Ql p) = eps p g ^ (-w) * ι.symm (η g) := by
  have : eps p g ^ (-w) * ι.symm (η g) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (AlmostEverywhereUntwisting.eps_ne B g)) ((map_ne_zero ι.symm).2 (η g).ne_zero)
  unfold polarisationChar; rw [dif_neg this, Units.val_mk0]

theorem polarisationChar_rep (B : Basic) {F : Fld} (ι : Ql p ≃+* ℂ) (w : ℤ) {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter F η) :
    IsRep F (chRep (polarisationChar ι w η)) := by
  refine CyclotomicCharIntegral.isRep_chRep_iff.2 ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · simp only [Units.val_mul, polarisationChar_val B, AlmostEverywhereUntwisting.eps_mul B, mul_zpow,
      hη.1 a (AlmostEverywhereUntwisting.gal_le F ha) b (AlmostEverywhereUntwisting.gal_le F hb), Units.val_mul, map_mul]
    ring
  · refine ContinuousOn.congr (f := fun g => eps p g ^ (-w) * ι.symm (η g)) ?_ fun g _ => polarisationChar_val B ι w η g
    exact ((B.ab.2 p).2.2.2.2.1.continuousOn.zpow₀ _ fun a _ => Or.inl (AlmostEverywhereUntwisting.eps_ne B a)).mul
      (AlmostEverywhereUntwisting.sgn_cont B ι hη)

theorem polIso (B : Basic) {F : Fld} (hF : Nice F) {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} {ρ τ : Rep p n}
    (hρ : IsRep F ρ) (hs : IsSemisimpleOver F ρ) (hη : IsConstantSignCharacter F η) (polarization_condition : PolTr F ι w η ρ) (hd : IsDual (Gal F) ρ τ)
    {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) :
    ∃ X : GL (Fin n) (Ql p), ∀ g ∈ Gal F, ρ (c * g * c) = X * twRep (polarisationChar ι w η) τ g * X⁻¹ := by
  have hfin := AlmostEverywhereUntwisting.nice_fin hF
  have hcg : ∀ g, conjugateRep c ρ g = ρ (c * g * c) := fun g => by simp [conjugateRep, AlmostEverywhereUntwisting.cc_inv B hc]
  have hops := B.ops p n F ρ hfin hρ
  obtain ⟨hτ, hτt, -, -⟩ := hops.2.1.2 τ hd
  have hχ := polarisationChar_rep B ι w hη (F := F)
  obtain ⟨htw, -, htwt, -, -, -, -⟩ := (B.ops p n F τ hfin hτ).2.2.1 _ hχ
  obtain ⟨hcj, -, -, hcjs, -⟩ := hops.2.2.2.1 c F (AlmostEverywhereUntwisting.cc_moves B hF hc)
  have htws : IsSemisimpleOver F (twRep (polarisationChar ι w η) τ) := ((B.ops p n F τ hfin hτ).2.2.1 _ hχ).2.2.2.2.2.1 (semisimple_dual₂ hρ hs hd)
  obtain ⟨X, hX⟩ := (B.bn p n F (conjugateRep c ρ) hfin hcj).1 _ htw (hcjs hs) htws fun g hg => by
    have h1 : trc (conjugateRep c ρ) g = trc ρ (c * g * c) := by unfold trc; rw [hcg]
    rw [htwt, hτt g hg, polarisationChar_val B, h1, polarization_condition c hc g hg]
  refine ⟨X⁻¹, fun g hg => ?_⟩
  rw [hX g hg, hcg]
  group

end PolarisationCharacter
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers
namespace PolarisedWeightSummands
open RegularReciprocity RegularReciprocity.St DworkFamily.St

variable {p n : ℕ} [Fact p.Prime]

theorem wPol (B : Basic) (H : Hodge) {F : Fld} (hF : Nice F) {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} {ρ : Rep p n}
    {μ : HTw p} (hgeo : Geo .pcr F μ ρ) (hs : IsSemisimpleOver F ρ) (hη : IsConstantSignCharacter F η) (polarization_condition : PolTr F ι w η ρ) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c)
    (j : Qb →+* Ql p) : μ (j.comp (c : Qb →+* Qb)) = (μ j).map (w - ·) := by
  have hfin := AlmostEverywhereUntwisting.nice_fin hF
  have hρ := hgeo.rep
  obtain ⟨τ, hd⟩ := (B.ops p n F ρ hfin hρ).2.1.1
  obtain ⟨X, hX⟩ := PolarisationCharacter.polIso B hF hρ hs hη polarization_condition hd hc
  set χ := PolarisationCharacter.polarisationChar ι w η
  have hcj := H.conj p n .pcr F F c μ ρ hfin hfin (AlmostEverywhereUntwisting.cc_moves B hF hc) hgeo
  have hdu := H.dual p n .pcr F μ ρ τ hfin hd hgeo
  obtain ⟨Nη, hNη, hFN, hη1⟩ := hη.2.1
  have hχr := PolarisationCharacter.polarisationChar_rep B ι w hη (F := F)
  have hχg : Geo .pcr F (fun _ => {w}) (chRep χ) := by
    have := (H.twist p).2 F Nη (-w) χ hNη hFN (CyclotomicCharIntegral.isRep_chRep_iff.1 hχr).1 fun g hg => by
      rw [PolarisationCharacter.polarisationChar_val B, hη1 g hg]; simp
    simpa using this
  have htw := (H.twist p).1 n .pcr F (fun j => (μ j).map (-·)) (fun _ => w) χ τ hfin hχg hdu
  have hiso : Iso F (twRep χ τ) (conjugateRep c ρ) := ⟨X, fun g hg => by
    rw [← hX g hg]; simp [conjugateRep, AlmostEverywhereUntwisting.cc_inv B hc]⟩
  have hcj' := H.iso p n .pcr F _ _ _ hfin hiso htw
  have := congrFun (H.uniq p n .pcr .pcr F _ _ (conjugateRep c ρ) hfin hcj hcj').1 j
  rw [this, Multiset.map_map]
  congr 1; funext x; simp; ring

theorem sum_map_sub (M : Multiset ℤ) (w : ℤ) : (M.map (w - ·)).sum = M.card * w - M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [ih]; ring

theorem map_sub_invol (M : Multiset ℤ) (w : ℤ) : (M.map (w - ·)).map (w - ·) = M := by
  rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id M]
  congr 1; funext x; simp

theorem sub_inj (w : ℤ) : Function.Injective (w - · : ℤ → ℤ) := fun a b h => by simpa using h

theorem separatedMultiset_map_sub {M : Multiset ℤ} (h : IsSeparatedMultiset M) (w : ℤ) : IsSeparatedMultiset (M.map (w - ·)) := by
  refine ⟨h.1.map (sub_inj w), fun A B hA hB hc hs => ?_⟩
  have hA' : A.map (w - ·) ≤ M := by
    have := Multiset.map_le_map (f := (w - ·)) hA; rwa [map_sub_invol] at this
  have hB' : B.map (w - ·) ≤ M := by
    have := Multiset.map_le_map (f := (w - ·)) hB; rwa [map_sub_invol] at this
  have := h.2 _ _ hA' hB' (by simp [hc]) (by rw [sum_map_sub, sum_map_sub, hc, hs])
  exact Multiset.map_injective (sub_inj w) this

theorem idx_eq {I : Type} [Fintype I] (ν : I → Multiset ℤ) (h : (∑ i, ν i).Nodup) {i i' : I}
    (hne : ν i ≠ 0) (he : ν i = ν i') : i = i' := by
  by_contra hii
  have hle : ν i + ν i' ≤ ∑ i, ν i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hii, Finset.mem_univ i'⟩), ← add_assoc]
    exact Multiset.le_add_right _ _
  have hnd := Multiset.nodup_of_le hle h
  rw [← he, Multiset.nodup_add] at hnd
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  exact Multiset.disjoint_left.1 hnd.2.2 hx hx

theorem part_le {I : Type} [Fintype I] (ν : I → Multiset ℤ) (i : I) : ν i ≤ ∑ i, ν i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact Multiset.le_add_right _ _

end PolarisedWeightSummands
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers
namespace CliffordDecomposition
open RegularReciprocity RegularReciprocity.St DworkFamily.St

variable {p n : ℕ} [Fact p.Prime]

theorem isSum_comp {H : Subgroup AbsGaloisRat} {ρ : Rep p n} {X : Type} {d : X → ℕ} {σ : ∀ x, Rep p (d x)}
    (h : IsSum H ρ σ) {Y : X → Type} {e : ∀ x, Y x → ℕ} {τ : ∀ x (y : Y x), Rep p (e x y)}
    (h' : ∀ x, IsSum H (σ x) (τ x)) : IsSum H ρ (fun s : Σ x, Y x => τ s.1 s.2) := by
  obtain ⟨E, hE⟩ := h
  choose E' hE' using h'
  refine ⟨E.trans ((LinearEquiv.piCongrRight E').trans
    (LinearEquiv.piCurry (Ql p) (fun x y => Fin (e x y) → Ql p)).symm), fun g hg v s => ?_⟩
  show E' s.1 (E ((ρ g).val *ᵥ v) s.1) s.2 = (τ s.1 s.2 g).val *ᵥ E' s.1 (E v s.1) s.2
  rw [hE g hg v s.1, hE' s.1 g hg]

theorem sup_props (B : Basic) {F : Fld} (hF : IsFiniteOverRat F) {r : ℕ} (Kx : Fin r → Fld) (hK : ∀ x, IsFiniteOverRat (Kx x))
    (hs : ∀ x, ∀ g ∈ Gal F, eps p g = 1 → g ∈ Gal (Kx x)) (s : Finset (Fin r)) :
    IsFiniteOverRat (F ⊔ s.sup Kx) ∧ ∀ g ∈ Gal F, eps p g = 1 → g ∈ Gal (F ⊔ s.sup Kx) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨hF, fun g hg _ => hg⟩
  | insert a s ha ih =>
    rw [Finset.sup_insert, sup_left_comm]
    refine ⟨(B.gal.1 _ _).2.2.1 (hK a) ih.1, fun g hg he => ?_⟩
    rw [(B.gal.1 _ _).2.1]
    exact ⟨hs a g hg he, ih.2 g hg he⟩

theorem cliffDec (B : Basic) {F : Fld} (hF : Nice F) {ρ : Rep p n} (hρ : IsRep F ρ) (hs : IsSemisimpleOver F ρ) :
    ∃ K0 : Fld, IsFiniteOverRat K0 ∧ F ≤ K0 ∧ (∀ g ∈ Gal F, eps p g = 1 → g ∈ Gal K0) ∧
      ∃ (I : Type) (_ : Fintype I) (d : I → ℕ) (σ : ∀ i, Rep p (d i)), IsSum (Gal K0) ρ σ ∧
        ∀ i, 0 < d i ∧ IsRep K0 (σ i) ∧ IrrInf K0 (σ i) := by
  have hfin := AlmostEverywhereUntwisting.nice_fin hF
  obtain ⟨r, d, σ, hsum, hσ⟩ := (B.bn p n F ρ hfin hρ).2.2.2.1 hs
  have hc := fun x => B.cliff p (d x) F (σ x) hfin (hσ x).1 (hσ x).2.1 (hσ x).2.2
  choose Kx mx dx xx τx hKf hle hsub hm hτ hτi hind using hc
  obtain ⟨hK0f, hK0s⟩ := sup_props B hfin Kx hKf hsub Finset.univ
  have hxK : ∀ x, Kx x ≤ F ⊔ Finset.univ.sup Kx := fun x => le_sup_of_le_right (Finset.le_sup (Finset.mem_univ x))
  have hFK : F ≤ F ⊔ Finset.univ.sup Kx := le_sup_left
  have hGK : ∀ x, Gal (F ⊔ Finset.univ.sup Kx) ≤ Gal (Kx x) := fun x => ((B.gal.1 _ _).1).2 (hxK x)
  have hGF : Gal (F ⊔ Finset.univ.sup Kx) ≤ Gal F := ((B.gal.1 _ _).1).2 hFK
  have hmid := fun x => CyclotomicIrreducibleReduction.intermediate_cyclotomic_field_props B p hF (hKf x) (hle x) (hsub x)
  refine ⟨F ⊔ Finset.univ.sup Kx, hK0f, hFK, hK0s, Σ x, Fin (dx x), inferInstance, fun s => mx s.1,
    fun s => conjugateRep (xx s.1 s.2) (τx s.1), ?_, ?_⟩
  · obtain ⟨e, he⟩ := hsum
    refine isSum_comp (σ := σ) (e := fun x _ => mx x) (τ := fun x i => conjugateRep (xx x i) (τx x)) ⟨e, fun g hg => he g (hGF hg)⟩ fun x => ?_
    exact ((B.ind p (mx x) F (Kx x) (Fin (dx x)) (xx x) (τx x) (hKf x) (hle x) (hτ x)).2 (d x) (σ x)
      (hσ x).2.1 (hind x)).2.2.1 _ fun i g hg =>
        ⟨hGF hg, ((hmid x).2.2.1 (xx x i) ((hind x).1.1 i) g).1 (hGK x hg)⟩
  · rintro ⟨x, i⟩
    have hmv := (hmid x).2.2.1 (xx x i) ((hind x).1.1 i)
    obtain ⟨hr, -, hii, -, -⟩ := (B.ops p (mx x) (Kx x) (τx x) (hKf x) (hτ x)).2.2.2.1 (xx x i) (Kx x) hmv
    refine ⟨hm x, ((B.ops p (mx x) (Kx x) _ (hKf x) hr).2.2.2.2.2 _ hK0f (hxK x)).1, ?_⟩
    exact CyclotomicIrreducibleReduction.irrInfUp (hii (hτi x)) (fun g hg _ => hGK x hg) (fun g hg he => hK0s g ((hmid x).2.1 hg) he)

end CliffordDecomposition
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical TensorProduct
noncomputable section
namespace NonPolarizableAndCovers
namespace DeterminantHodgeTateWeights
open RegularReciprocity RegularReciprocity.St DworkFamily.St

variable {p m : ℕ} [Fact p.Prime]

def detCharacter (σ : Rep p m) : AbsGaloisRat → (Ql p)ˣ := fun g => Matrix.GeneralLinearGroup.det (σ g)

theorem coe_detCharacter (σ : Rep p m) (g : AbsGaloisRat) : (detCharacter σ g : Ql p) = (σ g).val.det := rfl

theorem prod_zpow_eq_zpow_sum₁₂ {E I : Type} [Field E] {x : E} (h : x ≠ 0) (s : Finset I) (a : I → ℤ) :
    ∏ i ∈ s, x ^ a i = x ^ ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ h]

section loc
variable {H : Subgroup (Γ p)} {R : LocalGaloisMatrixFunction p m} {T : LocalGaloisMatrixFunction p 1}

theorem adm_det {A B : Type} [CommRing A] [CommRing B] [Algebra A (PadicAlgClosure p)] [Algebra A B] (σ : Γ p → B →ₐ[A] B)
    (e : ∀ g ∈ H, (T g).val 0 0 = (R g).val.det) (h : Adm σ H R) : Adm σ H T := by
  obtain ⟨W, hW⟩ := h
  refine ⟨Matrix.GeneralLinearGroup.scalar _ (Matrix.GeneralLinearGroup.det W), fun g hg => ?_⟩
  have := congrArg Matrix.det (hW g hg)
  unfold act at this ⊢
  have h1 : ((R g).val.map (algebraMap (PadicAlgClosure p) (PadicAlgClosure p ⊗[A] B))).det = algebraMap _ _ (R g).val.det :=
    (RingHom.map_det _ _).symm
  have h2 : (W.val.map (baseChangeAlgHom (σ g))).det = baseChangeAlgHom (σ g) W.val.det := (AlgHom.map_det _ _).symm
  rw [Matrix.det_mul, h1, h2] at this
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simpa [Matrix.mul_apply, e g hg, Matrix.GeneralLinearGroup.scalar] using this

theorem isRepL_det (e : ∀ g ∈ H, (T g).val 0 0 = (R g).val.det) (h : IsContinuousRepOnOpenSubgroup H R) : IsContinuousRepOnOpenSubgroup H T := by
  refine ⟨h.1, fun a ha b hb => ?_, ?_⟩
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.mul_apply, e _ (H.mul_mem ha hb), e a ha, e b hb, h.2.1 a ha b hb]
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact ((continuous_id.matrix_det).comp_continuousOn h.2.2).congr fun g hg => e g hg

theorem hodgeBasis_det {δ : Γ p} {a : Fin m → ℤ} (ho : IsOpen (H : Set (Γ p))) (e : ∀ g ∈ H, (T g).val 0 0 = (R g).val.det)
    (h : PadicHodge.W.HasWeightEigenbasis₂ R δ a) : PadicHodge.W.HasWeightEigenbasis₂ T δ fun _ => ∑ i, a i := by
  obtain ⟨U, A, hU, h⟩ := h
  refine ⟨H ⊓ U, Matrix.GeneralLinearGroup.scalar _ (Matrix.GeneralLinearGroup.det A), ho.inter hU, fun g hg => ?_⟩
  have := congrArg Matrix.det (h g hg.2)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, prod_zpow_eq_zpow_sum₁₂ (PadicHodge.G.cyclotomicCharacter_padicComplex_ne_zero g)] at this
  erw [← RingHom.map_det, ← RingHom.map_det] at this
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simpa [Matrix.mul_apply, e g hg.1, Matrix.GeneralLinearGroup.scalar] using this

theorem ht_det {M : Multiset ℤ} (hT : IsContinuousRepOnOpenSubgroup H T) (e : ∀ g ∈ H, (T g).val 0 0 = (R g).val.det)
    (h : HasHodgeTateWeightMultiset H R 1 M) (hM : M.card = m) : HasHodgeTateWeightMultiset H T 1 {M.sum} := by
  obtain ⟨a, rfl, hb⟩ := PadicHodge.W.exists_hodgeTateBasis_of_card_eq hT.1 h hM
  have := (hodgeBasis_det hT.1 e hb).has hT
  have e2 : (Finset.univ.val.map fun _ : Fin 1 => ∑ i, a i) = {(Finset.univ.val.map a).sum} := by
    simp [Finset.sum_eq_multiset_sum]
  rw [e2] at this
  exact this
end loc

theorem detGeo {k : Kind} {K : Fld} {ν : HTw p} {σ : Rep p m} (hg : Geo k K ν σ) :
    Geo .dR K (fun j => {(ν j).sum}) (chRep (detCharacter σ)) := by
  have e : ∀ (j : Qb →+* Ql p) (γ : Γ p), (pullbackToLocalGalois j (chRep (detCharacter σ)) γ).val 0 0 = (pullbackToLocalGalois j σ γ).val.det :=
    fun j γ => by simp [pullbackToLocalGalois, CyclotomicCharIntegral.chRep_val, coe_detCharacter]
  refine ⟨CyclotomicCharIntegral.isRep_chRep_iff.2 ⟨fun a ha b hb => ?_, ?_⟩, ?_, fun P hP hp => ⟨trivial, fun j hj => ?_⟩, fun j => by simp⟩
  · simp [detCharacter, hg.rep.1 a ha b hb]
  · exact ((continuous_id.matrix_det).comp_continuousOn hg.rep.2).congr fun g _ => coe_detCharacter σ g
  · obtain ⟨B', hB'⟩ := hg.unr
    exact ⟨B', fun P hP hoff g hgi => CyclotomicCharIntegral.chRep_eq_one (by rw [detCharacter, hB' P hP hoff g hgi, map_one])⟩
  · obtain ⟨hD, hH⟩ := (hg.loc P hP hp).2 j hj
    have hr := isRepL_det (fun γ _ => e j γ) hD.1
    have hA : Adm σD (localGaloisSubgroup j K P) (pullbackToLocalGalois j (chRep (detCharacter σ))) :=
      adm_det (A := ℤ_[p]) (B := BdR p) σD (fun γ _ => e j γ) hD.2
    exact ⟨⟨hr, hA⟩, ht_det hr (fun γ _ => e j γ) hH (hg.card j)⟩

end DeterminantHodgeTateWeights
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical Polynomial
open Polynomial
noncomputable section
namespace NonPolarizableAndCovers
namespace DeterminantFrobeniusWeight
open RegularReciprocity RegularReciprocity.St DworkFamily.St RegularReciprocity.World

variable {W : World} {p n : ℕ} [Fact p.Prime] {k : Fld}

theorem eval_map_iso (ι : Ql p ≃+* ℂ) (q : ℂ[X]) (x : Ql p) :
    (q.map ι.symm.toRingHom).eval x = 0 ↔ q.eval (ι x) = 0 := by
  have hx : x = ι.symm.toRingHom (ι x) := by simp
  conv_lhs => rw [hx]
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  exact map_eq_zero_iff _ ι.symm.injective

theorem root_prod (s : Multiset ℂ) (u x : ℂ) :
    ((s.map fun z => X - Polynomial.C (u * z)).prod).eval x = 0 ↔ ∃ z ∈ s, x = u * z := by
  rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem norm_sq (q : ℕ) : ‖(Real.sqrt q : ℂ)‖ = Real.sqrt q := by simp [Real.sqrt_nonneg]

theorem rootNorm {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n} (h : FrobeniusSatakeMatch ι A w ρ) (ht : IsTemperedAlmostEverywhere₂ A) :
    AEv fun P => ∀ f, IsFrob k P f → ∀ x : Ql p, (ρ f⁻¹).val.charpoly.eval x = 0 →
      ‖ι x‖ = Real.sqrt (qN k P) ^ w := by
  refine AlmostEverywhereUntwisting.ae_mono (AlmostEverywhereUntwisting.ae_and h ht) fun P _ ⟨h1, h2⟩ f hf x hx => ?_
  rw [h1 f hf, eval_map_iso, root_prod] at hx
  obtain ⟨z, hz, hxz⟩ := hx
  rw [hxz, norm_mul, h2 z hz, mul_one, norm_zpow, norm_sq]

theorem rootNormSum (B : Basic) (hk : IsFiniteOverRat k) {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n} (hρ : IsRep k ρ)
    {I : Type} [Fintype I] {d : I → ℕ} {σ : ∀ i, Rep p (d i)} (hsum : IsSum (Gal k) ρ σ) (h : FrobeniusSatakeMatch ι A w ρ) (ht : IsTemperedAlmostEverywhere₂ A) :
    AEv fun P => ∀ f, IsFrob k P f → ∀ i, ∀ x : Ql p, (σ i f⁻¹).val.charpoly.eval x = 0 →
      ‖ι x‖ = Real.sqrt (qN k P) ^ w := by
  refine AlmostEverywhereUntwisting.ae_mono (rootNorm h ht) fun P _ h0 f hf i x hx => h0 f hf x ?_
  have hprod := ((B.bn p n k ρ hk hρ).2.2.2.2 I d σ hsum).2.2.1 f⁻¹ (inv_mem hf.1)
  have hdvd : (σ i f⁻¹).val.charpoly ∣ (ρ f⁻¹).val.charpoly := by
    rw [hprod.2]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hx

theorem sqrt_gt (B : Basic) (hk : IsFiniteOverRat k) {P : Ideal Zb} (hP : P.IsMaximal) : 1 < Real.sqrt (qN k P) := by
  have hfr := (B.frob k hk).1 P hP
  have : 1 < qN k P := by rw [hfr.2.1]; exact Nat.one_lt_pow (Nat.pos_iff_ne_zero.1 hfr.2.2.1) hfr.1
  rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast this

theorem wtSummand (B : Basic) (Kc : W.Calc) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n}
    (hρ : IsRep k ρ) {I : Type} [Fintype I] {d : I → ℕ} {σ : ∀ i, Rep p (d i)} (hsum : IsSum (Gal k) ρ σ)
    (h : FrobeniusSatakeMatch ι A w ρ) (ht : IsTemperedAlmostEverywhere₂ A) (i : I) (hd : 0 < d i) {π' : W.C k} {w' : ℤ} (hm : FrobeniusSatakeMatch ι {π'} w' (σ i))
    (ha : Alg ({π'} : W.I k) w') : w' = w := by
  have hfd := AlmostEverywhereUntwisting.nice_fin hk
  obtain ⟨P, hP, h1, h2⟩ := AlmostEverywhereDual.exists_maximal_of_almostEvery B hfd
    (AlmostEverywhereUntwisting.ae_and (rootNormSum B hfd hρ hsum h ht) (rootNorm hm (AlmostEverywhereUntwisting.tempered_of_algebraic Kc hk ha)))
  obtain ⟨f, hf⟩ := ((B.frob k hfd).1 P hP).2.2.2.1
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (σ i f⁻¹).val.charpoly (by
    rw [Matrix.charpoly_degree_eq_dim]; simp; omega)
  have e := (h1 f hf i x hx).symm.trans (h2 f hf x hx)
  have hs := sqrt_gt B hfd hP
  exact (zpow_right_injective₀ (by linarith) (ne_of_gt hs) e).symm

theorem charpoly_one_eval (M : Matrix (Fin 1) (Fin 1) (Ql p)) : M.charpoly.eval (M 0 0) = 0 := by
  rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq]
  simp

theorem wtDet (B : Basic) (Kc : W.Calc) (hk : Nice k) {ι : Ql p ≃+* ℂ} {A : W.I k} {w : ℤ} {ρ : Rep p n}
    (hρ : IsRep k ρ) {I : Type} [Fintype I] {d : I → ℕ} {σ : ∀ i, Rep p (d i)} (hsum : IsSum (Gal k) ρ σ)
    (h : FrobeniusSatakeMatch ι A w ρ) (ht : IsTemperedAlmostEverywhere₂ A) (i : I) {χ : W.C k} {w' : ℤ}
    (hm : FrobeniusSatakeMatch ι {χ} w' (chRep (DeterminantHodgeTateWeights.detCharacter (σ i)))) (ha : Alg ({χ} : W.I k) w') : w' = d i * w := by
  have hfd := AlmostEverywhereUntwisting.nice_fin hk
  obtain ⟨P, hP, h1, h2⟩ := AlmostEverywhereDual.exists_maximal_of_almostEvery B hfd
    (AlmostEverywhereUntwisting.ae_and (rootNormSum B hfd hρ hsum h ht) (rootNorm hm (AlmostEverywhereUntwisting.tempered_of_algebraic Kc hk ha)))
  obtain ⟨f, hf⟩ := ((B.frob k hfd).1 P hP).2.2.2.1
  set M := (σ i f⁻¹).val
  have e2 := h2 f hf _ (charpoly_one_eval _)
  have hx0 : (chRep (DeterminantHodgeTateWeights.detCharacter (σ i)) f⁻¹).val 0 0 = M.det := CyclotomicCharIntegral.chRep_val _ _ _ _
  rw [hx0] at e2
  have hsp : M.charpoly.Splits := IsAlgClosed.splits _
  rw [Matrix.det_eq_prod_roots_charpoly_of_splits hsp, map_multiset_prod] at e2
  have hcard : M.charpoly.roots.card = d i := by
    rw [(Polynomial.splits_iff_card_roots).1 hsp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have e3 : ‖(M.charpoly.roots.map ι).prod‖ = (Real.sqrt (qN k P) ^ w) ^ (d i) := by
    rw [show ‖(M.charpoly.roots.map ι).prod‖ = normHom (M.charpoly.roots.map ι).prod from rfl, map_multiset_prod,
      Multiset.map_map]
    have hall : ∀ x ∈ M.charpoly.roots, (normHom ∘ ι) x = Real.sqrt (qN k P) ^ w :=
      fun x hx => h1 f hf i x (Polynomial.isRoot_of_mem_roots hx)
    rw [Multiset.map_congr rfl hall, Multiset.map_const', Multiset.prod_replicate, hcard]
  rw [e3, ← zpow_natCast, ← zpow_mul] at e2
  have hs := sqrt_gt B hfd hP
  have := zpow_right_injective₀ (by linarith) (ne_of_gt hs) e2
  rw [← this]; ring

end DeterminantFrobeniusWeight
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers
namespace SummandWeightPurity
open RegularReciprocity RegularReciprocity.St DworkFamily.St RegularReciprocity.World

variable {W : World} {p n : ℕ} [Fact p.Prime] {k : Fld}

theorem gal_fix {g : AbsGaloisRat} (h : g ∈ Gal k) (x : Qb) (hx : x ∈ k) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff k g).1 h x hx

theorem wt_cc (B : Basic) (H : Hodge) (hk : Nice k) {m : ℕ} {ν : HTw p} {σ : Rep p m} (hg : Geo .pcr k ν σ)
    {c c' : AbsGaloisRat} (hc : IsComplexConjugationElement c) (hc' : IsComplexConjugationElement c') (j : Qb →+* Ql p) :
    ν (j.comp (c : Qb →+* Qb)) = ν (j.comp (c' : Qb →+* Qb)) := by
  have hfd := AlmostEverywhereUntwisting.nice_fin hk
  refine (H.uniq p m .pcr .pcr k ν ν σ hfd hg hg).2 _ _ fun x hx => ?_
  have h1 := gal_fix ((B.cm.2.2.2.2 k hfd).1.1 hk c c' hc hc') x hx
  have h2 : ∀ y, c (c y) = y := fun y => by
    have := (B.cm.2.1 c hc).1
    rw [← AlgEquiv.mul_apply, this]; rfl
  show j (c x) = j (c' x)
  congr 1
  calc c x = c ((c * c') x) := by rw [h1]
    _ = c' x := by rw [AlgEquiv.mul_apply, h2]

theorem inf_single {π : W.C k} (J : Qb →+* ℂ) : isobaricInfinityType ({π} : W.I k) J = W.inf π J := by
  simp [isobaricInfinityType]

theorem sumPure (B : Basic) (L : W.Laws) (Kc : W.Calc) (hk : Nice k) {ι : Ql p ≃+* ℂ} {w : ℤ} {ρ : Rep p n}
    (hρ : IsRep k ρ) {I : Type} [Fintype I] {d : I → ℕ} {σ : ∀ i, Rep p (d i)} (hsum : IsSum (Gal k) ρ σ)
    {ν : I → HTw p} (hgeo : ∀ i, Geo .pcr k (ν i) (σ i)) {A : W.I k} (hA : FrobeniusSatakeMatch ι A w ρ) (ht : IsTemperedAlmostEverywhere₂ A) (i : I)
    (j : Qb →+* Ql p) {c : AbsGaloisRat} (hcj : ∀ x, ι (j (c x)) = star (ι (j x))) :
    (ν i j).sum + (ν i (j.comp (c : Qb →+* Qb))).sum = d i * w := by
  obtain ⟨χ, w', hm, hwt⟩ := L.char k hk p ι _ _ (DeterminantHodgeTateWeights.detGeo (hgeo i))
  have halg : Alg ({χ} : W.I k) w' := by
    intro J z hz
    have := hwt (ι.symm.toRingHom.comp J)
    have e : ι.toRingHom.comp (ι.symm.toRingHom.comp J) = J := by ext; simp
    rw [e] at this
    rw [this] at hz
    simp only [Multiset.map_singleton, Multiset.mem_singleton] at hz
    exact ⟨_, hz⟩
  have hw' := DeterminantFrobeniusWeight.wtDet B Kc hk hρ hsum hA ht i hm halg
  have hr := (L.ram k hk χ w' halg).2 (ι.toRingHom.comp j)
  have hbar : conjugateEmbedding₂ (ι.toRingHom.comp j) = ι.toRingHom.comp (j.comp (c : Qb →+* Qb)) := by
    ext x; simp [conjugateEmbedding₂, hcj]
  rw [hbar, ← inf_single, ← inf_single, hwt, hwt] at hr
  simp only [Multiset.map_singleton, Multiset.singleton_inj] at hr
  have h2 : (((ν i j).sum + (ν i (j.comp (c : Qb →+* Qb))).sum : ℤ) : ℂ) = ((d i * w : ℤ) : ℂ) := by
    rw [← hw', Int.cast_add]; linear_combination -hr
  exact_mod_cast h2

theorem pureAll (B : Basic) (H : Hodge) (L : W.Laws) (Kc : W.Calc) (hk : Nice k) {ι : Ql p ≃+* ℂ} {w : ℤ}
    {ρ : Rep p n} (hρ : IsRep k ρ) {μ : HTw p}
    (hμ : ∀ c, IsComplexConjugationElement c → ∀ j, μ (j.comp (c : Qb →+* Qb)) = (μ j).map (w - ·)) (hsep : ∀ j, IsSeparatedMultiset (μ j))
    {I : Type} [Fintype I] {d : I → ℕ} {σ : ∀ i, Rep p (d i)} (hsum : IsSum (Gal k) ρ σ)
    {ν : I → HTw p} (hgeo : ∀ i, Geo .pcr k (ν i) (σ i)) (hν : ∀ j, ∑ i, ν i j = μ j)
    {A : W.I k} (hA : FrobeniusSatakeMatch ι A w ρ) (ht : IsTemperedAlmostEverywhere₂ A) (i : I) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) (j : Qb →+* Ql p) :
    ν i (j.comp (c : Qb →+* Qb)) = (ν i j).map (w - ·) := by
  obtain ⟨c0, hc0, hc0j⟩ := B.cm.2.2.1 (ι.toRingHom.comp j)
  rw [wt_cc B H hk (hgeo i) hc hc0 j]
  have hS := sumPure B L Kc hk hρ hsum hgeo hA ht i j (c := c0) fun x => hc0j x
  set M := (ν i (j.comp (c0 : Qb →+* Qb))).map (w - ·)
  have hle1 : ν i (j.comp (c0 : Qb →+* Qb)) ≤ μ (j.comp (c0 : Qb →+* Qb)) := by
    rw [← hν]; exact PolarisedWeightSummands.part_le (fun i => ν i _) i
  have hM : M ≤ μ j := by
    have := Multiset.map_le_map (f := (w - ·)) hle1
    rwa [hμ c0 hc0 j, PolarisedWeightSummands.map_sub_invol] at this
  have hle2 : ν i j ≤ μ j := by rw [← hν]; exact PolarisedWeightSummands.part_le (fun i => ν i j) i
  have hcard : M.card = (ν i j).card := by simp [M, (hgeo i).card]
  have hsumM : M.sum = (ν i j).sum := by
    rw [PolarisedWeightSummands.sum_map_sub, (hgeo i).card]; linarith
  have := (hsep j).2 M (ν i j) hM hle2 hcard hsumM
  calc ν i (j.comp (c0 : Qb →+* Qb)) = M.map (w - ·) := (PolarisedWeightSummands.map_sub_invol _ _).symm
    _ = (ν i j).map (w - ·) := by rw [this]

theorem pure_of (B : Basic) {ι : Ql p ≃+* ℂ} {w : ℤ} {ν : HTw p}
    (h : ∀ c, IsComplexConjugationElement c → ∀ j, ν (j.comp (c : Qb →+* Qb)) = (ν j).map (w - ·)) : IsPureWeight ι ν := by
  refine ⟨w, fun j j' hjj' => ?_⟩
  obtain ⟨c0, hc0, hc0j⟩ := B.cm.2.2.1 (ι.toRingHom.comp j)
  have : j' = j.comp (c0 : Qb →+* Qb) := by
    ext x; apply ι.injective; rw [hjj']; exact (hc0j x).symm
  rw [this, h c0 hc0 j]

end SummandWeightPurity
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
noncomputable section
namespace NonPolarizableAndCovers
namespace PolarisedSummands
open RegularReciprocity RegularReciprocity.St DworkFamily.St RegularReciprocity.World

variable {p n : ℕ} [Fact p.Prime] {k : Fld}

theorem geometric_of_trace_eq (B : Basic) (H : Hodge) (hk : IsFiniteOverRat k) : ∀ {m m' : ℕ} (_ : m = m') {σ : Rep p m} {τ : Rep p m'}
    {ν : HTw p}, IsRep k σ → Irr k σ → IsRep k τ → Geo .pcr k ν τ → (∀ g ∈ Gal k, trc σ g = trc τ g) →
    Geo .pcr k ν σ := by
  intro m m' h
  subst h
  intro σ τ ν hσ hirr hτ hg htr
  have iso := (B.bn p m k σ hk hσ).2.1 τ hτ hirr htr
  have iso' := ((B.ops p m k σ hk hσ).2.2.2.2.1 τ iso).2.1
  exact H.iso p m .pcr k ν τ σ hk iso' hg

theorem polarisationChar_geo (B : Basic) (H : Hodge) (hk : IsFiniteOverRat k) (ι : Ql p ≃+* ℂ) (w : ℤ) {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter k η) :
    Geo .pcr k (fun _ => {w}) (chRep (PolarisationCharacter.polarisationChar ι w η)) := by
  obtain ⟨Nη, hNη, hFN, hη1⟩ := hη.2.1
  have hχr := PolarisationCharacter.polarisationChar_rep B ι w hη (F := k)
  have := (H.twist p).2 k Nη (-w) _ hNη hFN (CyclotomicCharIntegral.isRep_chRep_iff.1 hχr).1 fun g hg => by
    rw [PolarisationCharacter.polarisationChar_val B, hη1 g hg]; simp
  simpa using this

theorem polarisationChar_cc (B : Basic) (ι : Ql p ≃+* ℂ) (w : ℤ) {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter k η) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) {g : AbsGaloisRat}
    (hg : g ∈ Gal k) : (PolarisationCharacter.polarisationChar ι w η (c * g * c) : Ql p) = PolarisationCharacter.polarisationChar ι w η g := by
  rw [PolarisationCharacter.polarisationChar_val B, PolarisationCharacter.polarisationChar_val B]
  have he : eps p (c * g * c) = eps p g := by
    have := StableSubspaceTransfer.eps_conj (p := p) B.ab c g; rwa [AlmostEverywhereUntwisting.cc_inv B hc] at this
  have hcP : c ∈ GalP k := Subgroup.mem_sup_right (Subgroup.subset_closure hc)
  have hgP : g ∈ GalP k := AlmostEverywhereUntwisting.gal_le k hg
  have h1 : η c * η c = 1 := by
    rw [← hη.1 c hcP c hcP, (B.cm.2.1 c hc).1, AlmostEverywhereUntwisting.sgn_one hη]
  have hη' : η (c * g * c) = η g := by
    rw [hη.1 _ ((GalP k).mul_mem hcP hgP) c hcP, hη.1 c hcP g hgP, mul_comm (η c) (η g), mul_assoc, h1, mul_one]
  rw [he, hη']

theorem polSum (B : Basic) (H : Hodge) (hk : Nice k) {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter k η)
    {ρ : Rep p n} (hρ : IsRep k ρ) (polarization_condition : PolTr k ι w η ρ) {μ : HTw p} (hnd : ∀ j, (μ j).Nodup)
    {I : Type} [Fintype I] {d : I → ℕ} {σ : ∀ i, Rep p (d i)} (hsum : IsSum (Gal k) ρ σ)
    (hσ : ∀ i, 0 < d i ∧ IsRep k (σ i) ∧ Irr k (σ i)) {ν : I → HTw p} (hgeo : ∀ i, Geo .pcr k (ν i) (σ i))
    (hν : ∀ j, ∑ i, ν i j = μ j) (hp : ∀ i c, IsComplexConjugationElement c → ∀ j, ν i (j.comp (c : Qb →+* Qb)) = (ν i j).map (w - ·))
    (x : I) : PolTr k ι w η (σ x) := by
  intro c hc
  have hfd := AlmostEverywhereUntwisting.nice_fin hk
  set χ := PolarisationCharacter.polarisationChar ι w η
  have hχr := PolarisationCharacter.polarisationChar_rep B ι w hη (F := k)
  have hmv := AlmostEverywhereUntwisting.cc_moves B hk hc
  have hcc : c * c = 1 := (B.cm.2.1 c hc).1
  have hcj : ∀ i, IsRep k (conjugateRep c (σ i)) ∧ Irr k (conjugateRep c (σ i)) := fun i => by
    have h := (B.ops p (d i) k (σ i) hfd (hσ i).2.1).2.2.2.1 c k hmv
    exact ⟨h.1, h.2.1 (hσ i).2.2⟩
  have hdex : ∀ i, ∃ τ, IsDual (Gal k) (conjugateRep c (σ i)) τ := fun i => (B.ops p (d i) k _ hfd (hcj i).1).2.1.1
  choose τ hτ using hdex
  have hτp : ∀ i, IsRep k (τ i) ∧ (∀ g ∈ Gal k, trc (τ i) g = trc (conjugateRep c (σ i)) g⁻¹) ∧ Irr k (τ i) := fun i => by
    have h := (B.ops p (d i) k _ hfd (hcj i).1).2.1.2 (τ i) (hτ i)
    exact ⟨h.1, h.2.1, h.2.2.1 (hcj i).2⟩
  have htw : ∀ i, IsRep k (twRep χ (τ i)) ∧ (∀ g, trc (twRep χ (τ i)) g = χ g * trc (τ i) g) ∧
      Irr k (twRep χ (τ i)) := fun i => by
    have h := (B.ops p (d i) k (τ i) hfd (hτp i).1).2.2.1 χ hχr
    exact ⟨h.1, h.2.2.1, h.2.2.2.1 (hτp i).2.2⟩
  have htr'' : ∀ i, ∀ g ∈ Gal k, trc (twRep χ (τ i)) g = χ g * trc (σ i) (c * g⁻¹ * c) := by
    intro i g hg
    rw [(htw i).2.1, (hτp i).2.1 g hg]
    simp [trc, conjugateRep, AlmostEverywhereUntwisting.cc_inv B hc]
  have hsumtr := fun g hg => (((B.bn p n k ρ hfd hρ).2.2.2.2 I d σ hsum).2.2.1 g hg).1
  have hall : ∀ g ∈ Gal k, ∑ i, trc (σ i) g = ∑ i, trc (twRep χ (τ i)) g := by
    intro g hg
    have hg' : c * g⁻¹ * c ∈ Gal k := AlmostEverywhereUntwisting.cc_mem B hk hc (inv_mem hg)
    rw [Finset.sum_congr rfl fun i _ => htr'' i g hg, ← Finset.mul_sum, ← hsumtr _ hg', ← hsumtr g hg,
      polarization_condition c hc g⁻¹ (inv_mem hg), inv_inv, PolarisationCharacter.polarisationChar_val B, AlmostEverywhereUntwisting.eps_inv B,
      AlmostEverywhereUntwisting.sgn_inv hη (AlmostEverywhereUntwisting.gal_le k hg)]
    have h1 : eps p g ≠ 0 := AlmostEverywhereUntwisting.eps_ne B g
    have h2 : ι.symm (η g : ℂ) ≠ 0 := (map_ne_zero ι.symm).2 (η g).ne_zero
    simp only [Units.val_inv_eq_inv_val, map_inv₀, inv_zpow', neg_neg]
    field_simp
    rw [mul_assoc, ← zpow_add₀ h1]; simp
  obtain ⟨i, hdi, htri⟩ := (B.jh p k I I d d σ (fun i => twRep χ (τ i)) hfd (fun i => ⟨(hσ i).1, (hσ i).2.1⟩)
    (fun i => ⟨(hσ i).1, (htw i).1, (htw i).2.2⟩) hall).2 le_rfl x
  have hg'' : Geo .pcr k (ν x) (twRep χ (τ x)) := by
    have hc1 := H.conj p (d x) .pcr k k c (ν x) (σ x) hfd hfd hmv (hgeo x)
    have hd1 := H.dual p (d x) .pcr k _ (conjugateRep c (σ x)) (τ x) hfd (hτ x) hc1
    have ht1 := (H.twist p).1 (d x) .pcr k _ (fun _ => w) χ (τ x) hfd (polarisationChar_geo B H hfd ι w hη) hd1
    have e : (fun j => ((ν x (j.comp (c : Qb →+* Qb))).map (-·)).map (· + w)) = ν x := by
      funext j
      rw [hp x c hc j, Multiset.map_map, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (ν x j)]
      congr 1; funext m; simp
    rw [e] at ht1
    exact ht1
  have hgi : Geo .pcr k (ν x) (σ i) := geometric_of_trace_eq B H hfd hdi (hσ i).2.1 (hσ i).2.2 (htw x).1 hg'' htri
  have e := (H.uniq p (d i) .pcr .pcr k (ν i) (ν x) (σ i) hfd (hgeo i) hgi).1
  let j0 : Qb →+* Ql p := (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom
  have hne : ν i j0 ≠ 0 := by
    intro h0; have := (hgeo i).card j0; rw [h0] at this; simp at this; have := (hσ i).1; omega
  have hix : i = x := PolarisedWeightSummands.idx_eq (fun i => ν i j0) (by rw [hν]; exact hnd j0) hne (congrFun e j0)
  subst hix
  intro g hg
  have hcg := AlmostEverywhereUntwisting.cc_mem B hk hc hg
  have hinv : c * (c * g * c)⁻¹ * c = g⁻¹ := by
    have hci : c⁻¹ = c := AlmostEverywhereUntwisting.cc_inv B hc
    have e1 : (c * g * c)⁻¹ = c * g⁻¹ * c := by rw [mul_inv_rev, mul_inv_rev, hci, mul_assoc]
    rw [e1]
    calc c * (c * g⁻¹ * c) * c = (c * c) * g⁻¹ * (c * c) := by simp only [mul_assoc]
      _ = g⁻¹ := by rw [hcc, one_mul, mul_one]
  rw [htri _ hcg, htr'' i _ hcg, hinv, polarisationChar_cc B ι w hη hc hg, PolarisationCharacter.polarisationChar_val B]

end PolarisedSummands
end NonPolarizableAndCovers
end
end
section
open DworkFamily.St
namespace NonPolarizableAndCovers.HeckeCharacterWeights
open RegularReciprocity RegularReciprocity.St
variable {p : ℕ} [Fact p.Prime]

theorem conj_ent (X : GL (Fin 1) (Ql p)) (c : (Ql p)ˣ) :
    (X * Matrix.GeneralLinearGroup.scalar (Fin 1) c * X⁻¹ : GL (Fin 1) (Ql p)).val 0 0 = c := by
  have h : (X : Matrix (Fin 1) (Fin 1) (Ql p)) 0 0 ≠ 0 := by
    have := (Matrix.GeneralLinearGroup.det X).ne_zero
    rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one] at this
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply]
  rw [mul_comm ((X : Matrix (Fin 1) (Fin 1) (Ql p)) 0 0), mul_assoc, mul_inv_cancel₀ h, mul_one]

theorem lat_step {K : Fld} (f : IsFiniteOverRat K) {μ : HTw p} {θ : AbsGaloisRat → (Ql p)ˣ} (g : Geo .dR K μ (chRep θ)) :
    ∃ r : AutomorphyLiftingStatement.Rep 1 (AutomorphyLiftingStatement.Ol p), AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal K) r ∧ (∀ x ∈ Gal K, (AutomorphyLiftingStatement.gen r x).val 0 0 = θ x) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights 1 p K P r μ := by
  obtain ⟨X, r, e⟩ := DworkFamily.T.lat p 1 K f (chRep θ) g.rep
  have hr := DeRhamCharPotCrystalline.rep_of e g.rep
  refine ⟨r, hr, fun x hx => by rw [e x hx]; exact conj_ent X (θ x), fun P hP hp => ?_⟩
  exact ⟨⟨f, hP, hp, fun a ha b hb => hr.1 a ha.2 b hb.2, hr.2.mono inf_le_right⟩, fun j hj =>
      (PadicHodgeComparison.loc_move (PadicHodgeComparison.ctx p) (X := X) (PadicHodgeComparison.open_loc (PadicHodgeComparison.ctx p) K hj f) le_rfl (fun γ hγ =>
        e _ (PadicHodgeComparison.mem_locR.1 hγ).2)).2.2 (μ j) ((g.loc P hP hp).2 j hj)⟩

theorem exists_algebraic_heckeCharacter_of_deRham {K : Fld} [NumberField K] (ι : Ql p ≃+* ℂ) {r : AutomorphyLiftingStatement.Rep 1 (AutomorphyLiftingStatement.Ol p)} (hr : AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal K) r)
    (hd : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ M, PadicHodge.deRhamWithHodgeTateWeights 1 p K P r M) :
    ∃ (η : AutomorphicRepresentationsGL.Hecke K) (b : (K →+* ℂ) → ℤ), LocalCoefficients.Lift.IsAlgebraicHeckeCharOf ι (LocalCoefficients.Lift.c1 (AutomorphyLiftingStatement.gen r)) η b := by
  have h := LocalCoefficients.Lift.c1_chr hr
  exact LocalCoefficients.Lift.exists_algebraicHeckeChar ι h (LocalCoefficients.Lift.HodgeTateCharacter.la h (LocalCoefficients.Lift.hodgeTateCharacter_of_deRham hd))

theorem exists_pure_weights_deRham_char {K : Fld} (f : IsFiniteOverRat K) {a : (Qb →+* Ql p) → ℤ} {θ : AbsGaloisRat → (Ql p)ˣ}
    (g : Geo .dR K (fun j => {a j}) (chRep θ)) (ι : Ql p ≃+* ℂ) :
    ∃ (b : (K →+* ℂ) → ℤ) (w : ℤ), (∀ τ, b τ + b (NumberField.ComplexEmbedding.conjugate τ) = w) ∧
      ∀ j, a j = b (ι.toRingHom.comp (j.comp (algebraMap K Qb))) := by
  have : NumberField K := ⟨⟩
  obtain ⟨r, hr, -, hd⟩ := lat_step f g
  obtain ⟨η, b, h⟩ := exists_algebraic_heckeCharacter_of_deRham ι hr fun P hP hp => ⟨_, hd P hP hp⟩
  obtain ⟨w, hw⟩ := h.pureWeight
  refine ⟨b, w, hw, fun j => ?_⟩
  obtain ⟨ν', v⟩ := LocalCoefficients.rChar η (fun τ => b τ) (LocalCoefficients.alg_of_wt h.wt) ι
  have u := LocalCoefficients.Gal.rc_uniq h.rc v.rc
  obtain ⟨P, hj⟩ := PadicHodge.exists_P j
  have hp := LarsenPink.Ind.mem hj
  have d1 := (LocalCoefficients.rChar_at_l v P hj.max hp).1
  have d2 := hd P hj.max hp
  have t := (PadicHodgeComparison.loc_move (PadicHodgeComparison.ctx p) (X := 1) (PadicHodgeComparison.open_loc (PadicHodgeComparison.ctx p) K hj f) le_rfl
     (ρ := PadicHodge.localPullbackRep j (WeilDeligneTheory.r1 ν')) (ρ' := PadicHodge.localPullbackRep j r) (fun γ hγ => ?_)).2.2 _ (d1.2 j hj)
  · have := PadicHodge.HasHT.uniq t.2 (d2.2 j hj).2
    simpa using this.symm
  · simp only [one_mul, inv_one, mul_one]
    apply LocalCoefficients.Lift.c1_ext
    show (AutomorphyLiftingStatement.gen r _).val 0 0 = (AutomorphyLiftingStatement.gen (WeilDeligneTheory.r1 ν') _).val 0 0
    rw [LocalCoefficients.Gal.gen_r1]; exact u _ (PadicHodgeComparison.mem_locR.1 hγ).2

end NonPolarizableAndCovers.HeckeCharacterWeights
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace ConjugateWeightsPolarised
open RegularReciprocity RegularReciprocity.St

variable {p n : ℕ} [Fact p.Prime]

theorem polarisationChar_cc (B : Basic) {F : Fld} {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} (hη : IsConstantSignCharacter F η) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c)
    {g : AbsGaloisRat} (hg : g ∈ Gal F) : (PolarisationCharacter.polarisationChar ι w η (c * g * c) : Ql p) = PolarisationCharacter.polarisationChar ι w η g := by
  have hcP : c ∈ GalP F := Subgroup.mem_sup_right (Subgroup.subset_closure hc)
  have hgP : g ∈ GalP F := AlmostEverywhereUntwisting.gal_le F hg
  have hcc : c * c = 1 := (B.cm.2.1 c hc).1
  have e1 : eps p (c * g * c) = eps p g := by
    simp [AlmostEverywhereUntwisting.eps_mul B, B.cm.2.2.2.1 p c hc]
  have h1 : η (c * c) = η c * η c := hη.1 c hcP c hcP
  have h11 : η 1 = 1 := by
    have := hη.1 1 (one_mem _) 1 (one_mem _); simp at this
    exact this
  have e2 : η (c * g * c) = η g := by
    rw [hη.1 _ (mul_mem hcP hgP) c hcP, hη.1 c hcP g hgP]
    calc η c * η g * η c = η g * (η c * η c) := by rw [mul_right_comm, mul_comm]
      _ = η g := by rw [← h1, hcc, h11, mul_one]
  rw [PolarisationCharacter.polarisationChar_val B, PolarisationCharacter.polarisationChar_val B, e1, e2]

theorem mat_id (M Mi Xv Xi : Matrix (Fin n) (Fin n) (Ql p)) (a : Ql p) (h1 : Mi * M = 1) (h2 : Xi * Xv = 1) :
    Mᵀ * Xi * (Xv * (a • Miᵀ) * Xi) = a • Xi := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  calc Mᵀ * Xi * (Xv * Miᵀ * Xi) = Mᵀ * (Xi * Xv) * Miᵀ * Xi := by simp only [Matrix.mul_assoc]
    _ = Xi := by rw [h2, Matrix.mul_one, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul]

theorem scal_mul (u : (Ql p)ˣ) (N : Matrix (Fin n) (Fin n) (Ql p)) :
    (Matrix.GeneralLinearGroup.scalar (Fin n) u).val * N = (u : Ql p) • N := by
  ext i k; simp [Matrix.diagonal_mul]

theorem polAny_of (B : Basic) {F : Fld} (hF : Nice F) {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} {ρ : Rep p n}
    (hρ : IsRep F ρ) (hs : IsSemisimpleOver F ρ) (hη : IsConstantSignCharacter F η) (polarization_condition : PolTr F ι w η ρ) : PolAny F ρ := by
  have hfin := AlmostEverywhereUntwisting.nice_fin hF
  obtain ⟨τ, hd⟩ := (B.ops p n F ρ hfin hρ).2.1.1
  refine ⟨fun g => (PolarisationCharacter.polarisationChar ι w η g : Ql p), fun c hc => ⟨fun g hg => polarisationChar_cc B hη hc hg, ?_⟩⟩
  obtain ⟨X, hX⟩ := PolarisationCharacter.polIso B hF hρ hs hη polarization_condition hd hc
  refine ⟨X⁻¹, fun g hg => ?_⟩
  have e : ((X * twRep (PolarisationCharacter.polarisationChar ι w η) τ g * X⁻¹ : GL (Fin n) (Ql p)) : Matrix (Fin n) (Fin n) (Ql p)) =
      X.val * ((PolarisationCharacter.polarisationChar ι w η g : Ql p) • (ρ g)⁻¹.valᵀ) * X⁻¹.val := by
    rw [Units.val_mul, Units.val_mul, twRep, Units.val_mul, scal_mul, hd g hg]
  rw [hX g hg, e]
  exact mat_id _ _ _ _ _ (Units.inv_mul (ρ g)) (Units.inv_mul X)

theorem wt_conj (B : Basic) (H : Hodge) {F : Fld} (hF : Nice F) {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} {μ : HTw p}
    {ρ : Rep p n} (hgeo : Geo .pcr F μ ρ) (hs : IsSemisimpleOver F ρ) (hη : IsConstantSignCharacter F η) (polarization_condition : PolTr F ι w η ρ) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) :
    ∀ j, μ (j.comp (c : Qb →+* Qb)) = (μ j).map (fun m => -m + w) := by
  have hfin := AlmostEverywhereUntwisting.nice_fin hF
  have hρ := hgeo.rep
  obtain ⟨τ, hd⟩ := (B.ops p n F ρ hfin hρ).2.1.1
  obtain ⟨X, hX⟩ := PolarisationCharacter.polIso B hF hρ hs hη polarization_condition hd hc
  obtain ⟨N, hN, hFN, hNη⟩ := hη.2.1
  have hmul : ∀ a ∈ Gal F, ∀ b ∈ Gal F, PolarisationCharacter.polarisationChar ι w η (a * b) = PolarisationCharacter.polarisationChar ι w η a * PolarisationCharacter.polarisationChar ι w η b :=
    fun a ha b hb => Units.ext (by
      simp only [Units.val_mul, PolarisationCharacter.polarisationChar_val B, AlmostEverywhereUntwisting.eps_mul B, mul_zpow,
        hη.1 a (AlmostEverywhereUntwisting.gal_le F ha) b (AlmostEverywhereUntwisting.gal_le F hb), Units.val_mul, map_mul]
      ring)
  have hval : ∀ g ∈ Gal N, (PolarisationCharacter.polarisationChar ι w η g : Ql p) = eps p g ^ (-w) := fun g hg => by
    rw [PolarisationCharacter.polarisationChar_val B, hNη g hg]; simp
  have gχ := (H.twist p).2 F N (-w) _ hN hFN hmul hval
  have gχ' : Geo .pcr F (fun _ => {w}) (chRep (PolarisationCharacter.polarisationChar ι w η)) := by simpa using gχ
  have gτ := H.dual p n .pcr F μ ρ τ hfin hd hgeo
  have gt := (H.twist p).1 n .pcr F _ (fun _ => w) _ τ hfin gχ' gτ
  have gc := H.conj p n .pcr F F c μ ρ hfin hfin (AlmostEverywhereUntwisting.cc_moves B hF hc) hgeo
  have hiso : Iso F (twRep (PolarisationCharacter.polarisationChar ι w η) τ) (conjugateRep c ρ) :=
    ⟨X, fun g hg => by rw [← hX g hg]; simp [conjugateRep, AlmostEverywhereUntwisting.cc_inv B hc]⟩
  have gi := H.iso p n .pcr F _ _ _ hfin hiso gt
  have hu := (H.uniq p n .pcr .pcr F _ _ _ hfin gc gi).1
  intro j
  have := congrFun hu j
  rw [this, Multiset.map_map]
  rfl

theorem nodup_conj (B : Basic) (H : Hodge) {F : Fld} (hF : Nice F) {ι : Ql p ≃+* ℂ} {w : ℤ} {η : AbsGaloisRat → ℂˣ} {μ : HTw p}
    {ρ : Rep p n} (hgeo : Geo .pcr F μ ρ) (hs : IsSemisimpleOver F ρ) (hη : IsConstantSignCharacter F η) (polarization_condition : PolTr F ι w η ρ) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c)
    (j : Qb →+* Ql p) (h : (μ (j.comp (c : Qb →+* Qb))).Nodup) : (μ j).Nodup := by
  rw [wt_conj B H hF hgeo hs hη polarization_condition hc j] at h
  exact Multiset.Nodup.of_map _ h

end ConjugateWeightsPolarised
end NonPolarizableAndCovers
end
end
section
open scoped Matrix
noncomputable section
namespace NonPolarizableAndCovers
namespace SchurSignConjugation
open RegularReciprocity RegularReciprocity.St DworkFamily.St

variable {p n : ℕ} [Fact p.Prime]

theorem schur (ι : Ql p ≃+* ℂ) {K : Fld} {ρ : Rep p n} (hn : 0 < n) (hi : Irr K ρ)
    (M : Matrix (Fin n) (Fin n) (Ql p)) (hM : ∀ h ∈ Gal K, M * (ρ h).val = (ρ h).val * M) :
    ∃ a : Ql p, M = a • (1 : Matrix (Fin n) (Fin n) (Ql p)) := by
  have : IsAlgClosed (Ql p) := IsAlgClosed.of_ringEquiv _ _ ι.symm
  have : Nontrivial (Fin n → Ql p) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  refine ⟨a, ?_⟩
  let V := LinearMap.ker (Matrix.toLin' (M - a • 1))
  have hV : Stab K ρ V := by
    intro h hh v hv
    simp only [V, LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
    have e1 : (M - a • 1) * (ρ h).val = (ρ h).val * (M - a • 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hM h hh, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, e1, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rcases hi V hV with h | h
  · exfalso
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    have : v ∈ V := by
      have e2 := hv.apply_eq_smul
      rw [Matrix.toLin'_apply] at e2
      simp only [V, LinearMap.mem_ker, Matrix.toLin'_apply]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, e2, sub_self]
    rw [h, Submodule.mem_bot] at this
    exact hv.2 this
  · have : ∀ v, (M - a • 1) *ᵥ v = 0 := fun v => by
      have h3 : v ∈ V := h ▸ Submodule.mem_top
      have h4 := LinearMap.mem_ker.1 h3
      rwa [Matrix.toLin'_apply] at h4
    have e : M - a • 1 = 0 := by
      ext i j
      have := congrFun (this (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using this
    exact sub_eq_zero.1 e


theorem comm_of {A Ai R X Xi Y : Matrix (Fin n) (Fin n) (Ql p)} {z : Ql p} (hA : Ai * A = 1) (hX : Xi * X = 1)
    (h1 : A * X * R = z • X) (h2 : A * Y * R = z • Y) : Xi * Y * R = R * (Xi * Y) := by
  have e1 : Xi * Y * R = z • (Xi * Ai * Y) := by
    have : Xi * Y * R = Xi * Ai * (A * Y * R) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Ai A, hA, Matrix.one_mul]
    rw [this, h2, Matrix.mul_smul]
  have e2 : R = Xi * Ai * (A * X * R) := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Ai A, hA, Matrix.one_mul, ← Matrix.mul_assoc Xi X, hX, Matrix.one_mul]
  have e3 : R * (Xi * Y) = z • (Xi * Ai * Y) := by
    conv_lhs => rw [e2, h1]
    rw [Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc X Xi]
    rw [mul_eq_one_comm.1 hX, Matrix.one_mul]
  rw [e1, e3]

theorem inv_transpose_mul_transpose (A : GL (Fin n) (Ql p)) : (A⁻¹).valᵀ * A.valᵀ = 1 := by
  rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]

theorem sign_of (B : Basic) (ι : Ql p ≃+* ℂ) {K : Fld} (hK : Nice K) (hn : 0 < n) {ρ : Rep p n} (hi : Irr K ρ)
    {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) {χ : AbsGaloisRat → Ql p} (hχ : ∀ g ∈ Gal K, χ (c * g * c) = χ g) (X : GL (Fin n) (Ql p))
    (hX : ∀ g ∈ Gal K, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = χ g • X.val) :
    ∃ s : Ql p, (s = 1 ∨ s = -1) ∧ X.valᵀ = s • X.val := by
  have cc : c * c = 1 := (B.cm.2.1 c hc).1
  have cg : ∀ g, c * (c * g * c) * c = g := fun g => by
    rw [← mul_assoc, ← mul_assoc, cc, one_mul, mul_assoc, cc, mul_one]
  have hT : ∀ g ∈ Gal K, (ρ g).valᵀ * X.valᵀ * (ρ (c * g * c)).val = χ g • X.valᵀ := by
    intro g hg
    have h' := hX _ (AlmostEverywhereUntwisting.cc_mem B hK hc hg)
    rw [cg, hχ g hg] at h'
    have := congrArg Matrix.transpose h'
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul] at this
    rw [Matrix.mul_assoc]; exact this
  have hXi : X⁻¹.val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  obtain ⟨a, ha⟩ := schur ι hn hi (X⁻¹.val * X.valᵀ) fun h hh => by
    have hg := AlmostEverywhereUntwisting.cc_mem B hK hc hh
    have e := cg h
    refine comm_of (z := χ (c * h * c)) (inv_transpose_mul_transpose (ρ (c * h * c))) hXi ?_ ?_
    · have := hX _ hg; rwa [e] at this
    · have := hT _ hg; rwa [e] at this
  have hs : X.valᵀ = a • X.val := by
    have : X.val * (X⁻¹.val * X.valᵀ) = X.valᵀ := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    rw [← this, ha, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨a, ?_, hs⟩
  have h2 : X.val = (a * a) • X.val := by
    have := congrArg Matrix.transpose hs
    rw [Matrix.transpose_transpose, Matrix.transpose_smul, hs, smul_smul] at this
    exact this
  have h3 : ((a * a - 1) • (1 : Matrix (Fin n) (Fin n) (Ql p))) = 0 := by
    have : (a * a - 1) • X.val = 0 := by rw [sub_smul, ← h2, one_smul, sub_self]
    have := congrArg (X⁻¹.val * ·) this
    simp only [Matrix.mul_smul, hXi, Matrix.mul_zero] at this
    exact this
  have h4 : a * a - 1 = 0 := by
    have := congrFun (congrFun h3 ⟨0, hn⟩) ⟨0, hn⟩
    simpa using this
  have h5 : (a - 1) * (a + 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.1 h5 with h | h
  · left; linear_combination h
  · right; linear_combination h

theorem move_cc (B : Basic) {K : Fld} (hK : Nice K) {ρ : Rep p n} (hr : IsRep K ρ) {c c' : AbsGaloisRat} (hc : IsComplexConjugationElement c)
    (hc' : IsComplexConjugationElement c') {χ : AbsGaloisRat → Ql p} (hχ : χ (c * c') = 1) (s : Ql p) (X : GL (Fin n) (Ql p)) (hs : X.valᵀ = s • X.val)
    (hX : ∀ g ∈ Gal K, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = χ g • X.val) :
    ∃ X' : GL (Fin n) (Ql p), X'.valᵀ = s • X'.val ∧
      ∀ g ∈ Gal K, (ρ g).valᵀ * X'.val * (ρ (c' * g * c')).val = χ g • X'.val := by
  have cc : c * c = 1 := (B.cm.2.1 c hc).1
  have cc' : c' * c' = 1 := (B.cm.2.1 c' hc').1
  have hh : c * c' ∈ Gal K := (B.cm.2.2.2.2 K (AlmostEverywhereUntwisting.nice_fin hK)).1.1 hK c c' hc hc'
  set h := c * c' with hdef
  have ri : ρ h⁻¹ = (ρ h)⁻¹ := by rw [AlmostEverywhereUntwisting.rep_inv hr hh, inv_inv]
  have hinv : h⁻¹ = c' * c := by
    rw [hdef, mul_inv_rev, AlmostEverywhereUntwisting.cc_inv B hc, AlmostEverywhereUntwisting.cc_inv B hc']
  have e1 : ∀ g, c' * g * c' = h⁻¹ * (c * g * c) * h := fun g => by
    rw [hinv, hdef]
    simp only [← mul_assoc]
    rw [mul_assoc c' c c, cc, mul_one, mul_assoc c' g c, mul_assoc c' (g * c) c, mul_assoc g c c, cc, mul_one]
  have e2 : c * h * c = h⁻¹ := by
    rw [hinv, hdef, ← mul_assoc, cc, one_mul]
  have eh : ∀ g ∈ Gal K, ρ (c' * g * c') = (ρ h)⁻¹ * ρ (c * g * c) * ρ h := fun g hg => by
    rw [e1, hr.1 _ (mul_mem (inv_mem hh) (AlmostEverywhereUntwisting.cc_mem B hK hc hg)) _ hh,
      hr.1 _ (inv_mem hh) _ (AlmostEverywhereUntwisting.cc_mem B hK hc hg), ri]
  have key : (ρ h).valᵀ * X.val = X.val * (ρ h).val := by
    have := hX h hh
    rw [e2, ri, hχ, one_smul] at this
    conv_rhs => rw [← this]
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  refine ⟨X * ρ h, ?_, fun g hg => ?_⟩
  · rw [Units.val_mul, Matrix.transpose_mul, hs, Matrix.mul_smul, key]
  · rw [eh g hg]
    have : ((X * ρ h : GL (Fin n) (Ql p)) : Matrix (Fin n) (Fin n) (Ql p)) * ((ρ h)⁻¹ * ρ (c * g * c) * ρ h).val =
        X.val * (ρ (c * g * c)).val * (ρ h).val := by
      rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul]; congr 1; group
    rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hX g hg, Matrix.smul_mul, Units.val_mul]

end SchurSignConjugation
end NonPolarizableAndCovers
end
end
section
open scoped NumberField
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NonPolarizableAndCovers
namespace HeckeFrobeniusAbsoluteValue
open AutomorphicRepresentationsGL WeilDeligneTheory DworkFamily.St

variable {p : ℕ} [Fact p.Prime]

theorem absFrob {K : CharactersWithLocalConditions.Fld} [NumberField K] (ι : Ql p ≃+* ℂ) (η : Hecke K) (ν : AbsGaloisRat → Ql p)
    (hrc : IsGaloisCharacterOfHecke ι η ν) {r : ℝ} (hr : ∀ x, ‖(η.χ x : ℂ)‖ = abI x ^ r) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (p : Zb) ∉ P) {f : AbsGaloisRat} (hf : CharactersWithLocalConditions.IsFrob K P f) :
    ‖ι (ν f⁻¹)‖ = (DworkFamily.St.qN K P : ℝ) ^ (-r) := by
  have m : f⁻¹ ∈ (ptk K P hP).W := inv_mem (mem_weilGroup_of_isFrob hf)
  rw [hrc.2 P hP hl ⟨_, m⟩, Hecke.loc_apply, hr, show abI _ = _ from La.abs_W LocalCoefficients.wlf.rc (ptk K P hP) ⟨_, m⟩]
  have := hP
  have d : deg K P f⁻¹ = -1 := by rw [deg_inv (mem_weilGroup_of_isFrob hf), deg_frob hf]
  show ((qN K P : ℝ) ^ deg K P f⁻¹) ^ r = _
  rw [d, zpow_neg_one, Real.inv_rpow (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]

theorem emb_ne (K : CharactersWithLocalConditions.Fld) [NumberField K] : Nonempty (K →+* ℂ) :=
  ⟨(IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := K)).toRingHom⟩

theorem r_of {K : CharactersWithLocalConditions.Fld} [NumberField K] {ι : Ql p ≃+* ℂ} {ν : AbsGaloisRat → Ql p} {η : Hecke K} {b : (K →+* ℂ) → ℤ}
    (h : LocalCoefficients.Lift.IsAlgebraicHeckeCharOf ι ν η b) {w : ℤ} (hw : ∀ τ, b τ + b (NumberField.ComplexEmbedding.conjugate τ) = w) {r : ℝ}
    (hr : ∀ x, ‖(η.χ x : ℂ)‖ = abI x ^ r) : r = -(w : ℝ) / 2 := by
  obtain ⟨τ⟩ := emb_ne K
  have := LocalCoefficients.Gal.alg_abs η (LocalCoefficients.alg_of_wt h.wt) hr τ
  rw [hw τ] at this
  linarith

theorem sqrt_pow (q : ℕ) (w : ℤ) : (q : ℝ) ^ (-(-(w : ℝ) / 2)) = Real.sqrt q ^ w := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1; ring

end HeckeFrobeniusAbsoluteValue
end NonPolarizableAndCovers
end
end
section
open DworkFamily.St
set_option backward.isDefEq.respectTransparency false
namespace NonPolarizableAndCovers
namespace HeckeCharacterPurity
open RegularReciprocity RegularReciprocity.St
variable {p : ℕ} [Fact p.Prime]

theorem deRham_character_weights_frobenius_norm {K : Fld} (f : IsFiniteOverRat K) {a : (Qb →+* Ql p) → ℤ} {θ : AbsGaloisRat → (Ql p)ˣ}
    (g : Geo .dR K (fun j => {a j}) (chRep θ)) (ι : Ql p ≃+* ℂ) :
    ∃ (b : (K →+* ℂ) → ℤ) (w : ℤ), (∀ τ, b τ + b (NumberField.ComplexEmbedding.conjugate τ) = w) ∧
      (∀ j, a j = b (ι.toRingHom.comp (j.comp (algebraMap K Qb)))) ∧
      AEv fun P => ∀ f', IsFrob K P f' → ‖ι (θ f'⁻¹ : Ql p)‖ = Real.sqrt (qN K P) ^ w := by
  have : NumberField K := ⟨⟩
  obtain ⟨r, hr, hθ, hd⟩ := HeckeCharacterWeights.lat_step f g
  obtain ⟨η, b, h⟩ := HeckeCharacterWeights.exists_algebraic_heckeCharacter_of_deRham ι hr fun P hP hp => ⟨_, hd P hP hp⟩
  obtain ⟨w, hw⟩ := h.pureWeight
  refine ⟨b, w, hw, fun j => ?_, ?_⟩
  · obtain ⟨ν', v⟩ := LocalCoefficients.rChar η (fun τ => b τ) (LocalCoefficients.alg_of_wt h.wt) ι
    have u := LocalCoefficients.Gal.rc_uniq h.rc v.rc
    obtain ⟨P, hj⟩ := PadicHodge.exists_P j
    have hp := LarsenPink.Ind.mem hj
    have d1 := (LocalCoefficients.rChar_at_l v P hj.max hp).1
    have d2 := hd P hj.max hp
    have t := (PadicHodgeComparison.loc_move (PadicHodgeComparison.ctx p) (X := 1) (PadicHodgeComparison.open_loc (PadicHodgeComparison.ctx p) K hj f) le_rfl
       (ρ := PadicHodge.localPullbackRep j (WeilDeligneTheory.r1 ν')) (ρ' := PadicHodge.localPullbackRep j r) (fun γ hγ => ?_)).2.2 _ (d1.2 j hj)
    · have := PadicHodge.HasHT.uniq t.2 (d2.2 j hj).2
      simpa using this.symm
    · simp only [one_mul, inv_one, mul_one]
      apply LocalCoefficients.Lift.c1_ext
      show (AutomorphyLiftingStatement.gen r _).val 0 0 = (AutomorphyLiftingStatement.gen (WeilDeligneTheory.r1 ν') _).val 0 0
      rw [LocalCoefficients.Gal.gen_r1]; exact u _ (PadicHodgeComparison.mem_locR.1 hγ).2
  · obtain ⟨ra, hra⟩ := ((LocalCoefficients.habs K).2 η).1
    have e := HeckeFrobeniusAbsoluteValue.r_of h hw hra
    refine AlmostEverywhereUntwisting.ae_mono (AlmostEverywhereUntwisting.ae_off p) fun P hP hl f' hf' => ?_
    have m := HeckeFrobeniusAbsoluteValue.absFrob ι η _ h.rc hra hP (hl Fact.out) hf'
    have e2 : LocalCoefficients.Lift.c1 (AutomorphyLiftingStatement.gen r) f'⁻¹ = θ f'⁻¹ := hθ _ (inv_mem hf'.1)
    rw [e2, e, HeckeFrobeniusAbsoluteValue.sqrt_pow] at m
    exact m

end HeckeCharacterPurity
end NonPolarizableAndCovers
end
