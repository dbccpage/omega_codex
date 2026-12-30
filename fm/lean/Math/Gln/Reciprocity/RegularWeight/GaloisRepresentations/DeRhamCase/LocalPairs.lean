import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.LocalStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.EllipticMonodromy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamPotentialAutomorphy.JordanTypeAtP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.FrameRestriction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.BigImageConjugation
section

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace LocalPairFinSpecialisation

theorem localPairFin_of_pairLoc_aux {p : ℕ} [Fact p.Prime] (hP : SemistableCompatibility.I.T.PairLoc p) : LocalPairStatements.LocalPairFin p := by
  intro c N H X X' J J' u hc hN ⟨hop, hw, hk⟩
  obtain ⟨G₀, hG⟩ := hP N (Fin c) H X X' J J' u ⟨⟨0, hc⟩⟩ hN hop hw hk
  refine ⟨G₀, fun G hG0 hEv m A νA H' θ aθ δ₁ δ₂ δc₁ δc₂ μ μ' e ρ B R R' hS hNum => ?_⟩
  have h2 := hG G hG0 hEv m (Fin (2 * (c * N)))
  generalize hk1 : Fintype.card (Fin c × Fin (2 * (c * N))) = k at h2
  have hk1' : k = c * (2 * (c * N)) := by rw [← hk1, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  subst hk1'
  generalize hk2 : Fintype.card (Fin c) = c' at h2
  have hk2' : c' = c := by rw [← hk2, Fintype.card_fin]
  subst hk2'
  exact h2 A νA H' θ aθ δ₁ δ₂ δc₁ δc₂ μ μ' e ρ B R R' hS.le hS.op hS.cA hS.ht hS.ch hS.inv hS.c₁ hS.c₂
    (by rw [Fintype.card_fin]; ring) hS.grd hNum.1 hNum.2.1 hNum.2.2.1
    (fun γ => by have := hNum.2.2.2 γ; push_cast at this ⊢; exact this) hS.opp hS.bl hS.bl' hS.tn hS.tn'

end LocalPairFinSpecialisation
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace HodgeTateWeightTransfer
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F PadicHodge PH

variable {p : ℕ} [Fact p.Prime]

theorem mvH {n : ℕ} {H H' : Subgroup (Γ p)} {ρ : LRep p n} (le : H' ≤ H) (o : IsOpen (H' : Set (Γ p))) :
    (Crys H ρ → Crys H' ρ) ∧ (SSt H ρ → SSt H' ρ) ∧ (DeR H ρ → DeR H' ρ) ∧
    (IsHodgeTateLocal H ρ → ∀ γ M, HasHT H ρ γ M → HasHT H' ρ γ M) ∧ (IsIntegralRepOn H ρ → IsIntegralRepOn H' ρ) ∧
    ∀ J : Matrix (Fin n) (Fin n) ℤ, SemistableCompatibility.TyL J H ρ → SemistableCompatibility.TyL J H' ρ := by
  have h := (PadicHodge.local_admissibility_laws p).res n H H' ρ ρ 1 1 o (fun g hg => by simpa using le hg) (fun g _ => by simp)
  refine ⟨h.1, h.2.1, h.2.2.1, fun hH γ M hM => ?_, fun hI g hg => hI g (le hg), fun J hJ => ?_⟩
  · exact ((h.2.2.2.1 hH).2 γ M).1 (by simpa using hM)
  · exact LocalTypeEmbeddingTransfer.localType_of_conj 1 1 o (fun g hg => by simpa using le hg) (fun g _ => by simp) hJ

theorem htAll {n : ℕ} {K : Fld} {r : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} {P : Ideal Zb} {j : Qb →+* Ql p}
    (hdr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights n p K P r μ) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P)
    (hj : PadicHodge.Ind j P) : DeR (localGaloisComap j K P) (localPullbackRep j r) ∧ IsHodgeTateLocal (localGaloisComap j K P) (localPullbackRep j r) ∧
      ∀ γ : Γ p, HasHT (localGaloisComap j K P) (localPullbackRep j r) γ (μ ((γ : Qp p →+* Qp p).comp j)) := by
  obtain ⟨⟨fK, -, -, -⟩, hd⟩ := hdr P hP hp
  have hH := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (hd j hj).1
  refine ⟨(hd j hj).1, hH, fun γ => ?_⟩
  obtain ⟨P'', hm, hp'', hj''⟩ := (PadicHodge.trans p).ind ((γ : Qp p →+* Qp p).comp j)
  obtain ⟨-, hd''⟩ := hdr P'' hm hp''
  have o := LarsenPink.isOpen_localGaloisSubgroup hj'' K
  have e : ∀ g, res ((γ : Qp p →+* Qp p).comp j) g = res j (γ⁻¹ * g * γ) :=
    LarsenPink.res_conj (j := j) (j' := (γ : Qp p →+* Qp p).comp j) (fun x => rfl)
  have h := ((PadicHodge.local_admissibility_laws p).res n (localGaloisComap j K P) (localGaloisComap ((γ : Qp p →+* Qp p).comp j) K P'') (localPullbackRep j r)
    (localPullbackRep ((γ : Qp p →+* Qp p).comp j) r) 1 γ o (fun g hg => by
      rw [LarsenPink.mem_localGaloisSubgroup_iff hj, ← e]; exact (LarsenPink.mem_localGaloisSubgroup_iff hj'').1 hg)
    (fun g _ => by simp [PadicHodge.localPullbackRep, e])).2.2.2.1 hH
  have := (h.2 1 _).2 (hd'' _ hj'').2
  simpa using this

end HodgeTateWeightTransfer
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)

namespace SymPowerBlockMoveStatement
variable {p n : ℕ} [Fact p.Prime]

def MvS : Prop := In → ∀ (p n c s : ℕ) [Fact p.Prime] (K Y L M M₀ : Fld) (r : Rep n (Ol p)) (σ : Fin c → G)
  (B₀ : Finset ℕ) (k : Fin s → ℕ) (Ub : Fin (s + 1) → Set (Ideal Zb)) (Uw : Fin s → Set (Ideal Zb)),
  IsRep (Gal K) r → Ext K L Y → Ext K M Y → SplitFieldPair p L M σ B₀ → LabelledPlacesWithP r M₀ L M σ B₀ k Ub Uw → FiniteDimensional ℚ Y →
  ∃ Z : Fld, IsAvoidField L Z ∧ Y ≤ Z ∧ M ≤ Z ∧ ∀ Y' L' : Fld, Z ≤ Y' → Ext L L' Y' →
  ∃ σ' : Fin c → G, (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧ Ext K L' Y ∧ Ext K (M ⊔ L') Y ∧ SplitFieldPair p L' (M ⊔ L') σ' B₀ ∧
    LabelledPlacesWithP r M₀ L' (M ⊔ L') σ' B₀ k Ub Uw

end SymPowerBlockMoveStatement
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)

namespace SymPowerWeightInjectivity
variable {p n : ℕ} [Fact p.Prime]

theorem sum_inj {s : ℕ} (k : Fin s → ℕ) (g : Fin s → ℤ) (hpos : ∀ t, 0 < g t)
    (hg : ∀ t, ∑ u, (if u < t then (k u : ℤ) * g u else 0) < g t) (x y : ∀ t, Fin (k t + 1))
    (h : ∑ t, ((x t : ℕ) : ℤ) * g t = ∑ t, ((y t : ℕ) : ℤ) * g t) : x = y := by
  by_contra hne
  set d : Fin s → ℤ := fun u => ((x u : ℕ) : ℤ) - ((y u : ℕ) : ℤ) with hd
  have hd0 : ∑ u, d u * g u = 0 := by
    simp only [hd, sub_mul, Finset.sum_sub_distrib, h, sub_self]
  have hS : (Finset.univ.filter fun u => d u ≠ 0).Nonempty := by
    by_contra hem
    apply hne
    funext u
    apply Fin.ext
    have : d u = 0 := by
      by_contra hu
      exact hem ⟨u, by simp [hu]⟩
    simp only [hd] at this
    omega
  set t := (Finset.univ.filter fun u => d u ≠ 0).max' hS with ht
  have htm : d t ≠ 0 := by
    have := Finset.max'_mem _ hS
    simpa using this
  have hgt : ∀ u, t < u → d u = 0 := by
    intro u hu
    by_contra h'
    have : u ≤ t := Finset.le_max' _ u (by simp [h'])
    exact absurd hu (not_lt.2 this)
  have hsplit : ∀ u, d u * g u = (if u < t then d u * g u else 0) + (if u = t then d t * g t else 0) := by
    intro u
    rcases lt_trichotomy u t with h1 | h1 | h1
    · simp [h1, ne_of_lt h1]
    · subst h1; simp
    · simp [not_lt.2 (le_of_lt h1), ne_of_gt h1, hgt u h1]
  rw [Finset.sum_congr rfl fun u _ => hsplit u, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hd0
  simp only [Finset.mem_univ, if_true] at hd0
  set A := ∑ u, (if u < t then d u * g u else 0) with hA
  have hb : |A| ≤ ∑ u, (if u < t then (k u : ℤ) * g u else 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    by_cases hu : u < t
    · simp only [hu, if_true, abs_mul, abs_of_pos (hpos u)]
      apply mul_le_mul_of_nonneg_right _ (le_of_lt (hpos u))
      have h1 := (x u).2
      have h2 := (y u).2
      simp only [hd]
      rw [abs_le]; constructor <;> omega
    · simp [hu]
  have h1 : |A| < g t := lt_of_le_of_lt hb (hg t)
  have h2 : g t ≤ |d t * g t| := by
    rw [abs_mul, abs_of_pos (hpos t)]
    have : 1 ≤ |d t| := Int.one_le_abs htm
    nlinarith [hpos t]
  have h3 : |d t * g t| = |A| := by
    rw [show d t * g t = -A by linarith, abs_neg]
  linarith

theorem nodup_symmetricProductWeights {s : ℕ} (k : Fin s → ℕ) (a b : Fin s → ℤ) (hpos : ∀ t, 0 < b t - a t)
    (hg : ∀ t, ∑ u, (if u < t then (k u : ℤ) * (b u - a u) else 0) < b t - a t) (j : Qb →+* Ql p) :
    (symPowerProductWeights₂ (fun _ => 0) (fun t _ => a t) (fun t _ => b t) k j).Nodup := by
  have hv : ∀ x : (∀ t : Fin s, Fin (k t + 1)),
      (0 : ℤ) + ∑ t, (((k t : ℤ) - (x t : ℕ)) * a t + ((x t : ℕ) : ℤ) * b t) =
        ∑ t, (k t : ℤ) * a t + ∑ t, ((x t : ℕ) : ℤ) * (b t - a t) := by
    intro x
    rw [zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  show ((Finset.univ : Finset (∀ t : Fin s, Fin (k t + 1))).val.map _).Nodup
  refine Multiset.Nodup.map ?_ Finset.univ.nodup
  intro x y hxy
  simp only at hxy
  rw [hv x, hv y, add_right_inj] at hxy
  exact sum_inj k (fun t => b t - a t) hpos hg x y hxy

end SymPowerWeightInjectivity
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)

namespace SymPowerBlockFieldExtension
variable {p n : ℕ} [Fact p.Prime]

structure PS (ι : Ql p ≃+* ℂ) (K Y : Fld) (r : Rep n (Ol p)) (c s : ℕ) (M₀ : Fld) (B₀ : Finset ℕ) (k : Fin s → ℕ)
    (Ub : Fin (s + 1) → Set (Ideal Zb)) (Uw : Fin s → Set (Ideal Zb)) (ab bb : Fin (s + 1) → ℤ)
    (Yb : Fin (s + 1) → Rep 2 (Ol p)) (m : ℕ) (L M : Fld) [NumberField M] (σ : Fin c → G) : Prop where
  c1 : 1 < c
  extL : Ext K L Y
  extM : Ext K M Y
  fieldPairConditions : SplitFieldPair p L M σ B₀
  lab : LabelledPlacesWithP r M₀ L M σ B₀ k Ub Uw
  blk : ∀ t : Fin (s + 1), t.val < m → ∃ π, RankTwoBlockWithMonodromy ι M (Ub t) (ab t) (bb t) (Yb t) π
  gap : ∀ t : Fin (s + 1), t.val < m → 0 < bb t - ab t ∧
    ∑ u, (if u < t then (curveFirstExponents n k u : ℤ) * (bb u - ab u) else 0) < bb t - ab t
  sep : ∀ i i' (t t' : Fin (s + 1)), t.val < m → t'.val < m → (i, t) ≠ (i', t') →
    Sep M (cjR (σ i) (Yb t)) (cjR (σ i') (Yb t'))

theorem base (hI : In) (ι : Ql p ≃+* ℂ) {K Y : Fld} {r : Rep n (Ol p)} {c s : ℕ} {L M : Fld} {σ : Fin c → G}
    {B₀ : Finset ℕ} {k : Fin s → ℕ} {Ub : Fin (s + 1) → Set (Ideal Zb)} {Uw : Fin s → Set (Ideal Zb)}
    (hc : 1 < c) (h1 : Ext K L Y) (h2 : Ext K M Y) (hfl : SplitFieldPair p L M σ B₀) (hlab : LabelledPlacesWithP r M L M σ B₀ k Ub Uw) :
    ∃ (_ : NumberField M) (E : Rep 2 (Ol p)),
      PS ι K Y r c s M B₀ k Ub Uw (fun _ => 0) (fun _ => 1) (fun _ => E) 1 L M σ := by
  have := TowerNormalityConjugate.nf_of_fd hfl.fdM
  have hfd : FiniteDimensional ℚ M := hfl.fdM.1.fd
  obtain ⟨P₀, -, hp₀, h₀, -⟩ := hlab.sepE ⟨0, by omega⟩ ⟨1, hc⟩ (by simp [Fin.ext_iff])
  obtain ⟨E, π, hE⟩ := hI.ell p ι M (Ub 0) hfl.fdM hlab.plE ⟨_, h₀, FrameBase.nat_conj _ hp₀⟩
  refine ⟨inferInstance, E, ⟨hc, h1, h2, hfl, hlab, fun t ht => ?_, fun t ht => ?_, fun i i' t t' ht ht' h => ?_⟩⟩
  · have : t = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst this
    exact ⟨π, hE⟩
  · have : t = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst this
    refine ⟨by norm_num, ?_⟩
    simp
  · have e1 : t = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    have e2 : t' = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst e1 e2
    have hii : i ≠ i' := fun e => h (by rw [e])
    obtain ⟨P, hP, hp, hin, hout⟩ := hlab.sepE i i' hii
    have cj := fun j : Fin c => hI.old.conjugation_law p 2 M (σ j) E hfd (TowerNormalityConjugate.norm_of hfl.gal (hfl.cosetRepresentatives.1 j)) hE.aut.att.1
    have nz1 : InertiaImageInfinite M P (cjR (σ i) E) :=
      (DeRhamReciprocity.F.JordanTypeRanks.JordanTypeConjugation.nz_iff (TowerNormalityConjugate.norm_of hfl.gal (hfl.cosetRepresentatives.1 i)) E).1
        ((hE.nz _ (FrameBase.max_conj _ hP) (FrameBase.nat_conj _ hp)).2 hin)
    have nz2 : ¬ InertiaImageInfinite M P (cjR (σ i') E) := fun h' =>
      hout ((hE.nz _ (FrameBase.max_conj _ hP) (FrameBase.nat_conj _ hp)).1
        ((DeRhamReciprocity.F.JordanTypeRanks.JordanTypeConjugation.nz_iff (TowerNormalityConjugate.norm_of hfl.gal (hfl.cosetRepresentatives.1 i')) E).2 h'))
    exact ((hI.old.sepL hI.old.sharedTransfer.jd0 hI.old.sharedTransfer.jd1 hI.old.symA p M hfd).1 _ _ P (cj i).1 (cj i').1
      ((cj i).2.1 hE.big) ((cj i').2.1 hE.big) hP hp nz1 nz2).1

theorem exists_representatives_over_extension (hI : In) (hMv : SymPowerBlockMoveStatement.MvS) {ι : Ql p ≃+* ℂ} {K Y : Fld} {r : Rep n (Ol p)} {c s : ℕ} {M₀ : Fld}
    {B₀ : Finset ℕ} {k : Fin s → ℕ} {Ub : Fin (s + 1) → Set (Ideal Zb)} {Uw : Fin s → Set (Ideal Zb)}
    {ab bb : Fin (s + 1) → ℤ} {Yb : Fin (s + 1) → Rep 2 (Ol p)} {m : ℕ} {L M : Fld} [NumberField M] {σ : Fin c → G}
    (hr : IsRep (Gal K) r) (hY : FiniteDimensional ℚ Y) (hF : PS ι K Y r c s M₀ B₀ k Ub Uw ab bb Yb m L M σ) :
    ∃ Z : Fld, IsAvoidField L Z ∧ Y ≤ Z ∧ M ≤ Z ∧ ∀ (L' : Fld) [NumberField (M ⊔ L' : Fld)], Ext L L' Z →
      ∃ σ' : Fin c → G, (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧
        PS ι K Y r c s M₀ B₀ k Ub Uw ab bb Yb m L' (M ⊔ L') σ' := by
  obtain ⟨Z, hZ1, hZ2, hZ3, hZ⟩ := hMv hI p n c s K Y L M M₀ r σ B₀ k Ub Uw hr hF.extL hF.extM hF.fieldPairConditions hF.lab hY
  refine ⟨Z, hZ1, hZ2, hZ3, fun L' _ hL' => ?_⟩
  obtain ⟨σ', hσ, hK1, hK2, hfl, hlab⟩ := hZ Z L' le_rfl hL'
  have hle : M ≤ M ⊔ L' := le_sup_left
  have hfd : FiniteDimensional ℚ L' := hL'.fd.1.fd
  refine ⟨σ', hσ, ⟨hF.c1, hK1, hK2, hfl, hlab, fun t ht => ?_, hF.gap, fun i i' t t' ht ht' h => ?_⟩⟩
  · obtain ⟨π, hb⟩ := hF.blk t ht
    exact (hI.blkEx p ι).2 M (Ub t) (ab t) (bb t) (Yb t) π hF.fieldPairConditions.fdM hb (M ⊔ L') hfl.fdM hle
  · obtain ⟨π, hb⟩ := hF.blk t ht
    obtain ⟨π', hb'⟩ := hF.blk t' ht'
    exact FrameAscent₂.sep_up hI.old σ σ' _ _ i i' hF.fieldPairConditions.gal hF.fieldPairConditions.cosetRepresentatives.1 hσ hb.aut.att.1 hb'.aut.att.1 hfd
      (hF.sep i i' t t' ht ht' h)

end SymPowerBlockFieldExtension
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)

namespace SymPowerBlockCrossSeparation
variable {p n : ℕ} [Fact p.Prime]

theorem cross (hI : In) {L' N : Fld} [NumberField N] {c : ℕ} {σ' : Fin c → G} (hgal : GalOver L' N)
    (hrps : ∀ i, σ' i ∈ Gal L') (hfd : Fd N) {ι : Ql p ≃+* ℂ} {Un Ut : Set (Ideal Zb)} {a b a' b' C : ℤ}
    {Yn Yt : Rep 2 (Ol p)} {π π' : Cusp N (Fin 2)} (hn : RankTwoBlockWithMonodromy ι N Un a b Yn π) (ht : RankTwoBlockWithMonodromy ι N Ut a' b' Yt π')
    (ha : |a'| ≤ C) (hb : |b'| ≤ C) (hg : 2 * C < |a - b|) (i i' : Fin c) :
    Sep N (cjR (σ' i) Yn) (cjR (σ' i') Yt) ∧ Sep N (cjR (σ' i') Yt) (cjR (σ' i) Yn) := by
  have hfdQ : FiniteDimensional ℚ N := hfd.1.fd
  set y := (σ' i)⁻¹ * σ' i' with hy
  have hyL : y ∈ Gal L' := mul_mem (inv_mem (hrps i)) (hrps i')
  have nrm := TowerNormalityConjugate.norm_of hgal hyL
  have cjy := hI.old.conjugation_law p 2 N y Yt hfdQ nrm ht.aut.att.1
  have hdr := ((hI.drL p ι N hfd).1 2 Yt (fun _ => {a', b'}) ht.aut.att.1 ht.dr).2.2.2.2.1 y nrm
  have hun := FieldTowerConjugation.unramifiedAeConjStable_holds p 2 N y Yt nrm (TowerNormalityConjugate.unramified_ae_of_attached ht.aut.att)
  have hd := hI.dens p 2 N Yn (cjR y Yt) a b C _ hfd hn.aut.att.1 hn.big hn.dr cjy.1 hun
    (TowerNormalityConjugate.unramified_ae_of_attached hn.aut.att) hdr (fun j x hx => by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with hx | hx <;> rw [hx] <;> assumption) hg
  have hs := (hI.old.sepL hI.old.sharedTransfer.jd0 hI.old.sharedTransfer.jd1 hI.old.symA p N hfdQ).2.1 Yn (cjR y Yt) hn.aut.att.1
    cjy.1 hn.big (cjy.2.1 ht.big) hd
  have ci := hI.old.conjugation_law p 2 N (σ' i) Yn hfdQ (TowerNormalityConjugate.norm_of hgal (hrps i)) hn.aut.att.1
  have cy := hI.old.conjugation_law p 2 N (σ' i) (cjR y Yt) hfdQ (TowerNormalityConjugate.norm_of hgal (hrps i)) cjy.1
  have e : σ' i * y = σ' i' := by rw [hy]; group
  constructor
  · have := ci.2.2 Yn rfl HEq.rfl (cjR y Yt) hs.1
    rwa [TowerNormalityConjugate.conjRep_conjRep, e] at this
  · have := cy.2.2 (cjR y Yt) rfl HEq.rfl Yn hs.2
    rwa [TowerNormalityConjugate.conjRep_conjRep, e] at this

end SymPowerBlockCrossSeparation
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)

namespace SymPowerBlockInductionStep
variable {p n : ℕ} [Fact p.Prime]

theorem abs_le_sum {s : ℕ} (ab bb : Fin s → ℤ) (u : Fin s) :
    |ab u| ≤ ∑ v, (|ab v| + |bb v|) ∧ |bb u| ≤ ∑ v, (|ab v| + |bb v|) := by
  have h := Finset.single_le_sum (f := fun v => |ab v| + |bb v|) (fun v _ => by positivity) (Finset.mem_univ u)
  have h1 := abs_nonneg (ab u)
  have h2 := abs_nonneg (bb u)
  constructor <;> linarith

theorem step (hI : In) (hMv : SymPowerBlockMoveStatement.MvS) (ι : Ql p ≃+* ℂ) {K Y : Fld} {r : Rep n (Ol p)} {c s : ℕ} {M₀ : Fld}
    {B₀ : Finset ℕ} {k : Fin s → ℕ} {Ub : Fin (s + 1) → Set (Ideal Zb)} {Uw : Fin s → Set (Ideal Zb)}
    {ab bb : Fin (s + 1) → ℤ} {Yb : Fin (s + 1) → Rep 2 (Ol p)} {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ s) {L M : Fld}
    [NumberField M] {σ : Fin c → G} (hr : IsRep (Gal K) r) (hY : FiniteDimensional ℚ Y)
    (hF : SymPowerBlockFieldExtension.PS ι K Y r c s M₀ B₀ k Ub Uw ab bb Yb m L M σ) :
    ∃ (L' M' : Fld) (_ : NumberField M') (σ' : Fin c → G) (ab' bb' : Fin (s + 1) → ℤ) (Yb' : Fin (s + 1) → Rep 2 (Ol p)),
      SymPowerBlockFieldExtension.PS ι K Y r c s M₀ B₀ k Ub Uw ab' bb' Yb' (m + 1) L' M' σ' := by
  obtain ⟨Z, hZ1, hZ2, hZ3, hZ⟩ := SymPowerBlockFieldExtension.exists_representatives_over_extension hI hMv hr hY hF
  have hfl := hF.fieldPairConditions
  have := TowerNormalityConjugate.nf_of_fd hfl.fdL
  set tn : Fin (s + 1) := ⟨m, by omega⟩ with htn
  have etn : (⟨m - 1, by omega⟩ : Fin s).succ = tn := Fin.ext (by simp [htn]; omega)
  have hspec : Spec p M₀ M B₀ (Ub tn) := by rw [← etn]; exact hF.lab.spb _
  have hsb : ∀ P ∈ Ub tn, (p : Zb) ∈ P → ∀ i i' : Fin c, i ≠ i' →
      ∃ Q : Ideal Zb, Q.IsMaximal ∧ (σ i)⁻¹ • Q ∈ Ub tn ∧ (σ i')⁻¹ • Q ∉ Ub tn := by
    rw [← etn]; exact hF.lab.separated_block _
  set C := ∑ v, (|ab v| + |bb v|) with hC
  set Gs := ∑ v, (curveFirstExponents n k v : ℤ) * |bb v - ab v| with hGs
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun v _ => by positivity
  have hG0 : 0 ≤ Gs := Finset.sum_nonneg fun v _ => by positivity
  obtain ⟨L', _, a, b, Yn, π, π', hext, hfdN, -, hκ, hblk, -, hsepn⟩ := (hI.blkEx p ι).1 M₀ L M Z (Fin c) σ B₀ (Ub tn)
    (2 * C + Gs) hF.lab.bf hF.lab.mu hF.lab.le hfl hspec hZ1 hZ3 hsb
  obtain ⟨σ', hσ, hF'⟩ := hZ L' hext
  have hg : 2 * C < |a - b| := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  have hcross : ∀ (i i' : Fin c) (t : Fin (s + 1)), t.val < m →
      Sep (M ⊔ L') (cjR (σ' i) Yn) (cjR (σ' i') (Yb t)) ∧ Sep (M ⊔ L') (cjR (σ' i') (Yb t)) (cjR (σ' i) Yn) := by
    intro i i' t ht
    obtain ⟨π₁, hb₁⟩ := hF'.blk t ht
    exact SymPowerBlockCrossSeparation.cross hI hF'.fieldPairConditions.gal hF'.fieldPairConditions.cosetRepresentatives.1 hfdN hblk hb₁ (abs_le_sum ab bb t).1 (abs_le_sum ab bb t).2 hg i i'
  have lt_of : ∀ t : Fin (s + 1), t.val < m + 1 → t ≠ tn → t.val < m := by
    intro t ht e
    have : t.val ≠ m := fun h' => e (Fin.ext (by rw [h', htn]))
    omega
  refine ⟨L', M ⊔ L', inferInstance, σ', Function.update ab tn a, Function.update bb tn b, Function.update Yb tn Yn,
    ⟨hF'.c1, hF'.extL, hF'.extM, hF'.fieldPairConditions, hF'.lab, fun t ht => ?_, fun t ht => ?_, fun i i' t t' ht ht' h => ?_⟩⟩
  · by_cases e : t = tn
    · subst e; simp only [Function.update_self]; exact ⟨π, hblk⟩
    · simp only [Function.update_of_ne e]; exact hF'.blk t (lt_of t ht e)
  · have hsum : ∀ t : Fin (s + 1), t.val ≤ m →
        ∑ u, (if u < t then (curveFirstExponents n k u : ℤ) * (Function.update bb tn b u - Function.update ab tn a u) else 0) =
          ∑ u, (if u < t then (curveFirstExponents n k u : ℤ) * (bb u - ab u) else 0) := by
      intro t htm
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u < t
      · have : u ≠ tn := fun e => by
          have := Fin.lt_def.1 hu; rw [e] at this; simp [htn] at this; omega
        simp only [hu, if_true, Function.update_of_ne this]
      · simp only [hu, if_false]
    rw [hsum t (by omega)]
    by_cases e : t = tn
    · subst e
      simp only [Function.update_self]
      refine ⟨by linarith, lt_of_le_of_lt (b := Gs) ?_ (by linarith)⟩
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : u < tn
      · simp only [hu, if_true]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      · simp only [hu, if_false]; positivity
    · simp only [Function.update_of_ne e]
      exact hF.gap t (lt_of t ht e)
  · by_cases e : t = tn <;> by_cases e' : t' = tn
    · subst e; rw [e', Function.update_self]
      have hii : i ≠ i' := fun h' => h (by rw [h', e'])
      exact hsepn (σ' i) (hF'.fieldPairConditions.cosetRepresentatives.1 i) (σ' i') (hF'.fieldPairConditions.cosetRepresentatives.1 i') (FrameStep.off_mem hfl.gal hfl.cosetRepresentatives hσ hii)
    · rw [e, Function.update_self, Function.update_of_ne e']
      exact (hcross i i' t' (lt_of t' ht' e')).1
    · rw [e', Function.update_self, Function.update_of_ne e]
      exact (hcross i' i t (lt_of t ht e)).2
    · rw [Function.update_of_ne e, Function.update_of_ne e']
      exact hF'.sep i i' t t' (lt_of t ht e) (lt_of t' ht' e') h

end SymPowerBlockInductionStep
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)

namespace SymPowerBlockInduction
variable {p n : ℕ} [Fact p.Prime]

theorem reach (hI : In) (hMv : SymPowerBlockMoveStatement.MvS) (ι : Ql p ≃+* ℂ) {K Y : Fld} {r : Rep n (Ol p)} {c s : ℕ} {M₀ : Fld}
    {B₀ : Finset ℕ} {k : Fin s → ℕ} {Ub : Fin (s + 1) → Set (Ideal Zb)} {Uw : Fin s → Set (Ideal Zb)}
    {ab bb : Fin (s + 1) → ℤ} {Yb : Fin (s + 1) → Rep 2 (Ol p)} {L M : Fld} [NumberField M] {σ : Fin c → G}
    (hr : IsRep (Gal K) r) (hY : FiniteDimensional ℚ Y) (hF : SymPowerBlockFieldExtension.PS ι K Y r c s M₀ B₀ k Ub Uw ab bb Yb 1 L M σ) :
    ∀ j, j ≤ s → ∃ (L' M' : Fld) (_ : NumberField M') (σ' : Fin c → G) (ab' bb' : Fin (s + 1) → ℤ)
      (Yb' : Fin (s + 1) → Rep 2 (Ol p)), SymPowerBlockFieldExtension.PS ι K Y r c s M₀ B₀ k Ub Uw ab' bb' Yb' (j + 1) L' M' σ' := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨L, M, inferInstance, σ, ab, bb, Yb, hF⟩
  | succ j ih =>
    intro hj
    obtain ⟨L₁, M₁, _, σ₁, a₁, b₁, Y₁, h₁⟩ := ih (by omega)
    exact SymPowerBlockInductionStep.step hI hMv ι (m := j + 1) (by omega) hj hr hY h₁

theorem baseFrameExists_of (hMv : SymPowerBlockMoveStatement.MvS) : DeRhamBaseFrame.BaseFrameExists := by
  intro hI p n _ ι K Y r μ hn hK hmu hav hr hunr hdr
  obtain ⟨c, s, L, M, σ, B₀, k, Ub, Uw, hc, h1, h2, hfl, hlab⟩ := hI.preS p n K Y r μ hn hK hmu hav hr hunr hdr
  obtain ⟨_, E, hF1⟩ := SymPowerBlockFieldExtension.base hI ι hc h1 h2 hfl hlab
  have hY := hav.fin
  obtain ⟨L₁, M₁, _, σ₁, ab, bb, Yb, hF⟩ := reach hI hMv ι hr hY hF1 s le_rfl
  obtain ⟨Z, hZ1, hZ2, hZ3, -⟩ := SymPowerBlockFieldExtension.exists_representatives_over_extension hI hMv hr hY hF
  refine ⟨⟨c, s, M, B₀, k, Ub, Uw, ab, bb, Yb, fun _ => 0, fun _ => 0, fun _ => 0, 0, fun _ _ _ _ => 1⟩, L₁, M₁, Z,
    inferInstance, σ₁, hF.extL, hF.extM, hZ1, hZ2, hZ3, ⟨hF.c1, hF.fieldPairConditions, hF.lab, fun t => ?_, fun i i' t t' h => ?_,
      fun j => ?_⟩⟩
  · have hg := (hF.gap t t.2).1
    exact ⟨fun h => by dsimp only at h hg; omega, hF.blk t t.2⟩
  · exact hF.sep i i' t t' t.2 t'.2 h
  · exact SymPowerWeightInjectivity.nodup_symmetricProductWeights (curveFirstExponents n k) ab bb (fun t => (hF.gap t t.2).1) (fun t => (hF.gap t t.2).2) j

end SymPowerBlockInduction
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
