import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ConjugateCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TraceDifference
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.RepeatedBlocks
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.DisjointTowers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.CharacterWeights
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace ConjugateBlockSeparation

variable {p : ℕ} [Fact p.Prime]

theorem pullback_conj (j : Qb →+* Ql p) (s : G) {m : ℕ} (Y : Rep m (Ol p)) :
    PadicHodge.localPullbackRep j (cjR s Y) = PadicHodge.localPullbackRep (j.comp (s : Qb →+* Qb)) Y := by
  funext γ
  simp only [PadicHodge.localPullbackRep, cjR, gen, TotallyRealModularity.H.i.res_comp]

theorem locH_comp_conj_smul (j : Qb →+* Ql p) (s : G) {M : Fld} (hs : ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M) (Q : Ideal Zb) :
    PadicHodge.localGaloisComap (j.comp (s : Qb →+* Qb)) M (s⁻¹ • Q) = PadicHodge.localGaloisComap j M Q := by
  ext γ
  simp only [PadicHodge.localGaloisComap, Subgroup.mem_comap, TotallyRealModularity.H.i.res_comp, AutomorphyLiftingStatement.loc, Subgroup.mem_inf, mem_Dec_smul, inv_inv]
  have e : s * (s⁻¹ * (PadicHodge.res j) γ * s) * s⁻¹ = (PadicHodge.res j) γ := by group
  rw [e, ← hs]

theorem crystalline_pullback_conj {M : Fld} {s : G} (hs : ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M) {Y : Rep 2 (Ol p)}
    (hc : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
      PadicHodge.Crys (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j Y))
    {Q : Ideal Zb} (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (j : Qb →+* Ql p) (hj : PadicHodge.Ind j Q) :
    PadicHodge.Crys (PadicHodge.localGaloisComap j M Q) (PadicHodge.localPullbackRep j (cjR s Y)) := by
  have h := hc (s⁻¹ • Q) (j.comp (s : Qb →+* Qb)) (Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s⁻¹))
    (Same.nat (k := ⊥) ⟨s⁻¹, Gal_bot _, rfl⟩ hp) (by simpa using LarsenPink.Ind.comp hj s)
  rwa [locH_comp_conj_smul j s hs, ← pullback_conj] at h

theorem tyRes (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {J : Matrix (Fin 2) (Fin 2) ℤ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p 2}
    (h : TyL J H ρ) (hH : H' ≤ H) (ho : IsOpen (H' : Set (PadicHodge.Γ p))) : TyL J H' ρ := by
  obtain ⟨r, hr⟩ := h
  have := ((hL.res 2 H H' ρ ρ 1 1 ho (fun g hg => by simpa using hH hg) (fun g _ => by simp)).2.2.2.2 r _ hr)
  exact ⟨_, this⟩

theorem crysAway (hMX : T.SphericalCrystallinePure) (hW : PadicHodge.T.WeilDeligneProperties p) (ι : Ql p ≃+* ℂ) {M : Fld} [NumberField M] (hM : Fd M)
    {P₀ : Ideal Zb} {m : ℕ} {ε : ℤˣ} {Y : Rep 2 (Ol p)} {π : Cusp M (Fin 2)} (hB : IsSteinbergBlock ι M P₀ m ε Y π)
    {Q : Ideal Zb} (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (hn : ¬ Same (kp M) P₀ Q) (j : Qb →+* Ql p)
    (hj : PadicHodge.Ind j Q) : ∃ H ≤ PadicHodge.localGaloisComap j M Q, PadicHodge.Crys H (PadicHodge.localPullbackRep j Y) := by
  obtain ⟨H, hH, r, hr, -⟩ := hMX p 2 ι M 1 (stW p m) Y π two_pos hM hB.aut
    (IrreducibleBigImage.irrBig_holds p M Y hB.big) Q hQ hp (hB.sph Q hQ hn) j hj
  obtain ⟨H', hH', hc⟩ := ((hW.cris 2 H _ r 0 hr).1).2 rfl
  exact ⟨H', hH'.trans hH, hc⟩

theorem sepMon (hSL : T.SeparationByMonodromyOrWeightGap) {M : Fld} (hM : FiniteDimensional ℚ M) {A A' : Rep 2 (Ol p)}
    (hA : IsRep (Gal M) A) (hA' : IsRep (Gal M) A') (bA : HasBigAdjointImage M A) (bA' : HasBigAdjointImage M A') {Q : Ideal Zb}
    (hQ : Q.IsMaximal) (j : Qb →+* Ql p) (hj : PadicHodge.Ind j Q) {H : Subgroup (PadicHodge.Γ p)} (hH : H ≤ PadicHodge.localGaloisComap j M Q)
    (hst : TyL (jordanBlock₂ 2) H (PadicHodge.localPullbackRep j A)) (hcr : PadicHodge.Crys H (PadicHodge.localPullbackRep j A')) : Sep M A A' ∧ Sep M A' A :=
  hSL p M A A' Q j H hM hA hA' bA bA' hQ hj hH (Or.inl ⟨hst, hcr⟩)

theorem separated_steinberg_of_hodgeTate (hSL : T.SeparationByMonodromyOrWeightGap) {M : Fld} (hM : FiniteDimensional ℚ M) {A A' : Rep 2 (Ol p)}
    (hA : IsRep (Gal M) A) (hA' : IsRep (Gal M) A') (bA : HasBigAdjointImage M A) (bA' : HasBigAdjointImage M A') {m m' : ℕ} (hmm : m ≠ m')
    (hd : DrW M (stW p m) A) (hd' : DrW M (stW p m') A') {Q : Ideal Zb} (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) :
    Sep M A A' := by
  obtain ⟨j, hj⟩ := LocalLiftingRing.B.exists_j hQ hp
  have h1 := ((hd Q hQ hp).2 j hj)
  have h2 := ((hd' Q hQ hp).2 j hj)
  refine (hSL p M A A' Q j _ hM hA hA' bA bA' hQ hj le_rfl (Or.inr ⟨-(m : ℤ), (m : ℤ) + 1, -(m' : ℤ), (m' : ℤ) + 1,
    h1.1, h2.1, h1.2, h2.2, ?_⟩)).1
  have e1 : |-(m : ℤ) - ((m : ℤ) + 1)| = 2 * m + 1 := by rw [abs_of_neg (by omega)]; ring
  have e2 : |-(m' : ℤ) - ((m' : ℤ) + 1)| = 2 * m' + 1 := by rw [abs_of_neg (by omega)]; ring
  rw [e1, e2]; omega

end ConjugateBlockSeparation
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace AllBlocksSeparated

open PrimeCover ConjugateBlockSeparation

variable {p : ℕ} [Fact p.Prime]

theorem index_eq_of_representatives {L M : Fld} {m : ℕ} {σ : Fin m → G} (hR : IsCosetRepresentativeSystem L M σ) {i₁ i₂ : Fin m}
    (h : (σ i₁)⁻¹ * σ i₂ ∈ Gal M) : i₁ = i₂ := by
  obtain ⟨i, -, hu⟩ := hR.2 (σ i₂) (hR.1 i₂)
  exact (hu i₁ h).trans (hu i₂ (by show (σ i₂)⁻¹ * σ i₂ ∈ Gal M; rw [inv_mul_cancel]; exact one_mem _)).symm

theorem nrmGal {L M : Fld} (hG : GalOver L M) {x : G} (hx : x ∈ Gal L) (g : G) :
    g ∈ Gal M ↔ x⁻¹ * g * x ∈ Gal M := by
  constructor
  · intro hg; have := hG.2 _ (inv_mem hx) _ hg; rwa [inv_inv] at this
  · intro hg; have := hG.2 _ hx _ hg
    have e : x * (x⁻¹ * g * x) * x⁻¹ = g := by group
    rwa [e] at this

theorem sepAll (hSL : T.SeparationByMonodromyOrWeightGap) (hMX : T.SphericalCrystallinePure) (hSteinbergConjugateBaseChange : T.SteinbergConjugateBaseChange) (hLaw : PadicHodge.T.HodgeTateDeRhamProperties p) (hW : PadicHodge.T.WeilDeligneProperties p)
    (ι : Ql p ≃+* ℂ) {L M : Fld} [NumberField M] {n : ℕ} {σ : Fin (2 * n) → G}
    (hL : Fd L) (hM : Fd M) (hLM : L ≤ M) (hG : GalOver L M)
    (hspl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Spl L P ∧ loc L P ≤ Gal M) (hR : IsCosetRepresentativeSystem L M σ)
    {a s : ℕ} (Yb : Fin a → Rep 2 (Ol p)) (Ys : Fin s → Rep 2 (Ol p)) (ms : Fin s → ℕ) (hinj : Function.Injective ms)
    (P₀ : Fin s → Ideal Zb) (hP₀ : ∀ t, (P₀ t).IsMaximal ∧ (p : Zb) ∈ P₀ t) (ε : Fin s → ℤˣ)
    (πs : Fin s → Cusp M (Fin 2)) (hYs : ∀ t, IsSteinbergBlock ι M (P₀ t) (ms t) (ε t) (Ys t) (πs t))
    (repY : ∀ t, IsRep (Gal M) (Yb t)) (bigY : ∀ t, HasBigAdjointImage M (Yb t))
    (crY : ∀ t (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
      PadicHodge.Crys (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j (Yb t)))
    (sepY : ∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (Yb t)) (cjR (σ i') (Yb t'))) :
    ∀ i i' t t', (i, t) ≠ (i', t') →
      Sep M (cjR (σ i) (Fin.append Yb Ys t)) (cjR (σ i') (Fin.append Yb Ys t')) := by
  have fdM : FiniteDimensional ℚ M := hM.1.fd
  have nr : ∀ i g, g ∈ Gal M ↔ (σ i)⁻¹ * g * σ i ∈ Gal M := fun i => nrmGal hG (hR.1 i)
  have cjB : ∀ i (A : Rep 2 (Ol p)), IsRep (Gal M) A → HasBigAdjointImage M A → IsRep (Gal M) (cjR (σ i) A) ∧ HasBigAdjointImage M (cjR (σ i) A) :=
    fun i A hA hB => by
      obtain ⟨h1, h2, -⟩ := cjL_holds p 2 M (σ i) A fdM (nr i) hA
      exact ⟨h1, h2 hB⟩
  have stS : ∀ i t, ∃ π', IsSteinbergBlock ι M (σ i • P₀ t) (ms t) (ε t) (cjR (σ i) (Ys t)) π' := fun i t =>
    hSteinbergConjugateBaseChange p ι M (P₀ t) (ms t) (ε t) (Ys t) (πs t) (σ i) hM (nr i) (hYs t)
  have repS : ∀ t, IsRep (Gal M) (Ys t) := fun t => (hYs t).aut.att.1
  have mQ : ∀ i t, (σ i • P₀ t).IsMaximal := fun i t => maxSmul _ (hP₀ t).1
  have pQ : ∀ i t, (p : Zb) ∈ σ i • P₀ t := fun i t => natSmul _ (hP₀ t).2
  have mix : ∀ i i' t t', Sep M (cjR (σ i') (Ys t')) (cjR (σ i) (Yb t)) ∧ Sep M (cjR (σ i) (Yb t)) (cjR (σ i') (Ys t')) := by
    intro i i' t t'
    obtain ⟨π', hB⟩ := stS i' t'
    obtain ⟨j, hj⟩ := LocalLiftingRing.B.exists_j (mQ i' t') (pQ i' t')
    have hst := (hB.st _ (mQ i' t') (Same.refl _ _) j hj).2.1
    have hcr := crystalline_pullback_conj (nr i) (crY t) (mQ i' t') (pQ i' t') j hj
    have c1 := cjB i (Yb t) (repY t) (bigY t)
    exact sepMon hSL fdM (cjL_holds p 2 M (σ i') (Ys t') fdM (nr i') (repS t')).1 c1.1 hB.big c1.2 (mQ i' t') j hj
      le_rfl hst hcr
  intro i i' t t' hne
  induction t using Fin.addCases with
  | left t =>
    induction t' using Fin.addCases with
    | left t' =>
      simp only [Fin.append_left]
      exact sepY i i' t t' (fun h => hne (by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, by rw [h.2]⟩))
    | right t' => simp only [Fin.append_left, Fin.append_right]; exact (mix i i' t t').2
  | right t =>
    induction t' using Fin.addCases with
    | left t' => simp only [Fin.append_left, Fin.append_right]; exact (mix i' i t' t).1
    | right t' =>
      simp only [Fin.append_right]
      obtain ⟨π₁, hB₁⟩ := stS i t
      obtain ⟨π₂, hB₂⟩ := stS i' t'
      have r1 := (cjL_holds p 2 M (σ i) (Ys t) fdM (nr i) (repS t)).1
      have r2 := (cjL_holds p 2 M (σ i') (Ys t') fdM (nr i') (repS t')).1
      by_cases htt : t = t'
      · subst htt
        have hii : i ≠ i' := fun h => hne (by rw [h])
        have hn : ¬ Same (kp M) (σ i' • P₀ t) (σ i • P₀ t) := fun h =>
          hii (index_eq_of_representatives hR (notSame hL hM hLM hG hspl (hP₀ t).1 (hP₀ t).2 (hR.1 i') (hR.1 i) h))
        obtain ⟨j, hj⟩ := LocalLiftingRing.B.exists_j (mQ i t) (pQ i t)
        have hst := (hB₁.st _ (mQ i t) (Same.refl _ _) j hj).2.1
        obtain ⟨H, hH, hc⟩ := crysAway hMX hW ι hM hB₂ (mQ i t) (pQ i t) hn j hj
        exact (sepMon hSL fdM r1 r2 hB₁.big hB₂.big (mQ i t) j hj hH (tyRes hLaw hst hH hc.1.1) hc).1
      · exact separated_steinberg_of_hodgeTate hSL fdM r1 r2 hB₁.big hB₂.big (fun h => htt (hinj h)) hB₁.dr hB₂.dr (hP₀ t).1 (hP₀ t).2

end AllBlocksSeparated
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F
namespace RealSubfieldSign

open PrimeCover SuperincreasingSumInjective RegularWeights SymmetricProductWeightBound PigeonholeSelection ConjugateBlockSeparation SteinbergType AllBlocksSeparated

theorem finiteDimensional_realSubfield₃ {L : Fld} (h : FiniteDimensional ℚ L) : FiniteDimensional ℚ (kp L) :=
  Module.Finite.of_injective (IntermediateField.inclusion (inf_le_left : kp L ≤ L)).toLinearMap
    (IntermediateField.inclusion (inf_le_left : kp L ≤ L)).injective

theorem sgnAux {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} (ε : X → ℤˣ) (ty : X → Fin (2 * n) → ℕ)
    (hev : ∀ x, Even (∑ i, (ty x i - 1))) (hty1 : ∀ x i, 1 ≤ ty x i)
    {s : ℕ} (bb : Fin s → X × Fin (2 * n)) (hb : Function.Injective bb)
    (hcov : ∀ x i, 2 ≤ ty x i → ∃ t, bb t = (x, i)) :
    ∏ t, ε (bb t).1 ^ (ty (bb t).1 (bb t).2 - 1) = 1 := by
  set f : X × Fin (2 * n) → ℤˣ := fun q => ε q.1 ^ (ty q.1 q.2 - 1) with hf
  have h1 : ∏ t, f (bb t) = ∏ q ∈ Finset.univ.image bb, f q := (Finset.prod_image (fun x _ y _ h => hb h)).symm
  have h2 : ∏ q ∈ Finset.univ.image bb, f q = ∏ q, f q := by
    refine Finset.prod_subset (Finset.subset_univ _) fun q _ hq => ?_
    have : ¬ 2 ≤ ty q.1 q.2 := fun h2 => by
      obtain ⟨t, ht⟩ := hcov q.1 q.2 h2; exact hq (Finset.mem_image.2 ⟨t, Finset.mem_univ _, ht⟩)
    have e : ty q.1 q.2 - 1 = 0 := by have := hty1 q.1 q.2; omega
    simp [hf, e]
  show ∏ t, f (bb t) = 1
  rw [h1, h2, Fintype.prod_prod_type]
  refine Finset.prod_eq_one fun x _ => ?_
  simp only [hf]
  rw [Finset.prod_pow_eq_pow_sum]
  obtain ⟨k, hk⟩ := hev x
  rw [hk, ← two_mul, pow_mul, Int.units_sq, one_pow]

end RealSubfieldSign

open PrimeCover SuperincreasingSumInjective RegularWeights SymmetricProductWeightBound PigeonholeSelection ConjugateBlockSeparation SteinbergType AllBlocksSeparated RealSubfieldSign in
theorem fh2 : T.SteinbergBlockStep := by
  intro hStF hSteinbergConjugateBaseChange hSL hTC hMX hLS hLaw p n _ ι K Y e μ r b hn d
  have := d.nM
  have := d.nL
  have hLfd : Fd d.L := d.fdL
  have hMfd : Fd d.M := d.bf.fd
  have hLM : d.L ≤ d.M := d.galM.1
  have fdL : FiniteDimensional ℚ d.L := hLfd.1.fd
  have muM : ContainsTwoPRootsOfUnity p d.M := fun z hz => hLM (d.mu z hz)
  obtain ⟨T, hTA, hTu, hTc⟩ := AutomorphyLiftingStatement.reps (finiteDimensional_realSubfield₃ fdL) (fun P => P.IsMaximal ∧ (p : Zb) ∈ P) {p}
    (fun P hP => ⟨hP.1, fun h => h p (Finset.mem_singleton_self p) Fact.out hP.2⟩)
  have H1 : ∀ x : {P // P ∈ T}, ∃ (j : Qb →+* Ql p) (J : Matrix (Fin n) (Fin n) ℤ) (ty : Fin (2 * n) → ℕ),
      PadicHodge.Ind j (x : Ideal Zb) ∧ TyL J (PadicHodge.localGaloisComap j d.L x) (PadicHodge.localPullbackRep j r) ∧ (∀ i, 1 ≤ ty i) ∧
      ∀ dd : ℕ, (2 * rkJ J dd : ℚ) = ∑ i, ((ty i - dd : ℕ) : ℚ) / ty i := by
    intro x
    obtain ⟨hx1, hx2⟩ := hTA x x.2
    obtain ⟨j, hj⟩ := LocalLiftingRing.B.exists_j hx1 hx2
    obtain ⟨-, -, J, hJ, hJn⟩ := d.sst x j hx1 hx2 hj
    obtain ⟨ty, h1, h2⟩ := hTC n J hJn
    exact ⟨j, J, ty, hj, hJ, h1, h2⟩
  choose jT JT tyT hjT hJT hty1 htyE using H1
  have hev : ∀ x, Even (∑ i, (tyT x i - 1)) := fun x => by
    rw [sum_type_sub_one_eq (JT x) (tyT x) (hty1 x) (htyE x)]; exact ⟨2 * _, by ring⟩
  have H2 : ∀ x : {P // P ∈ T}, ∃ ε : ℤˣ,
      {m | ∃ (Yv : Rep 2 (Ol p)) (π : Cusp d.M (Fin 2)), IsSteinbergBlock ι d.M (x : Ideal Zb) m ε Yv π}.Infinite := by
    intro x
    obtain ⟨hx1, hx2⟩ := hTA x x.2
    obtain ⟨m₀, hm₀⟩ := hStF p ι d.M x d.bf muM hx1 hx2
    obtain ⟨ε, hε⟩ := pigeon (Q := fun m ε => ∃ (Yv : Rep 2 (Ol p)) (π : Cusp d.M (Fin 2)),
      IsSteinbergBlock ι d.M (x : Ideal Zb) m ε Yv π) m₀ hm₀
    exact ⟨ε, hε.mono fun m hm => hm.2⟩
  choose εT hεT using H2
  classical
  let Bl : Finset ({P // P ∈ T} × Fin (2 * n)) := Finset.univ.filter fun q => 2 ≤ tyT q.1 q.2
  let eB : Fin Bl.card ≃ Bl := Bl.equivFin.symm
  let bb : Fin Bl.card → {P // P ∈ T} × Fin (2 * n) := fun t => (eB t : {P // P ∈ T} × Fin (2 * n))
  have hbb : Function.Injective bb := Subtype.val_injective.comp eB.injective
  have hbb2 : ∀ t, 2 ≤ tyT (bb t).1 (bb t).2 := fun t => (Finset.mem_filter.1 (eB t).2).2
  have hcov : ∀ x i, 2 ≤ tyT x i → ∃ t, bb t = (x, i) := fun x i h =>
    ⟨eB.symm ⟨(x, i), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩, by simp [bb]⟩
  let ks : Fin Bl.card → ℕ := fun t => tyT (bb t).1 (bb t).2 - 1
  have hks1 : ∀ t, 1 ≤ ks t := fun t => by have := hbb2 t; simp only [ks]; omega
  have hks : ∀ t, ks t + 1 = tyT (bb t).1 (bb t).2 := fun t => by have := hbb2 t; simp only [ks]; omega
  have hab : ∀ t τ, ∀ g ∈ Gal d.L, ({d.an t (τ.comp (g : Qb →+* Qb)), d.bn t (τ.comp (g : Qb →+* Qb))} :
      Multiset ℤ) = {d.an t τ, d.bn t τ} :=
    fun t τ g hg => ((d.ab t).2.2 τ).1 g (Gal_anti (chainLe d.extL.chain) hg)
  obtain ⟨R, hR0, hRb⟩ := bound d.L μ d.an d.bn (fun t => t.val + 1) (fun τ g hg => (d.weightsAdmissible τ).1 g hg) hab
  obtain ⟨ms, hmem, hmpos, hminj, hw⟩ := select (fun t => {m | ∃ (Yv : Rep 2 (Ol p)) (π : Cusp d.M (Fin 2)),
    IsSteinbergBlock ι d.M ((bb t).1 : Ideal Zb) m (εT (bb t).1) Yv π}) (fun t => hεT _) ks hks1 R hR0
  have H3 : ∀ t, ∃ (Yv : Rep 2 (Ol p)) (π : Cusp d.M (Fin 2)),
      IsSteinbergBlock ι d.M ((d.σM (bb t).2)⁻¹ • ((bb t).1 : Ideal Zb)) (ms t) (εT (bb t).1) Yv π := by
    intro t
    obtain ⟨Yv, π, hB⟩ := hmem t
    obtain ⟨π', h'⟩ := hSteinbergConjugateBaseChange p ι d.M _ _ _ Yv π (d.σM (bb t).2)⁻¹ hMfd
      (nrmGal d.galM (inv_mem (d.cosetRepresentatives.1 _))) hB
    exact ⟨_, π', h'⟩
  choose Ys πs hYs using H3
  have hP₀ : ∀ t, ((d.σM (bb t).2)⁻¹ • ((bb t).1 : Ideal Zb)).IsMaximal ∧
      (p : Zb) ∈ (d.σM (bb t).2)⁻¹ • ((bb t).1 : Ideal Zb) :=
    fun t => ⟨maxSmul _ (hTA _ (bb t).1.2).1, natSmul _ (hTA _ (bb t).1.2).2⟩
  refine ⟨{ toSt1 := d
            sS := Bl.card
            P₀ := fun t => (d.σM (bb t).2)⁻¹ • ((bb t).1 : Ideal Zb)
            ms := ms
            ε := fun t => εT (bb t).1
            Ys := Ys
            πs := πs
            ks := ks
            isSteinbergBlock₂ := hYs
            p0 := hP₀
            mpos := hmpos
            msInjective := hminj
            kpos := hks1
            sgn := sgnAux εT tyT hev hty1 bb hbb hcov
            regZ := fun j j' => nodup_sumset_symmetricProductWeights μ d.an d.bn (fun t => t.val + 1) ms ks R d.regY hRb hw j j'
            one := fun P t t' h h' => index_eq_of_same_place hLfd hMfd hLM d.galM d.spl d.cosetRepresentatives hTA hTu bb hbb h h'
            sepS := sepAll hSL hMX hSteinbergConjugateBaseChange (hLaw p).1 (hLaw p).2 ι hLfd hMfd hLM d.galM d.spl d.cosetRepresentatives d.Yb Ys ms hminj
              _ hP₀ _ πs hYs (fun t => (d.blk t).aut.att.1) (fun t => (d.blk t).big)
              (fun t P j hP hp hj => (d.crY t P j hP hp hj).1) d.sep
            ty := ?_ }⟩
  intro P' j' hP' hp' hj'
  obtain ⟨P, hPT, z, hz, rfl⟩ := hTc P' ⟨hP', hp'⟩
  obtain ⟨-, -, J', hJ', hJ'n⟩ := d.sst _ j' hP' hp' hj'
  refine ⟨J', hJ', hJ'n, fun dd => ?_⟩
  let x : {P // P ∈ T} := ⟨P, hPT⟩
  have hsym := d.tys P (z • P) (jT x) j' _ _ (JT x) J' (hTA P hPT).1 hP' (hTA P hPT).2 ⟨z, hz, rfl⟩ (hjT x) hj'
    le_rfl le_rfl (hJT x) hJ' dd
  obtain ⟨π, hπ⟩ := exists_perm_steinbergType_eq hLfd hMfd hLM d.galM d.spl d.cosetRepresentatives hTA hTu bb hbb tyT ks hty1 hcov hks hbb2 x hz
  have e1 : ∀ i, steinbergBlockSize d.M (fun t => (d.σM (bb t).2)⁻¹ • ((bb t).1 : Ideal Zb)) ks ((d.σM i)⁻¹ • z • P) =
      tyT x (π i) := hπ
  simp only [e1]
  rw [← hsym, htyE x dd]
  exact (Equiv.sum_comp π (fun i => ((tyT x i - dd : ℕ) : ℚ) / tyT x i)).symm

end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace SteinbergTypePurity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F

open SteinbergBlockFamily NormalClosureGalois CrystallineLocal
variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y : Fld} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {b : Prop}

theorem steinbergBlockSize_smul {s : ℕ} {M : Fld} (P₀ : Fin s → Ideal Zb) (k : Fin s → ℕ) {g : G} (hg : g ∈ Gal M) (Q : Ideal Zb) :
    steinbergBlockSize M P₀ k (g • Q) = steinbergBlockSize M P₀ k Q := by
  have e : ∀ t, Same (kp M) (P₀ t) (g • Q) ↔ Same (kp M) (P₀ t) Q := fun t => same_iff (Gal_anti (realSubfield_le M) hg)
  unfold steinbergBlockSize
  simp only [e]

theorem steinbergBlockSize_pos {s : ℕ} (M : Fld) (P₀ : Fin s → Ideal Zb) (k : Fin s → ℕ) (Q : Ideal Zb) : 1 ≤ steinbergBlockSize M P₀ k Q := by
  unfold steinbergBlockSize
  split_ifs <;> omega

theorem optSt (d : SteinbergBlockData ι K Y e μ r b) (Q : Ideal Zb) : ∃ o : Option (Fin (n - 1 + d.sS)),
    steinbergBlockSize d.M d.P₀ d.ks Q = o.elim 1 (fun t => expo d t + 1) ∧ ∀ t, o = some t ↔ stAt d t Q := by
  unfold steinbergBlockSize
  by_cases h : ∃ u, Same (kp d.M) (d.P₀ u) Q
  · refine ⟨some (Fin.natAdd (n - 1) (Classical.choose h)), ?_, fun t => ⟨fun e1 => ?_, ?_⟩⟩
    · rw [dif_pos h]; simp only [Option.elim, expo, Fin.append_right]
    · exact ⟨_, (Option.some.inj e1).symm, Classical.choose_spec h⟩
    · rintro ⟨u, rfl, hu⟩
      rw [d.one Q _ _ (Classical.choose_spec h) hu]
  · refine ⟨none, by rw [dif_neg h]; rfl, fun t => ⟨fun e1 => (by cases e1), ?_⟩⟩
    rintro ⟨u, -, hu⟩
    exact (h ⟨u, hu⟩).elim

def LocAll (d : SteinbergBlockData ι K Y e μ r b) (L' : Fld) : Prop := ∀ t (Q : Ideal Zb) (j : Qb →+* Ql p), Q.IsMaximal →
  (p : Zb) ∈ Q → PadicHodge.Ind j Q →
    (PadicHodge.SSt (PadicHodge.localGaloisComap j L' Q) (PadicHodge.localPullbackRep j (steinbergBlocks d t)) ∧ PadicHodge.DeR (PadicHodge.localGaloisComap j L' Q) (PadicHodge.localPullbackRep j (steinbergBlocks d t)) ∧
      PadicHodge.HasHT (PadicHodge.localGaloisComap j L' Q) (PadicHodge.localPullbackRep j (steinbergBlocks d t)) 1 {firstWeights d t j, blockWeights₂ d t j}) ∧
    (stAt d t Q → TyL (jordanBlock₂ 2) (PadicHodge.localGaloisComap j L' Q) (PadicHodge.localPullbackRep j (steinbergBlocks d t)) ∧
      IsWeilDelignePure ι 1 (PadicHodge.localGaloisComap j L' Q) (PadicHodge.localPullbackRep j (steinbergBlocks d t))) ∧
    (¬ stAt d t Q → PadicHodge.Crys (PadicHodge.localGaloisComap j L' Q) (PadicHodge.localPullbackRep j (steinbergBlocks d t)) ∧
      IsWeilDelignePureZeroMonodromy ι 1 (PadicHodge.localGaloisComap j L' Q) (PadicHodge.localPullbackRep j (steinbergBlocks d t)))

theorem locAll (hFl : PolarisedDeformation.K.Fl) (hMX : T.SphericalCrystallinePure) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hW : PadicHodge.T.WeilDeligneProperties p) (hP : T.PurityLaws p)
    (hoff : T.SteinbergBlockUnramifiedPure) (hK : Fd K) (d : SteinbergBlockData ι K Y e μ r b) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ L' : Fld, FiniteDimensional ℚ L' → d.L ≤ L' →
      (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc L' Q ≤ Gal N) → LocAll d L' := by
  have := d.nM
  choose π hπ using exists_blkSt_steinbergBlocks hoff hK d
  choose N fN hN using fun t => crysOne hFl hMX hL hW hP (fdOfM d.toSt1) (hπ t)
  refine ⟨⨆ t, N t, inferInstance, fun L' fL' hle hl t Q j hQ hp hj => ?_⟩
  have hM : loc L' Q ≤ Gal d.M := (inf_le_inf_left _ (Gal_anti hle)).trans (d.spl Q hQ hp).2
  have hc := hN t L' Q j fL' hQ hp hj hM ((hl Q hQ hp).trans (Gal_anti (le_iSup N t)))
  have h1 := locOne hL (hπ t) fL' hQ hp hj hM hc
  exact ⟨h1.1, h1.2, hc⟩

theorem exists_open_pureL_steinbergBlocks (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hP : T.PurityLaws p) {d : SteinbergBlockData ι K Y e μ r b} {L' M'' : Fld} (h : LocAll d L')
    (fL' : FiniteDimensional ℚ L') (fM : FiniteDimensional ℚ M'') (t : Fin (n - 1 + d.sS)) (P : Ideal Zb)
    (j : Qb →+* Ql p) (hm : P.IsMaximal) (hp : (p : Zb) ∈ P) (hj : PadicHodge.Ind j P) :
    ∃ H ≤ PadicHodge.localGaloisComap j M'' P, IsOpen (H : Set (PadicHodge.Γ p)) ∧ IsWeilDelignePure ι 1 H (PadicHodge.localPullbackRep j (steinbergBlocks d t)) := by
  refine LocalGroupBaseChange.pure_pullback_of_le (K := L') hL fM hj ⟨_, le_rfl, LocalGroupBaseChange.isOpen_localSubgroup₂ fL' hj, ?_⟩
  by_cases hs : stAt d t P
  · exact ((h t P j hm hp hj).2.1 hs).2
  · exact hP.of0 _ _ _ _ _ ((h t P j hm hp hj).2.2 hs).2

theorem semistable_deRham_conjugate_steinbergBlocks (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {d : SteinbergBlockData ι K Y e μ r b} {L' : Fld} (h : LocAll d L')
    (fL' : FiniteDimensional ℚ L') (hle : d.L ≤ L') {σ : Fin (2 * n) → G} (hσL : ∀ i, σ i ∈ Gal L')
    (hσ : ∀ i, (d.σM i)⁻¹ * σ i ∈ Gal d.M) (P : Ideal Zb) (j : Qb →+* Ql p) (hm : P.IsMaximal) (hp : (p : Zb) ∈ P)
    (hj : PadicHodge.Ind j P) : ∃ J : Matrix (Fin n) (Fin n) ℤ,
      PadicHodge.SSt (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j r) ∧ PadicHodge.IsIntegralRepOn (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j r) ∧
      TyL J (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j r) ∧ (∀ i, 1 ≤ steinbergBlockSize d.M d.P₀ d.ks ((σ i)⁻¹ • P)) ∧
      (∀ m : ℕ, (2 * rkJ J m : ℚ) = ∑ i, ((steinbergBlockSize d.M d.P₀ d.ks ((σ i)⁻¹ • P) - m : ℕ) : ℚ) /
        steinbergBlockSize d.M d.P₀ d.ks ((σ i)⁻¹ • P)) ∧
      ∀ i, (∀ t, PadicHodge.SSt (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σ i) (steinbergBlocks d t))) ∧
          PadicHodge.DeR (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σ i) (steinbergBlocks d t))) ∧
          PadicHodge.HasHT (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σ i) (steinbergBlocks d t))) 1
            {firstWeights d t (j.comp (σ i : Qb →+* Qb)), blockWeights₂ d t (j.comp (σ i : Qb →+* Qb))}) ∧
        ∃ o : Option (Fin (n - 1 + d.sS)), steinbergBlockSize d.M d.P₀ d.ks ((σ i)⁻¹ • P) = o.elim 1 (fun t => expo d t + 1) ∧
          (∀ t, o = some t → TyL (jordanBlock₂ 2) (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σ i) (steinbergBlocks d t))) ∧
            IsWeilDelignePure ι 1 (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σ i) (steinbergBlocks d t)))) ∧
          ∀ t, o ≠ some t → PadicHodge.Crys (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σ i) (steinbergBlocks d t))) ∧
            IsWeilDelignePureZeroMonodromy ι 1 (PadicHodge.localGaloisComap j L' P) (PadicHodge.localPullbackRep j (cjR (σ i) (steinbergBlocks d t))) := by
  obtain ⟨J, h1, -, h3⟩ := d.ty P j hm hp hj
  have R := ConjugateRestrictionWeights.type_and_pure_of_restrict_conj hL (LocalGroupBaseChange.isOpen_localSubgroup₂ fL' hj) (LocalGroupBaseChange.localSubgroup_le_of_le (j := j) hle P) (ρ := PadicHodge.localPullbackRep j r)
    (ρ' := PadicHodge.localPullbackRep j r) 1 (fun g _ => by simp)
  have es : ∀ i, steinbergBlockSize d.M d.P₀ d.ks ((σ i)⁻¹ • P) = steinbergBlockSize d.M d.P₀ d.ks ((d.σM i)⁻¹ • P) := fun i => by
    have e1 : (σ i)⁻¹ • P = ((d.σM i)⁻¹ * σ i)⁻¹ • (d.σM i)⁻¹ • P := by
      rw [← mul_smul]; congr 1; group
    rw [e1, steinbergBlockSize_smul _ _ (inv_mem (hσ i))]
  refine ⟨J, R.1 (d.sst P j hm hp hj).1, PadicHodge.integral_pullback₅ _ _, R.2.2.2.1 J h1, fun i => steinbergBlockSize_pos _ _ _ _,
    fun m => by simp only [es]; exact h3 m, fun i => ?_⟩
  have hs : ∀ g, g ∈ Gal L' ↔ (σ i)⁻¹ * g * σ i ∈ Gal L' := fun g =>
    ⟨fun hg => mul_mem (mul_mem (inv_mem (hσL i)) hg) (hσL i), fun hg => by
      have := mul_mem (mul_mem (hσL i) hg) (inv_mem (hσL i))
      simpa [mul_assoc] using this⟩
  have H := fun t => h t ((σ i)⁻¹ • P) (j.comp (σ i : Qb →+* Qb)) (PrimeCover.maxSmul _ hm) (PrimeCover.natSmul _ hp)
    (PadicHodge.Ind.smul (by rw [smul_inv_smul]; exact hj))
  simp only [ConjugateBlockSeparation.locH_comp_conj_smul j (σ i) hs, ← ConjugateBlockSeparation.pullback_conj] at H
  obtain ⟨o, ho, ho'⟩ := optSt d ((σ i)⁻¹ • P)
  exact ⟨fun t => (H t).1, o, ho, fun t ht => (H t).2.1 ((ho' t).1 ht), fun t ht => (H t).2.2 fun hx => ht ((ho' t).2 hx)⟩

end SteinbergTypePurity
end SemistableCompatibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
namespace ProductRepresentationExistence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F

open SteinbergBlockFamily NormalClosureGalois JordanTypeAscent SteinbergTypePurity
variable {p n : ℕ} [Fact p.Prime]

theorem irrMono {A B : Fld} {r : Rep n (Ol p)} (h : A ≤ B) (hi : IsIrreducibleOnCyclotomicTower B r) : IsIrreducibleOnCyclotomicTower A r := by
  unfold IsIrreducibleOnCyclotomicTower Spans at *
  rw [eq_top_iff, ← hi]
  exact Submodule.span_mono (Set.image_mono fun g hg => ⟨Gal_anti h hg.1, hg.2⟩)

theorem galSup2 {F A B : Fld} (hA : GalOver F A) (hB : GalOver F B) : GalOver F (A ⊔ B) :=
  ⟨hA.1.trans le_sup_left, fun g hg x hx =>
    memSup.2 ⟨hA.2 g hg x (memSup.1 hx).1, hB.2 g hg x (memSup.1 hx).2⟩⟩

theorem galDown {L A : Fld} (h : GalOver (kp L) A) (hle : L ≤ A) : GalOver L A :=
  ⟨hle, fun g hg => h.2 g (Gal_anti (realSubfield_le L) hg)⟩

theorem galOver_realSubfield {L : Fld} (fL : Fd L) : GalOver (kp L) L :=
  ⟨realSubfield_le L, fun _ hg _ hx => DeRhamReciprocity.F.ChainGaloisWeightsUp.conj_mem_gal_of_mem_gal_maxReal fL hg hx⟩

theorem rep_one (H : Subgroup G) : IsRep H (c1 (1 : G → (Ol p)ˣ)) := by
  have e : c1 (1 : G → (Ol p)ˣ) = fun _ => 1 := by
    funext g
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl
  rw [e]
  exact ⟨fun _ _ _ _ => (mul_one _).symm, continuousOn_const⟩

theorem exists_isPrd_and_isRep₂ (hR : ProductAndInducedRepsExist) {s D : ℕ} {M : Fld} (fM : FiniteDimensional ℚ M) (A : Fin s → Rep 2 (Ol p))
    (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (hA : ∀ t, IsRep (Gal M) (A t)) :
    ∃ Z : Rep D (Ol p), IsPrd (Gal M) 1 A k eZ Z ∧ IsRep (Gal M) Z := by
  obtain ⟨⟨Z, h1, h2, -⟩, -⟩ := hR p s D D 0 M M Unit (fun _ => 1) 1 A k eZ (Equiv.punitProd _).symm Fin.elim0
    fM le_rfl fM ⟨fun _ => one_mem _, fun g hg => ⟨(), by simpa using hg, fun _ _ => rfl⟩⟩ (rep_one _) hA
  exact ⟨Z, h1, h2⟩

end ProductRepresentationExistence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F ProductRepresentationExistence SteinbergBlockFamily NormalClosureGalois JordanTypeAscent SteinbergTypePurity

theorem globalHalfStatement_holds : T.GlobalHalfStatement := by
  intro hFld _ hBc hRep hLoc _ hoff _ _ _ hMX _ hLaw hFl _ hEmb H p n _ ι K Y e μ r b hn hK hav hr d
  obtain ⟨hL, hW⟩ := hLaw p
  have hP : T.PurityLaws p := (hLoc p).2.2.2.1
  have := d.nM
  have fM := fdOfM d.toSt1
  have fM0 := fM.1.fd
  have fY := hav.fin
  choose π hπ using exists_blkSt_steinbergBlocks hoff hK d
  have hY : ∀ t, IsRep (Gal d.M) (steinbergBlocks d t) := fun t => (hπ t).aut.att.1
  obtain ⟨D, hD⟩ : ∃ D, D = n.factorial * ∏ u, (d.ks u + 1) := ⟨_, rfl⟩
  have Dpos : 0 < D := by rw [hD]; exact Nat.mul_pos (Nat.factorial_pos n) (Finset.prod_pos fun _ _ => Nat.succ_pos _)
  obtain ⟨d₂, hd⟩ : ∃ d₂, d₂ = 2 * (2 * D) * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * n * D * (2 * (2 * D) * n) := ⟨_, rfl⟩
  have npos : 0 < n := by omega
  have dpos : 0 < d₂ := by rw [hd]; positivity
  have cpos : 0 < c := by rw [hc]; positivity
  let eZ : Fin D ≃ ∀ t, Fin (expo d t + 1) := (Fintype.equivFinOfCardEq ((card_all hn d).trans hD.symm)).symm
  obtain ⟨N₁, fN₁, hN₁⟩ := locAll hFl hMX hL hW hP hoff hK d
  obtain ⟨N₂, fN₂, hN₂⟩ := CrystallineLocal.embAll (p := p) hFl hEmb (2 + (2 * n * d₂) ^ 3)
  obtain ⟨L', tw, fL', hLL', dj, F, hloc⟩ := DisjointTowerBaseChange.towerX hFl H.fratx p n (E := d.M ⊔ Y) (Nf := d.M)
    (N := N₁ ⊔ N₂) d.fdL d.rep inferInstance (d.galM.1.trans le_sup_left) fM0 inferInstance
  have fL0 := fL'.1.fd
  have hA : LocAll d L' := hN₁ L' fL0 hLL' fun Q hQ hp => (hloc Q hQ hp).2.trans (Gal_anti le_sup_left)
  have F' : ∀ g ∈ Gal d.L, ∃ h ∈ Gal L', eps p h = eps p g ∧ h⁻¹ * g ∈ Gal d.M := fun g hg => by
    obtain ⟨h, h1, h2, h3, -⟩ := F g hg
    exact ⟨h, h1, h2, h3⟩
  obtain ⟨σ, hσ⟩ := pick F' d.σM d.cosetRepresentatives.1
  obtain ⟨tX, fX⟩ := tower_sup₂ d.fdL fM d.galM.1 tw
  have eL : Ext K L' Y := extUp d.extL tw fL' dj le_sup_right
  have eX : Ext K (d.M ⊔ L') Y := extSup d.extM tX fX dj le_sup_right le_sup_left d.galM.1
  have gX : GalOver L' (d.M ⊔ L') := galUp d.galM hLL'
  have gX' : GalOver (kp L') (d.M ⊔ L') := galoisOver_realSubfield_sup d.gal' hLL' fL'
  have iX : IsIrreducibleOnCyclotomicTower (d.M ⊔ L') r := irrUp F (Gal_anti d.galM.1) le_rfl d.irrM
  have rX : IsCosetRepresentativeSystem L' (d.M ⊔ L') σ := by
    have := rpsUp (L' := L') d.cosetRepresentatives le_rfl (Gal_anti d.galM.1) (fun i => (hσ i).1) (fun i => (hσ i).2.2)
    rwa [sup_eq_right.2 hLL'] at this
  have cX := cycUp F' le_rfl (Gal_anti hLL') d.cyc
  have lX : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc L' P ≤ Gal (d.M ⊔ L') := fun P hm hp g hg =>
    memSup.2 ⟨(d.spl P hm hp).2 ⟨hg.1, Gal_anti hLL' hg.2⟩, hg.2⟩
  have av : IsAvoidField L' L' := ⟨fL0, le_rfl, galOver_realSubfield fL'⟩
  have off : ∀ P : Ideal Zb, (p : Zb) ∈ P → ¬ Off {p} P := fun P hp h =>
    h p (Finset.mem_singleton_self p) Fact.out hp
  obtain ⟨M₂, σ₂, f₂, t₂, g₂, m₂, r₂, -, -, e₂, i₂, l₂⟩ := hFld H.cyclicTotallyRealExtension₃ H.fratx H.avoidFieldsAwayFromP p n d₂ K L' (d.M ⊔ L') Y r {p} L'
    dpos (Finset.mem_singleton_self p) hK hav eL fL' eX fX gX gX' hr iX av
  obtain ⟨M', σ', f', t', g', m', r', e', -, -, i', l'⟩ := hFld H.cyclicTotallyRealExtension₃ H.fratx H.avoidFieldsAwayFromP p n c K L' L' Y r {p} L'
    cpos (Finset.mem_singleton_self p) hK hav eL fL' eL fL' (galDown (galOver_realSubfield fL') le_rfl) (galOver_realSubfield fL') hr
    (irrMono le_sup_right iX) av
  rw [sup_eq_right.2 (AlgebraicCharacterPurity.TwistedCharacterConjugation.le_and_cmField_of_tower t' fL').1] at r' i'
  have f₃ : Fd (d.M ⊔ L' ⊔ M₂) := e₂.fd
  have f30 := f₃.1.fd
  have le₃ : d.M ≤ d.M ⊔ L' ⊔ M₂ := le_sup_left.trans le_sup_left
  have nL := CharactersWithLocalConditions.nf L'
  have n₃ := CharactersWithLocalConditions.nf (d.M ⊔ L' ⊔ M₂)
  have f'0 := f'.1.fd
  have n' := CharactersWithLocalConditions.nf M'
  have hJ := fun t => H.jd1 H.jd0 p 2 2 d.M (steinbergBlocks d t) (steinbergBlocks d t) fM0 (hY t) (hY t) (hπ t).big
  choose π₃ hπ₃ using fun t => hBc p 2 ι d.M (d.M ⊔ L' ⊔ M₂) 1 _ (steinbergBlocks d t) (π t) two_pos fM f₃ le₃ (hπ t).aut
    ((hJ t).2.1 _ le₃ f30)
  have hYX : ∀ t, IsRep (Gal (d.M ⊔ L')) (steinbergBlocks d t) := fun t => (hY t).mono (Gal_anti le_sup_left)
  obtain ⟨Z₀, hZ, hZ'⟩ := exists_isPrd_and_isRep₂ hRep fX.1.fd (steinbergBlocks d) (expo d) eZ hYX
  have g₃ : GalOver (kp L') (d.M ⊔ L' ⊔ M₂) := galSup2 gX' g₂
  have nz₃ : ∀ P t, InertiaImageInfinite (d.M ⊔ L' ⊔ M₂) P (steinbergBlocks d t) → InertiaImageInfinite d.M P (steinbergBlocks d t) := fun P t h =>
    (ProductBaseChange.nzUp fL0).1 ((ProductBaseChange.nzUp f₂.1.fd).1 h)
  exact ⟨{
    L := L', M := d.M ⊔ L', M'' := d.M ⊔ L' ⊔ M₂, M' := M', D := D, d₂ := d₂, c := c, hd := hd, hc := hc
    σM := σ, σ₂ := σ₂, σ' := σ', s := n - 1 + d.sS, Yb := steinbergBlocks d, πY := π₃, w := fun _ => 1
    a := firstWeights d, b' := blockWeights₂ d, ε := blockSigns d, k := expo d, eZ := eZ, Z₀ := Z₀
    fdL := fL', fdM := f₃, le := ⟨le_sup_right, le_sup_left⟩, galM := gX, galM' := gX'
    gal := galDown g₃ (le_sup_right.trans le_sup_left), gal' := g₃, representativesBlockwise := rX
    secondCosetRepresentatives := ⟨fun i => (m₂ i).2, r₂⟩
    cyc := fun g hg => by
      obtain ⟨h, hh, hx⟩ := cX g hg
      obtain ⟨i, hi, -⟩ := r₂ _ hx
      refine ⟨h * σ₂ i, CyclotomicMultiplicativity.mul_mem_HInf hh (m₂ i).1, ?_⟩
      rwa [mul_inv_rev, mul_assoc]
    rep := hYX, aut := fun t => (hπ₃ t).1, big := fun t => ((hJ t).2.2.2 _ le₃ f30).2
    sep := sep_up d hY fL0 f₂.1.fd (fun i => (hσ i).2.2) fun y => (m₂ y).2
    pos := by omega
    wtY := fun t j => ⟨((hπ t).wt j).1, fun g hg => ((hπ t).wt j).2 g (memSup.1 hg).1⟩
    weightAux := fun t => ChainGaloisWeightsUp.weightCondition_mono fM f₃ le₃ (hπ t).weightsAdmissible
    regZ := d.regZ, odd := odd_all hn d
    pol := fun t => ProductBaseChange.polEUp (Gal_anti le₃) (hπ t).pol
    sgn := sgn_all d
    pure := fun P hm hp => ⟨fun t => (hπ t).pure _ le₃ f30 P hm hp,
      fun t t' h h' => uniq hoff hn d hm hp (nz₃ P t h) (nz₃ P t' h')⟩
    drY := fun t => LocalGroupBaseChange.deRhamWeights_of_le hL f30 le₃ (hπ t).dr
    puY := exists_open_pureL_steinbergBlocks hL hP hA fL0 f30
    baseProduct := hZ, rep₀ := hZ'
    ty := fun P i => steinbergBlockSize d.M d.P₀ d.ks ((σ i)⁻¹ • P)
    atb := semistable_deRham_conjugate_steinbergBlocks hL hA fL0 hLL' (fun i => (hσ i).1) fun i => (hσ i).2.2
    locM := fun P i hm hp g hg => by simpa using gX.2 _ (inv_mem (hσ i).1) g (lX P hm hp hg)
    spl := fun P hm hp => ⟨(hloc P hm hp).1, fun g hg =>
      ⟨memSup.2 ⟨lX P hm hp hg, l₂ P hm (off P hp) hg⟩, l' P hm (off P hp) hg⟩⟩
    emb := fun P hm hp => hN₂ L' P hm hp ((hloc P hm hp).2.trans (Gal_anti le_sup_right))
    fd' := f', secondTower := t', galW := g', mem' := fun i => (m' i).1, reps' := r', extL := eL, extM := e'
    irr' := i', irr'' := i₂, mu := ProductBaseChange.muUp hLL' d.mu, repr := d.rep.mono (Gal_anti hLL')
    unr := ProductBaseChange.unrUp (Gal_anti hLL') d.unr, dr := LocalGroupBaseChange.deRhamWeights_of_le hL fL0 hLL' d.dr
    weightsAdmissible := ChainGaloisWeightsUp.weightCondition_mono d.fdL fL' hLL' d.weightsAdmissible
    polarisedCondition := fun hb => ProductBaseChange.polSUp (Gal_anti hLL') (d.polarisedCondition hb)
    jt := exists_jordanType_smul_eq_sum_symPowerProduct hoff hn d hY fL0 f₂.1.fd hLL' hD hd hc (fun i => (hσ i).2.2) fun y => (memSup.1 (m₂ y).2).1 }⟩

end SemistableCompatibility
end
end
