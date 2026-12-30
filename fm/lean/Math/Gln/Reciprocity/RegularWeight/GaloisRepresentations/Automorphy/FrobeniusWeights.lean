import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.InducedIrreducible
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.CliffordTheory
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.FieldExtension
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.CrystallineFrobenius
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.PureSummandDecomposition
open St World RegularReciprocity.AlmostEverywhereDual
variable {W : World}

theorem root_prod (s : Multiset ℂ) (u : ℂ) (x : ℂ) :
    ((s.map fun z => X - Polynomial.C (u * z)).prod).eval x = 0 ↔ ∃ z ∈ s, x = u * z := by
  rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem root_map {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Matrix (Fin n) (Fin n) (Ql p)) (q : Polynomial ℂ)
    (h : M.charpoly = q.map ι.symm.toRingHom) (z : Ql p) (hz : M.charpoly.IsRoot z) : q.eval (ι z) = 0 := by
  rw [h, Polynomial.IsRoot, Polynomial.eval_map] at hz
  have := congrArg ι hz
  rw [map_zero] at this
  rw [← this]
  change _ = ι.toRingHom (Polynomial.eval₂ ι.symm.toRingHom z q)
  rw [Polynomial.hom_eval₂]
  have e : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id ℂ := by ext x; simp
  rw [e]; rfl

theorem frobAbs (K : W.Calc) {p : ℕ} [Fact p.Prime] {F : Fld} (hF : Nice F) (ι : Ql p ≃+* ℂ) {n : ℕ} {ρ : Rep p n}
    {π : W.C F} {w : ℤ} (ha : Alg {π} w) (hmt : FrobeniusSatakeMatch ι {π} w ρ) :
    AEv fun P => ∀ f, IsFrob F P f → ∀ z, (ρ f⁻¹).val.charpoly.IsRoot z → ‖ι z‖ = Real.sqrt (qN F P) ^ w := by
  have temperedAtOfKFiniteVector_holds := (((K.a F hF).1 {π}).2.2.2.2.2.1 w ha).1
  obtain ⟨B0, hB⟩ := almostEvery_and₂ hmt temperedAtOfKFiniteVector_holds
  refine ⟨B0, fun P hP hO f hf z hz => ?_⟩
  have h12 := hB P hP hO
  have e := root_map ι _ _ (h12.1 f hf) z hz
  obtain ⟨s, hs, hx⟩ := (root_prod _ _ _).1 e
  rw [hx, norm_mul, h12.2 s hs, mul_one, norm_zpow]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]

theorem wtEq (B : Basic) (L : W.Laws) (K : W.Calc) {p : ℕ} [Fact p.Prime] {F : Fld} (hF : Nice F) (ι : Ql p ≃+* ℂ)
    {n r : ℕ} {d : Fin r → ℕ} {ρ : Rep p n} {σ : ∀ i, Rep p (d i)} (hsum : IsSum (Gal F) ρ σ) (hrep : IsRep F ρ)
    {w : ℤ} (hpur : AEv fun P => ∀ f, IsFrob F P f → ∀ z, (ρ f⁻¹).val.charpoly.IsRoot z → ‖ι z‖ = Real.sqrt (qN F P) ^ w)
    (i : Fin r) {π : W.C F} {w' : ℤ} (hmt : FrobeniusSatakeMatch ι {π} w' (σ i)) (ha : Alg {π} w') : w' = w := by
  have hFd := isFiniteOverRat_of_nice hF
  have temperedFromInduction_of_halfIntegral := (((K.a F hF).1 {π}).2.2.2.2.2.1 w' ha).1
  have crd := ((K.a F hF).1 {π}).1
  obtain ⟨P, hP, ⟨h1, h2⟩, h4, h5⟩ := exists_maximal_of_almostEvery B hFd (almostEvery_and₂ (almostEvery_and₂ hpur hmt) (almostEvery_and₂ temperedFromInduction_of_halfIntegral crd))
  have hfr := (B.frob F hFd).1 P hP
  obtain ⟨f, hf⟩ := hfr.2.2.2.1
  have hq1 : 1 < qN F P := by
    rw [hfr.2.1]; exact Nat.one_lt_pow (Nat.pos_iff_ne_zero.1 hfr.2.2.1) hfr.1
  have hprod := ((B.bn p n F ρ hFd hrep).2.2.2.2 (Fin r) d σ hsum).2.2.1 f⁻¹ (inv_mem hf.1)
  have hdvd : (σ i f⁻¹).val.charpoly ∣ (ρ f⁻¹).val.charpoly := by
    rw [hprod.2]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hne : satI ({π} : W.I F) P ≠ 0 := by
    intro h0; have := h5.2.1; rw [h0, rank_single] at this; simp at this
    exact absurd this.symm (ne_of_gt ((L.bas F hF π).1))
  obtain ⟨z', hz'⟩ := Multiset.exists_mem_of_ne_zero hne
  set c : ℂ := (Real.sqrt (qN F P) : ℂ)
  have e1 : ((((satI ({π} : W.I F) P).map fun z => X - Polynomial.C (c ^ w' * z)).prod).map ι.symm.toRingHom).eval
      (ι.symm (c ^ w' * z')) = 0 := by
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ ι.symm.toRingHom (ι.symm.toRingHom (c ^ w' * z')) _ = 0
    rw [Polynomial.eval₂_at_apply, (root_prod _ _ _).2 ⟨z', hz', rfl⟩, map_zero]
  rw [← h2 f hf] at e1
  have e2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd e1
  have n1 := h1 f hf _ e2
  rw [RingEquiv.apply_symm_apply, norm_mul, h4 z' hz', mul_one, norm_zpow] at n1
  have hc : ‖c‖ = Real.sqrt (qN F P) := by simp [c, Real.sqrt_nonneg]
  rw [hc] at n1
  have hs1 : 1 < Real.sqrt (qN F P) := by
    rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast (by omega : 1 < qN F P)
  exact zpow_right_injective₀ (by linarith) (ne_of_gt hs1) n1

theorem hodgeTateWeights_pure (L : W.Laws) {p : ℕ} [Fact p.Prime] {F : Fld} (hF : Nice F) (ι : Ql p ≃+* ℂ) {π : W.C F} {w : ℤ}
    {ν : HTw p} (h : WtI ι {π} w ν) :
    ∀ j j' : Qb →+* Ql p, (∀ x, ι (j' x) = star (ι (j x))) → ν j' = (ν j).map (w - ·) := by
  intro j j' hjj
  have hA := QuadraticBaseChangeMembers.alg_of_wt ι h
  have hr := (L.ram F hF π w hA).2 (ι.toRingHom.comp j)
  have eb : conjugateEmbedding₂ (ι.toRingHom.comp j) = ι.toRingHom.comp j' := by
    ext x; simp [conjugateEmbedding₂, hjj]
  have hs : ∀ jj, isobaricInfinityType ({π} : W.I F) jj = W.inf π jj := fun jj => by simp [isobaricInfinityType]
  have h1 := h j
  have h2 := h j'
  rw [hs] at h1 h2
  rw [eb, h1, h2, Multiset.map_map] at hr
  have inj : Function.Injective fun m : ℤ => (w : ℂ) / 2 - m := by
    intro a b hab
    have : (a : ℂ) = b := by simpa using hab
    exact_mod_cast this
  apply Multiset.map_injective inj
  rw [hr, Multiset.map_map]
  congr 1
  funext m
  simp only [Function.comp_apply]
  push_cast
  ring

end RegularReciprocity.PureSummandDecomposition
end
end
section
open scoped NumberField Polynomial Classical
open Polynomial NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CrystallineMatching
open St World
variable {W : World}

def CuspidalMatchIrreducible (W : World) : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ) (n : ℕ) (ρ : DworkFamily.St.Rep p n), IsCMNumberField₂ F →
  W.rk π = n → Alg (W := W) {π} w → Reg (W := W) {π} → DworkFamily.St.IsRep F ρ → IsSemisimpleOver F ρ → IsUnramifiedAlmostEverywhere F ρ → FrobeniusSatakeMatch (W := W) ι {π} w ρ → St.Irr F ρ

theorem cuspidalMatchIrreducible_of_laws (L : W.Laws) (h : GaloisRepresentationIrreducible) : CuspidalMatchIrreducible W := by
  intro p _ F ι π w n ρ hC hrk ha hreg hrep hss hunr hmt
  obtain ⟨_, hCM⟩ := id hC
  have hk : Nice F := ⟨inferInstance, Or.inr hCM⟩
  have hkF : IsTotallyRealOrCM F := Or.inr hCM
  have hpos : 0 < n := hrk ▸ (L.bas F hk π).1
  obtain ⟨φ, hc, hs, hi⟩ := L.up F n π hkF hrk
  let f : RamanujanSelberg.Form F := ⟨n, hpos, φ, hc⟩
  have hsat : HasSatakeAlmostEverywhere φ := GaloisAlmostEverywhereTransfer.satake_almostEverywhere_of_spherical (L.bas F hk π).2.1 hs
  have hreg' : UnitaryTraceFormula.RegAlgTw f ((n : ℤ) - 1 - w) := by
    intro τ
    obtain ⟨j, rfl⟩ := GaloisAlmostEverywhereTransfer.ext_emb F τ
    refine ⟨W.inf π j, hi j, ?_, fun z hz => ?_⟩
    · have := hreg j
      rwa [GaloisAlmostEverywhereTransfer.infinityType_singleton_eq] at this
    · obtain ⟨m, hm⟩ := ha j z (by rwa [GaloisAlmostEverywhereTransfer.infinityType_singleton_eq])
      exact ⟨-m, by rw [hm]; push_cast; ring⟩
  have hw : ((n : ℤ) - 1 - ((n : ℤ) - 1 - w)) = w := by ring
  have hAtt : AttachedAlmostEverywhere ι f.φ ((n : ℤ) - 1 - w) ρ := by
    obtain ⟨B1, hB1⟩ := hmt
    obtain ⟨B2, hB2⟩ := (L.bas F hk π).2.1
    refine ⟨B1 ∪ B2, fun P v hP hO hv => ⟨W.sat π P,
      hs P v hP hv (hB2 P hP (fun q hq => hO q (Finset.mem_union_right _ hq))), fun f' hf => ?_⟩⟩
    rw [hB1 P hP (fun q hq => hO q (Finset.mem_union_left _ hq)) f' hf, GaloisAlmostEverywhereTransfer.satake_singleton₂]
    simp only [heckePoly, GaloisAlmostEverywhereTransfer.place_norm_eq_qN hv, f, hw]
  exact h p F ι f _ hkF hreg' hsat ρ hrep hss hAtt

end RegularReciprocity.CrystallineMatching
end
end
section
open scoped NumberField Polynomial Classical Pointwise
open Polynomial NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CrystallineMatching
open St World

theorem frob_dec {k : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (hq : 0 < qN k P) {f : AbsGaloisRat} (hf : IsFrob k P f) : f ∈ DecompositionGroupAt P := by
  have hle : f • P ≤ P := by
    intro x hx
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hx
    have hxy : x = f • (f⁻¹ • x) := by simp
    rw [hxy]
    set y := f⁻¹ • x
    have hy : y ∈ P := hx
    have h1 := hf.2 y
    have h2 : y ^ qN k P ∈ P := by
      exact P.pow_mem_of_mem hy _ hq
    have := P.add_mem h1 h2
    simpa using this
  exact MulAction.mem_stabilizer_iff.2 ((CliffordConjugateSum.max_smul hP f).eq_of_le hP.ne_top hle)

theorem qN_le_of_smul_sub_pow_mem {K : Fld} {P : Ideal Zb} (hP : P.IsMaximal) {f : AbsGaloisRat} (hfK : f ∈ Gal K) {q : ℕ} (hq : 1 < q)
    (hfr : ∀ x : Zb, f • x - x ^ q ∈ P) : qN K P ≤ q := by
  have hI : (P.under (𝓞 K)).IsPrime := hP.isPrime.comap _
  have : IsDomain (𝓞 K ⧸ P.under (𝓞 K)) := Ideal.Quotient.isDomain _
  unfold qN
  by_cases hfin : Finite (𝓞 K ⧸ P.under (𝓞 K))
  swap
  · haveI := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    omega
  haveI := Fintype.ofFinite (𝓞 K ⧸ P.under (𝓞 K))
  rw [Nat.card_eq_fintype_card]
  have hdeg : (X ^ q - X : (𝓞 K ⧸ P.under (𝓞 K))[X]).natDegree = q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq]
  have hne : (X ^ q - X : (𝓞 K ⧸ P.under (𝓞 K))[X]) ≠ 0 := fun h => by rw [h] at hdeg; simp at hdeg; omega
  rw [← hdeg, ← Finset.card_univ]
  refine Polynomial.card_le_degree_of_subset_roots fun y _ => ?_
  rw [Polynomial.mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_pow, Ideal.Quotient.eq, Ideal.under, Ideal.mem_comap, map_sub, map_pow]
  have hfix : f • (algebraMap (𝓞 K) Zb x) = algebraMap (𝓞 K) Zb x := by
    apply RingOfIntegers.ext
    have h1 : ((algebraMap (𝓞 K) Zb x : Zb) : Qb) = ((x : K) : Qb) := rfl
    have h2 : ((f • (algebraMap (𝓞 K) Zb x) : Zb) : Qb) = f ((algebraMap (𝓞 K) Zb x : Zb) : Qb) := rfl
    rw [h2, h1]
    exact (IntermediateField.mem_fixingSubgroup_iff K f).1 hfK _ (x : K).2
  have := hfr (algebraMap (𝓞 K) Zb x)
  rw [hfix] at this
  have := P.neg_mem this
  simpa using this

theorem qN_eq_of_splits_completely (B : Basic) {F K : Fld} (fF : IsFiniteOverRat F) (fK : IsFiniteOverRat K) (hFK : F ≤ K) {P : Ideal Zb} (hP : P.IsMaximal)
    (hdec : DecompositionGroupAt P ⊓ Gal F ≤ Gal K) : qN K P = qN F P ∧ resDeg K P / resDeg F P = 1 := by
  obtain ⟨hb, h2, hpos, ⟨f, hf⟩, h5, -⟩ := (B.frob F fF).1 P hP
  obtain ⟨-, h2', hposK, -⟩ := (B.frob K fK).1 P hP
  obtain ⟨d, hd⟩ := (h5 K fK hFK).1
  have hqF : 1 < qN F P := h2 ▸ Nat.one_lt_pow hpos.ne' hb
  have hfK : f ∈ Gal K := hdec ⟨frob_dec hP (by omega) hf, hf.1⟩
  have hle := qN_le_of_smul_sub_pow_mem hP hfK hqF hf.2
  rw [h2', hd, pow_mul, ← h2] at hle
  have hd1 : d ≤ 1 := (Nat.pow_le_pow_iff_right hqF).1 (by simpa using hle)
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd; omega
  have hd' : d = 1 := by omega
  subst hd'
  rw [mul_one] at hd
  refine ⟨by rw [h2', h2, hd], by rw [hd, Nat.div_self hpos]⟩

end RegularReciprocity.CrystallineMatching
end
end
section
open scoped NumberField Polynomial Classical Pointwise
open Polynomial NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CrystallineMatching
open St World
variable {W : World}

def InducedPrimeMaximal₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (P : Ideal Zb), Ind j P → P.IsMaximal ∧ (p : Zb) ∈ P

def SphAtW (W : World) (A : Prop) (p : ℕ) {F : Fld} (π : W.C F) (P : Ideal Zb) : Prop :=
  ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → (A ∨ ∃ g ∈ GalP F, Q = g • P) → W.sph π Q

def CrystallineFrobeniusMatch₂ (W : World) (A : Prop) : Prop := RegularReciprocity.ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ) (n : ℕ) (ρ : DworkFamily.St.Rep p n)
  (P : Ideal Zb) (j : Qb →+* Ql p) (f : ℕ), IsCMNumberField₂ F → W.rk π = n → Alg (W := W) {π} w → Reg (W := W) {π} → DworkFamily.St.IsRep F ρ → IsSemisimpleOver F ρ →
  IsUnramifiedAlmostEverywhere F ρ → FrobeniusSatakeMatch (W := W) ι {π} w ρ → P.IsMaximal → DworkFamily.St.Ind j P → DworkFamily.St.qN F P = p ^ f → SphAtW W A p π P →
  DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j ρ) ∧ ∃ r, PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j ρ) r 0 ∧
    ∀ γ ∈ DworkFamily.St.localGaloisSubgroup j F P, PadicHodge.Deg γ 0 f → (r γ).charpoly =
      (((W.sat π P).map fun z => X - Polynomial.C ((Real.sqrt (DworkFamily.St.qN F P) : ℂ) ^ w * z)).prod).map ι.symm.toRingHom

theorem sph_orbit (B : Basic) (L : W.Laws) {F : Fld} [NumberField F] (nF : Nice F) (π : W.C F) {P : Ideal Zb}
    (hP : P.IsMaximal) (h0 : W.sph π P) (hc : ∀ c, IsComplexConjugationElement c → W.sph π (c • P)) : ∀ g ∈ GalP F, W.sph π (g • P) := by
  intro g hg
  obtain ⟨c, hcc⟩ := B.cm.1
  have fd : IsFiniteOverRat F := inferInstance
  obtain ⟨hmv, hor⟩ := ((B.cm.2.2.2.2 F fd).2.2.2 nF).2 c hcc
  have hcc2 : c * c = 1 := (B.cm.2.1 c hcc).1
  rcases hor g hg with h | h
  · exact ((L.bas F nF π).2.2.2.1 P hP g h).1.2 h0
  · have hinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc2
    have h1 : c⁻¹ * (c * g) * c ∈ Gal F := (hmv _).1 h
    rw [hinv, ← mul_assoc, hcc2, one_mul] at h1
    have e : g • P = (g * c) • (c • P) := by rw [smul_smul, mul_assoc, hcc2, mul_one]
    rw [e]
    exact ((L.bas F nF π).2.2.2.1 (c • P) (CliffordConjugateSum.max_smul hP c) (g * c) h1).1.2 (hc c hcc)

end RegularReciprocity.CrystallineMatching
end
end
section
open scoped NumberField Polynomial Classical Pointwise
open Polynomial NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CrystallineMatching
open St World
variable {W : World}

theorem core (B : Basic) (L : W.Laws) (K : W.Calc) (U : GaloisRepresentationUnique) (Q : W.QuadBC) (IM : InducedPrimeMaximal₂) {A : Prop} (cr : CrystallineFrobeniusMatch₂ W A)
    (l3 : GaloisRepExistsAlmostEverywhere) (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (f : RamanujanSelberg.Form F) (e : ℤ)
    (hF : IsTotallyRealOrCM F) (hr : UnitaryTraceFormula.RegAlgTw f e) (hs : HasSatakeAlmostEverywhere f.φ) (ρ : Rep p f.n) (hrep : IsRep F ρ) (hss : IsSemisimpleOver F ρ)
    (hatt : AttachedAlmostEverywhere ι f.φ e ρ) (P : Ideal Zb) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) (j : Qb →+* Ql p) (m : ℕ) (hj : Ind j P)
    (hv : v.asIdeal = P.under (𝓞 F)) (hm : qN F P = p ^ m) (ha : RamanujanSelberg.Sat v f.φ a)
    (hsph : ∀ π : W.C F, (∀ (P' : Ideal Zb) (v' : RamanujanSelberg.Pl F) a', P'.IsMaximal → v'.asIdeal = P'.under (𝓞 F) →
      RamanujanSelberg.Sat v' f.φ a' → W.sph π P') → SphAtW W A p π P) :
    IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧
      ∃ r, PadicHodge.IsWeilDeligneRepOf (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) r 0 ∧ ∀ γ ∈ localGaloisSubgroup j F P, PadicHodge.Deg γ 0 m →
        (r γ).charpoly = (heckePoly ((f.n : ℤ) - 1 - e) v a).map ι.symm.toRingHom := by
  obtain ⟨hP, hpP⟩ := IM p j P hj
  obtain ⟨ρ0, r0, s0, u0, a0⟩ := l3 p F ι f e hF hr hs
  have hunr : IsUnramifiedAlmostEverywhere F ρ := CliffordConjugateSum.unrAE_of_iso (U p f.n F ι f.φ e ρ ρ0 f.cusp hrep r0 hss s0 hatt a0) u0
  obtain ⟨π, hrk, hsa, alg, reg, hmtf⟩ := CliffordConjugateSum.model L F hF ι f e hr
  have hmt := hmtf ρ hatt
  have hS := hsph π fun P' v' a' h1 h2 h3 => (hsa P' v' a' h1 h2 h3).1
  have hsat := (hsa P v a hP hv ha)
  have nF : Nice F := ⟨inferInstance, hF⟩
  obtain ⟨E, π', hE, -, hcm, hbc⟩ := Q F nF π _ p F alg Fact.out inferInstance
  obtain ⟨_, hcm'⟩ := hcm
  have nK : Nice (F ⊔ E) := ⟨inferInstance, Or.inr hcm'⟩
  have hle : F ≤ F ⊔ E := le_sup_left
  have fdK : IsFiniteOverRat (F ⊔ E) := inferInstance
  have fdF : IsFiniteOverRat F := inferInstance
  have hres := (B.ops p f.n F ρ inferInstance hrep).2.2.2.2.2 (F ⊔ E) fdK hle
  have hrepK := hres.1
  have hunrK := hres.2.2.2.1 hunr
  have hssK := (B.bn p f.n F ρ inferInstance hrep).2.2.1 (F ⊔ E) fdK hle hss
  have hmt' : FrobeniusSatakeMatch ι {π'} _ ρ := (((K.m F nF p ι f.n {π} _ ρ hrep hunr).2 hmt).2.2.2.1 (F ⊔ E) {π'} nK hle).1 hbc
  have hrk' : W.rk π' = f.n := by
    have := ((K.m (F ⊔ E) nK p ι f.n {π'} _ ρ hrepK hunrK).2 hmt').1
    rwa [CliffordConjugateSum.rank_single] at this
  have alg' : Alg {π'} ((f.n : ℤ) - 1 - e) := fun J z hz =>
    alg J z (by rwa [L.baseChangeInput F (F ⊔ E) nF nK hle {π} {π'} hbc J] at hz)
  have reg' : Reg {π'} := fun J => by rw [L.baseChangeInput F (F ⊔ E) nF nK hle {π} {π'} hbc J]; exact reg J
  have hgal : Gal (F ⊔ E) = Gal F ⊓ Gal E := (B.gal.1 F E).2.1
  have hdec : DecompositionGroupAt P ⊓ Gal F ≤ Gal (F ⊔ E) := by
    rw [hgal]
    exact le_inf inf_le_right (inf_le_left.trans (hE.2.2 P hP hpP))
  obtain ⟨hqK, hdeg⟩ := qN_eq_of_splits_completely B fdF fdK hle hP hdec
  have sph' : SphAtW W A p π' P := fun Q' hQ hpQ hA => by
    have h1 := hS Q' hQ hpQ (hA.imp id fun ⟨g, hg, he⟩ => ⟨g, ExtensionStableClasses.galPAnti hle hg, he⟩)
    have := (L.bcx F (F ⊔ E) nF nK hle {π} {π'} hbc Q' hQ ((CliffordConjugateSum.sphI_singleton_iff₂ π Q').2 h1)).1
    exact (CliffordConjugateSum.sphI_singleton_iff₂ π' Q').1 this
  have hsat' : W.sat π' P = a := by
    have := (L.bcx F (F ⊔ E) nF nK hle {π} {π'} hbc P hP ((CliffordConjugateSum.sphI_singleton_iff₂ π P).2 hsat.1)).2
    rw [CliffordConjugateSum.satI_singleton, CliffordConjugateSum.satI_singleton, hdeg, hsat.2] at this
    simpa using this
  have h1 := cr p (F ⊔ E) ι π' _ f.n ρ P j m ⟨inferInstance, hcm'⟩ hrk' alg' reg' hrepK hssK hunrK hmt' hP hj
    (hqK.trans hm) sph'
  have hloc : localGaloisSubgroup j (F ⊔ E) P = localGaloisSubgroup j F P := by
    unfold localGaloisSubgroup
    congr 1
    rw [hgal]
    apply le_antisymm
    · exact inf_le_inf_left _ inf_le_left
    · exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans (hE.2.2 P hP hpP)))
  rw [hloc, hsat', hqK] at h1
  obtain ⟨hc, r, hw, hch⟩ := h1
  refine ⟨hc, r, hw, fun γ hγ hd => ?_⟩
  rw [hch γ hγ hd]
  simp only [heckePoly, CliffordConjugateSum.q_eq_qN_of_asIdeal_eq_under hv]

end RegularReciprocity.CrystallineMatching
end
end
section
open scoped NumberField Polynomial Classical Pointwise
open Polynomial NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.CrystallineMatching
open St World
variable {W : World}

theorem crystalline_match_of_laws (B : Basic) (L : W.Laws) (K : W.Calc) (U : GaloisRepresentationUnique) (Q : W.QuadBC) (IM : InducedPrimeMaximal₂)
    (l3 : GaloisRepExistsAlmostEverywhere) (cr : CrystallineFrobeniusMatch₂ W False) : CrystallineFrobeniusMatch := by
  intro p _ F _ ι f e hF hr hs ρ hrep hss hatt P v a j m hj hv hm ha hconj
  refine core B L K U Q IM cr l3 p F ι f e hF hr hs ρ hrep hss hatt P v a j m hj hv hm ha fun π hπ => ?_
  obtain ⟨hP, -⟩ := IM p j P hj
  rintro Q' - - (h | ⟨g, hg, rfl⟩)
  · exact h.elim
  refine sph_orbit B L ⟨inferInstance, hF⟩ π hP (hπ P v a hP hv ha) (fun c hcc => ?_) g hg
  obtain ⟨v', hv'⟩ := CliffordConjugateSum.exists_place_under_maximal F (CliffordConjugateSum.max_smul hP c)
  obtain ⟨a', ha'⟩ := hconj v' ⟨c, P, hcc, hP, hv, hv'⟩
  exact hπ _ v' a' (CliffordConjugateSum.max_smul hP c) hv' ha'

theorem crystalline_match_all_of_laws (B : Basic) (L : W.Laws) (K : W.Calc) (U : GaloisRepresentationUnique) (Q : W.QuadBC) (IM : InducedPrimeMaximal₂)
    (l3 : GaloisRepExistsAlmostEverywhere) (cr : CrystallineFrobeniusMatch₂ W True) : CrystallineFrobeniusUnramifiedOverP := by
  intro p _ F _ ι f e hF hr hs hall ρ hrep hss hatt P v a j m hj hv hm ha
  refine core B L K U Q IM cr l3 p F ι f e hF hr hs ρ hrep hss hatt P v a j m hj hv hm ha fun π hπ => ?_
  intro Q' hQ hpQ _
  obtain ⟨v', hv'⟩ := CliffordConjugateSum.exists_place_under_maximal F hQ
  obtain ⟨a', ha'⟩ := hall v' (by rw [hv', Ideal.mem_comap, map_natCast]; exact hpQ)
  exact hπ Q' v' a' hQ hv' ha'

end RegularReciprocity.CrystallineMatching
end
end
