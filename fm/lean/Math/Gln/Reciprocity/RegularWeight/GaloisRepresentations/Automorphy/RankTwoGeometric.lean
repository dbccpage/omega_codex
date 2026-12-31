import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.InducedIrreducible
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.RankTwo
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.PolarisedForms
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.PotentiallySemistable
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.RankTwoGeometric
open St World RegularReciprocity.AlmostEverywhereDual RegularReciprocity.QuadraticBaseChangeMembers
def GeometricCMRank (W : World) (k : Kind) (n : ℕ) : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ) (ρ : Rep p n), IsCMNumberField₂ F →
  W.rk π = n → Alg {π} w → Reg {π} → IsRep F ρ → IsSemisimpleOver F ρ → IsUnramifiedAlmostEverywhere F ρ → FrobeniusSatakeMatch ι {π} w ρ → ∃ μ, RegGeom k F μ ρ
theorem char_aut {W : World} (H : Hodge) (L : W.Laws) {p d : ℕ} [Fact p.Prime] {F : Fld} (hF : Nice F) (ι : Ql p ≃+* ℂ) {k : Kind}
    {ν : HTw p} {σ : Rep p d} (h : d = 1) (g : Geo k F ν σ) : W.Aut F ι ν σ := by
  subst h
  exact L.char F hF p ι ν σ ((H.kind p 1 k F ν σ (isFiniteOverRat_of_nice hF)).2 g)
theorem irreducible_of_rank_two (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (k : Kind) (hP : GeometricSummands k) (p : ℕ) [Fact p.Prime] (F : Fld)
    (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ) (n : ℕ) (μ : HTw p) (ρ : Rep p n) (h2 : n = 2) (hF : Nice F) (ha : Alg {π} w) (hss : IsSemisimpleOver F ρ)
    (hrg : RegGeom k F μ ρ) (hmt : FrobeniusSatakeMatch ι {π} w ρ) : Irr F ρ := by
  have hFd := isFiniteOverRat_of_nice hF
  have hrep := hrg.rep
  have hunr := hrg.unr
  have hgeo := regGeom_iff.1 hrg
  obtain ⟨r, d, σ, hsum, hσ⟩ := (B.bn p n F ρ hFd hrep).2.2.2.1 hss
  obtain ⟨ν, hν⟩ := hP p n F (Fin r) d μ ρ σ hFd hsum hgeo.1
  have hμ : μ = fun j => ∑ i, ν i j := (H.uniq p n k k F μ _ ρ hFd hgeo.1 (H.sum p n k F (Fin r) d ν ρ σ hFd hsum hν)).1
  have hreg : ∀ i, RegGeom k F (ν i) (σ i) := fun i => regGeom_iff.2 ⟨hν i, fun j => by
    have h1 := hgeo.2 j
    rw [hμ] at h1
    exact Multiset.nodup_of_le (Finset.single_le_sum (f := fun i => ν i j) (fun i _ => zero_le) (Finset.mem_univ i)) h1⟩
  have hsumI := (B.bn p n F ρ hFd hrep).2.2.2.2 (Fin r) d σ hsum
  by_cases hone : ∃ i, d i = n
  · obtain ⟨i, hi⟩ := hone
    refine irr_of_trace B hFd hi ρ (σ i) hrep (hσ i).2.1 (hσ i).2.2 fun g hg => ?_
    have e := hsumI.2.1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi] at e
    have z : ∑ j ∈ Finset.univ.erase i, d j = 0 := by omega
    have em : Finset.univ.erase i = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
      have := Finset.sum_eq_zero_iff.1 z j hj
      have := (hσ j).1
      omega
    rw [(hsumI.2.2.1 g hg).1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), em, Finset.sum_empty, add_zero]
  have d1 : ∀ i, d i = 1 := fun i => by
    have a : d i ≤ ∑ j, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have b := (hσ i).1
    have c : d i ≠ n := fun h => hone ⟨i, h⟩
    have e := hsumI.2.1
    omega
  have haut : ∀ i, W.Aut F ι (ν i) (σ i) := fun i => char_aut H L hF ι (d1 i) (hν i)
  choose πs ws hmts hwts using haut
  have hw : ∀ i, ws i = w := weight_eq B L K hF ι hsum hrep (fun i => ⟨(hσ i).1, (hσ i).2.1⟩) ha hmt hmts
    (fun i => alg_of_wt ι (hwts i))
  have hmtS : FrobeniusSatakeMatch ι (∑ i, ({πs i} : W.I F)) w ρ := by
    refine (K.s F hF p ι n w ρ (Fin r) d σ (fun i => {πs i}) hrep hunr fun i => ⟨(hσ i).2.1, (hν i).unr, ?_⟩).2
      fun g hg => (hsumI.2.2.1 g hg).1
    rw [← hw i]; exact hmts i
  have hπ : ({π} : W.I F) = ∑ i, ({πs i} : W.I F) := ((((K.m F hF p ι n {π} w ρ hrep hunr).2 hmt).2.2.1 _ w hmtS).1 rfl)
  have hr : r = 1 := by
    have := congrArg Multiset.card hπ
    rw [map_sum_card] at this; simpa using this.symm
  subst hr
  exact (hone ⟨0, by rw [hsumI.2.1]; simp⟩).elim

theorem exists_regGeom_of_regular (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (k : Kind) (n : ℕ) (hgal : W.GaloisRepOfForms False) (hgeoC : GeometricCMRank W k n)
    (p : ℕ) [Fact p.Prime] (F : Fld) (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ) (ρ : Rep p n) (hF : Nice F) (ha : Alg {π} w) (hreg : Reg {π})
    (hrep : IsRep F ρ) (hss : IsSemisimpleOver F ρ) (hmt : FrobeniusSatakeMatch ι {π} w ρ) : ∃ μ, RegGeom k F μ ρ := by
  have hFd := isFiniteOverRat_of_nice hF
  have crd := ((K.a F hF).1 {π}).1
  obtain ⟨P, hP, h1, h2⟩ := exists_maximal_of_almostEvery B hFd (almostEvery_and₂ hmt crd)
  obtain ⟨f, hf⟩ := ((B.frob F hFd).1 P hP).2.2.2.1
  have hn : W.rk π = n := by
    have e := congrArg Polynomial.natDegree (h1 f hf)
    have em : ((satI ({π} : W.I F) P).map fun z => X - Polynomial.C ((Real.sqrt (qN F P) : ℂ) ^ w * z)) =
        ((satI ({π} : W.I F) P).map (((Real.sqrt (qN F P) : ℂ) ^ w) * ·)).map fun a => X - Polynomial.C a := by
      rw [Multiset.map_map]; rfl
    rw [Matrix.charpoly_natDegree_eq_dim, Polynomial.natDegree_map_eq_of_injective ι.symm.injective, em,
      Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, h2.2.1, rank_single] at e
    simpa using e.symm
  obtain ⟨ρ', hrep', hss', hunr', hmt'⟩ := hgal F hF p ι π w n hn ha hreg (fun h => h.elim)
  have cont : ∀ τ : Rep p n, IsRep F τ → ContinuousOn (trc τ) (Gal F) := fun τ hτ =>
    (continuous_id.matrix_trace).comp_continuousOn hτ.2
  have hnpos : 0 < n := hn ▸ (L.bas F hF π).1
  have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  have htr : ∀ g ∈ Gal F, trc ρ' g = trc ρ g := by
    refine B.dense p F (trc ρ') (trc ρ) hFd (cont ρ' hrep') (cont ρ hrep) ?_
    refine almostAll_mono (almostEvery_and₂ hmt hmt') fun P _ h f hf => ?_
    unfold trc
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, h.1 f hf, h.2 f hf]
  have hiso := (B.bn p n F ρ' hFd hrep').1 ρ hrep hss' hss htr
  have hunr := ((B.ops p n F ρ' hFd hrep').2.2.2.2.1 ρ hiso).2.2.2.2.2.1 hunr'
  obtain ⟨E, π', hE, -, hC, hbc⟩ := quadBC_aux W B L K F hF π w 2 F ha Nat.prime_two hFd
  have Kf := (B.gal.1 F E).2.2.1 hFd (finiteDimensional_of_imSplit hE)
  have hN : Nice (F ⊔ E) := ((B.cm.2.2.2.2 _ Kf).2.2.1.1 hC).1
  have hle : F ≤ F ⊔ E := le_sup_left
  have hmt2 : FrobeniusSatakeMatch ι {π'} w ρ := (((K.m F hF p ι n {π} w ρ hrep hunr).2 hmt).2.2.2.1 (F ⊔ E) {π'} hN hle).1 hbc
  have hinf := L.baseChangeInput F (F ⊔ E) hF hN hle {π} {π'} hbc
  have ha2 : Alg ({π'} : W.I (F ⊔ E)) w := fun j z hz => ha j z (by rwa [hinf j] at hz)
  have hreg2 : Reg ({π'} : W.I (F ⊔ E)) := fun j => by rw [hinf j]; exact hreg j
  have hrk2 : W.rk π' = n := by
    rw [← rank_single, (((K.a F hF).2.2 (F ⊔ E) hN hle).1 {π} {π'} hbc).1, rank_single, hn]
  have hops := (B.ops p n F ρ hFd hrep).2.2.2.2.2 (F ⊔ E) Kf hle
  obtain ⟨μ, hμ⟩ := hgeoC p (F ⊔ E) ι π' w ρ hC hrk2 ha2 hreg2 hops.1
    ((B.bn p n F ρ hFd hrep).2.2.1 (F ⊔ E) Kf hle hss) (hops.2.2.2.1 hunr) hmt2
  exact ⟨μ, regGeom_iff.2 ⟨H.desc p n k F (F ⊔ E) μ ρ Kf hle hrep (regGeom_iff.1 hμ).1, (regGeom_iff.1 hμ).2⟩⟩


theorem l3two {W : World} (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (S : W.Skel) {k : Kind} (hP : GeometricSummands k) (l3 : GaloisRepExistsAlmostEverywhere)
    (g : GeometricCMRank W k 2) : GaloisRepresentationRankTwo k := by
  intro p _ F _ ι f e a b c h2
  obtain ⟨ρ, x, y, -, z⟩ := l3 p F ι f e a b c
  obtain ⟨π, -, al, rg, br⟩ := (S.ra F a).1 f e b c
  have m := ((br p ι).1 ρ).1 z
  obtain ⟨μ, hμ⟩ := exists_regGeom_of_regular W B H L K k f.n (S.galoisRepOfForms_false_of_exists l3) (h2 ▸ g) p F ι π _ ρ ⟨_, a⟩ al rg x y m
  exact ⟨ρ, μ, hμ, irreducible_of_rank_two W B H L K k hP p F ι π _ _ μ ρ h2 ⟨_, a⟩ al y hμ m, z⟩
end RegularReciprocity.RankTwoGeometric
end
end
section
open scoped NumberField Polynomial Classical Pointwise
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.PolarisedGeometricWeights₂
open St World GaloisAlmostEverywhereTransfer
theorem comparison_ra2 (W : World) (L : W.Laws) (F : Fld) [NumberField F] (hF : IsTotallyRealOrCM F) (f : RamanujanSelberg.Form F) (e : ℤ)
    (hr : UnitaryTraceFormula.RegAlgTw f e) (hs : HasSatakeAlmostEverywhere f.φ) : ∃ π : W.C F, (∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F) a, P.IsMaximal → v.asIdeal = P.under (𝓞 F) →
      RamanujanSelberg.Sat v f.φ a → W.sph π P ∧ W.sat π P = a) ∧ W.rk π = f.n ∧
    Alg {π} ((f.n : ℤ) - 1 - e) ∧ Reg {π} ∧ ForAllPrimes fun p _ => ∀ (ι : Ql p ≃+* ℂ),
      (∀ ρ : Rep p f.n, AttachedAlmostEverywhere ι f.φ e ρ ↔ FrobeniusSatakeMatch ι {π} ((f.n : ℤ) - 1 - e) ρ) ∧
      ∀ μ, Wt ι f.φ e μ ↔ WtI ι {π} ((f.n : ℤ) - 1 - e) μ := by
  obtain ⟨π, hrk, hsa, hin⟩ := L.down F f.n f.φ hF f.pos f.cusp
  obtain ⟨B2, hB2⟩ := good_set hs
  refine ⟨π, hsa, hrk, fun j z hz => ?_, fun j => ?_, fun p _ ι => ⟨fun ρ => ⟨?_, ?_⟩, fun μ => ⟨?_, ?_⟩⟩⟩
  · rw [infinityType_singleton_eq] at hz
    obtain ⟨l, hl, -, hm⟩ := hr (j.comp (algebraMap F Qb))
    rw [hin j l hl] at hz
    obtain ⟨m, hm⟩ := hm z hz
    exact ⟨-m, by push_cast; linear_combination hm⟩
  · rw [infinityType_singleton_eq]
    obtain ⟨l, hl, hnd, -⟩ := hr (j.comp (algebraMap F Qb))
    rw [hin j l hl]
    exact hnd
  · rintro ⟨B1, hB1⟩
    refine ⟨B1, fun P hP hO f' hf => ?_⟩
    obtain ⟨v, hv⟩ := exists_place_asIdeal_eq_under F hP
    obtain ⟨a, ha, hm⟩ := hB1 P v hP hO hv
    rw [hm f' hf, satake_singleton₂, (hsa P v a hP hv ha).2]
    simp only [heckePoly, place_norm_eq_qN hv]
  · rintro ⟨B1, hB1⟩
    refine ⟨B1 ∪ B2, fun P v hP hO hv => ?_⟩
    obtain ⟨a, ha⟩ := hB2 P v hP (fun q hq => hO q (Finset.mem_union_right _ hq)) hv
    refine ⟨a, ha, fun f' hf => ?_⟩
    rw [hB1 P hP (fun q hq => hO q (Finset.mem_union_left _ hq)) f' hf, satake_singleton₂, (hsa P v a hP hv ha).2]
    simp only [heckePoly, place_norm_eq_qN hv]
  · intro hw j
    rw [infinityType_singleton_eq, hin _ _ (hw j)]
    congr 1
    funext m
    push_cast
    ring
  · intro hw j
    obtain ⟨l, hl, -, -⟩ := hr ((ι.toRingHom.comp j).comp (algebraMap F Qb))
    have h2 := hw j
    rw [infinityType_singleton_eq, hin _ l hl] at h2
    rw [h2] at hl
    have e2 : ((μ j).map fun m : ℤ => (((f.n : ℤ) - 1 - e : ℤ) : ℂ) / 2 - m) =
        (μ j).map fun m : ℤ => ((f.n : ℂ) - 1 - e) / 2 - m := by
      congr 1
      funext m
      push_cast
      ring
    rw [e2] at hl
    exact hl

def GeometricPolarisedWeights (W : World) (k : Kind) : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ) (n : ℕ) (ρ : Rep p n), Nice F →
  W.rk π = n → Alg {π} w → Reg {π} → IsPolarisedIf (W := W) True {π} → IsRep F ρ → IsSemisimpleOver F ρ → IsUnramifiedAlmostEverywhere F ρ →
  FrobeniusSatakeMatch ι {π} w ρ → ∃ μ, Geo k F μ ρ ∧ WtI ι {π} w μ
theorem l3pol {W : World} (B : Basic) (L : W.Laws) {k : Kind} (g : GeometricPolarisedWeights W k) : GaloisRepresentationPolarised k := by
  intro p _ F _ ι f e hF hr hs ⟨η, h1, h2, h3, h4⟩
  have hN : Nice F := ⟨inferInstance, hF⟩
  obtain ⟨π, hsa, hrk, al, rg, br⟩ := comparison_ra2 W L F hF f e hr hs
  obtain ⟨B2, hB2⟩ := good_set hs
  have pa : IsPolarisedIf (W := W) True {π} := fun _ => ⟨η, ⟨h1, h2, h3⟩, fun c hc => by
    obtain ⟨B1, hB1⟩ := h4 c hc
    have fr := B.frob F inferInstance
    have ae : AEv fun P => P.IsMaximal ∧ Off B2 P := ⟨B2, fun P a b => ⟨a, b⟩⟩
    obtain ⟨B3, hB3⟩ := (fr.2.2 _ ae).2
    refine ⟨B1 ∪ B3, fun P hP hO f' hf => ?_⟩
    have o1 : Off B1 P := fun q hq => hO q (Finset.mem_union_left _ hq)
    have o3 := hB3 P hP fun q hq => hO q (Finset.mem_union_right _ hq)
    obtain ⟨v, hv⟩ := exists_place_asIdeal_eq_under F hP
    obtain ⟨v', hv'⟩ := exists_place_asIdeal_eq_under F (o3 c).1
    obtain ⟨a, ha⟩ := hB2 P v hP (by simpa using (o3 1).2) hv
    obtain ⟨a', ha'⟩ := hB2 _ v' (o3 c).1 (o3 c).2 hv'
    rw [satake_singleton₂, satake_singleton₂, (hsa P v a hP hv ha).2, (hsa _ v' a' (o3 c).1 hv' ha').2]
    exact hB1 P v v' a a' f' hP o1 hv hv' ha ha' hf⟩
  obtain ⟨ρ, r, s, u, m⟩ := L.gal F hN p ι π _ f.n hrk al rg pa
  obtain ⟨μ, x, y⟩ := g p F ι π _ _ ρ hN hrk al rg pa r s u m
  refine ⟨ρ, μ, regGeom_iff.2 ⟨x, fun j => ?_⟩, s, ((br p ι).2 μ).2 y, ((br p ι).1 ρ).2 m⟩
  have := rg (ι.toRingHom.comp j)
  rw [y j] at this
  exact Multiset.Nodup.of_map _ this
end RegularReciprocity.PolarisedGeometricWeights₂
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.PotentiallySemistableGeometric
open St World RegularReciprocity.AlmostEverywhereDual RegularReciprocity.QuadraticBaseChangeMembers
def GeometricCMUnnamedWeights (W : World) (k : Kind) : Prop := ForAllPrimes fun p _ => ∀ (F : Fld) (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ) (n : ℕ) (ρ : Rep p n), IsCMNumberField₂ F →
  W.rk π = n → Alg {π} w → Reg {π} → IsRep F ρ → IsSemisimpleOver F ρ → IsUnramifiedAlmostEverywhere F ρ → FrobeniusSatakeMatch ι {π} w ρ → ∃ μ, Geo k F μ ρ
theorem exists_geo_of_regular (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (k : Kind) (n : ℕ) (hgal : W.GaloisRepOfForms False) (hgeoC : GeometricCMUnnamedWeights W k)
    (p : ℕ) [Fact p.Prime] (F : Fld) (ι : Ql p ≃+* ℂ) (π : W.C F) (w : ℤ) (ρ : Rep p n) (hF : Nice F) (ha : Alg {π} w) (hreg : Reg {π})
    (hrep : IsRep F ρ) (hss : IsSemisimpleOver F ρ) (hmt : FrobeniusSatakeMatch ι {π} w ρ) : ∃ μ, Geo k F μ ρ := by
  have hFd := isFiniteOverRat_of_nice hF
  have crd := ((K.a F hF).1 {π}).1
  obtain ⟨P, hP, h1, h2⟩ := exists_maximal_of_almostEvery B hFd (almostEvery_and₂ hmt crd)
  obtain ⟨f, hf⟩ := ((B.frob F hFd).1 P hP).2.2.2.1
  have hn : W.rk π = n := by
    have e := congrArg Polynomial.natDegree (h1 f hf)
    have em : ((satI ({π} : W.I F) P).map fun z => X - Polynomial.C ((Real.sqrt (qN F P) : ℂ) ^ w * z)) =
        ((satI ({π} : W.I F) P).map (((Real.sqrt (qN F P) : ℂ) ^ w) * ·)).map fun a => X - Polynomial.C a := by
      rw [Multiset.map_map]; rfl
    rw [Matrix.charpoly_natDegree_eq_dim, Polynomial.natDegree_map_eq_of_injective ι.symm.injective, em,
      Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, h2.2.1, rank_single] at e
    simpa using e.symm
  obtain ⟨ρ', hrep', hss', hunr', hmt'⟩ := hgal F hF p ι π w n hn ha hreg (fun h => h.elim)
  have cont : ∀ τ : Rep p n, IsRep F τ → ContinuousOn (trc τ) (Gal F) := fun τ hτ =>
    (continuous_id.matrix_trace).comp_continuousOn hτ.2
  have hnpos : 0 < n := hn ▸ (L.bas F hF π).1
  have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  have htr : ∀ g ∈ Gal F, trc ρ' g = trc ρ g := by
    refine B.dense p F (trc ρ') (trc ρ) hFd (cont ρ' hrep') (cont ρ hrep) ?_
    refine almostAll_mono (almostEvery_and₂ hmt hmt') fun P _ h f hf => ?_
    unfold trc
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, h.1 f hf, h.2 f hf]
  have hiso := (B.bn p n F ρ' hFd hrep').1 ρ hrep hss' hss htr
  have hunr := ((B.ops p n F ρ' hFd hrep').2.2.2.2.1 ρ hiso).2.2.2.2.2.1 hunr'
  obtain ⟨E, π', hE, -, hC, hbc⟩ := quadBC_aux W B L K F hF π w 2 F ha Nat.prime_two hFd
  have Kf := (B.gal.1 F E).2.2.1 hFd (finiteDimensional_of_imSplit hE)
  have hN : Nice (F ⊔ E) := ((B.cm.2.2.2.2 _ Kf).2.2.1.1 hC).1
  have hle : F ≤ F ⊔ E := le_sup_left
  have hmt2 : FrobeniusSatakeMatch ι {π'} w ρ := (((K.m F hF p ι n {π} w ρ hrep hunr).2 hmt).2.2.2.1 (F ⊔ E) {π'} hN hle).1 hbc
  have hinf := L.baseChangeInput F (F ⊔ E) hF hN hle {π} {π'} hbc
  have ha2 : Alg ({π'} : W.I (F ⊔ E)) w := fun j z hz => ha j z (by rwa [hinf j] at hz)
  have hreg2 : Reg ({π'} : W.I (F ⊔ E)) := fun j => by rw [hinf j]; exact hreg j
  have hrk2 : W.rk π' = n := by
    rw [← rank_single, (((K.a F hF).2.2 (F ⊔ E) hN hle).1 {π} {π'} hbc).1, rank_single, hn]
  have hops := (B.ops p n F ρ hFd hrep).2.2.2.2.2 (F ⊔ E) Kf hle
  obtain ⟨μ, hμ⟩ := hgeoC p (F ⊔ E) ι π' w n ρ hC hrk2 ha2 hreg2 hops.1
    ((B.bn p n F ρ hFd hrep).2.2.1 (F ⊔ E) Kf hle hss) (hops.2.2.2.1 hunr) hmt2
  exact ⟨μ, H.desc p n k F (F ⊔ E) μ ρ Kf hle hrep hμ⟩



theorem galoisRepPotSemistable_of₂ {W : World} (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (S : W.Skel) (l3 : GaloisRepExistsAlmostEverywhere) (g : GeometricCMUnnamedWeights W .pst) : GaloisRepPotSemistable := by
  intro p _ F _ ι f e a b c ρ x y z
  obtain ⟨π, -, al, rg, br⟩ := (S.ra F a).1 f e b c
  obtain ⟨μ, hμ⟩ := exists_geo_of_regular W B H L K .pst f.n (S.galoisRepOfForms_false_of_exists l3) g p F ι π _ ρ ⟨_, a⟩ al rg x y (((br p ι).1 ρ).1 z)
  exact ⟨hμ.unr, fun P h1 h2 => ⟨(hμ.loc P h1 h2).1, fun j hj => ((hμ.loc P h1 h2).2 j hj).1⟩⟩
end RegularReciprocity.PotentiallySemistableGeometric
end
end
