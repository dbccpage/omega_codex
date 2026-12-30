import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section
open NumberField
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GramBoundFromSpanning
variable {l m : ℕ} [Fact l.Prime]

theorem hinfSubgroup_le_galois (L : Fld) : FramedDeformation.CyclotomicTowerGroup l L ≤ Gal L := by unfold FramedDeformation.CyclotomicTowerGroup; exact inf_le_left

theorem trace_single (Z : Matrix (Fin m) (Fin m) (Ql l)) (i j : Fin m) :
    (Matrix.of (fun a b => if a = j ∧ b = i then (1 : Ql l) else 0) * Z).trace = Z i j := by
  simp [Matrix.trace, Matrix.mul_apply, ite_and]

theorem eq_zero_of_trace (Z : Matrix (Fin m) (Fin m) (Ql l)) (h : ∀ Y, (Y * Z).trace = 0) : Z = 0 := by
  ext i j; rw [← trace_single Z i j]; exact h _

theorem det_ne {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Matrix (Fin m) (Fin m) (Ql l)) (hli : LinearIndependent (Ql l) A)
    (hsp : Submodule.span (Ql l) (Set.range A) = ⊤) :
    (Matrix.of fun k k' => (A k * A k').trace).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  set Z := ∑ k', v k' • A k' with hZ
  have hk : ∀ k, (A k * Z).trace = 0 := by
    intro k
    have := congrFun hv k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [hZ, Finset.mul_sum, Matrix.trace_sum]
    rw [← this]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  have hall : ∀ Y, (Y * Z).trace = 0 := by
    intro Y
    have hY : Y ∈ Submodule.span (Ql l) (Set.range A) := by rw [hsp]; trivial
    induction hY using Submodule.span_induction with
    | mem Y h => obtain ⟨k, rfl⟩ := h; exact hk k
    | zero => simp
    | add Y₁ Y₂ _ _ h₁ h₂ => rw [add_mul, Matrix.trace_add, h₁, h₂, add_zero]
    | smul a Y _ h => rw [Matrix.smul_mul, Matrix.trace_smul, h, smul_zero]
  have hZ0 := eq_zero_of_trace Z hall
  exact hv0 (funext (Fintype.linearIndependent_iff.1 hli v (by rw [← hZ]; exact hZ0)))

theorem gram_ex (L : Fld) (R' : Rep m (Ol l)) (hR : IsRep (Gal L) R')
    (hirr : Submodule.span (Ql l) ((fun g => (AutomorphyLiftingStatement.gen R' g).val) '' FramedDeformation.CyclotomicTowerGroup l L) = ⊤) : ∃ a, ChangeOfWeight.CyclotomicGramBound L a R' := by
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent (Ql l) ((fun g => (AutomorphyLiftingStatement.gen R' g).val) '' FramedDeformation.CyclotomicTowerGroup l L)
  have htop : Submodule.span (Ql l) b = ⊤ := by rw [hspan, hirr]
  let B := Module.Basis.mk hli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, htop])
  have : Finite b := Module.Finite.finite_basis B
  let _ := Fintype.ofFinite b
  have hcard : Fintype.card (Fin m × Fin m) = Fintype.card b := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_matrix]; simp
  let e : Fin m × Fin m ≃ b := Fintype.equivOfCardEq hcard
  let A : Fin m × Fin m → Matrix (Fin m) (Fin m) (Ql l) := fun k => (e k).1
  have hrng : Set.range A = b := by
    ext Y; constructor
    · rintro ⟨k, rfl⟩; exact (e k).2
    · intro hY; exact ⟨e.symm ⟨Y, hY⟩, by simp [A]⟩
  have hliA : LinearIndependent (Ql l) A := hli.comp e e.injective
  have hd := det_ne A hliA (by rw [hrng, htop])
  have hg : ∀ k, ∃ g ∈ FramedDeformation.CyclotomicTowerGroup l L, (AutomorphyLiftingStatement.gen R' g).val = A k := fun k => hbs (e k).2
  choose g hgH hgA using hg
  have hmul : ∀ k k', (AutomorphyLiftingStatement.gen R' (g k * g k')).val = A k * A k' := by
    intro k k'
    have h1 : g k ∈ Gal L := hinfSubgroup_le_galois L (hgH k)
    have h2 : g k' ∈ Gal L := hinfSubgroup_le_galois L (hgH k')
    rw [← hgA k, ← hgA k']
    simp only [AutomorphyLiftingStatement.gen]
    rw [hR.1 _ h1 _ h2, map_mul, Units.val_mul]
  have hpos : 0 < ‖(Matrix.of fun k k' => (A k * A k').trace).det‖ := norm_pos_iff.2 hd
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one hpos (ApproximationGaloisAntitone.norm_prime_lt_one₅ (l := l))
  refine ⟨a, g, hgH, ?_⟩
  have : (Matrix.of fun k k' => ((AutomorphyLiftingStatement.gen R' (g k * g k')).val.trace : Ql l)) =
      Matrix.of fun k k' => (A k * A k').trace := by
    ext k k'; simp only [Matrix.of_apply, hmul]
  rw [this]; exact ha.le

end GramBoundFromSpanning
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup)
open NormFunctor (TaylorWilesLevelData LvJ levelAwayFromPrime levelArithmeticSubgroup arithmeticSubgroupEmbedding sphericalHeckeMultiset IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ AnnihilatesLatticeCohomology IntegersModPrimePow LatOf IsHyperspecialOutsideLevel AdmissibleFieldData IsPrincipalCongruenceLevel IsHeckeEigenvalueOfRep TorsionRepOfLevel TorsionLocalCondition mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace DegreeShiftingAssembly
open ApproximationGaloisAntitone AnnihilatorTaylorWilesEnlarge

theorem exists_isComplexConjugation₂ : ∃ c : G, AutomorphicRepresentationsGL.IsCx c :=
  (AutomorphicRepresentationsGL.exists_complexConj_of_embedding (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom).imp fun _ h => ⟨_, h⟩

theorem sec1 {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {J : LvJ L m}
    {S : Finset (Pl L)} {q n d : ℕ} (Y : TaylorWilesLevelData₂ (l := l) E J S q n) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (b : ℕ)
    (I : Ideal Y.T₁) :
    ∀ f ∈ (I * ∏ i : Fin 1, (fun _ => cohomologyAnnihilator₂ Y W b) i) ^ 1, AnnihilatesCohomology Y W b f := by
  intro f hf
  have h1 : (I * ∏ i : Fin 1, (fun _ => cohomologyAnnihilator₂ Y W b) i) ^ 1 ≤ cohomologyAnnihilator₂ Y W b :=
    (Ideal.pow_le_self one_ne_zero).trans (Ideal.mul_le_right.trans
      (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ (0 : Fin 1)))))
  exact (mem_cohomologyAnnihilator Y W b f).1 (h1 hf)

theorem val_one_le {l : ℕ} [Fact l.Prime] {E : Cf l} {σ : Type} (v : σ → OE E) (cg : ℕ) :
    ‖(l : Ql l)‖ ^ cg ≤ ‖((aeval v (1 : MvPolynomial σ (OE E)) : OE E) : Ql l)‖ := by
  simp only [map_one, OneMemClass.coe_one, norm_one]
  exact pow_le_one₀ (norm_nonneg _) norm_prime_lt_one₅.le

theorem rootOfUnity_and_inv_mem_integers {l l₂ : ℕ} [Fact l.Prime] {E : Cf l} (hE : ∀ z : Ql l, z ^ l₂ = 1 → z ∈ OE E) (u : (Ol l)ˣ)
    (hu : u ^ l₂ = 1) : ((u : Ol l) : Ql l) ∈ OE E ∧ (((u⁻¹ : (Ol l)ˣ) : Ol l)).1 ∈ OE E := by
  constructor
  · apply hE
    have := congrArg (fun v : (Ol l)ˣ => ((v : Ol l) : Ql l)) hu
    simpa using this
  · apply hE
    have hu' : u⁻¹ ^ l₂ = 1 := by rw [inv_pow, hu, inv_one]
    have := congrArg (fun v : (Ol l)ˣ => ((v : Ol l) : Ql l)) hu'
    simpa using this

theorem degreeShiftingOfInputs_holds : DegreeShiftingOfInputs := by
  intro hK hP hPL hCU hG hV hX hS hT hW m A
  obtain ⟨B', hB'⟩ := hK m A
  refine ⟨B', ?_⟩
  intro iw L _ _ l _ ι wt J S E₀ R' π' Bx hmu hSd hAx
  intro M u h δ₀ hM hGO hLM hRM hh hδ₀
  have hm0 : 0 < m := by have := hSd.one; omega
  obtain ⟨cx, hcx⟩ := exists_isComplexConjugation₂
  obtain ⟨l₂, q₂, Q₂, θ, cv, hl₂p, hl₂m, hl₂l, hq₂S, hcq₂S, hcq₂, hQ₂, hθm, hθl₂, hK', hine, hz, hcv, hcvF, hTwC⟩ :=
    hT L l M S (m ^ 2) cx hM hcx
  have hsep := fun (h0 : G) (h0m : h0 ∈ CyclotomicTowerGroup l L) =>
    hS L l m l₂ R' M cx h0 θ hcx hM hGO hLM hSd.rep hRM h0m hl₂p hl₂m hl₂l hθm hθl₂ hK' hz
  obtain ⟨⟨Kk, hKfin, hKcomm, hKθ⟩, -⟩ := hsep 1 (Subgroup.one_mem _)
  choose h' hh'H hh'M hh'S using fun i => (hsep (h i) (hh i)).2
  obtain ⟨E₂, hE₂f, hE₂⟩ := e2_ex (l := l) l₂ hl₂p.pos
  obtain ⟨a₀, hgram⟩ := GramBoundFromSpanning.gram_ex L R' hSd.rep hSd.irr
  obtain ⟨rad, hrad, hPt⟩ := hP m l hSd.one
  obtain ⟨k₀, hk₀c, hk₀J⟩ := hSd.isPrincipalCongruenceLevel₂
  set S₂ := insert q₂ (insert (cP q₂) S) with hS₂
  let m₀ : Pl L → ℕ := fun v => if v ∈ S then k₀ v else 1
  have hm₀c : ∀ v, m₀ (cP v) = m₀ v := by
    intro v
    by_cases hv : v ∈ S
    · have hc : cP v ∈ S := (hSd.fld.split v hv).2
      simp only [m₀, hv, hc, if_true, hk₀c]
    · have hc : cP v ∉ S := fun hc => hv (by simpa [UnitaryLift.conjPlace_conjPlace₆] using (hSd.fld.split _ hc).2)
      simp only [m₀, hv, hc, if_false]
  have hm₀J : ∀ v ∈ S, v ∉ UnitaryTraceFormula.ovP L l → J v = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v) := by
    intro v hv hov; simp only [m₀, hv, if_true]; exact hk₀J v hov
  have hm₀S : ∀ v ∉ S, m₀ v = 1 := by intro v hv; simp only [m₀, hv, if_false]
  have hunr : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R' := by
    intro w hw P hP
    have := hSd.frob w hw P hP
    unfold UnitarySimilitudeShimura.HasFrobeniusCharpoly at this
    exact this.1
  obtain ⟨cg, hcg⟩ := hG m A B' iw L l ι wt J S E₀ R' π' cv θ q₂ l₂ hSd hl₂p.pos hcv hcvF hθm hK'
  obtain ⟨c₁, hc₁⟩ := hPt L ι J S S₂ E₀ R' a₀ δ₀ cv θ q₂ Q₂ l₂ cx m₀ hmu hSd.fld hSd.good hSd.rep hunr hgram hcx hδ₀
    hl₂p.pos hq₂S hcq₂ hQ₂ hS₂ hm₀c hcv hcvF hθm hθl₂ hK' hine
  obtain ⟨n₁, hn₁⟩ := n0_ex (l := l) q₂
  obtain ⟨n₂, hn₂⟩ := n0_ex (l := l) (cP q₂)
  refine ⟨E₂, h', fun _ => Kk, max c₁ cg, hE₂f, fun i => ⟨hh'H i, hh'M i⟩, fun _ => hKfin, fun _ => hKcomm, ?_⟩
  intro c hc E hE₂E hEf hRE V _ _ ρC d W θ' T q ιq hwt hlat hθ' hTo
  have hroots : ∀ z : Ql l, z ^ l₂ = 1 → z ∈ OE E := hE₂ E hE₂E
  obtain ⟨N₁, hN₁⟩ := hB' iw L l ι wt J S S₂ E₀ E cv q₂ m₀ V ρC d q W hSd.one hSd.bd hSd.fld hSd.good hSd.atl hEf hwt
    hlat hq₂S hcq₂ hS₂ hm₀c hm₀J hm₀S (fun v => (rootOfUnity_and_inv_mem_integers hroots (cv v) (hcv v)).1)
    (fun v => (rootOfUnity_and_inv_mem_integers hroots (cv v) (hcv v)).2) (fun k mm h1 => hTwC m k S₂ mm (by simp [hS₂]) h1)
  obtain ⟨Kf, hKf⟩ := hc₁ c (le_of_max_le_left hc) E θ' T q A B' N₁ iw Bx hEf hRE hroots hθ' hTo hAx
  refine ⟨0, 1, cg, fun ε => min (rad a₀ δ₀ ε) (‖(l : Ql l)‖ ^ (cg + 1)),
    fun ε K' => max (Kf cg ε K') (max n₁ n₂), fun ε hε => lt_min (hrad a₀ δ₀ ε hδ₀ hε) (pow_pos norm_l_pos1 _), ?_⟩
  intro n b Q Y hbn hQ hi hTw
  by_cases hn : n < max n₁ n₂
  · refine ⟨1, fun _ => cohomologyAnnihilator₂ Y W b, val_one_le _ cg, fun f hf => sec1 Y W b _ f hf, ?_⟩
    intro i ε K K' E' hE x t δ hε hKf' hKb
    exfalso
    have h1 : max (Kf cg ε K') (max n₁ n₂) ≤ K := hKf'
    have h2 := le_trans (le_max_right _ _) h1
    omega
  rw [not_lt] at hn
  obtain ⟨htw, htw2⟩ := hW L m l E J S E₀ q n Q Y hm0 hEf hSd.good hSd.fld hTw T hQ hTo (fun i => (hi i).1)
  have hne1 : ∀ i, Y.w i ≠ q₂ := by
    intro i he; apply hn₁ n (le_of_max_le_left hn); rw [← he]; exact (htw2 i).2.2.1
  have hne2 : ∀ i, Y.w i ≠ cP q₂ := by
    intro i he; apply hn₂ n (le_of_max_le_right hn); rw [← he]; exact (htw2 i).2.2.1
  have hTW2 := taylorWilesData_insert_conj_pair htw q₂ hne1 hne2
  have hsepi : ∀ i, SepAt R' θ cx (Q.φ i) := by
    intro i
    have hA := Subgroup.mem_inf.1 (hi i).2.1
    have hML : (h' (ιq i))⁻¹ * Q.φ i ∈ Gal L := gal_anti hLM hA.1
    have hφ : Q.φ i ∈ Gal L := by
      have := (Gal L).mul_mem (GramBoundFromSpanning.hinfSubgroup_le_galois L (hh'H (ιq i))) hML
      simpa using this
    obtain ⟨h1, h2⟩ := hKθ _ (Subgroup.mem_inf.2 ⟨hML, hA.2⟩)
    exact hh'S (ιq i) (Q.φ i) hφ hA.1 h1 h2
  obtain ⟨bad₂, hbad₂⟩ := hKf n b Q Y hbn hQ hTw hTW2 (fun i => ⟨(hi i).1, hsepi i, (hi i).2.2⟩)
  obtain ⟨bad₁, hbad₁⟩ := hN₁ n b Q Y hTw hTW2 (fun i => (htw2 i).2.1)
  obtain ⟨bad₃, hbad₃⟩ := bad_ex (addTaylorWilesPlaces S₂ Y.w)
  obtain ⟨ℓ, hℓp, hℓbad, hℓs, hℓdiv, hℓbd⟩ := hcg (bad₁ ∪ bad₂ ∪ bad₃)
  have hℓ1 : ℓ ∉ bad₁ := fun hb => hℓbad (by simp [hb])
  have hℓ2 : ℓ ∉ bad₂ := fun hb => hℓbad (by simp [hb])
  have hℓ3 : ℓ ∉ bad₃ := fun hb => hℓbad (by simp [hb])
  obtain ⟨R, hR⟩ := hbad₁ ℓ hℓp hℓ1 hℓs
  have hSS : S ⊆ addTaylorWilesPlaces S₂ Y.w := fun v hv => by simp [addTaylorWilesPlaces, hS₂, hv]
  have hwS : ∀ i, Y.w i ∈ addTaylorWilesPlaces S₂ Y.w := fun i => by simp [addTaylorWilesPlaces]
  have hov : UnitaryTraceFormula.ovP L l ⊆ addTaylorWilesPlaces S₂ Y.w := fun v hv => hSS (hSd.good.ell v hv)
  have hℓS : ∀ v ∈ addTaylorWilesPlaces S₂ Y.w, (ℓ : 𝓞 L) ∉ v.asIdeal := hbad₃ ℓ hℓp hℓ3
  obtain ⟨g, hg⟩ := hX L m l E J S E₀ q n Q Y hm0 hEf hSd.good hSd.fld hTw A B' ℓ (addTaylorWilesPlaces S₂ Y.w) cv hℓp hℓs hov hwS hℓS
    (fun v => (rootOfUnity_and_inv_mem_integers hroots (cv v) (hcv v)).1) (fun v => (rootOfUnity_and_inv_mem_integers hroots (cv v) (hcv v)).2)
  have hval : ‖(l : Ql l)‖ ^ cg ≤ ‖((aeval (θ' ∘ Y.inj) g : OE E) : Ql l)‖ := by
    rw [hV L m l E J S E₀ q n Q Y hm0 hEf hSd.good hSd.fld hTw ι iw A B' ℓ wt R' π' θ' (addTaylorWilesPlaces S₂ Y.w) cv g hSd hθ' hSS
      hwS hg]
    exact hℓbd q (addTaylorWilesPlaces S₂ Y.w) Y.w hℓS
  have hcc : cg + 1 ≤ c + 1 := by have := le_of_max_le_right hc; omega
  have hℓc : ¬ l ^ (c + 1) ∣ ℓ ^ 2 - 1 := fun hd =>
    hℓdiv 1 one_pos (by omega) (by rw [mul_one]; exact dvd_trans (pow_dvd_pow l hcc) hd)
  have hLg := hbad₂ ℓ hℓp hℓ2 hℓs hℓc R g hg
  refine ⟨g, fun _ => cohomologyAnnihilator₂ Y W b, hval, fun f hf => sec1 Y W b _ f hf, ?_⟩
  intro i ε K K' E' hE x t δ hε hKf' hKb hfin hker hxC ht hδ hxU hApx hδε hesy
  have hAnn : ∀ f, AnnihilatesCohomology Y W b f → x f = 0 := fun f hf => hker ((mem_cohomologyAnnihilator Y W b f).2 hf)
  have hunits := hCU L m l E J S E₀ q n Q Y hm0 hEf hSd.good hSd.fld hTw d b W _ x hAnn
  have hHx : R.All cv (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)) ℓ N₁ fun S' I => KillsSplitPolynomials E₀ (extendHeckePoint Y S' x) I :=
    all_mono R cv _ ℓ N₁ (fun S'' I hI => (hPL L m l E J S E₀ q n Q Y hm0 hEf hSd.good hSd.fld hTw S'').1 I _ x hunits
      (fun f hf => (RingHom.mem_ker).2 (hAnn f (hI f hf)))) hR
  have hr0 : 0 ≤ min (rad a₀ δ₀ ε) (‖(l : Ql l)‖ ^ (cg + 1)) :=
    (lt_min (hrad a₀ δ₀ ε hδ₀ hε) (pow_pos norm_l_pos1 _)).le
  obtain ⟨o, ho, hon⟩ := poly_close hE hr0 (x.comp (rename (Sum.inl : Y.I → _)).toRingHom)
    (fun o => by simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C]; exact hxC o)
    (θ' ∘ Y.inj) (fun a => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, Function.comp_apply]
      exact hApx a) g
  have hkeep := norm_keep hval (hon.trans (min_le_right _ _))
  obtain ⟨ρ, hρ1, -, hρ3⟩ := hLg cg ε K K' E' hE x t δ hε (le_trans (le_max_left _ _) hKf') hKb hfin hHx hxC ht hunits ⟨o, ho, hkeep⟩ hδ hxU
    (fun a _ => approximates_mono (min_le_left _ _) (hApx a)) (fun z => (hδε z).trans (min_le_left _ _))
    (fun z => (hesy z).trans (min_le_left _ _))
  exact ⟨ρ, hρ1, hρ3⟩

end DegreeShiftingAssembly
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem degreeShiftingOfInputs_holds₂ : DegreeShiftingOfInputs := DegreeShiftingAssembly.degreeShiftingOfInputs_holds
end WeightedShifting
end
