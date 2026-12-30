import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.SymmetricPairingHomomorphism
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.BlockFrameInvariance
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionToGalois
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatum
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField
open FramedDeformation (BlockMatrix₃ Trc LocalRepCondition)
open FramedDeformation.CrystallineBox (Small)

noncomputable section
namespace NormFunctor
namespace BlockBoxLimits
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem box_mono {n : ℕ} {lo hi lo' hi' : ℤ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') {k : Fld} {P : Ideal Zb}
    {ρ : Rep n (Ol l)} (h : AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi k P ρ) : AutomorphyLifting.X.IsCrystallineWeightsIn n lo' hi' k P ρ := by
  obtain ⟨hc, M, hdR, hM⟩ := h
  exact ⟨hc, M, hdR, fun j hj x hx => ⟨hlo.trans (hM j hj x hx).1, (hM j hj x hx).2.trans hhi⟩⟩

theorem blk_box (hAB : FramedDeformation.CrystallineBox.AlgBox) {lo hi lo' hi' : ℤ} (hle : lo ≤ hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    {L : Fld} (fL : FiniteDimensional ℚ L) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) {E' : Cf l}
    (τ : G → Matrix (Fin m) (Fin m) (OE E'))
    (hhom : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ∀ h ∈ AutomorphyLiftingStatement.loc L P,
      (τ (g * h)).map ((↑) : OE E' → Ql l) = (τ g).map (↑) * (τ h).map (↑))
    (hone : (τ 1).map ((↑) : OE E' → Ql l) = 1)
    (hcont : ContinuousOn (fun g => (τ g).map ((↑) : OE E' → Ql l)) (AutomorphyLiftingStatement.loc L P))
    (htor : ∀ K, ∃ K' ≥ K, ∃ r : G → Matrix (Fin m) (Fin m) (Trc E' K'), torBox l m lo hi L P E' K' r ∧
      ∀ g ∈ AutomorphyLiftingStatement.loc L P, ∀ i j, Cmn (r g i j) (mkT E' K (τ g i j))) :
    ∃ ρ1 : Rep m (Ol l), (∀ g ∈ AutomorphyLiftingStatement.loc L P, (gen ρ1 g).val = (τ g).map ((↑) : OE E' → Ql l)) ∧
      AutomorphyLifting.X.IsCrystallineWeightsIn m lo' hi' L P ρ1 := by
  let N : G → Matrix (Fin m) (Fin m) (Ol l) := fun g => Matrix.of fun i j =>
    ⟨(τ g i j : Ql l), ConjugationIntegrality.mem_integers_iff_norm_le_one₇.2 (ConjugationIntegrality.norm_coe_integers_le_one₅ _)⟩
  have hN : ∀ g, (N g).map (algebraMap (Ol l) (Ql l)) = (τ g).map ((↑) : OE E' → Ql l) := fun g => by
    ext i j; rfl
  have hinj : Function.Injective fun X : Matrix (Fin m) (Fin m) (Ol l) => X.map (algebraMap (Ol l) (Ql l)) :=
    Matrix.map_injective Subtype.val_injective
  have hmul : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ∀ h ∈ AutomorphyLiftingStatement.loc L P, N (g * h) = N g * N h := fun g hg h hh => hinj (by
    simp only [Matrix.map_mul, hN]; exact hhom g hg h hh)
  have h1 : ∀ g ∈ AutomorphyLiftingStatement.loc L P, N g * N g⁻¹ = 1 := fun g hg => hinj (by
    simp only [Matrix.map_mul, hN, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← hhom g hg _ (inv_mem hg), mul_inv_cancel, hone])
  have h2 : ∀ g ∈ AutomorphyLiftingStatement.loc L P, N g⁻¹ * N g = 1 := fun g hg => hinj (by
    simp only [Matrix.map_mul, hN, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← hhom _ (inv_mem hg) g hg, inv_mul_cancel, hone])
  let ρ1 : Rep m (Ol l) := fun g => if hg : g ∈ AutomorphyLiftingStatement.loc L P then ⟨N g, N g⁻¹, h1 g hg, h2 g hg⟩ else 1
  have hgen : ∀ g ∈ AutomorphyLiftingStatement.loc L P, (gen ρ1 g).val = (τ g).map ((↑) : OE E' → Ql l) := fun g hg => by
    rw [← hN g]
    simp only [gen, ρ1, dif_pos hg]
    rfl
  have hrep : IsRep (AutomorphyLiftingStatement.loc L P) ρ1 := by
    refine ⟨fun g hg h hh => Units.ext ?_, hcont.congr fun g hg => hgen g hg⟩
    simp only [ρ1, dif_pos hg, dif_pos hh, dif_pos (mul_mem hg hh), Units.val_mul]
    exact hmul g hg h hh
  refine ⟨ρ1, hgen, box_mono hlo hhi (hAB l m lo hi L P ρ1 1 hle ⟨fL, hP, hl⟩ hrep one_ne_zero fun m' => ?_)⟩
  obtain ⟨K', hK', r, hr, hc⟩ := htor m'
  obtain ⟨κ, hκ, n, σ, D, hD, hcl, hbox, hrel⟩ := hr
  refine ⟨κ, hκ, n, σ, D, hD, hcl, hbox, fun c hcs hcr => ?_⟩
  have hc' : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ∀ i j, ∃ o : OE E', mkT E' K' o = r g i j ∧ mkT E' m' o = mkT E' m' (τ g i j) := hc
  choose! o ho1 ho2 using hc'
  have hs := hrel c hcs hcr (fun g => Matrix.of (o g)) (fun g hg => by ext i j; exact ho1 g (hD hg) i j)
  rw [one_smul]
  have hsum : (c.sum fun g a => a • (gen ρ1 g).val) =
      (c.sum fun g a => a • (Matrix.of (o g)).map ((↑) : OE E' → Ql l)) +
        c.sum fun g a => a • ((τ g).map ((↑) : OE E' → Ql l) - (Matrix.of (o g)).map ((↑) : OE E' → Ql l)) := by
    rw [← CongruenceCloseness.sum_add]
    exact CongruenceCloseness.sum_congr _ _ _ fun g hg => by rw [hgen g (hD (hcs g hg))]; abel
  rw [hsum]
  refine CongruenceCloseness.small_add (CongruenceCloseness.small_mono hK' hs) (CongruenceCloseness.small_sum c _ fun g hg i j => ?_)
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply]
  rw [norm_sub_rev]
  exact CongruenceCloseness.mk_close _ _ (ho2 g (hD (hcs g hg)) i j)

end BlockBoxLimits
end NormFunctor
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField
open FramedDeformation (BlockMatrix₃ Trc LocalRepCondition)

noncomputable section
namespace NormFunctor
namespace BoxClosureContinuity
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem cont11 : Continuous fun M : BlockMatrix₃ m (Ql l) => M.toBlocks₁₁ :=
  continuous_pi fun i => continuous_pi fun j => by
    show Continuous fun M : BlockMatrix₃ m (Ql l) => M (Sum.inl i) (Sum.inl j)
    exact (continuous_apply (Sum.inl j)).comp (continuous_apply (Sum.inl i))

theorem cont22 : Continuous fun M : BlockMatrix₃ m (Ql l) => M.toBlocks₂₂ :=
  continuous_pi fun i => continuous_pi fun j => by
    show Continuous fun M : BlockMatrix₃ m (Ql l) => M (Sum.inr i) (Sum.inr j)
    exact (continuous_apply (Sum.inr j)).comp (continuous_apply (Sum.inr i))

theorem limitClosureCondition_torsionBox (hAB : FramedDeformation.CrystallineBox.AlgBox) {lo hi lo' hi' : ℤ} (hle : lo ≤ hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (F L : Fld) (a : G → Ql l) (fL : FiniteDimensional ℚ L) (hFL : F ≤ L) :
    LimitClosureCondition (bothBlocksCondition (torBox l m lo hi)) (FramedDeformation.crystallineBoxCondition l m lo' hi').up2 False F L a := by
  intro P E' σ fE hP hl hloc hgh hcont htor
  have hEq : AutomorphyLiftingStatement.loc F P = AutomorphyLiftingStatement.loc L P :=
    le_antisymm (fun g hg => ⟨hg.1, hloc hg⟩) (fun g hg => ⟨hg.1, ComplexConjugationBasics.gal_le hFL hg.2⟩)
  rw [hEq] at hgh hcont htor
  have hev : ∀ g ∈ AutomorphyLiftingStatement.loc L P, ((σ g).map ((↑) : OE E' → Ql l)).toBlocks₁₂ = 0 ∧
      ((σ g).map ((↑) : OE E' → Ql l)).toBlocks₂₁ = 0 := fun g hg => hgh.ev g hg hg.2
  have hone := hgh.one
  refine ⟨BlockBoxLimits.blk_box hAB hle hlo hhi fL hP hl (fun g => (σ g).toBlocks₁₁) (fun g hg h hh => ?_) ?_
      ((cont11.comp_continuousOn hcont)) fun K => ?_,
    BlockBoxLimits.blk_box hAB hle hlo hhi fL hP hl (fun g => (σ g).toBlocks₂₂) (fun g hg h hh => ?_) ?_
      ((cont22.comp_continuousOn hcont)) fun K => ?_⟩
  · show ((σ (g * h)).map ((↑) : OE E' → Ql l)).toBlocks₁₁ = ((σ g).map (↑)).toBlocks₁₁ * ((σ h).map (↑)).toBlocks₁₁
    have e : (σ (g * h)).map ((↑) : OE E' → Ql l) = (σ g).map (↑) * (σ h).map (↑) := hgh.hom g hg h hh
    rw [e, FramedDeformation.IntegralGeneralLinearLift.blk_mul_right _ _ (hev h hh).2]
  · show ((σ 1).map ((↑) : OE E' → Ql l)).toBlocks₁₁ = 1
    rw [hone, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁]
  · obtain ⟨K', hK', r, hr, hc⟩ := htor K
    exact ⟨K', hK', fun g => (r g).toBlocks₁₁, hr.1, fun g hg i j => hc g hg (Sum.inl i) (Sum.inl j)⟩
  · show ((σ (g * h)).map ((↑) : OE E' → Ql l)).toBlocks₂₂ = ((σ g).map (↑)).toBlocks₂₂ * ((σ h).map (↑)).toBlocks₂₂
    have e : (σ (g * h)).map ((↑) : OE E' → Ql l) = (σ g).map (↑) * (σ h).map (↑) := hgh.hom g hg h hh
    rw [e, BlockFrameInvariance.blk_mul_right _ _ (hev h hh).1]
  · show ((σ 1).map ((↑) : OE E' → Ql l)).toBlocks₂₂ = 1
    rw [hone, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₂]
  · obtain ⟨K', hK', r, hr, hc⟩ := htor K
    exact ⟨K', hK', fun g => (r g).toBlocks₂₂, hr.2, fun g hg i j => hc g hg (Sum.inr i) (Sum.inr j)⟩

end BoxClosureContinuity
end NormFunctor
end
end
section

noncomputable section
namespace NormFunctor
namespace C

theorem grIndM : NormFunctor.C.GrInd := InducedGaloisPoint.grInd_holds

theorem crystallineBoxClosure_holds : NormFunctor.C.CrystallineBoxClosure := fun hAB hBL l _ m _ _ lo' hi' hle hlo hhi =>
  ⟨LocalConjugationBoxTransport.trT_box hBL hle, BlockFrameInvariance.bothBlocks_invariant False _ (hBL l m lo' hi' (hlo.trans (hle.trans hhi))).1,
    fun F L a fL hFL => BoxClosureContinuity.limitClosureCondition_torsionBox hAB hle hlo hhi F L a fL hFL⟩

end C
end NormFunctor
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter
open FramedDeformation (BlockMatrix₃ Trc HasRepresentativeNear GlobalLiftingData IsBlockInducedHom TaylorWilesPrimes TaylorWilesRelation dgp BlockLocalCondition)
open NormFunctor.CoefficientInclusionUnipotent NormFunctor.ResidueSubringTruncation NormFunctor.LocalHomsToTruncation NormFunctor.LimitPointOfLocalHoms
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.CharpolyCoefficientReduction

theorem coeff_red {l : ℕ} [Fact l.Prime] {E' : Cf l} {m K K' : ℕ} (h : K ≤ K') (M : BlockMatrix₃ m (Trc E' K')) (i : ℕ) :
    ((M.map (redL h)).toBlocks₁₁.charpoly.coeff i) = redL h (M.toBlocks₁₁.charpoly.coeff i) := by
  rw [toBlocks11_map_ringHom₂, Matrix.charpoly_map, Polynomial.coeff_map]

theorem galOfC (h1 : NormFunctor.C.TameInertiaCommutesFrobenius) (h2 : NormFunctor.C.TwLin) {l : ℕ} [Fact l.Prime] (E : Cf l) (m q : ℕ) (D : GlobalLiftingData l E m)
    (𝒯 : TorsionLocalCondition l (Fin m ⊕ Fin m)) (C : BlockLocalCondition l m) (U : Ultrafilter ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (ε : ℝ)
    (E' : Cf l) (hE : E ≤ E') (t : Fin q × Fin m → (OE E')ˣ) (η : Fin q → OE E') (x : (ℕ → G) → OE E')
    (th : (ℕ → G) → ℕ → OE E') (hok : D.Ok) (fd' : FiniteDimensional ℚ_[l] E') (hU : (U : Filter ℕ) ≤ atTop)
    (hQ : ∀ n, (Q n).Ok l n D.F D.L D.T) (hε : ε < 1) (hcl : LimitClosureCondition 𝒯 C D.pol D.F D.L (fun g => D.a g))
    (hV : ∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → C D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y)
    (ht : ∀ i, Function.Injective fun s => t (i, s))
    (hr : ∀ K, ∃ r : ℕ → G → BlockMatrix₃ m (Trc E' K), (∀ᶠ n in (U : Filter ℕ), TorsionPointOfLevel D 𝒯 (Q n) ε hE (fun s => mkT E' K (t s))
      (fun s => mkT E' K (1 + η s.1 * ((t s)⁻¹ : (OE E')ˣ))) (r n)) ∧
      ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n) → ∀ᶠ n in (U : Filter ℕ), (r n (γ n)).toBlocks₁₁.trace = mkT E' K (x γ) ∧
        ∀ i, (r n (γ n)).toBlocks₁₁.charpoly.coeff i = mkT E' K (th γ i)) :
    ∃ y : PolarisedDeformation.Pt D.R₀, ChangeOfWeight.GalPtY D U (fun _ : Fin 1 => 1) Q Dn ε (fun i _ => (η i : Ql l)) (fun γ => (x γ : Ql l))
      (fun γ i => (th γ i : Ql l)) y := by
  choose R hRT hRx using hr
  have fd : FiniteDimensional ℚ_[l] E := hok.fd
  have hF : ∀ j, ∃ f ∈ LocalLinearHomsToTruncation D.R₀ hE (j + 1), ∀ᶠ n in (U : Filter ℕ),
      ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map f = R (j + 1) n g := fun j =>
    ulim U (finite_localLinearHomsToTruncation fd fd' D.R₀ hE (j + 1)) ((hRT (j + 1)).mono fun n hn =>
      hom_of fd' hE (by omega) D hok hε hn.gh hn.sm hn.near)
  choose F hFZ hFU using hF
  let Fa : ∀ j, D.R₀.R →+* Trc E' j := fun j => (redL (Nat.le_succ j)).comp (F j)
  have hFa : ∀ j, Fa j ∈ LocalLinearHomsToTruncation D.R₀ hE j := fun j =>
    ⟨fun x hx => reduction_mem_truncationMaximalIdeal (Nat.le_succ j) ((hFZ j).1 x hx), fun o => by
      show redL (Nat.le_succ j) (F j _) = _; rw [(hFZ j).2 o, red_mk]⟩
  obtain ⟨Y, hY1, hY2, hY3⟩ := ylim fd fd' hE D.R₀ U hU Fa hFa
  have hY4 : ∀ K N, ∃ j, N ≤ j ∧ ∃ h : K ≤ j + 1, ∀ x, redL h (F j x) = NormFunctor.mkT E' K (Y x) := fun K N => by
    obtain ⟨j, hj, hKj, e⟩ := hY3 K N
    exact ⟨j, hj, hKj.trans (Nat.le_succ j), fun x => by
      rw [← e x]; exact (red_red hKj (Nat.le_succ j) (F j x)).symm⟩
  refine ⟨ptLim hE Y hY1, E', hE, fd', ?_, fun K => ?_⟩
  · refine CommonReductionLimitPoint.y_mem D hok 𝒯 C hcl hV fd' hE Y hY1 hY2 fun K => ?_
    obtain ⟨j, -, hKj, e⟩ := hY4 K 0
    obtain ⟨n, hn1, hn2⟩ := ((hRT (j + 1)).and (hFU j)).exists
    exact ⟨j + 1, hKj, R (j + 1) n, fun P hP hl => hn1.box P hP hl, fun v g hg a b => by
      rw [← hn2 v g hg, Matrix.map_apply, e]⟩
  · obtain ⟨c, hc⟩ := UniformTaylorWilesTameConstants.tw_const h2 fd' t ht
    obtain ⟨j, hj, hKj, e⟩ := hY4 K (K + c)
    have hKK : K + c ≤ j + 1 := by omega
    obtain ⟨n₀, hn₀⟩ := UniformTaylorWilesTameConstants.tame_const (m := m) fd' (j + 1)
    refine ⟨fun n g => (R (j + 1) n g).map (redL hKj), fun i _ => NormFunctor.mkT E' K (η i),
      fun i _ => ⟨η i, rfl, by simp⟩, ?_, fun γ hγ => ?_⟩
    · filter_upwards [hRT (j + 1), hFU j, hU (eventually_ge_atTop n₀)] with n hn hf hnn
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · convert ResidueSubringTruncation.gradedHom_map (redL hKj) hn.gh using 1
        funext g; exact (red_mk hKj _).symm
      · obtain ⟨N, fdN, hN⟩ := hn.sm
        exact ⟨N, fdN, fun g hg hgN => by
          simp only [hN g hg hgN, Matrix.map_one _ (map_zero _) (map_one _)]⟩
      · intro P hP hout hne g hg
        simp only [hn.unr P hP hout hne g hg, Matrix.map_one _ (map_zero _) (map_one _)]
      · exact TaylorWilesLevelGalois.tw_level h1 D hok hE (Q n) hε t η hKj (fun i Φ Ψ τ => hc i K (j + 1) hKK Φ Ψ τ (η i)) hn₀ hnn (hQ n) hn
      · intro g hg a b
        obtain ⟨o, ho, hle⟩ := hn.near g hg a b
        exact ⟨o, by rw [Matrix.map_apply, ← ho]; exact (red_mk hKj o).symm, hle⟩
      · intro v g hg a b
        refine ⟨Y (D.ρ v g a b), ?_, by rw [ptLim_apply, sub_self, norm_zero]⟩
        rw [Matrix.map_apply, ← hf v g hg, Matrix.map_apply, e]
    · filter_upwards [hRx (j + 1) γ hγ] with n hn
      have e1 : ((R (j + 1) n (γ n)).map (redL hKj)).toBlocks₁₁.trace =
          redL hKj ((R (j + 1) n (γ n)).toBlocks₁₁.trace) := by
        rw [toBlocks11_map_ringHom₂]; simp [Matrix.trace, map_sum]
      refine ⟨⟨x γ, by rw [e1, hn.1]; exact (red_mk hKj _).symm, by simp⟩, fun i => ⟨th γ i, ?_, by simp⟩⟩
      rw [coeff_red, hn.2 i]; exact (red_mk hKj _).symm

end NormFunctor.CharpolyCoefficientReduction

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Filter

noncomputable section
namespace NormFunctor.GaloisPointCoefficients
variable {l : ℕ} [Fact l.Prime]

theorem int_ev {l : ℕ} [Fact l.Prime] (U : Ultrafilter ℕ) (c : ℕ → ℤ) (K : ℕ) :
    ∃ (r : ℤ) (d : ℕ → ℤ), ∀ᶠ n in (U : Filter ℕ), c n = r + (l : ℤ) ^ K * d n := by
  have : NeZero (l ^ K) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨a, ha⟩ := Ultrafilter.eq_pure_of_finite (U.map fun n => ((c n : ℤ) : ZMod (l ^ K)))
  have hev : ∀ᶠ n in (U : Filter ℕ), ((c n : ℤ) : ZMod (l ^ K)) = ((a.val : ℤ) : ZMod (l ^ K)) := by
    have h1 : {a} ∈ U.map fun n => ((c n : ℤ) : ZMod (l ^ K)) := by rw [ha]; exact Ultrafilter.mem_pure.2 rfl
    filter_upwards [Ultrafilter.mem_map.1 h1] with n hn
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hn
    rw [hn]; simp
  refine ⟨a.val, fun n => (c n - a.val) / (l : ℤ) ^ K, hev.mono fun n hn => ?_⟩
  have hd : (l : ℤ) ^ K ∣ c n - a.val := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (a.val : ℤ) (c n) (l ^ K)).1 hn.symm
    exact_mod_cast this
  rw [Int.mul_ediv_cancel' hd]; ring

def signedTriangularPow (N k : ℕ) : ℤ := (-1) ^ (k + 1) * (N : ℤ) ^ ((k + 1) * k / 2)

theorem signedTriangularPow_cast {R : Type} [CommRing R] (N k : ℕ) :
    ((signedTriangularPow N k : ℤ) : R) = (-1) ^ (k + 1) * (N : R) ^ ((k + 1) * k / 2) := by
  simp [signedTriangularPow]

theorem signedTriangularPow_zero (N : ℕ) : signedTriangularPow N 0 = -1 := by simp [signedTriangularPow]

theorem natCast_pow_eq_zero_truncation {E' : Cf l} (K : ℕ) : ((l : FramedDeformation.Trc E' K)) ^ K = 0 := by
  rw [← map_natCast (NormFunctor.mkT E' K), ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

theorem seq_mul {A : ℕ → Type} [∀ n, CommRing (A n)] (U : Ultrafilter ℕ) {E' : Cf l} (z' : (∀ n, A n) →+* OE E')
    (hnull : ∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z' f = 0) (c : ℕ → ℤ) (x : ∀ n, A n) (K : ℕ) :
    ∃ r : ℤ, (∀ᶠ n in (U : Filter ℕ), ((c n : ℤ) : FramedDeformation.Trc E' K) = (r : FramedDeformation.Trc E' K)) ∧
      NormFunctor.mkT E' K (z' (fun n => ((c n : ℤ) : A n) * x n)) = (r : FramedDeformation.Trc E' K) * NormFunctor.mkT E' K (z' x) := by
  obtain ⟨r, d, hd⟩ := int_ev (l := l) U c K
  have e : z' (fun n => ((c n : ℤ) : A n) * x n) =
      z' (((r : ∀ n, A n) + ((l : ∀ n, A n)) ^ K * (fun n => ((d n : ℤ) : A n))) * x) := by
    rw [← sub_eq_zero, ← map_sub]
    apply hnull
    filter_upwards [hd] with n hn
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.intCast_apply, Pi.natCast_apply, hn]
    push_cast; ring
  refine ⟨r, hd.mono fun n hn => ?_, ?_⟩
  · rw [hn]; push_cast; rw [natCast_pow_eq_zero_truncation, zero_mul, add_zero]
  · simp only [e, map_mul, map_add, map_pow, map_intCast, map_natCast, natCast_pow_eq_zero_truncation, zero_mul, add_zero]

theorem coef_step {E' : Cf l} {K K₁ : ℕ} (hK : K ≤ K₁) (c : ℤ) (xv : FramedDeformation.Trc E' K₁) (zx : OE E')
    (coef : FramedDeformation.Trc E' K) (hx : xv = NormFunctor.mkT E' K₁ zx) (hc : NormFunctor.Cmn ((c : FramedDeformation.Trc E' K₁) * xv) coef) :
    coef = (c : FramedDeformation.Trc E' K) * NormFunctor.mkT E' K zx := by
  obtain ⟨o, h1, h2⟩ := hc
  have h3 : NormFunctor.mkT E' K₁ o = NormFunctor.mkT E' K₁ ((c : OE E') * zx) := by
    rw [h1, hx, map_mul, map_intCast]
  rw [← h2, UltrafilterUniformChoice.mk_lower hK h3, map_mul, map_intCast]

theorem trace_step {R : Type} [CommRing R] {m : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin m) R) (v : R)
    (h : M.charpoly.coeff (m - (0 + 1)) = -1 * v) : M.trace = v := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h' : M.charpoly.coeff (m - 1) = -1 * v := h
  rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin, h']; ring

theorem coeff_dim {R : Type} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) : M.charpoly.coeff m = 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · have e := M.charpoly_natDegree_eq_dim
    rw [Fintype.card_fin] at e
    have := M.charpoly_monic
    rw [Polynomial.Monic, Polynomial.leadingCoeff, e] at this
    exact this

theorem coeff_gt {R : Type} [CommRing R] {m i : ℕ} (hi : m < i) (M : Matrix (Fin m) (Fin m) R) :
    M.charpoly.coeff i = 0 := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [M.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hi

variable {E : Cf l} {m : ℕ}

theorem galPtY_mono (D : FramedDeformation.GlobalLiftingData l E m) (U : Ultrafilter ℕ) {q k : ℕ} (ex : Fin k → ℕ) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q)
    (Dn : ℕ → Set G) {ε ε₂ : ℝ} (h : ε ≤ ε₂) (η : Fin q → Fin k → Ql l) (x : (ℕ → G) → Ql l)
    (th : (ℕ → G) → ℕ → Ql l) (y : PolarisedDeformation.Pt D.R₀) (hg : ChangeOfWeight.GalPtY D U ex Q Dn ε η x th y) :
    ChangeOfWeight.GalPtY D U ex Q Dn ε₂ η x th y := by
  obtain ⟨E', hE, hfd, hy, hK⟩ := hg
  refine ⟨E', hE, hfd, hy, fun K => ?_⟩
  obtain ⟨r, η', h1, h2, h3⟩ := hK K
  exact ⟨r, η', h1, h2.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1,
    fun g hg i j => UltrafilterUniformChoice.approx_mono₂ h (hn.2.2.2.2.1 g hg i j), hn.2.2.2.2.2⟩, h3⟩

end NormFunctor.GaloisPointCoefficients

end
end
