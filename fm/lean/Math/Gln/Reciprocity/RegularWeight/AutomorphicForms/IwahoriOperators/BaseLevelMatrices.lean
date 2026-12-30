import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.Statements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PrincipalSeriesShape
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.SymmetricPairingHomomorphism
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.BaseLevelActionMatrices
open FramedDeformation.HeckeMatrixKernel FramedDeformation.FormsPushforward FramedDeformation.DefiniteIwahoriStatements
variable {l : ℕ} [Fact l.Prime]

section mats
variable {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {ι : Ql l ≃+* ℂ}
  {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicForms E D C False ι wt R'} {q : ℕ}
  {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ}

def phU {d : ℕ} (e : Module.Basis (Fin d) (OE E) (FramedDeformation.DefiniteUnitaryForms.M0 𝒜)) {Q' : TaylorWilesPrimes q}
    (b : BaseActU 𝒜 w ϖ Q' (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D Q') Subtype.val) :
    NormFunctor.PPa E q m (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D Q' ⊕ Fin (m + 1)) →+* Matrix (Fin d) (Fin d) (OE E) :=
  (LinearMap.toMatrixAlgEquiv e).toRingHom.comp (b.act.toRingHom.comp b.e)

theorem baseLevelMatrix_apply {d : ℕ} (e : Module.Basis (Fin d) (OE E) (FramedDeformation.DefiniteUnitaryForms.M0 𝒜)) {Q' : TaylorWilesPrimes q}
    (b : BaseActU 𝒜 w ϖ Q' (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D Q') Subtype.val) (f : NormFunctor.PPa E q m (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D Q' ⊕ Fin (m + 1))) :
    phU e b f = LinearMap.toMatrix e e (b.act (b.e f)) := by
  simp [phU]
  rfl

theorem actionMatrix_mem_maximalIdeal_pow_iff {d : ℕ} (hsm : T.SmulTop) (e : Module.Basis (Fin d) (OE E) (FramedDeformation.DefiniteUnitaryForms.M0 𝒜)) {Q : ℕ → TaylorWilesPrimes q}
    (b : ∀ n, BaseActU 𝒜 w ϖ (Q n) (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n)) Subtype.val) (U : Ultrafilter ℕ)
    (s : ∀ n, NormFunctor.PPa E q m (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n) ⊕ Fin (m + 1))) :
    (∀ k, ∀ᶠ n in (U : Filter ℕ), ∀ i j, phU e (b n) (s n) i j ∈ maximalIdeal (OE E) ^ k) ↔
      ∀ r, ∀ᶠ n in (U : Filter ℕ), K0U (b n) r 0 (s n) := by
  refine forall_congr' fun k => Filter.eventually_congr (Eventually.of_forall fun n => ?_)
  simp only [K0U, ne_eq, not_true_eq_false, false_or, baseLevelMatrix_apply]
  exact mat_mem hsm e _ _

theorem baseLevelMatrix_C {d : ℕ} (e : Module.Basis (Fin d) (OE E) (FramedDeformation.DefiniteUnitaryForms.M0 𝒜)) {Q' : TaylorWilesPrimes q}
    (b : BaseActU 𝒜 w ϖ Q' (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D Q') Subtype.val) (a : PS E (q * 1)) :
    phU e b (MvPolynomial.C a) = Matrix.scalar (Fin d) (MvPowerSeries.constantCoeff a) := by
  rw [baseLevelMatrix_apply, b.eC, AlgHom.commutes]
  ext i j
  simp [LinearMap.toMatrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Module.Basis.repr_self,
    Finsupp.single_apply, Algebra.algebraMap_eq_smul_one, eq_comm]

theorem integralOperatorU_eq_doubleCoset {V : Subgroup 𝒜.Γ} (j : Fin (m + 1)) :
    opW 𝒜 w ϖ V j = TameTaylorWilesSystems.hk V V 𝒜.τ (gam 𝒜 w ϖ j) := by
  rw [opW, if_pos (Nat.lt_succ_iff.1 j.isLt)]

theorem iwahoriOperatorU_of {V : Subgroup 𝒜.Γ} (j : Fin (m + 1)) :
    iwahoriOperatorU 𝒜 w ϖ V j = TameTaylorWilesSystems.hk V V (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) (gam 𝒜 w ϖ j) := by
  rw [iwahoriOperatorU, if_pos (Nat.lt_succ_iff.1 j.isLt)]
end mats

end FramedDeformation.BaseLevelActionMatrices
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.BaseLevelHeckeSeed
open FramedDeformation.HeckeMatrixKernel FramedDeformation.FormsPushforward FramedDeformation.DefiniteIwahoriStatements FramedDeformation.BaseLevelActionMatrices FramedDeformation.TraceCharpolyConjugation
variable {l : ℕ} [Fact l.Prime]

section seedA
variable {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {ι : Ql l ≃+* ℂ}
  {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicForms E D C False ι wt R'} {q : ℕ}
  {U₀ : Set (Ideal Zb)} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {u : ℕ → Ql l} {φ : G} {e : ℕ}

theorem exists_eigensystem_occursAlongUltrafilter (hIdx : FramedDeformation.DefiniteUnitaryForms.T.Idx) (hML : T.MatrixUltralimitExists) (hsm : T.SmulTop) (hPicZeroTorsionFree : T.FreeBC) (hpf : T.HeckeCommutesPushforward)
    (hSph : T.SphericalHeckeFrobeniusTrace) (hSphK : T.SphericalHeckeEigenvalue) (hTW : T.TaylorWilesPlacesGood) (hEL : T.EigLim) (hIS : T.IrrSeed) (hCh : T.CharOf)
    {Q : ℕ → TaylorWilesPrimes q} [IsLocalRing (PS E (q * 1))]
    (b : ∀ n, BaseActU 𝒜 w ϖ (Q n) (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n)) Subtype.val) (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e)
    (hD : D.Ok) (hR' : ∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val)
    (hQ : ∀ n, (Q n).Ok l n D.F D.L D.T) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ y : (∀ n, NormFunctor.PPa E q m (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n) ⊕ Fin (m + 1))) →+* Ql l,
      NormFunctor.AugPt (NormFunctor.constantPolyPiHom E q m fun n => FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n) ⊕ Fin (m + 1)) y ∧
      NormFunctor.OccursAlongUltrafilter U (fun n => K0U (b n)) y 0 ∧
      (∀ j : Fin (m + 1), y (fun _ => X (Sum.inl (Sum.inr j))) = u j ∧ u j ∈ OE E) ∧
      (∀ i : ∀ n, FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n), Tendsto (fun n => (((D.R' (FramedDeformation.DefiniteUnitaryForms.frb (i n).1)⁻¹).toBlocks₁₁.trace : OE E) : Ql l))
        (U : Filter ℕ) (nhds (y fun n => X (Sum.inl (Sum.inl (i n)))))) ∧
      ∀ s : Fin q × Fin m, Tendsto (fun n => (((-1 : OE E) ^ (s.2.val + 1) *
        (D.R' ((Q n).φ s.1)⁻¹).toBlocks₁₁.charpoly.coeff (m - 1 - s.2.val) : OE E) : Ql l))
        (U : Filter ℕ) (nhds (y fun n => X (Sum.inr s))) := by
  obtain ⟨hev, hfrbL, hden⟩ := hIdx l E m D q Q hD hQ
  obtain ⟨d, bs, hmem, hli, hspan⟩ := hPicZeroTorsionFree l E hD.fd 𝒜.Γ 𝒜.Δ 𝒜.U 𝒜.ι₀ 𝒜.τ 𝒜.A.small 𝒜.A.rep
  let bs' : Module.Basis (Fin d) (OE E) (FramedDeformation.DefiniteUnitaryForms.M0 𝒜) := bs
  obtain ⟨Φ, hΦc, hΦ0⟩ := hML l E hD.fd U d
  let ψ : (∀ n, NormFunctor.PPa E q m (FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n) ⊕ Fin (m + 1))) →+* Matrix (Fin d) (Fin d) (OE E) :=
    Φ.comp (Pi.ringHom fun n => (phU bs' (b n)).comp (Pi.evalRingHom _ n))
  have hψ : ∀ s, ψ s = Φ (fun n => phU bs' (b n) (s n)) := fun s => rfl
  obtain ⟨x0, v0, hv0', hv00, hiso, hu⟩ := hW.seed
  have hv0 : v0 ∈ 𝒜.A.V x0 ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) := hv0'
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Ql l)).1 (hspan hv0.2)
  have hc0 : c ≠ 0 := by rintro rfl; exact hv00 (by simpa using hc.symm)
  have hirr := hIS l E m D R' (𝒜.A.r x0) hD hR' hiso
  have key : ∀ (g : 𝒜.Γ) (A : Module.End (OE E) (TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U 𝒜.τ)) (κ : Ql l),
      (∀ u' : TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U 𝒜.τ, ((A u' : TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U 𝒜.τ) : 𝒜.Γ → 𝒜.ι₀ → OE E) = TameTaylorWilesSystems.hk 𝒜.U 𝒜.U 𝒜.τ g u') →
      TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun h => (𝒜.τ h).map ((↑) : OE E → Ql l)) g v0 = κ • v0 →
      (LinearMap.toMatrix bs bs A).map ((↑) : OE E → Ql l) *ᵥ c = κ • c := by
    intro g A κ hA hk
    apply coord_eq hli
    rw [← hecke_pushforwardForm_coord hpf bs g A hA c, hc, hk, ← hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_smul, smul_eq_mul]
  have hinl : ∀ i : ∀ n, FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n), ∃ μ, Tendsto (fun n => (gen (𝒜.A.r x0) (FramedDeformation.DefiniteUnitaryForms.frb (i n).1)⁻¹).val.trace)
      (U : Filter ℕ) (nhds μ) ∧ (ψ fun n => X (Sum.inl (Sum.inl (i n)))).map ((↑) : OE E → Ql l) *ᵥ c = μ • c := by
    intro i
    rw [hψ]
    refine hEL l E hD.fd U d Φ hΦc hΦ0 _ _ c hc0 (Eventually.of_forall fun n => ?_)
    rw [baseLevelMatrix_apply]
    exact key _ _ _ (fun u' => (b n).eX _ u') (hSph l E m D C False ι wt R' 𝒜 hD (i n).1 x0 v0 hv0)
  choose μ₁ hμ₁ using hinl
  have hinm : ∀ j : Fin (m + 1),
      (ψ fun _ => X (Sum.inl (Sum.inr j))).map ((↑) : OE E → Ql l) *ᵥ c = u j • c := by
    intro j
    rw [hψ]
    obtain ⟨μ, hμ, hμc⟩ := hEL l E hD.fd U d Φ hΦc hΦ0
      (fun n => phU bs' (b n) (X (Sum.inl (Sum.inr j)))) (fun _ => u j) c hc0 (Eventually.of_forall fun n => by
      rw [baseLevelMatrix_apply]
      refine key _ _ _ (fun u' => ((b n).eU j u').trans (LinearMap.congr_fun (integralOperatorU_eq_doubleCoset j) _)) ?_
      rw [← iwahoriOperatorU_of]
      exact hu j (Nat.lt_succ_iff.1 j.isLt))
    rwa [tendsto_nhds_unique tendsto_const_nhds hμ]
  have hN : ∀ (w : TameTaylorWilesSystems.Pl D.L) (j : ℕ), (Ideal.absNorm w.asIdeal : Ql l) ^ j ≠ 0 := fun w j =>
    pow_ne_zero _ (Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  let κ : Fin q × Fin m → ℕ → Ql l := fun s n =>
    (-1 : Ql l) ^ (s.2.val + 1) * (gen (𝒜.A.r x0) ((Q n).φ s.1)⁻¹).val.charpoly.coeff (m - (s.2.val + 1))
  let Nn : Fin q × Fin m → ℕ → Ql l := fun s n =>
    (Ideal.absNorm (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) (Q n) s.1).asIdeal : Ql l) ^ ((s.2.val + 1) * (s.2.val + 1 - 1) / 2)
  have hinr : ∀ s : Fin q × Fin m, ∃ μ, Tendsto (fun n => κ s n / Nn s n) (U : Filter ℕ) (nhds μ) ∧
      (ψ fun n => X (Sum.inr s)).map ((↑) : OE E → Ql l) *ᵥ c = μ • c := by
    intro s
    rw [hψ]
    refine hEL l E hD.fd U d Φ hΦc hΦ0 _ _ c hc0 (Eventually.of_forall fun n => ?_)
    rw [baseLevelMatrix_apply]
    obtain ⟨hGd, hOv, hFr, -, -⟩ := hTW l E m D q Q hD hQ n s.1
    have h : Nn s n • TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l))
        (𝒜.Fc.i (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) (Q n) s.1) (TameTaylorWilesSystems.diagonalPowerOnSet (FramedDeformation.DefiniteUnitaryForms.uf 𝒜 (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) (Q n) s.1))
          (TameTaylorWilesSystems.firstS m (s.2.val + 1)))) v0 = κ s n • v0 :=
      hSphK l E m D C False ι wt R' 𝒜 hD _ _ _ x0 (s.2.val + 1) v0 hirr hGd hOv hFr s.2.isLt hv0
    refine key _ _ _ (fun u' => (b n).eE s u') ?_
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ (hN _ _), one_smul]
  choose μ₂ hμ₂ using hinr
  obtain ⟨χ, hχt, hχs⟩ := hCh (Ql l) _ d ((RingHom.mapMatrix (OE E).subtype).comp ψ)
    (((∀ n, FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles D (Q n)) ⊕ Fin (m + 1)) ⊕ (Fin q × Fin m))
    (Sum.elim (Sum.elim (fun i => fun n => X (Sum.inl (Sum.inl (i n))))
      (fun j => fun _ => X (Sum.inl (Sum.inr j)))) (fun s => fun n => X (Sum.inr s)))
    (Sum.elim (Sum.elim μ₁ fun j => u j) μ₂) c hc0
    (by rintro ((i | j) | s); exacts [(hμ₁ i).2, hinm j, (hμ₂ s).2])
  refine ⟨χ, fun a => ?_, fun f hf => ?_, fun j => ⟨?_, hW.intg j (Nat.lt_succ_iff.1 j.isLt)⟩,
    fun i => ?_, fun s => ?_⟩
  · have h1 : ψ (NormFunctor.constantPolyPiHom E q m _ a) = Matrix.scalar (Fin d) (MvPowerSeries.constantCoeff a) := by
      rw [hψ]
      exact hΦc _ _ (Eventually.of_forall fun n => by
        simp only [NormFunctor.constantPolyPiHom, RingHom.pi_apply]
        rw [baseLevelMatrix_C])
    rw [hχs _ ((MvPowerSeries.constantCoeff a : OE E) : Ql l) (by
      rw [RingHom.comp_apply, h1]; ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> simp)]
    rfl
  · have h0 : ψ f = 0 := by rw [hψ]; exact (hΦ0 _).2 ((actionMatrix_mem_maximalIdeal_pow_iff hsm bs' b U f).2 hf)
    exact hχs f 0 (by simp [h0])
  · have h1 := hχt (Sum.inl (Sum.inr j))
    simpa only [Sum.elim_inl, Sum.elim_inr] using h1
  · have h1 := hχt (Sum.inl (Sum.inl i))
    simp only [Sum.elim_inl] at h1
    rw [h1]
    exact (hμ₁ i).1.congr fun n => ((tr_seed hR' hiso (inv_mem (hfrbL _))).1).symm
  · have h1 := hχt (Sum.inr s)
    simp only [Sum.elim_inr] at h1
    rw [h1]
    have hNt : Tendsto (Nn s) (U : Filter ℕ) (nhds 1) :=
      ((hTW l E m D q Q hD hQ 0 s.1).2.2.2.2 _ (fun _ => s.1)).mono_left hU
    have h2 := hNt.mul (hμ₂ s).1
    rw [one_mul] at h2
    refine h2.congr fun n => ?_
    rw [mul_div_cancel₀ _ (hN _ _)]
    have hφ := (hTW l E m D q Q hD hQ n s.1).2.2.2.1
    simp only [κ]
    push_cast
    rw [(tr_seed hR' hiso (inv_mem hφ)).2, show m - 1 - s.2.val = m - (s.2.val + 1) by omega]
end seedA

end FramedDeformation.BaseLevelHeckeSeed
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriEigenvectorCriterion
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData

theorem iwEig_of (hT : FramedDeformation.IwahoriOrbitPullback.T.IwahoriOperatorGlobalEqLocal) (hP : FramedDeformation.IwahoriOrbitPullback.T.Pull) (hG : FramedDeformation.IwahoriOrbitPullback.T.LocGood)
    {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
    {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {U₀ : Set (Ideal Zb)} {w : TameTaylorWilesSystems.Pl D.L}
    {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {u : ℕ → Ql l} {φ : G} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} (wr : IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ)
    (hD : D.Ok) {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hQ : Q.Ok l n D.F D.L D.T) {x : 𝒜.A.X}
    (hx : Irr (Gal D.L) (gen (𝒜.A.r x))) {f : 𝒜.Γ → 𝒜.ι₀ → Ql l} (hf : f ∈ ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x)
    (f0 : f ≠ 0) {lam : ℕ → Ql l}
    (hl : ∀ j ≤ m, lam j ≠ 0 ∧ iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f = lam j • f) :
    IwahoriSelfPatching.HasIwahoriEigenvector₂ ι (𝒜.A.π x) w ϖ lam := by
  obtain ⟨hI, hk⟩ := hT l E m D C ι wt R' U₀ w ϖ u φ 𝒜 wr hD q Q n hQ f hf.2
  have hs := wr.localCondition₂ x hx hf.1
  have hs' : f ∈ Submodule.span (Ql l) {f | ∃ ψ : ((𝒜.A.π x).loc w).Y →ₛₗ[ι.symm.toRingHom]
      (𝒜.Γ → 𝒜.ι₀ → Ql l), (∀ h y, ψ (((𝒜.A.π x).loc w).π h y) = 𝒜.Fc.tr w (Ql l) 𝒜.ι₀ h (ψ y)) ∧
      ∃ y, f = ψ y} :=
    Submodule.span_mono (fun _ hg => by obtain ⟨ψ, _, h2, h3⟩ := hg; exact ⟨ψ, h2, h3⟩) hs
  obtain ⟨y, hy, y0, he⟩ := hP l D.L m w ι ((𝒜.A.π x).loc w) _ (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) ϖ f lam
    (hG D.L m (𝒜.A.π x) w (𝒜.A.irreducible_attached x hx).1) wr.unif hs' hI f0
    (fun j hj => (hk j hj).symm.trans (hl j hj).2)
  exact ⟨y, hy, y0, fun j hj => ⟨(hl j hj).1, he j hj⟩⟩

end FramedDeformation.IwahoriEigenvectorCriterion
end
end
section

theorem FramedDeformation.IwahoriOrbitPullback.locGood_holds : FramedDeformation.IwahoriOrbitPullback.T.LocGood := fun _ _ _ π w _ => FramedDeformation.AtBLc.good π w
end
section

open scoped Matrix Classical Pointwise
open Polynomial

noncomputable section
namespace FramedDeformation.PowerSumUnipotentTrace

theorem psum_inj {E : Type} [Field E] [CharZero E] {M M' : Multiset E}
    (h : ∀ k : ℕ, (M.map (· ^ k)).sum = (M'.map (· ^ k)).sum) : M = M' := by
  have p : ∀ p : E[X], (M.map p.eval).sum = (M'.map p.eval).sum := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q a b => simp only [Polynomial.eval_add, Multiset.sum_map_add, a, b]
    | monomial k c => simp only [Polynomial.eval_monomial, Multiset.sum_map_mul_left, h]
  ext a
  let q : E[X] := ∏ b ∈ (M + M').toFinset.erase a, (Polynomial.X - Polynomial.C b)
  have e : ∀ N : Multiset E, N ≤ M + M' → (N.map q.eval).sum = N.count a * q.eval a := fun N le => by
    rw [Finset.sum_multiset_map_count, Finset.sum_eq_single a, nsmul_eq_mul]
    · intro b hb ne
      rw [Polynomial.eval_prod, Finset.prod_eq_zero (i := b) (Finset.mem_erase.2 ⟨ne, Multiset.mem_toFinset.2
        (Multiset.mem_of_le le (Multiset.mem_toFinset.1 hb))⟩) (by simp), smul_zero]
    · intro h; rw [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 h), zero_smul]
  have q0 : q.eval a ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun b hb => by simpa [sub_eq_zero] using (Finset.mem_erase.1 hb).1.symm
  have := p q
  rw [e _ le_self_add, e _ le_add_self] at this
  exact_mod_cast mul_right_cancel₀ q0 this

theorem psum_rep {E : Type} [Field E] [CharZero E] {M : Multiset E} {m : ℕ} (hc : Multiset.card M = m)
    (h : ∀ k : ℕ, 0 < k → (M.map (· ^ k)).sum = (m : E)) : M = Multiset.replicate m 1 :=
  psum_inj fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hc]
    · simp [h k hk]

theorem charpoly_eq_prod_roots₄ {E : Type} [Field E] [IsAlgClosed E] {m : ℕ} (A : Matrix (Fin m) (Fin m) E) :
    A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol A.charpoly.roots :=
  (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
    IsAlgClosed.card_roots_eq_natDegree).symm

theorem tr_pow {E : Type} [Field E] [IsAlgClosed E] {m : ℕ} (A : Matrix (Fin m) (Fin m) E) (k : ℕ) :
    (A ^ k).trace = (A.charpoly.roots.map (· ^ k)).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ (charpoly_eq_prod_roots₄ A) k, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol,
    Polynomial.roots_multiset_prod_X_sub_C]

theorem card_roots {E : Type} [Field E] [IsAlgClosed E] {m : ℕ} (A : Matrix (Fin m) (Fin m) E) :
    Multiset.card A.charpoly.roots = m := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem unip_of_tr {E : Type} [Field E] [CharZero E] [IsAlgClosed E] {m : ℕ} (A : Matrix (Fin m) (Fin m) E)
    (h : ∀ k : ℕ, 0 < k → (A ^ k).trace = m) : (A - 1) ^ m = 0 := by
  have hM := psum_rep (card_roots A) fun k hk => (tr_pow A k).symm.trans (h k hk)
  have cp : A.charpoly = (X - C 1) ^ m := by
    rw [charpoly_eq_prod_roots₄ A, hM, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_replicate, Multiset.prod_replicate]
  have := Matrix.aeval_self_charpoly A
  rw [cp] at this
  simpa using this

theorem tr_unip {E : Type} [Field E] [CharZero E] [IsAlgClosed E] {m : ℕ} (B : Matrix (Fin m) (Fin m) E)
    (h : (B - 1) ^ m = 0) (k : ℕ) : (B ^ k).trace = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Matrix.trace]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hr : ∀ α ∈ B.charpoly.roots, α = 1 := fun α hα => by
    have hs : α ∈ spectrum E B :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hα)
    have := spectrum.subset_polynomial_aeval B ((X - C 1 : E[X]) ^ m) ⟨α, hs, rfl⟩
    have e : aeval B ((X - C 1 : E[X]) ^ m) = 0 := by simpa using h
    rw [e, spectrum.zero_eq] at this
    have h2 : α - 1 = 0 ∧ ¬m = 0 := by simpa using this
    exact sub_eq_zero.1 h2.1
  rw [tr_pow, Multiset.eq_replicate.2 ⟨card_roots B, hr⟩]
  simp

end FramedDeformation.PowerSumUnipotentTrace
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.GenericFibreMultiplicativity
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem gen_one {L : Fld} {r : Rep m (Ol l)} (h : IsHom (Gal L) r) : gen r 1 = 1 := by
  have e := h 1 (Gal L).one_mem 1 (Gal L).one_mem
  rw [one_mul] at e
  have r1 : r 1 = 1 := by simpa using e
  simp [gen, r1]

theorem gen_mul {L : Fld} {r : Rep m (Ol l)} (h : IsHom (Gal L) r) {a b : G} (ha : a ∈ Gal L)
    (hb : b ∈ Gal L) : gen r (a * b) = gen r a * gen r b := by
  simp only [gen, h a ha b hb, map_mul]

theorem gen_pow {L : Fld} {r : Rep m (Ol l)} (h : IsHom (Gal L) r) {a : G} (ha : a ∈ Gal L) (j : ℕ) :
    gen r (a ^ j) = gen r a ^ j := by
  induction j with
  | zero => simpa using gen_one h
  | succ j ih => rw [pow_succ, gen_mul h ((Gal L).pow_mem ha j) ha, ih, pow_succ]

end FramedDeformation.GenericFibreMultiplicativity

open FramedDeformation.GenericFibreMultiplicativity in
theorem FramedDeformation.IwahoriOrbitPullback.orbit_holds : FramedDeformation.IwahoriOrbitPullback.T.Orbit := by
  intro l _ m F L r P₀ g hCM hr polarization_condition hP hl hg hU s hs
  obtain ⟨hs1, hs2⟩ := Subgroup.mem_inf.1 hs
  have hLF : Gal L ≤ Gal F := IntermediateField.fixingSubgroup_le hCM.le
  set t := g⁻¹ * s * g with ht
  have ht1 : t ∈ Ine P₀ := AutomorphyLiftingStatement.mem_Ine_smul.1 hs1
  have htF : t ∈ Gal F := (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hg) (hLF hs2)) hg
  have ht2 : t ∈ Gal L := hCM.unr P₀ hP (Subgroup.mem_inf.2 ⟨ht1, htF⟩)
  have hti : t⁻¹ ∈ Gal L := (Gal L).inv_mem ht2
  have hU1 := hU t (Subgroup.mem_inf.2 ⟨ht1, ht2⟩)
  have hU2 := hU t⁻¹ (Subgroup.mem_inf.2 ⟨(Ine P₀).inv_mem ht1, hti⟩)
  have hsk : ∀ k : ℕ, s ^ k = g * t ^ k * g⁻¹ := fun k => by rw [← conj_pow, ht]; group
  refine FramedDeformation.PowerSumUnipotentTrace.unip_of_tr _ fun k hk => ?_
  rw [← Units.val_pow_eq_pow_val, ← gen_pow hr.1 hs2 k, hsk k]
  by_cases hgL : g ∈ Gal L
  · rw [gen_mul hr.1 ((Gal L).mul_mem hgL ((Gal L).pow_mem ht2 k)) ((Gal L).inv_mem hgL),
      gen_mul hr.1 hgL ((Gal L).pow_mem ht2 k), Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle,
      ← Units.val_mul, ← gen_mul hr.1 ((Gal L).inv_mem hgL) hgL, inv_mul_cancel, gen_one hr.1, Units.val_one,
      one_mul, gen_pow hr.1 ht2, Units.val_pow_eq_pow_val]
    exact FramedDeformation.PowerSumUnipotentTrace.tr_unip _ hU1 k
  · have hp := polarization_condition g hg hgL (t ^ k) ((Gal L).pow_mem ht2 k)
    rw [LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP hl ((Ine P₀).pow_mem ht1 k), one_pow, one_mul, ← inv_pow, gen_pow hr.1 hti,
      Units.val_pow_eq_pow_val, FramedDeformation.PowerSumUnipotentTrace.tr_unip _ hU2] at hp
    exact hp

end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriNilpotenceConditions
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData

namespace T
def NilLin : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (M : Type) [AddCommGroup M] [Module K M]
  (m e s : ℕ) (U : ℕ → Module.End K M) (W : Submodule K M) (Y : Fin s → Submodule K M),
  W ≤ ⨆ k, Y k → (∀ j, ∀ f ∈ W, U j f ∈ W) →
  (∀ k, FiniteDimensional K (Y k) ∧ Module.finrank K (Y k) ≤ e) →
  (∀ k j, ∀ y ∈ Y k, U j y ∈ Y k) → (∀ k j j', ∀ y ∈ Y k, U j (U j' y) = U j' (U j y)) →
  (∀ j, m < j → U j = 1) →
  ∀ T ∈ Algebra.adjoin K (Set.range U), (∀ f ∈ W, ∀ lam : ℕ → K, (∀ j ≤ m, U j f = lam j • f) → T f = 0) →
  ∀ f ∈ W, (T ^ e) f = 0
def CommutingStablePieceCover : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'), IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ → D.Ok →
  ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ x, Irr (Gal D.L) (gen (𝒜.A.r x)) →
  ∃ (s : ℕ) (Y : Fin s → Submodule (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l)), ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x ≤ ⨆ k, Y k ∧
    ∀ k, (FiniteDimensional (Ql l) (Y k) ∧ Module.finrank (Ql l) (Y k) ≤ m.factorial) ∧
      (∀ j, ∀ y ∈ Y k, iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j y ∈ Y k) ∧
      ∀ j j', ∀ y ∈ Y k, iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j (iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j' y) =
        iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j' (iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j y)
def LevStab : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'), IwahoriPlaceProperties 𝒜 U₀ w ϖ u φ → D.Ok →
  ∀ (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ), Q.Ok l n D.F D.L D.T → ∀ j, ∀ f ∈ FmQ 𝒜 (KlQ 𝒜 Q (l ^ n)),
    iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n)) j f ∈ FmQ 𝒜 (KlQ 𝒜 Q (l ^ n))
end T
end FramedDeformation.IwahoriNilpotenceConditions
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriNilpotenceAssembly
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.IwahoriPlaceData

theorem wNil_asm (hN : FramedDeformation.IwahoriNilpotenceConditions.T.NilLin) (hY : FramedDeformation.IwahoriNilpotenceConditions.T.CommutingStablePieceCover) (hL : FramedDeformation.IwahoriNilpotenceConditions.T.LevStab)
    (hS : FramedDeformation.IwahoriPlaceData.T.IwahoriOperatorsPreserveConstituents) : FramedDeformation.IwahoriPlaceData.T.IwahoriOperatorNilpotence := by
  intro l _ E m D _ C ι wt R' U₀ w ϖ u φ 𝒜 hR hD
  refine ⟨m.factorial, fun q Q n hQ x hx T hT h0 f hf => ?_⟩
  obtain ⟨s, Y, hWY, hY'⟩ := hY l E m D C ι wt R' U₀ w ϖ u φ 𝒜 hR hD q Q n hQ x hx
  refine hN (Ql l) _ m m.factorial s (iwahoriOperatorU 𝒜 w ϖ (KlQ 𝒜 Q (l ^ n))) (ConstituentAtLevel₂ 𝒜 (KlQ 𝒜 Q (l ^ n)) x) Y hWY
    (fun j g hg => ⟨hS l E m D C ι wt R' U₀ w ϖ u φ 𝒜 hR hD q Q n hQ x j g hg,
      hL l E m D C ι wt R' U₀ w ϖ u φ 𝒜 hR hD q Q n hQ j g hg.2⟩)
    (fun k => (hY' k).1) (fun k => (hY' k).2.1) (fun k => (hY' k).2.2)
    (fun j hj => by simp [iwahoriOperatorU, Nat.not_le.2 hj]) T hT h0 f hf

end FramedDeformation.IwahoriNilpotenceAssembly
end
end
