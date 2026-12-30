import Gln.Reciprocity.RegularWeight.LocalFields.Units.PrincipalUnits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.SquareZeroExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
section

open scoped Matrix
open LocalLiftingRing AutomorphyLiftingStatement FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace FramedDeformation.GramSpanRigidity
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem span_of_gram (hm : 0 < m) (u : Fin m × Fin m → Matrix (Fin m) (Fin m) (Ql l))
    (h : (FramedDeformation.GramCasimirIntertwiner.gram u).det ≠ 0) : Submodule.span (Ql l) (Set.range u) = ⊤ := by
  have hli : LinearIndependent (Ql l) u := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    have hv : Matrix.vecMul w (FramedDeformation.GramCasimirIntertwiner.gram u) = 0 := by
      funext k'
      have : (∑ k, w k • u k) * u k' = 0 := by rw [hw, zero_mul]
      have h2 := congrArg Matrix.trace this
      simpa [Matrix.vecMul, dotProduct, FramedDeformation.GramCasimirIntertwiner.gram, Finset.sum_mul, Matrix.trace_sum,
        Matrix.trace_smul] using h2
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero h hv)
  haveI : Nonempty (Fin m × Fin m) := ⟨(⟨0, hm⟩, ⟨0, hm⟩)⟩
  apply hli.span_eq_top_of_card_eq_finrank
  simp [Module.finrank_matrix]

theorem rigAt_move {pol : Prop} {Δ : Type} [Group Δ] {θ : Δ →* Δ} {a : Δ → OE E}
    {s s' : Δ → BlockMatrix₃ m (OE E)} {sc sc' : BlockMatrix₃ m (OE E)} {ε ε' : ℝ} (hR : RigAt pol θ a s sc ε') (hεε : ε ≤ ε')
    (hs : ∀ γ i j, ‖((s' γ i j : OE E) : Ql l) - (s γ i j : Ql l)‖ ≤ ε)
    (hc : ∀ i j, ‖((sc' i j : OE E) : Ql l) - (sc i j : Ql l)‖ ≤ ε) : RigAt pol θ a s' sc' ε := by
  intro t t' tc tc' hT hT' hN hNc hNc' htr
  exact hR t t' tc tc' hT hT'
    (fun γ => ⟨fun i j => (FramedDeformation.HenselRootLifting.norm_sub_le_of ((hN γ).1 i j) (hs γ i j)).trans hεε,
      fun i j => (FramedDeformation.HenselRootLifting.norm_sub_le_of ((hN γ).2 i j) (hs γ i j)).trans hεε⟩)
    (fun i j => (FramedDeformation.HenselRootLifting.norm_sub_le_of (hNc i j) (hc i j)).trans hεε)
    (fun i j => (FramedDeformation.HenselRootLifting.norm_sub_le_of (hNc' i j) (hc i j)).trans hεε) htr

end FramedDeformation.GramSpanRigidity
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Filter FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements Polynomial

noncomputable section
namespace FramedDeformation.SpanningAtNearbyPoint
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

theorem lim_uniq {U : Ultrafilter ℕ} {u : ℕ → OE E} {x y : OE E} (hx : IsUltrafilterLimit U u x) (hy : IsUltrafilterLimit U u y) :
    x = y := Subtype.ext (tendsto_nhds_unique hx hy)

theorem cst_map {U : Ultrafilter ℕ} (Z : PatchedRingCoordinates D q k) (ξs : OPt Z.R)
    (hL : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit U (fun n => D.R' (γ n) i j) (ξs (Z.r γ i j)))
    {g : G} (hg : g ∈ Gal D.F) : (Z.r (cst g)).map ξs = D.R' g := by
  exact Matrix.ext fun i j => lim_uniq (hL (cst g) (fun _ => hg) i j) (tendsto_const_nhds : IsUltrafilterLimit U (fun _ => D.R' g i j) _)

theorem eval_map_point {A : CompleteNoetherianLocalAlgebra E} (Q : A.R[X]) (φ : OPt A) (t : OE E) :
    (Q.map (φ : A.R →+* OE E)).eval t = φ (Q.eval (algebraMap (OE E) A.R t)) := by
  have h1 : φ (algebraMap (OE E) A.R t) = t := φ.commutes t
  conv_lhs => rw [← h1]
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply (φ : A.R →+* OE E) _

theorem blk_map {A : CompleteNoetherianLocalAlgebra E} (M : BlockMatrix₃ m A.R) (φ : OPt A) :
    (M.map φ).toBlocks₁₁ = M.toBlocks₁₁.map φ := rfl

theorem const_mem_of_mem_gal {g : G} (hg : g ∈ Gal D.L) : cst g ∈ GaloisSequenceSubgroup₂ D := fun _ _ => hg

theorem det_map {A : CompleteNoetherianLocalAlgebra E} (u : Fin m × Fin m → Matrix (Fin m) (Fin m) A.R) (φ : OPt A) :
    φ (FramedDeformation.GramCasimirIntertwiner.gram u).det = (FramedDeformation.GramCasimirIntertwiner.gram fun k => (u k).map φ).det := by
  show (φ : A.R →+* OE E) (FramedDeformation.GramCasimirIntertwiner.gram u).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, FramedDeformation.GramBasisSelection₂.gram_map]; rfl

theorem det_coe (u : Fin m × Fin m → Matrix (Fin m) (Fin m) (OE E)) :
    (((FramedDeformation.GramCasimirIntertwiner.gram u).det : OE E) : Ql l) = (FramedDeformation.GramCasimirIntertwiner.gram fun k => (u k).map ((↑) : OE E → Ql l)).det := by
  show (OE E).subtype (FramedDeformation.GramCasimirIntertwiner.gram u).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, FramedDeformation.GramBasisSelection₂.gram_map]; rfl

theorem spans_at (hm : 0 < m) {U : Ultrafilter ℕ} (Z : PatchedRingCoordinates D q k) (ξs ξ : OPt Z.R) (L₁ : Fld)
    (hL : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit U (fun n => D.R' (γ n) i j) (ξs (Z.r γ i j)))
    (hDF : Gal D.L ≤ Gal D.F) {ε δ₀ : ℝ} (hεδ : ε < δ₀) (g : Fin m × Fin m → G)
    (hg : ∀ i, g i ∈ Gal L₁ ∧ g i ∈ Gal D.L)
    (hδ : δ₀ ≤ ‖(((Matrix.of fun i j =>
      ((D.R' (g i)).toBlocks₁₁ * (D.R' (g j)).toBlocks₁₁).trace).det : OE E) : Ql l)‖)
    (hx : ∀ x, ‖((ξ x - ξs x : OE E) : Ql l)‖ ≤ ε) :
    Spans (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ γ).toBlocks₁₁) ∧ ChangeOfWeight.SpansOn Z L₁ ξ := by
  set u : Fin m × Fin m → Matrix (Fin m) (Fin m) Z.R.R := fun k => (Z.r (cst (g k))).toBlocks₁₁ with hu
  have hs : ξs (FramedDeformation.GramCasimirIntertwiner.gram u).det = (Matrix.of fun i j =>
      ((D.R' (g i)).toBlocks₁₁ * (D.R' (g j)).toBlocks₁₁).trace).det := by
    rw [det_map]
    have : (fun k => (u k).map ξs) = fun k => (D.R' (g k)).toBlocks₁₁ := by
      funext k; rw [hu, ← blk_map, cst_map Z ξs hL (hDF (hg k).2)]
    rw [this]; rfl
  have hn : ‖((ξ (FramedDeformation.GramCasimirIntertwiner.gram u).det : OE E) : Ql l)‖ = ‖((ξs (FramedDeformation.GramCasimirIntertwiner.gram u).det : OE E) : Ql l)‖ := by
    apply FramedDeformation.HenselRootLifting.norm_eq_of_lt
    have := hx (FramedDeformation.GramCasimirIntertwiner.gram u).det
    push_cast at this
    rw [hs] at this ⊢; exact lt_of_le_of_lt this (lt_of_lt_of_le hεδ hδ)
  have h0 : ((ξ (FramedDeformation.GramCasimirIntertwiner.gram u).det : OE E) : Ql l) ≠ 0 := by
    rw [← norm_pos_iff, hn, hs]
    exact lt_of_lt_of_le (lt_of_le_of_lt ((norm_nonneg _).trans (hx 0)) hεδ) hδ
  rw [det_map, det_coe] at h0
  have hsp := FramedDeformation.GramSpanRigidity.span_of_gram hm _ h0
  constructor
  · refine top_unique (hsp.symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨cst (g k), const_mem_of_mem_gal (hg k).2⟩, rfl⟩
  · refine top_unique (hsp.symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨cst (g k), fun _ => (hg k).1, rfl⟩

end FramedDeformation.SpanningAtNearbyPoint
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Filter FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements Polynomial

noncomputable section
namespace FramedDeformation.RegularElementAtPoint
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

theorem regEl_at (fd : FiniteDimensional ℚ_[l] E) {U : Ultrafilter ℕ} (Z : PatchedRingCoordinates D q k) (ξs ξ : OPt Z.R)
    (hL : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit U (fun n => D.R' (γ n) i j) (ξs (Z.r γ i j)))
    (hDF : Gal D.L ≤ Gal D.F) {ε d : ℝ} (hd0 : 0 ≤ d) (hε : ε < d ^ (2 * (m - 1))) (hε' : ε < d ^ (m - 1))
    (h : G) (hh : h ∈ Gal D.L) (t : Fin m → OE E)
    (hP : (D.R' h).toBlocks₁₁.charpoly = ∏ i, (X - C (t i)))
    (hsep : ∀ i j, i ≠ j → d ≤ ‖((t i - t j : OE E) : Ql l)‖)
    (hx : ∀ x, ‖((ξ x - ξs x : OE E) : Ql l)‖ ≤ ε) :
    HasRegularElement (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ γ).toBlocks₁₁) := by
  set Q := (Z.r (cst h)).toBlocks₁₁.charpoly with hQ
  have hf : ((tP Z ξ ⟨cst h, FramedDeformation.SpanningAtNearbyPoint.const_mem_of_mem_gal hh⟩).toBlocks₁₁).charpoly = Q.map (ξ : Z.R.R →+* OE E) := by
    rw [hQ, ← Matrix.charpoly_map]; rfl
  have hPs : Q.map (ξs : Z.R.R →+* OE E) = ∏ i, (X - C (t i)) := by
    rw [hQ, ← Matrix.charpoly_map, ← hP]
    congr 1
    show ((Z.r (cst h)).map ξs).toBlocks₁₁ = _
    rw [FramedDeformation.SpanningAtNearbyPoint.cst_map Z ξs hL (hDF hh)]
  have hmon : (Q.map (ξ : Z.R.R →+* OE E)).Monic := by rw [← hf]; exact Matrix.charpoly_monic _
  have hdeg : (Q.map (ξ : Z.R.R →+* OE E)).natDegree = m := by
    rw [← hf, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨b, hb, hfb⟩ := FramedDeformation.PolynomialSplittingHensel.split fd _ hmon hdeg t d ε hd0 hsep hε hε'
    (fun i => by
      rw [← hPs, FramedDeformation.SpanningAtNearbyPoint.eval_map_point, FramedDeformation.SpanningAtNearbyPoint.eval_map_point]
      simpa using hx (Q.eval (algebraMap (OE E) Z.R.R (t i))))
    (fun i => by
      rw [← hPs, Polynomial.derivative_map, Polynomial.derivative_map, FramedDeformation.SpanningAtNearbyPoint.eval_map_point, FramedDeformation.SpanningAtNearbyPoint.eval_map_point]
      simpa using hx (Q.derivative.eval (algebraMap (OE E) Z.R.R (t i))))
  exact ⟨⟨cst h, FramedDeformation.SpanningAtNearbyPoint.const_mem_of_mem_gal hh⟩, b, hb, hf.trans hfb⟩

end FramedDeformation.RegularElementAtPoint
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.RigidityMonotone
open FramedDeformation.GramCasimirIntertwiner FramedDeformation.GramBasisSelection₂ FramedDeformation.GradedBlockStructure FramedDeformation.GradedRigidityIntegral

theorem rigAtPow {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {pol : Prop} {Δ : Type} [Group Δ] {θ : Δ →* Δ}
    {a : Δ → OE E} {s : Δ → BlockMatrix₃ m (OE E)} {sc : BlockMatrix₃ m (OE E)} (hm : 0 < m)
    {ϖ : OE E} (hϖ0 : (ϖ : Ql l) ≠ 0) (hϖ1 : ‖(ϖ : Ql l)‖ < 1) (gi : Fin m × Fin m → Δ) (e : ℕ) (q : OE E)
    (hq : ϖ ^ e = (gram fun k => (s (gi k)).toBlocks₁₁).det * q) :
    FramedDeformation.PatchedFullnessStatements.RigAt pol θ a s sc (‖(ϖ : Ql l)‖ ^ (e + 2)) := by
  intro t t' tc tc' hT hT' hN hNc hNc' htr
  have hε1 : ‖(ϖ : Ql l)‖ ^ (e + 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hϖ1.le
  obtain ⟨o, ho⟩ : ∃ o : OE E →+* Ol l, ∀ x, ((o x : Ol l) : Ql l) = (x : Ql l) :=
    ⟨Subring.inclusion (T := (Ol l).toSubring) inf_le_right, fun x => rfl⟩
  let f := (Ol l).subtype
  have finj : Function.Injective f := Subtype.coe_injective
  have bnd : ∀ (X : BlockMatrix₃ m (Ql l)) (Y : BlockMatrix₃ m (OE E)), GlobalPatchedRing.Nr (‖(ϖ : Ql l)‖ ^ (e + 2)) X Y →
      ∀ i j, ‖X i j‖ ≤ 1 := fun X Y h i j => GradedRepDescent.norm_le_one_of_norm_sub_le₃ hε1 (h i j) (LocalLiftingRing.nle _)
  let T := fun γ => GradedRepDescent.lift (t γ)
  let T' := fun γ => GradedRepDescent.lift (t' γ)
  let Tc := GradedRepDescent.lift tc
  let Tc' := GradedRepDescent.lift tc'
  have hTm : ∀ γ, (T γ).map f = t γ := fun γ => GradedRepDescent.lift_map (bnd _ _ (hN γ).1)
  have hTm' : ∀ γ, (T' γ).map f = t' γ := fun γ => GradedRepDescent.lift_map (bnd _ _ (hN γ).2)
  have hTcm : Tc.map f = tc := GradedRepDescent.lift_map (bnd _ _ hNc)
  have hTcm' : Tc'.map f = tc' := GradedRepDescent.lift_map (bnd _ _ hNc')
  have ha : (fun γ => f (o (a γ))) = fun γ => (a γ : Ql l) := funext fun γ => ho (a γ)
  have hTO : GlobalPatchedRing.GRep pol θ (fun γ => o (a γ)) T Tc := by
    refine GradedRepDescent.blockRep_of_map_injective f finj ?_
    have ht : (fun γ => (T γ).map f) = t := funext hTm
    rw [ht, hTcm, ha]; exact hT
  have hTO' : GlobalPatchedRing.GRep pol θ (fun γ => o (a γ)) T' Tc' := by
    refine GradedRepDescent.blockRep_of_map_injective f finj ?_
    have ht : (fun γ => (T' γ).map f) = t' := funext hTm'
    rw [ht, hTcm', ha]; exact hT'
  have hx0 : o ϖ ≠ 0 := fun h => hϖ0 (by rw [← ho ϖ, h]; simp)
  have hxm : o ϖ ∈ maximalIdeal (Ol l) := (residue_eq_zero_iff _).1 (LocalLiftingRing.res_iff.2 (by rw [ho]; exact hϖ1))
  have cng : ∀ (X : BlockMatrix₃ m (Ol l)) (Y : BlockMatrix₃ m (OE E)), GlobalPatchedRing.Nr (‖(ϖ : Ql l)‖ ^ (e + 2)) (X.map f) Y →
      ∀ i j, o ϖ ^ (e + 2) ∣ X i j - o (Y i j) := by
    intro X Y h i j
    refine GradedRepDescent.oDvd (by simpa [ho] using pow_ne_zero (e + 2) hϖ0) ?_
    have := h i j
    simpa [f, ho, norm_pow] using this
  have hc1 : ∀ γ, GlobalPatchedRing.Cng (o ϖ ^ (e + 2)) (T γ).toBlocks₁₁ (((s γ).toBlocks₁₁).map o) :=
    fun γ i j => cng (T γ) (s γ) (by rw [hTm]; exact (hN γ).1) (Sum.inl i) (Sum.inl j)
  have hc1' : ∀ γ, GlobalPatchedRing.Cng (o ϖ ^ (e + 2)) (T' γ).toBlocks₁₁ (((s γ).toBlocks₁₁).map o) :=
    fun γ i j => cng (T' γ) (s γ) (by rw [hTm']; exact (hN γ).2) (Sum.inl i) (Sum.inl j)
  have hM1 : GlobalPatchedRing.IsMatrixMonoidHom fun γ => (T γ).toBlocks₁₁ := ⟨blockRep_toBlocks11_mul hTO, blockRep_toBlocks11_one hTO⟩
  have hM1' : GlobalPatchedRing.IsMatrixMonoidHom fun γ => (T' γ).toBlocks₁₁ := ⟨blockRep_toBlocks11_mul hTO', blockRep_toBlocks11_one hTO'⟩
  obtain ⟨-, hint⟩ := LinearRigidityProof.core (s := fun γ => (s γ).toBlocks₁₁) hm gi e q hq (Ol l) o hx0 hxm (e + 2)
    (by omega) (fun γ => (T γ).toBlocks₁₁) (fun γ => (T' γ).toBlocks₁₁) hM1 hM1' hc1 hc1'
  obtain ⟨hcent, -⟩ := LinearRigidityProof.core (s := fun γ => (s γ).toBlocks₁₁) hm gi e q hq (Ol l) o hx0 hxm (e + 2)
    (by omega) (fun γ => (T' γ).toBlocks₁₁) (fun γ => (T γ).toBlocks₁₁) hM1' hM1 hc1' hc1
  have htrO : ∀ γ, ((T γ).toBlocks₁₁).trace = ((T' γ).toBlocks₁₁).trace := fun γ => by
    apply finj
    have h1 : ∀ X : Matrix (Fin m) (Fin m) (Ol l), f X.trace = (X.map f).trace := fun X => by
      simp [Matrix.trace, f]
    have e1 : ((T γ).toBlocks₁₁).map f = (t γ).toBlocks₁₁ := by rw [← hTm γ]; rfl
    have e2 : ((T' γ).toBlocks₁₁).map f = (t' γ).toBlocks₁₁ := by rw [← hTm' γ]; rfl
    rw [h1, h1, e1, e2]; exact htr γ
  obtain ⟨g1, hg1c, hg1⟩ := hint htrO
  have hres : ∀ x : Ol l, o ϖ ∣ x → residue (Ol l) x = 0 := fun x hx => by
    obtain ⟨c, rfl⟩ := hx; exact (residue_eq_zero_iff _).2 (Ideal.mul_mem_right _ _ hxm)
  have hg : g1.map (residue (Ol l)) = 1 := by
    ext i j
    have h2 := hg1c i j
    rw [show e + 2 - (e + 1) = 1 by omega, pow_one] at h2
    have h3 := hres _ h2
    rw [map_sub, sub_eq_zero] at h3
    simp only [Matrix.map_apply]; rw [h3]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hC : Tc.map (residue (Ol l)) = Tc'.map (residue (Ol l)) := by
    ext i j
    have a1 := hres _ (dvd_trans (dvd_pow_self _ (by omega : e + 2 ≠ 0))
      (cng Tc sc (by rw [hTcm]; exact hNc) i j))
    have a2 := hres _ (dvd_trans (dvd_pow_self _ (by omega : e + 2 ≠ 0))
      (cng Tc' sc (by rw [hTcm']; exact hNc') i j))
    rw [map_sub, sub_eq_zero] at a1 a2
    simp only [Matrix.map_apply]; rw [a1, a2]
  obtain ⟨G, hG0, hGr, hGi, hGc⟩ := exists_intertwiner_map_residue_eq_one hm hTO hTO' g1 hg1 hcent hg hC (fun z hz => exists_mul_self_eq_of_residue_eq_one z hz)
  refine ⟨G.map f, ⟨?_, ?_, fun hp => ?_⟩, fun i j => ?_, fun γ => ?_, ?_⟩
  · show (G.toBlocks₁₂).map f = 0; rw [hG0.1]; simp
  · show (G.toBlocks₂₁).map f = 0; rw [hG0.2.1]; simp
  · rw [← Matrix.transpose_map, ← GradedRepDescent.map_splitSymmetricForm f, ← Matrix.map_mul, ← Matrix.map_mul, hG0.2.2 hp]
  · have h1 := congrFun (congrFun hGr i) j
    have h2 : residue (Ol l) (G i j - (1 : BlockMatrix₃ m (Ol l)) i j) = 0 := by
      rw [map_sub, sub_eq_zero]; simp only [Matrix.map_apply] at h1; rw [h1]
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have h3 := LocalLiftingRing.res_iff.1 h2
    have h4 : ((G i j - (1 : BlockMatrix₃ m (Ol l)) i j : Ol l) : Ql l) = (G.map f - 1) i j := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h, f]
    rw [← h4]; exact h3
  · rw [← hTm γ, ← hTm' γ, ← Matrix.map_mul, ← Matrix.map_mul, hGi γ]
  · rw [← hTcm, ← hTcm', ← Matrix.map_mul, ← Matrix.map_mul, hGc]


theorem rigAtMono {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {pol : Prop} {Δ : Type} [Group Δ] {θ : Δ →* Δ}
    {a : Δ → OE E} {s : Δ → BlockMatrix₃ m (OE E)} {sc : BlockMatrix₃ m (OE E)} {ε ε' : ℝ} (h : ε ≤ ε')
    (hR : FramedDeformation.PatchedFullnessStatements.RigAt pol θ a s sc ε') : FramedDeformation.PatchedFullnessStatements.RigAt pol θ a s sc ε := by
  intro t t' tc tc' hT hT' hN hNc hNc' htr
  exact hR t t' tc tc' hT hT' (fun γ => ⟨fun i j => ((hN γ).1 i j).trans h, fun i j => ((hN γ).2 i j).trans h⟩)
    (fun i j => (hNc i j).trans h) (fun i j => (hNc' i j).trans h) htr

end FramedDeformation.RigidityMonotone
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section

theorem ChangeOfWeight.rigUHolds : ChangeOfWeight.T.UniformRigidity := by
  intro l _ m δ₀ hm hδ
  have hc0 : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 LocalLiftingRing.l_ne
  have hc1 : ‖(l : Ql l)‖ < 1 := LocalLiftingRing.norm_l
  have hmin0 : 0 < min δ₀ 1 := lt_min hδ one_pos
  have hc3 : ‖(l : Ql l)‖ ^ 3 < 1 := pow_lt_one₀ hc0.le hc1 (by norm_num)
  refine ⟨min δ₀ 1 * ‖(l : Ql l)‖ ^ 3 / 2, by positivity, ?_, ?_⟩
  · have : min δ₀ 1 * ‖(l : Ql l)‖ ^ 3 ≤ ‖(l : Ql l)‖ ^ 3 :=
      mul_le_of_le_one_left (by positivity) (min_le_right _ _)
    linarith
  intro E pol Δ _ θ a s sc fd _ ⟨γ, hγ⟩
  obtain ⟨ϖ, hϖ0, hϖ1, hϖd⟩ := LocalLiftingRing.unif fd
  set d : OE E := (Matrix.of fun i j =>
      ((s (γ i)).toBlocks₁₁ * (s (γ j)).toBlocks₁₁).trace).det with hdd
  have hd0 : (d : Ql l) ≠ 0 := fun h => by rw [h, norm_zero] at hγ; linarith
  have hd1 : ‖(d : Ql l)‖ ≤ 1 := LocalLiftingRing.nle d
  have hlϖ : ‖(l : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ := by
    have := LocalLiftingRing.norm_of_dvd (hϖd (l : OE E) LocalLiftingRing.norm_natCast_coefficientRing_lt_one)
    simpa using this
  have hex : ∃ e : ℕ, ‖(ϖ : Ql l)‖ ^ e ≤ ‖(d : Ql l)‖ := by
    obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hd0) hϖ1
    exact ⟨e, he.le⟩
  classical
  set e := Nat.find hex with he
  obtain ⟨q, hq⟩ := LocalLiftingRing.dvd_of_norm (b := ϖ ^ e) hd0 (by simpa [norm_pow] using Nat.find_spec hex)
  have hϖn : 0 ≤ ‖(ϖ : Ql l)‖ := norm_nonneg _
  have key : ‖(d : Ql l)‖ * ‖(ϖ : Ql l)‖ ^ 3 ≤ ‖(ϖ : Ql l)‖ ^ (e + 2) := by
    obtain h0 | ⟨k, hk⟩ : e = 0 ∨ ∃ k, e = k + 1 := by
      rcases Nat.eq_zero_or_pos e with h | h
      · exact Or.inl h
      · exact Or.inr ⟨e - 1, by omega⟩
    · rw [h0, zero_add]
      calc ‖(d : Ql l)‖ * ‖(ϖ : Ql l)‖ ^ 3 ≤ 1 * ‖(ϖ : Ql l)‖ ^ 3 :=
            mul_le_mul_of_nonneg_right hd1 (by positivity)
        _ ≤ ‖(ϖ : Ql l)‖ ^ 2 := by
            rw [one_mul]; exact pow_le_pow_of_le_one hϖn hϖ1.le (by norm_num)
    · have hkl : k < e := by omega
      have h1 : ‖(d : Ql l)‖ < ‖(ϖ : Ql l)‖ ^ k := not_le.1 (Nat.find_min hex hkl)
      rw [hk, show k + 1 + 2 = k + 3 by omega, pow_add]
      exact mul_le_mul_of_nonneg_right h1.le (by positivity)
  have hε : min δ₀ 1 * ‖(l : Ql l)‖ ^ 3 / 2 ≤ ‖(ϖ : Ql l)‖ ^ (e + 2) := by
    have a1 : min δ₀ 1 * ‖(l : Ql l)‖ ^ 3 ≤ ‖(d : Ql l)‖ * ‖(ϖ : Ql l)‖ ^ 3 :=
      mul_le_mul ((min_le_left _ _).trans hγ) (pow_le_pow_left₀ (norm_nonneg _) hlϖ 3) (by positivity)
        (norm_nonneg _)
    have a2 : 0 ≤ min δ₀ 1 * ‖(l : Ql l)‖ ^ 3 := by positivity
    linarith
  exact FramedDeformation.RigidityMonotone.rigAtMono hε (FramedDeformation.RigidityMonotone.rigAtPow hm hϖ0 hϖ1 γ e q hq)

end

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section

theorem ChangeOfWeight.deepOf_of (hRU : ChangeOfWeight.T.UniformRigidity) : ChangeOfWeight.T.DeepOf := by
  intro l _ m δ₀ hm hδ
  obtain ⟨εR, hεR0, hεR1, hR⟩ := hRU l m δ₀ hm hδ
  set d := min δ₀ 1 with hdd
  have hd0 : 0 < d := lt_min hδ one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdδ : d ≤ δ₀ := min_le_left _ _
  have hp0 : 0 < d ^ (2 * m) := pow_pos hd0 _
  have hp1 : d ^ (2 * m) ≤ d ^ (2 * (m - 1)) := pow_le_pow_of_le_one hd0.le hd1 (by omega)
  have hp2 : d ^ (2 * m) ≤ d ^ (m - 1) := pow_le_pow_of_le_one hd0.le hd1 (by omega)
  have hp3 : d ^ (2 * m) ≤ δ₀ :=
    (pow_le_pow_of_le_one hd0.le hd1 (by omega : 1 ≤ 2 * m)).trans ((pow_one d).le.trans hdδ)
  refine ⟨min εR (d ^ (2 * m)) / 2, by positivity, by linarith [min_le_left εR (d ^ (2 * m))], ?_⟩
  intro ε E q k D U Z c₀ hc a L₁ ξs ξ hε0 hεε hOk hA hDF hc₀F hc₀L hsq polarization_condition ha hL hgram hreg hx
  have e1 : ε ≤ εR := by linarith [min_le_left εR (d ^ (2 * m))]
  have e2 : ε < d ^ (2 * m) := by linarith [min_le_right εR (d ^ (2 * m))]
  obtain ⟨g, hg, hδg⟩ := hgram
  have hG := FramedDeformation.PatchedFullnessStatements.patchedRingMapShape_holds l E m q k D U Z c₀ hc a (OE E) ξs (fun γ => a γ.1) hA hDF hc₀F hc₀L hsq
    polarization_condition ha (fun _ => rfl)
  have hs : ∀ i, tP Z ξs ⟨cst (g i), FramedDeformation.SpanningAtNearbyPoint.const_mem_of_mem_gal (hg i).2⟩ = D.R' (g i) :=
    fun i => FramedDeformation.SpanningAtNearbyPoint.cst_map Z ξs hL (hDF (hg i).2)
  have hR1 := hR E D.pol (GaloisSequenceSubgroup₂ D) (thC D c₀ hc) (fun γ => a γ.1) (tP Z ξs) (valueAtConstant Z c₀ ξs) hOk.fd hG
    ⟨fun i => ⟨cst (g i), FramedDeformation.SpanningAtNearbyPoint.const_mem_of_mem_gal (hg i).2⟩, by simp only [hs]; exact hδg⟩
  have hxc : ∀ x, ‖((ξ x : OE E) : Ql l) - ((ξs x : OE E) : Ql l)‖ ≤ ε := fun x => by
    have := hx x; push_cast at this; exact this
  obtain ⟨hsp, hso⟩ := FramedDeformation.SpanningAtNearbyPoint.spans_at hOk.pos Z ξs ξ L₁ hL hDF (lt_of_lt_of_le e2 hp3) g hg hδg hx
  obtain ⟨h, hh, t, hP, hsep⟩ := hreg
  refine ⟨FramedDeformation.GramSpanRigidity.rigAt_move hR1 e1 (fun γ i j => hxc _) (fun i j => hxc _), hsp,
    FramedDeformation.RegularElementAtPoint.regEl_at hOk.fd Z ξs ξ hL hDF hd0.le (lt_of_lt_of_le e2 hp1) (lt_of_lt_of_le e2 hp2) h hh t hP
      (fun i j hij => hdδ.trans (hsep i j hij)) hx, ?_, hso⟩
  intro γ hγ i j s' hs'
  rw [← FramedDeformation.SpanningAtNearbyPoint.lim_uniq (hL γ hγ i j) hs']
  exact hxc _

theorem ChangeOfWeight.deepOfHolds : ChangeOfWeight.T.DeepOf := ChangeOfWeight.deepOf_of ChangeOfWeight.rigUHolds

end
end
