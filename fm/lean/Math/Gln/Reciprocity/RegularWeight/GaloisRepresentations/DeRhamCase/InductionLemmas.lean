import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.SeparableCharacteristicPolynomial
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.PlaneCubicPointCounts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.WeightChangeLifting
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.DataBelowTower
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.UltrametricPerturbation
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.TensorProductIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedWeights
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.AttachedFormInertiaLemmas
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

variable {p : ℕ} [Fact p.Prime]

theorem attached_of_conjSelfDual_attached {n : ℕ} {K : Fld} [NumberField K] {ι : Ql p ≃+* ℂ} {e : ℤ} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    {π : Cusp K (Fin n)} (h : Aut K ι e μ r π) : IsAttachedToUnitaryCuspForm False K ι e μ r π :=
  ⟨h.conjSelfDual₂.1, fun h' => h'.elim, h.att, h.reg, h.inf⟩

omit [Fact p.Prime] in
theorem natCast_mem_smul_of_mem (g : G) {P : Ideal Zb} (h : (p : Zb) ∈ P) : (p : Zb) ∈ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p
  rw [this]
  exact h

theorem inertia_inf_gal_le_local (L : Fld) (Q : Ideal Zb) : Ine Q ⊓ Gal L ≤ loc L Q :=
  inf_le_inf_right _ (Ideal.inertia_le_stabilizer Q)

end DeRhamReciprocity.N.AttachedFormInertiaLemmas
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
namespace ReindexNodupLemmas
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.ProductAutomorphyPolarization

theorem nodupL : NodupL := by
  intro A B hB h
  unfold multisetSumset at h
  rw [Multiset.nodup_bind] at h
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hB
  obtain ⟨l, rfl, hl⟩ := h.2
  rw [Multiset.coe_nodup]
  refine hl.imp fun {x y} hxy hEq => ?_
  subst hEq
  exact Multiset.disjoint_left.1 hxy (Multiset.mem_map_of_mem _ hb) (Multiset.mem_map_of_mem _ hb)

theorem jointDensityOfSubfamily_holds₂ : JointDensityOfSubfamily := by
  intro p _ K T T' C A χ j hj hJ N hN f hf g hg s hs
  have key : ∀ (g : G) (s0 : T → Matrix (Fin 2) (Fin 2) (Ql p)) (s : T' → Matrix (Fin 2) (Fin 2) (Ql p)),
      (∀ t', s0 (j t') = s t') → MvPolynomial.eval (cz (fun t => A (j t)) χ g s) f =
        MvPolynomial.eval (cz A χ g s0) (MvPolynomial.rename (Sum.map (Prod.map j id) id) f) := by
    intro g s0 s h
    rw [MvPolynomial.eval_rename]
    have e1 : cz (fun t => A (j t)) χ g s = cz A χ g s0 ∘ Sum.map (Prod.map j id) id := by
      funext q
      rcases q with ⟨t, u, v⟩ | c <;> simp [cz, h]
    rw [e1]
  have hdet : ∀ t, (Function.extend j s 1 t).det = 1 := by
    intro t
    unfold Function.extend
    split_ifs with h
    · exact hs _
    · simp
  have := hJ N hN (MvPolynomial.rename (Sum.map (Prod.map j id) id) f)
    (fun g hg => by rw [← key g 1 1 fun _ => rfl]; exact hf g hg) g hg (Function.extend j s 1) hdet
  rw [← key g _ s fun t' => hj.extend_apply s 1 t'] at this
  exact this


theorem irr_re {F : Type} [Field F] {n : ℕ} (H : Subgroup G) (A B : G → Matrix (Fin n) (Fin n) F) (σ : Fin n ≃ Fin n)
    (hAB : ∀ g ∈ H, B g = (A g).submatrix σ σ)
    (hA : ∀ V : Submodule F (Fin n → F), (∀ h ∈ H, ∀ v ∈ V, A h *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    ∀ V : Submodule F (Fin n → F), (∀ h ∈ H, ∀ v ∈ V, B h *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤ := by
  intro V hV
  have hm : ∀ (M : Matrix (Fin n) (Fin n) F) (w : Fin n → F), M.submatrix σ σ *ᵥ (w ∘ σ) = (M *ᵥ w) ∘ σ := by
    intro M w
    funext i
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp σ (fun x => M (σ i) x * w x)
  let W : Submodule F (Fin n → F) := V.comap (LinearMap.funLeft F F σ)
  have hW : ∀ w, w ∈ W ↔ w ∘ σ ∈ V := fun w => Iff.rfl
  have hst : ∀ h ∈ H, ∀ w ∈ W, A h *ᵥ w ∈ W := by
    intro h hh w hw
    rw [hW] at hw ⊢
    rw [← hm, ← hAB h hh]
    exact hV h hh _ hw
  rcases hA W hst with h0 | h1
  · left
    rw [eq_bot_iff]
    intro v hv
    have h2 : v ∘ σ.symm ∈ W := by
      rw [hW]
      convert hv using 1
      funext i
      simp
    rw [h0, Submodule.mem_bot] at h2
    rw [Submodule.mem_bot]
    funext i
    have := congrFun h2 (σ i)
    simpa using this
  · right
    rw [eq_top_iff]
    intro v _
    have h2 : v ∘ σ.symm ∈ W := by rw [h1]; exact Submodule.mem_top
    rw [hW] at h2
    convert h2 using 1
    funext i
    simp

theorem gen_re {p n : ℕ} [Fact p.Prime] (r r' : Rep n (Ol p)) (σ : Fin n ≃ Fin n) (g : G)
    (h : (r' g).val = (r g).val.submatrix σ σ) : (gen r' g).val = (gen r g).val.submatrix σ σ := by
  have e : ∀ x : GL (Fin n) (Ol p), (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) x).val =
      x.val.map (algebraMap (Ol p) (Ql p)) := fun x => rfl
  simp only [gen, e, h]
  rfl

theorem reIdxB : ∀ (p n n' : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (r : Rep n (Ol p)) (r' : Rep n' (Ol p))
    (σ : Fin n' ≃ Fin n), IsRep (Gal K) r' → (∀ g ∈ Gal K, (r' g).val = (r g).val.submatrix σ σ) →
    (Irr (Gal K) (gen r) ↔ Irr (Gal K) (gen r')) ∧
    ∀ (ι : Ql p ≃+* ℂ) (e : ℤ) (μ : HodgeTateWeightFamily p) (π : Cusp K (Fin n)), IsAttachedToUnitaryCuspForm False K ι e μ r π →
      ∃ π' : Cusp K (Fin n'), IsAttachedToUnitaryCuspForm False K ι e μ r' π' ∧ ∀ P : Ideal Zb, Sph π P → Sph π' P := by
  intro p n n' _ K _ r r' σ hR' hrel
  have hn : n' = n := by simpa using Fintype.card_congr σ
  subst hn
  have hg : ∀ g ∈ Gal K, (gen r' g).val = (gen r g).val.submatrix σ σ := fun g hg => gen_re r r' σ g (hrel g hg)
  have hg' : ∀ g ∈ Gal K, (gen r g).val = (gen r' g).val.submatrix σ.symm σ.symm := by
    intro g hgK
    rw [hg g hgK]
    ext i j
    simp
  refine ⟨⟨fun hI => irr_re (Gal K) (fun g => (gen r g).val) (fun g => (gen r' g).val) σ hg hI,
    fun hI => irr_re (Gal K) (fun g => (gen r' g).val) (fun g => (gen r g).val) σ.symm hg' hI⟩, ?_⟩
  intro ι e μ π hA
  obtain ⟨-, B, hB⟩ := hA.att
  refine ⟨π, ⟨hA.uni, hA.conjSelfDual₂, ⟨hR', B, fun P hP hOff => ?_⟩, hA.reg, hA.inf⟩, fun P h => h⟩
  obtain ⟨hS, hU, hF⟩ := hB P hP hOff
  refine ⟨hS, fun g hgI => ?_, fun φ hφ => ?_⟩
  · apply Units.ext
    rw [hrel g hgI.2, hU g hgI]
    simp
  · have hφK : φ⁻¹ ∈ Gal K := inv_mem hφ.1
    rw [hg _ hφK, ← hF φ hφ]
    congr 1
    have : (gen r φ⁻¹).val.submatrix σ σ = Matrix.reindex σ.symm σ.symm (gen r φ⁻¹).val := by
      ext i j
      simp [Matrix.reindex_apply]
    rw [this, Matrix.charpoly_reindex]

end ReindexNodupLemmas
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
namespace BlockCountInduction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.ProductAutomorphyPolarization

def Q (s : ℕ) : Prop := ∀ (p D : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (Y : Fin s → Rep 2 (Ol p))
  (πY : Fin s → Cusp M (Fin 2)) (w : Fin s → ℤ) (a b : Fin s → (Qb →+* Ql p) → ℤ) (θ : G → (Ol p)ˣ) (χ : Cusp M (Fin 1))
  (wθ : ℤ) (aθ : (Qb →+* Ql p) → ℤ) (k : Fin s → ℕ) (eZ : Fin D ≃ ∀ t, Fin (k t + 1)) (Z : Rep D (Ol p)), Fd M →
  (∀ t, IsAttachedToUnitaryCuspForm False M ι (w t) (fun j => {a t j, b t j}) (Y t) (πY t)) → IsAttachedToUnitaryCuspForm False M ι wθ (fun j => {aθ j}) (c1 θ) χ →
  IsPrd (Gal M) θ Y k eZ Z → (∀ j, (symPowerProductWeights₂ aθ a b k j).Nodup) → IsJointlyZariskiDense M Y (fun _ : Unit => θ) →
  IsRep (Gal M) Z ∧ Irr (Gal M) (gen Z) ∧ ∃ Ψ : Cusp M (Fin D), IsAttachedToUnitaryCuspForm False M ι (wθ + ∑ t, k t * w t) (symPowerProductWeights₂ aθ a b k) Z Ψ ∧
    ∀ P : Ideal Zb, P.IsMaximal → Sph χ P → (∀ t, Sph (πY t) P) → Sph Ψ P

theorem q_zero (hZ0 : EmptyProductEqCharacter) (hSp : ProductSuccSplit) (hIJ : SymProductIrreducibility) (hTr : TrN) (hSA : SymmetricPowerBlockAlgebra) : Q 0 := by
  intro p D _ ι M _ Y πY w a b θ χ wθ aθ k eZ Z hM hY hθ hP hN hJ
  have hθR : IsRep (Gal M) (c1 θ) := hθ.att.1
  obtain ⟨hZR0, σ, hσ, hW⟩ := hZ0 p D M θ Y k eZ Z hP
  have hZR := hZR0 hθR
  have hI := (hIJ hSA p 0 D M θ Y k eZ Z (fun t => t.elim0) hθR hJ).1 hP hZR
  refine ⟨hZR, hI, ?_⟩
  obtain ⟨Ψ, hΨ, hS⟩ := (ReindexNodupLemmas.reIdxB p 1 D M (c1 θ) Z σ hZR hσ).2 ι wθ (fun j => {aθ j}) χ hθ
  refine ⟨Ψ, ?_, fun P _ hχ _ => hS P hχ⟩
  rw [hW aθ a b]
  simpa using hΨ

theorem symmetricPowerWeights_ne_zero (m : ℕ) (x y : ℤ) : symPowerWeights m x y ≠ 0 := by
  simp [symPowerWeights, Multiset.range_succ]

theorem q_succ (hZ0 : EmptyProductEqCharacter) (hSp : ProductSuccSplit) (hIJ : SymProductIrreducibility) (hTr : TrN) (hSA : SymmetricPowerBlockAlgebra) (s : ℕ) (ih : Q s) : Q (s + 1) := by
  intro p D _ ι M _ Y πY w a b θ χ wθ aθ k eZ Z hM hY hθ hP hN hJ
  have hθR : IsRep (Gal M) (c1 θ) := hθ.att.1
  have hYR : ∀ t, IsRep (Gal M) (Y t) := fun t => (hY t).att.1
  obtain ⟨hZR0, D', eZ', Z', S, σ, hP', hSy, hSR0, hσ, hW⟩ := hSp hSA p s D M θ Y k eZ Z hP
  have hZR := hZR0 hYR hθR
  have hSR := hSR0 hYR
  have hJ' : IsJointlyZariskiDense M (fun t : Fin s => Y t.castSucc) (fun _ : Unit => θ) :=
    ReindexNodupLemmas.jointDensityOfSubfamily_holds₂ p M (Fin (s + 1)) (Fin s) Unit Y _ Fin.castSucc (Fin.castSucc_injective s) hJ
  have hN2 : ∀ j, (multisetSumset (symPowerProductWeights₂ aθ (fun t => a t.castSucc) (fun t => b t.castSucc) (fun t => k t.castSucc) j)
      (symPowerWeights (k (Fin.last s)) (a (Fin.last s) j) (b (Fin.last s) j))).Nodup := fun j => by
    have := hN j
    rw [hW aθ a b] at this
    exact this
  have hN' : ∀ j, (symPowerProductWeights₂ aθ (fun t => a t.castSucc) (fun t => b t.castSucc) (fun t => k t.castSucc) j).Nodup :=
    fun j => ReindexNodupLemmas.nodupL _ _ (symmetricPowerWeights_ne_zero _ _ _) (hN2 j)
  obtain ⟨_, _, Ψ', hΨ', hS'⟩ := ih p D' ι M (fun t => Y t.castSucc) (fun t => πY t.castSucc) (fun t => w t.castSucc)
    (fun t => a t.castSucc) (fun t => b t.castSucc) θ χ wθ aθ (fun t => k t.castSucc) eZ' Z' hM (fun t => hY t.castSucc)
    hθ hP' hN' hJ'
  have hIJ := hIJ hSA p (s + 1) D M θ Y k eZ Z hYR hθR hJ
  have hIZ := hIJ.1 hP hZR
  have hIS := hIJ.2 (Fin.last s) _ S hSy hSR
  obtain ⟨ΨS, hΨS, hSS⟩ := (hTr p ι M hM).2.2.1 (k (Fin.last s)) (w (Fin.last s)) (a (Fin.last s)) (b (Fin.last s))
    (Y (Fin.last s)) S (πY (Fin.last s)) (hY _) hSy hSR hIS
  have hRe := ReindexNodupLemmas.reIdxB p (D' * (k (Fin.last s) + 1)) D M (tn Z' S) Z σ hZR hσ
  have hIT : Irr (Gal M) (gen (tn Z' S)) := hRe.1.2 hIZ
  have hD' : 0 < D' := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    exact (eZ'.symm fun _ => 0).elim0
  obtain ⟨ΨT, hΨT, hST⟩ := (hTr p ι M hM).2.1 D' (k (Fin.last s) + 1) _ _ _ _ Z' S Ψ' ΨS hD' (Nat.succ_pos _) hΨ' hΨS
    hN2 hIT
  obtain ⟨Ψ, hΨ, hSΨ⟩ := hRe.2 ι _ _ ΨT hΨT
  refine ⟨hZR, hIZ, Ψ, ?_, fun P hPm hχ hπ => hSΨ P (hST P hPm (hS' P hPm hχ fun t => hπ _) (hSS P hPm (hπ _)))⟩
  have he : wθ + ∑ t, (k t : ℤ) * w t = (wθ + ∑ t : Fin s, (k t.castSucc : ℤ) * w t.castSucc) +
      (k (Fin.last s) : ℤ) * w (Fin.last s) := by
    rw [Fin.sum_univ_castSucc]
    ring
  rw [he, hW aθ a b]
  exact hΨ

theorem q_all (hZ0 : EmptyProductEqCharacter) (hSp : ProductSuccSplit) (hIJ : SymProductIrreducibility) (hTr : TrN) (hSA : SymmetricPowerBlockAlgebra) : ∀ s, Q s
  | 0 => q_zero hZ0 hSp hIJ hTr hSA
  | s + 1 => q_succ hZ0 hSp hIJ hTr hSA s (q_all hZ0 hSp hIJ hTr hSA s)

end BlockCountInduction
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.F.BlockFamilyCore DeRhamReciprocity.F.ProductAutomorphyPolarization DeRhamReciprocity.N.AttachedFormInertiaLemmas

theorem nonpolarisedFillerCore_implication_of (hReg : CoReg) (hIrr : CoIrr) (hZ0 : EmptyProductEqCharacter) (hSp : ProductSuccSplit) (hIJ : SymProductIrreducibility) : CoreNOf := by
  intro h0 h1 hJ hC hSP hRM hSA hTr hGn hCP hPL
  intro p s D N _ ι L M _ _ I _ σ B₀ U Y πY a b θ χ aθ k eZ eB Z B hF hBl hSep hAθ hSχ hZ hInd hB hZr hodd hμ
  have hfL : FiniteDimensional ℚ L := inferInstance
  have hfM : FiniteDimensional ℚ M := inferInstance
  have hY : ∀ t, IsRep (Gal M) (Y t) := fun t => (hBl t).aut.att.1
  have hθ : IsRep (Gal M) (c1 θ) := hAθ.att.1
  have jzF := JointDensityFamily.isJointlyZariskiDense_conjugates h0 h1 hJ hC hfM σ Y θ hF.gal hF.cosetRepresentatives (fun t => ⟨hY t, (hBl t).big⟩) hθ hSep
  have jzY := JointDensityFamily.isJointlyZariskiDense_blocks h0 h1 hJ hC hfM σ Y θ hF.gal hF.cosetRepresentatives (fun t => ⟨hY t, (hBl t).big⟩) hθ hSep
  have hRg : RegularElementsDense L B :=
    hReg hSP hRM hSA p s D N L M I σ Y θ k eZ eB Z B hfL hfM hF.gal hF.cosetRepresentatives hZ hInd hB hZr hY hθ hodd jzF
  have hIr : IsIrreducibleOnCyclotomicTower L B :=
    hIrr hSA p s D N L M I σ Y θ k eZ eB Z B hfL hfM hF.gal hF.cosetRepresentatives hF.cyc hZ hInd hB hZr hY hθ hodd jzF
  obtain ⟨-, -, Ψz, hAz0, hSz⟩ := BlockCountInduction.q_all hZ0 hSp hIJ hTr hSA s p D ι M Y πY (fun _ => 1) (fun t _ => a t)
    (fun t _ => b t) θ χ 0 aθ k eZ Z hF.fdM (fun t => (hBl t).aut) (attached_of_conjSelfDual_attached hAθ) hZ
    (InducedWeightsAssembly.nodup_of_ind σ _ (JointDensityFamily.nonempty_index_of_rps hF.cosetRepresentatives) hμ) jzY
  have hAz : IsAttachedToUnitaryCuspForm False M ι (∑ t, k t) (symPowerProductWeights₂ aθ (fun t _ => a t) (fun t _ => b t) k) Z Ψz := by
    convert hAz0 using 2
    simp
  obtain ⟨Ψ, hAΨ, hSΨ⟩ := (hTr p ι L hF.fdL).2.2.2 N D M I σ eB _ _ Z B Ψz (GaloisTranslatesOfPrimes.pos_of_equiv eZ) hF.fdM
    hF.gal hF.cosetRepresentatives hInd hB hAz hμ (GaloisTranslatesOfPrimes.irreducible_of_irreducible_cyclotomicTower hIr)
  refine ⟨Ψ, hAΨ, ?_, hRg, hIr, ?_⟩
  · intro P hP hpP
    apply hSΨ P hP
    intro g _
    have hgP := GaloisTranslatesOfPrimes.smul_max g hP
    have hpg := natCast_mem_smul_of_mem g hpP
    exact ⟨le_trans (inertia_inf_gal_le_local L _) (hF.spl _ hgP (Or.inr hpg)).2,
      hSz _ hgP (hSχ _ hgP hpg) fun t => (hBl t).sph _ hgP hpg⟩
  · intro P hP hpP
    exact hGn p s D N ι L M I σ Y (fun _ => 1) θ 0 k eZ eB Z B P hF.fdL hF.fdM hF.gal hF.cosetRepresentatives hP hpP hZ hInd hB hZr
      hY hθ fun i => ⟨fun t => (hBl t).pure _ (GaloisTranslatesOfPrimes.smul_max _ hP) (GaloisTranslatesOfPrimes.prime_not_mem_smul_ideal _ hpP),
        (hCP p ι M 0 aθ θ hF.fdM).1 χ hAθ _ (GaloisTranslatesOfPrimes.smul_max _ hP) (GaloisTranslatesOfPrimes.prime_not_mem_smul_ideal _ hpP)⟩

end DeRhamReciprocity.N

end
end
section

noncomputable section
namespace DeRhamReciprocity.N.PairSideConditions
open PadicHodge DeRhamReciprocity.F DeRhamReciprocity.F.BlockSumRelation DeRhamReciprocity.F.HodgeTateRestriction DeRhamReciprocity.F.ClusterRelationAssembly
variable {p : ℕ} [Fact p.Prime]

theorem weights_left_right_lt (hL : T.HodgeTateDeRhamProperties p) (hC : ConjIntP p) (hS : SumLawP p) (hR : RelSumP p) (hPD : T.LocalPotDiagonalizable p)
    {n₁ n₂ : ℕ} (H : Subgroup (Γ p)) (ρ : LRep p (n₁ + n₂)) (ρ₁ : LRep p n₁) (ρ₂ : LRep p n₂)
    (M : Γ p → Multiset ℤ) (hH : IsOpen (H : Set (Γ p))) (hM : ∀ γ, HasHT H ρ γ (M γ))
    (hc : HasTwoWeightClusters H ρ ρ₁ ρ₂) :
    ∃ (χ : Fin (n₁ + n₂) → Γ p → (Qp p)ˣ) (a : Γ p → Fin (n₁ + n₂) → ℤ) (K : Subgroup (Γ p)),
      IsOpen (K : Set (Γ p)) ∧ Rel ρ (dgL χ) ∧ PhiModuleTheory.P.Chr K χ a ∧ (∀ γ, Finset.univ.val.map (a γ) = M γ) ∧
      ∃ γ₁ γ₂ : Γ p, ∀ x y : Fin (n₁ + n₂), (finSumFinEquiv.symm x).isLeft = true →
        (finSumFinEquiv.symm y).isLeft = false → a γ₁ x < a γ₁ y ∧ a γ₂ y < a γ₂ x := by
  obtain ⟨X, M₁, M₂, γ₁, γ₂, hn1, hn2, hX, c1, c2, i1, i2, ht, o1, o2⟩ := hc
  obtain ⟨χ₁, K₁, k1, l1, r1⟩ := hPD n₁ H ρ₁ c1 i1
  obtain ⟨χ₂, K₂, k2, l2, r2⟩ := hPD n₂ H ρ₂ c2 i2
  have s1 := (hR n₁ n₂ H ρ₁ (dgL χ₁) ρ₂ c2 i2 r1).1
  have s2 := (hR n₂ n₁ K₁ ρ₂ (dgL χ₂) (dgL χ₁) k1 l1 r2).2
  rw [bsum_dgL_eq_dgL_appC] at s2
  have cB := (hS n₁ n₂ H ρ₁ ρ₂).1 c1 c2
  have iB := (hS n₁ n₂ H ρ₁ ρ₂).2.1 i1 i2
  have eρ : ∀ g ∈ H, ρ g = X * localBlockSum ρ₁ ρ₂ g * X⁻¹ := fun g hg =>
    Units.ext (by rw [Units.val_mul, Units.val_mul, blockSum_val]; exact hX g hg)
  obtain ⟨U, oU, leU, iU⟩ := hC _ H (localBlockSum ρ₁ ρ₂) X cB.1 iB
  have cU := (crys_hasHT_iff_of_conj_restrict hL cB oU leU fun g hg => eρ g (leU hg)).1
  have step : Rel ρ (localBlockSum ρ₁ ρ₂) := Relation.ReflTransGen.single (Or.inl ⟨U, X⁻¹, cU,
    fun g hg => by rw [eρ g (leU hg)]; exact iU g hg, fun g hg => iB g (leU hg),
    fun g hg => by rw [eρ g (leU hg)]; group⟩)
  have rel : Rel ρ (dgL (appendCharacters χ₁ χ₂)) := step.trans (s1.trans s2)
  have cρ := crys_hasHT_iff_of_conj_restrict hL cB hH le_rfl eρ
  obtain ⟨K, cK, wK⟩ := htRel hL _ _ _ M rel ⟨H, cρ.1, hM⟩
  obtain ⟨a, ha, hma⟩ := weightsOfCrystallineCharacterSum_of hL _ K _ M cK wK
  obtain ⟨K₁', cK1, wK1⟩ := htRel hL _ _ _ M₁ r1 ⟨H, c1, fun γ => (ht γ).1⟩
  obtain ⟨a₁, ha₁, hm1⟩ := weightsOfCrystallineCharacterSum_of hL _ _ _ _ cK1 wK1
  obtain ⟨K₂', cK2, wK2⟩ := htRel hL _ _ _ M₂ r2 ⟨H, c2, fun γ => (ht γ).2⟩
  obtain ⟨a₂, ha₂, hm2⟩ := weightsOfCrystallineCharacterSum_of hL _ _ _ _ cK2 wK2
  have e1 : ∀ γ j, a γ (finSumFinEquiv (Sum.inl j)) = a₁ γ j := fun γ j =>
    chr_eq hL ha ha₁ (by simp [appendCharacters]) γ
  have e2 : ∀ γ j, a γ (finSumFinEquiv (Sum.inr j)) = a₂ γ j := fun γ j =>
    chr_eq hL ha ha₂ (by simp [appendCharacters]) γ
  have m1 : ∀ γ j, a₁ γ j ∈ M₁ γ := fun γ j => hm1 γ ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  have m2 : ∀ γ j, a₂ γ j ∈ M₂ γ := fun γ j => hm2 γ ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  refine ⟨appendCharacters χ₁ χ₂, a, K, cK.1.1, rel, ha, hma, γ₁, γ₂, ?_⟩
  intro i j hi hj
  obtain ⟨i', rfl⟩ : ∃ i', i = finSumFinEquiv (Sum.inl i') := by
    rcases h : finSumFinEquiv.symm i with i' | i'
    · exact ⟨i', by rw [← h]; simp⟩
    · simp [h] at hi
  obtain ⟨j', rfl⟩ : ∃ j', j = finSumFinEquiv (Sum.inr j') := by
    rcases h : finSumFinEquiv.symm j with j' | j'
    · simp [h] at hj
    · exact ⟨j', by rw [← h]; simp⟩
  rw [e1, e1, e2, e2]
  exact ⟨o1 _ (m1 _ _) _ (m2 _ _), o2 _ (m1 _ _) _ (m2 _ _)⟩

theorem weights_left_right_lt_cast (hL : T.HodgeTateDeRhamProperties p) (hC : ConjIntP p) (hS : SumLawP p) (hR : RelSumP p) (hPD : T.LocalPotDiagonalizable p)
    {N n₁ n₂ : ℕ} (h : N = n₁ + n₂) (H : Subgroup (Γ p)) (ρ : LRep p N) (ρ₁ : LRep p n₁) (ρ₂ : LRep p n₂)
    (M : Γ p → Multiset ℤ) (hH : IsOpen (H : Set (Γ p))) (hM : ∀ γ, HasHT H ρ γ (M γ))
    (hc : HasTwoWeightClusters H (h ▸ ρ) ρ₁ ρ₂) :
    ∃ (χ : Fin N → Γ p → (Qp p)ˣ) (a : Γ p → Fin N → ℤ) (K : Subgroup (Γ p)),
      IsOpen (K : Set (Γ p)) ∧ Rel ρ (dgL χ) ∧ PhiModuleTheory.P.Chr K χ a ∧ (∀ γ, Finset.univ.val.map (a γ) = M γ) ∧
      ∃ γ₁ γ₂ : Γ p, ∀ x y : Fin N, (finSumFinEquiv.symm (Fin.cast h x)).isLeft = true →
        (finSumFinEquiv.symm (Fin.cast h y)).isLeft = false → a γ₁ x < a γ₁ y ∧ a γ₂ y < a γ₂ x := by
  subst h
  exact weights_left_right_lt hL hC hS hR hPD H ρ ρ₁ ρ₂ M hH hM hc

end DeRhamReciprocity.N.PairSideConditions
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
variable {p n : ℕ} [Fact p.Prime]

def kw (s : ℕ) : Fin s → ℕ := fun t => t.val + 1
def kb (n s : ℕ) : Fin (s + 1) → ℕ := Fin.cons (n - 1) (kw s)
structure LabelledPlaces₂ {c s : ℕ} (r : Rep n (Ol p)) (L M : Fld) (σ : Fin c → G) (B₀ : Finset ℕ)
    (Ub : Fin (s + 1) → Set (Ideal Zb)) (Uw : Fin s → Set (Ideal Zb)) : Prop where
  plE : IsInvariantPlaceSetAwayFromP p M (Ub 0)
  dvb : ∀ t : Fin s, IsSplitPlaceSetAwayFromEll p M (Ub t.succ)
  secondPlacesCondition : ∀ t, IsSplitPlaceSetAwayFromEll p M (Uw t)
  ovb : ∀ t, ∀ P ∈ Ub t, ¬ Off B₀ P
  placesOverCondition : ∀ t, ∀ P ∈ Uw t, ¬ Off B₀ P
  sepE : ∀ i i', i ≠ i' → ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ (σ i)⁻¹ • P ∈ Ub 0 ∧ (σ i')⁻¹ • P ∉ Ub 0
  tc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ x, HasJordanCharacter L P r x →
    ∑ i, multisetSumset x (wz Uw (kw s) ((σ i)⁻¹ • P)) = ∑ i, wz Ub (kb n s) ((σ i)⁻¹ • P)
def NonpolarisedFieldsAndLabels : Prop := Comb → CyclicTotallyRealExtension₂ → JTa → AvoidFieldsAndWitnesses → PolarisedDeformation.K.Fl → ∀ (p n : ℕ) [Fact p.Prime] (K Y : Fld) (r : Rep n (Ol p)), 1 < n → Fd K →
  ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r →
  ∃ (c s : ℕ) (L M : Fld) (σ : Fin c → G) (B₀ : Finset ℕ) (Ub : Fin (s + 1) → Set (Ideal Zb)) (Uw : Fin s → Set (Ideal Zb)),
    1 < c ∧ 0 < s ∧ Ext K L Y ∧ Ext K M Y ∧ SplitFieldPair p L M σ B₀ ∧ LabelledPlaces₂ r L M σ B₀ Ub Uw
def FldUp : Prop := FrattiniAvoidFieldKeepsJointImage → AvoidFieldsAndWitnesses → JTa → ∀ (p n c s : ℕ) [Fact p.Prime] (K Y L M : Fld) (r : Rep n (Ol p)) (σ : Fin c → G)
  (B₀ : Finset ℕ) (Ub : Fin (s + 1) → Set (Ideal Zb)) (Uw : Fin s → Set (Ideal Zb)), IsRep (Gal K) r → Ext K L Y → Ext K M Y →
  SplitFieldPair p L M σ B₀ → LabelledPlaces₂ r L M σ B₀ Ub Uw → FiniteDimensional ℚ Y →
  ∃ Z : Fld, IsAvoidField L Z ∧ Y ≤ Z ∧ M ≤ Z ∧ ∀ Y' L' : Fld, Z ≤ Y' → Ext L L' Y' →
  ∃ σ' : Fin c → G, (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧ Ext K L' Y ∧ Ext K (M ⊔ L') Y ∧ SplitFieldPair p L' (M ⊔ L') σ' B₀ ∧
    LabelledPlaces₂ r L' (M ⊔ L') σ' B₀ Ub Uw
structure CrystallineFrameParameters (p : ℕ) [Fact p.Prime] where
  c : ℕ
  s : ℕ
  B₀ : Finset ℕ
  Ub : Fin (s + 1) → Set (Ideal Zb)
  Uw : Fin s → Set (Ideal Zb)
  ab : Fin (s + 1) → ℤ
  bb : Fin (s + 1) → ℤ
  Yb : Fin (s + 1) → Rep 2 (Ol p)
  b : (Qb →+* Ql p) → ℤ
  t : ℕ
  φ : ℕ → G → (Ol p)ˣ
structure Frame (ι : Ql p ≃+* ℂ) (K Y : Fld) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p) (L M : Fld) [NumberField M]
    (σ : Fin D.c → G) : Prop where
  c1 : 1 < D.c
  s0 : 0 < D.s
  extL : Ext K L Y
  extM : Ext K M Y
  splitFieldPair₃ : SplitFieldPair p L M σ D.B₀
  lab : LabelledPlaces₂ r L M σ D.B₀ D.Ub D.Uw
  blk : ∀ t, D.ab t ≠ D.bb t ∧ ∃ π, IsRankTwoBlock ι M (D.Ub t) (D.ab t) (D.bb t) (D.Yb t) π
  sep : ∀ i i' t t', (i, t) ≠ (i', t') → Sep M (cjR (σ i) (D.Yb t)) (cjR (σ i') (D.Yb t'))
  chf : CrystallineCharacterFamily ι M D.b D.t D.φ
  sgn : Sgn σ D.b
  nod : ∀ j : Qb →+* Ql p, (symPowerProductWeights₂ (fun _ => 0) (fun t _ => D.ab t) (fun t _ => D.bb t) (kb n D.s) j).Nodup
  isPureBlocks : ∀ t, IsPureOverPOpen ι 1 (D.Yb t)
structure In : Prop where
  sharedTransfer : SharedTransferHypotheses
  gal : W0.GaloisRepOfForms False
  unten : W0.Untensoring
  unind : W0.UninducingProperty
  seed : InitialAutomorphicRepExists True
  twistDatum₃ : TwX
  symmetricPowerProperties₂ : SymX
  repC : ProductAndInducedRepsExist
  jordanTypeFirst : JTa
  conjugation_law : CjL
  spanD : SpanningFromDensity
  sepCj : ∀ (p : ℕ) [Fact p.Prime] (L M L' : Fld) (s s' m m' : G) (A A' : Rep 2 (Ol p)),
    GalOver L M → s ∈ Gal L → s' ∈ Gal L → m ∈ Gal M → m' ∈ Gal M → IsRep (Gal M) A → IsRep (Gal M) A' →
    FiniteDimensional ℚ L' → Sep M (cjR s A) (cjR s' A') → Sep (M ⊔ L') (cjR (s * m) A) (cjR (s' * m') A')
  jordanTypeHypothesis : JTt
  lefschetzClebschGordan : UnipotentClebschGordan
  transferHypothesis : TrN
  ell : ExistsEllipticBlockOverCMField
  crystallineExactWeights₂ : CrystallineExactWeights fun n => n = 2
  sphericalLocalCompatibility₃ : SphericalLocalCompatibility₂
  blkL : RankTwoBlockInclusionAndAscent
  ystep : YStepD
  symA : SymmetricPowerBlockAlgebra
  sepL : SeparationAndDensity
  chr0 : AlgebraicCharactersSplitOverP
  chp : AlgebraicCharacterPure
  fl : PolarisedDeformation.K.Fl
  chrN : ChrN
  indL : InducedRepresentationProperties₂
  weightsSymmetricTwistProductHyp : WeightsSymmetricTwistProduct
  localPotDiagonalizable₂ : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.LocalPotDiagonalizable p
  noBreakOppositeClusters₂ : NoBreakOppositeClusters
  core : NonpolarisedFillerCore
  pta : PairWithSeed₂
  liftY : LiftingChangeOfWeightPure
  ssl : LatticesWithEqualReductions False
  comb : Comb
  cycF : CyclicTotallyRealExtension₂
  preN : NonpolarisedFieldsAndLabels
  fldUp : FldUp
  secondBlockPure : InducedBlockPureOverP
  ellP : ExistsEllipticBlockPureOverP
  blkP : PolarisedBlockPureOverP
def FrUp : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p) (L M : Fld)
  [NumberField M] (σ : Fin D.c → G), IsRep (Gal K) r → FiniteDimensional ℚ Y → Frame ι K Y r D L M σ →
  ∃ Z : Fld, IsAvoidField L Z ∧ Y ≤ Z ∧ M ≤ Z ∧ ∀ (Y' L' : Fld) [NumberField (M ⊔ L' : Fld)],
  Z ≤ Y' → Ext L L' Y' → ∃ σ' : Fin D.c → G, (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧ Frame ι K Y r D L' (M ⊔ L') σ'
def FrEx : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (r : Rep n (Ol p)), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y →
  IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → ∃ (D : CrystallineFrameParameters p) (L M : Fld) (_ : NumberField M) (σ : Fin D.c → G), Frame ι K Y r D L M σ
def FrOf : Prop := In → FrUp ∧ FrEx
structure PolarisedFactorWithMonodromy {d : ℕ} (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (X : Rep d (Ol p)) (u : ℤ) (ν : HodgeTateWeightFamily p)
    (x : Ideal Zb → Multiset ℤ) (κ : ℤ) {J : Type} {e : J → ℕ} (τ : ∀ l, Rep (e l) (Ol p)) : Prop where
  aut : ∃ α : Cusp M (Fin d), Aut M ι u ν X α ∧ IsSphericalOverP p α
  pcr : IsPotCrystallineWithWeights M ν X
  str : IsStronglyCyclotomicIrreducible M X
  gap : Gap κ ν
  jw : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → HasJordanCharacter M Q X (x Q)
  free : ∀ l, TensorPreservesIrreducible M X (τ l)
def CrystallineAuxiliaryInduction : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p) (L M : Fld)
  [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)),
  IsRep (Gal K) r → FiniteDimensional ℚ Y → Frame ι K Y r D L M σ → IsAvoidField L Y' →
  (∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l)) →
  ∃ (L' : Fld) (_ : NumberField (M ⊔ L' : Fld)) (σ' : Fin D.c → G) (d : ℕ) (X : Rep d (Ol p)) (u : ℤ) (ν : HodgeTateWeightFamily p),
    Ext L L' Y' ∧ (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧ Frame ι K Y r D L' (M ⊔ L') σ' ∧ d = ∏ t, (kw D.s t + 1) ∧
    PolarisedFactorWithMonodromy ι (M ⊔ L') X u ν (wz D.Uw (kw D.s)) κ τ
def XLoopOf : Prop := In → FrUp → CrystallineAuxiliaryInduction
def ConjugateWeightSumEq (ι : Ql p ≃+* ℂ) (n : ℕ) (μ : HodgeTateWeightFamily p) (w : ℤ) : Prop := ∀ j j' : Qb →+* Ql p, (∀ x, ι (j' x) = star (ι (j x))) →
  (n : ℤ) * w = (μ j).sum + (μ j').sum
structure IsAutomorphicFiller {a : ℕ} (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) (M : Fld) [NumberField M] {I : Type} [Fintype I]
    (σ : I → G) (A : Rep a (Ol p)) (u w : ℤ) (ν : HodgeTateWeightFamily p) : Prop where
  pos : 0 < a
  aut : ∃ α : Cusp M (Fin a), Aut M ι u ν A α ∧ IsSphericalOverP p α
  str : IsStronglyCyclotomicIrreducible M A
  fr : TensorPreservesIrreducible M A r
  sw : ConjugateWeightSumEq ι n μ w
  beta : ∃ β : W0.C M, RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {β} (w + u) (gen (tn r A)) ∧ RegularReciprocity.World.Alg (W := W0) {β} (w + u) ∧
    RegularReciprocity.World.Reg (W := W0) {β} ∧ (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → W0.sph β P) ∧
    ∀ j : Qb →+* Ql p, ∑ i, W0.inf β ((ι.toRingHom.comp j).comp (σ i : Qb →+* Qb)) =
      (∑ i, multisetSumset (μ j) (ν (j.comp (σ i : Qb →+* Qb)))).map fun m : ℤ => ((w + u : ℤ) : ℂ) / 2 - m
structure IrreducibleRepHypotheses (K Y : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) : Prop where
  one : 1 < n
  fd : Fd K
  fin : FiniteDimensional ℚ Y
  rep : IsRep (Gal K) r
  unr : AutomorphyLifting.UnrAe K r
  pcr : IsPotCrystallineWithWeights K μ r
  reg : DworkFamily.IsRegularHodgeTate n μ
  irr : ∀ N : Fld, K ≤ N → FiniteDimensional ℚ N → LinearlyDisjointFromGalois K N Y → IsIrreducibleOnCyclotomicTower N r
def One : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p)
  (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)),
  IrreducibleRepHypotheses K Y μ r → Frame ι K Y r D L M σ → IsAvoidField L Y' → (∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l)) →
  ∃ (L' : Fld) (_ : NumberField (M ⊔ L' : Fld)) (σ' : Fin D.c → G) (a : ℕ) (A : Rep a (Ol p)) (u w : ℤ) (ν : HodgeTateWeightFamily p),
    Ext L L' Y' ∧ (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧ Frame ι K Y r D L' (M ⊔ L') σ' ∧ IsAutomorphicFiller ι r μ (M ⊔ L') σ' A u w ν ∧
    Gap κ ν ∧ ∀ l, TensorPreservesIrreducible (M ⊔ L') A (τ l)
def OneOf : Prop := In → FrUp → CrystallineAuxiliaryInduction → One
def PotCrystallinePotentialAutomorphy : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K →
  IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsPotCrystallineWithWeights K μ r → DworkFamily.IsRegularHodgeTate n μ → IsIrreducibleOnCyclotomicTower K r →
  ∃ (L : Fld) (e : ℤ) (s : W0.C L), Ext K L Y ∧ AutW potCrystallineLocalTheory False L ι e μ r s
def PotentialAutomorphyOf : Prop := In → FrUp → FrEx → One → PotCrystallinePotentialAutomorphy
def PotCrystallineAutomorphyImplication : Prop := SharedTransferHypotheses → FdUp → PotCrystallinePotentialAutomorphy → W0.PotentialAutomorphyAll .pcr
theorem potentialAutomorphy_potCrystalline_of₂ (i : In) (f : FdUp) (h1 : FrOf) (h2 : XLoopOf) (h3 : OneOf) (h4 : PotentialAutomorphyOf) (h5 : PotCrystallineAutomorphyImplication) : W0.PotentialAutomorphyAll .pcr :=
  h5 i.sharedTransfer f (h4 i (h1 i).1 (h1 i).2 (h3 i (h1 i).1 (h2 i (h1 i).1)))
end DeRhamReciprocity.N
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.GaloisChainAscent
open PolarisedDeformation

theorem le_of_gal {A B : Fld} (h : Gal B ≤ Gal A) : A ≤ B :=
  fun z hz => mem_of_fixed fun _ hg => mem_Gal.1 (h hg) z hz

theorem chain_le {K L : Fld} (h : DeRhamReciprocity.Chain K L) : K ≤ L := by
  unfold DeRhamReciprocity.Chain at h
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => exact ih.trans h2.1

theorem le_of_tower₇ {K L : Fld} (h : FieldTower₃ K L) : K ≤ L := by
  unfold FieldTower₃ at h
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => obtain ⟨d, hd⟩ := h2; exact ih.trans (hu.step_le hd)

theorem hom_one {H : Subgroup G} {M : Type} [Group M] {ξ : G → M} (h : IsHom H ξ) : ξ 1 = 1 := by
  have e := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at e
  exact (mul_eq_left.1 e.symm)

theorem hom_pow {H : Subgroup G} {M : Type} [Group M] {ξ : G → M} (h : IsHom H ξ) {s : G} (hs : s ∈ H) :
    ∀ k : ℕ, ξ (s ^ k) = ξ s ^ k
  | 0 => by simp [hom_one h]
  | k + 1 => by rw [pow_succ, h _ (pow_mem hs k) _ hs, hom_pow h hs k, pow_succ]

theorem step_up {d : ℕ} {L K K' L' : Fld} (hL : Fd L) (hL' : Fd L') (h1 : L ≤ K) (h2 : L ≤ L')
    (hs : Step d K K') : FieldTower₃ (K ⊔ L') (K' ⊔ L') := by
  obtain ⟨fK, fK', dp, le, ⟨ξ, hξ, ker, -⟩, ram⟩ := hs
  have fK2 : Fd (K ⊔ L') := hf.fd_sup hL fK hL' h1 h2
  have fK2' : Fd (K' ⊔ L') := hf.fd_sup hL fK' hL' (h1.trans le) h2
  by_cases hall : ∀ g ∈ Gal (K ⊔ L'), ξ g = 1
  · have e : K' ⊔ L' = K ⊔ L' := by
      apply le_antisymm
      · apply le_of_gal
        intro g hg
        have hg' := mem_Gal_sup.1 hg
        exact mem_Gal_sup.2 ⟨(ker g hg'.1).1 (hall g hg), hg'.2⟩
      · exact sup_le_sup_right le _
    rw [e]
    exact Relation.ReflTransGen.refl
  · push_neg at hall
    obtain ⟨g, hg, hg1⟩ := hall
    haveI : Fact d.Prime := ⟨dp⟩
    have ha : Multiplicative.toAdd (ξ g) ≠ 0 := fun e => hg1 (toAdd_eq_zero.1 e)
    have hgK : g ∈ Gal K := (mem_Gal_sup.1 hg).1
    have hk : ξ (g ^ (Multiplicative.toAdd (ξ g))⁻¹.val) = Multiplicative.ofAdd 1 := by
      rw [hom_pow hξ hgK]
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
    refine Relation.ReflTransGen.single ⟨d, fK2, fK2', dp, sup_le_sup_right le _,
      ⟨ξ, hξ.mono (Gal_anti le_sup_left), fun x hx => ?_, _, pow_mem hg _, hk⟩, fun P hP => ?_⟩
    · have hx' := mem_Gal_sup.1 hx
      constructor
      · intro e; exact mem_Gal_sup.2 ⟨(ker x hx'.1).1 e, hx'.2⟩
      · intro e; exact (ker x hx'.1).2 (mem_Gal_sup.1 e).1
    · rcases ram P hP with hsp | hi
      · exact Or.inl (hu.spl_mono fK fK2 le_sup_left hsp)
      · refine Or.inr fun x hx => ?_
        obtain ⟨a, b⟩ := Subgroup.mem_inf.1 hx
        have b' := mem_Gal_sup.1 b
        exact mem_Gal_sup.2 ⟨hi (Subgroup.mem_inf.2 ⟨a, b'.1⟩), b'.2⟩

theorem tower_sup_of_le {L M L' : Fld} (hL : Fd L) (hL' : Fd L') (h2 : L ≤ L') (h : FieldTower₃ L M) :
    FieldTower₃ L' (M ⊔ L') := by
  have h' := h
  unfold FieldTower₃ at h'
  induction h' with
  | refl => rw [sup_eq_right.2 h2]; exact Relation.ReflTransGen.refl
  | tail h1 hs ih =>
    obtain ⟨d, hd⟩ := hs
    exact Relation.ReflTransGen.trans (ih h1) (step_up hL hL' (le_of_tower₇ h1) h2 hd)

end DeRhamReciprocity.N.GaloisChainAscent
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.CosetRepresentativeAscent
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N

theorem fd_fin {K : Fld} (h : Fd K) : FiniteDimensional ℚ K := h.1.fd

theorem plusField_le (K : Fld) : kp K ≤ K := inf_le_left

theorem smul_eq (a b : G) (P : Ideal Zb) : b⁻¹ • P = (a⁻¹ * b)⁻¹ • (a⁻¹ • P) := by
  rw [smul_smul]; congr 1; group

theorem ext_L {K L L' Y Y' : Fld} (h : Ext K L Y) (h' : Ext L L' Y') (hY : Y ≤ Y') : Ext K L' Y :=
  ⟨h'.fd, Relation.ReflTransGen.trans h.chain h'.chain, PolarisedDeformation.hf.disj_trans h.disj (PolarisedDeformation.hf.disj_mono h'.disj hY)⟩

theorem galOver_L {L M L' : Fld} (g0 : GalOver L M) (hLL : L ≤ L') : GalOver L' (M ⊔ L') :=
  ⟨le_sup_right, fun g hg h hh => by
    have h2 := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨g0.2 g (Gal_anti hLL hg) h h2.1, mul_mem (mul_mem hg h2.2) (inv_mem hg)⟩⟩

theorem conj_mem_gal_of_mem_gal_realSubfield {L : Fld} (hL : Fd L) {g h : G} (hg : g ∈ Gal (kp L)) (hh : h ∈ Gal L) : g * h * g⁻¹ ∈ Gal L := by
  by_cases gL : g ∈ Gal L
  · exact mul_mem (mul_mem gL hh) (inv_mem gL)
  · have a : g * h ∉ Gal L := fun e => gL (by simpa using mul_mem e (inv_mem hh))
    have b : g⁻¹ ∉ Gal L := fun e => gL (by simpa using inv_mem e)
    exact hL.1.two (g * h) (mul_mem hg (Gal_anti (plusField_le L) hh)) g⁻¹ (inv_mem hg) a b

theorem galOver_realSubfield_sup_of_le {L M L' : Fld} (g0 : GalOver (kp L) M) (hL' : Fd L') (hLL : L ≤ L') :
    GalOver (kp L') (M ⊔ L') :=
  ⟨(plusField_le L').trans le_sup_right, fun g hg h hh => by
    have h2 := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨g0.2 g (Gal_anti (PolarisedDeformation.hu.totally_real_subfield_mono hLL) hg) h h2.1, conj_mem_gal_of_mem_gal_realSubfield hL' hg h2.2⟩⟩

theorem ext_M {K L M L' Y Y' : Fld} (hKM : Ext K M Y) (hKL' : Ext K L' Y) (hLL : Ext L L' Y') (fL : Fd L)
    (fM : Fd M) (LM : L ≤ M) (LL : L ≤ L') (MY : M ≤ Y') (YY : Y ≤ Y') (gal : GalOver L' (M ⊔ L')) :
    Ext K (M ⊔ L') Y := by
  refine ⟨PolarisedDeformation.hf.fd_sup fL fM hLL.fd LM LL, Relation.ReflTransGen.tail hKL'.chain gal, fun g hg => ?_⟩
  obtain ⟨h, hh, e⟩ := hKM.disj g hg
  obtain ⟨h', hh', e'⟩ := hLL.disj h (Gal_anti LM hh)
  have hM : h' ∈ Gal M := by simpa using mul_mem hh (inv_mem (Gal_anti MY e'))
  exact ⟨h', mem_Gal_sup.2 ⟨hM, hh'⟩, by simpa [mul_assoc] using mul_mem (Gal_anti YY e') e⟩

theorem placeSetCondition_sup {p : ℕ} {M L' : Fld} {U : Set (Ideal Zb)} (fM : Fd M) (fML : Fd (M ⊔ L')) (d : IsSplitPlaceSetAwayFromEll p M U) :
    IsSplitPlaceSetAwayFromEll p (M ⊔ L') U :=
  ⟨d.max, fun P hP => PolarisedDeformation.hu.spl_mono fM fML le_sup_left (d.spl P hP), d.ne, d.fin,
    fun P hP g hg => d.inv P hP g (Gal_anti (PolarisedDeformation.hu.totally_real_subfield_mono le_sup_left) hg)⟩

theorem placeWeight_inv_smul {s : ℕ} (U : Fin s → Set (Ideal Zb)) (k : Fin s → ℕ) (Q : Ideal Zb) (m : G)
    (hU : ∀ t, ∀ P ∈ U t, m • P ∈ U t ∧ m⁻¹ • P ∈ U t) : wz U k (m⁻¹ • Q) = wz U k Q := by
  simp only [wz, symPowerCharacterAtPlace]
  congr 2
  funext t
  have e : m⁻¹ • Q ∈ U t ↔ Q ∈ U t :=
    ⟨fun h => by simpa using (hU t _ h).1, fun h => (hU t _ h).2⟩
  simp only [e]

theorem exists_rps_sup_of_disj {L M L₀ Z : Fld} {I : Type} {σ : I → G} (hσ : IsCosetRepresentativeSystem L M σ) (hL : L ≤ L₀) (hMZ : M ≤ Z)
    (hD : LinearlyDisjointFromGalois L L₀ Z) : ∃ σ' : I → G, IsCosetRepresentativeSystem L₀ (M ⊔ L₀) σ' ∧ ∀ i, (σ i)⁻¹ * σ' i ∈ Gal M := by
  choose τ hτ hτZ using fun i => hD (σ i) (hσ.1 i)
  have hc : ∀ i, (τ i)⁻¹ * σ i ∈ Gal M := fun i => Gal_anti hMZ (hτZ i)
  refine ⟨τ, ⟨hτ, fun g hg => ?_⟩, fun i => ?_⟩
  · have key : ∀ j, (τ j)⁻¹ * g ∈ Gal (M ⊔ L₀) ↔ (σ j)⁻¹ * g ∈ Gal M := by
      intro j
      have e1 : (σ j)⁻¹ * g = ((τ j)⁻¹ * σ j)⁻¹ * ((τ j)⁻¹ * g) := by group
      have e2 : (τ j)⁻¹ * g = ((τ j)⁻¹ * σ j) * ((σ j)⁻¹ * g) := by group
      rw [mem_Gal_sup]
      constructor
      · rintro ⟨h1, -⟩
        rw [e1]
        exact mul_mem (inv_mem (hc j)) h1
      · intro h1
        refine ⟨?_, mul_mem (inv_mem (hτ j)) hg⟩
        rw [e2]
        exact mul_mem (hc j) h1
    obtain ⟨i, hi, huniq⟩ := hσ.2 g (Gal_anti hL hg)
    exact ⟨i, (key i).2 hi, fun j hj => huniq j ((key j).1 hj)⟩
  · have h := inv_mem (hc i)
    rwa [mul_inv_rev, inv_inv] at h

end DeRhamReciprocity.N.CosetRepresentativeAscent
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.FieldConditionAscent
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.N.CosetRepresentativeAscent

theorem fldUp_main : FldUp := by
  intro hF _hK hJ p n c s _ K Y L M r σ B₀ Ub Uw hr hKL hKM fl lab fY
  have fL := fl.fdL
  have fM := fl.fdM
  have LM : L ≤ M := GaloisChainAscent.le_of_tower₇ fl.twr
  have := fd_fin fM
  have := fY
  have fN : FiniteDimensional ℚ (M ⊔ Y : Fld) := inferInstance
  obtain ⟨Z, avZ, hNZ, hZ⟩ := hF p L Empty (fun _ => 0) (fun i => i.elim) (M ⊔ Y) fL (fun i => i.elim) fN
  refine ⟨Z, avZ, le_sup_right.trans hNZ, le_sup_left.trans hNZ, fun Y' L' hZY hLL => ?_⟩
  have LL : L ≤ L' := GaloisChainAscent.chain_le hLL.chain
  have fL' := hLL.fd
  have YY : Y ≤ Y' := (le_sup_right.trans hNZ).trans hZY
  have MY : M ≤ Y' := (le_sup_left.trans hNZ).trans hZY
  obtain ⟨σ', rps', hσ⟩ := exists_rps_sup_of_disj fl.cosetRepresentatives LL MY hLL.disj
  have gal := galOver_L fl.gal LL
  have hKL' := ext_L hKL hLL YY
  have fML : Fd (M ⊔ L') := PolarisedDeformation.hf.fd_sup fL fM fL' LM LL
  refine ⟨σ', hσ, hKL', ext_M hKM hKL' hLL fL fM LM LL MY YY gal, ?_, ?_⟩
  · refine ⟨fL', fML, fun z hz => LL (fl.mu z hz), GaloisChainAscent.tower_sup_of_le fL fL' LL fl.twr, gal,
      galOver_realSubfield_sup_of_le fl.gal' fL' LL, rps', ?_, fl.np, ?_⟩
    · intro g hg
      obtain ⟨h0, ⟨h0L, h0e⟩, hm⟩ := fl.cyc g (Gal_anti LL hg)
      obtain ⟨h, hh, he, hN, -⟩ := hZ L' LL (fd_fin fL') (PolarisedDeformation.hf.disj_mono hLL.disj hZY) h0 h0L
      refine ⟨h, ⟨hh, he.trans h0e⟩, mem_Gal_sup.2 ⟨?_, mul_mem (inv_mem hh) hg⟩⟩
      simpa [mul_assoc] using mul_mem (Gal_anti le_sup_left hN) hm
    · intro P hP h
      obtain ⟨a, b⟩ := fl.spl P hP h
      exact ⟨PolarisedDeformation.hu.spl_mono fL fL' LL a,
        fun x hx => mem_Gal_sup.2 ⟨b (PolarisedDeformation.hu.loc_anti LL P hx), (Subgroup.mem_inf.1 hx).2⟩⟩
  · have gMkp : Gal M ≤ Gal (kp M) := Gal_anti (plusField_le M)
    have hUw : ∀ m ∈ Gal M, ∀ t, ∀ P ∈ Uw t, m • P ∈ Uw t ∧ m⁻¹ • P ∈ Uw t := fun m hm t P hP =>
      ⟨(lab.secondPlacesCondition t).inv P hP m (gMkp hm), (lab.secondPlacesCondition t).inv P hP m⁻¹ (gMkp (inv_mem hm))⟩
    have hUb : ∀ m ∈ Gal M, ∀ t, ∀ P ∈ Ub t, m • P ∈ Ub t ∧ m⁻¹ • P ∈ Ub t := by
      intro m hm t
      rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
      · intro P hP; exact ⟨lab.plE.inv P hP m hm, lab.plE.inv P hP m⁻¹ (inv_mem hm)⟩
      · intro P hP
        exact ⟨(lab.dvb t').inv P hP m (gMkp hm), (lab.dvb t').inv P hP m⁻¹ (gMkp (inv_mem hm))⟩
    refine ⟨⟨lab.plE.max, lab.plE.fin, fun P hP g hg => lab.plE.inv P hP g (Gal_anti le_sup_left hg)⟩,
      fun t => placeSetCondition_sup fM fML (lab.dvb t), fun t => placeSetCondition_sup fM fML (lab.secondPlacesCondition t), lab.ovb, lab.placesOverCondition, ?_, ?_⟩
    · intro i i' hii
      obtain ⟨P, hP, hp, h1, h2⟩ := lab.sepE i i' hii
      refine ⟨P, hP, hp, ?_, ?_⟩
      · rw [smul_eq (σ i)]; exact (hUb _ (hσ i) 0 _ h1).2
      · rw [smul_eq (σ i')]; intro h; apply h2; have h3 := (hUb _ (hσ i') 0 _ h).1; rwa [smul_inv_smul] at h3
    · intro P hP hp x hx
      obtain ⟨β, hβ, rfl⟩ := hx
      have KL : K ≤ L := GaloisChainAscent.chain_le hKL.chain
      have hrL : IsRep (loc L P) r := hr.mono (loc_le.trans (Gal_anti KL))
      have hβL := ((hJ p).2.2.1 n L L' P r β (fd_fin fL) LL (fd_fin fL') hP hp hrL).2 hβ
      have e := lab.tc P hP hp _ ⟨β, hβL, rfl⟩
      have e1 : ∀ i, wz Uw (kw s) ((σ' i)⁻¹ • P) = wz Uw (kw s) ((σ i)⁻¹ • P) := fun i => by
        rw [smul_eq (σ i) (σ' i)]; exact placeWeight_inv_smul _ _ _ _ (hUw _ (hσ i))
      have e2 : ∀ i, wz Ub (kb n s) ((σ' i)⁻¹ • P) = wz Ub (kb n s) ((σ i)⁻¹ • P) := fun i => by
        rw [smul_eq (σ i) (σ' i)]; exact placeWeight_inv_smul _ _ _ _ (hUb _ (hσ i))
      simp only [e1, e2]
      exact e

end DeRhamReciprocity.N.FieldConditionAscent
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N

def CombAt (n c s : ℕ) : Prop :=
  (∀ β β' : Multiset ℕ, 0 ∉ β → 0 ∉ β' → β.sum = n → β'.sum = n →
    ∃ (ε ε' : Fin c → Bool) (t t' : Fin c → Option (Fin s)),
      ∑ i, multisetSumset (blockWeights₃ β) (lab s (t' i)) = ∑ i, multisetSumset (symPowerPlaceCharacter n (ε i)) (lab s (t i)) ∧
      ∑ i, multisetSumset (blockWeights₃ β') (lab s (t' i)) = ∑ i, multisetSumset (symPowerPlaceCharacter n (ε' i)) (lab s (t i))) ∧
  ∀ i₀ i₁ : Fin c, i₀ ≠ i₁ → ∃ (ε : Fin c → Bool) (t' : Fin c → Option (Fin s)), ε i₀ = true ∧ ε i₁ = false ∧
    ∑ i, multisetSumset (Multiset.replicate n 0) (lab s (t' i)) = ∑ i, multisetSumset (symPowerPlaceCharacter n (ε i)) (lab s none)

def ExistsDistinctPairPrimes : Prop := ∀ (p c : ℕ) (Bram : Finset ℕ), ∃ (B₀ : Finset ℕ) (q : Fin c → Fin c → ℕ), p ∉ B₀ ∧
  (∀ l ∈ Bram, l.Prime → l ≠ p → l ∈ B₀) ∧ (∀ i j, (q i j).Prime ∧ q i j ∈ B₀ ∧ q i j ∉ Bram) ∧
  ∀ i j i' j', q i j = q i' j' → i = i' ∧ j = j'

def ExistsSplitAuxiliaryFields : Prop := CyclicTotallyRealExtension₂ → AvoidFieldsAndWitnesses → PolarisedDeformation.K.Fl → ∀ (p c : ℕ) [Fact p.Prime] (K Y : Fld) (B₀ : Finset ℕ), 1 < c → Fd K →
  ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → p ∉ B₀ →
  ∃ (L M : Fld) (σ : Fin c → G), Ext K L Y ∧ Ext K M Y ∧ SplitFieldPair p L M σ B₀ ∧ GalOver (kp L) (kp M)

def ExistsOrbitPlaceLabels : Prop := JTa → ∀ (p n c s : ℕ) [Fact p.Prime] (K L M : Fld) (r : Rep n (Ol p)) (σ : Fin c → G)
  (B₀ Bram : Finset ℕ) (q : Fin c → Fin c → ℕ), 1 < n → CombAt n c s → IsRep (Gal K) r → K ≤ L →
  SplitFieldPair p L M σ B₀ → GalOver (kp L) (kp M) →
  (∀ P : Ideal Zb, P.IsMaximal → Off Bram P → Unram K P r) →
  (∀ l ∈ Bram, l.Prime → l ≠ p → l ∈ B₀) → (∀ i j, (q i j).Prime ∧ q i j ∈ B₀ ∧ q i j ∉ Bram) →
  (∀ i j i' j', q i j = q i' j' → i = i' ∧ j = j') →
  ∃ (Ub : Fin (s + 1) → Set (Ideal Zb)) (Uw : Fin s → Set (Ideal Zb)), LabelledPlaces₂ r L M σ B₀ Ub Uw

theorem nonpolarisedFieldsAndLabels_of (h1 : ExistsDistinctPairPrimes) (h2 : ExistsSplitAuxiliaryFields) (h3 : ExistsOrbitPlaceLabels) : NonpolarisedFieldsAndLabels := by
  intro hC hCy hJ hK hF p n _ K Y r hn fK mu av hr unr
  obtain ⟨c, s, hc, hs, hC1, hC2⟩ := hC n hn
  obtain ⟨Bram, hB⟩ := unr
  obtain ⟨B₀, q, np, hB1, hq1, hq2⟩ := h1 p c Bram
  obtain ⟨L, M, σ, eL, eM, fl, gk⟩ := h2 hCy hK hF p c K Y B₀ (by omega) fK mu av np
  have KL : K ≤ L := GaloisChainAscent.chain_le eL.chain
  obtain ⟨Ub, Uw, lab⟩ := h3 hJ p n c s K L M r σ B₀ Bram q hn ⟨hC1, hC2⟩ hr KL fl gk hB hB1 hq1 hq2
  exact ⟨c, s, L, M, σ, B₀, Ub, Uw, by omega, hs, eL, eM, fl, lab⟩

end DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels
end
end
section

noncomputable section
namespace DeRhamReciprocity.N.NthPrimeIndexing

theorem nth_ge (k : ℕ) : k ≤ Nat.nth Nat.Prime k :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le k

theorem idx_inj {c : ℕ} {i j i' j' : Fin c}
    (h : (finProdFinEquiv (i, j)).val = (finProdFinEquiv (i', j')).val) : i = i' ∧ j = j' := by
  have e := finProdFinEquiv.injective (Fin.ext h)
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

end DeRhamReciprocity.N.NthPrimeIndexing

namespace DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels

theorem existsDistinctPairPrimes_holds : ExistsDistinctPairPrimes := by
  intro p c Bram
  set N := Bram.sup id + p + 1 with hN
  let q : Fin c → Fin c → ℕ := fun i j => Nat.nth Nat.Prime (N + (finProdFinEquiv (i, j)).val)
  have qN : ∀ i j, N ≤ q i j := fun i j =>
    (Nat.le_add_right N _).trans (NthPrimeIndexing.nth_ge _)
  have hbr : ∀ l ∈ Bram, l < N := fun l hl => by
    have := Finset.le_sup (f := id) hl
    simp only [id] at this
    omega
  refine ⟨(Bram.filter fun l => l.Prime ∧ l ≠ p) ∪ Finset.univ.image (fun x : Fin c × Fin c => q x.1 x.2), q,
    ?_, ?_, fun i j => ⟨?_, ?_, ?_⟩, fun i j i' j' h => ?_⟩
  · intro hp
    rcases Finset.mem_union.1 hp with h | h
    · exact (Finset.mem_filter.1 h).2.2 rfl
    · obtain ⟨x, -, e⟩ := Finset.mem_image.1 h
      have := qN x.1 x.2
      omega
  · intro l hl hp hne
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hl, hp, hne⟩)
  · exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
  · intro hq
    have := hbr _ hq
    have := qN i j
    omega
  · have e := Nat.nth_injective Nat.infinite_setOfPred_prime h
    exact NthPrimeIndexing.idx_inj (by omega)

end DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.OrbitPlaceLabels
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N

theorem nat_smul (g : G) (P : Ideal Zb) (l : ℕ) : (l : Zb) ∈ g • P ↔ (l : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (l : Zb) = (l : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) l
  rw [this]

theorem off_smul (B : Finset ℕ) (g : G) (P : Ideal Zb) : Off B (g • P) ↔ Off B P := by
  unfold Off; simp only [nat_smul]

theorem natCast_notMem_of_not_off {B : Finset ℕ} {p : ℕ} (hp : p.Prime) {P : Ideal Zb} (hP : P.IsMaximal) (hB : p ∉ B)
    (h : ¬ Off B P) : (p : Zb) ∉ P := by
  intro hpP; apply h; intro l hl hlp hlP
  exact hB (by rw [EllipticTateModule.NonDihedralAuxiliaryChoice.prime_eq hP hp hlp hpP hlP]; exact hl)

section grp
variable {p c : ℕ} [Fact p.Prime] {L M : Fld} {σ : Fin c → G} {B₀ : Finset ℕ}

theorem mem_gal_of_mem_realSubfield_of_mem (fl : SplitFieldPair p L M σ B₀) {x : G} (a : x ∈ Gal (kp M)) (b : x ∈ Gal L) : x ∈ Gal M :=
  PolarisedDeformation.hu.cm_key fl.fdL fl.fdM (GaloisChainAscent.le_of_tower₇ fl.twr) ⟨a, b⟩

theorem mem_gal_realSubfield_of_mem_gal_top {x : G} (h : x ∈ Gal M) : x ∈ Gal (kp M) := Gal_anti inf_le_left h

theorem mem_gal_realSubfield_of_mem_gal_base {x : G} (h : x ∈ Gal L) : x ∈ Gal (kp L) := Gal_anti inf_le_left h

theorem mem_gal_realSubfield_mono (fl : SplitFieldPair p L M σ B₀) {x : G} (h : x ∈ Gal (kp M)) : x ∈ Gal (kp L) :=
  Gal_anti (PolarisedDeformation.hu.totally_real_subfield_mono (GaloisChainAscent.le_of_tower₇ fl.twr)) h

theorem idx_uniq (fl : SplitFieldPair p L M σ B₀) {g : G} {i i' : Fin c} (h : σ i * g ∈ Gal (kp M))
    (h' : σ i' * g ∈ Gal (kp M)) : i = i' := by
  have e1 : σ i * (σ i')⁻¹ ∈ Gal (kp M) := by simpa [mul_assoc] using mul_mem h (inv_mem h')
  have e2 : σ i * (σ i')⁻¹ ∈ Gal M := mem_gal_of_mem_realSubfield_of_mem fl e1 (mul_mem (fl.cosetRepresentatives.1 i) (inv_mem (fl.cosetRepresentatives.1 i')))
  have e3 : (σ i')⁻¹ * σ i ∈ Gal M := by
    simpa [mul_assoc] using fl.gal.2 _ (inv_mem (fl.cosetRepresentatives.1 i')) _ e2
  obtain ⟨j, -, hj⟩ := fl.cosetRepresentatives.2 (σ i) (fl.cosetRepresentatives.1 i)
  have a : i = j := hj i (by simp)
  have b : i' = j := hj i' e3
  rw [a, b]

theorem idx_ex (fl : SplitFieldPair p L M σ B₀) {c0 : G} (c0M : c0 ∈ Gal (kp M)) (c0L : c0 ∉ Gal L) {g : G}
    (hg : g ∈ Gal (kp L)) : ∃ i, σ i * g ∈ Gal (kp M) := by
  have base : ∀ x ∈ Gal L, ∃ i, σ i * x ∈ Gal (kp M) := fun x hx => by
    obtain ⟨i, hi, -⟩ := fl.cosetRepresentatives.2 x⁻¹ (inv_mem hx)
    have h1 : x * σ i ∈ Gal M := by simpa using inv_mem hi
    refine ⟨i, mem_gal_realSubfield_of_mem_gal_top ?_⟩
    simpa [mul_assoc] using fl.gal.2 _ (fl.cosetRepresentatives.1 i) _ h1
  by_cases gL : g ∈ Gal L
  · exact base g gL
  · have h2 : g * c0 ∈ Gal L := fl.fdL.1.two g hg c0 (mem_gal_realSubfield_mono fl c0M) gL c0L
    obtain ⟨i, hi⟩ := base _ h2
    exact ⟨i, by simpa [mul_assoc] using mul_mem hi (inv_mem c0M)⟩

theorem idx_left (fl : SplitFieldPair p L M σ B₀) (gk : GalOver (kp L) (kp M)) {g h : G} {i : Fin c}
    (hh : h ∈ Gal (kp M)) (hi : σ i * g ∈ Gal (kp M)) : σ i * (h * g) ∈ Gal (kp M) := by
  have : σ i * h * (σ i)⁻¹ ∈ Gal (kp M) := gk.2 _ (mem_gal_realSubfield_of_mem_gal_base (fl.cosetRepresentatives.1 i)) _ hh
  simpa [mul_assoc] using mul_mem this hi

theorem idx_right {g d : G} {i : Fin c} (hd : d ∈ Gal M) :
    σ i * (g * d) ∈ Gal (kp M) ↔ σ i * g ∈ Gal (kp M) := by
  constructor
  · intro h; simpa [mul_assoc] using mul_mem h (inv_mem (mem_gal_realSubfield_of_mem_gal_top hd))
  · intro h; simpa [mul_assoc] using mul_mem h (mem_gal_realSubfield_of_mem_gal_top hd)

theorem idx_perm (fl : SplitFieldPair p L M σ B₀) (gk : GalOver (kp L) (kp M)) {j : Fin c → Fin c} {g0 : G}
    (hj : ∀ i, σ (j i) * ((σ i)⁻¹ * g0) ∈ Gal (kp M)) : Function.Bijective j := by
  refine Finite.injective_iff_bijective.1 fun i i' e => ?_
  have h1 := hj i
  have h2 := hj i'
  rw [e] at h1
  have e1 : σ (j i') * ((σ i)⁻¹ * σ i') * (σ (j i'))⁻¹ ∈ Gal (kp M) := by
    simpa [mul_assoc] using mul_mem h1 (inv_mem h2)
  have hx : (σ i)⁻¹ * σ i' ∈ Gal (kp M) := by
    have := gk.2 _ (mem_gal_realSubfield_of_mem_gal_base (inv_mem (fl.cosetRepresentatives.1 (j i')))) _ e1
    simpa [mul_assoc] using this
  have hy : σ i * (σ i')⁻¹ ∈ Gal (kp M) := by
    have := gk.2 _ (mem_gal_realSubfield_of_mem_gal_base (fl.cosetRepresentatives.1 i)) _ (inv_mem hx)
    simpa [mul_assoc] using this
  exact idx_uniq fl (g := (σ i')⁻¹) hy (by simp)
end grp

end DeRhamReciprocity.N.OrbitPlaceLabels
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.OrbitPlaceLabels
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N

theorem wz_kw_eq_lab {s : ℕ} (U : Fin s → Set (Ideal Zb)) (Q : Ideal Zb) (o : Option (Fin s))
    (h : ∀ t, Q ∈ U t ↔ o = some t) : wz U (kw s) Q = lab s o := by
  unfold wz lab
  congr 2
  funext t
  by_cases ht : Q ∈ U t
  · rw [symPowerCharacterAtPlace, if_pos ht, if_pos ((h t).1 ht)]; rfl
  · rw [symPowerCharacterAtPlace, if_neg ht, if_neg (fun e => ht ((h t).2 e))]; rfl

theorem wz_kb_eq_sumM_lab {n s : ℕ} (hn : 1 ≤ n) (U : Fin (s + 1) → Set (Ideal Zb)) (Q : Ideal Zb) (e : Bool)
    (o : Option (Fin s)) (h0 : Q ∈ U 0 ↔ e = true) (h : ∀ t : Fin s, Q ∈ U t.succ ↔ o = some t) :
    wz U (kb n s) Q = multisetSumset (symPowerPlaceCharacter n e) (lab s o) := by
  have h1 : wz U (kb n s) Q = multisetSumset (symPowerCharacterAtPlace (U 0) (n - 1) Q) (wz (fun t : Fin s => U t.succ) (kw s) Q) := by
    simp only [wz, List.ofFn_succ, characterListProd, List.foldr_cons, kb, Fin.cons_zero, Fin.cons_succ]
  rw [h1, wz_kw_eq_lab _ Q o h]
  congr 1
  unfold symPowerCharacterAtPlace symPowerPlaceCharacter
  cases e
  · rw [if_neg (fun x => Bool.false_ne_true (h0.1 x))]; simp [Nat.sub_add_cancel hn]
  · rw [if_pos (h0.2 rfl)]; simp [Nat.sub_add_cancel hn]

theorem wts_replicate_one₂ (n : ℕ) : blockWeights₃ (Multiset.replicate n 1) = Multiset.replicate n 0 := by
  induction n with
  | zero => simp [blockWeights₃]
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.replicate_succ, ← ih]
    simp [blockWeights₃]

variable {p n : ℕ} [Fact p.Prime]

theorem jordanType_pos_and_sum_eq {L : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} {β : Multiset ℕ} (h : HasJordanType L P r β) :
    0 ∉ β ∧ β.sum = n := by
  by_cases hN : InertiaImageInfinite L P r
  · obtain ⟨N, fN, hN'⟩ := h.1 hN
    obtain ⟨g, hg, hg1⟩ := hN N fN
    rcases hN' g hg with e | e
    · exact absurd e hg1
    · exact ⟨e.2.1, e.2.2.1⟩
  · rw [h.2 hN]
    refine ⟨fun hm => ?_, by simp⟩
    rw [Multiset.mem_replicate] at hm
    exact absurd hm.2 (by norm_num)

theorem jordanType_eq_replicate_of_unramified {K L : Fld} (KL : K ≤ L) {P : Ideal Zb} {r : Rep n (Ol p)} {β : Multiset ℕ}
    (hu : Unram K P r) (h : HasJordanType L P r β) : β = Multiset.replicate n 1 := by
  refine h.2 fun hN => ?_
  obtain ⟨g, hg, hg1⟩ := hN ⊥ inferInstance
  obtain ⟨⟨a, b⟩, -⟩ := hg
  exact hg1 (hu g ⟨a, Gal_anti KL b⟩)

theorem gen_mul {H : Subgroup G} {r : Rep n (Ol p)} (hr : IsHom H r) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    gen r (a * b) = gen r a * gen r b := by
  simp only [gen, hr a ha b hb, map_mul]

theorem gen_conj {H : Subgroup G} {r : Rep n (Ol p)} (hr : IsHom H r) {d y : G} (hd : d ∈ H) (hy : y ∈ H) :
    gen r (d * y * d⁻¹) = gen r d * gen r y * (gen r d)⁻¹ := by
  have hm : d * y * d⁻¹ ∈ H := mul_mem (mul_mem hd hy) (inv_mem hd)
  have e : gen r (d * y * d⁻¹) * gen r d = gen r d * gen r y := by
    rw [← gen_mul hr hm hd, ← gen_mul hr hd hy]
    congr 1
    group
  exact eq_mul_inv_of_mul_eq e

theorem isRep_local_conj {K L : Fld} (hL : Fd L) (hLK : Gal L ≤ Gal K) {r : Rep n (Ol p)} (hr : IsRep (Gal K) r)
    {g : G} (hg : g ∈ Gal (kp L)) (P : Ideal Zb) : IsRep (loc L P) (cjR g⁻¹ r) := by
  have hle : loc L P ≤ Gal L := inf_le_right
  have hmap : ∀ x ∈ loc L P, g⁻¹⁻¹ * x * g⁻¹ ∈ Gal K := fun x hx => by
    rw [inv_inv]; exact hLK (CosetRepresentativeAscent.conj_mem_gal_of_mem_gal_realSubfield hL hg (hle hx))
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · show r (g⁻¹⁻¹ * (a * b) * g⁻¹) = r (g⁻¹⁻¹ * a * g⁻¹) * r (g⁻¹⁻¹ * b * g⁻¹)
    rw [← hr.1 _ (hmap a ha) _ (hmap b hb)]
    congr 1
    group
  · have hc : Continuous fun x : G => g⁻¹⁻¹ * x * g⁻¹ := by fun_prop
    exact hr.2.comp hc.continuousOn fun x hx => hmap x hx

theorem jordanType_smul_eq (hJ : JTa) {K L : Fld} (fL : Fd L) (KL : K ≤ L) {r : Rep n (Ol p)} (hr : IsRep (Gal K) r)
    {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) {g : G} (hg : g ∈ Gal L) {β β₀ : Multiset ℕ}
    (h : HasJordanType L (g • P) r β) (h0 : HasJordanType L P r β₀) : β = β₀ := by
  have hs : g⁻¹ ∈ Gal (kp L) := inv_mem (OrbitPlaceLabels.mem_gal_realSubfield_of_mem_gal_base hg)
  have hn : ∀ x, x ∈ Gal L ↔ g⁻¹⁻¹ * x * g⁻¹ ∈ Gal L := fun x => by
    rw [inv_inv]
    constructor
    · intro hx; exact mul_mem (mul_mem hg hx) (inv_mem hg)
    · intro hx; simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hg) hx) hg
  have h1 : HasJordanType L P (cjR g⁻¹ r) β :=
    ((hJ p).2.2.2.1 n L P r g⁻¹ fL.1.fd hP hp hs hn β).1 (by rwa [inv_inv])
  have hrL : IsRep (loc L P) r := hr.mono (loc_le.trans (Gal_anti KL))
  refine ((hJ p).2.1 n L P (cjR g⁻¹ r) r β β₀ fL.1.fd hP hp (isRep_local_conj fL (Gal_anti KL) hr (OrbitPlaceLabels.mem_gal_realSubfield_of_mem_gal_base hg) P) hrL h1 h0).2 ?_
  refine ⟨L, gen r g, fL.1.fd, fun x hx => ?_⟩
  have hxK : x ∈ Gal K := Gal_anti KL (Subgroup.mem_inf.1 hx).2
  show gen r (g⁻¹⁻¹ * x * g⁻¹) = _
  rw [inv_inv, gen_conj hr.1 (Gal_anti KL hg) hxK]

end DeRhamReciprocity.N.OrbitPlaceLabels
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.OrbitPlaceLabels
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N

def orb (H : Subgroup G) (Q : Ideal Zb) : Set (Ideal Zb) := {P | ∃ g ∈ H, P = g • Q}

def rep (H : Subgroup G) (Q : Ideal Zb) : Ideal Zb := Classical.epsilon (· ∈ orb H Q)

theorem rep_mem (H : Subgroup G) (Q : Ideal Zb) : rep H Q ∈ orb H Q :=
  Classical.epsilon_spec (p := (· ∈ orb H Q)) ⟨Q, 1, one_mem _, by simp⟩

theorem rep_spec (H : Subgroup G) (Q : Ideal Zb) : ∃ g ∈ H, Q = g • rep H Q := by
  obtain ⟨g, hg, e⟩ := rep_mem H Q
  exact ⟨g⁻¹, inv_mem hg, by rw [e, inv_smul_smul]⟩

theorem orb_smul {H : Subgroup G} {g : G} (hg : g ∈ H) (Q : Ideal Zb) : orb H (g • Q) = orb H Q := by
  ext P
  constructor
  · rintro ⟨h, hh, rfl⟩; exact ⟨h * g, mul_mem hh hg, (mul_smul h g Q).symm⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h * g⁻¹, mul_mem hh (inv_mem hg), by rw [mul_smul, inv_smul_smul]⟩

theorem rep_smul {H : Subgroup G} {g : G} (hg : g ∈ H) (Q : Ideal Zb) : rep H (g • Q) = rep H Q := by
  unfold rep; rw [orb_smul hg]

theorem rep_rep (H : Subgroup G) (Q : Ideal Zb) : rep H (rep H Q) = rep H Q := by
  obtain ⟨g, hg, e⟩ := rep_mem H Q
  rw [e, rep_smul hg]
  exact e

abbrev Dat (c s : ℕ) := (Fin c → Bool) × (Fin c → Bool) × (Fin c → Option (Fin s)) × (Fin c → Option (Fin s))

variable {p n : ℕ} [Fact p.Prime]

def ty (L : Fld) (r : Rep n (Ol p)) (P : Ideal Zb) : Multiset ℕ :=
  if h : ∃ β, HasJordanType L P r β then Classical.choose h else 0

theorem hasJordanType_chosenType {L : Fld} {r : Rep n (Ol p)} {P : Ideal Zb} (h : ∃ β, HasJordanType L P r β) : HasJordanType L P r (ty L r P) := by
  unfold ty; rw [dif_pos h]; exact Classical.choose_spec h

def Good (n c s : ℕ) (β β' : Multiset ℕ) (q : Fin c → Fin c → ℕ) (P0 : Ideal Zb) (d : Dat c s) : Prop :=
  (∑ i, multisetSumset (blockWeights₃ β) (lab s (d.2.2.2 i)) = ∑ i, multisetSumset (symPowerPlaceCharacter n (d.1 i)) (lab s (d.2.2.1 i)) ∧
   ∑ i, multisetSumset (blockWeights₃ β') (lab s (d.2.2.2 i)) = ∑ i, multisetSumset (symPowerPlaceCharacter n (d.2.1 i)) (lab s (d.2.2.1 i))) ∧
  ∀ i0 i1 : Fin c, i0 ≠ i1 → ((q i0 i1 : ℕ) : Zb) ∈ P0 → d.1 i0 = true ∧ d.1 i1 = false

theorem good_ex {c s : ℕ} (hC : AuxiliaryFieldsPrimesLabels.CombAt n c s) {β β' : Multiset ℕ} {q : Fin c → Fin c → ℕ} {P0 : Ideal Zb}
    (hb : 0 ∉ β ∧ β.sum = n) (hb' : 0 ∉ β' ∧ β'.sum = n)
    (hq : ∀ i0 i1 : Fin c, i0 ≠ i1 → ((q i0 i1 : ℕ) : Zb) ∈ P0 → β = Multiset.replicate n 1 ∧
      β' = Multiset.replicate n 1 ∧ ∀ j0 j1 : Fin c, j0 ≠ j1 → ((q j0 j1 : ℕ) : Zb) ∈ P0 → j0 = i0 ∧ j1 = i1) :
    ∃ d : Dat c s, Good n c s β β' q P0 d := by
  by_cases h : ∃ i0 i1 : Fin c, i0 ≠ i1 ∧ ((q i0 i1 : ℕ) : Zb) ∈ P0
  · obtain ⟨i0, i1, hne, hm⟩ := h
    obtain ⟨e1, e2, hu⟩ := hq i0 i1 hne hm
    obtain ⟨ε, t', a0, a1, eq⟩ := hC.2 i0 i1 hne
    refine ⟨(ε, ε, fun _ => none, t'), ⟨?_, ?_⟩, fun j0 j1 hj hjm => ?_⟩
    · rw [e1, wts_replicate_one₂]; exact eq
    · rw [e2, wts_replicate_one₂]; exact eq
    · obtain ⟨rfl, rfl⟩ := hu j0 j1 hj hjm
      exact ⟨a0, a1⟩
  · obtain ⟨ε, ε', t, t', e1, e2⟩ := hC.1 β β' hb.1 hb'.1 hb.2 hb'.2
    exact ⟨(ε, ε', t, t'), ⟨e1, e2⟩, fun i0 i1 hne hm => absurd ⟨i0, i1, hne, hm⟩ h⟩

def dat {c s : ℕ} (L : Fld) (r : Rep n (Ol p)) (c0 : G) (q : Fin c → Fin c → ℕ) (P0 : Ideal Zb) : Dat c s :=
  Classical.epsilon (Good n c s (ty L r P0) (ty L r (c0⁻¹ • P0)) q P0)

def labelledPrime {c s : ℕ} (L M : Fld) (σ : Fin c → G) (B₀ : Finset ℕ) (dd : Ideal Zb → Dat c s)
    (f : Dat c s → Fin c → Bool → Prop) (Q : Ideal Zb) : Prop :=
  Q.IsMaximal ∧ ¬ Off B₀ Q ∧ ∃ g ∈ Gal (kp L), Q = g • rep (Gal (kp L)) Q ∧
    ∃ i, σ i * g ∈ Gal (kp M) ∧ f (dd (rep (Gal (kp L)) Q)) i (decide (g ∈ Gal L))

section wd
variable {c s : ℕ} {L M : Fld} {σ : Fin c → G} {B₀ : Finset ℕ}

theorem wd (fl : SplitFieldPair p L M σ B₀) {Q : Ideal Zb} (hQ : Q.IsMaximal) (ho : ¬ Off B₀ Q) {g g' : G} {i i' : Fin c}
    (hg : g ∈ Gal (kp L)) (hg' : g' ∈ Gal (kp L))
    (e : Q = g • rep (Gal (kp L)) Q) (e' : Q = g' • rep (Gal (kp L)) Q)
    (hi : σ i * g ∈ Gal (kp M)) (hi' : σ i' * g' ∈ Gal (kp M)) : i' = i ∧ (g' ∈ Gal L ↔ g ∈ Gal L) := by
  set P0 := rep (Gal (kp L)) Q
  have eP : P0 = g⁻¹ • Q := by rw [e, inv_smul_smul]
  have hP0 : P0.IsMaximal := by rw [eP]; exact EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hQ
  have hoP : ¬ Off B₀ P0 := by rw [eP, off_smul]; exact ho
  obtain ⟨hs, hl⟩ := fl.spl P0 hP0 (Or.inl hoP)
  have hd : g⁻¹ * g' ∈ loc (kp L) P0 := by
    refine Subgroup.mem_inf.2 ⟨MulAction.mem_stabilizer_iff.2 ?_, mul_mem (inv_mem hg) hg'⟩
    rw [mul_smul, ← e', eP]
  have hdL : g⁻¹ * g' ∈ Gal L := hs hd
  have hdM : g⁻¹ * g' ∈ Gal M := hl (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hd).1, hdL⟩)
  have eg : g' = g * (g⁻¹ * g') := by group
  refine ⟨?_, ?_⟩
  · rw [eg] at hi'
    exact idx_uniq fl ((idx_right hdM).1 hi') hi
  · constructor
    · intro h; simpa using mul_mem h (inv_mem hdL)
    · intro h; simpa using mul_mem h hdL

theorem lbl_iff_of_eq_smul_rep (fl : SplitFieldPair p L M σ B₀) {dd : Ideal Zb → Dat c s} {f : Dat c s → Fin c → Bool → Prop}
    {Q : Ideal Zb} (hQ : Q.IsMaximal) (ho : ¬ Off B₀ Q) {g : G} {i : Fin c} (hg : g ∈ Gal (kp L))
    (e : Q = g • rep (Gal (kp L)) Q) (hi : σ i * g ∈ Gal (kp M)) :
    labelledPrime L M σ B₀ dd f Q ↔ f (dd (rep (Gal (kp L)) Q)) i (decide (g ∈ Gal L)) := by
  constructor
  · rintro ⟨-, -, g', hg', e', i', hi', hf⟩
    obtain ⟨rfl, h2⟩ := wd fl hQ ho hg hg' e e' hi hi'
    rwa [decide_eq_decide.2 h2] at hf
  · intro hf; exact ⟨hQ, ho, g, hg, e, i, hi, hf⟩

theorem lbl_smul_of_lbl (fl : SplitFieldPair p L M σ B₀) (gk : GalOver (kp L) (kp M)) {dd : Ideal Zb → Dat c s}
    {f : Dat c s → Fin c → Bool → Prop} {Q : Ideal Zb} {h : G} (hh : h ∈ Gal (kp M))
    (hb : (∀ g, (h * g ∈ Gal L ↔ g ∈ Gal L)) ∨ ∀ d i b b', f d i b → f d i b')
    (hq : labelledPrime L M σ B₀ dd f Q) : labelledPrime L M σ B₀ dd f (h • Q) := by
  obtain ⟨hQ, ho, g, hg, e, i, hi, hf⟩ := hq
  have hhL : h ∈ Gal (kp L) := mem_gal_realSubfield_mono fl hh
  refine ⟨EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hQ, by rw [off_smul]; exact ho, h * g, mul_mem hhL hg, ?_, i,
    idx_left fl gk hh hi, ?_⟩
  · rw [rep_smul hhL, mul_smul, ← e]
  · rw [rep_smul hhL]
    rcases hb with hb | hb
    · rwa [decide_eq_decide.2 (hb g)]
    · exact hb _ _ _ _ hf

end wd
end DeRhamReciprocity.N.OrbitPlaceLabels
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.N.OrbitPlaceLabels

theorem existsOrbitPlaceLabels_holds : ExistsOrbitPlaceLabels := by
  intro hJ p n c s _ K L M r σ B₀ Bram q hn hC hr KL fl gk hB hB1 hq1 hq2
  obtain ⟨c0, hc0⟩ := PolarisedDeformation.hu.conj_ex
  have c0M : c0 ∈ Gal (kp M) := PolarisedDeformation.hu.conj_mem hc0
  have c0L : c0 ∉ Gal L := fl.fdL.1.cx c0 hc0
  have fLd : FiniteDimensional ℚ L := fl.fdL.1.fd
  have LM : L ≤ M := GaloisChainAscent.le_of_tower₇ fl.twr
  have hn1 : 1 ≤ n := by omega
  have pp : p.Prime := Fact.out
  let H := Gal (kp L)
  let dd : Ideal Zb → Dat c s := dat L r c0 q
  have hty : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → HasJordanType L P r (ty L r P) := fun P hP hp =>
    hasJordanType_chosenType ((hJ p).1 n L P r fLd hP hp (hr.mono (loc_le.trans (Gal_anti KL))))
  have hunr : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → Off Bram P → ty L r P = Multiset.replicate n 1 :=
    fun P hP hp ho => jordanType_eq_replicate_of_unramified KL (hB P hP ho) (hty P hP hp)
  have hgood : ∀ P0 : Ideal Zb, P0.IsMaximal → (p : Zb) ∉ P0 →
      Good n c s (ty L r P0) (ty L r (c0⁻¹ • P0)) q P0 (dd P0) := by
    intro P0 hP0 hp0
    have hP1 : (c0⁻¹ • P0).IsMaximal := EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP0
    have hp1 : (p : Zb) ∉ c0⁻¹ • P0 := by rw [nat_smul]; exact hp0
    apply Classical.epsilon_spec (p := Good n c s (ty L r P0) (ty L r (c0⁻¹ • P0)) q P0)
    refine good_ex hC (jordanType_pos_and_sum_eq (hty P0 hP0 hp0)) (jordanType_pos_and_sum_eq (hty _ hP1 hp1)) fun i0 i1 hne hm => ?_
    have hoff : Off Bram P0 := fun l hl hlp hlP =>
      (hq1 i0 i1).2.2 (by rw [← EllipticTateModule.NonDihedralAuxiliaryChoice.prime_eq hP0 hlp (hq1 i0 i1).1 hlP hm]; exact hl)
    refine ⟨hunr P0 hP0 hp0 hoff, hunr _ hP1 hp1 ((off_smul _ _ _).2 hoff), fun j0 j1 _ hjm => ?_⟩
    exact hq2 j0 j1 i0 i1 (EllipticTateModule.NonDihedralAuxiliaryChoice.prime_eq hP0 (hq1 j0 j1).1 (hq1 i0 i1).1 hjm hm)
  let fw : Fin s → Dat c s → Fin c → Bool → Prop := fun t0 d i _ => d.2.2.2 i = some t0
  let fb : Fin s → Dat c s → Fin c → Bool → Prop := fun t0 d i _ => d.2.2.1 i = some t0
  let fe : Dat c s → Fin c → Bool → Prop := fun d i b => (if b = true then d.1 i else d.2.1 i) = true
  let Uw : Fin s → Set (Ideal Zb) := fun t0 => {Q | labelledPrime L M σ B₀ dd (fw t0) Q}
  let U0 : Set (Ideal Zb) := {Q | labelledPrime L M σ B₀ dd fe Q}
  let Ub : Fin (s + 1) → Set (Ideal Zb) := Fin.cons U0 fun t0 => {Q | labelledPrime L M σ B₀ dd (fb t0) Q}
  have hUb0 : Ub 0 = U0 := Fin.cons_zero _ _
  have hUbs : ∀ t0 : Fin s, Ub t0.succ = {Q | labelledPrime L M σ B₀ dd (fb t0) Q} := fun t0 => Fin.cons_succ _ _ _
  have hmx : ∀ (f : Dat c s → Fin c → Bool → Prop) (Q : Ideal Zb), labelledPrime L M σ B₀ dd f Q →
      Q.IsMaximal ∧ (p : Zb) ∉ Q := fun f Q h => ⟨h.1, natCast_notMem_of_not_off pp h.1 fl.np h.2.1⟩
  have hsplM : ∀ Q : Ideal Zb, Q.IsMaximal → ¬ Off B₀ Q → Spl M Q := fun Q hQ ho x hx => by
    obtain ⟨a, b⟩ := fl.spl Q hQ (Or.inl ho)
    have hx' := Subgroup.mem_inf.1 hx
    have h1 : x ∈ Gal L := a (Subgroup.mem_inf.2 ⟨hx'.1, mem_gal_realSubfield_mono fl hx'.2⟩)
    exact b (Subgroup.mem_inf.2 ⟨hx'.1, h1⟩)
  have dvOf : ∀ f : Dat c s → Fin c → Bool → Prop, (∀ d i b b', f d i b → f d i b') →
      IsSplitPlaceSetAwayFromEll p M {Q | labelledPrime L M σ B₀ dd f Q} := fun f hf =>
    ⟨fun P hP => hP.1, fun P hP => hsplM P hP.1 hP.2.1, fun P hP => (hmx f P hP).2, ⟨B₀, fun P hP => hP.2.1⟩,
      fun P hP g hg => lbl_smul_of_lbl fl gk hg (Or.inr hf) hP⟩
  refine ⟨Ub, Uw, ⟨?_, fun t => ?_, fun t => dvOf _ (fun _ _ _ _ h => h), fun t P hP => ?_,
    fun t P hP => hP.2.1, ?_, ?_⟩⟩
  · rw [hUb0]
    refine ⟨fun P hP => hmx fe P hP, ⟨B₀, fun P hP => hP.2.1⟩, fun P hP g hg => ?_⟩
    refine lbl_smul_of_lbl fl gk (mem_gal_realSubfield_of_mem_gal_top hg) (Or.inl fun g' => ⟨fun h => ?_, fun h => mul_mem (Gal_anti LM hg) h⟩) hP
    simpa using mul_mem (inv_mem (Gal_anti LM hg)) h
  · rw [hUbs]; exact dvOf _ (fun _ _ _ _ h => h)
  · rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
    · rw [hUb0] at hP; exact hP.2.1
    · rw [hUbs] at hP; exact hP.2.1
  · intro i i' hne
    obtain ⟨P1, hP1, hq⟩ := DworkFamily.ClearedFamilyPolarisation.ex_over (hq1 i i').1
    obtain ⟨g1, hg1, e1⟩ := rep_spec H P1
    have hrr : rep H (rep H P1) = rep H P1 := rep_rep H P1
    have eP : rep H P1 = g1⁻¹ • P1 := eq_inv_smul_iff.2 e1.symm
    have hP0 : (rep H P1).IsMaximal := by rw [eP]; exact EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP1
    have hqP0 : ((q i i' : ℕ) : Zb) ∈ rep H P1 := by rw [eP, nat_smul]; exact hq
    have ho0 : ¬ Off B₀ (rep H P1) := fun h => h _ (hq1 i i').2.1 (hq1 i i').1 hqP0
    have hp0 : (p : Zb) ∉ rep H P1 := natCast_notMem_of_not_off pp hP0 fl.np ho0
    have gd := (hgood _ hP0 hp0).2 i i' hne hqP0
    have key : ∀ k, labelledPrime L M σ B₀ dd fe ((σ k)⁻¹ • rep H P1) ↔ (dd (rep H P1)).1 k = true := fun k => by
      have hgk : (σ k)⁻¹ ∈ H := inv_mem (mem_gal_realSubfield_of_mem_gal_base (fl.cosetRepresentatives.1 k))
      have hrepk : rep H ((σ k)⁻¹ • rep H P1) = rep H P1 := by rw [rep_smul hgk, hrr]
      have hQ : ((σ k)⁻¹ • rep H P1).IsMaximal := EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP0
      have hoQ : ¬ Off B₀ ((σ k)⁻¹ • rep H P1) := by rw [off_smul]; exact ho0
      have e : (σ k)⁻¹ • rep H P1 = (σ k)⁻¹ • rep H ((σ k)⁻¹ • rep H P1) := by rw [hrepk]
      rw [lbl_iff_of_eq_smul_rep (dd := dd) (f := fe) fl hQ hoQ hgk e (i := k) (by simp), hrepk]
      simp [fe, inv_mem (fl.cosetRepresentatives.1 k)]
    refine ⟨rep H P1, hP0, hp0, ?_, ?_⟩
    · rw [hUb0]; exact (key i).2 gd.1
    · rw [hUb0]; intro h
      have h' := (key i').1 h
      rw [gd.2] at h'
      exact Bool.false_ne_true h'
  · intro P hP hp x hx
    obtain ⟨β, hβ, rfl⟩ := hx
    by_cases hoff : Off B₀ P
    · have hQ : ∀ i (f : Dat c s → Fin c → Bool → Prop), ¬ labelledPrime L M σ B₀ dd f ((σ i)⁻¹ • P) :=
        fun i f h => h.2.1 ((off_smul _ _ _).2 hoff)
      have hoB : Off Bram P := fun l hl hlp hlP => by
        by_cases e : l = p
        · subst e; exact hp hlP
        · exact hoff l (hB1 l hl hlp e) hlp hlP
      have hβ1 : β = Multiset.replicate n 1 := jordanType_eq_replicate_of_unramified KL (hB P hP hoB) hβ
      have e1 : ∀ i, wz Uw (kw s) ((σ i)⁻¹ • P) = lab s none := fun i =>
        wz_kw_eq_lab _ _ _ fun t => iff_of_false (hQ i (fw t)) (by simp)
      have e2 : ∀ i, wz Ub (kb n s) ((σ i)⁻¹ • P) = multisetSumset (symPowerPlaceCharacter n false) (lab s none) := fun i =>
        wz_kb_eq_sumM_lab hn1 _ _ _ _ (by rw [hUb0]; exact iff_of_false (hQ i fe) Bool.false_ne_true)
          (fun t => by rw [hUbs]; exact iff_of_false (hQ i (fb t)) (by simp))
      simp only [e1, e2, hβ1, wts_replicate_one₂]
      simp [symPowerPlaceCharacter]
    · obtain ⟨g0, hg0, e0⟩ := rep_spec H P
      have eP : rep H P = g0⁻¹ • P := eq_inv_smul_iff.2 e0.symm
      have hP0 : (rep H P).IsMaximal := by rw [eP]; exact EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP
      have hp0 : (p : Zb) ∉ rep H P := by rw [eP, nat_smul]; exact hp
      have gd := (hgood _ hP0 hp0).1
      have hgi : ∀ i, (σ i)⁻¹ * g0 ∈ H := fun i => mul_mem (inv_mem (mem_gal_realSubfield_of_mem_gal_base (fl.cosetRepresentatives.1 i))) hg0
      choose j hj using fun i => idx_ex fl c0M c0L (hgi i)
      have hjb := idx_perm fl gk hj
      have hrep : ∀ i, rep H ((σ i)⁻¹ • P) = rep H P := fun i => rep_smul (inv_mem (mem_gal_realSubfield_of_mem_gal_base (fl.cosetRepresentatives.1 i))) P
      have eQ : ∀ i, (σ i)⁻¹ • P = ((σ i)⁻¹ * g0) • rep H ((σ i)⁻¹ • P) := fun i => by
        rw [hrep, mul_smul, ← e0]
      have hQm : ∀ i, ((σ i)⁻¹ • P).IsMaximal := fun i => EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP
      have hQo : ∀ i, ¬ Off B₀ ((σ i)⁻¹ • P) := fun i => by rw [off_smul]; exact hoff
      have hbool : ∀ i, ((σ i)⁻¹ * g0 ∈ Gal L ↔ g0 ∈ Gal L) := fun i =>
        ⟨fun h => by simpa using mul_mem (fl.cosetRepresentatives.1 i) h, fun h => mul_mem (inv_mem (fl.cosetRepresentatives.1 i)) h⟩
      have mem : ∀ i (f : Dat c s → Fin c → Bool → Prop), labelledPrime L M σ B₀ dd f ((σ i)⁻¹ • P) ↔
          f (dd (rep H P)) (j i) (decide (g0 ∈ Gal L)) := fun i f => by
        rw [lbl_iff_of_eq_smul_rep fl (hQm i) (hQo i) (hgi i) (eQ i) (hj i), hrep, decide_eq_decide.2 (hbool i)]
      let E : Fin c → Bool := fun k => if g0 ∈ Gal L then (dd (rep H P)).1 k else (dd (rep H P)).2.1 k
      have e1 : ∀ i, wz Uw (kw s) ((σ i)⁻¹ • P) = lab s ((dd (rep H P)).2.2.2 (j i)) := fun i =>
        wz_kw_eq_lab _ _ _ fun t => mem i (fw t)
      have e2 : ∀ i, wz Ub (kb n s) ((σ i)⁻¹ • P) =
          multisetSumset (symPowerPlaceCharacter n (E (j i))) (lab s ((dd (rep H P)).2.2.1 (j i))) := fun i =>
        wz_kb_eq_sumM_lab hn1 _ _ _ _ (by
            rw [hUb0]; refine (mem i fe).trans ?_
            by_cases h : g0 ∈ Gal L <;> simp [fe, E, h])
          (fun t => by rw [hUbs]; exact mem i (fb t))
      simp only [e1, e2]
      rw [hjb.sum_comp (fun k => multisetSumset (blockWeights₃ β) (lab s ((dd (rep H P)).2.2.2 k))),
        hjb.sum_comp (fun k => multisetSumset (symPowerPlaceCharacter n (E k)) (lab s ((dd (rep H P)).2.2.1 k)))]
      by_cases hgL : g0 ∈ Gal L
      · have hβ0 : β = ty L r (rep H P) :=
          jordanType_smul_eq hJ fl.fdL KL hr hP0 hp0 hgL (by rw [← e0]; exact hβ) (hty _ hP0 hp0)
        simp only [E, if_pos hgL]; rw [hβ0]; exact gd.1
      · have hgc : g0 * c0 ∈ Gal L := fl.fdL.1.two g0 hg0 c0 (mem_gal_realSubfield_mono fl c0M) hgL c0L
        have hP1 : (c0⁻¹ • rep H P).IsMaximal := EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP0
        have hp1 : (p : Zb) ∉ c0⁻¹ • rep H P := by rw [nat_smul]; exact hp0
        have eP1 : P = (g0 * c0) • (c0⁻¹ • rep H P) := by
          rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one]; exact e0
        have hβ0 : β = ty L r (c0⁻¹ • rep H P) :=
          jordanType_smul_eq hJ fl.fdL KL hr hP1 hp1 hgc (by rw [← eP1]; exact hβ) (hty _ hP1 hp1)
        simp only [E, if_neg hgL]; rw [hβ0]; exact gd.2

end DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels
namespace AuxiliaryFieldsFrattini
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N

def ExistsSplitFieldsOfFrattini : Prop := FrattiniAvoidFieldKeepsJointImage → CyclicTotallyRealExtension₂ → AvoidFieldsAndWitnesses → PolarisedDeformation.K.Fl → ∀ (p c : ℕ) [Fact p.Prime] (K Y : Fld) (B₀ : Finset ℕ), 1 < c →
  Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → p ∉ B₀ →
  ∃ (L M : Fld) (σ : Fin c → G), Ext K L Y ∧ Ext K M Y ∧ SplitFieldPair p L M σ B₀ ∧ GalOver (kp L) (kp M)

theorem nonpolarisedFieldsAndLabels_of_frattini (h1 : ExistsDistinctPairPrimes) (h2 : ExistsSplitFieldsOfFrattini) (h3 : ExistsOrbitPlaceLabels) (hx : FrattiniAvoidFieldKeepsJointImage) : NonpolarisedFieldsAndLabels :=
  nonpolarisedFieldsAndLabels_of h1 (h2 hx) h3

end AuxiliaryFieldsFrattini
end DeRhamReciprocity.N.AuxiliaryFieldsPrimesLabels
end
end
section

open LaurentPolynomial

namespace DeRhamReciprocity.N
namespace WeightCombinatoricsAssembly
open DeRhamReciprocity.N.LabelledPlaceCharacter DeRhamReciprocity.N.SymPowerCharacterIdentities DeRhamReciprocity.N.BlockMultiplicityBound DeRhamReciprocity.N.PlaceListBlocks DeRhamReciprocity.N.CharacterSumIdentity

theorem int_sumset_eq_sumset (s t : Multiset ℤ) : PolarisedDeformation.multisetSumset s t = smM s t := rfl
theorem blockWeights_eq (β : Multiset ℕ) : blockWeights₃ β = blockWeightMultiset β := rfl
theorem label_eq_labelledPlaceWeights (s : ℕ) (t : Option (Fin s)) : lab s t = labelledPlaceWeights s t := rfl

theorem chH_symPowerPlaceCharacter (n : ℕ) (b : Bool) : chH (symPowerPlaceCharacter n b) = SymPowerPlaceCharacter₂ n b := by
  cases b
  · simp [symPowerPlaceCharacter, SymPowerPlaceCharacter₂, multisetCharacter_replicate_zero]
  · simp [symPowerPlaceCharacter, SymPowerPlaceCharacter₂, chS, blockWeights_eq]

theorem character_sumset_eq_mul (x y : Multiset ℤ) : chH (PolarisedDeformation.multisetSumset x y) = chH x * chH y := multisetCharacter_sumset x y

theorem lt_two_mul_length_leftPlaceList (n : ℕ) (hn : 1 < n) : n < 2 * (leftPlaceList n).length := by
  have e : (leftPlaceList n).length = ∑ i ∈ Finset.range n, i * (n * (n - i)) := by
    rw [leftPlaceList, List.length_flatMap, ← sum_range_list]
    simp
  have h1 : 1 * (n * (n - 1)) ≤ ∑ i ∈ Finset.range n, i * (n * (n - i)) :=
    Finset.single_le_sum (f := fun i => i * (n * (n - i))) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have h2 : n ≤ n * (n - 1) := Nat.le_mul_of_pos_right n (by omega)
  omega

theorem first (n : ℕ) (β β' : Multiset ℕ) (hs : β.sum = n) (hs' : β'.sum = n) :
    ∃ (ε ε' : Fin (2 * (leftPlaceList n).length) → Bool) (t t' : Fin (2 * (leftPlaceList n).length) → Option (Fin n)),
      ∑ i, PolarisedDeformation.multisetSumset (blockWeights₃ β) (lab n (t' i)) = ∑ i, PolarisedDeformation.multisetSumset (symPowerPlaceCharacter n (ε i)) (lab n (t i)) ∧
      ∑ i, PolarisedDeformation.multisetSumset (blockWeights₃ β') (lab n (t' i)) = ∑ i, PolarisedDeformation.multisetSumset (symPowerPlaceCharacter n (ε' i)) (lab n (t i)) := by
  set c := 2 * (leftPlaceList n).length with hc
  have hA : c = (rightPlaceList n β β' ++ rightPlaceList n β β').length := by
    rw [List.length_append, len_eq n β β' hs hs', hc]; ring
  have hB : c = (leftPlaceList n ++ leftPlaceList n).length := by rw [List.length_append, hc]; ring
  refine ⟨fun i => ((rightPlaceList n β β' ++ rightPlaceList n β β').get (Fin.cast hA i)).1,
    fun i => ((rightPlaceList n β β' ++ rightPlaceList n β β').get (Fin.cast hA i)).2.1,
    fun i => lb n ((rightPlaceList n β β' ++ rightPlaceList n β β').get (Fin.cast hA i)).2.2,
    fun i => lb n ((leftPlaceList n ++ leftPlaceList n).get (Fin.cast hB i)), ?_, ?_⟩
  · apply multisetCharacter_injective
    simp only [map_sum, character_sumset_eq_mul, chH_symPowerPlaceCharacter, label_eq_labelledPlaceWeights, chH_labelledPlaceWeights]
    have e1 := sum_get (leftPlaceList n ++ leftPlaceList n) c hB (fun j => chH (blockWeights₃ β) * labelledPlaceCharacter₂ n (lb n j))
    have e2 := sum_get (rightPlaceList n β β' ++ rightPlaceList n β β') c hA (fun x => SymPowerPlaceCharacter₂ n x.1 * labelledPlaceCharacter₂ n (lb n x.2.2))
    rw [e1, e2]
    simp only [List.map_append, List.sum_append]
    rw [leftPlaceList_sum, rightPlaceList_sum1 n β β' hs hs', blockWeights_eq, main_id n β hs]
  · apply multisetCharacter_injective
    simp only [map_sum, character_sumset_eq_mul, chH_symPowerPlaceCharacter, label_eq_labelledPlaceWeights, chH_labelledPlaceWeights]
    have e1 := sum_get (leftPlaceList n ++ leftPlaceList n) c hB (fun j => chH (blockWeights₃ β') * labelledPlaceCharacter₂ n (lb n j))
    have e2 := sum_get (rightPlaceList n β β' ++ rightPlaceList n β β') c hA (fun x => SymPowerPlaceCharacter₂ n x.2.1 * labelledPlaceCharacter₂ n (lb n x.2.2))
    rw [e1, e2]
    simp only [List.map_append, List.sum_append]
    rw [leftPlaceList_sum, rightPlaceList_sum2 n β β' hs hs', blockWeights_eq, main_id n β' hs']

theorem second (n c : ℕ) (hn : 1 < n) (hc : n < c) (i₀ i₁ : Fin c) (hne : i₀ ≠ i₁) :
    ∃ (ε : Fin c → Bool) (t' : Fin c → Option (Fin n)), ε i₀ = true ∧ ε i₁ = false ∧
      ∑ i, PolarisedDeformation.multisetSumset (Multiset.replicate n 0) (lab n (t' i)) = ∑ i, PolarisedDeformation.multisetSumset (symPowerPlaceCharacter n (ε i)) (lab n none) := by
  have hsub : ({i₀} : Finset (Fin c)) ⊆ Finset.univ.erase i₁ := by
    intro x hx; rw [Finset.mem_singleton] at hx; subst hx; simp [hne]
  have hcard : n ≤ (Finset.univ.erase i₁ : Finset (Fin c)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨S, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq hsub (by simp; omega) hcard
  refine ⟨fun i => decide (i ∈ S), fun i => if i ∈ S then lb n n else none, ?_, ?_, ?_⟩
  · simpa using h1 (Finset.mem_singleton_self i₀)
  · have : i₁ ∉ S := fun h => by simpa using h2 h
    simpa using this
  · apply multisetCharacter_injective
    simp only [map_sum, character_sumset_eq_mul, chH_symPowerPlaceCharacter, label_eq_labelledPlaceWeights, chH_labelledPlaceWeights, multisetCharacter_replicate_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [hi, if_true, decide_true, SymPowerPlaceCharacter₂]
      have := natCast_mul_lamb_lb n n (by omega)
      linear_combination this
    · simp [hi, SymPowerPlaceCharacter₂]

end WeightCombinatoricsAssembly

theorem comb_holds : Comb := by
  intro n hn
  refine ⟨2 * (PlaceListBlocks.leftPlaceList n).length, n, WeightCombinatoricsAssembly.lt_two_mul_length_leftPlaceList n hn, by omega, ?_, ?_⟩
  · intro β β' _ _ hs hs'
    exact WeightCombinatoricsAssembly.first n β β' hs hs'
  · exact WeightCombinatoricsAssembly.second n _ hn (WeightCombinatoricsAssembly.lt_two_mul_length_leftPlaceList n hn)

end DeRhamReciprocity.N

end
section

noncomputable section
namespace DeRhamReciprocity.N
namespace IrreducibleFrameExtension

def FrameAscends : Prop := In → FrUp
def FrameExistsOfAscent : Prop := In → FrUp → FrEx
def AuxiliaryRepExists : Prop := In → FrUp → CrystallineAuxiliaryInduction

theorem frOf_of (h1 : FrameAscends) (h2 : FrameExistsOfAscent) : FrOf := fun i => ⟨h1 i, h2 i (h1 i)⟩
theorem xLoopOf_of (h3 : AuxiliaryRepExists) : XLoopOf := h3

end IrreducibleFrameExtension
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace FrameAscent
variable {p : ℕ} [Fact p.Prime]

theorem comp_mul (j : Qb →+* Ql p) (g h : G) :
    j.comp ((g * h : G) : Qb →+* Qb) = (j.comp (g : Qb →+* Qb)).comp (h : Qb →+* Qb) := by
  ext x; rfl

theorem b_mul {M : Fld} {b : (Qb →+* Ql p) → ℤ} (hw : AutomorphyLifting.X.IsConjugateSymmetricWeights M 0 fun j => {b j}) (j : Qb →+* Ql p) (g m : G)
    (hm : m ∈ Gal M) : b (j.comp ((g * m : G) : Qb →+* Qb)) = b (j.comp (g : Qb →+* Qb)) := by
  rw [comp_mul]
  have h := (hw (j.comp (g : Qb →+* Qb))).1 m hm
  exact Multiset.singleton_inj.mp h

theorem sgn_up {M : Fld} {I : Type} (σ σ' : I → G) (b : (Qb →+* Ql p) → ℤ) (hw : AutomorphyLifting.X.IsConjugateSymmetricWeights M 0 fun j => {b j})
    (hσ : ∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) (h : Sgn σ b) : Sgn σ' b := by
  have e : ∀ (j : Qb →+* Ql p) (i : I), b (j.comp (σ' i : Qb →+* Qb)) = b (j.comp (σ i : Qb →+* Qb)) := by
    intro j i
    have h1 : σ' i = σ i * ((σ i)⁻¹ * σ' i) := by group
    rw [h1]
    exact b_mul hw j _ _ (hσ i)
  refine ⟨fun j => ?_, fun P hP hp => ?_⟩
  · intro i i' hii
    apply h.1 j
    simpa only [e] using hii
  · obtain ⟨j₁, j₂, i₀, h1, h2, h3⟩ := h.2 P hP hp
    exact ⟨j₁, j₂, i₀, h1, h2, fun i hi => by simpa only [e] using h3 i hi⟩

theorem sep_up (hI : In) {L M L' : Fld} {I : Type} (σ σ' : I → G) (A A' : Rep 2 (Ol p)) (i i' : I)
    (hg : GalOver L M) (hr : ∀ i, σ i ∈ Gal L) (hσ : ∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) (hA : IsRep (Gal M) A)
    (hA' : IsRep (Gal M) A') (hL : FiniteDimensional ℚ L') (h : Sep M (cjR (σ i) A) (cjR (σ i') A')) :
    Sep (M ⊔ L') (cjR (σ' i) A) (cjR (σ' i') A') := by
  have h1 := hI.sepCj p L M L' (σ i) (σ i') ((σ i)⁻¹ * σ' i) ((σ i')⁻¹ * σ' i') A A' hg (hr i) (hr i') (hσ i) (hσ i')
    hA hA' hL h
  simpa only [mul_inv_cancel_left] using h1

theorem frame_ascends : IrreducibleFrameExtension.FrameAscends := by
  intro hI p n _ ι K Y r D L M _ σ hr hY hF
  obtain ⟨Z, hZ1, hZ2, hZ3, hZ⟩ := hI.fldUp hI.sharedTransfer.frattiniAvoidField₂ hI.sharedTransfer.avoidFieldsTransfer hI.jordanTypeFirst p n D.c D.s K Y L M r σ D.B₀ D.Ub D.Uw
    hr hF.extL hF.extM hF.splitFieldPair₃ hF.lab hY
  refine ⟨Z, hZ1, hZ2, hZ3, fun Y' L' _ hY' hL' => ?_⟩
  obtain ⟨σ', hσ, hK1, hK2, hfl, hlab⟩ := hZ Y' L' hY' hL'
  have hle : M ≤ M ⊔ L' := le_sup_left
  have hfd : FiniteDimensional ℚ L' := hL'.fd.1.fd
  refine ⟨σ', hσ, ⟨hF.c1, hF.s0, hK1, hK2, hfl, hlab, fun t => ?_, fun i i' t t' h => ?_, ?_, ?_, hF.nod, hF.isPureBlocks⟩⟩
  · obtain ⟨hne, π, hb⟩ := hF.blk t
    obtain ⟨π', hb'⟩ := (hI.blkL hI.crystallineExactWeights₂ hI.sphericalLocalCompatibility₃ hI.transferHypothesis hI.sharedTransfer.jd0 hI.sharedTransfer.jd1 hI.sharedTransfer.relT hI.jordanTypeFirst p ι M
      (D.Ub t) (D.ab t) (D.bb t) (D.Yb t) π hF.splitFieldPair₃.fdM).2 hb (M ⊔ L') hfl.fdM hle
    exact ⟨hne, π', hb'⟩
  · obtain ⟨_, π, hb⟩ := hF.blk t
    obtain ⟨_, π', hb'⟩ := hF.blk t'
    exact sep_up hI σ σ' _ _ i i' hF.splitFieldPair₃.gal hF.splitFieldPair₃.cosetRepresentatives.1 hσ hb.aut.att.1 hb'.aut.att.1 hfd (hF.sep i i' t t' h)
  · exact (hI.chrN hI.chr0 hI.chp hI.sharedTransfer.bc hI.twistDatum₃ hI.sharedTransfer.relT hI.sharedTransfer.avoidFieldsTransfer hI.fl hI.sharedTransfer.win hI.sharedTransfer.brG
      hI.sharedTransfer.brA p ι L M Z (Fin D.c) σ D.B₀ hF.splitFieldPair₃ hF.splitFieldPair₃.twr hZ1 hZ3).2 D.b D.t D.φ hF.chf (M ⊔ L') hfl.fdM hle
  · exact sgn_up σ σ' D.b hF.chf.weightsAdmissible hσ hF.sgn

end FrameAscent

theorem frameAscends_holds : IrreducibleFrameExtension.FrameAscends := FrameAscent.frame_ascends

end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace AuxiliaryRepStatements
variable {p : ℕ} [Fact p.Prime]

structure PolarisedInductionInvariant {d : ℕ} (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (X : Rep d (Ol p)) (u : ℤ) (ν : HodgeTateWeightFamily p)
    (x : Ideal Zb → Multiset ℤ) (κ C : ℤ) {J : Type} {e : J → ℕ} (τ : ∀ l, Rep (e l) (Ol p)) : Prop where
  xp : PolarisedFactorWithMonodromy ι M X u ν x κ τ
  rep : IsRep (Gal M) X
  unr : AutomorphyLifting.UnrAe M X
  bd : ∀ j, ∀ y ∈ ν j, |y| ≤ C

def CrystallineInductionBase : Prop := In → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p)
  (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)),
  Frame ι K Y r D L M σ → (∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l)) →
  ∃ (u : ℤ) (ν : HodgeTateWeightFamily p) (C : ℤ), PolarisedInductionInvariant ι M (c1 (D.φ 0)) u ν (fun _ => {0}) κ C τ

def XStepF : Prop := In → ∀ (p n d : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p)
  (L₀ L M : Fld) [NumberField M] (σ : Fin D.c → G) (t₀ : Fin D.s) (a b : ℤ) (X : Rep d (Ol p)) (u : ℤ) (ν : HodgeTateWeightFamily p)
  (x : Ideal Zb → Multiset ℤ) (κ C : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)),
  0 < d → IsRep (Gal K) r → FiniteDimensional ℚ Y → Frame ι K Y r D L M σ → IsAvoidField L₀ Y' → (L = L₀ ∨ Ext L₀ L Y') → a ≠ b →
  a + b = 1 → (∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l)) → PolarisedInductionInvariant ι M X u ν x κ C τ →
  ∃ (L' : Fld) (_ : NumberField (M ⊔ L' : Fld)) (σ' : Fin D.c → G) (Yn : Rep 2 (Ol p)) (πn : Cusp (M ⊔ L' : Fld) (Fin 2)),
    L ≤ L' ∧ Ext L₀ L' Y' ∧ (∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) ∧ Frame ι K Y r D L' (M ⊔ L') σ' ∧
    Blk ι (M ⊔ L') D.B₀ (D.Uw t₀) 1 (fun _ => a) (fun _ => b) Yn πn ∧ (∀ P ∈ D.Uw t₀, (p : Zb) ∉ P) ∧
    PolarisedInductionInvariant ι (M ⊔ L') X u ν x κ C τ ∧ Dens (M ⊔ L') Yn X ∧ (∀ l, Dens (M ⊔ L') Yn (tn (τ l) X)) ∧
    ∀ l, IsRep (Gal (M ⊔ L')) (τ l) ∧ AutomorphyLifting.UnrAe (M ⊔ L') (τ l)

def XStepA : Prop := In → ∀ (p d k : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (B₀ : Finset ℕ)
  (U : Set (Ideal Zb)) (a b : ℤ) (Yn : Rep 2 (Ol p)) (πn : Cusp M (Fin 2)) (X : Rep d (Ol p)) (u : ℤ) (ν : HodgeTateWeightFamily p)
  (x : Ideal Zb → Multiset ℤ) (κ C : ℤ) (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)),
  Fd M → 0 < d → Blk ι M B₀ U 1 (fun _ => a) (fun _ => b) Yn πn → (∀ P ∈ U, (p : Zb) ∉ P) → a ≠ b → a + b = 1 →
  2 * C + |κ| < |a - b| → PolarisedInductionInvariant ι M X u ν x κ C τ → Dens M Yn X → (∀ l, Dens M Yn (tn (τ l) X)) →
  (∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l)) →
  ∃ (S : Rep (k + 1) (Ol p)) (u' : ℤ) (ν' : HodgeTateWeightFamily p) (C' : ℤ), IsSym k (Gal M) Yn S ∧
    PolarisedInductionInvariant ι M (tn X S) u' ν' (fun Q => multisetSumset (x Q) (symPowerCharacterAtPlace U k Q)) κ C' τ

end AuxiliaryRepStatements
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open AuxiliaryRepStatements
namespace AuxiliaryRepBase
variable {p : ℕ} [Fact p.Prime]

theorem gal_anti' {A B : Fld} (h : A ≤ B) : Gal B ≤ Gal A := by
  intro g hg
  have hg' : g ∈ IntermediateField.fixingSubgroup B := hg
  show g ∈ IntermediateField.fixingSubgroup A
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg' ⊢
  exact fun x hx => hg' x (h hx)

theorem c1_one {θ : G → (Ol p)ˣ} {g : G} (h : θ g = 1) : (c1 θ) g = 1 := by
  apply Units.ext
  ext i j
  fin_cases i; fin_cases j
  simp [c1, TensorProductLifting.dg, h]

theorem spans_on {N N' : ℕ} (S : Set G) (ρ : Rep N (Ql p)) (ρ' : Rep N' (Ql p)) (s : Fin N' ≃ Fin N)
    (hs : ∀ g ∈ S, (ρ g).val = Matrix.reindex s s (ρ' g).val) (h : Spans S ρ') : Spans S ρ := by
  unfold Spans at h ⊢
  let f := Matrix.reindexLinearEquiv (Ql p) (Ql p) s s
  have e : ((fun g => ((ρ g : Matrix (Fin N) (Fin N) (Ql p)))) '' S) =
      f '' ((fun g => ((ρ' g : Matrix (Fin N') (Fin N') (Ql p)))) '' S) := by
    rw [Set.image_image]
    refine Set.image_congr fun g hg => ?_
    simp only [f, Matrix.coe_reindexLinearEquiv]
    exact hs g hg
  rw [e, show (⇑f) = ⇑(f : Matrix (Fin N') (Fin N') (Ql p) →ₗ[Ql p] Matrix (Fin N) (Fin N) (Ql p)) from rfl,
    Submodule.span_image, h, Submodule.map_top]
  exact LinearEquiv.range f

theorem finProdFinEquiv_symm_mul_one {m : ℕ} (i : Fin (m * 1)) : finProdFinEquiv.symm i = (Fin.cast (mul_one m) i, 0) := by
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  ext
  simp [finProdFinEquiv_symm_apply, Fin.coe_divNat]

theorem dn1 {m : ℕ} (i : Fin (m * 1)) : i.divNat = Fin.cast (mul_one m) i := by
  ext; simp [Fin.coe_divNat]

theorem mn1 {m : ℕ} (i : Fin (m * 1)) : i.modNat = 0 := Subsingleton.elim _ _

theorem generic_tensor_of_eq_one {m : ℕ} (r : Rep m (Ol p)) (w : Rep 1 (Ol p)) (g : G) (h : w g = 1) :
    (gen (tn r w) g).val = Matrix.reindex (finCongr (mul_one m)).symm (finCongr (mul_one m)).symm (gen r g).val := by
  ext i j
  simp [gen, tn, h, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.GeneralLinearGroup.kronecker,
    Matrix.kroneckerMap_apply, dn1, mn1, finCongr_apply]

theorem spans_one (S : Set G) (w : Rep 1 (Ql p)) (g₀ : G) (h₀ : g₀ ∈ S) (h : w g₀ = 1) : Spans S w := by
  unfold Spans
  rw [eq_top_iff]
  intro A _
  have hA : A = A 0 0 • (1 : Matrix (Fin 1) (Fin 1) (Ql p)) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hA]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨g₀, h₀, ?_⟩)
  simp [h]

theorem xBase : CrystallineInductionBase := by
  intro hI p n _ ι K Y r D L M _ σ κ J _ e τ hF hτ
  have hc := hF.chf
  obtain ⟨χ, hA, hS⟩ := hc.aut 0
  have hθ : ∀ g ∈ Gal M, D.φ 0 g = 1 := hc.zero
  have hrep : IsRep (Gal M) (c1 (D.φ 0)) := hA.att.1
  have hfd : FiniteDimensional ℚ M := hF.splitFieldPair₃.fdM.1.fd
  have hP : IsPrd (Gal M) (D.φ 0) (Fin.elim0 : Fin 0 → Rep 2 (Ol p)) (Fin.elim0 : Fin 0 → ℕ)
      (Equiv.ofUnique (Fin 1) ((t : Fin 0) → Fin ((Fin.elim0 : Fin 0 → ℕ) t + 1))) (c1 (D.φ 0)) := by
    intro g _ u v
    fin_cases u; fin_cases v
    simp [c1, TensorProductLifting.dg]
  refine ⟨0, _, 0, ⟨⟨⟨χ, hA, hS⟩, hc.pcr 0, ?_, ?_, ?_, ?_⟩, hrep, ⟨∅, fun P _ _ g hg => c1_one (hθ g (Subgroup.mem_inf.mp hg).2)⟩, ?_⟩⟩
  · intro N hMN _
    have h1 : (1 : G) ∈ CyclotomicTowerGalois p N := by
      first
        | exact ⟨one_mem _, map_one _⟩
        | exact ⟨one_mem _, by
            simp [eps]
            rw [show AlgEquiv.toRingEquiv (1 : G) = (1 : Qb ≃+* Qb) from rfl, map_one]
            (try simp)⟩
    exact spans_one _ _ 1 h1 (by simp [gen, c1_one (hθ 1 (one_mem _))])
  · intro j x hx y hy hxy
    simp only [Multiset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  · intro Q hQ hpQ
    have h4 := (hI.jordanTypeHypothesis hI.jordanTypeFirst hI.lefschetzClebschGordan p M Q hfd hQ hpQ).2.2.2 0 1 (D.φ 0) Fin.elim0 Fin.elim0
      (Equiv.ofUnique (Fin 1) ((t : Fin 0) → Fin ((Fin.elim0 : Fin 0 → ℕ) t + 1))) (c1 (D.φ 0))
      (Fin.elim0 : Fin 0 → Set (Ideal Zb)) hrep (fun t => t.elim0) hrep hP (fun t => t.elim0)
    simpa [wz, characterListProd] using h4
  · intro l N hMN _ h
    exact spans_on _ _ _ _ (fun g hg => generic_tensor_of_eq_one (τ l) _ g (c1_one (hθ g (gal_anti' hMN hg.1)))) h
  · intro j y hy
    simp at hy
    simp [hy]

end AuxiliaryRepBase
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open AuxiliaryRepStatements
namespace AuxiliaryRepIteration
variable {p : ℕ} [Fact p.Prime]

theorem sumset_comm_int (s t : Multiset ℤ) : multisetSumset s t = multisetSumset t s := by
  simp only [multisetSumset]
  rw [Multiset.bind_map_comm]
  exact Multiset.bind_congr fun b _ => Multiset.map_congr rfl fun a _ => add_comm _ _

theorem gal_anti {A B : Fld} (h : A ≤ B) : Gal B ≤ Gal A := by
  intro g hg
  have hg' : g ∈ IntermediateField.fixingSubgroup B := hg
  show g ∈ IntermediateField.fixingSubgroup A
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg' ⊢
  exact fun x hx => hg' x (h hx)

theorem frame_eq {n : ℕ} {ι : Ql p ≃+* ℂ} {K Y : Fld} {r : Rep n (Ol p)} {D : CrystallineFrameParameters p} {L M M' : Fld} [NumberField M]
    [NumberField M'] {σ : Fin D.c → G} (h : M = M') (hF : Frame ι K Y r D L M σ) : Frame ι K Y r D L M' σ := by
  subst h; exact hF

theorem xi_eq {d : ℕ} {ι : Ql p ≃+* ℂ} {M M' : Fld} [NumberField M] [NumberField M'] {X : Rep d (Ol p)} {u : ℤ}
    {ν : HodgeTateWeightFamily p} {x : Ideal Zb → Multiset ℤ} {κ C : ℤ} {J : Type} {e : J → ℕ} {τ : ∀ l, Rep (e l) (Ol p)} (h : M = M')
    (hX : PolarisedInductionInvariant ι M X u ν x κ C τ) : PolarisedInductionInvariant ι M' X u ν x κ C τ := by
  subst h; exact hX

def PartialFactorCondition (ι : Ql p ≃+* ℂ) {n : ℕ} (K Y Y' : Fld) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p) (L M : Fld) (σ : Fin D.c → G) (κ : ℤ)
    {J : Type} {e : J → ℕ} (τ : ∀ l, Rep (e l) (Ol p)) (m : ℕ) (tf : Fin m → Fin D.s) (k : Fin m → ℕ) : Prop :=
  ∃ (L₁ : Fld) (_ : NumberField (M ⊔ L₁ : Fld)) (σ₁ : Fin D.c → G) (d : ℕ) (X : Rep d (Ol p)) (u : ℤ) (ν : HodgeTateWeightFamily p) (C : ℤ),
    ((L₁ = L ∧ m = 0) ∨ Ext L L₁ Y') ∧ (∀ i, (σ i)⁻¹ * σ₁ i ∈ Gal M) ∧ Frame ι K Y r D L₁ (M ⊔ L₁) σ₁ ∧
    d = ∏ t, (k t + 1) ∧ PolarisedInductionInvariant ι (M ⊔ L₁) X u ν (wz (fun t => D.Uw (tf t)) k) κ C τ ∧
    ∀ l, IsRep (Gal (M ⊔ L₁)) (τ l) ∧ AutomorphyLifting.UnrAe (M ⊔ L₁) (τ l)

theorem st_zero (hI : In) (hB : CrystallineInductionBase) {n : ℕ} {ι : Ql p ≃+* ℂ} {K Y Y' : Fld} {r : Rep n (Ol p)} {D : CrystallineFrameParameters p}
    {L M : Fld} [NumberField M] {σ : Fin D.c → G} {κ : ℤ} {J : Type} [Fintype J] {e : J → ℕ}
    {τ : ∀ l, Rep (e l) (Ol p)} (hF : Frame ι K Y r D L M σ) (hτ : ∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l))
    (tf : Fin 0 → Fin D.s) (k : Fin 0 → ℕ) : PartialFactorCondition ι K Y Y' r D L M σ κ τ 0 tf k := by
  have hML : M ⊔ L = M := sup_eq_left.mpr hF.splitFieldPair₃.gal.1
  have : NumberField (M ⊔ L : Fld) := by rw [hML]; infer_instance
  obtain ⟨u, ν, C, hX⟩ := hB hI p n ι K Y r D L M σ κ J e τ hF hτ
  have hw : wz (fun t => D.Uw (tf t)) k = fun _ => {0} := by
    funext Q; simp [wz, characterListProd]
  refine ⟨L, inferInstance, σ, 1, c1 (D.φ 0), u, ν, C, Or.inl ⟨rfl, rfl⟩, fun i => by simp [(Gal M).one_mem],
    frame_eq hML.symm hF, by simp, ?_, fun l => by rw [hML]; exact hτ l⟩
  rw [hw]; exact xi_eq hML.symm hX

theorem st_succ (hI : In) (hSF : XStepF) (hSA : XStepA) {n : ℕ} {ι : Ql p ≃+* ℂ} {K Y Y' : Fld} {r : Rep n (Ol p)}
    {D : CrystallineFrameParameters p} {L M : Fld} [NumberField M] {σ : Fin D.c → G} {κ : ℤ} {J : Type} [Fintype J] {e : J → ℕ}
    {τ : ∀ l, Rep (e l) (Ol p)} (hr : IsRep (Gal K) r) (hY : FiniteDimensional ℚ Y) (hY' : IsAvoidField L Y') {m : ℕ}
    (tf : Fin (m + 1) → Fin D.s) (k : Fin (m + 1) → ℕ) (h : PartialFactorCondition ι K Y Y' r D L M σ κ τ m (Fin.tail tf) (Fin.tail k)) :
    PartialFactorCondition ι K Y Y' r D L M σ κ τ (m + 1) tf k := by
  obtain ⟨L₁, i₁, σ₁, d, X, u, ν, C, hL₁, hσ₁, hF₁, hd, hX, hτ₁⟩ := h
  have hq0 : 0 ≤ |C| := abs_nonneg C
  have hd0 : 0 < d := hd ▸ Finset.prod_pos fun t _ => Nat.succ_pos _
  have hk0 : 0 ≤ |κ| := abs_nonneg κ
  have hC : C ≤ |C| := le_abs_self C
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = 2 * |C| + |κ| + 1 := ⟨_, rfl⟩
  have hab : -q ≠ q + 1 := by intro h; linarith
  have hsum : -q + (q + 1) = 1 := by ring
  have hgap : 2 * C + |κ| < |-q - (q + 1)| := by
    rw [show -q - (q + 1) = -(2 * q + 1) by ring, abs_neg, abs_of_pos (show (0 : ℤ) < 2 * q + 1 by linarith)]; linarith
  obtain ⟨L₂, i₂, σ₂, Yn, πn, hle, hE, hσ₂, hF₂, hBl, hU, hX₂, hD1, hD2, hτ₂⟩ :=
    hSF hI p n d ι K Y Y' r D L L₁ (M ⊔ L₁) σ₁ (tf 0) (-q) (q + 1) X u ν (wz (fun t => D.Uw (Fin.tail tf t)) (Fin.tail k))
      κ C J e τ hd0 hr hY hF₁ hY' (hL₁.imp And.left id) hab hsum hτ₁ hX
  obtain ⟨S, u', ν', C', -, hX'⟩ := hSA hI p d (k 0) ι (M ⊔ L₁ ⊔ L₂) D.B₀ (D.Uw (tf 0)) (-q) (q + 1) Yn πn X u ν _ κ C J
    e τ hF₂.splitFieldPair₃.fdM hd0 hBl hU hab hsum hgap hX₂ hD1 hD2 hτ₂
  have hM : M ⊔ L₁ ⊔ L₂ = M ⊔ L₂ := by rw [sup_assoc, sup_eq_right.mpr hle]
  have : NumberField (M ⊔ L₂ : Fld) := by rw [← hM]; exact i₂
  have hw : (fun Q => multisetSumset (wz (fun t => D.Uw (Fin.tail tf t)) (Fin.tail k) Q) (symPowerCharacterAtPlace (D.Uw (tf 0)) (k 0) Q)) =
      wz (fun t => D.Uw (tf t)) k := by
    funext Q
    rw [sumset_comm_int]
    simp only [wz, characterListProd, List.ofFn_succ, List.foldr_cons, Fin.tail]
  refine ⟨L₂, inferInstance, σ₂, d * (k 0 + 1), tn X S, u', ν', C', Or.inr hE, fun i => ?_, frame_eq hM hF₂, ?_, ?_,
    fun l => by rw [← hM]; exact hτ₂ l⟩
  · have h1 := gal_anti (le_sup_left : M ≤ M ⊔ L₁) (hσ₂ i)
    have h2 : (σ i)⁻¹ * σ₂ i = ((σ i)⁻¹ * σ₁ i) * ((σ₁ i)⁻¹ * σ₂ i) := by group
    rw [h2]; exact mul_mem (hσ₁ i) h1
  · rw [hd, Fin.prod_univ_succ, mul_comm]; rfl
  · rw [← hw]; exact xi_eq hM hX'

theorem auxiliaryRepExists_of_base_and_steps (hB : CrystallineInductionBase) (hSF : XStepF) (hSA : XStepA) : IrreducibleFrameExtension.AuxiliaryRepExists := by
  intro hI _ p n _ ι K Y Y' r D L M _ σ κ J _ e τ hr hY hF hY' hτ
  have key : ∀ m (tf : Fin m → Fin D.s) (k : Fin m → ℕ), PartialFactorCondition ι K Y Y' r D L M σ κ τ m tf k := by
    intro m
    induction m with
    | zero => intro tf k; exact st_zero hI hB hF hτ tf k
    | succ m ih => intro tf k; exact st_succ hI hSF hSA hr hY hY' tf k (ih _ _)
  obtain ⟨L₁, i₁, σ₁, d, X, u, ν, C, hL, hσ, hF₁, hd, hX, -⟩ := key D.s id (kw D.s)
  have hE : Ext L L₁ Y' := by
    rcases hL with ⟨-, h0⟩ | h
    · exact absurd h0 (Nat.pos_iff_ne_zero.mp hF.s0)
    · exact h
  exact ⟨L₁, i₁, σ₁, d, X, u, ν, hE, hσ, hF₁, hd, hX.xp⟩

end AuxiliaryRepIteration
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace SymPowerWeightBounds

theorem mem_sumset_iff₃ {s t : Multiset ℤ} {z : ℤ} : z ∈ multisetSumset s t ↔ ∃ x ∈ s, ∃ y ∈ t, z = x + y := by
  simp only [multisetSumset, Multiset.mem_bind, Multiset.mem_map]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨x, hx, y, hy, h.symm⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨x, hx, y, hy, h.symm⟩

theorem exists_eq_of_mem_symmetricPowerWeights {k : ℕ} {a b y : ℤ} (h : y ∈ symPowerWeights k a b) : ∃ i : ℕ, i ≤ k ∧ y = ((k : ℤ) - i) * a + i * b := by
  simp only [symPowerWeights, Multiset.mem_map, Multiset.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, by omega, rfl⟩

theorem abs_sub_le_of_mem_symmetricPowerWeights {k : ℕ} {a b y y' : ℤ} (hy : y ∈ symPowerWeights k a b) (hy' : y' ∈ symPowerWeights k a b) (hne : y ≠ y') :
    |a - b| ≤ |y - y'| := by
  obtain ⟨i, -, rfl⟩ := exists_eq_of_mem_symmetricPowerWeights hy
  obtain ⟨i', -, rfl⟩ := exists_eq_of_mem_symmetricPowerWeights hy'
  have e : ((k : ℤ) - i) * a + i * b - (((k : ℤ) - i') * a + i' * b) = ((i' : ℤ) - i) * (a - b) := by ring
  rw [e, abs_mul]
  have hii : (i' : ℤ) - i ≠ 0 := fun h => hne (by rw [sub_eq_zero.mp h])
  have h1 : 1 ≤ |(i' : ℤ) - i| := Int.one_le_abs hii
  nlinarith [abs_nonneg (a - b)]

theorem abs_le_of_mem_symmetricPowerWeights {k : ℕ} {a b y : ℤ} (hy : y ∈ symPowerWeights k a b) : |y| ≤ k * (|a| + |b|) := by
  obtain ⟨i, hi, rfl⟩ := exists_eq_of_mem_symmetricPowerWeights hy
  have h1 : (0 : ℤ) ≤ (k : ℤ) - i := by omega
  have h0 : (0 : ℤ) ≤ (i : ℤ) := by positivity
  have h2 : (i : ℤ) ≤ k := by exact_mod_cast hi
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg a, abs_nonneg b, neg_abs_le a, neg_abs_le b, le_abs_self a, le_abs_self b]

theorem nodup_symmetricPowerWeights {k : ℕ} {a b : ℤ} (hab : a ≠ b) : (symPowerWeights k a b).Nodup := by
  unfold symPowerWeights
  refine Multiset.Nodup.map (fun i j h => ?_) (Multiset.nodup_range _)
  beta_reduce at h
  have e : ((j : ℤ) - i) * (a - b) = ((k : ℤ) - i) * a + i * b - (((k : ℤ) - j) * a + j * b) := by ring
  rw [h, sub_self] at e
  rcases mul_eq_zero.mp e with h1 | h1
  · have : (i : ℤ) = j := by linarith
    exact_mod_cast this
  · exact absurd (sub_eq_zero.mp h1) hab

theorem nodup_sumset₂ {s t : Multiset ℤ} (hs : s.Nodup) (ht : t.Nodup)
    (h : ∀ x ∈ s, ∀ x' ∈ s, ∀ y ∈ t, ∀ y' ∈ t, x + y = x' + y' → y = y') : (multisetSumset s t).Nodup := by
  unfold multisetSumset
  rw [Multiset.nodup_bind]
  refine ⟨fun x _ => ht.map (add_right_injective x), hs.pairwise fun x hx x' hx' hne => ?_⟩
  simp only [Function.onFun]
  rw [Multiset.disjoint_left]
  intro z hz hz'
  rw [Multiset.mem_map] at hz hz'
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨y', hy', e⟩ := hz'
  have := h x hx x' hx' y hy y' hy' e.symm
  subst this
  exact hne (by linarith)

theorem sep_eq {C κ a b : ℤ} {k : ℕ} {s : Multiset ℤ} (hbd : ∀ y ∈ s, |y| ≤ C) (hC : 2 * C + |κ| < |a - b|) :
    ∀ x ∈ s, ∀ x' ∈ s, ∀ y ∈ symPowerWeights k a b, ∀ y' ∈ symPowerWeights k a b, x + y = x' + y' → y = y' := by
  intro x hx x' hx' y hy y' hy' e
  by_contra hne
  have h1 := abs_sub_le_of_mem_symmetricPowerWeights hy hy' hne
  have hx1 := abs_le.mp (hbd x hx)
  have hx2 := abs_le.mp (hbd x' hx')
  have h2 : |y - y'| ≤ 2 * C := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [abs_nonneg κ]

theorem gap_sum {C κ a b : ℤ} {k : ℕ} {s : Multiset ℤ} (hbd : ∀ y ∈ s, |y| ≤ C)
    (hg : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → κ < |x - y|) (hC : 2 * C + |κ| < |a - b|) :
    ∀ z ∈ multisetSumset s (symPowerWeights k a b), ∀ z' ∈ multisetSumset s (symPowerWeights k a b), z ≠ z' → κ < |z - z'| := by
  intro z hz z' hz' hne
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sumset_iff₃.mp hz
  obtain ⟨x', hx', y', hy', rfl⟩ := mem_sumset_iff₃.mp hz'
  by_cases hyy : y = y'
  · subst hyy
    have hxx : x ≠ x' := fun h => hne (by rw [h])
    have := hg x hx x' hx' hxx
    have e : x + y - (x' + y) = x - x' := by ring
    rwa [e]
  · have h1 := abs_sub_le_of_mem_symmetricPowerWeights hy hy' hyy
    have hx1 := abs_le.mp (hbd x hx)
    have hx2 := abs_le.mp (hbd x' hx')
    by_contra hlt
    push_neg at hlt
    have hk := le_abs_self κ
    have hz2 := abs_le.mp (hlt.trans hk)
    have h2 : |y - y'| ≤ 2 * C + |κ| := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

theorem bd_sum {C a b : ℤ} {k : ℕ} {s : Multiset ℤ} (hbd : ∀ y ∈ s, |y| ≤ C) :
    ∀ z ∈ multisetSumset s (symPowerWeights k a b), |z| ≤ C + k * (|a| + |b|) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sumset_iff₃.mp hz
  have h1 := abs_le.mp (hbd x hx)
  have h2 := abs_le.mp (abs_le_of_mem_symmetricPowerWeights hy)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem blockWeights_replicate_one₂ (m : ℕ) : blockWeights₃ (Multiset.replicate m 1) = Multiset.replicate m 0 := by
  induction m with
  | zero => simp [blockWeights₃]
  | succ m ih =>
    rw [Multiset.replicate_succ, Multiset.replicate_succ, ← ih]
    simp [blockWeights₃]

end SymPowerWeightBounds
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace UntensorStages

structure Fil (M : Fld) (p : ℕ) [Fact p.Prime] where
  a : ℕ
  A : Rep a (Ol p)
  u : ℤ
  w : ℤ
  ν : HodgeTateWeightFamily p
  β : W0.C M

variable {p n : ℕ} [Fact p.Prime]

structure FilB (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (μ : HodgeTateWeightFamily p) (M : Fld) [NumberField M] {I : Type} [Fintype I]
    (σ : I → G) (f : Fil M p) : Prop where
  pos : 0 < f.a
  aut : ∃ α : Cusp M (Fin f.a), Aut M ι f.u f.ν f.A α ∧ IsSphericalOverP p α
  str : IsStronglyCyclotomicIrreducible M f.A
  fr : TensorPreservesIrreducible M f.A r
  sw : ConjugateWeightSumEq ι n μ f.w
  mt : RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {f.β} (f.w + f.u) (gen (tn r f.A))
  alg : RegularReciprocity.World.Alg (W := W0) {f.β} (f.w + f.u)
  reg : RegularReciprocity.World.Reg (W := W0) {f.β}
  sph : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → W0.sph f.β P
  sum : ∀ j : Qb →+* Ql p, ∑ i, W0.inf f.β ((ι.toRingHom.comp j).comp (σ i : Qb →+* Qb)) =
      (∑ i, multisetSumset (μ j) (f.ν (j.comp (σ i : Qb →+* Qb)))).map fun m : ℤ => ((f.w + f.u : ℤ) : ℂ) / 2 - m

structure UntensoringStage (ι : Ql p ≃+* ℂ) (K Y : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p) (t : ℕ) (L M : Fld)
    [NumberField M] (σ : Fin D.c → G) (f : Fin t → Fil M p) : Prop where
  fr : Frame ι K Y r D L M σ
  fil : ∀ j, FilB ι r μ M σ (f j)
  free0 : ∀ i j : Fin t, i.val = 0 → i ≠ j → TensorPreservesIrreducible M (f j).A (tn r (f i).A)
  free : ∀ i j : Fin t, i < j → TensorPreservesIrreducible M (f j).A (f i).A
  nd0 : ∀ i j : Fin t, i.val = 0 → i ≠ j → ∀ e : Qb →+* ℂ,
    (multisetSumset (W0.inf (f i).β e) (((f j).ν (ι.symm.toRingHom.comp e)).map fun m : ℤ => ((f j).u : ℂ) / 2 - m)).Nodup
  nd : ∀ i j : Fin t, i < j → ∀ e, (multisetSumset ((f i).ν e) ((f j).ν e)).Nodup

def IuY : Prop := SharedTransferHypotheses → ∀ (p n : ℕ) [Fact p.Prime] (K Y : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)), 1 < n → Fd K →
  IsAvoidField K Y → IsRep (Gal K) r → AutomorphyLifting.UnrAe K r → IsPotCrystallineWithWeights K μ r → DworkFamily.IsRegularHodgeTate n μ → IsIrreducibleOnCyclotomicTower K r →
  ∃ Y₀ : Fld, IsAvoidField K Y₀ ∧ IrreducibleRepHypotheses K Y₀ μ r ∧ ∀ L : Fld, Ext K L Y₀ → Ext K L Y

def UntensoringStep : Prop := In → FrUp → One → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (D : CrystallineFrameParameters p) (t : ℕ) (L M : Fld) [NumberField M] (σ : Fin D.c → G) (f : Fin t → Fil M p),
  IrreducibleRepHypotheses K Y μ r → UntensoringStage ι K Y μ r D t L M σ f →
  ∃ (L' M' : Fld) (_ : NumberField M') (σ' : Fin D.c → G) (f' : Fin (t + 1) → Fil M' p),
    UntensoringStage ι K Y μ r D (t + 1) L' M' σ' f' ∧ ∀ h : 0 < t, (f' ⟨0, by omega⟩).a = (f ⟨0, h⟩).a

def UntensoringConclusion : Prop := In → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (D : CrystallineFrameParameters p) (t : ℕ) (L M : Fld) [NumberField M] (σ : Fin D.c → G) (f : Fin t → Fil M p),
  IrreducibleRepHypotheses K Y μ r → UntensoringStage ι K Y μ r D t L M σ f → (h : 0 < t) →
  (f ⟨0, h⟩).a ^ 2 * (n * (f ⟨0, h⟩).a ^ 2) ^ 2 + 1 < t →
  ∃ (e : ℤ) (s : W0.C M), AutW potCrystallineLocalTheory False M ι e μ r s

theorem untensoringStage_zero {ι : Ql p ≃+* ℂ} {K Y : Fld} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {D : CrystallineFrameParameters p} {L M : Fld} [NumberField M]
    {σ : Fin D.c → G} (h : Frame ι K Y r D L M σ) : UntensoringStage ι K Y μ r D 0 L M σ (fun j => j.elim0) :=
  ⟨h, fun j => j.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem stages (hS : UntensoringStep) (I : In) (hU : FrUp) (hO : One) {ι : Ql p ≃+* ℂ} {K Y : Fld} {μ : HodgeTateWeightFamily p}
    {r : Rep n (Ol p)} {D : CrystallineFrameParameters p} {L M : Fld} [NumberField M] {σ : Fin D.c → G} (H : IrreducibleRepHypotheses K Y μ r)
    (hF : Frame ι K Y r D L M σ) :
    ∃ m₀ : ℕ, ∀ k : ℕ, ∃ (L' M' : Fld) (_ : NumberField M') (σ' : Fin D.c → G) (f : Fin (k + 1) → Fil M' p),
      UntensoringStage ι K Y μ r D (k + 1) L' M' σ' f ∧ (f ⟨0, by omega⟩).a = m₀ := by
  obtain ⟨L₁, M₁, i₁, σ₁, f₁, h₁, -⟩ := hS I hU hO p n ι K Y μ r D 0 L M σ _ H (untensoringStage_zero hF)
  refine ⟨(f₁ ⟨0, by omega⟩).a, fun k => ?_⟩
  induction k with
  | zero => exact ⟨L₁, M₁, i₁, σ₁, f₁, h₁, rfl⟩
  | succ k ih =>
    obtain ⟨L₂, M₂, i₂, σ₂, f₂, h₂, e₂⟩ := ih
    obtain ⟨L₃, M₃, i₃, σ₃, f₃, h₃, e₃⟩ := hS I hU hO p n ι K Y μ r D (k + 1) L₂ M₂ σ₂ f₂ H h₂
    exact ⟨L₃, M₃, i₃, σ₃, f₃, h₃, (e₃ (by omega)).trans e₂⟩

theorem potentialAutomorphyOf_of_parts (hY : IuY) (hS : UntensoringStep) (hE : UntensoringConclusion) : PotentialAutomorphyOf := by
  intro I hU hX hO p n _ ι K Y μ r h1 hK hMu hav hr hu hpcr hreg hirr
  obtain ⟨Y₀, hav₀, H, hext⟩ := hY I.sharedTransfer p n K Y μ r h1 hK hav hr hu hpcr hreg hirr
  obtain ⟨D, L, M, iM, σ, hF⟩ := hX p n ι K Y₀ r h1 hK hMu hav₀ hr hu
  obtain ⟨m₀, hk⟩ := stages hS I hU hO H hF
  obtain ⟨L', M', i', σ', f, hs, e⟩ := hk (m₀ ^ 2 * (n * m₀ ^ 2) ^ 2 + 1)
  obtain ⟨e', s, hs'⟩ := hE I p n ι K Y₀ μ r D _ L' M' σ' f H hs (by omega) (by rw [e]; omega)
  exact ⟨M', e', s, hext M' hs.fr.extM, hs'⟩

end UntensorStages
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace FillerWeightSums

variable {p : ℕ} [Fact p.Prime]

theorem gal_le_of {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := fun _ hg x => hg ⟨x.1, h x.2⟩

theorem chain_le' {K L : Fld} (h : Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => exact ih.trans h2.1

theorem rep_mono {n : ℕ} {K M : Fld} (h : K ≤ M) {r : Rep n (Ol p)} (hr : IsRep (Gal K) r) : IsRep (Gal M) r :=
  ⟨fun a ha b hb => hr.1 a (gal_le_of h ha) b (gal_le_of h hb), hr.2.mono fun _ hx => gal_le_of h hx⟩

theorem unr_mono {n : ℕ} {K M : Fld} (h : K ≤ M) {r : Rep n (Ol p)} (hr : AutomorphyLifting.UnrAe K r) : AutomorphyLifting.UnrAe M r := by
  obtain ⟨B, hB⟩ := hr
  refine ⟨B, fun P hP ho g hg => hB P hP ho g ?_⟩
  rw [Subgroup.mem_inf] at hg ⊢
  exact ⟨hg.1, gal_le_of h hg.2⟩

theorem strIrr_of (T : SharedTransferHypotheses) {m : ℕ} {M : Fld} (hm : 0 < m) {A : Rep m (Ol p)} (hA : IsRep (Gal M) A)
    (h : IsStronglyCyclotomicIrreducible M A) : StrIrr M A := fun K' hK' hf =>
  (T.spanT p m m K' A A A hm hf (rep_mono hK' hA) (rep_mono hK' hA) (rep_mono hK' hA)).2.2.2 (h K' hK' hf)

theorem fil_a (T : SharedTransferHypotheses) {M : Fld} [NumberField M] (hMd : Fd M) {ι : Ql p ≃+* ℂ} {a : ℕ} {A : Rep a (Ol p)}
    {u : ℤ} {ν : HodgeTateWeightFamily p} (hpos : 0 < a) (h : ∃ α : Cusp M (Fin a), Aut M ι u ν A α ∧ IsSphericalOverP p α) :
    ∃ α' : W0.C M, IsRep (Gal M) A ∧ AutomorphyLifting.UnrAe M A ∧ RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {α'} u (gen A) ∧
      RegularReciprocity.World.WtI (W := W0) ι {α'} u ν ∧ (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → W0.sph α' P) ∧
      RegularReciprocity.World.IsPolarisedIf (W := W0) False {α'} := by
  obtain ⟨α, ha, hs⟩ := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := F.AutomorphyTransferEquivalence.fwd T.win.laws T.brG T.brA ι M u ν A α hpos hMd ha
  exact ⟨_, h1, h2, h3, h4, fun P hP hpP => h5 P (hs P hP hpP) _ (Multiset.mem_singleton_self _), fun h => h.elim⟩

theorem conjugateWeightSumEq_unique {ι : Ql p ≃+* ℂ} {n : ℕ} (hn : 0 < n) {μ : HodgeTateWeightFamily p} {w w' : ℤ} (h : ConjugateWeightSumEq ι n μ w)
    (h' : ConjugateWeightSumEq ι n μ w') : w = w' := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  let j : Qb →+* Ql p := ι.symm.toRingHom.comp φ
  let j' : Qb →+* Ql p := ι.symm.toRingHom.comp ((starRingEnd ℂ).comp φ)
  have hc : ∀ x, ι (j' x) = star (ι (j x)) := fun x => by
    simp [j, j']
  have e1 := h j j' hc
  have e2 := h' j j' hc
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  exact mul_left_cancel₀ hn' (e1.trans e2.symm)

theorem sum_sumset_right {A I : Type} [Add A] (S : Finset I) (s : Multiset A) (t : I → Multiset A) :
    ∑ i ∈ S, multisetSumset s (t i) = multisetSumset s (∑ i ∈ S, t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [multisetSumset]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
    unfold multisetSumset
    rw [← Multiset.bind_add]
    congr 1
    funext a
    rw [Multiset.map_add]

theorem multiset_map_finsetSum {A B I : Type} (S : Finset I) (g : A → B) (t : I → Multiset A) :
    (∑ i ∈ S, t i).map g = ∑ i ∈ S, (t i).map g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

end FillerWeightSums
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace AuxiliaryRepAscent

variable {p : ℕ} [Fact p.Prime]

theorem rep_sub {m : ℕ} {H H' : Subgroup G} (h : H' ≤ H) {r : Rep m (Ol p)} (hr : IsRep H r) : IsRep H' r :=
  ⟨fun a ha b hb => hr.1 a (h ha) b (h hb), hr.2.mono fun _ hx => h hx⟩

theorem relP_refl {m : ℕ} (r : Rep m (Ol p)) : IsConnectedOverP r r := fun _ _ _ _ _ => Relation.ReflTransGen.refl

theorem polarisedFactorWithMonodromy_of_le (T : SharedTransferHypotheses) (hJ : JTa) {d : ℕ} {ι : Ql p ≃+* ℂ} {M M' : Fld} [NumberField M] [NumberField M']
    (hle : M ≤ M') (hMd : Fd M) (hM'd : Fd M') {X : Rep d (Ol p)} {u : ℤ} {ν : HodgeTateWeightFamily p}
    {x : Ideal Zb → Multiset ℤ} {κ : ℤ} {J : Type} {e : J → ℕ} {τ : ∀ l, Rep (e l) (Ol p)} (hd : 0 < d)
    (h : PolarisedFactorWithMonodromy ι M X u ν x κ τ) : PolarisedFactorWithMonodromy ι M' X u ν x κ τ := by
  obtain ⟨α, ha, hs⟩ := h.aut
  have hrep : IsRep (Gal M) X := (F.AutomorphyTransferEquivalence.fwd T.win.laws T.brG T.brA ι M u ν X α hd hMd ha).1
  have hrep' : IsRep (Gal M') X := FillerWeightSums.rep_mono hle hrep
  have hfin : FiniteDimensional ℚ M := inferInstance
  have hfin' : FiniteDimensional ℚ M' := inferInstance
  have hirr : Irr (Gal M') (gen X) :=
    (T.spanT p d d M' X X X hd hfin' hrep' hrep' hrep').2.2.2 (h.str M' hle hfin')
  obtain ⟨π', ha', hsph⟩ := T.bc p d ι M M' u ν X α hd hMd hM'd hle ha hirr
  refine ⟨⟨π', ha', fun P hP hpP => hsph P hP (hs P hP hpP)⟩, ?_, fun N hN hf => h.str N (hle.trans hN) hf, h.gap,
    fun Q hQ hpQ => ?_, fun l N hN hf hi => h.free l N (hle.trans hN) hf hi⟩
  · exact ((T.relT p d M X X ν hMd hrep hrep h.pcr h.pcr (relP_refl X)).1 M' hle hM'd).1
  · obtain ⟨β, hjt, hw⟩ := h.jw Q hQ hpQ
    exact ⟨β, ((hJ p).2.2.1 d M M' Q X β hfin hle hfin' hQ hpQ (rep_sub inf_le_right hrep)).mp hjt, hw⟩

end AuxiliaryRepAscent
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace TensorAssocIrreducibility
variable {p : ℕ} [Fact p.Prime]

theorem spans_reindex {N N' : ℕ} (S : Set G) (ρ : Rep N (Ql p)) (ρ' : Rep N' (Ql p)) (s : Fin N' ≃ Fin N)
    (hs : ∀ g, (ρ g).val = Matrix.reindex s s (ρ' g).val) (h : Spans S ρ') : Spans S ρ := by
  unfold Spans at h ⊢
  let f := Matrix.reindexLinearEquiv (Ql p) (Ql p) s s
  have e : ((fun g => ((ρ g : Matrix (Fin N) (Fin N) (Ql p)))) '' S) =
      f '' ((fun g => ((ρ' g : Matrix (Fin N') (Fin N') (Ql p)))) '' S) := by
    rw [Set.image_image]
    refine Set.image_congr fun g _ => ?_
    simp only [f, Matrix.coe_reindexLinearEquiv]
    exact hs g
  rw [e, show (⇑f) = ⇑(f : Matrix (Fin N') (Fin N') (Ql p) →ₗ[Ql p] Matrix (Fin N) (Fin N) (Ql p)) from rfl,
    Submodule.span_image, h, Submodule.map_top]
  exact LinearEquiv.range f

def asc (a b c : ℕ) : Fin (a * (b * c)) ≃ Fin (a * b * c) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans
    ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)))

theorem gen_assoc {a b c : ℕ} (r : Rep a (Ol p)) (X : Rep b (Ol p)) (A : Rep c (Ol p)) (g : G) :
    (gen (tn r (tn X A)) g).val = Matrix.reindex (asc a b c).symm (asc a b c).symm (gen (tn (tn r X) A) g).val := by
  ext i j
  simp [gen, tn, asc, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.GeneralLinearGroup.kronecker, mul_assoc]

theorem irreducible_tensor_assoc {a b c : ℕ} (K : Fld) (r : Rep a (Ol p)) (X : Rep b (Ol p)) (A : Rep c (Ol p)) :
    IsIrreducibleOnCyclotomicTower K (tn (tn r X) A) → IsIrreducibleOnCyclotomicTower K (tn r (tn X A)) :=
  spans_reindex _ _ _ _ (gen_assoc r X A)

theorem irreducible_tensor_assoc_symm {a b c : ℕ} (K : Fld) (r : Rep a (Ol p)) (X : Rep b (Ol p)) (A : Rep c (Ol p)) :
    IsIrreducibleOnCyclotomicTower K (tn r (tn X A)) → IsIrreducibleOnCyclotomicTower K (tn (tn r X) A) :=
  spans_reindex _ _ _ (asc a b c) fun g => by rw [gen_assoc r X A g]; simp

end TensorAssocIrreducibility
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace AuxiliaryRepTensorStep

theorem xStepA_holds : AuxiliaryRepStatements.XStepA := by
  intro I p d k _ ι M _ B₀ U a b Yn πn X u ν x κ C J _ e τ hMd hd hB hU hab hab1 hC hX hD hDl hτ
  have T := I.sharedTransfer
  have hfin : FiniteDimensional ℚ M := inferInstance
  obtain ⟨α, haX, hsX⟩ := hX.xp.aut
  have hXrep := hX.rep
  obtain ⟨hYrep, -, -, -, -⟩ := F.AutomorphyTransferEquivalence.fwd T.win.laws T.brG T.brA ι M 1 _ Yn πn (by norm_num) hMd hB.aut
  have hPC := I.weightsSymmetricTwistProductHyp T.relT p M hMd
  obtain ⟨S, hS, hSrep⟩ := (hPC.1 k a b Yn hYrep).1
  have hSL := I.sepL T.jd0 T.jd1 I.symA p M hfin
  obtain ⟨hfrX, hstrS⟩ := hSL.2.2.2.2 d k Yn S X hYrep hXrep hS hD
  have hSirr : Irr (Gal M) (gen S) :=
    (T.spanT p (k + 1) (k + 1) M S S S (Nat.succ_pos k) hfin hSrep hSrep hSrep).2.2.2 (hstrS M le_rfl hfin)
  have hYirr : Irr (Gal M) (gen Yn) := (T.jd1 T.jd0 p 2 d M Yn X hfin hYrep hXrep hB.big).2.1 M le_rfl hfin
  obtain ⟨Ψ, hΨ, hΨs⟩ := I.symmetricPowerProperties₂ p k ι M 1 (fun _ => a) (fun _ => b) Yn S πn hMd hB.aut hS hSrep hSirr
  have hsphY : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Sph πn P := fun P hP hpP =>
    hB.sph P hP (fun hPU => hU P hPU hpP)
  have hnd : ∀ j, (multisetSumset (ν j) (symPowerWeights k a b)).Nodup := fun j =>
    SymPowerWeightBounds.nodup_sumset₂ (haX.reg j).1 (SymPowerWeightBounds.nodup_symmetricPowerWeights hab) (SymPowerWeightBounds.sep_eq (hX.bd j) hC)
  have hstr : IsStronglyCyclotomicIrreducible M (tn X S) := fun N hN hf => hfrX N hN hf (hX.xp.str N hN hf)
  have hXSrep : IsRep (Gal M) (tn X S) := (T.auxiliaryHypothesis₃ p d (k + 1) M X X S hMd hXrep hXrep hSrep).1
  have hdk : 0 < d * (k + 1) := Nat.mul_pos hd (Nat.succ_pos k)
  have hXSirr : Irr (Gal M) (gen (tn X S)) :=
    (T.spanT p _ _ M _ _ _ hdk hfin hXSrep hXSrep hXSrep).2.2.2 (hstr M le_rfl hfin)
  obtain ⟨Φ, hΦ, hΦs⟩ := T.tensorProductTransfer₂ p d (k + 1) ι M u ((k : ℤ) * 1) ν (fun _ => symPowerWeights k a b) X S α Ψ hd (Nat.succ_pos k)
    hMd haX hΨ hnd hXSirr
  have hf2 : AutomorphyLifting.E.hf 2 = 1 := rfl
  have hBa : Aut M ι (AutomorphyLifting.E.hf 2) (fun _ => {a, b}) Yn πn := by rw [hf2]; exact hB.aut
  have hcr := I.crystallineExactWeights₂ p 2 ι M (fun _ => {a, b}) Yn πn rfl hMd hBa hB.big hsphY
  have hpcrY : IsPotCrystallineWithWeights M (fun _ => {a, b}) Yn := fun P hP hpP =>
    ⟨⟨M, le_rfl, hfin, (hcr P hP hpP).1⟩, (hcr P hP hpP).2⟩
  have hpcrS : IsPotCrystallineWithWeights M (fun _ => symPowerWeights k a b) S := (hPC.1 k a b Yn hYrep).2 S hS hSrep hpcrY hab
  have hpcr : IsPotCrystallineWithWeights M (fun j => multisetSumset (ν j) (symPowerWeights k a b)) (tn X S) :=
    ((T.relT p d M X X ν hMd hXrep hXrep hX.xp.pcr hX.xp.pcr (AuxiliaryRepAscent.relP_refl X)).2.1 (k + 1) S
      (fun _ => symPowerWeights k a b) hSrep hpcrS).1
  have hjw : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → HasJordanCharacter M Q (tn X S) (multisetSumset (x Q) (symPowerCharacterAtPlace U k Q)) := by
    intro Q hQ hpQ
    have hXl : IsRep (loc M Q) X := AuxiliaryRepAscent.rep_sub inf_le_right hXrep
    have hSl : IsRep (loc M Q) S := AuxiliaryRepAscent.rep_sub inf_le_right hSrep
    have hYl : IsRep (loc M Q) Yn := AuxiliaryRepAscent.rep_sub inf_le_right hYrep
    have hsym := (I.jordanTypeFirst p).2.2.2.2.1 M Q Yn k S hfin hQ hpQ hYl hS
    have hSw : HasJordanCharacter M Q S (symPowerCharacterAtPlace U k Q) := by
      unfold symPowerCharacterAtPlace
      split_ifs with hQU
      · exact ⟨_, hsym.1 (hB.nz Q hQU), rfl⟩
      · refine ⟨_, hsym.2 ?_, SymPowerWeightBounds.blockWeights_replicate_one₂ (k + 1)⟩
        intro hnz
        have hun := ((I.sphericalLocalCompatibility₃ p 2 ι M (AutomorphyLifting.E.hf 2) _ Yn πn (by norm_num) hMd hBa hYirr Q hQ hpQ).1 rfl
          (hB.sph Q hQ hQU)).1
        obtain ⟨g, hg, hne⟩ := hnz M hfin
        exact hne (hun g (Subgroup.mem_inf.mp hg).1)
    exact (I.jordanTypeHypothesis I.jordanTypeFirst I.lefschetzClebschGordan p M Q hfin hQ hpQ).1 d (k + 1) X S (x Q) (symPowerCharacterAtPlace U k Q) hXl hSl (hX.xp.jw Q hQ hpQ) hSw
  have hfree : ∀ l, TensorPreservesIrreducible M (tn X S) (τ l) := fun l N hN hf hi => by
    have h1 := hX.xp.free l N hN hf hi
    have hτX : IsRep (Gal M) (tn (τ l) X) := (T.auxiliaryHypothesis₃ p _ d M (τ l) (τ l) X hMd (hτ l).1 (hτ l).1 hXrep).1
    have h2 := (hSL.2.2.2.2 (e l * d) k Yn S (tn (τ l) X) hYrep hτX hS (hDl l)).1 N hN hf h1
    exact TensorAssocIrreducibility.irreducible_tensor_assoc N (τ l) X S h2
  have hunr := (F.AutomorphyTransferEquivalence.fwd T.win.laws T.brG T.brA ι M _ _ _ Φ hdk hMd hΦ).2.1
  exact ⟨S, u + (k : ℤ) * 1, fun j => multisetSumset (ν j) (symPowerWeights k a b), C + k * (|a| + |b|), hS,
    ⟨⟨⟨Φ, hΦ, fun P hP hpP => hΦs P hP (hsX P hP hpP) (hΨs P hP (hsphY P hP hpP))⟩, hpcr, hstr,
      fun j => SymPowerWeightBounds.gap_sum (hX.bd j) (hX.xp.gap j) hC, hjw, hfree⟩, hXSrep, hunr,
      fun j => SymPowerWeightBounds.bd_sum (hX.bd j)⟩⟩

end AuxiliaryRepTensorStep
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace AuxiliaryRepFieldStep
open AuxiliaryRepStatements

variable {p : ℕ} [Fact p.Prime]

theorem ext_two (kit : AvoidFieldsAndWitnesses) {L₀ L L' Y' Yv : Fld} (hL : L = L₀ ∨ Ext L₀ L Y') (h : Ext L L' Yv) (hle : Y' ≤ Yv) :
    Ext L₀ L' Y' := by
  rcases hL with e | e
  · subst e
    exact ⟨h.fd, h.chain, kit.2.2.2.2.1 _ _ _ _ h.disj hle⟩
  · exact kit.2.1 _ _ _ _ _ e h hle

theorem xStepF : XStepF := by
  intro i p n d _ ι K Y Y' r D L₀ L M _ σ t₀ a b X u ν x κ C J _ e τ hd hr hY fr av hL hab hab1 hτ xi
  have kit := i.sharedTransfer.avoidFieldsTransfer
  have fdL : FiniteDimensional ℚ L := fr.splitFieldPair₃.fdL.1.fd
  have : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fdL }
  have fdM : FiniteDimensional ℚ M := NumberField.to_finiteDimensional
  obtain ⟨Z, hZ, -, hMZ, hup⟩ := FrameAscent.frame_ascends i p n ι K Y r D L M σ hr hY fr
  have : FiniteDimensional ℚ Z := hZ.fin
  have : FiniteDimensional ℚ Y' := av.fin
  obtain ⟨Yv, hYv, hle⟩ := kit.1 L (Z ⊔ Y') fr.splitFieldPair₃.fdL inferInstance
  have hMYv : M ≤ Yv := hMZ.trans (le_sup_left.trans hle)
  let e' : Option J → ℕ := fun o => Option.elim o d (fun l => e l * d)
  let ρ' : ∀ o, Rep (e' o) (Ol p) := fun o => match o with
    | none => X
    | some l => tn (τ l) X
  have hρ' : ∀ o, IsRep (Gal M) (ρ' o) ∧ AutomorphyLifting.UnrAe M (ρ' o) := by
    rintro (_ | l)
    · exact ⟨xi.rep, xi.unr⟩
    · have h := i.sharedTransfer.auxiliaryHypothesis₃ p (e l) d M (τ l) (τ l) X fr.splitFieldPair₃.fdM (hτ l).1 (hτ l).1 xi.rep
      exact ⟨h.1, h.2.2.2.1 (hτ l).2 xi.unr⟩
  obtain ⟨D₀, ρ₀, hρ₀r, hρ₀u, hρ₀d⟩ :=
    (i.sepL i.sharedTransfer.jd0 i.sharedTransfer.jd1 i.symA p M fdM).2.2.2.1 (Option J) e' ρ' hρ'
  have fl := fr.splitFieldPair₃
  obtain ⟨L', hNL', hNML', Yn, πn, secondTower, -, fdML', disj', blk, dens0, -⟩ :=
    i.ystep p D₀ ι L M Yv (Fin D.c) σ D.B₀ (D.Uw t₀) a b ρ₀ fl.fdL fl.fdM fl.mu fl.twr fl.gal fl.gal' fl.cosetRepresentatives fl.np
      fl.spl (fr.lab.secondPlacesCondition t₀) (fr.lab.placesOverCondition t₀) hab hab1 hYv hMYv hρ₀r hρ₀u
  have ext1 : Ext L L' Yv := kit.2.2.1 L L' Yv fl.fdL secondTower disj'
  have hLL' : L ≤ L' := kit.2.2.2.1 _ _ _ ext1
  have hext : Ext L₀ L' Y' := ext_two kit hL ext1 (le_sup_right.trans hle)
  obtain ⟨σ', hσ', fr'⟩ := hup Yv L' (le_sup_left.trans hle) ext1
  have xi' : PolarisedInductionInvariant ι (M ⊔ L') X u ν x κ C τ :=
    ⟨AuxiliaryRepAscent.polarisedFactorWithMonodromy_of_le i.sharedTransfer i.jordanTypeFirst le_sup_left fl.fdM fdML' hd xi.xp, FillerWeightSums.rep_mono le_sup_left xi.rep,
      FillerWeightSums.unr_mono le_sup_left xi.unr, xi.bd⟩
  exact ⟨L', hNML', σ', Yn, πn, hLL', hext, hσ', fr', blk, fun P hP => (fr.lab.secondPlacesCondition t₀).ne P hP, xi',
    hρ₀d _ _ _ dens0 none, fun l => hρ₀d _ _ _ dens0 (some l),
    fun l => ⟨FillerWeightSums.rep_mono le_sup_left (hτ l).1, FillerWeightSums.unr_mono le_sup_left (hτ l).2⟩⟩

end AuxiliaryRepFieldStep
end DeRhamReciprocity.N
end
end
section

noncomputable section
namespace DeRhamReciprocity.N
namespace AuxiliaryRepStatements

theorem xStepF_holds : XStepF := AuxiliaryRepFieldStep.xStepF

end AuxiliaryRepStatements
end DeRhamReciprocity.N

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace InducedPairPreparation
set_option linter.dupNamespace false

structure InducedTensorData₂ (p n c : ℕ) [Fact p.Prime] where
  N : ℕ
  m : ℕ
  d : ℕ
  ρ : Rep N (Ol p)
  B : Rep N (Ol p)
  A : Rep m (Ol p)
  X : Rep d (Ol p)
  eN : Fin N ≃ Fin c × Fin (n * d)
  μρ : HodgeTateWeightFamily p
  μB : HodgeTateWeightFamily p
  νA : HodgeTateWeightFamily p
  νX : HodgeTateWeightFamily p
  eB : ℤ
  u : ℤ
  Yp : Fld

structure InducedTensorProperties {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (Y' : Fld) (r : Rep n (Ol p)) (L₂ M₂ : Fld)
    [NumberField L₂] [NumberField M₂] {c : ℕ} (σ₂ : Fin c → G) (κ : ℤ) {J : Type} {e : J → ℕ}
    (τ : ∀ l, Rep (e l) (Ol p)) (P : InducedTensorData₂ p n c) : Prop where
  n1 : 1 < P.N
  m2 : 2 * P.N + 1 < P.m
  mr : n * P.d + 1 < P.m
  mτ : ∀ l, e l * P.d + 1 < P.m
  av : IsAvoidField L₂ P.Yp
  yle : Y' ≤ P.Yp
  rep : IsRep (Gal L₂) P.ρ
  unr : AutomorphyLifting.UnrAe L₂ P.ρ
  pcr : IsPotCrystallineWithWeights L₂ P.μρ P.ρ
  card : ∀ j, (P.μρ j).card = P.N
  autB : ∃ π : Cusp L₂ (Fin P.N), IsAttachedToUnitaryCuspForm False L₂ ι P.eB P.μB P.B π ∧ IsSphericalOverP p π
  potCrystalline_B : IsPotCrystallineWithWeights L₂ P.μB P.B
  span : RegularElementsSpan₂ L₂ P.ρ P.B
  mon : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → MonEq L₂ Q P.ρ P.B ∧ IsGenericAfterTensoring ι L₂ Q P.B
  sd : ∃ α : Cusp L₂ (Fin P.m), IsInitialAutomorphicRep True L₂ ι (AutomorphyLifting.E.hf (P.N * P.m) - P.eB) P.νA P.A α
  cong : Cong L₂ (tn P.ρ P.A) (tn P.B P.A)
  nod : ∀ j, (multisetSumset (P.μρ j) (P.νA j)).Nodup ∧ (multisetSumset (P.μB j) (P.νA j)).Nodup
  isBreakFreeDiagonalisable₂ : IsBreakFreeDiagonalisable (tn P.ρ P.A)
  noBreak_tensor : IsBreakFreeDiagonalisable (tn P.B P.A)
  repX : IsRep (Gal M₂) P.X
  ind : IsInducedInBasis L₂ M₂ σ₂ P.eN (tn r P.X) P.ρ
  wρ : P.μρ = inducedWeights σ₂ fun j => multisetSumset (μ j) (P.νX j)
  autX : ∃ α : Cusp M₂ (Fin P.d), Aut M₂ ι P.u P.νX P.X α ∧ IsSphericalOverP p α
  potCrystalline_X : IsPotCrystallineWithWeights M₂ P.νX P.X
  strX : IsStronglyCyclotomicIrreducible M₂ P.X
  freeXr : TensorPreservesIrreducible M₂ P.X r
  freeX : ∀ l, TensorPreservesIrreducible M₂ P.X (τ l)
  gap : Gap κ fun j => multisetSumset (P.νX j) (P.νA j)
  nodup_weights_tensor : ∀ j, (multisetSumset (P.νX j) (P.νA j)).Nodup
  secondBlockPure : IsPureOverPOpen ι P.eB P.B

def UpTo {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) (r : Rep n (Ol p)) (D : CrystallineFrameParameters p) (M L₂ Yp : Fld)
    (σ₂ : Fin D.c → G) : Prop :=
  ∀ (Y'' L₃ : Fld) [NumberField (M ⊔ L₃ : Fld)], Yp ≤ Y'' → Ext L₂ L₃ Y'' →
    ∃ σ₃ : Fin D.c → G, (∀ i, (σ₂ i)⁻¹ * σ₃ i ∈ Gal M) ∧ Frame ι K Y r D L₃ (M ⊔ L₃) σ₃

def OneFillerPreparation : Prop := In → FrUp → CrystallineAuxiliaryInduction → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (D : CrystallineFrameParameters p) (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ)
  (τ : ∀ l, Rep (e l) (Ol p)), IrreducibleRepHypotheses K Y μ r → Frame ι K Y r D L M σ → IsAvoidField L Y' →
  (∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l)) →
  ∃ (L₂ : Fld) (_ : NumberField L₂) (_ : NumberField (M ⊔ L₂ : Fld)) (σ₂ : Fin D.c → G) (P : InducedTensorData₂ p n D.c),
    Ext L L₂ Y' ∧ (∀ i, (σ i)⁻¹ * σ₂ i ∈ Gal M) ∧ Frame ι K Y r D L₂ (M ⊔ L₂) σ₂ ∧ InducedTensorProperties ι μ Y' r L₂ (M ⊔ L₂) σ₂ κ τ P ∧
    UpTo ι K Y r D M L₂ P.Yp σ₂

def FrameFromTensorForm : Prop := In → FrUp → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p)
  (r : Rep n (Ol p)) (D : CrystallineFrameParameters p) (L M : Fld) [NumberField M] (σ : Fin D.c → G) (κ : ℤ) (J : Type) [Fintype J] (e : J → ℕ)
  (τ : ∀ l, Rep (e l) (Ol p)) (L₂ : Fld) [NumberField L₂] [NumberField (M ⊔ L₂ : Fld)] (σ₂ : Fin D.c → G)
  (P : InducedTensorData₂ p n D.c), IrreducibleRepHypotheses K Y μ r → Frame ι K Y r D L M σ → IsAvoidField L Y' → (∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l)) →
  Ext L L₂ Y' → (∀ i, (σ i)⁻¹ * σ₂ i ∈ Gal M) → Frame ι K Y r D L₂ (M ⊔ L₂) σ₂ →
  InducedTensorProperties ι μ Y' r L₂ (M ⊔ L₂) σ₂ κ τ P → UpTo ι K Y r D M L₂ P.Yp σ₂ → ∀ (L₃ : Fld) [NumberField L₃] (e' : ℤ) (Ψ : Cusp L₃ (Fin (P.N * P.m))),
  Ext L₂ L₃ P.Yp → IsAttachedToUnitaryCuspForm False L₃ ι e' (fun j => multisetSumset (P.μρ j) (P.νA j)) (tn P.ρ P.A) Ψ → IsSphericalOverP p Ψ →
  ∃ (_ : NumberField (M ⊔ L₃ : Fld)) (σ₃ : Fin D.c → G) (a : ℕ) (A : Rep a (Ol p)) (u w : ℤ) (ν : HodgeTateWeightFamily p),
    Ext L L₃ Y' ∧ (∀ i, (σ₂ i)⁻¹ * σ₃ i ∈ Gal M) ∧ Frame ι K Y r D L₃ (M ⊔ L₃) σ₃ ∧ IsAutomorphicFiller ι r μ (M ⊔ L₃) σ₃ A u w ν ∧ Gap κ ν ∧
    ∀ l, TensorPreservesIrreducible (M ⊔ L₃) A (τ l)

end InducedPairPreparation
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace OneFillerReduction
open InducedPairPreparation

theorem one_of (h1 : OneFillerPreparation) (h2 : FrameFromTensorForm) : OneOf := by
  intro hin fu xl p n _ ι K Y Y' μ r D L M _ σ κ J _ e τ hr fr av ht
  obtain ⟨L₂, _, _, σ₂, P, hE, hσ, fr₂, ps, up⟩ := h1 hin fu xl p n ι K Y Y' μ r D L M σ κ J e τ hr fr av ht
  obtain ⟨π, hπ, sπ⟩ := ps.autB
  obtain ⟨α, hα⟩ := ps.sd
  obtain ⟨L₃, _, e', Ψ, hE₃, hΨ, sΨ⟩ := hin.pta hin.sharedTransfer hin.liftY hin.ssl hin.transferHypothesis hin.noBreakOppositeClusters₂ hin.localPotDiagonalizable₂ p P.N P.m ι L₂ P.Yp
    P.μρ P.μB P.νA P.eB P.ρ P.B P.A π α ps.n1 ps.m2 fr₂.splitFieldPair₃.fdL fr₂.splitFieldPair₃.mu ps.av ps.rep ps.unr ps.pcr ps.card hπ sπ
    ps.potCrystalline_B ps.secondBlockPure ps.span ps.mon hα ps.cong ps.nod ps.isBreakFreeDiagonalisable₂ ps.noBreak_tensor
  obtain ⟨_, σ₃, a, A, u, w, ν, hE', hσ₃, fr₃, fil, gap, free⟩ :=
    h2 hin fu p n ι K Y Y' μ r D L M σ κ J e τ L₂ σ₂ P hr fr av ht hE hσ fr₂ ps up L₃ e' Ψ hE₃ hΨ sΨ
  refine ⟨L₃, ‹_›, σ₃, a, A, u, w, ν, hE', fun i => ?_, fr₃, fil, gap, free⟩
  have h := mul_mem (hσ i) (hσ₃ i)
  simpa [mul_assoc] using h

end OneFillerReduction
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace FillerDataStatements
open InducedPairPreparation

def FillerAutomorphicFree : Prop := In → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (K M Y' : Fld) (r : Rep n (Ol p))
  (L₂ M₂ M₃ : Fld) [NumberField L₂] [NumberField M₂] [NumberField M₃] (c : ℕ) (σ₂ : Fin c → G) (κ : ℤ) (J : Type)
  [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)) (P : InducedTensorData₂ p n c), InducedTensorProperties ι μ Y' r L₂ M₂ σ₂ κ τ P → Fd L₂ → Fd M₂ →
  Fd M₃ → L₂ ≤ M₂ → M₂ ≤ M₃ → K ≤ M₂ → M ≤ M₂ → IsRep (Gal K) r → (∀ l, IsRep (Gal M) (τ l)) →
  ∃ α : Cusp M₃ (Fin (P.d * P.m)), Aut M₃ ι (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB)) (fun j => multisetSumset (P.νX j) (P.νA j))
    (tn P.X P.A) α ∧ IsSphericalOverP p α ∧ IsStronglyCyclotomicIrreducible M₃ (tn P.X P.A) ∧ TensorPreservesIrreducible M₃ (tn P.X P.A) r ∧ ∀ l, TensorPreservesIrreducible M₃ (tn P.X P.A) (τ l)

def AuxiliaryFormFromTensorForm : Prop := In → ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
  (D : CrystallineFrameParameters p) (L₂ M : Fld) [NumberField M] [NumberField L₂] [NumberField (M ⊔ L₂ : Fld)] (σ₂ : Fin D.c → G) (κ : ℤ)
  (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)) (P : InducedTensorData₂ p n D.c) (L₃ : Fld) [NumberField L₃]
  [NumberField (M ⊔ L₃ : Fld)] (σ₃ : Fin D.c → G) (e' : ℤ) (Ψ : Cusp L₃ (Fin (P.N * P.m)))
  (α : Cusp (M ⊔ L₃ : Fld) (Fin (P.d * P.m))), IrreducibleRepHypotheses K Y μ r → Frame ι K Y r D L₂ (M ⊔ L₂) σ₂ →
  InducedTensorProperties ι μ Y' r L₂ (M ⊔ L₂) σ₂ κ τ P → Ext L₂ L₃ P.Yp → (∀ i, (σ₂ i)⁻¹ * σ₃ i ∈ Gal M) →
  Frame ι K Y r D L₃ (M ⊔ L₃) σ₃ → IsAttachedToUnitaryCuspForm False L₃ ι e' (fun j => multisetSumset (P.μρ j) (P.νA j)) (tn P.ρ P.A) Ψ → IsSphericalOverP p Ψ →
  Aut (M ⊔ L₃) ι (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB)) (fun j => multisetSumset (P.νX j) (P.νA j)) (tn P.X P.A) α → IsSphericalOverP p α →
  IsStronglyCyclotomicIrreducible (M ⊔ L₃) (tn P.X P.A) → TensorPreservesIrreducible (M ⊔ L₃) (tn P.X P.A) r →
  ∃ w : ℤ, IsAutomorphicFiller ι r μ (M ⊔ L₃) σ₃ (tn P.X P.A) (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB)) w
    (fun j => multisetSumset (P.νX j) (P.νA j))

end FillerDataStatements
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace FillerFrameAssembly
open InducedPairPreparation FillerDataStatements

theorem oneFillerConclusion_of_parts (h1 : FillerAutomorphicFree) (h2 : AuxiliaryFormFromTensorForm) : FrameFromTensorForm := by
  intro hin fu p n _ ι K Y Y' μ r D L M _ σ κ J _ e τ L₂ _ _ σ₂ P hr fr av ht hE hσ fr₂ ps up L₃ _ e' Ψ hE₃ hΨ sΨ
  have kit := hin.sharedTransfer.avoidFieldsTransfer
  have hle : L₂ ≤ L₃ := kit.2.2.2.1 _ _ _ hE₃
  have hEL : Ext L L₃ Y' := kit.2.1 L L₂ L₃ Y' P.Yp hE hE₃ ps.yle
  have : FiniteDimensional ℚ (M ⊔ L₃ : Fld) := inferInstance
  let _ : NumberField (M ⊔ L₃ : Fld) := CharactersWithLocalConditions.nf _
  obtain ⟨σ₃, hσ₃, fr₃⟩ := up P.Yp L₃ le_rfl hE₃
  have hM : (M ⊔ L₂ : Fld) ≤ M ⊔ L₃ := sup_le_sup_left hle M
  have hKM : K ≤ (M ⊔ L₂ : Fld) := le_trans (kit.2.2.2.1 _ _ _ fr.extM) le_sup_left
  obtain ⟨α, hα, sα, hstr, hfr, hft⟩ := h1 hin p n ι μ K M Y' r L₂ (M ⊔ L₂) (M ⊔ L₃) D.c σ₂ κ J e τ P ps
    fr₂.splitFieldPair₃.fdL fr₂.splitFieldPair₃.fdM fr₃.splitFieldPair₃.fdM le_sup_right hM hKM le_sup_left hr.rep (fun l => (ht l).1)
  obtain ⟨w, fil⟩ := h2 hin p n ι K Y Y' μ r D L₂ M σ₂ κ J e τ P L₃ σ₃ e' Ψ α hr fr₂ ps hE₃ hσ₃ fr₃ hΨ sΨ hα sα hstr hfr
  exact ⟨‹_›, σ₃, _, _, _, w, _, hEL, hσ₃, fr₃, fil, ps.gap, hft⟩

end FillerFrameAssembly
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace FillerAutomorphy
open InducedPairPreparation FillerDataStatements

theorem d_pos {p n c : ℕ} [Fact p.Prime] (P : InducedTensorData₂ p n c) (h : 1 < P.N) : 0 < P.d ∧ P.d ≤ n * P.d := by
  have e := Fintype.card_congr P.eN
  simp only [Fintype.card_fin, Fintype.card_prod] at e
  rcases Nat.eq_zero_or_pos n with h1 | h1
  · have : c * (n * P.d) = 0 := by simp [h1]
    omega
  rcases Nat.eq_zero_or_pos P.d with h0 | h0
  · rw [h0, Nat.mul_zero, Nat.mul_zero] at e
    omega
  · exact ⟨h0, Nat.le_mul_of_pos_left _ h1⟩

theorem fillerAutomorphicFree_holds : FillerAutomorphicFree := by
  intro hin p n _ ι μ K M Y' r L₂ M₂ M₃ _ _ _ c σ₂ κ J _ e τ P ps fL₂ fM₂ fM₃ hLM hMM hKM hMM' hr hτ
  have jd1 := hin.sharedTransfer.jd1 hin.sharedTransfer.jd0
  have spanT := hin.sharedTransfer.spanT
  obtain ⟨αA, sd⟩ := ps.sd
  have rA : IsRep (Gal L₂) P.A := sd.aut.att.1
  have m0 : 0 < P.m := by have := ps.m2; omega
  have d0 : 0 < P.d := (d_pos P ps.n1).1
  have dle : P.d ≤ n * P.d := (d_pos P ps.n1).2
  have fdL : FiniteDimensional ℚ L₂ := inferInstance
  have big : ∀ N : Fld, M₃ ≤ N → FiniteDimensional ℚ N → HasBigAdjointImage N P.A := fun N hN fN =>
    ((jd1 p P.m P.m L₂ P.A P.A fdL rA rA sd.big).2.2.2 N ((hLM.trans hMM).trans hN) fN).2
  have repA : ∀ N : Fld, M₃ ≤ N → IsRep (Gal N) P.A := fun N hN => rA.mono (Gal_anti ((hLM.trans hMM).trans hN))
  have repX : ∀ N : Fld, M₃ ≤ N → IsRep (Gal N) P.X := fun N hN => ps.repX.mono (Gal_anti (hMM.trans hN))
  have repr : ∀ N : Fld, M₃ ≤ N → IsRep (Gal N) r := fun N hN => hr.mono (Gal_anti ((hKM.trans hMM).trans hN))
  have repτ : ∀ l, ∀ N : Fld, M₃ ≤ N → IsRep (Gal N) (τ l) := fun l N hN =>
    (hτ l).mono (Gal_anti ((hMM'.trans hMM).trans hN))
  have irrXA : ∀ N : Fld, M₃ ≤ N → FiniteDimensional ℚ N → IsIrreducibleOnCyclotomicTower N (tn P.X P.A) := fun N hN fN =>
    (spanT p P.m P.d N P.A P.X P.X m0 fN (repA N hN) (repX N hN) (repX N hN)).1
      ((jd1 p P.m P.d N P.A P.X fN (repA N hN) (repX N hN) (big N hN fN)).1 (by have := ps.mr; omega))
      (ps.strX N (hMM.trans hN) fN)
  have free : ∀ (k : ℕ) (ρ : Rep k (Ol p)), (∀ N : Fld, M₃ ≤ N → IsRep (Gal N) ρ) → k * P.d + 1 < P.m →
      TensorPreservesIrreducible M₂ P.X ρ → TensorPreservesIrreducible M₃ (tn P.X P.A) ρ := fun k ρ hρ hk hf N hN fN hi =>
    TensorAssocIrreducibility.irreducible_tensor_assoc N ρ P.X P.A
      ((spanT p P.m (k * P.d) N P.A (tn ρ P.X) (tn ρ P.X) m0 fN (repA N hN) (PolarisedDeformation.ka.isRep_tensorRep (hρ N hN) (repX N hN))
        (PolarisedDeformation.ka.isRep_tensorRep (hρ N hN) (repX N hN))).1
        ((jd1 p P.m (k * P.d) N P.A (tn ρ P.X) fN (repA N hN) (PolarisedDeformation.ka.isRep_tensorRep (hρ N hN) (repX N hN))
          (big N hN fN)).1 hk)
        (hf N (hMM.trans hN) fN hi))
  have fM : FiniteDimensional ℚ M₃ := inferInstance
  have irr : ∀ (k : ℕ) (ρ : Rep k (Ol p)), IsRep (Gal M₃) ρ → IsIrreducibleOnCyclotomicTower M₃ ρ → Irr (Gal M₃) (gen ρ) := fun k ρ hρ hi =>
    (spanT p P.m k M₃ P.A ρ ρ m0 fM (repA M₃ le_rfl) hρ hρ).2.2.2 hi
  obtain ⟨αX, hαX, sαX⟩ := ps.autX
  obtain ⟨αX', hαX', sX⟩ := hin.sharedTransfer.bc p P.d ι M₂ M₃ P.u P.νX P.X αX d0 fM₂ fM₃ hMM hαX
    (irr _ _ (repX M₃ le_rfl) (ps.strX M₃ hMM fM))
  obtain ⟨αA', hαA', sA⟩ := hin.sharedTransfer.bc p P.m ι L₂ M₃ _ P.νA P.A αA m0 fL₂ fM₃ (hLM.trans hMM) sd.aut
    (irr _ _ (repA M₃ le_rfl) (jd1 p P.m P.m M₃ P.A P.A fM (repA M₃ le_rfl) (repA M₃ le_rfl) (big M₃ le_rfl fM)).2.2.1)
  obtain ⟨Φ, hΦ, sΦ⟩ := hin.sharedTransfer.tensorProductTransfer₂ p P.d P.m ι M₃ _ _ P.νX P.νA P.X P.A αX' αA' d0 m0 fM₃ hαX' hαA' ps.nodup_weights_tensor
    (irr _ _ (PolarisedDeformation.ka.isRep_tensorRep (repX M₃ le_rfl) (repA M₃ le_rfl)) (irrXA M₃ le_rfl fM))
  refine ⟨Φ, hΦ, fun Q hQ hp => sΦ Q hQ (sX Q hQ (sαX Q hQ hp)) (sA Q hQ (sd.sph Q hQ hp)), irrXA,
    free n r repr ps.mr ps.freeXr, fun l => free (e l) (τ l) (repτ l) (ps.mτ l) (ps.freeX l)⟩

end FillerAutomorphy
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace OneFillerAssembly

theorem oneOf_of (h1 : InducedPairPreparation.OneFillerPreparation) (h2 : FillerDataStatements.AuxiliaryFormFromTensorForm) : OneOf :=
  OneFillerReduction.one_of h1 (FillerFrameAssembly.oneFillerConclusion_of_parts FillerAutomorphy.fillerAutomorphicFree_holds h2)

end OneFillerAssembly
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace UninductionStatements
open InducedPairPreparation

structure Hy {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
    (D : CrystallineFrameParameters p) (L₂ M : Fld) [NumberField M] [NumberField L₂] [NumberField (M ⊔ L₂ : Fld)] (σ₂ : Fin D.c → G) (κ : ℤ)
    {J : Type} {e : J → ℕ} (τ : ∀ l, Rep (e l) (Ol p)) (P : InducedTensorData₂ p n D.c) (L₃ : Fld) [NumberField L₃]
    [NumberField (M ⊔ L₃ : Fld)] (σ₃ : Fin D.c → G) (e' : ℤ) (Ψ : Cusp L₃ (Fin (P.N * P.m)))
    (α : Cusp (M ⊔ L₃ : Fld) (Fin (P.d * P.m))) : Prop where
  i : In
  hr : IrreducibleRepHypotheses K Y μ r
  f₂ : Frame ι K Y r D L₂ (M ⊔ L₂) σ₂
  ps : InducedTensorProperties ι μ Y' r L₂ (M ⊔ L₂) σ₂ κ τ P
  ext : Ext L₂ L₃ P.Yp
  mv : ∀ i, (σ₂ i)⁻¹ * σ₃ i ∈ Gal M
  f₃ : Frame ι K Y r D L₃ (M ⊔ L₃) σ₃
  aΨ : IsAttachedToUnitaryCuspForm False L₃ ι e' (fun j => multisetSumset (P.μρ j) (P.νA j)) (tn P.ρ P.A) Ψ
  sΨ : IsSphericalOverP p Ψ
  aα : Aut (M ⊔ L₃) ι (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB)) (fun j => multisetSumset (P.νX j) (P.νA j)) (tn P.X P.A) α
  sα : IsSphericalOverP p α
  str : IsStronglyCyclotomicIrreducible (M ⊔ L₃) (tn P.X P.A)
  fr : TensorPreservesIrreducible (M ⊔ L₃) (tn P.X P.A) r

def UninductionExists : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
  (D : CrystallineFrameParameters p) (L₂ M : Fld) [NumberField M] [NumberField L₂] [NumberField (M ⊔ L₂ : Fld)] (σ₂ : Fin D.c → G) (κ : ℤ)
  (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)) (P : InducedTensorData₂ p n D.c) (L₃ : Fld) [NumberField L₃]
  [NumberField (M ⊔ L₃ : Fld)] (σ₃ : Fin D.c → G) (e' : ℤ) (Ψ : Cusp L₃ (Fin (P.N * P.m)))
  (α : Cusp (M ⊔ L₃ : Fld) (Fin (P.d * P.m))), Hy ι K Y Y' μ r D L₂ M σ₂ κ τ P L₃ σ₃ e' Ψ α →
  ∃ β : W0.C (M ⊔ L₃ : Fld), RegularReciprocity.World.FrobeniusSatakeMatch (W := W0) ι {β} e' (gen (tn r (tn P.X P.A))) ∧
    (∀ P' : Ideal Zb, P'.IsMaximal → (p : Zb) ∈ P' → W0.sph β P') ∧
    ∀ j : Qb →+* Ql p, ∑ i, W0.inf β ((ι.toRingHom.comp j).comp (σ₃ i : Qb →+* Qb)) =
      (multisetSumset (P.μρ j) (P.νA j)).map fun a : ℤ => (e' : ℂ) / 2 - (a : ℂ)

def UninducedIsAlgebraicRegular : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
  (D : CrystallineFrameParameters p) (L₂ M : Fld) [NumberField M] [NumberField L₂] [NumberField (M ⊔ L₂ : Fld)] (σ₂ : Fin D.c → G) (κ : ℤ)
  (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)) (P : InducedTensorData₂ p n D.c) (L₃ : Fld) [NumberField L₃]
  [NumberField (M ⊔ L₃ : Fld)] (σ₃ : Fin D.c → G) (e' : ℤ) (Ψ : Cusp L₃ (Fin (P.N * P.m)))
  (α : Cusp (M ⊔ L₃ : Fld) (Fin (P.d * P.m))), Hy ι K Y Y' μ r D L₂ M σ₂ κ τ P L₃ σ₃ e' Ψ α → ∀ β : W0.C (M ⊔ L₃ : Fld),
  (∀ j : Qb →+* Ql p, ∑ i, W0.inf β ((ι.toRingHom.comp j).comp (σ₃ i : Qb →+* Qb)) =
      (multisetSumset (P.μρ j) (P.νA j)).map fun a : ℤ => (e' : ℂ) / 2 - (a : ℂ)) →
  RegularReciprocity.World.Alg (W := W0) {β} e' ∧ RegularReciprocity.World.Reg (W := W0) {β}

def UninducedWeightSum : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y Y' : Fld) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p))
  (D : CrystallineFrameParameters p) (L₂ M : Fld) [NumberField M] [NumberField L₂] [NumberField (M ⊔ L₂ : Fld)] (σ₂ : Fin D.c → G) (κ : ℤ)
  (J : Type) [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)) (P : InducedTensorData₂ p n D.c) (L₃ : Fld) [NumberField L₃]
  [NumberField (M ⊔ L₃ : Fld)] (σ₃ : Fin D.c → G) (e' : ℤ) (Ψ : Cusp L₃ (Fin (P.N * P.m)))
  (α : Cusp (M ⊔ L₃ : Fld) (Fin (P.d * P.m))), Hy ι K Y Y' μ r D L₂ M σ₂ κ τ P L₃ σ₃ e' Ψ α →
  ConjugateWeightSumEq ι n μ (e' - (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB))) ∧
  ∀ j : Qb →+* Ql p, multisetSumset (P.μρ j) (P.νA j) =
    ∑ i, multisetSumset (μ j) (multisetSumset (P.νX (j.comp (σ₃ i : Qb →+* Qb))) (P.νA (j.comp (σ₃ i : Qb →+* Qb))))

end UninductionStatements
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace FillerFormAssembly
open InducedPairPreparation UninductionStatements

theorem d_pos {p n c : ℕ} [Fact p.Prime] (P : InducedTensorData₂ p n c) (h : 1 < P.N) : 0 < P.d := by
  rcases Nat.eq_zero_or_pos P.d with h0 | h0
  · have := Fintype.card_congr P.eN
    simp [h0] at this
    omega
  · exact h0

theorem ioBeta_of (hU : UninductionExists) (hA : UninducedIsAlgebraicRegular) (hS : UninducedWeightSum) : FillerDataStatements.AuxiliaryFormFromTensorForm := by
  intro i p n _ ι K Y Y' μ r D L₂ M _ _ _ σ₂ κ J _ e τ P L₃ _ _ σ₃ e' Ψ α hr f₂ ps ext mv f₃ aΨ sΨ aα sα str fr
  have H : Hy ι K Y Y' μ r D L₂ M σ₂ κ τ P L₃ σ₃ e' Ψ α := ⟨i, hr, f₂, ps, ext, mv, f₃, aΨ, sΨ, aα, sα, str, fr⟩
  obtain ⟨β, mt, sph, hsum⟩ := hU p n ι K Y Y' μ r D L₂ M σ₂ κ J e τ P L₃ σ₃ e' Ψ α H
  obtain ⟨alg, reg⟩ := hA p n ι K Y Y' μ r D L₂ M σ₂ κ J e τ P L₃ σ₃ e' Ψ α H β hsum
  obtain ⟨sw, ws⟩ := hS p n ι K Y Y' μ r D L₂ M σ₂ κ J e τ P L₃ σ₃ e' Ψ α H
  have ee : e' - (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB)) + (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB)) = e' := by ring
  refine ⟨e' - (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB)), ⟨?_, ⟨α, aα, sα⟩, str, fr, sw, β, ?_, ?_, reg, sph, ?_⟩⟩
  · exact Nat.mul_pos (d_pos P ps.n1) (by have := ps.m2; omega)
  · rw [ee]; exact mt
  · rw [ee]; exact alg
  · intro j
    rw [hsum j, ws j, ee]

end FillerFormAssembly
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace InducedTensorReindex

variable {p : ℕ} [Fact p.Prime]

theorem chain_le {K L : Fld} (h : Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ hb ih => exact ih.trans hb.1

theorem gal_anti (T : SharedTransferHypotheses) {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := (T.win.basic.gal.1 K L).1.2 h

theorem rep_res (T : SharedTransferHypotheses) {n : ℕ} {K L : Fld} {r : Rep n (Ol p)} (hr : IsRep (Gal K) r) (h : K ≤ L) :
    IsRep (Gal L) r :=
  ⟨fun a ha b hb => hr.1 a (gal_anti T h ha) b (gal_anti T h hb), hr.2.mono fun _ hx => gal_anti T h hx⟩

theorem isRep_tensor (T : SharedTransferHypotheses) {n m : ℕ} {K : Fld} (fK : FiniteDimensional ℚ K) {r : Rep n (Ol p)} {w : Rep m (Ol p)}
    (hr : IsRep (Gal K) r) (hw : IsRep (Gal K) w) : IsRep (Gal K) (tn r w) := by
  have br := T.brG p n K fK
  have rr := (br.1 r).1.mp hr
  have rw := ((T.brG p m K fK).1 w).1.mp hw
  have ts := (br.1 r).2.2.2.2.2.2.2.2.2 m w
  have := ((T.win.basic.ops p n K (gen r) fK rr).1 m (gen w) rw).2 _ ts
  exact ((T.brG p (n * m) K fK).1 (tn r w)).1.mpr this.1

theorem val_gl_kronecker {A : Type} [CommRing A] {a b : ℕ} (x : GL (Fin a) A) (y : GL (Fin b) A) :
    (Matrix.GeneralLinearGroup.kronecker x y).val = Matrix.kronecker x.val y.val := rfl

def asE (n d m : ℕ) : Fin (n * d * m) ≃ Fin (n * (d * m)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)))

theorem tn_assoc_entry_asE {A : Type} [CommRing A] {n d m : ℕ} (r : Rep n A) (X : Rep d A) (B : Rep m A) (g : G)
    (a b : Fin (n * d * m)) : (tn r (tn X B) g).val (asE n d m a) (asE n d m b) = (tn (tn r X) B g).val a b := by
  simp [tn, asE, val_gl_kronecker, Matrix.kronecker, Matrix.kroneckerMap_apply, mul_assoc]

theorem gen_tn_assoc_eq_reindex {n d m : ℕ} (r : Rep n (Ol p)) (X : Rep d (Ol p)) (B : Rep m (Ol p)) (g : G) :
    (gen (tn r (tn X B)) g).val = Matrix.reindex (asE n d m) (asE n d m) (gen (tn (tn r X) B) g).val := by
  ext a b
  have h := tn_assoc_entry_asE r X B g ((asE n d m).symm a) ((asE n d m).symm b)
  simp only [Equiv.apply_symm_apply] at h
  simp [gen, Matrix.reindex_apply, h]

theorem isInd_reindex {m m' n : ℕ} {k K : Fld} {I : Type} {x : I → G} {σ : G → GL (Fin m) (Ql p)}
    {τ : G → GL (Fin m') (Ql p)} {r : G → GL (Fin n) (Ql p)} (φ : Fin m ≃ Fin m')
    (hσ : ∀ g, (τ g).val = Matrix.reindex φ φ (σ g).val) (h : RegularReciprocity.IsInd k K x σ r) : RegularReciprocity.IsInd k K x τ r := by
  obtain ⟨hx, e, he⟩ := h
  refine ⟨hx, e.trans (LinearEquiv.piCongrRight fun _ => LinearEquiv.funCongrLeft (Ql p) (Ql p) φ.symm), ?_⟩
  intro g hg v i i' hi
  funext a
  simp only [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, he g hg v i i' hi, hσ]
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp φ.symm _).symm

end InducedTensorReindex
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace UninductionOfForm

open InducedPairPreparation UninductionStatements

theorem uninductionExists_holds : UninductionExists := by
  intro p n _ ι K Y Y' μ r D L₂ M _ _ _ σ₂ κ J _ e τ P L₃ _ _ σ₃ e' Ψ α H
  have T := H.i.sharedTransfer
  have B := T.win.basic
  have ps := H.ps
  have fl₂ := H.f₂.splitFieldPair₃
  have fl₃ := H.f₃.splitFieldPair₃
  have fL₂ : FiniteDimensional ℚ L₂ := fl₂.fdL.1.fd
  have fM₂ : FiniteDimensional ℚ (M ⊔ L₂ : Fld) := fl₂.fdM.1.fd
  have fL₃ : FiniteDimensional ℚ L₃ := fl₃.fdL.1.fd
  have fM₃ : FiniteDimensional ℚ (M ⊔ L₃ : Fld) := fl₃.fdM.1.fd
  have hK₂ : K ≤ L₂ := InducedTensorReindex.chain_le H.f₂.extL.chain
  have hKM₃ : K ≤ M ⊔ L₃ := InducedTensorReindex.chain_le H.f₃.extM.chain
  have h₂₃ : L₂ ≤ L₃ := InducedTensorReindex.chain_le H.ext.chain
  have hM₂ : L₂ ≤ M ⊔ L₂ := le_sup_right
  have hd := FillerFormAssembly.d_pos P ps.n1
  have hm : 0 < P.m := by have := ps.m2; omega
  have hNm : 0 < P.N * P.m := Nat.mul_pos (by have := ps.n1; omega) hm
  have hn : 0 < n * (P.d * P.m) := Nat.mul_pos (by have := H.hr.one; omega) (Nat.mul_pos hd hm)
  have rK := H.hr.rep
  have rA : IsRep (Gal L₂) P.A := by obtain ⟨a, ha⟩ := ps.sd; exact ha.aut.att.1
  have rZ : IsRep (Gal (M ⊔ L₂)) (tn r P.X) :=
    InducedTensorReindex.isRep_tensor T fM₂ (InducedTensorReindex.rep_res T rK (hK₂.trans hM₂)) ps.repX
  have rZA : IsRep (Gal (M ⊔ L₂)) (tn (tn r P.X) P.A) := InducedTensorReindex.isRep_tensor T fM₂ rZ (InducedTensorReindex.rep_res T rA hM₂)
  have rρA : IsRep (Gal L₂) (tn P.ρ P.A) := InducedTensorReindex.isRep_tensor T fL₂ ps.rep rA
  have iL := H.i.indL B T.win.hodge T.brG T.relT p P.N (n * P.d) L₂ (M ⊔ L₂) (Fin D.c) σ₂ D.B₀ P.eN (tn r P.X) fl₂ rZ
  have ind₂ := (iL.2 P.ρ ps.ind ps.rep).2.2.2.1 P.m P.A rA
  have gsup₂ : Gal (M ⊔ L₂) = Gal M ⊓ Gal L₂ := (B.gal.1 M L₂).2.1
  have hy : ∀ i, σ₃ i ∈ Gal L₃ ∧ (σ₂ i)⁻¹ * σ₃ i ∈ Gal (M ⊔ L₂) := fun i => by
    refine ⟨fl₃.cosetRepresentatives.1 i, ?_⟩
    rw [gsup₂]
    exact ⟨H.mv i, (Gal L₂).mul_mem ((Gal L₂).inv_mem (fl₂.cosetRepresentatives.1 i)) (InducedTensorReindex.gal_anti T h₂₃ (fl₃.cosetRepresentatives.1 i))⟩
  have rZA' := ((T.brG p _ _ fM₂).1 _).1.mp rZA
  have rρA' := ((T.brG p _ _ fL₂).1 _).1.mp rρA
  have ai := (B.ind p (n * P.d * P.m) L₂ (M ⊔ L₂) (Fin D.c) σ₂ (gen (tn (tn r P.X) P.A)) fM₂ hM₂ rZA').2
    (P.N * P.m) (gen (tn P.ρ P.A)) rρA' ind₂
  have ind₃ := ai.2.2.2.2.2.2 L₃ σ₃ h₂₃ hy
  have eqF : L₃ ⊔ (M ⊔ L₂) = M ⊔ L₃ := by
    rw [sup_comm, sup_assoc, sup_eq_right.mpr h₂₃]
  rw [eqF] at ind₃
  have ind₃' := InducedTensorReindex.isInd_reindex (InducedTensorReindex.asE n P.d P.m) (InducedTensorReindex.gen_tn_assoc_eq_reindex r P.X P.A) ind₃
  have rσ : IsRep (Gal (M ⊔ L₃)) (tn r (tn P.X P.A)) :=
    InducedTensorReindex.isRep_tensor T fM₃ (InducedTensorReindex.rep_res T rK hKM₃) H.aα.att.1
  have irrH : IsIrreducibleOnCyclotomicTower (M ⊔ L₃) (tn r (tn P.X P.A)) :=
    H.fr (M ⊔ L₃) le_rfl fM₃ (H.hr.irr _ hKM₃ fM₃ H.f₃.extM.disj)
  have brN := T.brG p (n * (P.d * P.m)) (M ⊔ L₃) fM₃
  have rσ' := (brN.1 _).1.mp rσ
  have irrσ : RegularReciprocity.St.Irr (M ⊔ L₃) (gen (tn r (tn P.X P.A))) :=
    IrreducibleDescentStep.irr_of_irrInf (((brN.1 _).2.2.2.2.1 hn rσ).mp irrH)
  have niceL₃ := CharacterWeightRegularity.nice_of_fd T fl₃.fdL
  have niceM₃ := CharacterWeightRegularity.nice_of_fd T fl₃.fdM
  obtain ⟨-, bA⟩ := T.brA T.win.laws p (P.N * P.m) ι L₃ niceL₃
  obtain ⟨-, hsph, hinf, -, hatt⟩ := bA Ψ hNm H.aΨ.uni
  have att := (hatt e' (tn P.ρ P.A)).mp H.aΨ.att
  have wt : RegularReciprocity.World.WtI (W := W0) ι {RegularReciprocity.ofUnitaryCuspForm Ψ hNm H.aΨ.uni} e' (fun j => multisetSumset (P.μρ j) (P.νA j)) := fun j => by
    simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind]
    rw [← hinf, H.aΨ.inf j]
  have brL := T.brG p (P.N * P.m) L₃ fL₃
  have st : RegularReciprocity.Stable (Gal L₃) (M ⊔ L₃) := (((T.brG p 1 L₃ fL₃).2.2.2.1 (M ⊔ L₃)).1.1 fl₃.gal).2
  obtain ⟨β, mt, -, hsum, hsph'⟩ := H.i.unind p ι False H.i.gal L₃ (M ⊔ L₃) (P.N * P.m) (n * (P.d * P.m)) D.c σ₃
    (gen (tn r (tn P.X P.A))) (gen (tn P.ρ P.A)) (RegularReciprocity.ofUnitaryCuspForm Ψ hNm H.aΨ.uni) e' niceL₃ niceM₃ le_sup_right st rσ' irrσ
    ((brL.1 _).1.mp att.1) ((brL.1 _).2.1.mp att.2.1) ind₃' att.2.2 (CharacterWeightRegularity.alg_of_wt wt)
    (CharacterWeightRegularity.reg_of_wt wt H.aΨ.reg) (fun h => h.elim)
  refine ⟨β, mt, fun P' hP hp => hsph' P' hP ((hsph P').mp (H.sΨ P' hP hp)), fun j => ?_⟩
  rw [hsum (ι.toRingHom.comp j)]
  have := wt j
  simpa [RegularReciprocity.World.isobaricInfinityType] using this

end UninductionOfForm
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace UninducedAlgebraicRegular

open InducedPairPreparation UninductionStatements

theorem uninducedIsAlgebraicRegular_holds : UninducedIsAlgebraicRegular := by
  intro p n _ ι K Y Y' μ r D L₂ M _ _ _ σ₂ κ J _ e τ P L₃ _ _ σ₃ e' Ψ α H β hs
  have T := H.i.sharedTransfer
  have fl₃ := H.f₃.splitFieldPair₃
  have niceM₃ := CharacterWeightRegularity.nice_of_fd T fl₃.fdM
  obtain ⟨i₀, hi₀, -⟩ := fl₃.cosetRepresentatives.2 1 (Gal L₃).one_mem
  have hi : σ₃ i₀ ∈ Gal (M ⊔ L₃) := by
    have := (Gal (M ⊔ L₃)).inv_mem hi₀
    simpa using this
  have bl := (T.win.laws.bas (M ⊔ L₃) niceM₃ β).2.2.2.2
  have key : ∀ x : Qb →+* ℂ, W0.inf β x ≤ (multisetSumset (P.μρ (ι.symm.toRingHom.comp x)) (P.νA (ι.symm.toRingHom.comp x))).map
      fun a : ℤ => (e' : ℂ) / 2 - (a : ℂ) := fun x => by
    have hx : ι.toRingHom.comp (ι.symm.toRingHom.comp x) = x := by ext y; simp
    have h1 : W0.inf β (x.comp (σ₃ i₀ : Qb →+* Qb)) = W0.inf β x := (bl _).2 _ fun y hy => by
      have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hi y hy
      simp [h]
    rw [← hs (ι.symm.toRingHom.comp x), hx]
    calc W0.inf β x = W0.inf β (x.comp (σ₃ i₀ : Qb →+* Qb)) := h1.symm
      _ ≤ _ := Finset.single_le_sum (f := fun i => W0.inf β (x.comp (σ₃ i : Qb →+* Qb)))
          (fun i _ => Multiset.zero_le _) (Finset.mem_univ i₀)
  refine ⟨fun x z hz => ?_, fun x => ?_⟩
  · simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind] at hz
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le (key x) hz)
    exact ⟨a, rfl⟩
  · simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind]
    refine Multiset.nodup_of_le (key x) ((H.ps.nod _).1.map ?_)
    intro a b hab
    simpa using hab

end UninducedAlgebraicRegular
end DeRhamReciprocity.N
end
end
section

namespace DeRhamReciprocity.N.FillerDataStatements

theorem auxiliaryFormFromTensorForm_of_uninducedWeightSum (h : UninductionStatements.UninducedWeightSum) : AuxiliaryFormFromTensorForm :=
  FillerFormAssembly.ioBeta_of UninductionOfForm.uninductionExists_holds UninducedAlgebraicRegular.uninducedIsAlgebraicRegular_holds h

end DeRhamReciprocity.N.FillerDataStatements

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace UntensorAvoidance

theorem gal_le_of {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := fun _ hg x => hg ⟨x.1, h x.2⟩

theorem ext_mono {K L Y Y₀ : Fld} (hle : Y ≤ Y₀) (h : Ext K L Y₀) : Ext K L Y := by
  refine ⟨h.fd, h.chain, fun g hg => ?_⟩
  obtain ⟨x, hx, hm⟩ := h.disj g hg
  exact ⟨x, hx, gal_le_of hle hm⟩

theorem iuY_holds : UntensorStages.IuY := by
  intro T p n _ K Y μ r h1 hK hav hr hu hpcr hreg hirr
  obtain ⟨Y₀, hav₀, hle, hP⟩ := T.frattiniAvoidField₂ p K Unit (fun _ => n) (fun _ => r) Y hK (fun _ => hr) hav.fin
  refine ⟨Y₀, hav₀, ⟨h1, hK, hav₀.fin, hr, hu, hpcr, hreg, fun N hKN hN hD => ?_⟩, fun L h => ext_mono hle h⟩
  unfold IsIrreducibleOnCyclotomicTower Spans at hirr ⊢
  refine top_unique (hirr.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨g, ⟨hg, he⟩, rfl⟩
  obtain ⟨x, hx, hex, -, hrx⟩ := hP N hKN hN hD g hg
  refine ⟨x, ⟨hx, hex.trans he⟩, ?_⟩
  show (gen r x).val = (gen r g).val
  unfold gen
  rw [hrx ()]

end UntensorAvoidance
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)
namespace UntensorConclusion

variable {p : ℕ} [Fact p.Prime]

theorem irr_pair (T : SharedTransferHypotheses) {M : Fld} [NumberField M] (hMd : Fd M) {a b : ℕ} {X : Rep a (Ol p)}
    {Y : Rep b (Ol p)} (hb : 0 < b) (hX : IsRep (Gal M) X) (hY : IsRep (Gal M) Y) (hXi : IsIrreducibleOnCyclotomicTower M X)
    (hfree : TensorPreservesIrreducible M Y X) (τ : DworkFamily.St.Rep p (a * b)) (hτ : RegularReciprocity.IsTens (Gal M) (gen X) (gen Y) τ) :
    RegularReciprocity.St.Irr M τ := by
  have hR := (T.auxiliaryHypothesis₃ p _ _ M X X Y hMd hX hX hY).1
  have h2 : IsIrreducibleOnCyclotomicTower M (tn X Y) := hfree M le_rfl inferInstance hXi
  exact DeRhamReciprocity.FillerTensorIrreducibility.irr_tens T X Y (DeRhamReciprocity.FillerTensorIrreducibility.irreducible_generic_of_irrH T Y _ hb hY hR h2) τ hτ

theorem sumset_eq_sumset {R : Type} [Add R] (s t : Multiset R) : PolarisedDeformation.multisetSumset s t = RegularReciprocity.pairwiseSums s t := rfl

theorem iuEnd_holds : UntensorStages.UntensoringConclusion := by
  intro I p n _ ι K Y μ r D t L M _ σ f H hs ht0 norms_le_uniformBound
  have T := I.sharedTransfer
  have hn : 0 < n := by have := H.one; omega
  have fr := hs.fr
  have hMd : Fd M := fr.splitFieldPair₃.fdM
  have hfin : FiniteDimensional ℚ M := inferInstance
  have hKM : K ≤ M := FillerWeightSums.chain_le' fr.extM.chain
  have hKL : K ≤ L := FillerWeightSums.chain_le' fr.extL.chain
  have hrM : IsRep (Gal M) r := FillerWeightSums.rep_mono hKM H.rep
  have huM : AutomorphyLifting.UnrAe M r := FillerWeightSums.unr_mono hKM H.unr
  have hrI : IsIrreducibleOnCyclotomicTower M r := H.irr M hKM hfin fr.extM.disj
  have hN : RegularReciprocity.Nice M := F.AutomorphyTransferEquivalence.nice_of T.brG p M hMd
  set N := (f ⟨0, ht0⟩).a ^ 2 * (n * (f ⟨0, ht0⟩).a ^ 2) ^ 2 + 1 with hNdef
  let g : Fin (N + 1) → Fin t := fun j => ⟨j.val, by have := j.2; omega⟩
  have g0v : (g 0).val = 0 := Fin.val_zero (N + 1)
  have g0 : g 0 = ⟨0, ht0⟩ := Fin.ext g0v
  have hgi : Function.Injective g := fun i j h => Fin.ext (congrArg Fin.val h : (g i).val = (g j).val)
  have hglt : ∀ i j : Fin (N + 1), i < j → g i < g j := fun i j h => h
  choose α' hα' using fun j : Fin (N + 1) => FillerWeightSums.fil_a T hMd (hs.fil (g j)).pos (hs.fil (g j)).aut
  have hw : ∀ j : Fin t, (f j).w = (f ⟨0, ht0⟩).w := fun j => FillerWeightSums.conjugateWeightSumEq_unique hn (hs.fil j).sw (hs.fil _).sw
  have hgr := (T.brG p n M hfin).1 r
  have hrA : ∀ j : Fin (N + 1), IsRep (Gal M) (f (g j)).A := fun j => (hα' j).1
  have hAI : ∀ j : Fin (N + 1), IsIrreducibleOnCyclotomicTower M (f (g j)).A := fun j => (hs.fil (g j)).str M le_rfl hfin
  have hR0 : IsRep (Gal M) (tn r (f (g 0)).A) := (T.auxiliaryHypothesis₃ p _ _ M r r (f (g 0)).A hMd hrM hrM (hrA 0)).1
  have hR0I : IsIrreducibleOnCyclotomicTower M (tn r (f (g 0)).A) := (hs.fil (g 0)).fr M le_rfl hfin hrI
  obtain ⟨s, hmt, -, -, polarization_condition, hten⟩ := I.unten p ι False I.gal M n N (fun j => (f (g j)).a) (gen r)
    (fun j => gen (f (g j)).A) (fun j => gen (tn r (f (g j)).A)) α' (fun j => (f (g j)).β) (f ⟨0, ht0⟩).w
    (fun j => (f (g j)).u) hN hn (by simp only [g0]; omega) (hgr.1.1 hrM) (hgr.2.1.1 huM) (fun h => h.elim)
    (fun j => by
      have hF := hs.fil (g j)
      have hA := (T.brG p _ M hfin).1 (f (g j)).A
      have hmtj := hF.mt
      have halgj := hF.alg
      rw [hw (g j)] at hmtj halgj
      exact ⟨hA.1.1 (hα' j).1, hA.2.1.1 (hα' j).2.1, hA.2.2.2.2.2.1.1 (FillerWeightSums.strIrr_of T hF.pos (hα' j).1 hF.str),
        hgr.2.2.2.2.2.2.2.2.2 _ (f (g j)).A, (hα' j).2.2.1, F.AutomorphyTransferEquivalence.alg_of_wt (hα' j).2.2.2.1,
        (hα' j).2.2.2.2.2, hmtj, halgj, hF.reg⟩)
    (fun j hj0 => by
      have hne : g 0 ≠ g j := fun h => hj0 (hgi h).symm
      refine ⟨fun τ hτ => irr_pair T hMd (hs.fil (g j)).pos hR0 (hrA j) hR0I
        (hs.free0 (g 0) (g j) g0v hne) τ hτ, fun e => ?_⟩
      rw [DeRhamReciprocity.FillerWeights.inf_of_wt (hα' j).2.2.2.1]
      exact hs.nd0 (g 0) (g j) g0v hne e)
    (fun i j hne => by
      refine ⟨fun τ hτ => ?_, fun e => ?_⟩
      · rcases lt_or_gt_of_ne hne with h | h
        · exact irr_pair T hMd (hs.fil (g j)).pos (hrA i) (hrA j) (hAI i) (hs.free (g i) (g j) (hglt i j h)) τ hτ
        · have ht := ((T.brG p _ M hfin).1 (f (g j)).A).2.2.2.2.2.2.2.2.2 _ (f (g i)).A
          exact DeRhamReciprocity.TensorSwap.swap_tens hτ ht (irr_pair T hMd (hs.fil (g i)).pos (hrA j) (hrA i) (hAI j)
            (hs.free (g j) (g i) (hglt j i h)) _ ht)
      · rw [DeRhamReciprocity.FillerWeights.inf_of_wt (hα' i).2.2.2.1, DeRhamReciprocity.FillerWeights.inf_of_wt (hα' j).2.2.2.1]
        rcases lt_or_gt_of_ne hne with h | h
        · exact DeRhamReciprocity.FillerWeights.nodup_multisetSumset_map_half_sub _ _ _ _ (hs.nd (g i) (g j) (hglt i j h) _)
        · rw [DeRhamReciprocity.TensorSwap.multisetSumset_comm]
          exact DeRhamReciprocity.FillerWeights.nodup_multisetSumset_map_half_sub _ _ _ _ (hs.nd (g j) (g i) (hglt j i h) _))
  have hF0 := hs.fil (g 0)
  refine ⟨(f ⟨0, ht0⟩).w, s, hmt, fun j' => ?_, polarization_condition, fun _ P hP hpP => ?_⟩
  · rw [F.AutomorphyTransferEquivalence.infinityType_singleton]
    obtain ⟨α0, ha0, -⟩ := hF0.aut
    have hsum := hF0.sum j'
    rw [hw (g 0)] at hsum
    have h1 : ∀ i, W0.inf (f (g 0)).β ((ι.toRingHom.comp j').comp (σ i : Qb →+* Qb)) =
        multisetSumset (W0.inf s (ι.toRingHom.comp j'))
          (((f (g 0)).ν (j'.comp (σ i : Qb →+* Qb))).map fun m : ℤ => ((f (g 0)).u : ℂ) / 2 - m) := fun i => by
      have h := (hten 0).2 ((ι.toRingHom.comp j').comp (σ i : Qb →+* Qb))
      beta_reduce at h
      rw [← h, DeRhamReciprocity.AttachedFormConjugationInvariance.conj_inv T ι r (f ⟨0, ht0⟩).w s hMd fr.splitFieldPair₃.gal hKL H.rep (hgr.1.1 hrM)
        (hgr.2.1.1 huM) hmt (σ i) (fr.splitFieldPair₃.cosetRepresentatives.1 i), DeRhamReciprocity.FillerWeights.inf_of_wt (hα' 0).2.2.2.1]
      have he : ι.symm.toRingHom.comp ((ι.toRingHom.comp j').comp (σ i : Qb →+* Qb)) = j'.comp (σ i : Qb →+* Qb) :=
        RingHom.ext fun x => by simp
      rw [he]
      exact (sumset_eq_sumset _ _).symm
    rw [Finset.sum_congr rfl (fun i _ => h1 i), FillerWeightSums.sum_sumset_right, FillerWeightSums.sum_sumset_right, ← FillerWeightSums.multiset_map_finsetSum] at hsum
    set V := ∑ i, (f (g 0)).ν (j'.comp (σ i : Qb →+* Qb)) with hV
    have hr : (multisetSumset (μ j') V).map (fun m : ℤ => (((f ⟨0, ht0⟩).w + (f (g 0)).u : ℤ) : ℂ) / 2 - m) =
        multisetSumset ((μ j').map fun m : ℤ => ((f ⟨0, ht0⟩).w : ℂ) / 2 - m)
          (V.map fun m : ℤ => ((f (g 0)).u : ℂ) / 2 - m) := by
      simp only [sumset_eq_sumset]
      rw [DeRhamReciprocity.FillerWeights.multisetSumset_map_half_sub]
      congr 1
      funext m
      push_cast
      ring
    have hcard : ∀ x, ((f (g 0)).ν x).card = (f (g 0)).a := fun x => (ha0.reg x).2
    have hne0 : V.map (fun m : ℤ => ((f (g 0)).u : ℂ) / 2 - m) ≠ 0 := by
      intro hz
      have hc := congrArg Multiset.card hz
      rw [Multiset.card_map, hV, Multiset.card_sum] at hc
      simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Multiset.card_zero] at hc
      have := fr.c1
      have := hF0.pos
      rcases Nat.mul_eq_zero.mp hc with h | h <;> omega
    exact T.win.basic.ms.2.1 _ _ _ hne0 (hsum.trans hr)
  · exact DeRhamReciprocity.TensorFactorSphericity.sphericalOfTensor_holds T.win.laws T.win.calc' M hN s (α' 0) (f (g 0)).β _ _ P hP (hten 0).1
      (F.AutomorphyTransferEquivalence.alg_of_wt (hα' 0).2.2.2.1) hF0.alg ((hα' 0).2.2.2.2.1 P hP hpP) (hF0.sph P hP hpP)

end UntensorConclusion
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N

theorem potentialAutomorphyOf_of_addOneFiller (hS : UntensorStages.UntensoringStep) : PotentialAutomorphyOf :=
  UntensorStages.potentialAutomorphyOf_of_parts UntensorAvoidance.iuY_holds hS UntensorConclusion.iuEnd_holds

end DeRhamReciprocity.N

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace SumClauseRegularity
open InducedPairPreparation UninductionStatements

theorem comp_inv_comp (k : Qb →+* ℂ) (g : G) :
    (k.comp ((g⁻¹ : G) : Qb →+* Qb)).comp (g : Qb →+* Qb) = k := by
  ext x; simp

theorem ic {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : Qb →+* ℂ) : ι.toRingHom.comp (ι.symm.toRingHom.comp k) = k := by
  ext x; simp

theorem inf_le {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {M : Fld} {c : ℕ} (σ : Fin c → G) (β : W0.C M)
    (S : (Qb →+* Ql p) → Multiset ℂ)
    (h : ∀ j : Qb →+* Ql p, ∑ i, W0.inf β ((ι.toRingHom.comp j).comp (σ i : Qb →+* Qb)) = S j)
    (i₀ : Fin c) (k : Qb →+* ℂ) :
    W0.inf β k ≤ S (ι.symm.toRingHom.comp (k.comp (((σ i₀)⁻¹ : G) : Qb →+* Qb))) := by
  rw [← h, ic]
  have := Finset.single_le_sum (f := fun i => W0.inf β ((k.comp (((σ i₀)⁻¹ : G) : Qb →+* Qb)).comp (σ i : Qb →+* Qb)))
    (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i₀)
  simpa only [comp_inv_comp] using this

theorem f_inj (e' : ℤ) : Function.Injective fun a : ℤ => (e' : ℂ) / 2 - (a : ℂ) := by
  intro a b h
  simpa using h

theorem uninducedIsAlgebraicRegular_of : UninductionStatements.UninducedIsAlgebraicRegular := by
  intro p n _ ι K Y Y' μ r D L₂ M _ _ _ σ₂ κ J _ e τ P L₃ _ _ σ₃ e' Ψ α H β hsum
  have i₀ : Fin D.c := ⟨0, by have := H.f₃.c1; omega⟩
  have key := SumClauseRegularity.inf_le ι σ₃ β _ hsum i₀
  refine ⟨fun k z hz => ?_, fun k => ?_⟩
  · simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind] at hz
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le (key k) hz)
    exact ⟨a, rfl⟩
  · simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind]
    exact Multiset.nodup_of_le (key k) ((H.ps.nod _).1.map (SumClauseRegularity.f_inj e'))

end SumClauseRegularity
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace WeightSumConjugation

theorem sumset_assoc_of_addCommMonoid {R : Type} [AddCommMonoid R] (r s t : Multiset R) :
    multisetSumset (multisetSumset r s) t = multisetSumset r (multisetSumset s t) := by
  simp only [multisetSumset, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map]
  exact Multiset.bind_congr fun a _ => Multiset.bind_congr fun b _ =>
    Multiset.map_congr rfl fun c _ => add_assoc _ _ _

theorem sumset_finsetSum_left {R I : Type} [Add R] (S : Finset I) (x : I → Multiset R) (t : Multiset R) :
    multisetSumset (∑ i ∈ S, x i) t = ∑ i ∈ S, multisetSumset (x i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [multisetSumset]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [multisetSumset, Multiset.add_bind]

theorem sum_sumset_eq_card_mul_sum (s t : Multiset ℤ) :
    (multisetSumset s t).sum = (t.card : ℤ) * s.sum + (s.card : ℤ) * t.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetSumset]
  | cons a s ih =>
    have h1 : multisetSumset (a ::ₘ s) t = t.map (a + ·) + multisetSumset s t := by simp [multisetSumset]
    rw [h1, Multiset.sum_add, ih, Multiset.sum_map_add]
    simp [Multiset.map_const']
    ring

theorem multiset_sum_finset_sum_int {I : Type} (S : Finset I) (t : I → Multiset ℤ) :
    (∑ i ∈ S, t i).sum = ∑ i ∈ S, (t i).sum := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, ih]

theorem wt_sum (s : Multiset ℤ) (e : ℤ) :
    (s.map fun a : ℤ => (e : ℂ) / 2 - (a : ℂ)).sum = (s.card : ℂ) * ((e : ℂ) / 2) - ((s.sum : ℤ) : ℂ) := by
  rw [Multiset.sum_map_sub]
  simp [Multiset.map_const', Int.cast_multiset_sum]

theorem conj_sum (s t : Multiset ℤ) (e : ℤ) (c : ℕ) (hs : s.card = c) (ht : t.card = c)
    (h : t.map (fun a : ℤ => (e : ℂ) / 2 - (a : ℂ)) = (s.map fun a : ℤ => (e : ℂ) / 2 - (a : ℂ)).map (- ·)) :
    s.sum + t.sum = (c : ℤ) * e := by
  have h2 := congrArg Multiset.sum h
  have hneg : ∀ u : Multiset ℂ, (u.map (- ·)).sum = - u.sum := by
    intro u
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a u ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih]; ring
  rw [hneg, wt_sum, wt_sum, hs, ht] at h2
  have h3 : (((s.sum + t.sum : ℤ)) : ℂ) = (((c : ℤ) * e : ℤ) : ℂ) := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    linear_combination -h2
  exact_mod_cast h3

end WeightSumConjugation
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace ConjugateEmbeddingWeightSum

theorem ram_sum (T : SharedTransferHypotheses) {p c : ℕ} [Fact p.Prime] {K : Fld} [NumberField K] (hK : Fd K) {ι : Ql p ≃+* ℂ}
    {e : ℤ} {ν : HodgeTateWeightFamily p} (π : Cusp K (Fin c)) (u : π.Unitary)
    (hinf : ∀ j : Qb →+* Ql p, π.inf (rsC K (ι.toRingHom.comp j)) = (ν j).map fun a : ℤ => (e : ℂ) / 2 - (a : ℂ))
    (hreg : DworkFamily.IsRegularHodgeTate c ν) (j j' : Qb →+* Ql p) (hc : ∀ x, ι (j' x) = star (ι (j x))) :
    (ν j).sum + (ν j').sum = (c : ℤ) * e := by
  rcases Nat.eq_zero_or_pos c with h0 | hn
  · subst h0
    rw [Multiset.card_eq_zero.1 (hreg j).2, Multiset.card_eq_zero.1 (hreg j').2]
    simp
  have hN : RegularReciprocity.Nice K := F.AutomorphyTransferEquivalence.nice_of T.brG p K hK
  have hL := T.win.laws
  have hinf' : ∀ φ : Qb →+* ℂ, π.inf (rsC K φ) = RegularReciprocity.W0.inf (RegularReciprocity.ofUnitaryCuspForm π hn u) φ :=
    fun φ => ((T.brA hL p c ι K hN).2 π hn u).2.2.1 φ
  have hAlg : RegularReciprocity.World.Alg (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π hn u} e := by
    intro φ z hz
    simp only [RegularReciprocity.World.isobaricInfinityType, Multiset.singleton_bind] at hz
    have hj : ι.toRingHom.comp (ι.symm.toRingHom.comp φ) = φ := by
      ext x; simp
    rw [← hinf', ← hj, hinf] at hz
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨a, rfl⟩
  have hbar : ∀ φ : Qb →+* ℂ, π.inf (rsC K (RegularReciprocity.conjugateEmbedding₂ φ)) = (π.inf (rsC K φ)).map (- ·) := by
    intro φ
    rw [hinf', hinf']
    exact (hL.ram K hN (RegularReciprocity.ofUnitaryCuspForm π hn u) e hAlg).2 φ
  have hj' : ι.toRingHom.comp j' = RegularReciprocity.conjugateEmbedding₂ (ι.toRingHom.comp j) := RingHom.ext fun x => by
    simp [RegularReciprocity.conjugateEmbedding₂, hc]
  apply WeightSumConjugation.conj_sum _ _ e c (hreg j).2 (hreg j').2
  rw [← hinf, ← hinf, hj', hbar]

end ConjugateEmbeddingWeightSum
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace CompositumGaloisCancel
open InducedPairPreparation UninductionStatements

theorem gal_le {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := fun _ hg x => hg ⟨x.1, h x.2⟩

theorem chain_le {K L : Fld} (h : Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => exact ih.trans h2.1

theorem comp_mul {p : ℕ} [Fact p.Prime] (j : Qb →+* Ql p) (a b : G) :
    j.comp ((a * b : G) : Qb →+* Qb) = (j.comp (a : Qb →+* Qb)).comp (b : Qb →+* Qb) := by
  ext x; simp

theorem fix {p : ℕ} [Fact p.Prime] {K : Fld} (j : Qb →+* Ql p) {g : G} (hg : g ∈ Gal K) :
    ∀ x ∈ K, j.comp (g : Qb →+* Qb) x = j x := fun x hx => by
  have h := hg ⟨x, hx⟩
  simp only [RingHom.comp_apply]
  congr 1

theorem gal_sup' (A B : Fld) : Gal (A ⊔ B) = Gal A ⊓ Gal B := IntermediateField.fixingSubgroup_sup

theorem cancel (c d m n S e' w u sX sX' Sρ Sρ' sA sA' N : ℤ) (hc : c ≠ 0) (hd : d ≠ 0) (hm : m ≠ 0)
    (hN : N = c * (n * d)) (hρ : Sρ + Sρ' = c * (d * S + n * (d * u)))
    (hΨ : m * Sρ + N * sA + (m * Sρ' + N * sA') = N * m * e')
    (hα : m * sX + d * sA + (m * sX' + d * sA') = d * m * w) (hX : sX + sX' = d * u) :
    n * (e' - w) = S := by
  subst hN
  have key : (c * d * m) * S = (c * d * m) * (n * (e' - w)) := by
    linear_combination hΨ - m * hρ - (c * n) * hα + (c * n * m) * hX
  exact (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hc hd) hm) key).symm

end CompositumGaloisCancel
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace UninductionWeightSum

theorem uninducedWeightSum_of : UninductionStatements.UninducedWeightSum := by
  intro p n _ ι K Y Y' μ r D L₂ M _ _ _ σ₂ κ J _ e τ P L₃ _ _ σ₃ e' Ψ α H
  have T := H.i.sharedTransfer
  have ps := H.ps
  have hK : FiniteDimensional ℚ K := H.hr.fd.1.fd
  have geo := ((T.brG p n K hK).1 r).2.2.2.2.2.2.2.2.1 μ |>.1 ⟨H.hr.rep, H.hr.unr, H.hr.pcr, fun j => (H.hr.reg j).2⟩
  have hμ : ∀ j j' : Qb →+* Ql p, (∀ x ∈ K, j x = j' x) → μ j = μ j' :=
    (T.win.hodge.uniq p n _ _ K μ μ (gen r) hK geo geo).2
  have hKL : K ≤ L₂ := CompositumGaloisCancel.chain_le H.f₂.extL.chain
  have hL : L₂ ≤ L₃ := CompositumGaloisCancel.chain_le H.ext.chain
  have s2 : ∀ i, σ₂ i ∈ Gal L₂ := H.f₂.splitFieldPair₃.cosetRepresentatives.1
  have s3 : ∀ i, σ₃ i ∈ Gal L₂ := fun i => CompositumGaloisCancel.gal_le hL (H.f₃.splitFieldPair₃.cosetRepresentatives.1 i)
  have e1 : ∀ (j : Qb →+* Ql p) i, μ (j.comp (σ₂ i : Qb →+* Qb)) = μ j := fun j i =>
    hμ _ _ (CompositumGaloisCancel.fix j (CompositumGaloisCancel.gal_le hKL (s2 i)))
  have hN : P.N = D.c * (n * P.d) := by simpa using Fintype.card_congr P.eN
  have hd : 0 < P.d := by
    rcases Nat.eq_zero_or_pos P.d with h0 | h0
    · have := ps.n1; rw [hN, h0] at this; simp at this
    · exact h0
  have hm : 0 < P.m := by have := ps.m2; omega
  have hc : 0 < D.c := by have := H.f₃.c1; omega
  obtain ⟨αX, aX, -⟩ := ps.autX
  obtain ⟨αA, sA⟩ := ps.sd
  have wX := (T.autPol p P.d ι (M ⊔ L₂) P.u P.νX P.X αX hd H.f₂.splitFieldPair₃.fdM aX).2
  have wA := (T.autPol p P.m ι L₂ _ P.νA P.A αA hm H.f₂.splitFieldPair₃.fdL sA.aut).2
  have gM : ∀ i, (σ₂ i)⁻¹ * σ₃ i ∈ Gal (M ⊔ L₂) := fun i => by
    rw [CompositumGaloisCancel.gal_sup']
    exact Subgroup.mem_inf.2 ⟨H.mv i, (Gal L₂).mul_mem ((Gal L₂).inv_mem (s2 i)) (s3 i)⟩
  have e2 : ∀ (j : Qb →+* Ql p) i, P.νX (j.comp (σ₂ i : Qb →+* Qb)) = P.νX (j.comp (σ₃ i : Qb →+* Qb)) := fun j i => by
    rw [show σ₃ i = σ₂ i * ((σ₂ i)⁻¹ * σ₃ i) by group, CompositumGaloisCancel.comp_mul]
    exact ((wX (j.comp (σ₂ i : Qb →+* Qb))).1 _ (gM i)).symm
  have e3 : ∀ (j : Qb →+* Ql p) i, P.νA (j.comp (σ₃ i : Qb →+* Qb)) = P.νA j := fun j i => (wA j).1 _ (s3 i)
  refine ⟨fun j j' hcj => ?_, fun j => ?_⟩
  · obtain ⟨uX, -, -⟩ := aX.conjSelfDual₂
    obtain ⟨uα, -, -⟩ := H.aα.conjSelfDual₂
    have hΨ := ConjugateEmbeddingWeightSum.ram_sum T H.ext.fd Ψ H.aΨ.uni H.aΨ.inf H.aΨ.reg j j' hcj
    have hα := ConjugateEmbeddingWeightSum.ram_sum T H.f₃.splitFieldPair₃.fdM α uα H.aα.inf H.aα.reg j j' hcj
    have hX0 := ConjugateEmbeddingWeightSum.ram_sum T H.f₂.splitFieldPair₃.fdM αX uX aX.inf aX.reg j j' hcj
    have hXi : ∀ i, (P.νX (j.comp (σ₂ i : Qb →+* Qb))).sum + (P.νX (j'.comp (σ₂ i : Qb →+* Qb))).sum =
        (P.d : ℤ) * P.u := fun i =>
      ConjugateEmbeddingWeightSum.ram_sum T H.f₂.splitFieldPair₃.fdM αX uX aX.inf aX.reg _ _ fun x => hcj _
    have hρ : ∀ j : Qb →+* Ql p, (P.μρ j).sum =
        ∑ i, ((P.d : ℤ) * (μ j).sum + (n : ℤ) * (P.νX (j.comp (σ₂ i : Qb →+* Qb))).sum) := fun j => by
      rw [ps.wρ]
      simp only [inducedWeights]
      rw [WeightSumConjugation.multiset_sum_finset_sum_int]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [WeightSumConjugation.sum_sumset_eq_card_mul_sum, (aX.reg _).2, (H.hr.reg _).2, e1 j i]
    have hsρ : (P.μρ j).sum + (P.μρ j').sum =
        (D.c : ℤ) * ((P.d : ℤ) * ((μ j).sum + (μ j').sum) + (n : ℤ) * ((P.d : ℤ) * P.u)) := by
      rw [hρ, hρ, ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun i _ => (show ((P.d : ℤ) * (μ j).sum + (n : ℤ) * (P.νX (j.comp (σ₂ i : Qb →+* Qb))).sum) +
          ((P.d : ℤ) * (μ j').sum + (n : ℤ) * (P.νX (j'.comp (σ₂ i : Qb →+* Qb))).sum) =
          (P.d : ℤ) * ((μ j).sum + (μ j').sum) + (n : ℤ) * ((P.d : ℤ) * P.u) by linear_combination (n : ℤ) * hXi i)]
      simp [Finset.sum_const, Finset.card_univ]
    rw [WeightSumConjugation.sum_sumset_eq_card_mul_sum, WeightSumConjugation.sum_sumset_eq_card_mul_sum, (sA.aut.reg j).2, (sA.aut.reg j').2, ps.card j, ps.card j'] at hΨ
    rw [WeightSumConjugation.sum_sumset_eq_card_mul_sum, WeightSumConjugation.sum_sumset_eq_card_mul_sum, (sA.aut.reg j).2, (sA.aut.reg j').2, (aX.reg j).2, (aX.reg j').2] at hα
    have hN' : (P.N : ℤ) = (D.c : ℤ) * ((n : ℤ) * (P.d : ℤ)) := by rw [hN]; push_cast; ring
    push_cast at hΨ hα
    exact CompositumGaloisCancel.cancel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by exact_mod_cast hc.ne') (by exact_mod_cast hd.ne')
      (by exact_mod_cast hm.ne') hN' hsρ hΨ hα hX0
  · rw [ps.wρ]
    show multisetSumset (∑ i, multisetSumset (μ (j.comp (σ₂ i : Qb →+* Qb))) (P.νX (j.comp (σ₂ i : Qb →+* Qb)))) (P.νA j) = _
    rw [WeightSumConjugation.sumset_finsetSum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e1 j i, e2 j i, e3 j i, WeightSumConjugation.sumset_assoc_of_addCommMonoid]

end UninductionWeightSum
end DeRhamReciprocity.N
end
end
section

namespace DeRhamReciprocity.N.UninductionStatements

theorem uninducedIsAlgebraicRegular_holds : UninducedIsAlgebraicRegular := SumClauseRegularity.uninducedIsAlgebraicRegular_of
theorem uninducedWeightSum_holds : UninducedWeightSum := UninductionWeightSum.uninducedWeightSum_of

end DeRhamReciprocity.N.UninductionStatements

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.InducedRepEquiv

theorem isInd_equiv {p n m : ℕ} [Fact p.Prime] {k K : Fld} {I I' : Type} (ε : I' ≃ I) {x : I → G}
    {σ : G → GL (Fin m) (Ql p)} {r : G → GL (Fin n) (Ql p)} (h : RegularReciprocity.IsInd k K x σ r) :
    RegularReciprocity.IsInd k K (x ∘ ε) σ r := by
  obtain ⟨⟨h1, h2⟩, e, he⟩ := h
  refine ⟨⟨fun i => h1 (ε i), fun g hg => ?_⟩, e.trans (LinearEquiv.funCongrLeft (Ql p) (Fin m → Ql p) ε), ?_⟩
  · obtain ⟨i, hi, hu⟩ := h2 g hg
    refine ⟨ε.symm i, by simpa using hi, fun i' hi' => ?_⟩
    rw [Equiv.eq_symm_apply]
    exact hu _ hi'
  · intro g hg v i i' hi
    simp only [LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Function.comp_apply]
    exact he g hg v (ε i) (ε i') hi

end DeRhamReciprocity.DeRhamPotentialAutomorphy.InducedRepEquiv
end
