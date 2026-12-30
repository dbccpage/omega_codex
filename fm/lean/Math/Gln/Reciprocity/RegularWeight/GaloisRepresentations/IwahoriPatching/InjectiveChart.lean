import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.TangentBound
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements FramedDeformation.PatchedFullnessProof

noncomputable section
namespace FramedDeformation.FullInjectiveAssembly
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}

set_option maxHeartbeats 1600000 in
theorem fullInjective_of_chart (hCx : ComplexConjugationStatement) (hUL : UltralimitExistsUnique) (hGR : PatchedRingMapShape) (hSd : FramedDeformation.PatchedFullnessStatements.Seed) (hPB : DilatedPointsGivePatchedPoints₂) (hCN : CongruenceImpliesNear) (hPZ : PointsDetectZero)
    (hGl : Glue) (hFb : Fib) (hCV : ConjugationFrameVariableCount) (hTC : TrC) (hPG : PtGlue) (hCD : CopDom) (hCh : Chart)
    (hRG : BlockGroupRigidity) (hRp : BlockRepresentationFromTraces) (hCe : CentraliserOverDomain) (hInj : DilInj) (hFD : FramedDeformation.T.FibDim) : FramedDeformation.IwahoriSelfPatching.T.FullInjective := by
  intro l _ E m q k D₀ D U ex Q Z Dn B η X z₀ ξ₀ hOk hA hC hAI hξ hξα hξη
  have fd := hOk.fd
  have hm := hOk.pos
  obtain ⟨hLF, hPf, v₀, hc1, hc2, hc3⟩ := hCx l E m D hOk
  set c₀ : G := (D.c v₀ : G) with hc₀
  have hc0F : c₀ ∈ Gal D.F := (D.c v₀).2
  obtain ⟨ϖ, hϖ⟩ := (LocalLiftingRing.oEx l E fd).2.1
  choose a ha using fun γ : ℕ → G => (hUL l E U (fun n => D.a (γ n)) fd).1
  have hsym : D.pol → D.a c₀ = 1 := fun p => hOk.sym p v₀
  have hGRs := hGR l E m q k D U Z c₀ hc3 a (OE E) ξ₀ (fun γ => a γ.1) hA hLF hc0F hc1 hc2 hsym ha
    (fun γ => rfl)
  obtain ⟨hs1, hSp, hReg, hTr⟩ := hSd l E m q k D U Z ξ₀ hOk hξ
  obtain ⟨ε, hε, hRig⟩ := hRG l E m D.pol (GaloisSequenceSubgroup₂ D) (thC D c₀ hc3) (fun γ => a γ.1) (tP Z ξ₀) (valueAtConstant Z c₀ ξ₀)
    fd hm hGRs hSp
  set ε₁ := min ε (1 / 2) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁1 : ε₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hRig₁ : RigAt D.pol (thC D c₀ hc3) (fun γ => a γ.1) (tP Z ξ₀) (valueAtConstant Z c₀ ξ₀) ε₁ :=
    rigMono _ _ _ _ _ (min_le_left _ _) hRig
  obtain ⟨c, hRep⟩ := hRp l E m ϖ D.pol (GaloisSequenceSubgroup₂ D) (thC D c₀ hc3) (fun γ => a γ.1) (tP Z ξ₀) (valueAtConstant Z c₀ ξ₀) fd
    hϖ hm (conj_sequence_involutive D c₀ hc3 hc2) hGRs hSp hReg
  obtain ⟨K₀, hK⟩ := hCN l E ϖ ε₁ fd hϖ hε₁0
  obtain ⟨g₀, hg₀, M₀, hM⟩ := hPB l E m q k D₀ D U ex Q Z Dn B η X z₀ ξ₀ ϖ ε₁ hOk hC hAI hξ hϖ hε₁0 hε₁1
  obtain ⟨B', ι, z', hB'd, hz'ι, hιinj, hB'dim, hιM, hiso'⟩ := hInj l E ϖ B z₀ D₀ (M₀ + c + K₀) fd hϖ
    hAI.dom hAI.dim
  have hPts := hM (M₀ + c + K₀) (by omega) B' ι hιM
  have hap : ∀ γ : GaloisSequenceSubgroup₂ D, ∃ γ' : ℕ → G, (∀ n, γ' n ∈ Dn n) ∧ Z.r γ' = Z.r γ.1 ∧
      ((∀ n, γ.1 n ∈ Dn n) → γ' = γ.1) := by
    intro γ
    by_cases hγ : ∀ n, γ.1 n ∈ Dn n
    · exact ⟨γ.1, hγ, rfl, fun _ => rfl⟩
    · obtain ⟨γ', h1, h2⟩ := hA.denseApproximation Dn hAI.den γ.1 (fun n => γ.2 n trivial)
      exact ⟨γ', h1, h2, fun h => absurd h hγ⟩
  choose γ' hγ'D hγ'r hγ'e using hap
  have hDnF : ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n) → IsSequenceInSubgroup (Gal D.F) γ :=
    fun γ hγ n => hLF ((hAI.den n).1 (hγ n))
  have htrξ : ∀ γ, (∀ n, γ n ∈ Dn n) → ξ₀ (Z.r γ).toBlocks₁₁.trace = z₀ (X γ) :=
    fun γ hγ => hTr Dn (fun γ => z₀ (X γ)) hAI.seed γ hγ (hDnF γ hγ)
  let Xv : GaloisSequenceSubgroup₂ D → B'.R := fun γ => ι (X (γ' γ))
  have hPts' : ∀ w : Pt B', w (ι g₀) ≠ 0 → ∃ ψ : Pt Z.R, (∀ v, (Z.α v).map ψ = 1) ∧
      (∀ i b, ψ (Z.η i b) = w (ι (η i b))) ∧ ψ.comp Z.f ∈ V D.R₀ D.J ∧
      (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → Nr ε₁ ((Z.r γ).map ψ) ((Z.r γ).map ξ₀)) ∧
      ∀ γ : GaloisSequenceSubgroup₂ D, ψ (Z.r γ.1).toBlocks₁₁.trace = w (Xv γ) := by
    intro w hw
    obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hPts w hw
    refine ⟨ψ, h1, h2, h3, h4, fun γ => ?_⟩
    rw [← hγ'r γ]; exact h5 _ (hγ'D γ)
  have hXv : ∀ γ : GaloisSequenceSubgroup₂ D, z' (Xv γ) = (tP Z ξ₀ γ).toBlocks₁₁.trace ∧
      Xv γ - algebraMap _ _ (tP Z ξ₀ γ).toBlocks₁₁.trace ∈ spanAlgebraMapPow ϖ (M₀ + c + K₀) B'.R := by
    intro γ
    have e1 : (tP Z ξ₀ γ).toBlocks₁₁.trace = z₀ (X (γ' γ)) := by
      rw [← htrξ _ (hγ'D γ), hγ'r γ, trMap ξ₀]; rfl
    rw [e1]
    refine ⟨by rw [← hz'ι]; rfl, ?_⟩
    have : Xv γ - algebraMap _ _ (z₀ (X (γ' γ))) = ι (X (γ' γ) - algebraMap _ _ (z₀ (X (γ' γ)))) := by
      rw [map_sub, AlgHom.commutes]
    rw [this]; apply hιM; simp
  have hg₀' : ι g₀ ≠ 0 := fun h => hg₀ (hιinj (by rw [h, map_zero]))
  obtain ⟨ρ, ρc, hGRρ, hρcz, hρcC, hρ⟩ := hRep B' z' Xv (ι g₀) (M₀ + c + K₀) (by omega) hB'd hg₀' hXv
    (fun w hw => by
      obtain ⟨ψ, -, -, -, -, h5⟩ := hPts' w hw
      refine ⟨tP Z ψ, valueAtConstant Z c₀ ψ, hGR l E m q k D U Z c₀ hc3 a (Ql l) ψ (fun γ => (a γ.1 : Ql l)) hA hLF
        hc0F hc1 hc2 hsym ha (fun γ => rfl), fun γ => ?_⟩
      rw [← h5 γ, trMap ψ]; rfl)
  have hnear : ∀ w : Pt B', (∀ γ, Nr ε₁ ((ρ γ).map w) (tP Z ξ₀ γ)) ∧ Nr ε₁ (ρc.map w) (valueAtConstant Z c₀ ξ₀) :=
    fun w => ⟨fun γ => hK (M₀ + c + K₀ - c) (by omega) B' w _ _ (ρ γ) (tP Z ξ₀ γ) (hρ γ).2.2,
      hK _ (by omega) B' w _ _ ρc (valueAtConstant Z c₀ ξ₀) hρcC⟩
  haveI : Fintype (FramedPlace D.F D.T) := @Fintype.ofFinite _ hPf
  obtain ⟨Ω, j, xs, y, hΩd, hjinj, hΩdim, hxm, hyj, hyx, hker⟩ :=
    hCD l E B' z' (ConjugationFrameVariables m D.pol hm (FramedPlace D.F D.T)) D₀ fd hB'd hB'dim
  have hvm : ∀ x, vg m D.pol hm xs x ∈ maximalIdeal Ω.R := by
    intro x; unfold vg; split_ifs
    exacts [hxm _, zero_mem _]
  obtain ⟨g, g', hg, hg', hgg', hg'g, hcrd, hgI⟩ := hCh m D.pol Ω.R (vg m D.pol hm xs) hvm
  choose α α' hα1 hα2 hα3 hα4 hα5 hα6 using
    fun v : FramedPlace D.F D.T => hCh m D.pol Ω.R (fun x => xs (Sum.inr (v, x))) (fun x => hxm _)
  have hgm : ∀ i j, (g - 1) i j ∈ maximalIdeal Ω.R ∧ (g' - 1) i j ∈ maximalIdeal Ω.R := hgI _ le_rfl hvm
  have hαm : ∀ v, IsIdentityComponentMultiplierOne D.pol (α v) ∧ ∀ i j, (α v - 1) i j ∈ maximalIdeal Ω.R :=
    fun v => ⟨hα1 v, fun i j => (hα6 v _ le_rfl (fun x => hxm _) i j).1⟩
  have hLPolynomialBoundOfNewton := hGl l E m q k D U ex Q Z c₀ hc3 a ξ₀ ε₁ B' Ω j ρ ρc g g' α (fun i b => ι (η i b)) Xv (ι g₀)
    hOk hA hC hLF hc0F hc1 hc2 hsym ha hRig₁ hGRρ hnear (fun γ => (hρ γ).2.1) hPts' hg hg' hgg' hg'g hgm hαm
  let I := (GaloisSequenceSubgroup₂ D × (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) ⊕ ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) ⊕
    (FramedPlace D.F D.T × (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) ⊕ (Fin q × Fin k)
  let yI : I → Z.R.R := Sum.elim (fun p => Z.r p.1.1 p.2.1 p.2.2) (Sum.elim (fun p => Z.r (cst c₀) p.1 p.2)
    (Sum.elim (fun p => Z.α p.1 p.2.1 p.2.2) (fun p => Z.η p.1 p.2)))
  let vI : I → Ω.R := Sum.elim (fun p => (g * (ρ p.1).map j * g') p.2.1 p.2.2)
    (Sum.elim (fun p => (g * ρc.map j * g') p.1 p.2)
    (Sum.elim (fun p => α p.1 p.2.1 p.2.2) (fun p => j (ι (η p.1 p.2)))))
  have hG0 : j (ι g₀) ≠ 0 := fun h => hg₀' (hjinj (by rw [h, map_zero]))
  have hgen : ∀ (r : Z.R.R) (K : ℕ), ∃ b ∈ Algebra.adjoin (OE E) (Set.range yI),
      r - b ∈ maximalIdeal Z.R.R ^ K := by
    intro r K
    obtain ⟨b, hb, hrb⟩ := hA.gen v₀ r K
    refine ⟨b, Algebra.adjoin_mono ?_ hb, hrb⟩
    rintro x (⟨γ, hγ, i, j', rfl⟩ | ⟨i, j', rfl⟩ | ⟨v, i, j', rfl⟩ | ⟨i, b', rfl⟩)
    · exact ⟨Sum.inl (⟨γ, fun n _ => hγ n⟩, i, j'), rfl⟩
    · exact ⟨Sum.inr (Sum.inl (i, j')), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl (v, i, j'))), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (i, b'))), rfl⟩
  have hagr : ∀ w : Pt Ω, w (j (ι g₀)) ≠ 0 → ∃ ψ' : Pt Z.R, (∀ i, ψ' (yI i) = w (vI i)) ∧
      ψ'.comp Z.f ∈ V D.R₀ D.J := by
    intro w hw
    obtain ⟨ψ', h1, h2, h3, h4, h5⟩ := hLPolynomialBoundOfNewton w hw
    refine ⟨ψ', ?_, h5⟩
    rintro (⟨γ, i, j'⟩ | ⟨i, j'⟩ | ⟨v, i, j'⟩ | ⟨i, b'⟩)
    · exact congrFun (congrFun (h1 γ) i) j'
    · exact congrFun (congrFun h2 i) j'
    · exact congrFun (congrFun (h3 v) i) j'
    · exact h4 i b'
  obtain ⟨ψ, hψv, hψl⟩ := hPG l E Z.R Ω I yI vI (j (ι g₀)) fd hΩd (lNe Ω y) hG0 hgen
    (fun w hw => (hagr w hw).imp fun _ h => h.1)
  have hψr : ∀ γ : GaloisSequenceSubgroup₂ D, (Z.r γ.1).map ψ = g * (ρ γ).map j * g' := fun γ => by
    ext i j'; exact hψv (Sum.inl (γ, i, j'))
  have hψc : (Z.r (cst c₀)).map ψ = g * ρc.map j * g' := by
    ext i j'; exact hψv (Sum.inr (Sum.inl (i, j')))
  have hψα : ∀ v, (Z.α v).map ψ = α v := fun v => by
    ext i j'; exact hψv (Sum.inr (Sum.inr (Sum.inl (v, i, j'))))
  have hψη : ∀ i b, ψ (Z.η i b) = j (ι (η i b)) := fun i b => hψv (Sum.inr (Sum.inr (Sum.inr (i, b))))
  have hψtr : ∀ γ, (∀ n, γ n ∈ Dn n) → ψ (Z.r γ).toBlocks₁₁.trace = j (ι (X γ)) := by
    intro γ hγ
    have hγL : γ ∈ GaloisSequenceSubgroup₂ D := fun n _ => (hAI.den n).1 (hγ n)
    rw [trMap ψ, show (Z.r γ).map ψ = _ from hψr ⟨γ, hγL⟩, hTC m D.pol Ω.R g g' _ hg hg' hg'g, ← trMap j,
      (hρ _).2.1]
    show j (ι (X (γ' ⟨γ, hγL⟩))) = _
    rw [hγ'e _ hγ]
  have hyker : RingHom.ker y ≤ maximalIdeal Ω.R := kerLe y
  have hgI' := hgI (RingHom.ker y) hyker (fun x => by
    unfold vg; split_ifs
    exacts [hyx _, zero_mem _])
  have hg1 : g.map y = 1 := map_eq_one_of_sub_one_mem_ker Ω y g fun i j' => (hgI' i j').1
  have hg'1 : g'.map y = 1 := map_eq_one_of_sub_one_mem_ker Ω y g' fun i j' => (hgI' i j').2
  have hα1' : ∀ v, (α v).map y = 1 := fun v =>
    map_eq_one_of_sub_one_mem_ker Ω y (α v) fun i j' => (hα6 v (RingHom.ker y) hyker (fun x => hyx _) i j').1
  have hyψ : (OPt.pt y).comp ψ = OPt.pt ξ₀ := by
    apply hψl
    rintro (⟨γ, i, j'⟩ | ⟨i, j'⟩ | ⟨v, i, j'⟩ | ⟨i, b'⟩)
    · have e := yConj Ω B' j y g g' (ρ γ) hg1 hg'1
      rw [hyj, (hρ γ).1] at e
      exact congrArg (Algebra.ofId (OE E) (Ql l)) (congrFun (congrFun e i) j').symm
    · have e := yConj Ω B' j y g g' ρc hg1 hg'1
      rw [hyj, hρcz] at e
      exact congrArg (Algebra.ofId (OE E) (Ql l)) (congrFun (congrFun e i) j').symm
    · have e1 := congrFun (congrFun (hα1' v) i) j'
      have e2 := congrFun (congrFun (hξα v) i) j'
      exact congrArg (Algebra.ofId (OE E) (Ql l)) (e2.trans e1.symm)
    · have e : y (j (ι (η i b'))) = z₀ (η i b') := by rw [← hz'ι, ← hyj]; rfl
      have e2 : ξ₀ (Z.η i b') = y (j (ι (η i b'))) := by rw [e, hAI.eta, hξη]
      exact congrArg (Algebra.ofId (OE E) (Ql l)) e2
  have hJ : D.J.map Z.f ≤ RingHom.ker ψ := by
    rw [Ideal.map_le_iff_le_comap]; intro r hr
    rw [Ideal.mem_comap, RingHom.mem_ker]
    apply hPZ l E Ω (ψ (Z.f r)) (j (ι g₀)) fd hΩd (lNe Ω y) hG0
    intro w hw
    obtain ⟨ψ', h1, h2⟩ := hagr w hw
    have e := hψl w ψ' h1
    have : w (ψ (Z.f r)) = ψ' (Z.f r) := by rw [← e]; rfl
    rw [this]; exact RingHom.mem_ker.1 (h2 hr)
  have hkξ : RingHom.ker ψ ≤ RingHom.ker ξ₀ := by
    intro x hx
    rw [← ptKer Z.R ξ₀, RingHom.mem_ker, ← hyψ, AlgHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]
  have hFib := hFb l E m q k D₀ D U ex Q Z Dn B η X z₀ ξ₀ c₀ hc3 a hm B' Ω ι z' j y xs ρ ρc g g' α ψ hCe hOk
    hAI hξα hξη htrξ hGRs hSp hz'ι hiso' hyj hyx hker (fun γ => (hρ γ).1) hρcz hg hgg' hg'g hcrd
    (fun v x => hα5 v x) hψr hψc hψα hψη hψtr hyψ
  have hdim := hFD l E Z.R Ω ψ (OPt.pt y) (D₀ + Fintype.card (ConjugationFrameVariables m D.pol hm (FramedPlace D.F D.T))) fd hΩd hΩdim
    hFib
  refine ⟨Ω, ψ, j.comp ι, hΩd, hjinj.comp hιinj, hJ, hkξ, fun D₁ hD₁ => le_trans ?_ hdim, fun γ hγ => hψtr γ hγ⟩
  have hcard := hCV m D.pol hm (FramedPlace D.F D.T)
  have : D₁ + 1 ≤ D₀ + Fintype.card (ConjugationFrameVariables m D.pol hm (FramedPlace D.F D.T)) + 1 := by
    generalize Nat.card (Omg m D.pol) * (Nat.card (FramedPlace D.F D.T) + 1) = N at hD₁ hcard
    split_ifs at hD₁ hcard <;> omega
  exact_mod_cast this
end FramedDeformation.FullInjectiveAssembly
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation.DeterminantUnitTraceInverse
variable {m : ℕ}

theorem detUnit {A : Type} [CommRing A] [IsLocalRing A] (a : Matrix (Fin m) (Fin m) A)
    (h : ∀ i j, (a - 1) i j ∈ maximalIdeal A) : IsUnit a.det := by
  have e : a.map (residue A) = 1 := by
    ext i j
    have h2 := (IsLocalRing.residue_eq_zero_iff _).2 (h i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h2
    rw [Matrix.map_apply, h2, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have h1 : residue A a.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, e, Matrix.det_one]
  by_contra hu
  have h3 : a.det ∈ maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).2 hu
  rw [← IsLocalRing.residue_eq_zero_iff, h1] at h3
  exact one_ne_zero h3

theorem trInv {A : Type} [CommRing A] [IsLocalRing A] (M N α : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) A)
    (h12 : α.toBlocks₁₂ = 0) (h21 : α.toBlocks₂₁ = 0) (hm : ∀ i j, (α - 1) i j ∈ maximalIdeal A)
    (h : M * α = α * N) : M.toBlocks₁₁.trace = N.toBlocks₁₁.trace := by
  set a := α.toBlocks₁₁ with ha
  have e1 : (M * α).toBlocks₁₁ = M.toBlocks₁₁ * a := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks α]
    rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, h21, Matrix.mul_zero, add_zero]
  have e2 : (α * N).toBlocks₁₁ = a * N.toBlocks₁₁ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks N, ← Matrix.fromBlocks_toBlocks α]
    rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, h12, Matrix.zero_mul, add_zero]
  have e : M.toBlocks₁₁ * a = a * N.toBlocks₁₁ := by rw [← e1, ← e2, h]
  have hu : IsUnit a.det := detUnit a fun i j => by
    have := hm (Sum.inl i) (Sum.inl j)
    simpa [ha, Matrix.toBlocks₁₁, Matrix.one_apply] using this
  have hN : N.toBlocks₁₁ = a⁻¹ * (M.toBlocks₁₁ * a) := by
    rw [e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul a hu, Matrix.one_mul]
  rw [hN, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv a hu, Matrix.mul_one]

end FramedDeformation.DeterminantUnitTraceInverse
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.KernelCompositionRelation
open FramedDeformation.GlobalPatchedRing FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃ FramedDeformation.GlobalPatchedRing.AdjointLieAlgebra FramedDeformation.GlobalPatchedRing.NilpotentCoefficientSetting

theorem kerComp {l : ℕ} [Fact l.Prime] {E : Cf l} {R₀ R Ω : CompleteNoetherianLocalAlgebra E} (f : R₀.R →ₐ[OE E] R.R)
    (ψ : R.R →ₐ[OE E] Ω.R) : RingHom.ker (ψ.comp f) = (RingHom.ker ψ).comap f := by
  ext x; simp [RingHom.mem_ker]

theorem largePrimeWithTraces_of (h1 : ExistsPatchedRing) (h2 : PatchedRingGeneration) (h3 : PatchedRingTangent) (h4 : PatchedRingPoints) (h5 : FramedDeformation.IwahoriSelfPatching.T.FullInjective) (h6 : FramedDeformation.IwahoriSelfPatching.T.FastConvergence)
    (hE : FramedDeformation.IwahoriSelfPatching.T.RelativeDimensionBound) (hW : FramedDeformation.T.PoitouTateModPrimePow) : FramedDeformation.IwahoriSelfPatching.T.LargePrimeWithTraces := by
  intro l _ E m q D₀ D Q U Dn B η X z₀ hD hTW hI
  obtain ⟨ϖ, b, N, N₀, A, Λ, u, j, a₀, rt, ε, β, hϖ, hA, hN, hP, h0, hε, hQ, hβ⟩ := hTW
  obtain ⟨W⟩ := h1 l E m q 1 D U (fun _ => 1) Q (fun n => N₀ + n) hD fun n => (hQ n).1
  obtain ⟨Nf, hNf, hap⟩ := h6 l E m q 1 D U (fun _ => 1) Q W hI.free
  have PA := h2 l E m q 1 D U (fun _ => 1) Q W hD hI.free
  have PB := h3 l E m q 1 D U (fun _ => 1) Q (fun n => N₀ + n) W hD fun n => (hQ n).1
  have PC := h4 l E m q 1 D U (fun _ => 1) Q W hD
  generalize W.pat = Z at PA PB PC hap
  have := hP.fin
  obtain ⟨ξ₀, r0, α0, η0⟩ := PB.ptO D.R' hD.lift hD.unr
  obtain ⟨xx, rx, αx, ηx, hq⟩ := PB.ptL Λ rt hP.fin hP.lift hP.unr
  obtain ⟨n, hn⟩ := hq.exists
  have q1 := hW l N₀ D.F Λ.R (Omg m D.pol) _ ε D.T D.c q 1 (Q n) _ β (adjoint_cohomology_setting hD hP.lift hP.unr h0 hε)
    (taylorWiles_mono_baseField (hQ n).1) (inv_e hD hP.lift hP.unr (hQ n).1 (fun _ => 1)) (hQ n).2
  have q2 := hn _ _ (qPrj_of_dvd hβ q1)
  have e0 := ends hD PA hϖ (N := N) (by omega) j a₀ xx ξ₀ rx αx ηx r0 α0 η0
    fun g hg i i' s hs => (hP.ends g hg i i' s hs).1
  obtain ⟨Ω, ψ, ι, hΩ, hι, hJ, hk, hdim, hX⟩ :=
    h5 l E m q 1 D₀ D U (fun _ => 1) Q Z Dn B η X z₀ ξ₀ hD PA PC hI r0 α0 η0
  have hp : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime _
  refine ⟨Nf, Ω, ι, ψ.comp Z.f, hNf, hΩ, hι, ?_, fun d hd => ?_, fun P g hg γ hγ => ?_⟩
  · intro r hr
    rw [RingHom.mem_ker, AlgHom.comp_apply]
    exact hJ (Ideal.mem_map_of_mem _ hr)
  · have lo := hdim (d + (Nat.card (Omg m D.pol) + q * 1)) (by
      generalize (if D.pol then 0 else 1 : ℕ) = δ at hd ⊢
      rw [mul_add, mul_one]; omega)
    have up := hE l E ϖ b N d _ D.R₀ Z.R A u Z.f Λ.R xx j ξ₀ a₀ (RingHom.ker ψ) hD.fd hϖ hN hA q2 e0 hp hk lo
    rw [kerComp]; exact up
  · have hgF : g ∈ Gal D.F := framedPlace_decompositionGroup_le (D := D) (Sum.inl P) hg
    have hγF : IsSequenceInSubgroup (Gal D.F) γ := fun n =>
      (IntermediateField.fixingSubgroup_le hD.cm.le) ((hI.den n).1 (hγ n).1)
    have hr : Z.r γ = Z.r (fun _ => g) := hap γ (fun _ => g) hγF (fun _ => hgF) fun n => (hγ n).2
    have hcl := PA.cls (Sum.inl P) g hg
    have htr := FramedDeformation.DeterminantUnitTraceInverse.trInv _ _ _ (PA.gz (Sum.inl P)).1.1 (PA.gz (Sum.inl P)).1.2.1 (PA.gz (Sum.inl P)).2 hcl
    rw [AlgHom.comp_apply, FramedDeformation.PatchedFullnessProof.trMap Z.f, htr]
    show ψ (Z.r fun _ => g).toBlocks₁₁.trace = _
    rw [← hr]
    exact hX γ fun n => (hγ n).1

end FramedDeformation.KernelCompositionRelation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.RealPlaceDimensionSum
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

abbrev RealPlacePairIndex (F : Fld) (m : ℕ) : Type := InfinitePlace F × Sym2 (Fin m)

def vv (D : GlobalLiftingData l E m) (w : RealPlacePairIndex D.F m) : D.R₀.R :=
  Sym2.lift ⟨fun i j => D.ρ (Sum.inr w.1) (D.c w.1) (Sum.inl (min i j)) (Sum.inr (max i j)) -
    algebraMap _ _ (D.R' (D.c w.1) (Sum.inl (min i j)) (Sum.inr (max i j))),
    fun i j => by simp only [min_comm, max_comm]⟩ w.2

structure LocalDimensionConditions (D : GlobalLiftingData l E m) (P : D.T) (ρb : Rep m (kl l)) (Rv : CompleteNoetherianLocalAlgebra E) (ρ : Rep m Rv.R)
    (f : Rv.R →ₐ[OE E] D.R₀.R) : Prop where
  res : ∀ g ∈ loc D.L P.1, ∀ i j, (ρb g).val i j = rs E ((D.R' g).toBlocks₁₁ i j)
  univ : IsUniv E (loc D.L P.1) ρb Rv ρ
  comp : ∀ g ∈ loc D.L P.1, (ρ g).val.map f = (D.ρ (Sum.inl P) g).toBlocks₁₁

namespace T
def Fac : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m), D.Ok → ∀ P : D.T,
  ∃ (ρb : Rep m (kl l)) (Rv : CompleteNoetherianLocalAlgebra E) (ρ : Rep m Rv.R) (f : Rv.R →ₐ[OE E] D.R₀.R), LocalDimensionConditions D P ρb Rv ρ f
def Surj : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m g : ℕ) (D : GlobalLiftingData l E m) (ε : Fin g ≃ RealPlacePairIndex D.F m)
  (ρb : D.T → Rep m (kl l)) (Rv : D.T → CompleteNoetherianLocalAlgebra E) (ρ : ∀ P, Rep m (Rv P).R)
  (fv : ∀ P, (Rv P).R →ₐ[OE E] D.R₀.R) (R : CompleteNoetherianLocalAlgebra E) (f : ∀ P, (Rv P).R →ₐ[OE E] R.R) (x : Fin g → R.R)
  (Φ : R.R →ₐ[OE E] D.R₀.R), D.Ok → D.pol → (∀ P, LocalDimensionConditions D P (ρb P) (Rv P) (ρ P) (fv P)) →
  IsCop Rv g R f x → (∀ P, Φ.comp (f P) = fv P) → (∀ k, Φ (x k) = vv D (ε k)) → Function.Surjective Φ
end T

theorem realPlaceVariable_mem_maximalIdeal (D : GlobalLiftingData l E m) (hD : D.Ok) (w : RealPlacePairIndex D.F m) : vv D w ∈ maximalIdeal D.R₀.R := by
  obtain ⟨v, s⟩ := w
  induction s using Sym2.ind with
  | h i j =>
    exact (hD.locR.1 (Sum.inr v)).red _ (Subgroup.mem_zpowers _) (Sum.inl (min i j)) (Sum.inr (max i j))

theorem card_realPlaceVariables (D : GlobalLiftingData l E m) (hD : D.Ok) :
    Nat.card (RealPlacePairIndex D.F m) = (m * (m + 1) / 2) * Module.finrank ℚ D.F := by
  rw [Nat.card_prod, FramedDeformation.TangentDerivationConjugation.card_inf D.F hD.cm.tr, Nat.card_eq_fintype_card, Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (m + 1), Nat.mul_comm]

theorem dimSum (hF : T.Fac) (hS : T.Surj) : FramedDeformation.IwahoriSelfPatching.T.DimSum := by
  intro l _ E m D 𝔮 e hD hp hq hdim
  choose ρb Rv ρ fv hL using hF l E m D hD
  have : NumberField D.F := { to_finiteDimensional := hD.cm.tr.1 }
  let ε := (Finite.equivFin (RealPlacePairIndex D.F m)).symm
  obtain ⟨⟨R, f, x, hC⟩, -⟩ := PolarisedDeformation.C.cop l E D.T Rv (Nat.card (RealPlacePairIndex D.F m)) hD.fd
  obtain ⟨Φ, ⟨hΦ1, hΦ2⟩, -⟩ := hC.up D.R₀ fv (fun k => vv D (ε k)) (fun k => realPlaceVariable_mem_maximalIdeal D hD _)
  have hsur := hS l E m _ D ε ρb Rv ρ fv R f x Φ hD hp hL hC hΦ1 hΦ2
  let I : ∀ P : D.T, Ideal (Rv P).R := fun P => 𝔮.comap (fv P)
  have h1 := (PolarisedDeformation.C.copDim l E D.T Rv _ R f x I e hD.fd hC fun P =>
    hdim P (ρb P) (Rv P) (ρ P) (fv P) (hL P).res (hL P).univ (hL P).comp).2
  have hle : loI f I ≤ 𝔮.comap (Φ : R.R →+* D.R₀.R) := by
    refine iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun r hr => ?_
    change Φ (f P r) ∈ 𝔮
    rw [← AlgHom.comp_apply, hΦ1 P]; exact hr
  have h2 : quotientKrullDim D.R₀ 𝔮 ≤ quotientKrullDim R (𝔮.comap (Φ : R.R →+* D.R₀.R)) :=
    ringKrullDim_le_of_surjective (Ideal.quotientMap 𝔮 (Φ : R.R →+* D.R₀.R) le_rfl)
      (Ideal.quotientMap_surjective hsur)
  have h3 : quotientKrullDim R (𝔮.comap (Φ : R.R →+* D.R₀.R)) ≤ quotientKrullDim R (loI f I) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
  refine h2.trans (h3.trans (h1.trans ?_))
  rw [card_realPlaceVariables D hD]
  exact le_of_eq (by push_cast; ring)

end FramedDeformation.RealPlaceDimensionSum
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.RealPlaceSurjectivity
open FramedDeformation.RealPlaceDimensionSum
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

namespace T
def LiftP : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (P : D.T)
  (ρb : Rep m (kl l)) (Rv : CompleteNoetherianLocalAlgebra E) (ρ : Rep m Rv.R) (fv : Rv.R →ₐ[OE E] D.R₀.R) (R : CompleteNoetherianLocalAlgebra E)
  (f : Rv.R →ₐ[OE E] R.R) (Φ : R.R →ₐ[OE E] D.R₀.R), D.Ok → D.pol → LocalDimensionConditions D P ρb Rv ρ fv →
  Φ.comp f = fv → ∃ σ : G → BlockMatrix₃ m R.R, IsContinuousLift D.pol D.L D.a D.R' (dgp D.F D.T D.c (Sum.inl P)) R σ ∧
    ∀ g ∈ dgp D.F D.T D.c (Sum.inl P), (σ g).map Φ = D.ρ (Sum.inl P) g
def RealPlaceAntidiagonalLift₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m g : ℕ) (D : GlobalLiftingData l E m) (ε : Fin g ≃ RealPlacePairIndex D.F m)
  (v : InfinitePlace D.F) (R : CompleteNoetherianLocalAlgebra E) (x : Fin g → R.R) (Φ : R.R →ₐ[OE E] D.R₀.R), D.Ok → D.pol →
  (∀ k, x k ∈ maximalIdeal R.R) → (∀ k, Φ (x k) = vv D (ε k)) →
  ∃ σ : G → BlockMatrix₃ m R.R, IsContinuousLift D.pol D.L D.a D.R' (dgp D.F D.T D.c (Sum.inr v)) R σ ∧
    ∀ g ∈ dgp D.F D.T D.c (Sum.inr v), (σ g).map Φ = D.ρ (Sum.inr v) g
end T

theorem surj (hP : T.LiftP) (hV : T.RealPlaceAntidiagonalLift₂) : FramedDeformation.RealPlaceDimensionSum.T.Surj := by
  intro l _ E m g D ε ρb Rv ρ fv R f x Φ hD hp hL hC hΦ1 hΦ2
  have hs : ∀ v : FramedPlace D.F D.T, ∃ σ : G → BlockMatrix₃ m R.R, IsContinuousLift D.pol D.L D.a D.R' (dgp D.F D.T D.c v) R σ ∧
      ∀ h ∈ dgp D.F D.T D.c v, (σ h).map Φ = D.ρ v h := by
    rintro (P | v)
    · exact hP l E m D P (ρb P) (Rv P) (ρ P) (fv P) R (f P) Φ hD hp (hL P) (hΦ1 P)
    · exact hV l E m g D ε v R x Φ hD hp hC.mem hΦ2
  choose σ hσ hσΦ using hs
  obtain ⟨ψ, hψ, -⟩ := hD.locR.2 R σ hσ
  obtain ⟨u, -, hu⟩ := hD.locR.2 D.R₀ D.ρ hD.locR.1
  have e1 : Φ.comp ψ = AlgHom.id _ _ := by
    rw [hu (Φ.comp ψ) fun v h hh => ?_, hu (AlgHom.id _ _) fun v h hh => Matrix.map_id' _]
    · change (D.ρ v h).map (Φ ∘ ψ) = _
      rw [← Matrix.map_map, hψ v h hh, hσΦ v h hh]
  intro r
  exact ⟨ψ r, by rw [← AlgHom.comp_apply, e1, AlgHom.id_apply]⟩

end FramedDeformation.RealPlaceSurjectivity
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.SymmetricFormMultiplier
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem splitSymmetricForm_inl_inr_eq_one {A : Type} [CommRing A] (i : Fin m) : SplitSymmetricForm m A (Sum.inl i) (Sum.inr i) = 1 := by
  simp [SplitSymmetricForm, Matrix.fromBlocks]

theorem alg_pow (A : CompleteNoetherianLocalAlgebra E) (K : ℕ) (o : OE E) (h : ‖(o : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K) :
    algebraMap (OE E) A.R o ∈ maximalIdeal A.R ^ K := by
  have hl0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hp : 0 < ‖(l : Ql l)‖ ^ K := pow_pos (norm_pos_iff.2 hl0) K
  have hq : (o : Ql l) / (l : Ql l) ^ K ∈ OE E := LocalLiftingRing.mem_coefficientRing_iff.2 ⟨div_mem (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).1
    (pow_mem (IntermediateField.natCast_mem E l) K), by
      rw [norm_div, norm_pow]; exact (div_le_one₀ hp).2 h⟩
  have e : o = (l : OE E) ^ K * ⟨_, hq⟩ := Subtype.ext (by
    push_cast
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hl0)])
  rw [e, map_mul, map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (A.lam _ (by simpa using LocalLiftingRing.norm_l)) K)

theorem mk_one {A : Type} [CommRing A] (I : Ideal A) (M : BlockMatrix₃ m A) (hM : ∀ p q, (M - 1) p q ∈ I) :
    M.map (Ideal.Quotient.mk I) = 1 := by
  ext p q
  have := hM p q
  rw [Matrix.sub_apply, ← Ideal.Quotient.eq] at this
  rw [Matrix.map_apply, this]
  by_cases h : p = q <;> simp [Matrix.one_apply, h]

theorem mult_sub_mem {A : Type} [CommRing A] (I : Ideal A) (hm : 0 < m) (M : BlockMatrix₃ m A) (c : A)
    (hM : ∀ p q, (M - 1) p q ∈ I) (h : M * SplitSymmetricForm m A * Mᵀ = c • SplitSymmetricForm m A) : c - 1 ∈ I := by
  have e := congrArg (fun X : BlockMatrix₃ m A => X.map (Ideal.Quotient.mk I)) h
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, mk_one I M hM, one_mul,
    Matrix.transpose_one, mul_one] at e
  have e' := congrFun (congrFun e (Sum.inl ⟨0, hm⟩)) (Sum.inr ⟨0, hm⟩)
  simp only [Matrix.map_apply, Matrix.smul_apply, splitSymmetricForm_inl_inr_eq_one, smul_eq_mul, mul_one, map_one] at e'
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, ← e', sub_self]

theorem smul_J_inj {A : Type} [CommRing A] (hm : 0 < m) {c d : A} (h : c • SplitSymmetricForm m A = d • SplitSymmetricForm m A) :
    c = d := by
  have := congrFun (congrFun h (Sum.inl ⟨0, hm⟩)) (Sum.inr ⟨0, hm⟩)
  simpa [splitSymmetricForm_inl_inr_eq_one] using this

end FramedDeformation.SymmetricFormMultiplier
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.UpperBlockHomomorphism
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem upperLeftBlock_mul₂ {A : Type} [CommRing A] {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A}
    {r : G → BlockMatrix₃ m A} (hr : IsBlockInducedHom pol L H a r) {g h : G} (hg : g ∈ H) (hh : h ∈ H) (hgL : g ∈ Gal L)
    (hhL : h ∈ Gal L) : (r (g * h)).toBlocks₁₁ = (r g).toBlocks₁₁ * (r h).toBlocks₁₁ := by
  have e1 := Matrix.fromBlocks_toBlocks (r g)
  have e2 := Matrix.fromBlocks_toBlocks (r h)
  rw [(hr.ev g hg hgL).1, (hr.ev g hg hgL).2] at e1
  rw [(hr.ev h hh hhL).1, (hr.ev h hh hhL).2] at e2
  rw [hr.hom g hg h hh, ← e1, ← e2, Matrix.fromBlocks_multiply]
  simp

theorem upperLeftBlock_mul_inv {A : Type} [CommRing A] {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A}
    {r : G → BlockMatrix₃ m A} (hr : IsBlockInducedHom pol L H a r) {g : G} (hg : g ∈ H) (hgL : g ∈ Gal L) :
    (r g).toBlocks₁₁ * (r g⁻¹).toBlocks₁₁ = 1 ∧ (r g⁻¹).toBlocks₁₁ * (r g).toBlocks₁₁ = 1 := by
  constructor
  · rw [← upperLeftBlock_mul₂ hr hg (H.inv_mem hg) hgL ((Gal L).inv_mem hgL), mul_inv_cancel, hr.one]
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  · rw [← upperLeftBlock_mul₂ hr (H.inv_mem hg) hg ((Gal L).inv_mem hgL) hgL, inv_mul_cancel, hr.one]
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]

def u11 {A : Type} [CommRing A] {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A}
    {r : G → BlockMatrix₃ m A} (hr : IsBlockInducedHom pol L H a r) (g : G) : GL (Fin m) A :=
  if h : g ∈ H ∧ g ∈ Gal L then ⟨(r g).toBlocks₁₁, (r g⁻¹).toBlocks₁₁, (upperLeftBlock_mul_inv hr h.1 h.2).1,
    (upperLeftBlock_mul_inv hr h.1 h.2).2⟩ else 1

theorem upperLeftBlockUnit_val {A : Type} [CommRing A] {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A}
    {r : G → BlockMatrix₃ m A} (hr : IsBlockInducedHom pol L H a r) {g : G} (hg : g ∈ H) (hgL : g ∈ Gal L) :
    (u11 hr g).val = (r g).toBlocks₁₁ := by
  rw [u11, dif_pos ⟨hg, hgL⟩]

theorem isHom_upperLeftBlockUnit {A : Type} [CommRing A] {pol : Prop} {L : Fld} {H K : Subgroup G} {a : G → A}
    {r : G → BlockMatrix₃ m A} (hr : IsBlockInducedHom pol L H a r) (hK : K ≤ H ⊓ Gal L) : IsHom K (u11 hr) := by
  intro g hg h hh
  have a1 := Subgroup.mem_inf.1 (hK hg)
  have a2 := Subgroup.mem_inf.1 (hK hh)
  ext1
  rw [Units.val_mul, upperLeftBlockUnit_val hr a1.1 a1.2, upperLeftBlockUnit_val hr a2.1 a2.2,
    upperLeftBlockUnit_val hr (H.mul_mem a1.1 a2.1) ((Gal L).mul_mem a1.2 a2.2), upperLeftBlock_mul₂ hr a1.1 a2.1 a1.2 a2.2]


theorem fac : FramedDeformation.RealPlaceDimensionSum.T.Fac := by
  intro l _ E m D hD P
  have hLF : Gal D.L ≤ Gal D.F := IntermediateField.fixingSubgroup_antitone hD.cm.le
  have hsub : loc D.L P.1 ≤ loc D.F P.1 ⊓ Gal D.L := fun g hg =>
    Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hLF (Subgroup.mem_inf.1 hg).2⟩,
      (Subgroup.mem_inf.1 hg).2⟩
  have hsub' : loc D.L P.1 ≤ Gal D.F ⊓ Gal D.L := fun g hg =>
    Subgroup.mem_inf.2 ⟨hLF (Subgroup.mem_inf.1 hg).2, (Subgroup.mem_inf.1 hg).2⟩
  let ρb : Rep m (kl l) := push (rs E) (u11 hD.lift.gh)
  have hres : ∀ g ∈ loc D.L P.1, ∀ i j, (ρb g).val i j = rs E ((D.R' g).toBlocks₁₁ i j) := by
    intro g hg i j
    have h := Subgroup.mem_inf.1 (hsub' hg)
    show rs E ((u11 hD.lift.gh g).val i j) = _
    rw [upperLeftBlockUnit_val hD.lift.gh h.1 h.2]
  have hov : Over E (loc D.L P.1) ρb := by
    refine ⟨fun g hg h hh => by simp only [ρb, push, isHom_upperLeftBlockUnit hD.lift.gh hsub' g hg h hh, map_mul], ?_,
      fun g _ i j => ⟨_, rfl⟩⟩
    obtain ⟨N, hN, hc⟩ := hD.lift.cont (1 / 2) (by norm_num)
    refine ⟨N, hN, fun g hg hgN => ?_⟩
    have h := Subgroup.mem_inf.1 (hsub' hg)
    ext i j
    have h0 := LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.2 (lt_of_le_of_lt (hc g h.1 hgN (Sum.inl i) (Sum.inl j)) (by norm_num))
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h0
    show rs E ((u11 hD.lift.gh g).val i j) = (1 : Matrix (Fin m) (Fin m) (kl l)) i j
    rw [upperLeftBlockUnit_val hD.lift.gh h.1 h.2, Matrix.toBlocks₁₁, Matrix.of_apply, h0]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  obtain ⟨Rv, ρ, hU⟩ := LocalLiftingRing.univEx l m E (loc D.L P.1) ρb hD.fd
    (LocalLiftingRing.goodLoc l D.L P.1 (Fact.out) hD.cm.fd (hD.reps.1 P.1 P.2)) hov
  have hr := (hD.locR.1 (Sum.inl P)).gh
  have hlift : IsLift E (loc D.L P.1) ρb (maximalIdeal D.R₀.R) (u11 hr) := by
    refine ⟨isHom_upperLeftBlockUnit hr hsub, fun N => ?_, fun g hg i j => ?_⟩
    · obtain ⟨K, hK, hc⟩ := (hD.locR.1 (Sum.inl P)).cont N
      refine ⟨Gal K, LocalLiftingRing.Gal_nhds K hK, fun g hgK hg i j => ?_⟩
      have h := Subgroup.mem_inf.1 (hsub hg)
      rw [upperLeftBlockUnit_val hr h.1 h.2]
      have := hc g h.1 hgK (Sum.inl i) (Sum.inl j)
      convert this using 1
      simp [Matrix.sub_apply, Matrix.toBlocks₁₁, Matrix.one_apply]
    · have h := Subgroup.mem_inf.1 (hsub hg)
      refine ⟨D.R' g (Sum.inl i) (Sum.inl j), ?_, (hres g hg i j).symm⟩
      rw [upperLeftBlockUnit_val hr h.1 h.2]
      exact (hD.locR.1 (Sum.inl P)).red g h.1 (Sum.inl i) (Sum.inl j)
  obtain ⟨f, hf, -⟩ := hU.2 D.R₀ (u11 hr) hlift
  refine ⟨ρb, Rv, ρ, f, ⟨hres, hU, fun g hg => ?_⟩⟩
  have h := Subgroup.mem_inf.1 (hsub hg)
  exact (congrArg Units.val (hf g hg)).trans (upperLeftBlockUnit_val hr h.1 h.2)

end FramedDeformation.UpperBlockHomomorphism
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.SimilitudeMultiplierSecondBlock
open FramedDeformation.SymmetricFormMultiplier
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem b22 {A : Type} [CommRing A] (M : BlockMatrix₃ m A) (c : A) (N : Matrix (Fin m) (Fin m) A)
    (h12 : M.toBlocks₁₂ = 0) (h21 : M.toBlocks₂₁ = 0) (hN : N * M.toBlocks₁₁ = 1)
    (h : M * SplitSymmetricForm m A * Mᵀ = c • SplitSymmetricForm m A) : M.toBlocks₂₂ = c • Nᵀ := by
  have e := congrArg Matrix.toBlocks₁₂ h
  rw [← Matrix.fromBlocks_toBlocks M, h12, h21, SplitSymmetricForm, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul] at e
  simp only [Matrix.toBlocks_fromBlocks₁₂, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, Matrix.transpose_zero] at e
  have e2 : M.toBlocks₂₂ᵀ = c • N := by
    rw [← Matrix.one_mul M.toBlocks₂₂ᵀ, ← hN, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.mul_one]
  rw [← Matrix.transpose_transpose M.toBlocks₂₂, e2, Matrix.transpose_smul]

theorem a_mul (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol) {g h : G} (hg : g ∈ Gal D.F)
    (hh : h ∈ Gal D.F) : D.a (g * h) = D.a g * D.a h := by
  have e := hD.lift.gh.orth hp (g * h) ((Gal D.F).mul_mem hg hh)
  rw [hD.lift.gh.hom g hg h hh, Matrix.transpose_mul] at e
  have e2 : D.R' g * D.R' h * SplitSymmetricForm m (OE E) * ((D.R' h)ᵀ * (D.R' g)ᵀ) =
      D.R' g * (D.R' h * SplitSymmetricForm m (OE E) * (D.R' h)ᵀ) * (D.R' g)ᵀ := by
    simp only [Matrix.mul_assoc]
  rw [e2, hD.lift.gh.orth hp h hh, Matrix.mul_smul, Matrix.smul_mul, hD.lift.gh.orth hp g hg,
    smul_smul] at e
  rw [← smul_J_inj hD.pos e, mul_comm]

theorem a_one (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol) : D.a 1 = 1 := by
  have e := hD.lift.gh.orth hp 1 (Gal D.F).one_mem
  rw [hD.lift.gh.one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at e
  exact (smul_J_inj hD.pos ((one_smul (OE E) (SplitSymmetricForm m (OE E))).trans e)).symm

end FramedDeformation.SimilitudeMultiplierSecondBlock
end
end
