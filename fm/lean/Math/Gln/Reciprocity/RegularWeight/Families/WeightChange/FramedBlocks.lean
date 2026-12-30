import Gln.Reciprocity.RegularWeight.Families.WeightChange.DilatedPowerSeries
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace LocalRingFramedBlocks
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mapMax {E : PadicCoeffField p} {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) {x : A.R}
    (hx : x ∈ maximalIdeal A.R) : f x ∈ maximalIdeal B.R := by
  let φ : A.R →+* ResidueField B.R := (residue B.R).comp f.toRingHom
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨r, rfl⟩ := residue_surjective y
    obtain ⟨o, ho⟩ := B.res r
    refine ⟨algebraMap (LocalLiftingRing.OE E) A.R o, ?_⟩
    have : residue B.R r = residue B.R (algebraMap (LocalLiftingRing.OE E) B.R o) := by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact ho
    simp [φ, this]
  have hk : RingHom.ker φ = maximalIdeal A.R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ hs)
  rw [← hk] at hx
  have : residue B.R (f x) = 0 := hx
  exact (residue_eq_zero_iff _).1 this

theorem mapPow {E : PadicCoeffField p} {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) (K : ℕ) {x : A.R}
    (hx : x ∈ maximalIdeal A.R ^ K) : f x ∈ maximalIdeal B.R ^ K := by
  have h1 : Ideal.map f (maximalIdeal A.R) ≤ maximalIdeal B.R :=
    Ideal.map_le_iff_le_comap.2 fun y hy => mapMax f hy
  have h2 := Ideal.mem_map_of_mem f hx
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 K h2

section
variable {R : Type} [CommRing R] {m : ℕ}

theorem entMul (I : Ideal R) (A N B : Matrix (Fin m) (Fin m) R) (h : ∀ k l, N k l ∈ I) (s t : Fin m) :
    (A * N * B) s t ∈ I := by
  simp only [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (h l k))

theorem blkSub (b : Bool) (M : FramedDeformation.BlockMatrix₃ m R) :
    (if b then M.toBlocks₁₁ else M.toBlocks₂₂) - 1 = (if b then (M - 1).toBlocks₁₁ else (M - 1).toBlocks₂₂) := by
  ext i j
  cases b <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.one_apply, Matrix.sub_apply]

theorem blkMul (b : Bool) (M N : FramedDeformation.BlockMatrix₃ m R) (h1 : M.toBlocks₁₂ = 0) (h2 : M.toBlocks₂₁ = 0) :
    (if b then (M * N).toBlocks₁₁ else (M * N).toBlocks₂₂) =
      (if b then M.toBlocks₁₁ else M.toBlocks₂₂) * (if b then N.toBlocks₁₁ else N.toBlocks₂₂) := by
  ext i j
  have e1 : ∀ k, M (Sum.inl i) (Sum.inr k) = 0 := fun k => congrFun (congrFun h1 i) k
  have e2 : ∀ k, M (Sum.inr i) (Sum.inl k) = 0 := fun k => congrFun (congrFun h2 i) k
  cases b <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, e1, e2]

theorem blkOne (b : Bool) : (if b then (1 : FramedDeformation.BlockMatrix₃ m R).toBlocks₁₁ else (1 : FramedDeformation.BlockMatrix₃ m R).toBlocks₂₂) = 1 := by
  ext i j
  cases b <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.one_apply]

end

section
variable {E : PadicCoeffField p} {m : ℕ} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (Y : GL (Fin m) (LocalLiftingRing.OE E))

theorem yy1 : (Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) A.R) * Y.val.map (algebraMap (LocalLiftingRing.OE E) A.R) = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem yy2 : Y.val.map (algebraMap (LocalLiftingRing.OE E) A.R) * (Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) A.R) = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem frSub (b : Bool) (M : FramedDeformation.BlockMatrix₃ m A.R) : frB A Y b M - 1 =
    (Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) A.R) * (if b then (M - 1).toBlocks₁₁ else (M - 1).toBlocks₂₂) *
      Y.val.map (algebraMap (LocalLiftingRing.OE E) A.R) := by
  rw [← blkSub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, yy1, frB]

theorem frMem (b : Bool) (M : FramedDeformation.BlockMatrix₃ m A.R) (I : Ideal A.R) (h : ∀ s t, (M - 1) s t ∈ I) (s t : Fin m) :
    (frB A Y b M - 1) s t ∈ I := by
  rw [frSub]
  refine entMul I _ _ _ ?_ s t
  intro k l
  cases b
  · exact h _ _
  · exact h _ _

theorem frMul (b : Bool) (M N : FramedDeformation.BlockMatrix₃ m A.R) (h1 : M.toBlocks₁₂ = 0) (h2 : M.toBlocks₂₁ = 0) :
    frB A Y b (M * N) = frB A Y b M * frB A Y b N := by
  simp only [frB, blkMul b M N h1 h2]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc (Y.val.map _), yy2, Matrix.one_mul]

theorem frOne (b : Bool) : frB A Y b 1 = 1 := by
  rw [frB, blkOne, Matrix.mul_one, yy1]

theorem conj_framed_block_eq (b : Bool) (M : FramedDeformation.BlockMatrix₃ m A.R) :
    Y.val.map (algebraMap (LocalLiftingRing.OE E) A.R) * frB A Y b M * (Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) A.R) =
      (if b then M.toBlocks₁₁ else M.toBlocks₂₂) := by
  simp only [frB, ← Matrix.mul_assoc]
  rw [yy2, Matrix.one_mul, Matrix.mul_assoc, yy2, Matrix.mul_one]

theorem dKill (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p) (X Z : Matrix (Fin m) (Fin m) (LocalLiftingRing.OE E)) (N : Matrix (Fin m) (Fin m) A.R)
    (h : ∀ k l, D (N k l) = 0) (s t : Fin m) :
    D ((X.map (algebraMap (LocalLiftingRing.OE E) A.R) * N * Z.map (algebraMap (LocalLiftingRing.OE E) A.R)) s t) = 0 := by
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  rw [show algebraMap (LocalLiftingRing.OE E) A.R (X s l) * N l k * algebraMap (LocalLiftingRing.OE E) A.R (Z k t) = (X s l * Z k t) • N l k by
    rw [Algebra.smul_def, map_mul]; ring, map_smul, h, smul_zero]

end

end
end LocalRingFramedBlocks
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
noncomputable section

theorem jRho_of (p : ℕ) [Fact p.Prime] (hL : LocDer p) : FramedBlocksOfUniversalLocalFamily p := by
  intro E _ m pol L a r₀ ι V Pl eV Yc Rp Rs ρp ιs 𝔞 ρ hLoc hρ h𝔞
  have hev : ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L (Pl i), (ρp i g).toBlocks₁₂ = 0 ∧ (ρp i g).toBlocks₂₁ = 0 :=
    fun i g hg => (hLoc.1 i).gh.ev g hg (Subgroup.mem_inf.1 hg).2
  have hmapE : ∀ (M : FramedDeformation.BlockMatrix₃ m Rp.R) s t, (M.map ιs - 1) s t = ιs ((M - 1) s t) := by
    intro M s t
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, map_sub]
    split_ifs <;> simp
  have hmapM : ∀ M N : FramedDeformation.BlockMatrix₃ m Rp.R, (M * N).map ιs = M.map ιs * N.map ιs :=
    fun M N => Matrix.map_mul (f := ιs.toRingHom)
  have hz1 : ∀ M : FramedDeformation.BlockMatrix₃ m Rp.R, M.toBlocks₁₂ = 0 → (M.map ιs).toBlocks₁₂ = 0 := by
    intro M h
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.zero_apply] at this
    simp [Matrix.toBlocks₁₂, this]
  have hz2 : ∀ M : FramedDeformation.BlockMatrix₃ m Rp.R, M.toBlocks₂₁ = 0 → (M.map ιs).toBlocks₂₁ = 0 := by
    intro M h
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply] at this
    simp [Matrix.toBlocks₂₁, this]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v g hg g' hg'
    rw [hρ, hρ, hρ, (hLoc.1 _).gh.hom g hg g' hg', hmapM]
    exact LocalRingFramedBlocks.frMul Rs _ _ _ _ (hz1 _ (hev _ g hg).1) (hz2 _ (hev _ g hg).2)
  · intro v
    rw [hρ, (hLoc.1 _).gh.one, Matrix.map_one _ (map_zero ιs) (map_one ιs), LocalRingFramedBlocks.frOne]
  · intro v K
    obtain ⟨N, hN, hN'⟩ := (hLoc.1 (eV v).1).cont K
    refine ⟨N, hN, fun h hh hG s t => ?_⟩
    rw [hρ]
    exact LocalRingFramedBlocks.frMem Rs _ _ _ _ (fun s t => by rw [hmapE]; exact LocalRingFramedBlocks.mapPow ιs K (hN' h hh hG s t)) s t
  · intro v h hh s t
    rw [hρ]
    exact LocalRingFramedBlocks.frMem Rs _ _ _ _ (fun s t => by rw [hmapE]; exact h𝔞 _ h hh s t) s t
  · intro d D hD hk x
    have hD' : DerAt (d.comp ιs) (D.comp ιs.toLinearMap) := by
      intro u w
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, map_mul]
      exact hD _ _
    have h0 := hL E m pol L a r₀ ι (fun i => AutomorphyLiftingStatement.loc L (Pl i)) Rp ρp (d.comp ιs) (D.comp ιs.toLinearMap) hLoc hD' ?_
    · have := LinearMap.congr_fun h0 x
      simpa using this
    · intro i g hg s t
      show D (ιs (ρp i g s t)) = 0
      have blk : ∀ b : Bool, ∀ s' t' : Fin m, D (ιs ((if b then (ρp i g).toBlocks₁₁ else (ρp i g).toBlocks₂₂) s' t')) = 0 := by
        intro b s' t'
        obtain ⟨v, hv⟩ : ∃ v, eV v = (i, b) := ⟨_, eV.apply_symm_apply _⟩
        have hg' : g ∈ AutomorphyLiftingStatement.loc L (Pl (eV v).1) := by rw [hv]; exact hg
        have key := LocalRingFramedBlocks.dKill Rs D (Yc v).val (Yc v)⁻¹.val (ρ v g) (hk v g hg') s' t'
        rw [hρ, LocalRingFramedBlocks.conj_framed_block_eq, hv] at key
        cases b <;> simpa [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂] using key
      rcases s with s | s <;> rcases t with t | t
      · simpa [Matrix.toBlocks₁₁] using blk true s t
      · rw [show ρp i g (Sum.inl s) (Sum.inr t) = 0 from congrFun (congrFun (hev i g hg).1 s) t, map_zero, map_zero]
      · rw [show ρp i g (Sum.inr s) (Sum.inl t) = 0 from congrFun (congrFun (hev i g hg).2 s) t, map_zero, map_zero]
      · simpa [Matrix.toBlocks₂₂] using blk false s t

end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace TangentKernelVanishing
variable {p : ℕ} [Fact p.Prime]

theorem genB_congr {E : PadicCoeffField p} {m : ℕ} (pol : Prop) (H : Subgroup G) (σ σ' : G → FramedDeformation.BlockMatrix₃ m (LocalLiftingRing.OE E))
    (h : FramedDeformation.BothBlocksGeneric pol H σ) (he : ∀ g ∈ H, σ g = σ' g) : FramedDeformation.BothBlocksGeneric pol H σ' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun X hX => h1 X fun g hg => by have := hX g hg; simp only [] at this ⊢; rw [he g hg]; exact this, fun hp X hX => h2 hp X fun g hg => ?_⟩
  have := hX g hg; simp only [] at this ⊢; rw [he g hg]; exact this

theorem tan_ker_zero {E : PadicCoeffField p} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (y : FramedDeformation.OPt A) :
    FramedDeformation.TanLe (RingHom.ker y) 0 y := by
  unfold FramedDeformation.TanLe
  have hb : PolarisedDeformation.Tan A (RingHom.ker y) (FramedDeformation.OPt.pt y) = ⊥ := by
    rw [eq_bot_iff]
    intro D hD
    rw [Submodule.mem_bot]
    obtain ⟨hmul, hker⟩ := hD
    have h1 : D 1 = 0 := by
      have := hmul 1 1
      simp only [mul_one, map_one] at this
      linear_combination -this
    ext a
    have ha : a - algebraMap (LocalLiftingRing.OE E) A.R (y a) ∈ RingHom.ker y := by
      simp [RingHom.mem_ker]
    have hc : D (algebraMap (LocalLiftingRing.OE E) A.R (y a)) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, D.map_smul, h1, smul_zero]
    have := hker _ ha
    rw [map_sub, hc, sub_zero] at this
    simpa using this
  rw [hb, finrank_bot]

end TangentKernelVanishing
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule

theorem jTan_of (p : ℕ) [Fact p.Prime] (hA : TanAdd p) (hB : FramedDeformation.T.TanBd) (hK : TangentBoundFixedParameters p) : DilatedRingTangentBound p := by
  intro E _ m D Rp Rs Rt ρp f ιs ιR ft κ Xs r n σs σR J d y₀ hOk hAt hcomm hσ hder hgen hagree hn
  set J2 := J ⊔ Ideal.span (Set.range fun l => σs l - algebraMap (LocalLiftingRing.OE E) Rs.R ((d.comp ft) (σs l))) with hJ2
  have hmap : J2.map ft = J.map ft ⊔ Ideal.span (Set.range fun l => σR l - algebraMap (LocalLiftingRing.OE E) Rt.R (d (σR l))) := by
    rw [hJ2, Ideal.map_sup, Ideal.map_span, ← Set.range_comp]
    congr 3
    funext l
    simp [hσ l]
  have hB0 : FramedDeformation.TanLe ((RingHom.ker ((d.comp ιR).comp f)).map f) (D.dim 0) (d.comp ιR) := by
    refine hB p E m D Rp ρp f _ 0 (d.comp ιR) hOk hAt (fun P hP => ?_) (TangentKernelVanishing.tan_ker_zero _)
    obtain ⟨h1, h2⟩ := hgen P hP
    exact ⟨h1, TangentKernelVanishing.genB_congr _ _ _ _ h2 fun g hg => hagree P hP g hg⟩
  have hadd := hA E D.R₀ Rp Rs Rt f ιs ιR ft κ Xs J2 d hcomm hder
  have hT : FramedDeformation.TanLe (J.map ft ⊔ Ideal.span (Set.range fun l => σR l - algebraMap (LocalLiftingRing.OE E) Rt.R (d (σR l))))
      (D.dim n) d := by
    rw [← hmap]
    have hdim : D.dim n = n + D.dim 0 := by simp [FramedDeformation.GlobalLiftingData.dim]; ring
    unfold FramedDeformation.TanLe at hn hB0 ⊢
    rw [hdim]
    exact le_trans hadd (Nat.add_le_add hn hB0)
  exact hK E Rt (J.map ft) r (D.dim n) σR d hT

end PeriodModule
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace UniformizerDivisibility
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p}

theorem unif_ne {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) : ϖ ≠ 0 := by
  rintro rfl
  obtain ⟨c, hc⟩ := hϖ.2 (p : LocalLiftingRing.OE E) LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  have : ((p : LocalLiftingRing.OE E) : Ql p) = 0 := by rw [hc, zero_mul]; rfl
  exact LocalLiftingRing.l_ne (by simpa using this)

theorem exists_dvd_pow {κ : Type} [Finite κ] {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) {u : κ → LocalLiftingRing.OE E}
    (hu : ∀ j, u j ≠ 0) : ∃ N : ℕ, ∀ j, u j ∣ ϖ ^ N := by
  classical
  have := Fintype.ofFinite κ
  have hP : (∏ j, u j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hu j
  have hP' : ((∏ j, u j : LocalLiftingRing.OE E) : Ql p) ≠ 0 := fun h => hP (Subtype.ext h)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hP') hϖ.1
  refine ⟨N, fun j => (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans (LocalLiftingRing.dvd_of_norm hP' ?_)⟩
  rw [SubmonoidClass.coe_pow, norm_pow]; exact hN.le

omit [Fact p.Prime] in
theorem torsion_pow {R : Type} [CommRing R] (h : ∀ x : R, (p : R) * x = 0 → x = 0) (N : ℕ) {x : R}
    (hx : (p : R) ^ N * x = 0) : x = 0 := by
  induction N generalizing x with
  | zero => simpa using hx
  | succ n ih => exact h x (ih (by rw [← mul_assoc, ← pow_succ]; exact hx))

theorem d_max {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (d : FramedDeformation.OPt A) {m : A.R} (hm : m ∈ maximalIdeal A.R) :
    d m ∈ maximalIdeal (LocalLiftingRing.OE E) := by
  by_contra h
  have hu : IsUnit (d m) := by simpa [mem_maximalIdeal, mem_nonunits_iff] using h
  have h1 : IsUnit (algebraMap (LocalLiftingRing.OE E) A.R (d m) - m) := by
    by_contra h2
    have h3 := (maximalIdeal A.R).add_mem ((mem_maximalIdeal _).2 h2) hm
    rw [sub_add_cancel] at h3
    exact (mem_maximalIdeal _).1 h3 (hu.map _)
  have h4 := h1.map d
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self] at h4
  exact not_isUnit_zero h4

theorem uniformizer_sq_mul_mem_uniformizerMulMaximal {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (r : B.R) :
    algebraMap (LocalLiftingRing.OE E) B.R ϖ ^ 2 * r ∈ pwM ϖ B := by
  have : algebraMap (LocalLiftingRing.OE E) B.R ϖ ^ 2 * r = algebraMap (LocalLiftingRing.OE E) B.R ϖ ^ 1 * (algebraMap (LocalLiftingRing.OE E) B.R ϖ * r) := by
    ring
  rw [this]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mul_mem_right _ _ (B.lam ϖ hϖ.1))

theorem alg_mem {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {o : LocalLiftingRing.OE E} (h : ϖ ^ 2 ∣ o) :
    algebraMap (LocalLiftingRing.OE E) B.R o ∈ pwM ϖ B := by
  obtain ⟨e, rfl⟩ := h
  rw [map_mul, map_pow]; exact uniformizer_sq_mul_mem_uniformizerMulMaximal hϖ B _

theorem mem_uniformizerMulMaximal_of_mem_spanAlgebraMapPow {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {c : ℕ} (hc : 2 ≤ c) {y : B.R}
    (hy : y ∈ FramedDeformation.spanAlgebraMapPow ϖ c B.R) : y ∈ pwM ϖ B := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [pow_add, mul_assoc]; exact uniformizer_sq_mul_mem_uniformizerMulMaximal hϖ B _

theorem sq_dvd_point_of_mem_uniformizerMulMaximal {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (d : FramedDeformation.OPt A) {x : A.R} (hx : x ∈ pwM ϖ A) :
    ϖ ^ 2 ∣ d x := by
  refine Submodule.mul_induction_on hx (fun a ha m hm => ?_) (fun a b ha hb => ?_)
  · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 ha
    obtain ⟨t, ht⟩ := hϖ.2 (d m) (LocalLiftingRing.mem_lam.1 (d_max d hm))
    refine ⟨d r * t, ?_⟩
    rw [map_mul, map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, ht]; ring
  · rw [map_add]; exact dvd_add ha hb

theorem near_mem {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (d : FramedDeformation.OPt A) {x : A.R} (hx : x ∈ pwM ϖ A)
    (B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {c : ℕ} (hc : 2 ≤ c) {y : B.R}
    (hy : y - algebraMap (LocalLiftingRing.OE E) B.R (d x) ∈ FramedDeformation.spanAlgebraMapPow ϖ c B.R) : y ∈ pwM ϖ B := by
  have := (pwM ϖ B).add_mem (mem_uniformizerMulMaximal_of_mem_spanAlgebraMapPow hϖ B hc hy) (alg_mem hϖ B (sq_dvd_point_of_mem_uniformizerMulMaximal hϖ d hx))
  rwa [sub_add_cancel] at this

end UniformizerDivisibility

open UniformizerDivisibility in
theorem jUni_holds (p : ℕ) [Fact p.Prime] : UniversalityNearIntegralPoint p := by
  intro E _ A Rt 𝒮 κ₁ κ₂ _ ι X ϖ u b hϖ hD hu hb
  obtain ⟨N, hN⟩ := exists_dvd_pow hϖ hu
  have hNp : ∀ j, u j ∣ (p : LocalLiftingRing.OE E) ^ N := fun j =>
    (hN j).trans (pow_dvd_pow_of_dvd (hϖ.2 _ LocalLiftingRing.norm_natCast_coefficientRing_lt_one) N)
  refine ⟨⟨N + 2, ?_⟩, ?_⟩
  · intro d B φ σv uv hφ hσ huv
    choose w hw using hN
    choose e he using fun j => sq_dvd_point_of_mem_uniformizerMulMaximal hϖ d (hD.memX (Sum.inr j))
    choose z hz using fun j => Ideal.mem_span_singleton.1 (huv j)
    let yv : κ₁ ⊕ κ₂ → B.R := Sum.elim σv fun j =>
      algebraMap (LocalLiftingRing.OE E) B.R (ϖ ^ 2 * e j) + algebraMap (LocalLiftingRing.OE E) B.R (ϖ ^ 2 * w j) * z j
    have hc : 2 ≤ N + 2 := by omega
    obtain ⟨v, hv1, hv2⟩ := hD.ex B φ yv
      (fun s hs => near_mem hϖ d (hD.memS s hs) B hc (hφ s))
      (fun k => by
        rcases k with i | j
        · exact near_mem hϖ d (hD.memX _) B hc (hσ i)
        · refine (pwM ϖ B).add_mem (alg_mem hϖ B (dvd_mul_right _ _)) ?_
          rw [map_mul, map_pow, mul_assoc]; exact uniformizer_sq_mul_mem_uniformizerMulMaximal hϖ B _)
    refine ⟨v, hv1, fun i => hv2 (Sum.inl i), fun j => ?_⟩
    have h1 := hz j
    have h2 : algebraMap (LocalLiftingRing.OE E) B.R ϖ ^ N = algebraMap (LocalLiftingRing.OE E) B.R (u j) * algebraMap (LocalLiftingRing.OE E) B.R (w j) := by
      rw [← map_pow, hw j, map_mul]
    rw [hb, map_mul, AlgHom.commutes, map_add, map_one, he] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_add, map_one, map_pow] at h1
    rw [hb, map_mul, AlgHom.commutes, map_add, map_one, hv2]
    simp only [yv, Sum.elim_inr, map_mul, map_pow] at h1 ⊢
    linear_combination -h1 - algebraMap (LocalLiftingRing.OE E) B.R ϖ ^ 2 * z j * h2
  · intro B v v' htf h1 h2 h3
    refine hD.un B v v' htf h1 fun k => ?_
    rcases k with i | j
    · exact h2 i
    · have h4 := h3 j
      rw [hb, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, map_add, map_add, map_one, map_one] at h4
      obtain ⟨c, hc⟩ := hNp j
      have h5 : (p : B.R) ^ N = algebraMap (LocalLiftingRing.OE E) B.R (u j) * algebraMap (LocalLiftingRing.OE E) B.R c := by
        rw [← map_mul, ← hc, map_pow, map_natCast]
      refine sub_eq_zero.1 (torsion_pow htf N ?_)
      rw [h5]; linear_combination algebraMap (LocalLiftingRing.OE E) B.R c * h4

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace IntegerRingLiftMap
variable {p : ℕ} [Fact p.Prime]

noncomputable def integerRingComparisonHom (E : PadicCoeffField p) : LocalLiftingRing.OE E →+* PadicHodge.OE E where
  toFun o := ⟨(o : Qp p), (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).1, LocalLiftingRing.nle o⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coe_integerRingComparisonHom (E : PadicCoeffField p) (o : LocalLiftingRing.OE E) : ((integerRingComparisonHom E o : PadicHodge.OE E) : Qp p) = (o : Qp p) := rfl

theorem loc_surj {j : Qb →+* Qp p} {P : Ideal Zb} (hj : PadicHodge.Ind j P) (k : Fld) :
    ∀ g ∈ loc k P, ∃ γ ∈ localGaloisComap j k P, res j γ = g := fun g hg => by
  have : g ∈ (res j).range := by rw [(PadicHodge.trans p).range P j hj]; exact hg.1
  obtain ⟨γ, rfl⟩ := this
  exact ⟨γ, hg, rfl⟩

theorem loc_mono {F L : Fld} (P : Ideal Zb) (hFL : F ≤ L) : loc L P ≤ loc F P := fun _ hg =>
  ⟨hg.1, IntermediateField.fixingSubgroup_antitone hFL hg.2⟩

theorem prod_sub_one_mem {B : Type} [CommRing B] (I : Ideal B) {ι : Type} (s : Finset ι) (x : ι → B)
    (h : ∀ i ∈ s, x i - 1 ∈ I) : (∏ i ∈ s, x i) - 1 ∈ I := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have e : x a * ∏ i ∈ s, x i - 1 = (x a - 1) * ∏ i ∈ s, x i + ((∏ i ∈ s, x i) - 1) := by ring
    rw [e]
    exact I.add_mem (I.mul_mem_right _ h1) h2

theorem hasPer_congr {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {V V' : Γ p → Matrix ι ι A}
    {o : PadicHodge.OE E →ₐ[ℤ_[p]] A} {g : ℕ} {k : Sg E → ℕ} (hV : ∀ h ∈ H, V h = V' h) :
    HasPer H V o g k → HasPer H V' o g k := by
  rintro ⟨x, ⟨h1, h2, h3⟩, hx⟩
  exact ⟨x, ⟨h1, fun h hh => by rw [← hV h hh]; exact h2 h hh, h3⟩, hx⟩

theorem inc_rfl (E : PadicCoeffField p) : PadicHodge.inc (le_refl E) = AlgHom.id ℤ_[p] (PadicHodge.OE E) := by
  ext x; rfl

theorem map_sub_one_apply {A B : Type} [CommRing A] [CommRing B] {ι : Type} [DecidableEq ι]
    (f : A →+* B) (M : Matrix ι ι A) (i j : ι) : (M.map f - 1) i j = f ((M - 1) i j) := by
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, map_sub]
  split_ifs <;> simp

theorem max_pow_map {E : PadicCoeffField p} {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) (K : ℕ) {x : A.R}
    (hx : x ∈ maximalIdeal A.R ^ K) : f x ∈ maximalIdeal B.R ^ K := by
  have h1 : Ideal.map f (maximalIdeal A.R) ≤ maximalIdeal B.R := by
    rw [Ideal.map_le_iff_le_comap]; intro y hy; exact LocalLiftingRing.A.map_max f hy
  have h2 : Ideal.map f (maximalIdeal A.R ^ K) ≤ maximalIdeal B.R ^ K := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono h1 K
  exact h2 (Ideal.mem_map_of_mem f hx)

theorem lift_map_of_not_polarized {pol : Prop} (polarization_condition : ¬ pol) {L : Fld} {E : PadicCoeffField p} {m : ℕ} {a : G → LocalLiftingRing.OE E}
    {r₀ : G → FramedDeformation.BlockMatrix₃ m (LocalLiftingRing.OE E)} {H : Subgroup G} {A B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {r : G → FramedDeformation.BlockMatrix₃ m A.R}
    (f : A.R →ₐ[LocalLiftingRing.OE E] B.R) (h : FramedDeformation.IsContinuousLift pol L a r₀ H A r) :
    FramedDeformation.IsContinuousLift pol L a r₀ H B (fun g => (r g).map f) where
  gh := {
    hom := fun x hx y hy => by
      show (r (x * y)).map f = (r x).map f * (r y).map f
      rw [h.gh.hom x hx y hy]; exact Matrix.map_mul (f := f.toRingHom)
    one := by show (r 1).map f = 1; rw [h.gh.one]; exact Matrix.map_one _ (map_zero f) (map_one f)
    ev := fun g hg hL => by
      obtain ⟨e1, e2⟩ := h.gh.ev g hg hL
      refine ⟨?_, ?_⟩ <;> ext i j
      · have := congrFun (congrFun e1 i) j
        simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
        rw [this, map_zero]
      · have := congrFun (congrFun e2 i) j
        simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
        rw [this, map_zero]
    od := fun g hg hL => by
      obtain ⟨e1, e2⟩ := h.gh.od g hg hL
      refine ⟨?_, ?_⟩ <;> ext i j
      · have := congrFun (congrFun e1 i) j
        simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
        rw [this, map_zero]
      · have := congrFun (congrFun e2 i) j
        simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply] at this ⊢
        rw [this, map_zero]
    orth := fun hp => absurd hp polarization_condition }
  cont := fun K => by
    obtain ⟨N, hN, hh⟩ := h.cont K
    refine ⟨N, hN, fun g hg hgN i j => ?_⟩
    have e := map_sub_one_apply f.toRingHom (r g) i j
    show (Matrix.map (r g) f.toRingHom - 1) i j ∈ _
    rw [e]
    exact max_pow_map f K (hh g hg hgN i j)
  red := fun g hg i j => by
    have := LocalLiftingRing.A.map_max f (h.red g hg i j)
    rwa [map_sub, AlgHom.commutes] at this

end IntegerRingLiftMap
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace ConjugatedBlockLift
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {m : ℕ}

noncomputable def conjOverAlgebra {B : Type} [CommRing B] [Algebra (LocalLiftingRing.OE E) B] (Y : GL (Fin m) (LocalLiftingRing.OE E))
    (ρ : Matrix (Fin m) (Fin m) B) : Matrix (Fin m) (Fin m) B :=
  Y.val.map (algebraMap (LocalLiftingRing.OE E) B) * ρ * (Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) B)

section
variable {B : Type} [CommRing B] [Algebra (LocalLiftingRing.OE E) B]

theorem inv_mul_map (Y : GL (Fin m) (LocalLiftingRing.OE E)) :
    (Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) B) * Y.val.map (algebraMap (LocalLiftingRing.OE E) B) = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem mul_inv_map (Y : GL (Fin m) (LocalLiftingRing.OE E)) :
    Y.val.map (algebraMap (LocalLiftingRing.OE E) B) * (Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) B) = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem conjOverAlgebra_one (Y : GL (Fin m) (LocalLiftingRing.OE E)) : conjOverAlgebra Y (1 : Matrix (Fin m) (Fin m) B) = 1 := by
  rw [conjOverAlgebra, Matrix.mul_one, mul_inv_map]

theorem conjOverAlgebra_mul (Y : GL (Fin m) (LocalLiftingRing.OE E)) (a b : Matrix (Fin m) (Fin m) B) :
    conjOverAlgebra Y (a * b) = conjOverAlgebra Y a * conjOverAlgebra Y b := by
  simp only [conjOverAlgebra, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) B))
    (Y.val.map (algebraMap (LocalLiftingRing.OE E) B)), inv_mul_map, Matrix.one_mul]

theorem conjOverAlgebra_sub_one (Y : GL (Fin m) (LocalLiftingRing.OE E)) (a : Matrix (Fin m) (Fin m) B) :
    conjOverAlgebra Y a - 1 = conjOverAlgebra Y (a - 1) := by
  rw [conjOverAlgebra, conjOverAlgebra, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_inv_map]

theorem inv_mul_conjOverAlgebra_mul (Y : GL (Fin m) (LocalLiftingRing.OE E)) (a : Matrix (Fin m) (Fin m) B) :
    (Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) B) * conjOverAlgebra Y a * Y.val.map (algebraMap (LocalLiftingRing.OE E) B) = a := by
  simp only [conjOverAlgebra, Matrix.mul_assoc]
  rw [inv_mul_map, Matrix.mul_one, ← Matrix.mul_assoc, inv_mul_map, Matrix.one_mul]

theorem conjOverAlgebra_apply_mem_ideal (I : Ideal B) (Y : GL (Fin m) (LocalLiftingRing.OE E)) (a : Matrix (Fin m) (Fin m) B)
    (h : ∀ s t, a s t ∈ I) : ∀ s t, conjOverAlgebra Y a s t ∈ I := fun s t => by
  simp only [conjOverAlgebra, Matrix.mul_apply]
  refine Ideal.sum_mem _ fun u _ => Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun w _ => Ideal.mul_mem_left _ _ (h w u))

theorem conjOverAlgebra_map {C : Type} [CommRing C] [Algebra (LocalLiftingRing.OE E) C] (f : B →ₐ[LocalLiftingRing.OE E] C) (Y : GL (Fin m) (LocalLiftingRing.OE E))
    (a : Matrix (Fin m) (Fin m) B) : (conjOverAlgebra Y a).map f = conjOverAlgebra Y (a.map f) := by
  have hm : ∀ M N : Matrix (Fin m) (Fin m) B, (M * N).map f = M.map f * N.map f :=
    fun M N => Matrix.map_mul (f := f.toRingHom)
  simp only [conjOverAlgebra]
  have h1 : (Y.val.map (algebraMap (LocalLiftingRing.OE E) B)).map f = Y.val.map (algebraMap (LocalLiftingRing.OE E) C) := by
    ext s t; simp
  have h2 : ((Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) B)).map f =
      (Y⁻¹ : GL (Fin m) (LocalLiftingRing.OE E)).val.map (algebraMap (LocalLiftingRing.OE E) C) := by
    ext s t; simp
  rw [hm, hm, h1, h2]
end

noncomputable def blkFam {B : Type} [CommRing B] [Algebra (LocalLiftingRing.OE E) B] (YT YF : GL (Fin m) (LocalLiftingRing.OE E))
    (ρT ρF : G → Matrix (Fin m) (Fin m) B) (g : G) : FramedDeformation.BlockMatrix₃ m B :=
  Matrix.fromBlocks (conjOverAlgebra YT (ρT g)) 0 0 (conjOverAlgebra YF (ρF g))

def IsResiduallyTrivialLocalFamily (L : Fld) (P : Ideal Zb) {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (ρ : G → Matrix (Fin m) (Fin m) B.R) : Prop :=
  (∀ g ∈ loc L P, ∀ g' ∈ loc L P, ρ (g * g') = ρ g * ρ g') ∧ ρ 1 = 1 ∧
  (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc L P, h ∈ Gal N → ∀ s t,
    (ρ h - 1) s t ∈ maximalIdeal B.R ^ K) ∧
  ∀ h ∈ loc L P, ∀ s t, (ρ h - 1) s t ∈ maximalIdeal B.R

theorem blk_ent {B : Type} [CommRing B] (I : Ideal B) (a d : Matrix (Fin m) (Fin m) B)
    (ha : ∀ s t, a s t ∈ I) (hd : ∀ s t, d s t ∈ I) :
    ∀ i j, (Matrix.fromBlocks a 0 0 d : FramedDeformation.BlockMatrix₃ m B) i j ∈ I := by
  rintro (i | i) (j | j)
  · simpa using ha i j
  · simp
  · simp
  · simpa using hd i j

theorem blockFamily_sub_one {B : Type} [CommRing B] [Algebra (LocalLiftingRing.OE E) B] (YT YF : GL (Fin m) (LocalLiftingRing.OE E))
    (ρT ρF : G → Matrix (Fin m) (Fin m) B) (g : G) :
    blkFam YT YF ρT ρF g - 1 = Matrix.fromBlocks (conjOverAlgebra YT (ρT g - 1)) 0 0 (conjOverAlgebra YF (ρF g - 1)) := by
  rw [blkFam, ← Matrix.fromBlocks_one, ← conjOverAlgebra_sub_one, ← conjOverAlgebra_sub_one]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem lft_blkFam {D : FramedDeformation.GlobalLiftingData p E m} (hOk : D.Ok) (polarization_condition : ¬ D.pol) {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (Q : D.T)
    (YT YF : GL (Fin m) (LocalLiftingRing.OE E)) {ρT ρF : G → Matrix (Fin m) (Fin m) B.R}
    (hT : IsResiduallyTrivialLocalFamily D.L Q.1 ρT) (hF : IsResiduallyTrivialLocalFamily D.L Q.1 ρF)
    (hR : ∀ g ∈ loc D.F Q.1, ∀ i j, ‖(((D.R' g - 1) i j : LocalLiftingRing.OE E) : Qp p)‖ < 1) :
    FramedDeformation.IsContinuousLift D.pol D.L D.a D.R' (loc D.F Q.1) B (blkFam YT YF ρT ρF) := by
  have hsub : ∀ g ∈ loc D.F Q.1, g ∈ loc D.L Q.1 := fun g hg => ⟨hg.1, hOk.split Q.1 Q.2 hg⟩
  refine ⟨⟨fun x hx y hy => ?_, ?_, fun g _ _ => ?_, fun g hg hL => absurd (hOk.split Q.1 Q.2 hg) hL,
    fun hp => absurd hp polarization_condition⟩, fun K => ?_, fun g hg i j => ?_⟩
  · simp only [blkFam, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hT.1 x (hsub x hx) y (hsub y hy), hF.1 x (hsub x hx) y (hsub y hy), conjOverAlgebra_mul, conjOverAlgebra_mul]
  · simp only [blkFam]
    rw [hT.2.1, hF.2.1, conjOverAlgebra_one, conjOverAlgebra_one, Matrix.fromBlocks_one]
  · simp [blkFam]
  · obtain ⟨N1, h1, k1⟩ := hT.2.2.1 K
    obtain ⟨N2, h2, k2⟩ := hF.2.2.1 K
    have := h1; have := h2
    refine ⟨N1 ⊔ N2, inferInstance, fun g hg hgN => ?_⟩
    have g1 : g ∈ Gal N1 := IntermediateField.fixingSubgroup_antitone le_sup_left hgN
    have g2 : g ∈ Gal N2 := IntermediateField.fixingSubgroup_antitone le_sup_right hgN
    rw [blockFamily_sub_one]
    exact blk_ent _ _ _ (conjOverAlgebra_apply_mem_ideal _ _ _ (k1 g (hsub g hg) g1)) (conjOverAlgebra_apply_mem_ideal _ _ _ (k2 g (hsub g hg) g2))
  · have e : blkFam YT YF ρT ρF g i j - algebraMap (LocalLiftingRing.OE E) B.R (D.R' g i j) =
        (blkFam YT YF ρT ρF g - 1) i j - algebraMap (LocalLiftingRing.OE E) B.R ((D.R' g - 1) i j) := by
      simp only [Matrix.sub_apply, map_sub, Matrix.one_apply]
      split_ifs <;> simp
    rw [e]
    refine Ideal.sub_mem _ ?_ (B.lam _ (hR g hg i j))
    rw [blockFamily_sub_one]
    exact blk_ent _ _ _ (conjOverAlgebra_apply_mem_ideal _ _ _ (hT.2.2.2 g (hsub g hg))) (conjOverAlgebra_apply_mem_ideal _ _ _ (hF.2.2.2 g (hsub g hg))) i j

end ConjugatedBlockLift
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace GlobalCurveFamily
open IntegerRingLiftMap ConjugatedBlockLift
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {m : ℕ}

noncomputable def globalFamily (D : FramedDeformation.GlobalLiftingData p E m) {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (y₀ : FramedDeformation.OPt D.R₀) (frmV : D.PlacesAboveResidueChar₂ → Bool → GL (Fin m) (LocalLiftingRing.OE E))
    (ρv : D.PlacesAboveResidueChar₂ → Bool → G → Matrix (Fin m) (Fin m) B.R) (w : FramedDeformation.FramedPlace D.F D.T) (g : G) : FramedDeformation.BlockMatrix₃ m B.R :=
  match w with
  | Sum.inl Q => if h : (p : Zb) ∈ Q.1 then blkFam (frmV ⟨Q, h⟩ true) (frmV ⟨Q, h⟩ false) (ρv ⟨Q, h⟩ true) (ρv ⟨Q, h⟩ false) g
      else (D.ρ (Sum.inl Q) g).map ((Algebra.ofId (LocalLiftingRing.OE E) B.R).comp y₀)
  | Sum.inr v => (D.ρ (Sum.inr v) g).map ((Algebra.ofId (LocalLiftingRing.OE E) B.R).comp y₀)

theorem globalFamily_above_p (D : FramedDeformation.GlobalLiftingData p E m) {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (y₀ : FramedDeformation.OPt D.R₀) (frmV : D.PlacesAboveResidueChar₂ → Bool → GL (Fin m) (LocalLiftingRing.OE E))
    (ρv : D.PlacesAboveResidueChar₂ → Bool → G → Matrix (Fin m) (Fin m) B.R) (Q : D.PlacesAboveResidueChar₂) (g : G) :
    globalFamily D y₀ frmV ρv (Sum.inl Q.1) g = blkFam (frmV Q true) (frmV Q false) (ρv Q true) (ρv Q false) g := by
  simp only [globalFamily, dif_pos Q.2]

theorem globalFamily_away_from_p (D : FramedDeformation.GlobalLiftingData p E m) {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (y₀ : FramedDeformation.OPt D.R₀) (frmV : D.PlacesAboveResidueChar₂ → Bool → GL (Fin m) (LocalLiftingRing.OE E))
    (ρv : D.PlacesAboveResidueChar₂ → Bool → G → Matrix (Fin m) (Fin m) B.R) (w : FramedDeformation.FramedPlace D.F D.T)
    (hw : ∀ P : D.T, w = Sum.inl P → (p : Zb) ∉ P.1) (g : G) :
    globalFamily D y₀ frmV ρv w g = (D.ρ w g).map ((Algebra.ofId (LocalLiftingRing.OE E) B.R).comp y₀) := by
  rcases w with Q | v
  · simp only [globalFamily, dif_neg (hw Q rfl)]
  · rfl

theorem lft_globalFamily {D : FramedDeformation.GlobalLiftingData p E m} (hOk : D.Ok) (polarization_condition : ¬ D.pol) {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (y₀ : FramedDeformation.OPt D.R₀)
    (frmV : D.PlacesAboveResidueChar₂ → Bool → GL (Fin m) (LocalLiftingRing.OE E)) (ρv : D.PlacesAboveResidueChar₂ → Bool → G → Matrix (Fin m) (Fin m) B.R)
    (hρ : ∀ Q b, IsResiduallyTrivialLocalFamily D.L Q.1.1 (ρv Q b))
    (hR : ∀ Q : D.PlacesAboveResidueChar₂, ∀ g ∈ loc D.F Q.1.1, ∀ i j, ‖(((D.R' g - 1) i j : LocalLiftingRing.OE E) : Qp p)‖ < 1) (w : FramedDeformation.FramedPlace D.F D.T) :
    FramedDeformation.IsContinuousLift D.pol D.L D.a D.R' (FramedDeformation.dgp D.F D.T D.c w) B (globalFamily D y₀ frmV ρv w) := by
  by_cases hw : ∃ Q : D.PlacesAboveResidueChar₂, w = Sum.inl Q.1
  · obtain ⟨Q, rfl⟩ := hw
    have e : globalFamily D y₀ frmV ρv (Sum.inl Q.1) = blkFam (frmV Q true) (frmV Q false) (ρv Q true) (ρv Q false) :=
      funext fun g => globalFamily_above_p D y₀ frmV ρv Q g
    rw [e]
    exact lft_blkFam hOk polarization_condition Q.1 _ _ (hρ Q true) (hρ Q false) (hR Q)
  · have hw' : ∀ P : D.T, w = Sum.inl P → (p : Zb) ∉ P.1 := fun P hP hp => hw ⟨⟨P, hp⟩, hP⟩
    have e : globalFamily D y₀ frmV ρv w = fun g => (D.ρ w g).map ((Algebra.ofId (LocalLiftingRing.OE E) B.R).comp y₀) :=
      funext fun g => globalFamily_away_from_p D y₀ frmV ρv w hw' g
    rw [e]
    exact lift_map_of_not_polarized polarization_condition _ (hOk.locR.1 w)

theorem exists_algHom_map_eq_globalFamily {D : FramedDeformation.GlobalLiftingData p E m} (hOk : D.Ok) (polarization_condition : ¬ D.pol) {B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (y₀ : FramedDeformation.OPt D.R₀)
    (frmV : D.PlacesAboveResidueChar₂ → Bool → GL (Fin m) (LocalLiftingRing.OE E)) (ρv : D.PlacesAboveResidueChar₂ → Bool → G → Matrix (Fin m) (Fin m) B.R)
    (hρ : ∀ Q b, IsResiduallyTrivialLocalFamily D.L Q.1.1 (ρv Q b))
    (hR : ∀ Q : D.PlacesAboveResidueChar₂, ∀ g ∈ loc D.F Q.1.1, ∀ i j, ‖(((D.R' g - 1) i j : LocalLiftingRing.OE E) : Qp p)‖ < 1) :
    ∃ φR : D.R₀.R →ₐ[LocalLiftingRing.OE E] B.R, ∀ w, ∀ g ∈ FramedDeformation.dgp D.F D.T D.c w, (D.ρ w g).map φR = globalFamily D y₀ frmV ρv w g :=
  (hOk.locR.2 B (globalFamily D y₀ frmV ρv) (lft_globalFamily hOk polarization_condition y₀ frmV ρv hρ hR)).exists

theorem algHom_ext_of_map_family_eq {D : FramedDeformation.GlobalLiftingData p E m} (hOk : D.Ok) (polarization_condition : ¬ D.pol) {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f f' : D.R₀.R →ₐ[LocalLiftingRing.OE E] A.R)
    (h : ∀ w, ∀ g ∈ FramedDeformation.dgp D.F D.T D.c w, (D.ρ w g).map f = (D.ρ w g).map f') : f = f' :=
  (hOk.locR.2 A (fun w g => (D.ρ w g).map f) fun w => lift_map_of_not_polarized polarization_condition f (hOk.locR.1 w)).unique
    (fun _ _ _ => rfl) fun w g hg => (h w g hg).symm

end GlobalCurveFamily
end PeriodModule
end
