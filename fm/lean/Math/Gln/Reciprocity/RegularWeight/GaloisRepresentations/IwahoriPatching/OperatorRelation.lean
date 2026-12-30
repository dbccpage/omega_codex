import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Defs
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.Discriminants
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Reciprocity.RegularWeight.GaloisCohomology.CentralExtensions.GaloisFixedElement
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.Interpolation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalDataStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.LocalLift
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.LocalBound
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.TaylorWilesInertia
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.Scalars
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.HeckePolynomialCongruence
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Minors.JordanBases
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.BoundedTangentVectors
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.GramOperatorAnnihilation

theorem endEqZeroOfVanishOnConstituents_holds : T.EndEqZeroOfVanishOnConstituents := by
  intro l _ E m D q Q C I φ H Ω hΩ
  have hw : ∀ w ∈ (⨆ x, H.W x), Ω.baseChange (Ql l) w = 0 := by
    intro w hw
    exact Submodule.iSup_induction H.W (motive := fun w => Ω.baseChange (Ql l) w = 0) hw hΩ (map_zero _)
      fun a b ha hb => by rw [map_add, ha, hb, add_zero]
  have h0 : Ω.baseChange (Ql l) = 0 := LinearMap.ext fun w => hw w (H.top ▸ Submodule.mem_top)
  apply LinearMap.ext
  intro v
  apply FramedDeformation.LeibnizDeterminantOfEndomorphisms.one_tmul_inj (R := OE E) (A := Ql l) (M := H.M) (fun a b h => Subtype.ext h)
  show (1 : Ql l) ⊗ₜ[OE E] Ω v = (1 : Ql l) ⊗ₜ[OE E] (0 : Module.End (OE E) H.M) v
  rw [← LinearMap.baseChange_tmul, h0]
  simp

theorem gramOp_holds : T.GramOp := by
  intro l _ E m D q Q C I φ H ι _ gs hgs
  refine ⟨FramedDeformation.LeibnizDeterminantOfEndomorphisms.leibnizDetEnd fun a c => H.t (gs a * gs c), ?_, ?_⟩
  · intro x w hw
    exact FramedDeformation.LeibnizDeterminantOfEndomorphisms.leibnizDetEnd_baseChange_eq_det_smul (H.W x) _ _ (fun a c w hw => H.tr _ (mul_mem (hgs a) (hgs c)) x w hw) w hw
  · intro A _ _ α b p hp
    have key := FramedDeformation.LeibnizDeterminantOfEndomorphisms.endDivisibleBy_leibnizDetEnd_sub (c := ((l : OE E) ^ b)) (fun a c => α (p a c))
      (fun a c => H.t (gs a * gs c)) fun a c => hp a c
    rw [← FramedDeformation.LeibnizDeterminantOfEndomorphisms.alg_det] at key
    exact key

end FramedDeformation.GramOperatorAnnihilation

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace ZTwSt

def RegularElementsBasisExist : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m), D.Ok → Fd D.L → D.F = kp D.L →
  Submodule.span (Ql l) ((fun h => (D.R' h).toBlocks₁₁.map ((↑) : OE E → Ql l)) ''
    RegSet D.L fun g => (D.R' g).map ((↑) : OE E → Ql l)) = ⊤ →
  ∃ (h : Fin m × Fin m → G) (σ : G),
    (∀ k, h k ∈ CyclotomicTowerGroup l D.L ∧ 0 < ‖((D.R' (h k)).toBlocks₁₁.map ((↑) : OE E → Ql l)).charpoly.discr‖) ∧
    (LinearPaths.coordinateMatrix₃ fun k => (D.R' (h k)).toBlocks₁₁).det ≠ 0 ∧
    σ ∈ Gal D.L ∧ LinearPaths.HasScalarDiagonalBlocks (D.R' σ) ∧ 0 < ‖eps l σ - 1‖ ∧ ‖eps l σ - 1‖ ≤ ‖(l : Ql l)‖ ^ 2

def Rings : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (N : ℕ), FiniteDimensional ℚ_[l] E →
  Unif ϖ → (ϖ : Ql l) ≠ 0 → 0 < N →
  ∃ (A Λ : CompleteNoetherianLocalAlgebra E) (u : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ : OPt A),
    Finite Λ.R ∧ IsDisc A u ∧ Function.Surjective (algebraMap (OE E) Λ.R) ∧
    RingHom.ker (algebraMap (OE E) Λ.R) = spanAlgebraMapPow ϖ N (OE E) ∧
    ∀ (o : OE E) (s : A.R), Ideal.Quotient.mk _ s = j (algebraMap _ Λ.R o) → o - a₀ s ∈ spanAlgebraMapPow ϖ N (OE E)

def CyclotomicCharacterModPower : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (Λ : CompleteNoetherianLocalAlgebra E) (N₀ : ℕ), FiniteDimensional ℚ_[l] E →
  (l : Λ.R) ^ N₀ = 0 →
  ∃ ε : G → Λ.R, (∀ g : G, ∀ n : ℕ, (∀ ζ : Qb, ζ ^ l ^ N₀ = 1 → g ζ = ζ ^ n) → ε g = n) ∧
    ∀ g : G, ∃ o : OE E, (o : Ql l) = eps l g ∧ ε g = algebraMap _ Λ.R o

def LiftM : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (Λ : CompleteNoetherianLocalAlgebra E) (N₀ : ℕ), D.Ok →
  Finite Λ.R → (l : Λ.R) ^ N₀ = 0 →
  IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) Λ (fun g => (D.R' g).map (algebraMap (OE E) Λ.R)) ∧
  UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) (fun g => (D.R' g).map (algebraMap (OE E) Λ.R)) ∧
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal D.F, g ∈ Gal N → (D.R' g).map (algebraMap (OE E) Λ.R) = 1

def KernelFieldExists : Prop := ∀ (L : Fld) (Λ : Type) [CommRing Λ] (m : ℕ) (rt : G → BlockMatrix₃ m Λ), Fd L →
  IsHom (Gal (kp L)) rt → rt 1 = 1 →
  (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal (kp L), g ∈ Gal N → rt g = 1) →
  ∃ M : Fld, FiniteDimensional ℚ M ∧ GalOver (kp L) M ∧ L ≤ M ∧ Gal M ≤ Gal L ∧
    ∀ g ∈ Gal L, (g ∈ Gal M ↔ rt g = 1)

def AdjointModuleIsGSet : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (Λ : CompleteNoetherianLocalAlgebra E) (N₀ : ℕ)
  (ε : G → Λ.R), D.Ok → Fd D.L → D.F = kp D.L → Finite Λ.R → (l : Λ.R) ^ N₀ = 0 →
  IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) Λ (fun g => (D.R' g).map (algebraMap (OE E) Λ.R)) →
  UnrO D.F D.T (Fin.elim0 : Fin 0 → Ideal Zb) (fun g => (D.R' g).map (algebraMap (OE E) Λ.R)) →
  (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal D.F, g ∈ Gal N → (D.R' g).map (algebraMap (OE E) Λ.R) = 1) →
  (∀ g ∈ Gal D.F, ∀ n : ℕ, (∀ ζ : Qb, ζ ^ l ^ N₀ = 1 → g ζ = ζ ^ n) → ε g = n) →
  IsUnramifiedTorsionGaloisModule l N₀ D.F (adW D.pol fun g => (D.R' g).map (algebraMap (OE E) Λ.R)) ε D.T D.c

def DetMultipleMemSpan : Prop := ∀ (m : ℕ) (O Λ : Type) [CommRing O] [CommRing Λ] [Algebra O Λ]
  (Y : Fin m × Fin m → Matrix (Fin m) (Fin m) O) (β : O), (LinearPaths.coordinateMatrix₃ Y).det ∣ β →
  ∀ X : Matrix (Fin m) (Fin m) Λ, algebraMap O Λ β • X ∈
    Submodule.span Λ (Set.range fun k => (Y k).map (algebraMap O Λ))

def CongruentDiscriminantNormEq : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (ϖ : OE E) (N : ℕ)
  (X Y : Matrix (Fin m) (Fin m) (OE E)), (∀ i j, X i j - Y i j ∈ spanAlgebraMapPow ϖ N (OE E)) →
  ‖(ϖ : Ql l)‖ ^ N < ‖(X.map ((↑) : OE E → Ql l)).charpoly.discr‖ →
  ‖(Y.map ((↑) : OE E → Ql l)).charpoly.discr‖ = ‖(X.map ((↑) : OE E → Ql l)).charpoly.discr‖

end ZTwSt
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace ZTwAs
open ZTwSt

theorem power_mem_aux {l : ℕ} [Fact l.Prime] {E : Cf l} {ϖ o : OE E} {N : ℕ} (h : ϖ ^ N ∣ o) :
    o ∈ spanAlgebraMapPow ϖ N (OE E) := by
  unfold spanAlgebraMapPow; rw [Ideal.mem_span_singleton]; simpa using h

theorem norm_le_pow_of_mem_spanAlgebraMapPow {l : ℕ} [Fact l.Prime] {E : Cf l} {ϖ o : OE E} {N : ℕ} (h : o ∈ spanAlgebraMapPow ϖ N (OE E)) :
    ‖(o : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ ^ N := by
  unfold spanAlgebraMapPow at h; rw [Ideal.mem_span_singleton] at h
  have := LinearPaths.EvaluationMap.nrm_of_dvd (l := l) (E := E) (a := ϖ ^ N) (b := o) (by simpa using h)
  simpa using this

theorem ev_lt {x c : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (hc : 0 < c) : ∀ᶠ a : ℕ in atTop, x ^ a < c :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).eventually (gt_mem_nhds hc)

theorem taylorWilesDataExist_of_parts (hSel : ZTwSt.RegularElementsBasisExist) (hR : ZTwSt.Rings) (hC : ZTwSt.CyclotomicCharacterModPower) (hL : ZTwSt.LiftM) (hK : ZTwSt.KernelFieldExists)
    (hG : ZTwSt.AdjointModuleIsGSet) (hS : ZTwSt.DetMultipleMemSpan) (hN : ZTwSt.CongruentDiscriminantNormEq) : IwahoriSelfPatching.T.TaylorWilesDataExist := by
  intro l _ E m D hOk hFd hFL hspan
  have f₀ := hOk.fd
  obtain ⟨ϖ, w0, w1, w2⟩ := LocalLiftingRing.unif f₀
  have hU : Unif ϖ := ⟨w1, w2⟩
  obtain ⟨h, σ, hh, hdet, hσL, hσS, hσ0, hσ1⟩ := hSel l E m D hOk hFd hFL hspan
  have hdet' : 0 < ‖((LinearPaths.coordinateMatrix₃ fun k => (D.R' (h k)).toBlocks₁₁).det : Ql l)‖ :=
    norm_pos_iff.2 fun e => hdet (Subtype.ext e)
  have h2 : (0 : ℝ) < ‖(2 : Ql l)‖ := norm_pos_iff.2 two_ne_zero
  obtain ⟨a₀, ha₁, ha₂, ha₃⟩ := ((Filter.eventually_all.2 fun k => ev_lt (norm_nonneg _) w1 (hh k).2).and
    ((ev_lt (norm_nonneg _) w1 hdet').and (ev_lt (norm_nonneg _) w1 hσ0))).exists
  obtain ⟨s, hs⟩ := (ev_lt (norm_nonneg (ϖ : Ql l)) w1 h2).exists
  set b : ℕ := 1 * (24 * s + 18 * a₀) with hb
  set N : ℕ := 6 * b + 6 + a₀ + 1 with hNd
  obtain ⟨A, Λ, u, j, z₀, hfin, hdisc, hsurj, hker, hends⟩ := hR l E ϖ N f₀ hU w0 (by omega)
  have kill : ∀ o : OE E, ϖ ^ N ∣ o → algebraMap (OE E) Λ.R o = 0 := fun o ho => by
    rw [← RingHom.mem_ker, hker]; exact power_mem_aux ho
  have hlN : (l : Λ.R) ^ N = 0 := by
    have := kill ((l : OE E) ^ N) (pow_dvd_pow_of_dvd (w2 _ LocalLiftingRing.norm_natCast_coefficientRing_lt_one) N)
    simpa using this
  set rt : G → BlockMatrix₃ m Λ.R := fun g => (D.R' g).map (algebraMap (OE E) Λ.R) with hrt
  obtain ⟨hLft, hUnr, hsm⟩ := hL l E m D Λ N hOk hfin hlN
  obtain ⟨ε, hcyc, heps⟩ := hC l E Λ N f₀ hlN
  have hLF : ∀ g ∈ Gal D.L, g ∈ Gal D.F := fun g hg => LinearPaths.EvaluationMap.gal_anti hOk.cm.le hg
  have hhom : IsHom (Gal D.F) rt := hLft.gh.hom
  obtain ⟨M, hMfd, hMgal, hLM, hML, hMker⟩ := hK D.L Λ.R m rt hFd (hFL ▸ hhom) hLft.gh.one (hFL ▸ hsm)
  have hgs := hG l E m D Λ N ε hOk hFd hFL hfin hlN hLft hUnr hsm (fun g _ n hn => hcyc g n hn)
  obtain ⟨hsw1, hsw2⟩ := LinearPaths.firstBlockSpansLieAlgebra_holds m Λ.R D.pol D.L (Gal D.F) _ rt hLft.gh
  set h' : Fin (m * m) → G := fun i => h (finProdFinEquiv.symm i) with hh'
  set β : Λ.R := algebraMap (OE E) Λ.R ϖ ^ a₀ with hβ
  obtain ⟨c, hc⟩ := LpPiA.ex_conj
  have hcF : c ∈ Gal D.F := hFL ▸ ((LinearPaths.tower_holds.2.2.2.2.1 D.L hFd).2 c hc).1
  have hcL : c ∉ Gal D.L := hOk.cm.cx c hc
  have hdv : (LinearPaths.coordinateMatrix₃ fun k => (D.R' (h k)).toBlocks₁₁).det ∣ ϖ ^ a₀ :=
    LinearPaths.EvaluationMap.dvd_of_nrm hdet (by rw [Subring.coe_pow, norm_pow]; exact ha₂.le)
  have hspW : ∀ w : Omg m D.pol → Λ.R, β • w ∈ Submodule.span Λ.R
      {y | ∃ g ∈ Gal D.F, ∃ i b, y = adW D.pol rt g *ᵥ eW D.pol (fun _ : Fin 1 => 1) rt (h' i) b} := by
    refine hsw1 (m * m) h' β ⟨c, hcF, hcL⟩ fun X => ?_
    have := hS m (OE E) Λ.R (fun k => (D.R' (h k)).toBlocks₁₁) (ϖ ^ a₀) hdv X
    rw [map_pow] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨k, rfl⟩
    exact ⟨finProdFinEquiv k, by simp only [hh', Equiv.symm_apply_apply]; rfl⟩
  have hσF : σ ∈ Gal D.F := hLF σ hσL
  obtain ⟨hadS, hcomm⟩ := hsw2 σ hσF hσL (LinearPaths.EvaluationMap.hasScalarDiagonalBlocks_map (algebraMap (OE E) Λ.R) hσS)
  have hepS : ε σ - 1 ∣ β := by
    obtain ⟨o, ho, he⟩ := heps σ
    have hc1 : ((o - 1 : OE E) : Ql l) = eps l σ - 1 := by rw [← ho]; rfl
    have h1 : o - 1 ≠ 0 := fun e => by
      have : ((o - 1 : OE E) : Ql l) = 0 := by rw [e]; rfl
      rw [hc1] at this
      rw [this, norm_zero] at hσ0; exact lt_irrefl _ hσ0
    have h2 : o - 1 ∣ ϖ ^ a₀ := LinearPaths.EvaluationMap.dvd_of_nrm h1 (by
      rw [Subring.coe_pow, norm_pow, hc1]; exact ha₃.le)
    rw [he, hβ, ← map_pow, ← map_one (algebraMap (OE E) Λ.R), ← map_sub]
    exact map_dvd _ h2
  have hMF : ∀ g ∈ Gal M, g ∈ Gal D.F := fun g hg => hLF g (hML hg)
  have hrtM : ∀ g ∈ Gal M, rt g = 1 := fun g hg => (hMker g (hML hg)).1 hg
  obtain ⟨q, ι, Q, hQ⟩ := existsTaylorWilesPrimes_holds l N D.F D.L Λ.R (Omg m D.pol) (adW D.pol rt) ε D.T D.c (m * m) 1 h'
    (fun i b => eW D.pol (fun _ : Fin 1 => 1) rt (h' i) b) β σ M (fun _ => D.L) hgs hOk.cm hMfd
    (hFL ▸ hMgal) hLM
    (fun g hg => GlobalSetupCyclotomicLemmas.adjointMatrix_eq_one_of_eq_one _ _ _ (hrtM g hg) (hrtM _ (inv_mem hg))) (fun _ => hOk.cm.fd)
    (fun _ g hg g' hg' => mul_mem (mul_mem (mul_mem hg hg') (inv_mem hg)) (inv_mem hg'))
    (fun i => GlobalSetupCyclotomicLemmas.mem_gal_of_mem_cyclotomicTowerGroup (hh _).1) hspW hσL
    (fun g hg => (hMker _ (mul_mem (mul_mem (mul_mem hσL hg) (inv_mem hσL)) (inv_mem hg))).2
      ((hcomm g (hLF g hg) hg))) hadS hepS
  have h'F : ∀ i, h' i ∈ Gal D.F := fun i => hLF _ (GlobalSetupCyclotomicLemmas.mem_gal_of_mem_cyclotomicTowerGroup (hh _).1).1
  have hφ : ∀ n i, (h' (ι i))⁻¹ * (Q n).φ i ∈ Gal M := fun n i => (Subgroup.mem_inf.1 ((hQ n).2.1 i).2).1
  have hφe : ∀ n i, (Q n).φ i = h' (ι i) * ((h' (ι i))⁻¹ * (Q n).φ i) := fun n i => by group
  have hrtφ : ∀ n i, rt ((Q n).φ i) = rt (h' (ι i)) := fun n i => by
    rw [hφe n i]; exact GlobalSetupCyclotomicLemmas.hom_eq hhom (h'F _) (hMF _ (hφ n i)) (hrtM _ (hφ n i))
  refine ⟨q, Q, ‖(ϖ : Ql l)‖ ^ a₀, pow_pos (norm_pos_iff.2 w0) _, ⟨ϖ, b, N, N, A, Λ, u, j, z₀, rt, ε,
    (2 * β) ^ 3, hU, hdisc, by omega, ⟨hfin, hOk.lift, hOk.unr, hLft, hUnr,
      fun g _ i i' s hs => ⟨hends _ s hs, hends _ s hs⟩⟩, hlN, fun g _ n hn => hcyc g n hn,
    fun n => ⟨(hQ n).1, ?_⟩, ?_⟩,
    fun n => ⟨GlobalSetupCyclotomicLemmas.taylorWiles_mono_level _ l N n _ _ _ (hQ n).1, fun i => ⟨((hQ n).2.1 i).1, ?_⟩⟩⟩
  · have e : (fun i => eW D.pol (fun _ : Fin 1 => 1) rt ((Q n).φ i)) =
        fun i => (fun i b => eW D.pol (fun _ : Fin 1 => 1) rt (h' i) b) (ι i) := by
      funext i b; simp only [eW, hrtφ n i]
    rw [e]; exact (hQ n).2.2
  · exact CoeffFieldArithmetic.aX_holds l E ϖ ϖ 1 s a₀ Λ (by simp) hs.le
  · set k := finProdFinEquiv.symm (ι i) with hk
    set g' := (h' (ι i))⁻¹ * (Q n).φ i with hg'
    have hRφ : D.R' ((Q n).φ i) = D.R' (h k) * D.R' g' := by
      rw [hφe n i]; exact hOk.lift.gh.hom _ (h'F _) _ (hMF _ (hφ n i))
    have hz : (D.R' g' - 1).map (algebraMap (OE E) Λ.R) = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one (algebraMap (OE E) Λ.R) (map_zero _) (map_one _)]
      exact sub_eq_zero.2 (hrtM _ (hφ n i))
    have hg1 : ∀ x y, (D.R' g' - 1) x y ∈ spanAlgebraMapPow ϖ N (OE E) := fun x y => by
      rw [← hker, RingHom.mem_ker]; exact congrFun (congrFun hz x) y
    have hXY : ∀ x y, (D.R' (h k)).toBlocks₁₁ x y - (D.R' ((Q n).φ i)).toBlocks₁₁ x y ∈ spanAlgebraMapPow ϖ N (OE E) := by
      intro x y
      have e2 : D.R' (h k) - D.R' (h k) * D.R' g' = D.R' (h k) * (1 - D.R' g') := by rw [mul_sub, mul_one]
      simp only [Matrix.toBlocks₁₁, Matrix.of_apply]
      rw [hRφ, ← Matrix.sub_apply, e2, Matrix.mul_apply]
      refine Ideal.sum_mem _ fun z _ => Ideal.mul_mem_left _ _ ?_
      have := (spanAlgebraMapPow ϖ N (OE E)).neg_mem (hg1 z (Sum.inl y))
      rwa [← Matrix.neg_apply, neg_sub] at this
    have hlt : ‖(ϖ : Ql l)‖ ^ N < ‖((D.R' (h k)).toBlocks₁₁.map ((↑) : OE E → Ql l)).charpoly.discr‖ :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) w1.le (by omega)) (ha₁ k)
    rw [hN l E m ϖ N _ _ hXY hlt]; exact (ha₁ k).le

end ZTwAs
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace ZTwP

theorem spanD_holds : ZTwSt.DetMultipleMemSpan := by
  intro m O Λ _ _ _ Y β ⟨t, ht⟩ X
  set C := (LinearPaths.coordinateMatrix₃ Y).map (algebraMap O Λ) with hC
  set c : Fin m × Fin m → Λ := (fun ij : Fin m × Fin m => X ij.1 ij.2) ᵥ* C.adjugate with hc
  have e : c ᵥ* C = C.det • fun ij : Fin m × Fin m => X ij.1 ij.2 := by
    rw [hc, Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hd : C.det = algebraMap O Λ (LinearPaths.coordinateMatrix₃ Y).det := by
    rw [hC, RingHom.map_det]; rfl
  have key : algebraMap O Λ β • X = ∑ k, (algebraMap O Λ t * c k) • (Y k).map (algebraMap O Λ) := by
    ext i j
    have h1 := congrFun e (i, j)
    simp only [Matrix.vecMul, dotProduct, hC, LinearPaths.coordinateMatrix₃, Matrix.map_apply, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, ht, map_mul]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [h1, ← hd, hC]; simp only [LinearPaths.coordinateMatrix₃]; ring
  rw [key]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem congruentDiscriminantNormEq_holds : ZTwSt.CongruentDiscriminantNormEq := by
  intro l _ E m ϖ N X Y hXY hlt
  refine (LinearPaths.pert_holds l m (‖(ϖ : Ql l)‖ ^ N)).1 _ _ (fun i j => ⟨LinearPaths.EvaluationMap.nrm_le _, LinearPaths.EvaluationMap.nrm_le _, ?_⟩) hlt
  have h := hXY i j
  unfold spanAlgebraMapPow at h; rw [Ideal.mem_span_singleton] at h
  have := LinearPaths.EvaluationMap.nrm_of_dvd (l := l) (E := E) (a := ϖ ^ N) (b := X i j - Y i j) (by simpa using h)
  simpa using this

def kerS (L : Fld) {Λ : Type} [CommRing Λ] {m : ℕ} (rt : G → BlockMatrix₃ m Λ) (hL : Gal L ≤ Gal (kp L))
    (hom : IsHom (Gal (kp L)) rt) (one : rt 1 = 1) : Subgroup G where
  carrier := {g | g ∈ Gal L ∧ rt g = 1}
  one_mem' := ⟨one_mem _, one⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [hom a (hL ha.1) b (hL hb.1), ha.2, hb.2, one_mul]⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    have := hom a (hL ha.1) a⁻¹ (hL (inv_mem ha.1))
    rw [mul_inv_cancel, one, ha.2, one_mul] at this; exact this.symm⟩

theorem kernelFieldExists_holds : ZTwSt.KernelFieldExists := by
  intro L Λ _ m rt hFd hom one ⟨N, hN, hNt⟩
  have hL : Gal L ≤ Gal (kp L) := LinearPaths.EvaluationMap.gal_anti hFd.1.le
  obtain ⟨M, hM, hLM, hGM⟩ := LinearPaths.tower_holds.2.2.2.2.2 L (kerS L rt hL hom one) N hN
    (fun g hg => hg.1) (fun g hg => ⟨(Subgroup.mem_inf.1 hg).1,
      hNt g (hL (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg).2⟩) hFd.1.fd
  have hmem : ∀ g, g ∈ Gal M ↔ g ∈ Gal L ∧ rt g = 1 := fun g => by rw [hGM]; rfl
  have nrm : ∀ g ∈ Gal (kp L), ∀ h ∈ Gal L, g * h * g⁻¹ ∈ Gal L := fun g hg h hh => by
    by_cases hgL : g ∈ Gal L
    · exact mul_mem (mul_mem hgL hh) (inv_mem hgL)
    · have h1 : g * h ∉ Gal L := fun e => hgL (by
        have := mul_mem e (inv_mem hh); rwa [mul_inv_cancel_right] at this)
      have h2 : g⁻¹ ∉ Gal L := fun e => hgL (by simpa using inv_mem e)
      exact hFd.1.two _ (mul_mem hg (hL hh)) _ (inv_mem hg) h1 h2
  refine ⟨M, hM, ⟨hFd.1.le.trans hLM, fun g hg h hh => ?_⟩, hLM, fun g hg => ((hmem g).1 hg).1,
    fun g hg => ⟨fun h => ((hmem g).1 h).2, fun h => (hmem g).2 ⟨hg, h⟩⟩⟩
  obtain ⟨h1, h2⟩ := (hmem h).1 hh
  refine (hmem _).2 ⟨nrm g hg h h1, ?_⟩
  rw [hom _ (mul_mem hg (hL h1)) _ (inv_mem hg), hom _ hg _ (hL h1), h2, mul_one,
    ← hom _ hg _ (inv_mem hg), mul_inv_cancel, one]

end ZTwP
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial Filter Topology

noncomputable section
namespace FramedDeformation.ConjugateElementSelection
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem conj_mem {L : Fld} {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal (kp L) :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixedField_iff _ _).1
      ((inf_le_right : L ⊓ IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c}) ≤ _) hx) c
      (Subgroup.subset_closure hc)

theorem conj_sq {c : G} (hc : GreenbergWilesCohomology.Conj c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  refine AlgEquiv.ext fun x => φ.injective ?_
  show φ (c (c x)) = φ x
  rw [hφ, hφ, Complex.conj_conj]

theorem scal_of (hm : 0 < m) (X : Matrix (Fin m) (Fin m) (OE E))
    (h : ∃ z : Ql l, X.map ((↑) : OE E → Ql l) = z • 1) : ∃ z : OE E, X = z • 1 := by
  obtain ⟨z, hz⟩ := h
  refine ⟨X ⟨0, hm⟩ ⟨0, hm⟩, ?_⟩
  ext i j
  have e1 := congrFun (congrFun hz i) j
  have e2 := congrFun (congrFun hz ⟨0, hm⟩) ⟨0, hm⟩
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, if_true, mul_one] at e1 e2 ⊢
  rw [e1, Subring.coe_mul, e2]; split_ifs <;> simp

theorem blockScalar_pow {pol : Prop} {L F : Fld} {a : G → OE E} {q : G → BlockMatrix₃ m (OE E)} (sub : Gal L ≤ Gal F)
    (gh : IsBlockInducedHom pol L (Gal F) a q) {σ : G} (mσ : σ ∈ Gal L) (hb : FramedDeformation.LinearPaths.HasScalarDiagonalBlocks (q σ)) (j : ℕ) :
    FramedDeformation.LinearPaths.HasScalarDiagonalBlocks (q (σ ^ j)) := by
  obtain ⟨z, z', e1, e2⟩ := hb
  induction j with
  | zero => exact ⟨1, 1, by simp [gh.one, FramedDeformation.LpPiA.toBlocks_inl_inl_one], by simp [gh.one, FramedDeformation.LpPiA.toBlocks_inr_inr_one]⟩
  | succ j ih =>
    obtain ⟨w, w', q1, q2⟩ := ih
    have mj := pow_mem mσ j
    refine ⟨w * z, w' * z', ?_, ?_⟩
    · rw [pow_succ, gh.hom _ (sub mj) _ (sub mσ), FramedDeformation.LpPiA.toBlocks_inl_inl_mul, (gh.ev _ (sub mj) mj).1, zero_mul, add_zero,
        q1, e1]
      simp [smul_smul, mul_comm]
    · rw [pow_succ, gh.hom _ (sub mj) _ (sub mσ), FramedDeformation.LpPiA.toBlocks_inr_inr_mul, (gh.ev _ (sub mj) mj).2, zero_mul, zero_add,
        q2, e2]
      simp [smul_smul, mul_comm]

end FramedDeformation.ConjugateElementSelection
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial Filter Topology

noncomputable section
namespace FramedDeformation.ConjugateElementSelection

theorem sel (hS : FramedDeformation.T.Scal) : FramedDeformation.ZTwSt.RegularElementsBasisExist := by
  intro l _ E m D ok _ hF hsp
  have cm := ok.cm
  have sub : Gal D.L ≤ Gal D.F := FramedDeformation.LinearPaths.EvaluationMap.gal_anti cm.le
  let Q : G → BlockMatrix₃ m (Ql l) := fun g => (D.R' g).map ((↑) : OE E → Ql l)
  have gh : IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => ((D.a g : OE E) : Ql l)) Q :=
    FramedDeformation.LinearPaths.EvaluationMap.gHom_map_restrict ok.lift.gh (OE E).subtype le_rfl (fun _ _ => Iff.rfl) (fun _ _ => rfl)
  have co := FramedDeformation.LpPiA.contOn gh.hom (fun g _ i j => LocalLiftingRing.nle (D.R' g i j)) (fun ε e =>
    (ok.lift.cont ε e).imp fun N q => ⟨q.1, fun g h1 h2 i j => by
      have e : Q g - 1 = (D.R' g - 1).map (OE E).subtype := by
        rw [Matrix.map_sub _ (map_sub (OE E).subtype), Matrix.map_one _ (map_zero (OE E).subtype) (map_one (OE E).subtype)]; rfl
      rw [e]; exact q.2 g h1 h2 i j⟩)
  have s11 : Submodule.span (Ql l) ((fun g => (Q g).toBlocks₁₁) '' Gal D.L) = ⊤ := by
    rw [← ok.irr]; congr 1; ext X; constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, rfl⟩
  obtain ⟨c, hc⟩ := FramedDeformation.LpPiA.ex_conj
  have cF : c ∈ Gal D.F := by rw [hF]; exact conj_mem hc
  have s22 := FramedDeformation.LpPiA.span22 cm gh cF (cm.cx c hc) (conj_sq hc) s11
  obtain ⟨σ, mσ, sc, inf⟩ := hS l E D.L Bool (fun _ => m)
    (fun b g => if b then (Q g).toBlocks₁₁ else (Q g).toBlocks₂₂) ok.fd cm.fd (by
      rintro (_ | _)
      · refine ⟨fun g hg g' hg' => ?_, by simp [gh.one, FramedDeformation.LpPiA.toBlocks_inr_inr_one], continuousOn_pi.2 fun i =>
          continuousOn_pi.2 fun j => (co (Sum.inr i) (Sum.inr j)).mono sub,
          fun g _ s t => (D.R' g (Sum.inr s) (Sum.inr t)).2, s22⟩
        simp only [Bool.false_eq_true, if_false]
        rw [gh.hom g (sub hg) g' (sub hg'), FramedDeformation.LpPiA.toBlocks_inr_inr_mul, (gh.ev g (sub hg) hg).2, zero_mul, zero_add]
      · refine ⟨fun g hg g' hg' => ?_, by simp [gh.one, FramedDeformation.LpPiA.toBlocks_inl_inl_one], continuousOn_pi.2 fun i =>
          continuousOn_pi.2 fun j => (co (Sum.inl i) (Sum.inl j)).mono sub,
          fun g _ s t => (D.R' g (Sum.inl s) (Sum.inl t)).2, s11⟩
        simp only [if_true]
        rw [gh.hom g (sub hg) g' (sub hg'), FramedDeformation.LpPiA.toBlocks_inl_inl_mul, (gh.ev g (sub hg) hg).1, zero_mul, add_zero])
  have bσ : FramedDeformation.LinearPaths.HasScalarDiagonalBlocks (D.R' σ) := by
    obtain ⟨z, e⟩ := scal_of ok.pos (D.R' σ).toBlocks₁₁ (sc true)
    obtain ⟨z', e'⟩ := scal_of ok.pos (D.R' σ).toBlocks₂₂ (sc false)
    exact ⟨z, z', e, e'⟩
  obtain ⟨k, k0, hk⟩ := FramedDeformation.LpPiA.eps_small (l := l) σ
  obtain ⟨h, mh, dh⟩ := FramedDeformation.LpPiA.basis_of (fun g => (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l))
    (RegSet D.L fun g => (D.R' g).map ((↑) : OE E → Ql l)) hsp
  have det : (FramedDeformation.LinearPaths.coordinateMatrix₃ fun k => (D.R' (h k)).toBlocks₁₁).det ≠ 0 := fun e => by
    have := FramedDeformation.LinearPaths.EvaluationMap.det_crdM_map (OE E).subtype fun k => (D.R' (h k)).toBlocks₁₁
    rw [e, map_zero] at this
    exact dh this
  refine ⟨h, σ ^ k, fun i => ⟨(mh i).1, norm_pos_iff.2 (FramedDeformation.LpPiA.discr_ne ok.pos _ (mh i).2)⟩, det,
    pow_mem mσ k, blockScalar_pow sub ok.lift.gh mσ bσ k, ?_, ?_⟩
  · rw [FramedDeformation.LpPiA.eps_pow]; exact norm_pos_iff.2 (sub_ne_zero.2 (inf k k0))
  · rw [FramedDeformation.LpPiA.eps_pow]; exact hk

end FramedDeformation.ConjugateElementSelection
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.CyclotomicCoefficientMap
variable {l : ℕ} [Fact l.Prime]

def zpO (E : Cf l) : ℤ_[l] →+* OE E :=
  ((algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom).codRestrict (OE E) fun z =>
    LocalLiftingRing.mem_coefficientRing_iff.2 ⟨E.algebraMap_mem _, by
      show ‖algebraMap ℚ_[l] (Ql l) (z : ℚ_[l])‖ ≤ 1
      rw [FramedDeformation.CyclotomicCharacterEstimates.norm_alg]; exact PadicInt.norm_le_one z⟩

theorem coe_padicInt_to_integers (E : Cf l) (z : ℤ_[l]) :
    ((zpO E z : OE E) : Ql l) = algebraMap ℚ_[l] (Ql l) (z : ℚ_[l]) := rfl

theorem cyclotomicCharacterModPower₂ : FramedDeformation.ZTwSt.CyclotomicCharacterModPower := by
  intro l _ E Λ N₀ _ hl
  refine ⟨fun g => algebraMap (OE E) Λ.R (zpO E (FramedDeformation.CyclotomicCharacterEstimates.chi l g)), fun g n hg => ?_,
    fun g => ⟨zpO E (FramedDeformation.CyclotomicCharacterEstimates.chi l g), coe_padicInt_to_integers E _, rfl⟩⟩
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (FramedDeformation.CyclotomicCharacterEstimates.chi_congr N₀ n g hg)
  have e : FramedDeformation.CyclotomicCharacterEstimates.chi l g = t * (l : ℤ_[l]) ^ N₀ + n := by rw [ht]; ring
  show algebraMap (OE E) Λ.R (zpO E (FramedDeformation.CyclotomicCharacterEstimates.chi l g)) = n
  rw [e, map_add, map_mul, map_pow, map_natCast, map_natCast, map_add, map_mul, map_pow, map_natCast,
    map_natCast, hl, mul_zero, zero_add]

end FramedDeformation.CyclotomicCoefficientMap
end
end
section

theorem FramedDeformation.ZTwSt.regularElementsBasisExist_of_scal (hS : FramedDeformation.T.Scal) : FramedDeformation.ZTwSt.RegularElementsBasisExist := FramedDeformation.ConjugateElementSelection.sel hS

theorem FramedDeformation.ZTwSt.cyclotomicCharacterModPower_holds : FramedDeformation.ZTwSt.CyclotomicCharacterModPower := FramedDeformation.CyclotomicCoefficientMap.cyclotomicCharacterModPower₂

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace FiniteQuotientRings
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem spanAlgebraMapPow_le_maximalIdeal₄ (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : ‖(ϖ : Ql l)‖ < 1) {N : ℕ} (hN : 0 < N) :
    spanAlgebraMapPow ϖ N (integersCompleteLocal E fd).R ≤ maximalIdeal (integersCompleteLocal E fd).R := by
  unfold spanAlgebraMapPow
  rw [Ideal.span_singleton_le_iff_mem, ← map_pow]
  exact (integersCompleteLocal E fd).lam (ϖ ^ N) (by simpa using pow_lt_one₀ (norm_nonneg _) hϖ hN.ne')

theorem fin_quot (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (h0 : (ϖ : Ql l) ≠ 0) (N : ℕ) :
    Finite ((integersCompleteLocal E fd).R ⧸ spanAlgebraMapPow ϖ N (integersCompleteLocal E fd).R) := by
  have hN : ((ϖ ^ N : OE E) : Ql l) ≠ 0 := by simpa using pow_ne_zero N h0
  obtain ⟨T, hT⟩ := LocalLiftingRing.net fd (norm_pos_iff.2 hN)
  choose t ht h using hT
  let S := integersCompleteLocal E fd
  refine Finite.of_surjective (fun c : T =>
    Ideal.Quotient.mk (spanAlgebraMapPow ϖ N S.R) (show S.R from c.1)) fun y => ?_
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨⟨t o, ht o⟩, Ideal.Quotient.eq.2 ?_⟩
  unfold spanAlgebraMapPow
  rw [Ideal.mem_span_singleton]
  have := LocalLiftingRing.dvd_of_norm hN (h o).le
  exact dvd_sub_comm.1 this

theorem rings : FramedDeformation.ZTwSt.Rings := by
  intro l _ E ϖ N fd hU h0 hN
  have hϖ1 : ‖(ϖ : Ql l)‖ < 1 := hU.1
  have hx : ϖ ≠ 0 := fun h => h0 (by simp [h])
  obtain ⟨-, hA⟩ := FramedDeformation.LinearPaths.truncatedAndPowerSeriesRings_holds l E ϖ ϖ N N fd hx hϖ1 hN
  obtain ⟨A, -, t, -, -, a₀, -, hD, -⟩ := hA dvd_rfl
  let S := integersCompleteLocal E fd
  let Λ := LocalLiftingRing.A.quotientCompleteLocal S (spanAlgebraMapPow ϖ N S.R) (spanAlgebraMapPow_le_maximalIdeal₄ fd hϖ1 hN)
  let f : S.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R :=
    { toRingHom := show S.R →+* A.R ⧸ spanAlgebraMapPow ϖ N A.R from
        (Ideal.Quotient.mk (spanAlgebraMapPow ϖ N A.R)).comp (algebraMap (OE E) A.R)
      commutes' := fun r => rfl }
  let j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R :=
    Ideal.Quotient.liftₐ (spanAlgebraMapPow ϖ N S.R) f fun a ha => by
      change Ideal.Quotient.mk _ (algebraMap (OE E) A.R a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      unfold spanAlgebraMapPow at ha ⊢
      rw [Ideal.mem_span_singleton] at ha ⊢
      obtain ⟨c, rfl⟩ := ha
      have e : algebraMap (OE E) A.R ϖ ^ N ∣ algebraMap (OE E) A.R (ϖ ^ N * (show OE E from c)) := by
        rw [map_mul, map_pow]; exact dvd_mul_right _ _
      exact e
  refine ⟨A, Λ, t, j, a₀, fin_quot fd h0 N, hD, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨o, rfl⟩
  · ext x
    rw [RingHom.mem_ker]
    show Ideal.Quotient.mk (spanAlgebraMapPow ϖ N S.R) x = 0 ↔ x ∈ spanAlgebraMapPow ϖ N S.R
    exact Ideal.Quotient.eq_zero_iff_mem
  · intro o s hs
    rw [AlgHom.commutes, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq] at hs
    unfold spanAlgebraMapPow at hs ⊢
    rw [Ideal.mem_span_singleton] at hs ⊢
    have := map_dvd a₀ hs
    rw [map_sub, map_pow, AlgHom.commutes, AlgHom.commutes] at this
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at this ⊢
    exact dvd_sub_comm.1 this

end FiniteQuotientRings
end FramedDeformation
end
end
section

theorem FramedDeformation.IwahoriSelfPatching.globalDataWithPrescribedPlace_holds (hF : PolarisedDeformation.K.Fl) : FramedDeformation.IwahoriSelfPatching.T.GlobalDataWithPrescribedPlace :=
  FramedDeformation.ZGlA.globalDataWithPrescribedPlace_of2 FramedDeformation.ZGlMc.iwahori_patching_auxiliary_holds FramedDeformation.ZGlJ.boxVanishingIdealLocus_holds hF

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace BlockInducedHomMap
open AdjointBasisExpansion AdjointActionConjugation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem isBlockInducedHom_map₂ {pol : Prop} {L : Fld} {H : Subgroup G} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {a : G → A} {r : G → BlockMatrix₃ m A} (h : IsBlockInducedHom pol L H a r) :
    IsBlockInducedHom pol L H (fun g => f (a g)) (fun g => (r g).map f) where
  hom := fun g hg k hk => by
    show (r (g * k)).map f = (r g).map f * (r k).map f
    rw [h.hom g hg k hk, Matrix.map_mul]
  one := by
    show (r 1).map f = 1
    rw [h.one, Matrix.map_one _ f.map_zero f.map_one]
  ev := fun g hg hL => by
    obtain ⟨h1, h2⟩ := h.ev g hg hL
    refine ⟨?_, ?_⟩
    · show (r g).toBlocks₁₂.map f = 0
      rw [h1, Matrix.map_zero _ f.map_zero]
    · show (r g).toBlocks₂₁.map f = 0
      rw [h2, Matrix.map_zero _ f.map_zero]
  od := fun g hg hL => by
    obtain ⟨h1, h2⟩ := h.od g hg hL
    refine ⟨?_, ?_⟩
    · show (r g).toBlocks₁₁.map f = 0
      rw [h1, Matrix.map_zero _ f.map_zero]
    · show (r g).toBlocks₂₂.map f = 0
      rw [h2, Matrix.map_zero _ f.map_zero]
  orth := fun hp g hg => by
    have hJ : (SplitSymmetricForm m A).map f = SplitSymmetricForm m B := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [SplitSymmetricForm, Matrix.one_apply, apply_ite f]
    show (r g).map f * SplitSymmetricForm m B * ((r g).map f)ᵀ = f (a g) • SplitSymmetricForm m B
    rw [← hJ, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h.orth hp g hg]
    ext i j
    simp

theorem kill (Λ : CompleteNoetherianLocalAlgebra E) {N₀ : ℕ} (hc : (l : Λ.R) ^ N₀ = 0) {x : OE E}
    (h : ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ N₀) : algebraMap (OE E) Λ.R x = 0 := by
  have hl : (((l : OE E) ^ N₀ : OE E) : Ql l) ≠ 0 := by simpa using pow_ne_zero N₀ LocalLiftingRing.l_ne
  obtain ⟨c, rfl⟩ := LocalLiftingRing.dvd_of_norm hl (by simpa using h)
  rw [map_mul, map_pow, map_natCast, hc, zero_mul]

theorem map_one_of (Λ : CompleteNoetherianLocalAlgebra E) {N₀ : ℕ} (hc : (l : Λ.R) ^ N₀ = 0) {M : BlockMatrix₃ m (OE E)}
    (h : ∀ i j, ‖(((M - 1) i j : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ N₀) :
    M.map (algebraMap (OE E) Λ.R) = 1 := by
  ext i j
  have k := kill Λ hc (h i j)
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at k
  rw [Matrix.map_apply, k, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem liftM : FramedDeformation.ZTwSt.LiftM := by
  intro l _ E m D Λ N₀ hOk _ hc
  obtain ⟨N, hN, hcont⟩ := hOk.lift.cont _ (pow_pos (norm_pos_iff.2 (LocalLiftingRing.l_ne (l := l))) N₀)
  have h1 : ∀ g ∈ Gal D.F, g ∈ Gal N → (D.R' g).map (algebraMap (OE E) Λ.R) = 1 :=
    fun g hg hgN => map_one_of Λ hc (hcont g hg hgN)
  refine ⟨⟨isBlockInducedHom_map₂ (algebraMap (OE E) Λ.R) hOk.lift.gh, fun K => ⟨N, hN, fun g hg hgN i j => ?_⟩,
    fun g hg i j => ?_⟩, ?_, N, hN, h1⟩
  · rw [h1 g hg hgN, sub_self, Matrix.zero_apply]; exact zero_mem _
  · rw [Matrix.map_apply, sub_self]; exact zero_mem _
  · intro P hP hO hQ g hg
    show (D.R' g).map _ = 1
    rw [hOk.unr P hP hO hQ g hg, Matrix.map_one _ (map_zero _) (map_one _)]

theorem gsetZ : FramedDeformation.ZTwSt.AdjointModuleIsGSet := by
  intro l _ E m D Λ N₀ ε hOk _ _ hfin hc hLft hUnr hN hcyc
  obtain ⟨N, hNf, h1⟩ := hN
  have hine : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → ∀ g ∈ Ine P ⊓ Gal D.F,
      (D.R' g).map (algebraMap (OE E) Λ.R) = 1 :=
    fun P hP hO g hg => hUnr P hP hO (fun i => i.elim0) g hg
  exact { prime := Fact.out
          tr := hOk.cm.tr
          fin := hfin
          loc := inferInstance
          char := hc
          hom := fun g hg h hh => adjointMatrix_mul hLft.gh hg hh
          one := adjointMatrix_of_eq_one hLft.gh.one (by rw [inv_one]; exact hLft.gh.one)
          sm := ⟨N, hNf, fun g hg hgN => adjointMatrix_of_eq_one (h1 g hg hgN) (h1 g⁻¹ (inv_mem hg) (inv_mem hgN))⟩
          cyc := hcyc
          reps := hOk.reps
          ne := hOk.ne
          ell := hOk.ell
          unr := fun P hP hO g hg => adjointMatrix_of_eq_one (hine P hP hO g hg) (hine P hP hO g⁻¹ (inv_mem hg))
          conj := hOk.conj }

end BlockInducedHomMap
end FramedDeformation
end
end
section

theorem FramedDeformation.ZTwSt.rings_holds : FramedDeformation.ZTwSt.Rings := FramedDeformation.FiniteQuotientRings.rings
theorem FramedDeformation.ZTwSt.liftM_holds : FramedDeformation.ZTwSt.LiftM := FramedDeformation.BlockInducedHomMap.liftM
theorem FramedDeformation.ZTwSt.adjointModuleIsGSet_holds : FramedDeformation.ZTwSt.AdjointModuleIsGSet := FramedDeformation.BlockInducedHomMap.gsetZ

end
section

namespace FramedDeformation
namespace IwahoriSelfPatching

theorem of_rest (hSel : ZTwSt.RegularElementsBasisExist) (hR : ZTwSt.Rings) (hC : ZTwSt.CyclotomicCharacterModPower) (hL : ZTwSt.LiftM)
    (hG : ZTwSt.AdjointModuleIsGSet) : T.TaylorWilesDataExist :=
  ZTwAs.taylorWilesDataExist_of_parts hSel hR hC hL ZTwP.kernelFieldExists_holds hG ZTwP.spanD_holds ZTwP.congruentDiscriminantNormEq_holds

theorem taylorWilesDataExist_holds : T.TaylorWilesDataExist :=
  of_rest (ZTwSt.regularElementsBasisExist_of_scal FramedDeformation.scal_holds) ZTwSt.rings_holds ZTwSt.cyclotomicCharacterModPower_holds ZTwSt.liftM_holds
    ZTwSt.adjointModuleIsGSet_holds

end IwahoriSelfPatching
end FramedDeformation

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.TraceNearness
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem tr_near (R : G → BlockMatrix₃ m (OE E)) (h g : G) (hm : R (h * g) = R h * R g) {ε : ℝ} (hε : 0 ≤ ε)
    (hR : ∀ i j, ‖(((R h - 1) i j : OE E) : Ql l)‖ ≤ ε) :
    ‖(((R (h * g)).toBlocks₁₁.trace : OE E) : Ql l) - (((R g).toBlocks₁₁.trace : OE E) : Ql l)‖ ≤ ε := by
  have hd : (R (h * g)).toBlocks₁₁.trace - (R g).toBlocks₁₁.trace =
      ∑ i, ∑ k, (R h - 1) (Sum.inl i) k * R g k (Sum.inl i) := by
    rw [hm, Matrix.trace, Matrix.trace, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : R h * R g - R g = (R h - 1) * R g := by rw [Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.diag, Matrix.toBlocks₁₁, Matrix.of_apply]
    rw [← Matrix.sub_apply, e, Matrix.mul_apply]
  have hc : (((R (h * g)).toBlocks₁₁.trace : OE E) : Ql l) - (((R g).toBlocks₁₁.trace : OE E) : Ql l) =
      ((((R (h * g)).toBlocks₁₁.trace - (R g).toBlocks₁₁.trace : OE E)) : Ql l) := by push_cast; ring
  rw [hc, hd]
  push_cast
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun i _ => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun k _ => ?_
  rw [norm_mul]
  calc ‖(((R h - 1) (Sum.inl i) k : OE E) : Ql l)‖ * ‖((R g k (Sum.inl i) : OE E) : Ql l)‖ ≤ ε * 1 :=
        mul_le_mul (hR _ _) (LocalLiftingRing.nle _) (norm_nonneg _) hε
    _ = ε := mul_one ε

end FramedDeformation.TraceNearness
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.ZRwSt

theorem fam_holds : FramedDeformation.ZRwSt.T.Fam := by
  intro l _ E m D C q Q I I₀ inj φ₀ H U b B g z₀ hfd hOk hφ hU hb hlim
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hOk.cm.le
  obtain ⟨ι, _, gs, hcard, hli⟩ := TraceGramBasis.basis_of (S := Gal D.L)
    (fun g => (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l)) hOk.irr
  let e : Fin (m * m) ≃ ι := Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
  let gs' : Fin (m * m) → G := fun a => (gs (e a) : G)
  choose Nt hNt hNtc using fun n => (H n).tcont (b n)
  choose Nc hNc hNcc using fun n : ℕ => hOk.lift.cont (1 / ((n : ℝ) + 1)) (by positivity)
  have hLfd : FiniteDimensional ℚ D.L := hOk.cm.fd
  let N : ℕ → Fld := fun n => Nt n ⊔ Nc n ⊔ D.L
  have hNfd : ∀ n, FiniteDimensional ℚ (N n) := fun n => by
    have := hNt n; have := hNc n; exact inferInstance
  have hNL : ∀ n, Gal (N n) ≤ Gal D.L := fun n => Gal_anti le_sup_right
  have hNt' : ∀ n, Gal (N n) ≤ Gal (Nt n) := fun n => Gal_anti (le_sup_left.trans le_sup_left)
  have hNc' : ∀ n, Gal (N n) ≤ Gal (Nc n) := fun n => Gal_anti (le_sup_right.trans le_sup_left)
  have hgs : ∀ a c, gs' a * gs' c ∈ Gal D.L := fun a c => mul_mem (gs (e a)).2 (gs (e c)).2
  choose fam hfam using fun (a c : Fin (m * m)) (n : ℕ) => (H n).dense (gs' a * gs' c) (hgs a c) (N n) (hNfd n)
  have key : ∀ a c, ((z₀ (g (Sum.inl (Sum.inl (fam a c)))) : OE E) : Ql l) =
      (((D.R' (gs' a * gs' c)).toBlocks₁₁.trace : OE E) : Ql l) := by
    intro a c
    have ht : Tendsto (fun n => (((D.R' (φ₀ (inj n (fam a c n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l)) atTop
        (nhds (((D.R' (gs' a * gs' c)).toBlocks₁₁.trace : OE E) : Ql l)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      have hh : (φ₀ (inj n (fam a c n)))⁻¹ * (gs' a * gs' c)⁻¹ ∈ Gal (N n) := hfam a c n
      have hx : (φ₀ (inj n (fam a c n)))⁻¹ =
          ((φ₀ (inj n (fam a c n)))⁻¹ * (gs' a * gs' c)⁻¹) * (gs' a * gs' c) := by group
      rw [hx]
      refine TraceNearness.tr_near D.R' _ _ ?_ (by positivity) fun i j => ?_
      · exact hOk.lift.gh.hom _ (hLF (hNL n hh)) _ (hLF (hgs a c))
      · exact hNcc n _ (hLF (hNL n hh)) (hNc' n hh) i j
    exact tendsto_nhds_unique (hlim (fam a c)) (ht.mono_left hU)
  refine ⟨gs', fam, N, fun a => (gs (e a)).2, hNfd, hNL, ?_, ?_, ?_⟩
  · intro n g' hg h hh v
    exact hNtc n g' hg h (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hh).1, hNt' n (Subgroup.mem_inf.1 hh).2⟩) v
  · intro n a c
    exact hfam a c n
  · intro h0
    apply BaseGramDeterminantNonvanishing.seed_ne hOk gs hcard hli
    have h1 := RingHom.map_det (OE E).subtype (Matrix.of fun a c => z₀ (g (Sum.inl (Sum.inl (fam a c)))))
    rw [h0, map_zero] at h1
    have h2 : ((Matrix.of fun a c => z₀ (g (Sum.inl (Sum.inl (fam a c))))).map (OE E).subtype) =
        (Matrix.of fun i j => (((D.R' ((gs i : G) * gs j)).toBlocks₁₁.trace : OE E) : Ql l)).submatrix e e := by
      ext a c
      exact key a c
    rw [RingHom.mapMatrix_apply, h2, Matrix.det_submatrix_equiv_self] at h1
    exact h1.symm

end FramedDeformation.ZRwSt

end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open FramedDeformation.EndomorphismDenseSet FramedDeformation.HeckeGeneratorFamilies FramedDeformation.GramOperatorAnnihilation FramedDeformation.ZRwC

noncomputable section
namespace FramedDeformation.ZRwMain
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem cg_symm {M : Type} [AddCommGroup M] [Module (OE E) M] {b : ℕ} {A A' : Module.End (OE E) M}
    (h : OperatorCongruent b A A') : OperatorCongruent b A' A := fun v => by
  obtain ⟨v', e⟩ := h v
  refine ⟨-v', ?_⟩
  rw [smul_neg, ← e, LinearMap.sub_apply, LinearMap.sub_apply, neg_sub]

theorem mem_congruenceIdeal_of_congr_zero {q m : ℕ} {J : Type} {M : Type} [AddCommGroup M] [Module (OE E) M]
    (act : NormFunctor.TTa E q m J →ₐ[OE E] Module.End (OE E) M) {b : ℕ} {f : NormFunctor.TTa E q m J}
    (h : OperatorCongruent b (act f) 0) : f ∈ JdU act b := by
  intro v
  exact FramedDeformation.ZRwA.cg_zero h v

end FramedDeformation.ZRwMain

theorem FramedDeformation.ZRwMain.opRel_of_fam (hF : FramedDeformation.ZRwSt.T.Fam) (hG : T.GramOp) (hK : T.EndEqZeroOfVanishOnConstituents) : T.OpRel := by
  intro l _ m K _ U₀ q₀ e φ E D C q Q I I₀ inj φ₀ H act U b B g z₀ hE hOk polarization_condition hL hExt hφ₀ hU hb hlim
  obtain ⟨gs, fam, N, hgs, hNfd, hNL, htc, hfam, hdet⟩ :=
    hF l E m D C q Q I I₀ inj φ₀ H U b B g z₀ hE hOk hφ₀ hU hb hlim
  subst hL
  obtain ⟨Pd, hPd⟩ : ∃ Pd : MvPolynomial ((∀ n, I n) ⊕ Fin (m + 1)) (OE E), Pd =
    (Matrix.of fun a c => (X (Sum.inl (fam a c)) : MvPolynomial ((∀ n, I n) ⊕ Fin (m + 1)) (OE E))).det :=
    ⟨_, rfl⟩
  have hGr := fun n => hG l E m D q (Q n) C (I n) (φ₀ ∘ inj n) (H n) (Fin (m * m)) gs hgs
  choose dT hdT1 hdT2 using hGr
  have hcg : ∀ n, OperatorCongruent (b n) (act n (aeval (levelVariables (E := E) (q := q) (m := m) n) Pd)) (dT n) := by
    intro n
    have hp : ∀ a c, OperatorCongruent (b n) (act n (X (Sum.inl (Sum.inl (fam a c n))))) ((H n).t (gs a * gs c)) := by
      intro a c
      have hy : ((φ₀ ∘ inj n) (fam a c n))⁻¹ =
          (φ₀ (inj n (fam a c n)))⁻¹ * (gs a * gs c)⁻¹ * (gs a * gs c) := by
        rw [inv_mul_cancel_right]; rfl
      rw [act_X (H n) (act n) (hExt n).ext, hy,
        FramedDeformation.ZRwB.t_conj hK (H n) (hNL n (hfam n a c)) (mul_mem (hgs a) (hgs c))]
      intro v
      rw [LinearMap.sub_apply]
      exact htc n _ (mul_mem (hgs a) (hgs c)) _ (Subgroup.mem_inf.2 ⟨hNL n (hfam n a c), hfam n a c⟩) v
    have h2 := hdT2 n _ (act n) (b n) (fun a c => X (Sum.inl (Sum.inl (fam a c n)))) hp
    convert h2 using 2
    rw [hPd, AlgHom.map_det]
    congr 1
    ext a c
    simp [levelVariables]
  refine ⟨N, hNfd, Pd, ?_, ?_, ?_⟩
  · have hev : aeval (vB g) Pd = (Matrix.of fun a c => g (Sum.inl (Sum.inl (fam a c)))).det := by
      rw [hPd, AlgHom.map_det]
      congr 1
      ext a c
      simp [vB]
    rw [hev, AlgHom.map_det]
    convert hdet using 2
    ext a c
    simp
  · intro P hP s hs γ hγ n
    have hD : ∀ n, γ n ∈ InverseElementsAtLevel inj φ₀ n := fun n => (hγ n).1
    have hγL : γ n ∈ Gal D.L := by
      rw [← inv_apply_chosenIndex_eq inj φ₀ γ hD n]
      exact inv_mem (hφ₀ _)
    have e1 : aeval (levelVariables (E := E) (q := q) (m := m) n) ((Pd * prU (E := E) (I := I) (m := m) *
        (pX (E := E) (m := m) inj φ₀ γ - (m : MvPolynomial ((∀ n, I n) ⊕ Fin (m + 1)) (OE E)))) ^ (e + 1)) =
        ((∏ k : Fin (m + 1), FramedDeformation.IwahoriSelfPatching.uV (E := E) (I := I n) (q := q) (m := m) (k : ℕ)) *
          (X (Sum.inl (Sum.inl (ich hD n))) - (m : NormFunctor.TTa E q m (I n ⊕ Fin (m + 1))))) ^ (e + 1) *
          aeval (levelVariables (E := E) (q := q) (m := m) n) Pd ^ (e + 1) := by
      rw [mul_assoc, mul_comm Pd, mul_pow, map_mul, map_pow, map_pow, map_mul, map_sub, aeval_vX_prU,
        aeval_vX_pX inj φ₀ γ hD n, map_natCast]
    rw [e1]
    apply FramedDeformation.ZRwMain.mem_congruenceIdeal_of_congr_zero
    have hts : OperatorCongruent (b n) ((H n).t (γ n)) ((H n).t s) := by
      refine FramedDeformation.ZRwMain.cg_symm fun v => ?_
      rw [LinearMap.sub_apply]
      have := htc n (γ n) hγL ((γ n)⁻¹ * s) (Subgroup.mem_inf.2 ⟨hNL n (hγ n).2, (hγ n).2⟩) v
      rwa [mul_inv_cancel_left] at this
    have hY : OperatorCongruent (b n) (act n (((∏ k : Fin (m + 1), FramedDeformation.IwahoriSelfPatching.uV (E := E) (I := I n) (q := q) (m := m) (k : ℕ)) *
          (X (Sum.inl (Sum.inl (ich hD n))) - (m : NormFunctor.TTa E q m (I n ⊕ Fin (m + 1))))) ^ (e + 1)))
        ((act n (∏ k : Fin (m + 1), FramedDeformation.IwahoriSelfPatching.uV (E := E) (I := I n) (q := q) (m := m) (k : ℕ)) *
          ((H n).t s - (m : Module.End (OE E) (H n).M))) ^ (e + 1)) := by
      rw [map_pow, map_mul, map_sub, map_natCast, act_X (H n) (act n) (hExt n).ext]
      refine FramedDeformation.ZRwA.cg_pow (FramedDeformation.ZRwA.cg_mul (FramedDeformation.ZRwA.cg_refl _) (FramedDeformation.ZRwA.cg_sub ?_ _)) _
      have hc : (φ₀ ∘ inj n) (ich hD n) = φ₀ (inj n (ich hD n)) := rfl
      rw [hc, inv_apply_chosenIndex_eq inj φ₀ γ hD n]
      exact hts
    have h0 := FramedDeformation.ZRwB.kill hK (H n) gs hgs (dT n) (fun x w hw => by rw [hdT1 n x w hw]; congr 2) _ e
      (fun x hi w hw => (hExt n).uni x hi P hP s hs w hw)
    rw [map_mul, map_pow (act n) (aeval _ Pd), ← h0]
    exact FramedDeformation.ZRwA.cg_mul hY (FramedDeformation.ZRwA.cg_pow (hcg n) _)
  · intro γ hγ j hj n
    have hD : ∀ k, ∀ n, γ k n ∈ InverseElementsAtLevel inj φ₀ n := fun k n => (hγ k n).1
    have hγL : ∀ k, γ k n ∈ Gal D.L := fun k => by
      rw [← inv_apply_chosenIndex_eq inj φ₀ (γ k) (hD k) n]
      exact inv_mem (hφ₀ _)
    have hp : ∀ k, aeval (levelVariables (E := E) (q := q) (m := m) n) (pX (E := E) (m := m) inj φ₀ (γ k)) =
        X (Sum.inl (Sum.inl (ich (hD k) n))) := fun k => aeval_vX_pX inj φ₀ (γ k) (hD k) n
    have e1 : aeval (levelVariables (E := E) (q := q) (m := m) n) ((Pd * prU (E := E) (I := I) (m := m) *
        rES (E := E) inj φ₀ q₀ γ j) ^ (e + 1)) =
        ((∏ k : Fin (m + 1), FramedDeformation.IwahoriSelfPatching.uV (E := E) (I := I n) (q := q) (m := m) (k : ℕ)) *
          (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (FramedDeformation.IwahoriSelfPatching.uV (E := E) (I := I n) (q := q) (m := m)) ^ j).sum
            fun k c => c * X (Sum.inl (Sum.inl (ich (hD k) n)))) ^ (e + 1) *
          aeval (levelVariables (E := E) (q := q) (m := m) n) Pd ^ (e + 1) := by
      rw [mul_assoc, mul_comm Pd, mul_pow, map_mul, map_pow, map_pow, map_mul, aeval_vX_prU, aeval_vX_rES]
      simp only [hp]
    rw [e1]
    apply FramedDeformation.ZRwMain.mem_congruenceIdeal_of_congr_zero
    have hY : OperatorCongruent (b n) (act n (((∏ k : Fin (m + 1), FramedDeformation.IwahoriSelfPatching.uV (E := E) (I := I n) (q := q) (m := m) (k : ℕ)) *
          (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (FramedDeformation.IwahoriSelfPatching.uV (E := E) (I := I n) (q := q) (m := m)) ^ j).sum
            fun k c => c * X (Sum.inl (Sum.inl (ich (hD k) n)))) ^ (e + 1)))
        ((act n (∏ k : Fin (m + 1), FramedDeformation.IwahoriSelfPatching.uV (E := E) (I := I n) (q := q) (m := m) (k : ℕ)) *
          (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (FramedDeformation.IwahoriSelfPatching.uV (E := E) (I := I n) (q := q) (m := m)) ^ j).sum
            fun k c => act n c * (H n).t (φ⁻¹ ^ k)) ^ (e + 1)) := by
      rw [map_pow, map_mul, act_sum]
      refine FramedDeformation.ZRwA.cg_pow (FramedDeformation.ZRwA.cg_mul (FramedDeformation.ZRwA.cg_refl _) ?_) _
      rw [Polynomial.sum_def, Polynomial.sum_def]
      refine FramedDeformation.ZRwA.cg_sum _ _ _ fun k _ => FramedDeformation.ZRwA.cg_mul (FramedDeformation.ZRwA.cg_refl _) ?_
      rw [act_X (H n) (act n) (hExt n).ext, Function.comp_apply, inv_apply_chosenIndex_eq inj φ₀ (γ k) (hD k) n]
      refine FramedDeformation.ZRwMain.cg_symm fun v => ?_
      rw [LinearMap.sub_apply]
      have := htc n (γ k n) (hγL k) ((γ k n)⁻¹ * φ⁻¹ ^ k)
        (Subgroup.mem_inf.2 ⟨hNL n (hγ k n).2, (hγ k n).2⟩) v
      rwa [mul_inv_cancel_left] at this
    have h0 := FramedDeformation.ZRwB.kill hK (H n) gs hgs (dT n) (fun x w hw => by rw [hdT1 n x w hw]; congr 2) _ e
      (fun x hi w hw => (hExt n).es x hi j hj w hw)
    rw [map_mul, map_pow (act n) (aeval _ Pd), ← h0]
    exact FramedDeformation.ZRwA.cg_mul hY (FramedDeformation.ZRwA.cg_pow (hcg n) _)

theorem FramedDeformation.GramOperatorAnnihilation.opRel_of (hG : T.GramOp) (hK : T.EndEqZeroOfVanishOnConstituents) : T.OpRel :=
  FramedDeformation.ZRwMain.opRel_of_fam FramedDeformation.ZRwSt.fam_holds hG hK

end
end
section

namespace FramedDeformation.IwahoriSelfPatching
theorem iwahoriGeneratorRelations_holds : HeckeGeneratorFamilies.IwahoriGeneratorRelations := HeckeGeneratorFamilies.iwahoriGeneratorRelations_of_opRel (GramOperatorAnnihilation.opRel_of GramOperatorAnnihilation.gramOp_holds GramOperatorAnnihilation.endEqZeroOfVanishOnConstituents_holds)
end FramedDeformation.IwahoriSelfPatching
end
