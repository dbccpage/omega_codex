import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.IwahoriToParahoric
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.KernelConvolution
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsFromInvertibility
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Refinements.InducedFunctionInclusion
import Gln.Reciprocity.RegularWeight.Families.Patching.OccurrenceComparison
import Gln.Reciprocity.RegularWeight.Families.Patching.IndicatorOperators
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
section

namespace SemistableCompatibility
namespace BlockHeckeChain
open EichlerShimuraIwahori EichlerShimuraIwahori.NestedThetaCommutatorIdentity EichlerShimuraIwahori.ThetaDiscriminantDivisibility

variable {R : Type} [Ring R] {θ T E : ℕ → R} (q : ℕ) (s : ℕ → ℕ)

def yBlk (θ : ℕ → R) : ℕ → R
  | 0 => 1
  | k + 1 => yBlk θ k * pNeg q (fun i => θ (s k + i)) (k - s k) (k - s k)

theorem yBlk_comm (hθ : ∀ a b, Commute (θ a) (θ b)) (n : ℕ) (j : ℕ) : Commute (yBlk q s θ n) (θ j) := by
  induction n with
  | zero => exact Commute.one_left _
  | succ n ih => exact ih.mul_left (pNeg_comm q _ (θ j) fun i => hθ j _).symm

variable {m : ℕ}

theorem goodT_shift_of_goodT_add {a i : ℕ} (h : GoodT θ T (a + i)) : GoodT (fun i => θ (a + i)) (fun i => T (a + i)) i :=
  ⟨fun j hj hj' => h.1 (a + j) (by omega) (by omega), h.2.1, h.2.2⟩

theorem E_comm (hs : ∀ k, s k ≤ k) (hG : ∀ i, i + 1 < m → GoodT θ T i) (hE1 : E 1 = 1)
    (hErec : ∀ k, 1 ≤ k → k < m → E (k + 1) = cosetOperatorSum (fun i => T (s k + i)) (k - s k) * E k) (k : ℕ) (hk : 1 ≤ k)
    (hkm : k ≤ m) (j : ℕ) (hj : k ≤ j) : Commute (E k) (θ j) := by
  induction k, hk using Nat.le_induction generalizing j with
  | base => rw [hE1]; exact Commute.one_left _
  | succ k hk ih =>
    rw [hErec k hk (by omega)]
    have := hs k
    exact (commute_cosetOperatorSum _ (θ j) fun i hi => (hG (s k + i) (by omega)).1 j (by omega) (by omega)).mul_left
      (ih (by omega) j (by omega))

theorem psiN_mul_mul_mem_jSet {k a d : ℕ} (hEk : Commute (E k) (θ (a + d))) (n : ℕ) (X : R) (hX : X * E k ∈ jSet θ E (k + 1)) :
    psiN (fun i => θ (a + i)) d n X * E k ∈ jSet θ E (k + 1) := by
  induction n generalizing X with
  | zero => exact hX
  | succ n ih =>
    apply ih
    show (θ (a + n) * X - X * θ (a + d)) * E k ∈ _
    rw [sub_mul, mul_assoc (θ (a + n)), mul_assoc X, ← hEk.eq, ← mul_assoc X]
    exact sub_mem (jSet_mulL (Submonoid.subset_closure ⟨a + n, rfl⟩) hX) (jSet_mulR hX _)

theorem chain (hs : ∀ k, s k ≤ k) (hθ : ∀ a b, Commute (θ a) (θ b)) (hG : ∀ i, i + 1 < m → GoodT θ T i)
    (hB : ∀ i, i + 1 < m → θ i * T i = T i * θ (i + 1) + (q • θ i - θ i)) (hE1 : E 1 = 1)
    (hErec : ∀ k, 1 ≤ k → k < m → E (k + 1) = cosetOperatorSum (fun i => T (s k + i)) (k - s k) * E k)
    (hEinv : ∀ k i, k < m → s k ≤ i → i + 1 < k → T i * E k = q • E k) (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    yBlk q s θ k ∈ jSet θ E k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show yBlk q s θ 1 = 1 * E 1 * 1 by simp [yBlk, pNeg, hE1]]
    exact gen_mem (one_mem _) _
  | succ k hk ih =>
    have ih := ih (by omega)
    have hsk := hs k
    set P := pNeg q (fun i => θ (s k + i)) (k - s k) (k - s k) with hP
    have hc : Commute (yBlk q s θ k) P := pNeg_comm q _ _ fun j => yBlk_comm q s hθ k _
    rw [show yBlk q s θ (k + 1) = P * yBlk q s θ k from hc.eq]
    have hF : cosetOperatorSum (fun i => T (s k + i)) (k - s k) * E k ∈ jSet θ E (k + 1) := by
      rw [← hErec k hk (by omega), show E (k + 1) = 1 * E (k + 1) * 1 by simp]
      exact gen_mem (one_mem _) _
    have key : P * E k ∈ jSet θ E (k + 1) := by
      rcases Nat.eq_zero_or_pos (k - s k) with h0 | h0
      · rw [hP]; rw [h0] at hF ⊢; exact hF
      · rw [hP, pNeg_eq, mul_assoc, ← keyId q (T := fun i => T (s k + i)) (fun a b => hθ _ _)
          (fun i hi => goodT_shift_of_goodT_add (hG _ (by omega))) (fun i hi => hB (s k + i) (by omega)) (E k)
          (fun i hi => hEinv k (s k + i) (by omega) (by omega) (by omega)) h0]
        exact negPow_mem _ (psiN_mul_mul_mem_jSet (E_comm s hs hG hE1 hErec k hk (by omega) _ (by omega)) _ _ hF)
    suffices h : ∀ z ∈ jSet θ E k, P * z ∈ jSet θ E (k + 1) from h _ ih
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨c, hcm, b, rfl⟩ := hx
      have hcP : Commute c P := pNeg_comm q _ c fun j => commute_of_mem_closure_range hθ hcm _
      rw [← mul_assoc, ← mul_assoc, ← hcP.eq, mul_assoc c]
      exact jSet_mulR (jSet_mulL hcm key) b
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | neg x _ hx => rw [mul_neg]; exact neg_mem hx

theorem dvdDelta (hs : ∀ k, s k ≤ k) (hθ : ∀ a b, Commute (θ a) (θ b)) (m : ℕ) (S : Finset (Fin m × Fin m))
    (hS : ∀ a b : Fin m, s a ≤ b → (b : ℕ) < a → (a, b) ∈ S) :
    ∃ w : R, (S.toList.map fun p => θ p.1 - q • θ p.2).prod = yBlk q s θ m * w := by
  classical
  set C := Subring.closure (Set.range θ) with hC
  let _ : CommRing C := Subring.closureCommRingOfComm (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -; exact (hθ a b).eq)
  let θC : ℕ → C := fun j => ⟨θ j, Subring.subset_closure ⟨j, rfl⟩⟩
  let fC : ℕ × ℕ → C := fun p => θC p.1 - q • θC p.2
  have hpN : ∀ a d n, pNeg q (fun i => θC (a + i)) d n = ∏ i ∈ Finset.range n, fC (a + d, a + i) := by
    intro a d n
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.prod_range_succ, ← ih]; rfl
  have hyP : ∀ n, yBlk q s θC n = ∏ k ∈ Finset.range n, ∏ i ∈ Finset.Ico (s k) k, fC (k, i) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have := hs n
      rw [Finset.prod_range_succ, ← ih, Finset.prod_Ico_eq_prod_range, yBlk, hpN,
        show s n + (n - s n) = n by omega]
  have hy2 : yBlk q s θC m =
      ∏ p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p => s p.1 ≤ p.2 ∧ p.2 < p.1), fC p := by
    rw [hyP]
    refine (Finset.prod_finset_product _ _ (fun k => Finset.Ico (s k) k) fun p => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    omega
  have hcN : ∀ a k n, C.subtype (pNeg q (fun i => θC (a + i)) k n) = pNeg q (fun i => θ (a + i)) k n := by
    intro a k n
    induction n with
    | zero => exact map_one _
    | succ n ih => rw [pNeg, pNeg, map_mul, ih, map_sub, map_nsmul]; rfl
  have hcy : ∀ n, C.subtype (yBlk q s θC n) = yBlk q s θ n := by
    intro n
    induction n with
    | zero => exact map_one _
    | succ n ih => rw [yBlk, yBlk, map_mul, ih, hcN]
  let e : Fin m × Fin m ↪ ℕ × ℕ := ⟨fun p => ((p.1 : ℕ), (p.2 : ℕ)), fun p p' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)⟩
  have hss : (Finset.range m ×ˢ Finset.range m).filter (fun p : ℕ × ℕ => s p.1 ≤ p.2 ∧ p.2 < p.1) ⊆ S.map e := by
    rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    rw [Finset.mem_map]
    exact ⟨(⟨a, h.1.1⟩, ⟨b, h.1.2⟩), hS _ _ h.2.1 h.2.2, rfl⟩
  obtain ⟨w, hw⟩ := Finset.prod_dvd_prod_of_subset _ _ fC hss
  refine ⟨C.subtype w, ?_⟩
  have hL : (S.toList.map fun p => θ p.1 - q • θ p.2) = (S.toList.map fun p => fC (e p)).map C.subtype := by
    rw [List.map_map]
    congr 1
  rw [hL, ← map_list_prod, Finset.prod_map_toList, ← Finset.prod_map _ e fC, hw, map_mul, ← hy2, hcy]

end BlockHeckeChain
end SemistableCompatibility
end
section

noncomputable section
namespace SemistableCompatibility
namespace ParahoricTorusGenerationProof
open EichlerShimuraIwahori EichlerShimuraIwahori.IwahoriHeckeStatements SemistableCompatibility.ParahoricLifting

theorem parTh (h : IwahoriHeckeKernelRelations) (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (β : SymplecticTransfer.Blocks m) (A : Type) [CommRing A]
    (M : Type) [AddCommGroup M] [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M) (hq : IsUnit (L.q : A))
    (S : Finset (Fin m × Fin m)) (hS : ∀ a b : Fin m, a ≠ b → β.blk a = β.blk b → (a, b) ∈ S) (x : M) :
    ((S.toList.map fun p => thM L R p.1 - (L.q : A) • thM L R p.2).prod) x ∈
    Submodule.span A {y | ∃ c ∈ Submonoid.closure (Set.range (thM L R)), ∃ x',
      y = c (R.rho (ParahoricBlockIdempotents.parahoricIndicator L β A) x')} := by
  have hcl := (h K L m A).1
  have hΔ : (S.toList.map fun p => thM L R p.1 - (L.q : A) • thM L R p.2) =
      (S.toList.map fun p => thM L R p.1 - L.q • thM L R p.2) := by
    congr 1; funext p; rw [IwahoriHeckeIntertwiners.natCast_smul_end_eq_nsmul]
  rw [hΔ]
  obtain ⟨w, hw⟩ := BlockHeckeChain.dvdDelta L.q (ParahoricBlockIdempotents.stN β) (ParahoricBlockIdempotents.stN_le β) (SphericalSpanStability.thComm h R hq) m S
    fun a b h1 h2 => hS a b (fun e => by rw [e] at h2; exact lt_irrefl _ h2) (ParahoricBlockIdempotents.blk_eq β h1 h2.le).symm
  rw [hw]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h1K : R.rho (ParahoricBlockIdempotents.parahoricIndicator L β A) = 1 := by
      have e : ParahoricBlockIdempotents.parahoricIndicator L β A = doubleCosetIndicator₃ (iwahoriSubgroup L 0) 1 := by
        funext g
        have hg : g = 1 := Units.ext (Subsingleton.elim _ _)
        subst hg
        rw [KernelConvolutionRepresentatives.ind_mem ⟨1, one_mem _, 1, one_mem _, by simp⟩]
        exact if_pos (one_mem _)
      rw [e, R.one]
    refine Submodule.subset_span ⟨1, one_mem _, (BlockHeckeChain.yBlk L.q (ParahoricBlockIdempotents.stN β) (thM L R) 0 * w) x, ?_⟩
    rw [h1K]; rfl
  · have mem := BlockHeckeChain.chain L.q (ParahoricBlockIdempotents.stN β) (ParahoricBlockIdempotents.stN_le β) (SphericalSpanStability.thComm h R hq)
      (fun i hi => SphericalSpanStability.goodT_theta_heckeOperator h R hq i hi) (fun i hi => SphericalSpanStability.bernstein_relation_theta_mul h R hq i hi) (ParahoricBlockIdempotents.eOne β R)
      (fun k hk hkm => ParahoricBlockIdempotents.eRec β hcl R k hk hkm)
      (fun k i hkm hs hik => ParahoricBlockIdempotents.eInv β hcl R k i hkm hs hik) m hm le_rfl
    have mem2 := ThetaDiscriminantDivisibility.jSet_mulR mem w
    suffices hs : ∀ z ∈ ThetaDiscriminantDivisibility.jSet (thM L R) (ParahoricBlockIdempotents.parabolicParahoricOperator β R) m, z x ∈ Submodule.span A {y | ∃ c ∈
        Submonoid.closure (Set.range (thM L R)), ∃ x', y = c (R.rho (ParahoricBlockIdempotents.parahoricIndicator L β A) x')} from hs _ mem2
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨c, hc, b, rfl⟩ := hz
      refine Submodule.subset_span ⟨c, hc, b x, ?_⟩
      simp only [ParahoricBlockIdempotents.parabolicParahoricOperator, ParahoricBlockIdempotents.indP_top_mul_indQ]
      rfl
    | zero => exact zero_mem _
    | add a b _ _ ha hb => rw [LinearMap.add_apply]; exact add_mem ha hb
    | neg a _ ha => rw [LinearMap.neg_apply]; exact neg_mem ha

end ParahoricTorusGenerationProof

theorem ParahoricLifting.ihParT : SemistableCompatibility.ParahoricLifting.T.ParahoricTorusGeneration := by
  intro K _ L m β A _ M _ _ R hq _
  refine ⟨1, fun x => ?_⟩
  rw [pow_one]
  exact EichlerShimuraIwahori.HeckeMonomialSpan.span_le L R _ (ParahoricTorusGenerationProof.parTh EichlerShimuraIwahori.ihRelF K L m β A M R hq _
    (fun a b h1 h2 => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩) x)

end SemistableCompatibility

end

end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements SemistableCompatibility.ParahoricLifting

noncomputable section
namespace SemistableCompatibility
namespace IwahoriParahoricCosets

section par
variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} (β : SymplecticTransfer.Blocks m)

theorem iwahori_par {g : GL (Fin m) K} (hg : g ∈ iwahoriSubgroup L m) : g ∈ blockParahoric L β := by
  refine Subgroup.subset_closure ⟨hg.1, fun a b hab => hg.2.1 a b ?_⟩
  by_contra h
  exact absurd (β.mono (not_lt.mp h)) (not_le.mpr hab)

theorem mem_kmax_of_mem_blockParahoric {g : GL (Fin m) K} (hg : g ∈ blockParahoric L β) : g ∈ integralGL₂ L m :=
  (Subgroup.closure_le _).2 (fun _ hx => hx.1) hg

theorem par_fin : {q : GL (Fin m) K ⧸ iwahoriSubgroup L m | ∃ g ∈ blockParahoric L β, q = QuotientGroup.mk g}.Finite :=
  (ChangeOfWeight.InducedFunctionInclusion.finite_iwahori_cosets_of_kmax L m).subset fun _ ⟨g, hg, e⟩ => ⟨g, mem_kmax_of_mem_blockParahoric L β hg, e⟩

def parahoricIndicator₂ (A : Type) [CommRing A] : GL (Fin m) K → A := fun g => open Classical in if g ∈ blockParahoric L β then 1 else 0

end par

section
variable {𝒢 : Type} [Group 𝒢] {m : ℕ} {Pl : Type} {K : Pl → Type} [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (β : Pl → SymplecticTransfer.Blocks m)
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v))

def memPartialParahoric (D : Finset Pl) (g : 𝒢) : Prop := (∀ w, ω g w ∈ blockParahoric (L w) (β w)) ∧ ∀ w, w ∉ D → ω g w ∈ iwahoriSubgroup (L w) m

theorem memPartialParahoric_iwahori_mul_mul_iff {D : Finset Pl} {k₁ k₂ : 𝒢} (h₁ : ∀ w, ω k₁ w ∈ iwahoriSubgroup (L w) m) (h₂ : ∀ w, ω k₂ w ∈ iwahoriSubgroup (L w) m)
    (g : 𝒢) : memPartialParahoric L β ω D (k₁ * g * k₂) ↔ memPartialParahoric L β ω D g := by
  simp only [memPartialParahoric, map_mul, Pi.mul_apply]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun w => ?_, fun w hw => ?_⟩
    · have := (blockParahoric (L w) (β w)).mul_mem ((blockParahoric (L w) (β w)).mul_mem ((blockParahoric (L w) (β w)).inv_mem (iwahori_par _ _ (h₁ w))) (ha w))
        ((blockParahoric (L w) (β w)).inv_mem (iwahori_par _ _ (h₂ w)))
      simpa [mul_assoc] using this
    · have := (iwahoriSubgroup (L w) m).mul_mem ((iwahoriSubgroup (L w) m).mul_mem ((iwahoriSubgroup (L w) m).inv_mem (h₁ w)) (hb w hw))
        ((iwahoriSubgroup (L w) m).inv_mem (h₂ w))
      simpa [mul_assoc] using this
  · rintro ⟨ha, hb⟩
    exact ⟨fun w => (blockParahoric (L w) (β w)).mul_mem ((blockParahoric (L w) (β w)).mul_mem (iwahori_par _ _ (h₁ w)) (ha w)) (iwahori_par _ _ (h₂ w)),
      fun w hw => (iwahoriSubgroup (L w) m).mul_mem ((iwahoriSubgroup (L w) m).mul_mem (h₁ w) (hb w hw)) (h₂ w)⟩

theorem memPartialParahoric_insert_of_mul [DecidableEq Pl] {D : Finset Pl} {v : Pl} (x g : 𝒢) (hx : memPartialParahoric L β ω {v} x)
    (hy : memPartialParahoric L β ω D (x⁻¹ * g)) : memPartialParahoric L β ω (insert v D) g := by
  have e : g = x * (x⁻¹ * g) := by group
  rw [e]
  simp only [memPartialParahoric, map_mul, Pi.mul_apply] at hx hy ⊢
  refine ⟨fun w => (blockParahoric (L w) (β w)).mul_mem (hx.1 w) (hy.1 w), fun w hw => ?_⟩
  rw [Finset.mem_insert, not_or] at hw
  exact (iwahoriSubgroup (L w) m).mul_mem (hx.2 w (by simpa using hw.1)) (hy.2 w hw.2)

variable {Gp : Type} [Group Gp] (gI : 𝒢 ≃* Gp) (IwG : Subgroup Gp)

theorem cos_fin [Finite Pl] (hIw : ∀ x, gI x ∈ IwG ↔ ∀ v, ω x v ∈ iwahoriSubgroup (L v) m) (D : Finset Pl) :
    {x : Gp ⧸ IwG | memPartialParahoric L β ω D (gI.symm x.out)}.Finite := by
  let F : Gp ⧸ IwG → ∀ v, GL (Fin m) (K v) ⧸ iwahoriSubgroup (L v) m := fun x v => QuotientGroup.mk (ω (gI.symm x.out) v)
  have hF : Function.Injective F := by
    intro x y hxy
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    show (QuotientGroup.mk x.out : Gp ⧸ IwG) = QuotientGroup.mk y.out
    rw [QuotientGroup.eq]
    have : x.out⁻¹ * y.out = gI ((gI.symm x.out)⁻¹ * gI.symm y.out) := by simp
    rw [this, hIw]
    intro v
    have := congrFun hxy v
    simp only [F] at this
    rw [QuotientGroup.eq] at this
    simpa using this
  have hs := Set.Finite.pi (t := fun v => {q : GL (Fin m) (K v) ⧸ iwahoriSubgroup (L v) m | ∃ g ∈ blockParahoric (L v) (β v),
    q = QuotientGroup.mk g}) fun v => par_fin (L v) (β v)
  refine (hs.preimage hF.injOn).subset fun x hx => ?_
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
  exact fun v => ⟨_, hx.1 v, rfl⟩

end
end IwahoriParahoricCosets
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements SemistableCompatibility.ParahoricLifting ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction SemistableCompatibility.IwahoriParahoricCosets

noncomputable section
namespace SemistableCompatibility
namespace ParahoricComparisonStatements

def ParahoricFirstProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (A Γ 𝒢 Δ Tp Δ' Tp' Y : Type) [CommRing A] [IsLocalRing A] [Group Γ] [Group 𝒢]
  [Monoid Δ] [One Tp] [Monoid Δ'] [One Tp'] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (e' : P'.Δ ≃* Δ')
  (𝔇 : PatchedFunctor A Δ Tp U) (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) ε
  (𝔇' : PatchedFunctor A Δ' Tp' U) (φ' : ∀ n, MvPolynomial Tp' (R n) ≃+* 𝔇'.H n) ε'
  (m : ℕ) (Pl : Type) [Fintype Pl] [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (β : Pl → SymplecticTransfer.Blocks m)
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (tU : Pl → ℕ → Tp) (Mi : Submonoid 𝒢)
  (V : ProfiniteCoefficientModule A Δ) (V' : ProfiniteCoefficientModule A Δ') (ev : V.X ≃ₗ[A] V'.X) (ac : Mi →* Module.End A V.X) (nv : P.Δ → A) (j : ℕ)
  (gI : 𝒢 ≃* 𝔇.Gp) (cv : Pl → A) (civ : Pl → Ap A p),
  IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε → IsPatchedFunctor 𝒳 P' 𝒜 ℬ e' 𝔇' φ' ε' → P'.ι = P.ι → (p : A) ∈ IsLocalRing.maximalIdeal A →
  (∀ v, ∃ f, 0 < f ∧ (L v).q = p ^ f) →
  (∀ g, g ∈ P.K ↔ ∀ v, ω g v ∈ iwahoriSubgroup (L v) m) → (∀ g, g ∈ P'.K ↔ ∀ v, ω g v ∈ blockParahoric (L v) (β v)) →
  (∀ g, g ∈ P'.Δ ↔ g ∈ P'.K) → (∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) →
  (∀ v, ∀ k ≤ m, ω (P.t (tU v k)) = Pi.mulSingle v (uniformizerCocharacter (L v) m k)) →
  (∀ i x, ev x ∈ V'.F i ↔ x ∈ V.F i) → ∀ (hacF : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i),
  (∀ (δ' : P'.Δ) (g : Mi), (δ' : 𝒢) = g → ∀ x, V'.act (e' δ') (ev x) = ev (ac g x)) →
  (∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) = g → ∀ x, ac g x = nv δ • V.act (e δ) x) →
  (∀ δ δ' : P.Δ, 𝔇.cls (e δ) = 𝔇.cls (e δ') → nv δ = nv δ') → nv 1 = 1 →
  (∀ v (g : Mi), (g : 𝒢) = singlePlaceShiftElement m K L ω v → ∀ x, ac g x = cv v • x) →
  (∀ v, ∃ N : ℕ, cv v ∣ (p : A) ^ N) → (∀ v, algebraMap A (Ap A p) (cv v) * civ v = 1) →
  (∀ δ : P.Δ, 𝔇.emb (e δ) = gI δ) → (∀ x, gI x ∈ 𝔇.IwG ↔ x ∈ P.K) →
  (∀ n a b ψ h hf j (v : (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j) y x,
      (show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom b) from ((ε n b j).symm (𝔇.hk n a b ψ h hf j (ε n a j v))).1 y).1 x =
        ∑ᶠ c : 𝒢 ⧸ P.K, fm (𝒳.F n) (ψ (gI c.out)) ((show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a) from v.1 y).1 (x * c.out))) →
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  (∀ v, placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) (doubleCosetIndicator₃ (iwahoriSubgroup (L v) m) 1) = 1) ∧
  (∀ v f g, GoodK (iwahoriSubgroup (L v) m) f → GoodK (iwahoriSubgroup (L v) m) g →
    placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) (f + g) = placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) f + placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) g) ∧
  (∀ v (c : Ap A p) f, GoodK (iwahoriSubgroup (L v) m) f → ∀ x, placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) (c • f) x =
    apM p (𝔇.alg p) (alg_p_unit p 𝔇) c • placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) f x) ∧
  (∀ v f g, GoodK (iwahoriSubgroup (L v) m) f → GoodK (iwahoriSubgroup (L v) m) g →
    placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) (cosetKernelConvolution₂ (iwahoriSubgroup (L v) m) f g) = placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) f * placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) g) ∧
  (∀ v, ∀ k ≤ m, ∀ x, placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) (doubleCosetIndicator₃ (iwahoriSubgroup (L v) m) (uniformizerCocharacter (L v) m k)) x =
    (𝔇.alg p (nv (P.t (tU v k))) * 𝔇.utT p (tU v k)) • x) ∧
  (∀ v w, v ≠ w → ∀ f g, GoodK (iwahoriSubgroup (L v) m) f → GoodK (iwahoriSubgroup (L w) m) g →
    Commute (placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) f) (placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω w (civ w) g)) ∧
  ∀ (r : ∀ n, R n) v f, GoodK (iwahoriSubgroup (L v) m) f → ∀ x,
    placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) f ((algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) • x) =
      (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) • placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) f x

def ParahoricSecondProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (A Γ 𝒢 Δ Tp Δ' Tp' Y : Type) [CommRing A] [IsLocalRing A] [Group Γ] [Group 𝒢]
  [Monoid Δ] [One Tp] [Monoid Δ'] [One Tp'] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (e' : P'.Δ ≃* Δ')
  (𝔇 : PatchedFunctor A Δ Tp U) (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) ε
  (𝔇' : PatchedFunctor A Δ' Tp' U) (φ' : ∀ n, MvPolynomial Tp' (R n) ≃+* 𝔇'.H n) ε'
  (m : ℕ) (Pl : Type) [Fintype Pl] [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (β : Pl → SymplecticTransfer.Blocks m)
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (tU : Pl → ℕ → Tp) (Mi : Submonoid 𝒢)
  (V : ProfiniteCoefficientModule A Δ) (V' : ProfiniteCoefficientModule A Δ') (ev : V.X ≃ₗ[A] V'.X) (ac : Mi →* Module.End A V.X) (nv : P.Δ → A) (j : ℕ)
  (gI : 𝒢 ≃* 𝔇.Gp) (cv : Pl → A) (civ : Pl → Ap A p),
  IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε → IsPatchedFunctor 𝒳 P' 𝒜 ℬ e' 𝔇' φ' ε' → P'.ι = P.ι → (p : A) ∈ IsLocalRing.maximalIdeal A →
  (∀ v, ∃ f, 0 < f ∧ (L v).q = p ^ f) →
  (∀ g, g ∈ P.K ↔ ∀ v, ω g v ∈ iwahoriSubgroup (L v) m) → (∀ g, g ∈ P'.K ↔ ∀ v, ω g v ∈ blockParahoric (L v) (β v)) →
  (∀ g, g ∈ P'.Δ ↔ g ∈ P'.K) → (∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) →
  (∀ v, ∀ k ≤ m, ω (P.t (tU v k)) = Pi.mulSingle v (uniformizerCocharacter (L v) m k)) →
  (∀ i x, ev x ∈ V'.F i ↔ x ∈ V.F i) → ∀ (hacF : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i),
  (∀ (δ' : P'.Δ) (g : Mi), (δ' : 𝒢) = g → ∀ x, V'.act (e' δ') (ev x) = ev (ac g x)) →
  (∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) = g → ∀ x, ac g x = nv δ • V.act (e δ) x) →
  (∀ δ δ' : P.Δ, 𝔇.cls (e δ) = 𝔇.cls (e δ') → nv δ = nv δ') → nv 1 = 1 →
  (∀ v (g : Mi), (g : 𝒢) = singlePlaceShiftElement m K L ω v → ∀ x, ac g x = cv v • x) →
  (∀ v, ∃ N : ℕ, cv v ∣ (p : A) ^ N) → (∀ v, algebraMap A (Ap A p) (cv v) * civ v = 1) →
  (∀ δ : P.Δ, 𝔇.emb (e δ) = gI δ) → (∀ x, gI x ∈ 𝔇.IwG ↔ x ∈ P.K) →
  (∀ n a b ψ h hf j (v : (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j) y x,
      (show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom b) from ((ε n b j).symm (𝔇.hk n a b ψ h hf j (ε n a j v))).1 y).1 x =
        ∑ᶠ c : 𝒢 ⧸ P.K, fm (𝒳.F n) (ψ (gI c.out)) ((show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a) from v.1 y).1 (x * c.out))) →
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  ∀ r : ∀ n, R n, (fun n => φ' n (MvPolynomial.C (r n))) ∈ 𝔇'.PatchedCohomologyAnnihilator₂ V' → ∀ x,
    (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) •
      (((Finset.univ : Finset Pl).toList.map fun v => placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) (parahoricIndicator₂ (L v) (β v) (Ap A p))).prod x) = 0

def ParahoricCombinedProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (A Γ 𝒢 Δ Tp Δ' Tp' Y : Type) [CommRing A] [IsLocalRing A] [Group Γ] [Group 𝒢]
  [Monoid Δ] [One Tp] [Monoid Δ'] [One Tp'] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (e' : P'.Δ ≃* Δ')
  (𝔇 : PatchedFunctor A Δ Tp U) (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) ε
  (𝔇' : PatchedFunctor A Δ' Tp' U) (φ' : ∀ n, MvPolynomial Tp' (R n) ≃+* 𝔇'.H n) ε'
  (m : ℕ) (Pl : Type) [Fintype Pl] [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (β : Pl → SymplecticTransfer.Blocks m)
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (tU : Pl → ℕ → Tp) (Mi : Submonoid 𝒢)
  (V : ProfiniteCoefficientModule A Δ) (V' : ProfiniteCoefficientModule A Δ') (ev : V.X ≃ₗ[A] V'.X) (ac : Mi →* Module.End A V.X) (nv : P.Δ → A) (j : ℕ),
  IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε → IsPatchedFunctor 𝒳 P' 𝒜 ℬ e' 𝔇' φ' ε' → P'.ι = P.ι → (p : A) ∈ IsLocalRing.maximalIdeal A →
  (∀ v, ∃ f, 0 < f ∧ (L v).q = p ^ f) →
  (∀ g, g ∈ P.K ↔ ∀ v, ω g v ∈ iwahoriSubgroup (L v) m) → (∀ g, g ∈ P'.K ↔ ∀ v, ω g v ∈ blockParahoric (L v) (β v)) →
  (∀ g, g ∈ P'.Δ ↔ g ∈ P'.K) → (∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) →
  (∀ v, ∀ k ≤ m, ω (P.t (tU v k)) = Pi.mulSingle v (uniformizerCocharacter (L v) m k)) →
  (∀ i x, ev x ∈ V'.F i ↔ x ∈ V.F i) → (∀ g i, ∀ x ∈ V.F i, ac g x ∈ V.F i) →
  (∀ (δ' : P'.Δ) (g : Mi), (δ' : 𝒢) = g → ∀ x, V'.act (e' δ') (ev x) = ev (ac g x)) →
  (∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) = g → ∀ x, ac g x = nv δ • V.act (e δ) x) →
  (∀ δ δ' : P.Δ, 𝔇.cls (e δ) = 𝔇.cls (e δ') → nv δ = nv δ') → nv 1 = 1 →
  (∀ v (g : Mi), ω g = Pi.mulSingle v (uniformizerCocharacter (L v) m m) → ∃ (c : A) (N : ℕ), c ∣ (p : A) ^ N ∧ ∀ x, ac g x = c • x) →
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  ∃ Rv : ∀ v, HeckeRingModule (iwahoriSubgroup (L v) m) (Ap A p) (LocalizedLimitCohomology p 𝔇 V j),
  (∀ v, ∀ k ≤ m, ∀ x, iwahoriOperatorU₂ (L v) (Rv v) k x = (𝔇.alg p (nv (P.t (tU v k))) * 𝔇.utT p (tU v k)) • x) ∧
  (∀ v w, v ≠ w → ∀ f g, GoodK (iwahoriSubgroup (L v) m) f → GoodK (iwahoriSubgroup (L w) m) g →
    Commute ((Rv v).rho f) ((Rv w).rho g)) ∧
  (∀ (r : ∀ n, R n) v f, GoodK (iwahoriSubgroup (L v) m) f → ∀ x,
    (Rv v).rho f ((algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) • x) =
      (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) • (Rv v).rho f x) ∧
  ∀ r : ∀ n, R n, (fun n => φ' n (MvPolynomial.C (r n))) ∈ 𝔇'.PatchedCohomologyAnnihilator₂ V' → ∀ x,
    (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) •
      (((Finset.univ : Finset Pl).toList.map fun v => (Rv v).rho (parahoricIndicator₂ (L v) (β v) (Ap A p))).prod x) = 0

def ParahoricAnnihilation : Prop := ∀ (p : ℕ) [Fact p.Prime] (A T M : Type) [CommRing A] [IsLocalRing A] [CommRing T] [AddCommGroup M]
  [Module T M] (α : A →+* T) (hα : IsUnit (α p)) (m : ℕ) (Pl : Type) [Fintype Pl] [DecidableEq Pl]
  (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (β : Pl → SymplecticTransfer.Blocks m),
  letI : Module (Ap A p) M := Module.compHom M (apM p α hα)
  ∀ (Rv : ∀ v, HeckeRingModule (iwahoriSubgroup (L v) m) (Ap A p) M) (Uv : Pl → ℕ → T) (c : T) (z : T →+* Ql p),
  (p : A) ∈ IsLocalRing.maximalIdeal A → (∀ v, ∃ f, 0 < f ∧ (L v).q = p ^ f) →
  (∀ v, ∀ k ≤ m, ∀ x, iwahoriOperatorU₂ (L v) (Rv v) k x = Uv v k • x) →
  (∀ v w, v ≠ w → ∀ f g, GoodK (iwahoriSubgroup (L v) m) f → GoodK (iwahoriSubgroup (L w) m) g →
    Commute ((Rv v).rho f) ((Rv w).rho g)) →
  (∀ v f, GoodK (iwahoriSubgroup (L v) m) f → ∀ x, (Rv v).rho f (c • x) = c • (Rv v).rho f x) →
  (∀ x, c • (((Finset.univ : Finset Pl).toList.map fun v => (Rv v).rho (parahoricIndicator₂ (L v) (β v) (Ap A p))).prod x) = 0) →
  (∀ f : T, (∀ x : M, f • x = 0) → z f = 0) →
  (∀ v, ∀ k ≤ m, z (Uv v k) ≠ 0) →
  (∀ v (a b : Fin m), a ≠ b → (β v).blk a = (β v).blk b →
    ((L v).q : Ql p) ^ (a : ℕ) * z (Uv v ((a : ℕ) + 1)) / z (Uv v (a : ℕ)) ≠
    ((L v).q : Ql p) * (((L v).q : Ql p) ^ (b : ℕ) * z (Uv v ((b : ℕ) + 1)) / z (Uv v (b : ℕ)))) →
  z c = 0

end ParahoricComparisonStatements
end SemistableCompatibility
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements SemistableCompatibility.ParahoricLifting ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction

noncomputable section
namespace SemistableCompatibility
namespace ParahoricComparisonAssembly

set_option maxHeartbeats 1000000 in
theorem parahoricFirstProperty_of_hecke (hConv : KernelConvolutionComp) (hComm : HeckeOperatorsCommute₃) (hOne : IwahoriIndicatorIdentity₂) (hUt : UtH) : SemistableCompatibility.ParahoricComparisonStatements.ParahoricFirstProperty := by
  intro p _ A Γ 𝒢 Δ Tp Δ' Tp' Y _ _ _ _ _ _ _ _ _ U R _ 𝒳 P P' 𝒜 ℬ e e' 𝔇 φ ε 𝔇' φ' ε' m Pl _ _ K _ L β ω tU Mi
    V V' ev ac nv j gI cv civ hP hP' hι hp hq hKi hKh hΔ hMi ht hF hacF hac' hacn hnvc hn1 hac0 hcvN hci g1 g2 g3
  have hKM : ∀ g ∈ P.K, g ∈ Mi := fun g hg => (hMi g).2 fun v => iwahoriSubgroup_int _ _ ((hKi g).1 hg v)
  have hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω :=
    ⟨g1, g2, hKM, ac_eq_act_of_mem_K 𝔇 V Mi ac P e nv hP.cls hacn hnvc hn1, hKi, hMi, IwahoriDoubleCosetFiniteness.iwahori_doubleCoset_finite_holds⟩
  have hcv : ∀ v x, ac ⟨_, singlePlaceShiftElement_mem m K L ω Mi hs.hMi v⟩ x = cv v • x := fun v x => hac0 v _ rfl x
  have hC := hConv A Δ Tp Γ U p 𝔇 𝒢 gI V Mi ac hacF j P e m Pl K L ω hs
  have hCm := hComm A Δ Tp Γ U p 𝔇 𝒢 gI V Mi ac hacF j P e m Pl K L ω hs
  have h1 := hOne A Δ Tp Γ Y U p R 𝒳 𝒜 ℬ 𝔇 𝒢 gI V Mi ac hacF j P e φ ε m Pl K L ω hP hs g3
  have hU := hUt A Δ Tp Γ Y U p R 𝒳 𝒜 ℬ 𝔇 𝒢 gI V Mi ac hacF j P e φ ε m Pl K L ω hP hs g3 nv tU ht hacn hnvc
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  refine ⟨fun v => LinearMap.ext fun y => ?_, fun v f g hf hg => LinearMap.ext fun y => ?_,
    fun v c f hf y => ?_, fun v f g hf hg => LinearMap.ext fun y => ?_, fun v k hk y => ?_,
    fun v w hvw f g hf hg => LinearMap.ext fun y => ?_, fun r v f hf y => ?_⟩
  · rw [placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ (goodInd 1), rho_ind p 𝔇 hacF j hs v (cv v) (civ v) (hci v) (hcv v)
      1 (one_int v) y, Module.End.one_apply]
    exact h1 v y
  · rw [placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ (goodAdd hf hg), LinearMap.add_apply,
      placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hf, placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hg]
    exact rho_add p 𝔇 hacF j hs v (cv v) (civ v) (hci v) (hcv v) hf hg y
  · rw [placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ (goodSmul hf c), placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hf]
    exact rho_smul p 𝔇 hacF j hs v (cv v) (civ v) (hci v) (hcv v) hf c y
  · obtain ⟨hgood, hm⟩ := rho_mul p 𝔇 hacF j hs v (cv v) (civ v) (hci v) (hcv v) (hC v) hf hg
    rw [placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hgood, Module.End.mul_apply,
      placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hf, placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hg]
    exact hm y
  · rw [placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ (goodInd _), rho_ind p 𝔇 hacF j hs v (cv v) (civ v) (hci v) (hcv v)
      _ (lam_int v k) y]
    exact hU v k hk y
  · rw [Module.End.mul_apply, Module.End.mul_apply, placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hf,
      placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hg, placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hf,
      placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hg]
    exact rho_comm p 𝔇 hacF j hs v w (cv v) (cv w) (civ v) (civ w) (hci v) (hcv v) (hci w) (hcv w) (hCm v w hvw) hf hg y
  · rw [placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hf, placeKernelOperator_eq_additive p 𝔇 gI V Mi ac hacF j m K L ω _ hf]
    exact rho_cen p 𝔇 hacF j (civ v) f _ (fun n => (hP.h0 n _).2 ⟨r n, rfl⟩) y


theorem parahoricCombinedProperty_of (hA : SemistableCompatibility.ParahoricComparisonStatements.ParahoricFirstProperty) (hB : SemistableCompatibility.ParahoricComparisonStatements.ParahoricSecondProperty) : SemistableCompatibility.ParahoricComparisonStatements.ParahoricCombinedProperty := by
  intro p _ A Γ 𝒢 Δ Tp Δ' Tp' Y _ _ _ _ _ _ _ _ _ U R _ 𝒳 P P' 𝒜 ℬ e e' 𝔇 φ ε 𝔇' φ' ε' m Pl _ _ K _ L β ω tU Mi
    V V' ev ac nv j hP hP' hι hp hq hKi hKh hΔ hMi ht hF hacF hac' hacn hnvc hn1 descentField1
  obtain ⟨gI, g1, g2, g3⟩ := hP.grp
  have hz : ∀ v, ∃ (c : A) (N : ℕ), c ∣ (p : A) ^ N ∧ ∀ x, ac ⟨_, singlePlaceShiftElement_mem m K L ω Mi hMi v⟩ x = c • x :=
    fun v => descentField1 v _ (by simp [singlePlaceShiftElement])
  choose cv N hN hcv using hz
  choose d hd using hN
  let civ : Pl → Ap A p := fun v => algebraMap A (Ap A p) (d v) * (IsLocalization.Away.invSelf ((p : ℕ) : A)) ^ N v
  have hci : ∀ v, algebraMap A (Ap A p) (cv v) * civ v = 1 := fun v => by
    simp only [civ]
    rw [← mul_assoc, ← map_mul, ← hd, map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  have hac0 : ∀ v (g : Mi), (g : 𝒢) = singlePlaceShiftElement m K L ω v → ∀ x, ac g x = cv v • x := fun v g hg x => by
    rw [← hcv v x]; congr; exact Subtype.ext hg
  obtain ⟨A1, A2, A3, A4, A5, A6, A7⟩ := hA p A Γ 𝒢 Δ Tp Δ' Tp' Y U R 𝒳 P P' 𝒜 ℬ e e' 𝔇 φ ε 𝔇' φ' ε' m Pl K L β ω tU
    Mi V V' ev ac nv j gI cv civ hP hP' hι hp hq hKi hKh hΔ hMi ht hF hacF hac' hacn hnvc hn1 hac0
    (fun v => ⟨N v, d v, hd v⟩) hci g1 g2 g3
  have B := hB p A Γ 𝒢 Δ Tp Δ' Tp' Y U R 𝒳 P P' 𝒜 ℬ e e' 𝔇 φ ε 𝔇' φ' ε' m Pl K L β ω tU
    Mi V V' ev ac nv j gI cv civ hP hP' hι hp hq hKi hKh hΔ hMi ht hF hacF hac' hacn hnvc hn1 hac0
    (fun v => ⟨N v, d v, hd v⟩) hci g1 g2 g3
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  exact ⟨fun v => ⟨_, A1 v, A2 v, fun c f hf => LinearMap.ext (A3 v c f hf), A4 v⟩, A5, A6, A7, B⟩


theorem iwahoriToParahoric_of_combined_of_annihilation (hAB : SemistableCompatibility.ParahoricComparisonStatements.ParahoricCombinedProperty) (hC : SemistableCompatibility.ParahoricComparisonStatements.ParahoricAnnihilation) : SemistableCompatibility.ParahoricLifting.T.IwahoriToParahoric := by
  intro p _ A Γ 𝒢 Δ Tp Δ' Tp' Y _ _ _ _ _ _ _ _ _ U R _ 𝒳 P P' 𝒜 ℬ e e' 𝔇 φ ε 𝔇' φ' ε' m Pl _ _ K _ L β ω tU Mi
    V V' ev ac nv 𝒦₀ j z hP hP' hι hp hq hKi hKh hΔ hMi ht hF hacF hac' hacn hnvc hn1 descentField1 hiso hz u θ hu hgen
    r hr
  obtain ⟨Rv, h1, h2, h3, h4⟩ := hAB p A Γ 𝒢 Δ Tp Δ' Tp' Y U R 𝒳 P P' 𝒜 ℬ e e' 𝔇 φ ε 𝔇' φ' ε' m Pl K L β ω tU Mi
    V V' ev ac nv j hP hP' hι hp hq hKi hKh hΔ hMi ht hF hacF hac' hacn hnvc hn1 descentField1
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  have hkill : ∀ f : 𝔇.Tr p, (∀ x : LocalizedLimitCohomology p 𝔇 V j, f • x = 0) → z f = 0 := by
    obtain ⟨ι⟩ := hiso
    intro f hf
    apply hz
    intro x
    apply ι.injective
    rw [map_smul, hf, map_zero]
  exact hC p A (𝔇.Tr p) (LocalizedLimitCohomology p 𝔇 V j) (𝔇.alg p) (alg_p_unit p 𝔇) m Pl K L β Rv
    (fun v k => 𝔇.alg p (nv (P.t (tU v k))) * 𝔇.utT p (tU v k)) _ z hp hq h1 h2 (h3 r) (h4 r hr) hkill hu hgen

end ParahoricComparisonAssembly
end SemistableCompatibility
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction SemistableCompatibility.IwahoriParahoricCosets

noncomputable section
namespace SemistableCompatibility
namespace ParahoricKernelFunction

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type}
  [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  {m : ℕ} {Pl : Type} {K : Pl → Type} [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (β : Pl → SymplecticTransfer.Blocks m) (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v))

open Classical in
def scaledPartialParahoricIndicator (a : A) (D : Finset Pl) : 𝒢 → A := fun g => if memPartialParahoric L β ω D g then a ^ D.card else 0

theorem quotientActionEnd_congr₂ {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (g g' : Mi) (e : (g : 𝒢) = g') :
    quotientActionEnd V Mi ac hW g = quotientActionEnd V Mi ac hW g' := by
  rw [Subtype.ext e]

theorem quotientActionEnd_mul₃ {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (g g' : Mi) :
    quotientActionEnd V Mi ac hW (g * g') = (quotientActionEnd V Mi ac hW g).comp (quotientActionEnd V Mi ac hW g') := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  simp only [quotientActionEnd, map_mul]
  rfl

variable {𝔇 gI V Mi ac L β ω}

theorem one_mul_mem_of_inSD (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) {D : Finset Pl} {g : 𝒢}
    (h : memPartialParahoric L β ω D g) : 1 * g ∈ Mi := by
  rw [one_mul, hMi]; exact fun v => (mem_kmax_of_mem_blockParahoric _ _ (h.1 v)).1

theorem psiK_scaledIndicator_of_mem (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) {W : Pk.OpenStableSubmodule V}
    (hW : IsStableOpenSubmodule V Mi ac W) (a : A) (D : Finset Pl) (y : 𝔇.Gp) (h : memPartialParahoric L β ω D (gI.symm y)) :
    quotientHeckeKernel 𝔇 gI V Mi ac hW (scaledPartialParahoricIndicator L β ω a D) 1 y = a ^ D.card • quotientActionEnd V Mi ac hW ⟨_, one_mul_mem_of_inSD hMi h⟩ := by
  unfold quotientHeckeKernel
  rw [dif_pos (one_mul_mem_of_inSD hMi h)]
  unfold scaledPartialParahoricIndicator
  rw [if_pos h]

theorem psiK_scaledIndicator_of_not_mem {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (a : A) (D : Finset Pl) (y : 𝔇.Gp)
    (h : ¬ memPartialParahoric L β ω D (gI.symm y)) : quotientHeckeKernel 𝔇 gI V Mi ac hW (scaledPartialParahoricIndicator L β ω a D) 1 y = 0 := by
  unfold quotientHeckeKernel
  split_ifs
  · unfold scaledPartialParahoricIndicator; rw [if_neg h, zero_smul]
  · rfl

theorem okK_scaledIndicator [Finite Pl] (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v)))
    (hIw : ∀ x, gI x ∈ 𝔇.IwG ↔ ∀ v, ω x v ∈ iwahoriSubgroup (L v) m)
    (hcl : ∀ k : Δ, 𝔇.cls k = 1 → ∀ (g : Mi), (g : 𝒢) = gI.symm (𝔇.emb k) → ∀ x, ac g x = V.act k x)
    {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (a : A) (D : Finset Pl) : OkK 𝔇 gI V Mi ac hW (scaledPartialParahoricIndicator L β ω a D) 1 := by
  refine ⟨fun k k' g hk hk' => ?_, ?_⟩
  · have h1 : ∀ w, ω (gI.symm (𝔇.emb k)) w ∈ iwahoriSubgroup (L w) m := (hIw _).1 (by simpa using 𝔇.iwahori_emb_mem k hk)
    have h2 : ∀ w, ω (gI.symm (𝔇.emb k')) w ∈ iwahoriSubgroup (L w) m := (hIw _).1 (by simpa using 𝔇.iwahori_emb_mem k' hk')
    have e : gI.symm (𝔇.emb k * g * 𝔇.emb k') = gI.symm (𝔇.emb k) * gI.symm g * gI.symm (𝔇.emb k') := by simp
    by_cases hs : memPartialParahoric L β ω D (gI.symm g)
    · have hs' : memPartialParahoric L β ω D (gI.symm (𝔇.emb k * g * 𝔇.emb k')) := by rw [e, memPartialParahoric_iwahori_mul_mul_iff L β ω h1 h2]; exact hs
      rw [psiK_scaledIndicator_of_mem hMi hW a D _ hs', psiK_scaledIndicator_of_mem hMi hW a D _ hs]
      have m1 : gI.symm (𝔇.emb k) ∈ Mi := by
        rw [hMi]; exact fun v => (h1 v).1.1
      have m2 : gI.symm (𝔇.emb k') ∈ Mi := by
        rw [hMi]; exact fun v => (h2 v).1.1
      have m3 : gI.symm g ∈ Mi := by simpa using one_mul_mem_of_inSD hMi hs
      rw [quotientActionEnd_congr₂ V Mi ac hW ⟨_, one_mul_mem_of_inSD hMi hs'⟩ (⟨_, m1⟩ * ⟨_, m3⟩ * ⟨_, m2⟩) (by simp [e]), quotientActionEnd_mul₃, quotientActionEnd_mul₃]
      refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
      show (a ^ D.card • Submodule.Quotient.mk (ac ⟨_, m1⟩ (ac ⟨_, m3⟩ (ac ⟨_, m2⟩ x))) : V.X ⧸ W.1) =
        Submodule.mapQ W.1 W.1 (V.act k) (fun v hv => W.2.2 k v hv)
          (a ^ D.card • Submodule.Quotient.mk (ac ⟨1 * gI.symm g, one_mul_mem_of_inSD hMi hs⟩ (V.act k' x)))
      have e1 : (⟨1 * gI.symm g, one_mul_mem_of_inSD hMi hs⟩ : Mi) = ⟨_, m3⟩ := Subtype.ext (one_mul _)
      rw [e1, ← hcl k' hk' ⟨_, m2⟩ rfl, LinearMap.map_smul, Submodule.mapQ_apply, ← hcl k hk ⟨_, m1⟩ rfl]
    · have hs' : ¬ memPartialParahoric L β ω D (gI.symm (𝔇.emb k * g * 𝔇.emb k')) := by rw [e, memPartialParahoric_iwahori_mul_mul_iff L β ω h1 h2]; exact hs
      rw [psiK_scaledIndicator_of_not_mem hW a D _ hs', psiK_scaledIndicator_of_not_mem hW a D _ hs, LinearMap.zero_comp, LinearMap.comp_zero]
  · refine (cos_fin L β ω gI 𝔇.IwG hIw D).subset fun x hx => ?_
    by_contra h
    exact hx (psiK_scaledIndicator_of_not_mem hW a D _ h)

end
end ParahoricKernelFunction
end SemistableCompatibility
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements SemistableCompatibility.ParahoricLifting ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction SemistableCompatibility.IwahoriParahoricCosets SemistableCompatibility.ParahoricKernelFunction

noncomputable section
namespace SemistableCompatibility
namespace ParahoricKernelConvolution

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} {𝔇 : PatchedFunctor A Δ Tp U} {𝒢 : Type}
  [Group 𝒢] {gI : 𝒢 ≃* 𝔇.Gp} {V : ProfiniteCoefficientModule A Δ} {Mi : Submonoid 𝒢} {ac : Mi →* Module.End A V.X}
  {m : ℕ} {Pl : Type} {K : Pl → Type} [∀ v, Field (K v)] {L : ∀ v, DiscretelyValuedFieldData (K v)} {β : Pl → SymplecticTransfer.Blocks m} {ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)}

theorem key_cos [DecidableEq Pl] {D : Finset Pl} {v : Pl}
    (hv : v ∉ D) (h : 𝒢) (c : 𝒢) (hx : memPartialParahoric L β ω {v} c) (hy : memPartialParahoric L β ω D (c⁻¹ * h)) :
    ∀ w, ω (c⁻¹ * ω.symm (Pi.mulSingle v (ω h v))) w ∈ iwahoriSubgroup (L w) m := by
  intro w
  rw [map_mul, map_inv, MulEquiv.apply_symm_apply, Pi.mul_apply, Pi.inv_apply]
  by_cases hw : w = v
  · subst hw
    rw [Pi.mulSingle_eq_same]
    have := hy.2 w hv
    rwa [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply] at this
  · rw [Pi.mulSingle_eq_of_ne hw, mul_one]
    exact (iwahoriSubgroup (L w) m).inv_mem (hx.2 w (by simpa using hw))

theorem psiK_scaledIndicator_convolution [DecidableEq Pl] (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v)))
    (hIw : ∀ x, gI x ∈ 𝔇.IwG ↔ ∀ v, ω x v ∈ iwahoriSubgroup (L v) m) {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (a : A)
    {D : Finset Pl} {v : Pl} (hv : v ∉ D) (g : 𝔇.Gp) :
    quotientHeckeKernel 𝔇 gI V Mi ac hW (scaledPartialParahoricIndicator L β ω a (insert v D)) 1 g = ∑ᶠ x : 𝔇.Gp ⧸ 𝔇.IwG,
      (quotientHeckeKernel 𝔇 gI V Mi ac hW (scaledPartialParahoricIndicator L β ω a {v}) 1 x.out).comp (quotientHeckeKernel 𝔇 gI V Mi ac hW (scaledPartialParahoricIndicator L β ω a D) 1 (x.out⁻¹ * g)) := by
  set h := gI.symm g with hh
  let c0 : 𝒢 := ω.symm (Pi.mulSingle v (ω h v))
  have hsym : ∀ x : 𝔇.Gp ⧸ 𝔇.IwG, gI.symm (x.out⁻¹ * g) = (gI.symm x.out)⁻¹ * h := fun x => by simp [hh]
  have key : ∀ x : 𝔇.Gp ⧸ 𝔇.IwG, memPartialParahoric L β ω {v} (gI.symm x.out) → memPartialParahoric L β ω D (gI.symm (x.out⁻¹ * g)) →
      x = QuotientGroup.mk (gI c0) := fun x hx hy => by
    rw [hsym] at hy
    rw [← QuotientGroup.out_eq' x, QuotientGroup.eq]
    have e : x.out⁻¹ * gI c0 = gI ((gI.symm x.out)⁻¹ * c0) := by simp
    rw [e, hIw]
    exact key_cos hv h _ hx hy
  have zero_of : ∀ x : 𝔇.Gp ⧸ 𝔇.IwG, ¬ (memPartialParahoric L β ω {v} (gI.symm x.out) ∧ memPartialParahoric L β ω D (gI.symm (x.out⁻¹ * g))) →
      (quotientHeckeKernel 𝔇 gI V Mi ac hW (scaledPartialParahoricIndicator L β ω a {v}) 1 x.out).comp (quotientHeckeKernel 𝔇 gI V Mi ac hW (scaledPartialParahoricIndicator L β ω a D) 1 (x.out⁻¹ * g)) = 0 :=
    fun x hn => by
      by_cases h1 : memPartialParahoric L β ω {v} (gI.symm x.out)
      · rw [psiK_scaledIndicator_of_not_mem hW a D _ fun h2 => hn ⟨h1, h2⟩, LinearMap.comp_zero]
      · rw [psiK_scaledIndicator_of_not_mem hW a {v} _ h1, LinearMap.zero_comp]
  rw [finsum_eq_single _ (QuotientGroup.mk (gI c0) : 𝔇.Gp ⧸ 𝔇.IwG) (fun x hx => zero_of x fun hb => hx (key x hb.1 hb.2))]
  set x0 : 𝔇.Gp ⧸ 𝔇.IwG := QuotientGroup.mk (gI c0) with hx0
  set c := gI.symm x0.out with hc
  have hk : ∀ w, ω (c0⁻¹ * c) w ∈ iwahoriSubgroup (L w) m := by
    rw [← hIw]
    have : (QuotientGroup.mk (gI c0) : 𝔇.Gp ⧸ 𝔇.IwG) = QuotientGroup.mk x0.out := by rw [QuotientGroup.out_eq']
    rw [QuotientGroup.eq] at this
    simpa [hc] using this
  have hk' : ∀ w, ω (c0⁻¹ * c)⁻¹ w ∈ iwahoriSubgroup (L w) m := fun w => by
    rw [map_inv, Pi.inv_apply]; exact (iwahoriSubgroup (L w) m).inv_mem (hk w)
  have h1w : ∀ w, ω (1 : 𝒢) w ∈ iwahoriSubgroup (L w) m := fun w => by simp [(iwahoriSubgroup (L w) m).one_mem]
  have ec : c = 1 * c0 * (c0⁻¹ * c) := by group
  have ec' : c⁻¹ * h = (c0⁻¹ * c)⁻¹ * (c0⁻¹ * h) * 1 := by group
  have iffv : memPartialParahoric L β ω {v} c ↔ memPartialParahoric L β ω {v} c0 := by rw [ec, memPartialParahoric_iwahori_mul_mul_iff L β ω h1w hk]
  have iffD : memPartialParahoric L β ω D (c⁻¹ * h) ↔ memPartialParahoric L β ω D (c0⁻¹ * h) := by rw [ec', memPartialParahoric_iwahori_mul_mul_iff L β ω hk' h1w]
  by_cases hs : memPartialParahoric L β ω (insert v D) h
  · have hc0 : memPartialParahoric L β ω {v} c0 := by
      refine ⟨fun w => ?_, fun w hw => ?_⟩
      · simp only [c0, MulEquiv.apply_symm_apply]
        by_cases hw : w = v
        · subst hw; rw [Pi.mulSingle_eq_same]; exact hs.1 w
        · rw [Pi.mulSingle_eq_of_ne hw]; exact (blockParahoric (L w) (β w)).one_mem
      · simp only [c0, MulEquiv.apply_symm_apply]
        rw [Pi.mulSingle_eq_of_ne (by simpa using hw)]; exact (iwahoriSubgroup (L w) m).one_mem
    have hd0 : memPartialParahoric L β ω D (c0⁻¹ * h) := by
      refine ⟨fun w => ?_, fun w hw => ?_⟩ <;>
      · simp only [c0, map_mul, map_inv, MulEquiv.apply_symm_apply, Pi.mul_apply, Pi.inv_apply]
        by_cases hw' : w = v
        · subst hw'; rw [Pi.mulSingle_eq_same, inv_mul_cancel]
          first | exact (blockParahoric (L w) (β w)).one_mem | exact (iwahoriSubgroup (L w) m).one_mem
        · rw [Pi.mulSingle_eq_of_ne hw', inv_one, one_mul]
          first | exact hs.1 w | exact hs.2 w (by rw [Finset.mem_insert, not_or]; exact ⟨hw', hw⟩)
    have hcv : memPartialParahoric L β ω {v} (gI.symm x0.out) := iffv.2 hc0
    have hcD : memPartialParahoric L β ω D (gI.symm (x0.out⁻¹ * g)) := by rw [hsym]; exact iffD.2 hd0
    rw [psiK_scaledIndicator_of_mem hMi hW a _ g hs, psiK_scaledIndicator_of_mem hMi hW a _ _ hcv, psiK_scaledIndicator_of_mem hMi hW a _ _ hcD, LinearMap.smul_comp,
      LinearMap.comp_smul, smul_smul, ← quotientActionEnd_mul₃]
    congr 1
    · rw [Finset.card_insert_of_notMem hv, Finset.card_singleton]; ring
    · exact quotientActionEnd_congr₂ V Mi ac hW _ _ (by simp [hsym, hh])
  · rw [psiK_scaledIndicator_of_not_mem hW a _ g hs, zero_of]
    rintro ⟨h1, h2⟩
    rw [hsym] at h2
    exact hs (memPartialParahoric_insert_of_mul L β ω _ h h1 h2)

theorem hkF_scaledIndicator_insert [DecidableEq Pl] [Finite Pl]
    (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v)))
    (hIw : ∀ x, gI x ∈ 𝔇.IwG ↔ ∀ v, ω x v ∈ iwahoriSubgroup (L v) m)
    (hcl : ∀ k : Δ, 𝔇.cls k = 1 → ∀ (g : Mi), (g : 𝒢) = gI.symm (𝔇.emb k) → ∀ x, ac g x = V.act k x)
    {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (a : A) {D : Finset Pl} {v : Pl} (hv : v ∉ D) (n j : ℕ) (w) :
    hkF 𝔇 gI V Mi ac hW (scaledPartialParahoricIndicator L β ω a (insert v D)) 1 n j w =
      hkF 𝔇 gI V Mi ac hW (scaledPartialParahoricIndicator L β ω a {v}) 1 n j (hkF 𝔇 gI V Mi ac hW (scaledPartialParahoricIndicator L β ω a D) 1 n j w) := by
  have o1 := okK_scaledIndicator (β := β) hMi hIw hcl hW a (insert v D)
  have o2 := okK_scaledIndicator (β := β) hMi hIw hcl hW a {v}
  have o3 := okK_scaledIndicator (β := β) hMi hIw hcl hW a D
  unfold hkF
  rw [dif_pos o1, dif_pos o2, dif_pos o3]
  exact 𝔇.hk_conv n _ _ _ _ _ _ o2.1 o2.2 o3.1 o3.2 o1.1 o1.2 (psiK_scaledIndicator_convolution hMi hIw hW a hv) j w

end
end ParahoricKernelConvolution
end SemistableCompatibility
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements SemistableCompatibility.ParahoricLifting ChangeOfWeight ChangeOfWeight.IwahoriHeckeAction SemistableCompatibility.IwahoriParahoricCosets SemistableCompatibility.ParahoricKernelFunction SemistableCompatibility.ParahoricKernelConvolution
open ChangeOfWeight.InducedFunctionInclusion (limitHecke_comp)

noncomputable section
namespace SemistableCompatibility
namespace ParahoricOperatorProduct

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  {𝒢 : Type} [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ)
  {m : ℕ} {Pl : Type} [Fintype Pl] [DecidableEq Pl] {K : Pl → Type} [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (β : Pl → SymplecticTransfer.Blocks m)
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v))
  (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v)))
  (hIw : ∀ x, gI x ∈ 𝔇.IwG ↔ ∀ v, ω x v ∈ iwahoriSubgroup (L v) m)
  (hcl : ∀ k : Δ, 𝔇.cls k = 1 → ∀ (g : Mi), (g : 𝒢) = gI.symm (𝔇.emb k) → ∀ x, ac g x = V.act k x)

set_option maxHeartbeats 2000000 in
include hMi hIw hcl in
theorem prodL (a : A)
    (ρ : Pl →
      letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
      letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
      Module.End (Ap A p) (LocalizedLimitCohomology p 𝔇 V j))
    (hρ : ∀ v y, ρ v y = awayLocalizedAddHom ((p : ℕ) : ∀ n, 𝔇.H n) (hkL 𝔇 gI V Mi ac hac (scaledPartialParahoricIndicator L β ω a {v}) 1 j)
      (limitHecke_smul 𝔇 gI V Mi ac hac _ _ j _ (p_H0 p 𝔇)) y) :
    ∀ l : List Pl, l.Nodup → l ≠ [] → ∀ y, (l.map ρ).prod y =
      awayLocalizedAddHom ((p : ℕ) : ∀ n, 𝔇.H n) (hkL 𝔇 gI V Mi ac hac (scaledPartialParahoricIndicator L β ω a l.toFinset) 1 j)
        (limitHecke_smul 𝔇 gI V Mi ac hac _ _ j _ (p_H0 p 𝔇)) y := by
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  intro l
  induction l with
  | nil => intro _ h; exact absurd rfl h
  | cons v l ih =>
    intro hnd _ y
    by_cases hl : l = []
    · subst hl
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have e : [v].toFinset = {v} := by simp
      exact (hρ v y).trans (awayLocalizedAddHom_congr _ _ _ _ _ (fun z => by rw [e]) y)
    · rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      have hv : v ∉ l.toFinset := by rw [List.mem_toFinset]; exact (List.nodup_cons.1 hnd).1
      refine (hρ v _).trans ?_
      refine (congrArg (awayLocalizedAddHom ((p : ℕ) : ∀ n, 𝔇.H n) (hkL 𝔇 gI V Mi ac hac (scaledPartialParahoricIndicator L β ω a {v}) 1 j)
        (limitHecke_smul 𝔇 gI V Mi ac hac _ _ j _ (p_H0 p 𝔇))) (ih hnd.of_cons hl y)).trans ?_
      refine (awayLocalizedAddHom_comp _ _ _ _ _ y).symm.trans (awayLocalizedAddHom_congr _ _ _ _ _ (fun z => ?_) y)
      rw [AddMonoidHom.comp_apply, List.toFinset_cons]
      exact limitHecke_comp 𝔇 gI V Mi ac hac _ _ _ 1 1 1 (fun i => okK_scaledIndicator (β := β) hMi hIw hcl _ a _)
        (fun i => okK_scaledIndicator (β := β) hMi hIw hcl _ a _) (fun i => okK_scaledIndicator (β := β) hMi hIw hcl _ a _)
        (fun i n j v => hkF_scaledIndicator_insert hMi hIw hcl _ a hv n j v) j z

end
end ParahoricOperatorProduct
end SemistableCompatibility
end
end
