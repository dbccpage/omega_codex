import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.TensorPurity
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.TruncatedExponential
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace TwistedWeightsDistinct
open InducedPairSetup MultisetSumMembership

variable {p n : ℕ} [Fact p.Prime] {D : CrystallineFrameParameters p}

theorem mem_nuTw {Q : CrystallineInductionData p n D} {k : ℕ} {j : Qb →+* Ql p} {x : ℤ} :
    x ∈ nuTw Q k j ↔ ∃ y ∈ Q.ν₀ j, x = y + (k * D.t : ℤ) * D.b j := by
  unfold nuTw
  simp only [Multiset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

theorem card_nuTw (Q : CrystallineInductionData p n D) (k : ℕ) (j : Qb →+* Ql p) : (nuTw Q k j).card = (Q.ν₀ j).card := by
  unfold nuTw
  simp

theorem nodup_nuTw {Q : CrystallineInductionData p n D} {k : ℕ} {j : Qb →+* Ql p} (h : (Q.ν₀ j).Nodup) : (nuTw Q k j).Nodup :=
  h.map (add_left_injective _)

theorem productWeights_eq_map_add (Q : CrystallineInductionData p n D) (k : ℕ) (j : Qb →+* Ql p) :
    muZ Q k j = (muZ Q 0 j).map (· + (k * D.t : ℤ) * D.b j) := by
  unfold muZ symPowerProductWeights₂
  rw [Multiset.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply, Nat.cast_zero, zero_mul]
  ring

theorem productWeights_zero (Q : CrystallineInductionData p n D) (j : Qb →+* Ql p) :
    muZ Q 0 j = symPowerProductWeights₂ (fun _ => 0) (fun t _ => D.ab t) (fun t _ => D.bb t) (kb n D.s) j := by
  unfold muZ
  simp only [Nat.cast_zero, zero_mul]

theorem mem_sumTw {μ : HodgeTateWeightFamily p} {Q : CrystallineInductionData p n D} {k : ℕ} {j : Qb →+* Ql p} {x : ℤ}
    (hx : x ∈ multisetSumset (μ j) (nuTw Q k j)) : ∃ z ∈ multisetSumset (μ j) (Q.ν₀ j), x = z + (k * D.t : ℤ) * D.b j := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sumset_iff.1 hx
  obtain ⟨y, hy, rfl⟩ := mem_nuTw.1 hb
  exact ⟨a + y, mem_sumset_iff.2 ⟨a, ha, y, hy, rfl⟩, by ring⟩

theorem sep {C : ℤ} {k : ℕ} {b : (Qb →+* Ql p) → ℤ} {j j' : Qb →+* Ql p} (hC : 0 ≤ C) (hk : 4 * C < (k * D.t : ℤ))
    (hne : b j ≠ b j') : 4 * C < |(k * D.t : ℤ) * b j - (k * D.t : ℤ) * b j'| := by
  have h1 : 1 ≤ |b j - b j'| := Int.one_le_abs (sub_ne_zero.2 hne)
  have h2 : 0 ≤ (k * D.t : ℤ) := by positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg h2]
  nlinarith

theorem four_mul_lt_abs_mul_sub_mul {C T u v : ℤ} (hC : 0 ≤ C) (hT : 4 * C < T) (hne : u ≠ v) : 4 * C < |T * u - T * v| := by
  have h1 : 1 ≤ |u - v| := Int.one_le_abs (sub_ne_zero.2 hne)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
  nlinarith

theorem nodup_sum_and_nodup_sumset {c : ℕ} {C T κ₂ κ : ℤ} (σ₂ : Fin c → G) (b : (Qb →+* Ql p) → ℤ) (j : Qb →+* Ql p)
    (f : Fin c → Multiset ℤ) (g : (Qb →+* Ql p) → Multiset ℤ) (νA : Multiset ℤ) (hC : 0 ≤ C) (hT : 4 * C < T)
    (hinj : Function.Injective fun i => b (j.comp (σ₂ i : Qb →+* Qb))) (hf : ∀ i, (f i).Nodup)
    (hm : ∀ i, ∀ x ∈ f i, ∃ z ∈ g (j.comp (σ₂ i : Qb →+* Qb)), x = z + T * b (j.comp (σ₂ i : Qb →+* Qb)))
    (hg : ∀ j', ∀ x ∈ g j', |x| ≤ C) (hA : ∀ x ∈ νA, |x| ≤ C)
    (hsp : ∀ j', ∀ x ∈ g j', ∀ y ∈ g j', |x - y| + |κ| < κ₂)
    (hgA : ∀ x ∈ νA, ∀ y ∈ νA, x ≠ y → κ₂ < |x - y|) (hrA : νA.Nodup) :
    (∑ i, f i).Nodup ∧ (multisetSumset (∑ i, f i) νA).Nodup := by
  have hs : (∑ i, f i).Nodup := by
    refine nodup_finset_sum_of_disjoint _ _ hf fun i i' hne x hx hx' => ?_
    obtain ⟨z, hz1, rfl⟩ := hm i x hx
    obtain ⟨z', hz1', he⟩ := hm i' _ hx'
    have hb : b (j.comp (σ₂ i : Qb →+* Qb)) ≠ b (j.comp (σ₂ i' : Qb →+* Qb)) := hinj.ne hne
    have h4 := four_mul_lt_abs_mul_sub_mul hC hT hb
    have b1 := abs_le.1 (hg _ z hz1)
    have b2 := abs_le.1 (hg _ z' hz1')
    rcases lt_abs.1 h4 with h | h <;> linarith
  refine ⟨hs, nodup_sumset_of_injective hs hrA fun a ha a' ha' x hx x' hx' he => ?_⟩
  obtain ⟨i, -, hai⟩ := (mem_finset_sum_multiset _ _).1 ha
  obtain ⟨i', -, hai'⟩ := (mem_finset_sum_multiset _ _).1 ha'
  obtain ⟨z, hz1, rfl⟩ := hm i a hai
  obtain ⟨z', hz1', rfl⟩ := hm i' a' hai'
  have b1 := abs_le.1 (hg _ z hz1)
  have b2 := abs_le.1 (hg _ z' hz1')
  have b3 := abs_le.1 (hA x hx)
  have b4 := abs_le.1 (hA x' hx')
  by_cases hii : i = i'
  · subst hii
    by_cases hxx : x = x'
    · subst hxx
      linarith
    · have g1 := hgA x hx x' hx' hxx
      have sp := hsp _ z hz1 z' hz1'
      have e1 : z - z' = x' - x := by linarith
      rw [e1, abs_sub_comm] at sp
      linarith [abs_nonneg κ]
  · have hb : b (j.comp (σ₂ i : Qb →+* Qb)) ≠ b (j.comp (σ₂ i' : Qb →+* Qb)) := hinj.ne hii
    have h4 := four_mul_lt_abs_mul_sub_mul hC hT hb
    rcases lt_abs.1 h4 with h | h <;> linarith

theorem nodup_sumset_twistedWeights {μ : HodgeTateWeightFamily p} {Q : CrystallineInductionData p n D} {k : ℕ} {κ₁ : ℤ} (hμ : ∀ j, (μ j).Nodup) (hν : ∀ j, (Q.ν₀ j).Nodup)
    (hg : Gap κ₁ Q.ν₀) (hs : ∀ j, ∀ x ∈ μ j, ∀ y ∈ μ j, |x - y| ≤ κ₁) (j : Qb →+* Ql p) :
    (multisetSumset (μ j) (nuTw Q k j)).Nodup :=
  nodup_sumset_of_injective (hμ j) (nodup_nuTw (hν j)) fun a ha a' ha' b hb b' hb' he => by
    obtain ⟨y, hy, rfl⟩ := mem_nuTw.1 hb
    obtain ⟨y', hy', rfl⟩ := mem_nuTw.1 hb'
    by_cases hyy : y = y'
    · subst hyy
      linarith
    · have h1 := hg j y hy y' hy' hyy
      have h2 := hs j a ha a' ha'
      have e1 : a - a' = y' - y := by linarith
      rw [e1, abs_sub_comm] at h2
      linarith

theorem crystallineInducedWeights_holds : CrystallineInducedWeights := by
  intro p n _ ι K Y Y' μ r D L M _ σ κ J _ e τ Q _ _ _ k C S hC hk
  have hc1 : ∀ j, (μ j).card = n := fun j => (S.hr.reg j).2
  have hc2 : ∀ j, (Q.ν₀ j).card = Q.d := fun j => (S.rX j).2
  have hd : 0 < Q.d := by
    rw [S.dX]
    exact Finset.prod_pos fun t _ => Nat.succ_pos _
  have hn := S.hr.one
  refine ⟨lt_of_lt_of_le S.fr.c1 (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hd)), fun j => ?_,
    fun j => ⟨?_, ?_⟩, fun j => ?_, fun j x hx x' hx' hne => ?_⟩
  · show (∑ i, multisetSumset (μ (j.comp (Q.σ₂ i : Qb →+* Qb))) (nuTw Q k (j.comp (Q.σ₂ i : Qb →+* Qb)))).card = _
    rw [multiset_card_finset_sum]
    simp [card_sumset, card_nuTw, hc1, hc2]
  · exact (nodup_sum_and_nodup_sumset Q.σ₂ D.b j (fun i => multisetSumset (μ (j.comp (Q.σ₂ i : Qb →+* Qb))) (nuTw Q k (j.comp (Q.σ₂ i : Qb →+* Qb))))
      (fun j' => multisetSumset (μ j') (Q.ν₀ j')) (Q.νA j) hC.1 hk (S.fr₂.sgn.1 j)
      (fun i => nodup_sumset_twistedWeights (fun j => (S.hr.reg j).1) (fun j => (S.rX j).1) S.xp.gap S.κ₁.2 _)
      (fun i x hx => mem_sumTw hx) (fun j' => (hC.2 j').1) (hC.2 j).2.2 (fun j' => (S.κ₂ j').2.1) (S.gA j)
      (S.rA j)).2
  · refine (nodup_sum_and_nodup_sumset Q.σ₂ D.b j (fun i => muZ Q k (j.comp (Q.σ₂ i : Qb →+* Qb))) (muZ Q 0) (Q.νA j) hC.1 hk
      (S.fr₂.sgn.1 j) (fun i => ?_) (fun i x hx => ?_) (fun j' => (hC.2 j').2.1) (hC.2 j).2.2
      (fun j' => (S.κ₂ j').2.2) (S.gA j) (S.rA j)).2
    · rw [productWeights_eq_map_add]
      refine Multiset.Nodup.map (add_left_injective _) ?_
      rw [productWeights_zero]
      exact S.fr₂.nod _
    · rw [productWeights_eq_map_add] at hx
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
      exact ⟨w, hw, rfl⟩
  · refine nodup_sumset_of_injective (nodup_nuTw (S.rX j).1) (S.rA j) fun a ha a' ha' x hx x' hx' he => ?_
    obtain ⟨y, hy, rfl⟩ := mem_nuTw.1 ha
    obtain ⟨y', hy', rfl⟩ := mem_nuTw.1 ha'
    by_cases hxx : x = x'
    · subst hxx
      linarith
    · have g1 := S.gA j x hx x' hx' hxx
      have sp := (S.κ₂ j).1 y hy y' hy'
      have e1 : y - y' = x' - x := by linarith
      rw [e1, abs_sub_comm] at sp
      linarith [abs_nonneg κ]
  · obtain ⟨a, ha, xa, hxa, rfl⟩ := mem_sumset_iff.1 hx
    obtain ⟨a', ha', xa', hxa', rfl⟩ := mem_sumset_iff.1 hx'
    obtain ⟨y, hy, rfl⟩ := mem_nuTw.1 ha
    obtain ⟨y', hy', rfl⟩ := mem_nuTw.1 ha'
    by_contra hcon
    push_neg at hcon
    have h0 := abs_le.1 hcon
    have k1 := le_abs_self κ
    have k2 := neg_abs_le κ
    by_cases hxx : xa = xa'
    · subst hxx
      have hyy : y ≠ y' := fun h => hne (by rw [h])
      have g1 := S.xp.gap j y hy y' hy' hyy
      have k3 := S.κ₁.1
      rcases lt_abs.1 g1 with h | h <;> linarith
    · have g1 := S.gA j xa hxa xa' hxa' hxx
      have sp := (S.κ₂ j).1 y hy y' hy'
      have s1 := le_abs_self (y - y')
      have s2 := neg_abs_le (y - y')
      rcases lt_abs.1 g1 with h | h <;> linarith

end TwistedWeightsDistinct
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

namespace WeightBoundRestriction

def restrictEmbedding (K : Fld) {p : ℕ} [Fact p.Prime] (j : Qb →+* Ql p) : K →ₐ[ℚ] Ql p :=
  (j.comp (algebraMap K Qb)).toRatAlgHom

theorem le_sum_abs (s : Multiset ℤ) {x : ℤ} (h : x ∈ s) : |x| ≤ (s.map abs).sum :=
  Multiset.single_le_sum (fun y hy => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
    exact abs_nonneg z) _ (Multiset.mem_map_of_mem abs h)

theorem bd_of_res {p : ℕ} [Fact p.Prime] (K : Fld) (hK : FiniteDimensional ℚ K) (μ : HodgeTateWeightFamily p)
    (h : ∀ j j' : Qb →+* Ql p, (∀ x ∈ K, j x = j' x) → μ j = μ j') :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ j, ∀ x ∈ μ j, |x| ≤ C := by
  classical
  haveI : Fintype (K →ₐ[ℚ] Ql p) := minpoly.AlgHom.fintype ℚ K (Ql p)
  let g : (K →ₐ[ℚ] Ql p) → Multiset ℤ := fun φ => if hφ : ∃ j, restrictEmbedding K j = φ then μ hφ.choose else 0
  have hg : ∀ j, μ j = g (restrictEmbedding K j) := fun j => by
    have hφ : ∃ j', restrictEmbedding K j' = restrictEmbedding K j := ⟨j, rfl⟩
    simp only [g, dif_pos hφ]
    refine h _ _ fun x hx => ?_
    have := DFunLike.congr_fun hφ.choose_spec ⟨x, hx⟩
    simpa [restrictEmbedding] using this.symm
  refine ⟨∑ φ, ((g φ).map abs).sum, Finset.sum_nonneg fun φ _ => Multiset.sum_nonneg fun y hy => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
    exact abs_nonneg z, fun j x hx => ?_⟩
  rw [hg j] at hx
  refine (le_sum_abs _ hx).trans ?_
  exact Finset.single_le_sum (f := fun φ => ((g φ).map abs).sum) (fun φ _ => Multiset.sum_nonneg fun y hy => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
    exact abs_nonneg z) (Finset.mem_univ _)

theorem mu_bd (i : In) {p n : ℕ} [Fact p.Prime] {K Y : Fld} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} (hr : IrreducibleRepHypotheses K Y μ r) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ j, ∀ x ∈ μ j, |x| ≤ C := by
  have hK : FiniteDimensional ℚ K := hr.fd.1.fd
  have geo := ((i.sharedTransfer.brG p n K hK).1 r).2.2.2.2.2.2.2.2.1 μ |>.1 ⟨hr.rep, hr.unr, hr.pcr, fun j => (hr.reg j).2⟩
  exact bd_of_res K hK μ ((i.sharedTransfer.win.hodge.uniq p n _ _ K μ μ (gen r) hK geo geo).2)

end WeightBoundRestriction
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

namespace InducedPairWeightBound
open InducedPairSetup

theorem bd_aut (i : In) {p d : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {F : Fld} [NumberField F] (hF : Fd F) {u : ℤ}
    {ν : HodgeTateWeightFamily p} {X : Rep d (Ol p)} {α : Cusp F (Fin d)} (ha : Aut F ι u ν X α) (hrep : IsRep (Gal F) X)
    (hp : IsPotCrystallineWithWeights F ν X) : ∃ C : ℤ, 0 ≤ C ∧ ∀ j, ∀ x ∈ ν j, |x| ≤ C := by
  have hK : FiniteDimensional ℚ F := hF.1.fd
  have unr : AutomorphyLifting.UnrAe F X := by
    obtain ⟨B, hB⟩ := ha.att.2
    exact ⟨B, fun P hP ho => (hB P hP ho).2.1⟩
  have geo := ((i.sharedTransfer.brG p d F hK).1 X).2.2.2.2.2.2.2.2.1 ν |>.1 ⟨hrep, unr, hp, fun j => (ha.reg j).2⟩
  exact WeightBoundRestriction.bd_of_res F hK ν ((i.sharedTransfer.win.hodge.uniq p d _ _ F ν ν (gen X) hK geo geo).2)

theorem productWeights_zero_const {p n : ℕ} [Fact p.Prime] {D : CrystallineFrameParameters p} (Q : CrystallineInductionData p n D) (j j' : Qb →+* Ql p) :
    muZ Q 0 j = muZ Q 0 j' := by
  simp [muZ, symPowerProductWeights₂]

theorem inducedPairWeightsBounded_holds : InducedPairWeightsBounded := by
  intro p n _ ι K Y Y' μ r D L M _ σ κ J _ e τ Q _ _ _ S
  obtain ⟨C₁, h₁, b₁⟩ := WeightBoundRestriction.mu_bd S.inn S.hr
  obtain ⟨α, hα, -⟩ := S.xp.aut
  obtain ⟨C₂, h₂, b₂⟩ := bd_aut S.inn S.fr₁.splitFieldPair₃.fdM hα S.repX S.xp.pcr
  obtain ⟨β, hβ⟩ := S.sd
  have pA : IsPotCrystallineWithWeights Q.L₂ Q.νA Q.A := by
    obtain ⟨ν', hp, he⟩ := hβ.pcr
    rw [← he trivial]
    exact hp
  obtain ⟨C₃, h₃, b₃⟩ := bd_aut S.inn S.fr₂.splitFieldPair₃.fdL hβ.aut hβ.aut.att.1 pA
  obtain ⟨C₄, h₄, b₄⟩ := WeightBoundRestriction.bd_of_res Q.L₂ S.fd₂ (muZ Q 0) fun j j' _ => productWeights_zero_const Q j j'
  refine ⟨C₁ + C₂ + C₃ + C₄, by linarith, fun j => ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨a, ha, y, hy, rfl⟩ := MultisetSumMembership.mem_sumset_iff.1 hx
    have := abs_add_le a y
    linarith [b₁ j a ha, b₂ j y hy]
  · linarith [b₄ j x hx]
  · linarith [b₃ j x hx]

end InducedPairWeightBound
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

namespace WeightBreakShift
open InducedPairSetup MultisetSumMembership TwistedWeightsDistinct

theorem sgn_scale {p : ℕ} [Fact p.Prime] {I : Type} {σ : I → G} {b : (Qb →+* Ql p) → ℤ} {T : ℤ} (hs : Sgn σ b)
    (hT : 0 < T) : Sgn σ fun j => T * b j := by
  refine ⟨fun j a a' h => hs.1 j (mul_left_cancel₀ hT.ne' h), fun P h1 h2 => ?_⟩
  obtain ⟨j₁, j₂, i₀, a1, a2, h⟩ := hs.2 P h1 h2
  exact ⟨j₁, j₂, i₀, a1, a2, fun i hi => ⟨mul_lt_mul_of_pos_left (h i hi).1 hT, mul_lt_mul_of_pos_left (h i hi).2 hT⟩⟩

theorem sumset_map_add_right₂ (s t : Multiset ℤ) (c : ℤ) : multisetSumset s (t.map (· + c)) = (multisetSumset s t).map (· + c) := by
  unfold multisetSumset
  rw [Multiset.map_bind]
  congr 1
  funext a
  rw [Multiset.map_map, Multiset.map_map]
  congr 1
  funext x
  simp [add_assoc]

theorem inducedPairBreak_holds : InducedPairBreak := by
  intro p n _ ι K Y Y' μ r D L M _ σ κ J _ e τ Q _ _ _ k C ρ Z B S hC hk pr hX pX pZ
  obtain ⟨hi, hrep, hZ, hZr, hBi, hBr⟩ := pr
  have tl := S.inn.sharedTransfer
  obtain ⟨α, hα⟩ := S.sd
  have rA : IsRep (Gal Q.L₂) Q.A := hα.aut.att.1
  have pA : IsPotCrystallineWithWeights Q.L₂ Q.νA Q.A := by
    obtain ⟨ν', hp, he⟩ := hα.pcr
    rw [← he trivial]
    exact hp
  have hT : 0 < (k * D.t : ℤ) := by linarith [hC.1]
  have sg := sgn_scale S.fr₂.sgn hT
  have hb := (S.inn.noBreakOppositeClusters₂ S.inn.localPotDiagonalizable₂ tl.relT p).1
  obtain ⟨n1, -, nod, -, -⟩ := crystallineInducedWeights_holds p n ι K Y Y' μ r D L M σ κ J e τ Q k C S hC hk
  have hsep : ∀ (j : Qb →+* Ql p) (i i' : Fin D.c), i ≠ i' →
      4 * C < |(k * D.t : ℤ) * D.b (j.comp (Q.σ₂ i : Qb →+* Qb)) - (k * D.t : ℤ) * D.b (j.comp (Q.σ₂ i' : Qb →+* Qb))| :=
    fun j i i' hne => four_mul_lt_abs_mul_sub_mul hC.1 hk ((S.fr₂.sgn.1 j).ne hne)
  have hd : 0 < n * Q.d := Nat.pos_of_ne_zero fun h => by rw [h] at n1; simp at n1
  have hm : 0 < Q.m := by have := S.mb.1; omega
  have hc : 1 < Fintype.card (Fin D.c) := by simpa using S.fr.c1
  have e1 : (fun j => (muZ Q 0 j).map (· + (k * D.t : ℤ) * D.b j)) = muZ Q k :=
    funext fun j => (productWeights_eq_map_add Q k j).symm
  have pZ' : IsPotCrystallineWithWeights (M ⊔ Q.L₂) (fun j => (muZ Q 0 j).map (· + (k * D.t : ℤ) * D.b j)) Z := by
    rw [e1]
    exact pZ
  have nB : ∀ j, (multisetSumset (inducedWeights Q.σ₂ (fun j => (muZ Q 0 j).map (· + (k * D.t : ℤ) * D.b j)) j) (Q.νA j)).Nodup := by
    rw [e1]
    exact fun j => (nod j).2
  have hKM : K ≤ M ⊔ Q.L₂ := tl.avoidFieldsTransfer.2.2.2.1 K _ Y S.fr₂.extM
  have fdM := S.fr₂.splitFieldPair₃.fdM
  have hr : IsRep (Gal (M ⊔ Q.L₂)) r := S.hr.rep.mono (CharactersWithLocalConditions.Gal_anti hKM)
  have prK := tl.relT p n K r r μ S.hr.fd S.hr.rep S.hr.rep S.hr.pcr S.hr.pcr
    (fun _ _ _ _ _ => Relation.ReflTransGen.refl)
  have prM := (prK.1 _ hKM fdM).1
  have pT : IsPotCrystallineWithWeights (M ⊔ Q.L₂) (fun j => multisetSumset (μ j) (nuTw Q k j)) (tn r (xTw Q k)) :=
    ((tl.relT p n _ r r μ fdM hr hr prM prM (fun _ _ _ _ _ => Relation.ReflTransGen.refl)).2.1 _ _ _ hX pX).1
  have e2 : (fun j => (multisetSumset (μ j) (Q.ν₀ j)).map (· + (k * D.t : ℤ) * D.b j)) = fun j => multisetSumset (μ j) (nuTw Q k j) :=
    funext fun j => by rw [← sumset_map_add_right₂]; rfl
  have pT' : IsPotCrystallineWithWeights (M ⊔ Q.L₂) (fun j => (multisetSumset (μ j) (Q.ν₀ j)).map (· + (k * D.t : ℤ) * D.b j)) (tn r (xTw Q k)) := by
    rw [e2]
    exact pT
  have nR : ∀ j, (multisetSumset (inducedWeights Q.σ₂ (fun j => (multisetSumset (μ j) (Q.ν₀ j)).map (· + (k * D.t : ℤ) * D.b j)) j)
      (Q.νA j)).Nodup := by
    rw [e2]
    exact fun j => (nod j).1
  have rZ : IsRep (Gal (M ⊔ Q.L₂)) (tn r (xTw Q k)) := (tl.auxiliaryHypothesis₃ p n Q.d _ r r (xTw Q k) fdM hr hr hX).1
  refine ⟨hb _ _ _ Q.L₂ (M ⊔ Q.L₂) (Fin D.c) Q.σ₂ D.B₀ Q.eN (tn r (xTw Q k)) ρ Q.A (fun j => multisetSumset (μ j) (Q.ν₀ j))
    Q.νA (fun j => (k * D.t : ℤ) * D.b j) C S.fr₂.splitFieldPair₃ hc hd hm rZ hi hrep rA pT' pA sg nR (fun j => (hC.2 j).1)
    (fun j => (hC.2 j).2.2) hsep, ?_⟩
  exact hb _ _ _ Q.L₂ (M ⊔ Q.L₂) (Fin D.c) Q.σ₂ D.B₀ Q.eN Z B Q.A (muZ Q 0) Q.νA (fun j => (k * D.t : ℤ) * D.b j) C
    S.fr₂.splitFieldPair₃ hc hd hm hZr hBi hBr rA pZ' pA sg nB (fun j => (hC.2 j).2.1) (fun j => (hC.2 j).2.2) hsep

end WeightBreakShift
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open RegularReciprocity (W0)

namespace ResidualTensorTwist

variable {p : ℕ} [Fact p.Prime]

theorem reduction_tensor {m k : ℕ} (r : Rep m (Ol p)) (w : Rep k (Ol p)) (g : G) : red (tn r w) g = tn (red r) (red w) g := by
  ext i j
  simp [red, tn, Matrix.reindexAlgEquiv_apply, Matrix.submatrix_apply]
  exact map_mul (residue (Ol p)) _ _

theorem charpoly_tensorRep_congr_right {F : Type} [Field F] {m k : ℕ} (r : Rep m F) {w w' : Rep k F} (g : G)
    (h : (w g).val.charpoly = (w' g).val.charpoly) : (tn r w g).val.charpoly = (tn r w' g).val.charpoly := by
  show (Matrix.reindex finProdFinEquiv finProdFinEquiv ((r g).val ⊗ₖ (w g).val)).charpoly =
    (Matrix.reindex finProdFinEquiv finProdFinEquiv ((r g).val ⊗ₖ (w' g).val)).charpoly
  rw [Matrix.charpoly_reindex, Matrix.charpoly_reindex]
  exact WeightFamilyOverP.KroneckerCharpolyDeterminant.charpoly_kronecker_congr _ h

theorem kron_swap {F : Type} [Field F] {m k : ℕ} (S : Matrix (Fin m) (Fin m) F) (T : Matrix (Fin k) (Fin k) F) :
    S ⊗ₖ T = Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (T ⊗ₖ S) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply, mul_comm]

theorem charpoly_tensorRep_congr_left {F : Type} [Field F] {m k : ℕ} {r r' : Rep m F} (w : Rep k F) (g : G)
    (h : (r g).val.charpoly = (r' g).val.charpoly) : (tn r w g).val.charpoly = (tn r' w g).val.charpoly := by
  show (Matrix.reindex finProdFinEquiv finProdFinEquiv ((r g).val ⊗ₖ (w g).val)).charpoly =
    (Matrix.reindex finProdFinEquiv finProdFinEquiv ((r' g).val ⊗ₖ (w g).val)).charpoly
  rw [Matrix.charpoly_reindex, Matrix.charpoly_reindex, kron_swap, kron_swap (r' g).val, Matrix.charpoly_reindex,
    Matrix.charpoly_reindex]
  exact WeightFamilyOverP.KroneckerCharpolyDeterminant.charpoly_kronecker_congr _ h

theorem congruent_tensor {K : Fld} {m k : ℕ} {r r' : Rep m (Ol p)} {s s' : Rep k (Ol p)} (h1 : Cong K r r') (h2 : Cong K s s') :
    Cong K (tn r s) (tn r' s') := fun g hg => by
  rw [reduction_tensor, reduction_tensor, charpoly_tensorRep_congr_left _ g (h1 g hg), charpoly_tensorRep_congr_right _ g (h2 g hg)]

theorem cong_symm {K : Fld} {m : ℕ} {r r' : Rep m (Ol p)} (h : Cong K r r') : Cong K r' r :=
  fun g hg => (h g hg).symm

theorem cong_trans {K : Fld} {m : ℕ} {r r' r'' : Rep m (Ol p)} (h : Cong K r r') (h' : Cong K r' r'') :
    Cong K r r'' := fun g hg => (h g hg).trans (h' g hg)

theorem res_one {θ : G → (Ol p)ˣ} {g : G} (h : red (c1 θ) g = 1) : residue (Ol p) (θ g : Ol p) = 1 := by
  have e := congrArg (fun x : GL (Fin 1) (kl p) => x.val 0 0) h
  simpa [red, c1, TensorProductLifting.diagonalCharacters_val₂] using e

theorem red_tw {d : ℕ} (X : Rep d (Ol p)) (θ : G → (Ol p)ˣ) {g : G} (h : red (c1 θ) g = 1) :
    red (TensorProductLifting.tw X θ) g = red X g := by
  have h1 := res_one h
  have h' : Matrix.GeneralLinearGroup.map (residue (Ol p)) (TensorProductLifting.dg (fun _ : Fin d => θ) g) = 1 := by
    rw [TensorProductLifting.map_diagonalCharacters, TensorProductLifting.diagonalCharacters_eq_one_iff]
    intro j
    ext
    simp [h1]
  show Matrix.GeneralLinearGroup.map (residue (Ol p)) (TensorProductLifting.dg (fun _ : Fin d => θ) g * X g) = _
  rw [map_mul, h', one_mul]
  rfl

theorem red_eq_of_residue_eq_one {s D : ℕ} {H : Subgroup G} {θ θ' : G → (Ol p)ˣ} {Y : Fin s → Rep 2 (Ol p)} {k : Fin s → ℕ}
    {e : Fin D ≃ ∀ t, Fin (k t + 1)} {Z Z' : Rep D (Ol p)} (h : IsPrd H θ Y k e Z) (h' : IsPrd H θ' Y k e Z') {g : G}
    (hg : g ∈ H) (h1 : residue (Ol p) (θ g : Ol p) = 1) (h2 : residue (Ol p) (θ' g : Ol p) = 1) : red Z g = red Z' g := by
  ext u v
  show residue (Ol p) ((Z g).val u v) = residue (Ol p) ((Z' g).val u v)
  rw [h g hg u v, h' g hg u v, map_mul, map_mul, h1, h2]

end ResidualTensorTwist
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

namespace PairCongruenceProof
open InducedPairSetup ResidualTensorTwist

theorem ioCong_holds : CrystallineInducedCongruence := by
  intro p n _ ι K Y Y' μ r D L M _ σ κ J _ e τ Q _ _ _ k ρ Z B S pr
  obtain ⟨hi, hrep, hZ, hZr, hBi, hBr⟩ := pr
  have hF : ((M ⊔ Q.L₁ : Fld) ⊔ Q.L₂ : Fld) = M ⊔ Q.L₂ := by rw [sup_assoc, sup_eq_right.2 S.le₂]
  have tl := S.inn.sharedTransfer
  obtain ⟨α, hα⟩ := S.sd
  have rA : IsRep (Gal Q.L₂) Q.A := hα.aut.att.1
  have hG : Gal Q.L₂ ≤ Gal Q.L₁ := CharactersWithLocalConditions.Gal_anti S.le₂
  have hA0 : Cong Q.L₂ (tn Q.ρ₀ Q.A) (tn Q.B₀ Q.A) :=
    (tl.auxiliaryHypothesis₃ p _ _ Q.L₂ Q.ρ₀ Q.B₀ Q.A S.fr₂.splitFieldPair₃.fdL (S.ρ₀.2.mono hG) (S.B₀.2.mono hG) rA).2.2.2.2 Q.L₁ Q.Mr S.le₂
      S.ρ₀.2 S.B₀.2 S.ab S.mr.2
  have hK : K ≤ M ⊔ Q.L₁ := tl.avoidFieldsTransfer.2.2.2.1 K (M ⊔ Q.L₁) Y S.fr₁.extM
  have rr : IsRep (Gal (M ⊔ Q.L₁)) r := S.hr.rep.mono (CharactersWithLocalConditions.Gal_anti hK)
  have rZ₁ : IsRep (Gal (M ⊔ Q.L₁)) (tn r Q.X₀) :=
    (tl.auxiliaryHypothesis₃ p n Q.d (M ⊔ Q.L₁) r r Q.X₀ S.fr₁.splitFieldPair₃.fdM rr rr S.repX).1
  have cosetRepresentatives : IsCosetRepresentativeSystem Q.L₂ ((M ⊔ Q.L₁ : Fld) ⊔ Q.L₂) Q.σ₂ := by
    rw [hF]
    exact S.fr₂.splitFieldPair₃.cosetRepresentatives
  have cρ : Cong Q.L₂ ρ Q.ρ₀ := by
    have il := S.inn.indL tl.win.basic tl.win.hodge tl.brG tl.relT p (D.c * (n * Q.d)) (n * Q.d) Q.L₁ (M ⊔ Q.L₁)
      (Fin D.c) Q.σ₁ D.B₀ Q.eN (tn r Q.X₀) S.fr₁.splitFieldPair₃ rZ₁
    refine (il.2 Q.ρ₀ S.ρ₀.1 S.ρ₀.2).2.2.2.2 Q.L₂ Q.σ₂ (tn r (xTw Q k)) ρ S.le₂ cosetRepresentatives S.s₂ (fun g hg => ?_) ?_
    · rw [hF] at hg
      have e1 := red_tw Q.X₀ (D.φ k) (S.fr₂.chf.red k g hg)
      rw [reduction_tensor, reduction_tensor]
      unfold tn xTw
      rw [e1]
    · rw [hF]
      exact hi
  have cB : Cong Q.L₂ B Q.B₀ := by
    have il := S.inn.indL tl.win.basic tl.win.hodge tl.brG tl.relT p (D.c * (n * Q.d)) (n * Q.d) Q.L₁ (M ⊔ Q.L₁)
      (Fin D.c) Q.σ₁ D.B₀ Q.eN Q.Z₀ S.fr₁.splitFieldPair₃ S.Z₀.2
    refine (il.2 Q.B₀ S.B₀.1 S.B₀.2).2.2.2.2 Q.L₂ Q.σ₂ Z B S.le₂ cosetRepresentatives S.s₂ (fun g hg => ?_) ?_
    · rw [hF] at hg
      have hZ₀ : IsPrd (Gal (M ⊔ Q.L₂)) (D.φ 0) D.Yb (kb n D.s) Q.eZ Q.Z₀ :=
        fun g' hg' => S.Z₀.1 g' (CharactersWithLocalConditions.Gal_anti (sup_le_sup_left S.le₂ M) hg')
      refine red_eq_of_residue_eq_one hZ hZ₀ hg (res_one (S.fr₂.chf.red k g hg)) ?_
      rw [S.fr₂.chf.zero g hg]
      simp
    · rw [hF]
      exact hBi
  exact cong_trans (congruent_tensor cρ fun g _ => rfl) (cong_trans hA0 (congruent_tensor (cong_symm cB) fun g _ => rfl))

end PairCongruenceProof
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

namespace WeightSpread

theorem gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := IntermediateField.fixingSubgroup_le h

theorem rep_mono {p m : ℕ} [Fact p.Prime] {k k' : Fld} (h : k ≤ k') {ρ : Rep m (Ol p)} (hr : IsRep (Gal k) ρ) :
    IsRep (Gal k') ρ :=
  ⟨fun a ha b hb => hr.1 a (gal_anti h ha) b (gal_anti h hb), hr.2.mono fun _ hx => gal_anti h hx⟩

theorem unr_mono {p m : ℕ} [Fact p.Prime] {k k' : Fld} (h : k ≤ k') {ρ : Rep m (Ol p)} (hr : AutomorphyLifting.UnrAe k ρ) :
    AutomorphyLifting.UnrAe k' ρ := by
  obtain ⟨B, hB⟩ := hr
  exact ⟨B, fun P hP hO g hg => hB P hP hO g ⟨hg.1, gal_anti h hg.2⟩⟩

theorem nf_sup (M L : Fld) [NumberField M] (h : FiniteDimensional ℚ L) : NumberField (M ⊔ L : Fld) := by
  have : FiniteDimensional ℚ M := NumberField.to_finiteDimensional
  exact { to_charZero := inferInstance, to_finiteDimensional := inferInstance }

theorem card_pi_fin_exponents (n s : ℕ) (hn : 1 ≤ n) :
    Fintype.card (∀ t : Fin (s + 1), Fin (kb n s t + 1)) = n * ∏ t, (kw s t + 1) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_succ]
  simp only [kb, Fin.cons_zero, Fin.cons_succ]
  rw [Nat.sub_add_cancel hn]

theorem exists_add_of_mem_sumset {s t : Multiset ℤ} {x : ℤ} (h : x ∈ multisetSumset s t) : ∃ a ∈ s, ∃ b ∈ t, x = a + b := by
  simp only [multisetSumset, Multiset.mem_bind, Multiset.mem_map] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨a, ha, b, hb, rfl⟩

theorem exists_bound_productWeights (p n : ℕ) [Fact p.Prime] (D : CrystallineFrameParameters p) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ (Q : InducedPairSetup.CrystallineInductionData p n D) j, ∀ x ∈ InducedPairSetup.muZ Q 0 j, |x| ≤ C := by
  refine ⟨∑ a : (∀ t : Fin (D.s + 1), Fin (kb n D.s t + 1)),
    |∑ t, (((kb n D.s t : ℤ) - ((a t : ℕ) : ℤ)) * D.ab t + ((a t : ℕ) : ℤ) * D.bb t)|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun Q j x hx => ?_⟩
  simp only [InducedPairSetup.muZ, symPowerProductWeights₂, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hx
  obtain ⟨a, rfl⟩ := hx
  simp only [Nat.cast_zero, zero_mul, zero_add]
  exact Finset.single_le_sum (f := fun a : (∀ t : Fin (D.s + 1), Fin (kb n D.s t + 1)) =>
    |∑ t, (((kb n D.s t : ℤ) - ((a t : ℕ) : ℤ)) * D.ab t + ((a t : ℕ) : ℤ) * D.bb t)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

theorem abs_sub_le_two_mul {x y C : ℤ} (hx : |x| ≤ C) (hy : |y| ≤ C) : |x - y| ≤ 2 * C := by
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem abs_add_sub_add_le₂ (a b a' b' : ℤ) : |a + b - (a' + b')| ≤ |a - a'| + |b - b'| := by
  have : a + b - (a' + b') = (a - a') + (b - b') := by ring
  rw [this]; exact abs_add_le _ _

end WeightSpread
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

namespace PairFieldConstruction
open InducedPairSetup WeightSpread

variable {p n : ℕ} [Fact p.Prime]

theorem frame_congr {ι : Ql p ≃+* ℂ} {K Y : Fld} {r : Rep n (Ol p)} {D : CrystallineFrameParameters p} {L A B : Fld} {σ : Fin D.c → G}
    (h : A = B) [NumberField A] [NumberField B] (hf : Frame ι K Y r D L A σ) : Frame ι K Y r D L B σ := by
  subst h; exact hf

theorem upto_ex (i : In) (fu : FrUp) {ι : Ql p ≃+* ℂ} {K Y : Fld} {r : Rep n (Ol p)} {D : CrystallineFrameParameters p} {M L₂ : Fld}
    [NumberField M] [NumberField (M ⊔ L₂ : Fld)] {σ₂ : Fin D.c → G} (hr : IsRep (Gal K) r)
    (hY : FiniteDimensional ℚ Y) (fr₂ : Frame ι K Y r D L₂ (M ⊔ L₂) σ₂) (Y' : Fld) (hY' : FiniteDimensional ℚ Y') :
    ∃ Yp : Fld, IsAvoidField L₂ Yp ∧ Y' ≤ Yp ∧ InducedPairPreparation.UpTo ι K Y r D M L₂ Yp σ₂ := by
  have kit := i.sharedTransfer.avoidFieldsTransfer
  obtain ⟨Z, hZ, -, -, hup⟩ := fu p n ι K Y r D L₂ (M ⊔ L₂) σ₂ hr hY fr₂
  have : FiniteDimensional ℚ Z := hZ.fin
  obtain ⟨Yp, hYp, hle⟩ := kit.1 L₂ (Z ⊔ Y') fr₂.splitFieldPair₃.fdL inferInstance
  refine ⟨Yp, hYp, le_sup_right.trans hle, fun Y'' L₃ inst hY'' hext => ?_⟩
  have hL : L₂ ≤ L₃ := kit.2.2.2.1 _ _ _ hext
  have heq : M ⊔ L₂ ⊔ L₃ = M ⊔ L₃ := by rw [sup_assoc, sup_eq_right.2 hL]
  have : NumberField (M ⊔ L₂ ⊔ L₃ : Fld) := heq ▸ inst
  obtain ⟨σ₃, hs, hf⟩ := hup Y'' L₃ ((le_sup_left.trans hle).trans hY'') hext
  exact ⟨σ₃, fun i => gal_anti le_sup_left (hs i), frame_congr heq hf⟩

theorem inducedPairFieldsExist_holds : InducedPairFieldsExist := by
  intro i fu xl p n hp ι K Y Y' μ r D L M hM σ κ J hJ e τ hr fr av ht
  have kit := i.sharedTransfer.avoidFieldsTransfer
  obtain ⟨Cμ, hCμ0, hCμ⟩ := WeightBoundRestriction.mu_bd i hr
  have hKM : K ≤ M := kit.2.2.2.1 _ _ _ fr.extM
  let e' : Option J → ℕ := fun o => Option.elim o n e
  let τ' : ∀ o, Rep (e' o) (Ol p) := fun o => match o with
    | none => r
    | some l => τ l
  have hτ' : ∀ o, IsRep (Gal M) (τ' o) ∧ AutomorphyLifting.UnrAe M (τ' o) := by
    rintro (_ | l)
    · exact ⟨rep_mono hKM hr.rep, unr_mono hKM hr.unr⟩
    · exact ht l
  obtain ⟨L₁, hN1, σ₁, d, X, u, ν, e₁, s₁, fr₁, hd, xp⟩ :=
    xl p n ι K Y Y' r D L M σ (|κ| + 2 * Cμ) (Option J) e' τ' hr.rep hr.fin fr av hτ'
  have fdL1 : FiniteDimensional ℚ L₁ := fr₁.splitFieldPair₃.fdL.1.fd
  have fdM1 : FiniteDimensional ℚ (M ⊔ L₁ : Fld) := NumberField.to_finiteDimensional
  have hKM1 : K ≤ M ⊔ L₁ := kit.2.2.2.1 _ _ _ fr₁.extM
  have hrM1 : IsRep (Gal (M ⊔ L₁)) r := rep_mono hKM1 hr.rep
  obtain ⟨α, ha, -⟩ := xp.aut
  have repX : IsRep (Gal (M ⊔ L₁)) X := ha.att.1
  have htn := (i.sharedTransfer.auxiliaryHypothesis₃ p n d (M ⊔ L₁) r r X fr₁.splitFieldPair₃.fdM hrM1 hrM1 repX).1
  let eN : Fin (D.c * (n * d)) ≃ Fin D.c × Fin (n * d) := finProdFinEquiv.symm
  have hcard : Fintype.card (∀ t : Fin (D.s + 1), Fin (kb n D.s t + 1)) = n * d := by
    rw [card_pi_fin_exponents n D.s (by have := hr.one; omega), hd]
  let eZ : Fin (n * d) ≃ ∀ t : Fin (D.s + 1), Fin (kb n D.s t + 1) := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨ρ₀, hρ₀, hρr⟩ := (i.indL i.sharedTransfer.win.basic i.sharedTransfer.win.hodge i.sharedTransfer.brG i.sharedTransfer.relT p (D.c * (n * d)) (n * d)
    L₁ (M ⊔ L₁) (Fin D.c) σ₁ D.B₀ eN (tn r X) fr₁.splitFieldPair₃ htn).1
  obtain ⟨χ, hχ, -⟩ := fr₁.chf.aut 0
  have hYb : ∀ t, IsRep (Gal (M ⊔ L₁)) (D.Yb t) := fun t => by
    obtain ⟨π, hπ⟩ := (fr₁.blk t).2
    exact hπ.aut.att.1
  obtain ⟨⟨Z₀, hZ₀, hZr, B₀, hB₀, hBr⟩, -⟩ := i.repC p (D.s + 1) (n * d) (D.c * (n * d)) D.c L₁ (M ⊔ L₁) (Fin D.c) σ₁
    (D.φ 0) D.Yb (kb n D.s) eZ eN σ₁ fdL1 le_sup_right fdM1 fr₁.splitFieldPair₃.cosetRepresentatives hχ.att.1 hYb
  obtain ⟨M₁, hM₁, k₁⟩ := kit.2.2.2.2.2.2.2.2.1 p _ L₁ ρ₀ fr₁.splitFieldPair₃.fdL hρr
  obtain ⟨M₂, hM₂, k₂⟩ := kit.2.2.2.2.2.2.2.2.1 p _ L₁ B₀ fr₁.splitFieldPair₃.fdL hBr
  have : FiniteDimensional ℚ M₁ := hM₁.fin
  have : FiniteDimensional ℚ M₂ := hM₂.fin
  obtain ⟨Mr, hMr, hMle⟩ := kit.1 L₁ (M₁ ⊔ M₂) fr₁.splitFieldPair₃.fdL inferInstance
  obtain ⟨Z₁, hZ₁, -, -, hup1⟩ := fu p n ι K Y r D L₁ (M ⊔ L₁) σ₁ hr.rep hr.fin fr₁
  have : FiniteDimensional ℚ Z₁ := hZ₁.fin
  have : FiniteDimensional ℚ Y' := av.fin
  obtain ⟨Ys, hYs, hYsle⟩ := kit.1 L₁ (Z₁ ⊔ Y') fr₁.splitFieldPair₃.fdL inferInstance
  obtain ⟨Cν, hCν⟩ := kit.2.2.2.2.2.2.2.2.2 p d (M ⊔ L₁) ι u ν X α ha
  obtain ⟨Cz, hCz0, hCz⟩ := exists_bound_productWeights p n D
  obtain ⟨m, L₂, hN2, α₂, A, νA, hm, ext12, sda, gap, absb⟩ := i.seed p ι L₁ Mr Ys
    (2 * (D.c * (n * d)) + 1 + (n * d + 1) + (d + 1) + ∑ l, (e l * d + 1)) (|κ| + |Cν| + 2 * Cμ + 2 * Cz + 1)
    (fun m => AutomorphyLifting.E.hf (D.c * (n * d) * m) - crystallineExponentSum n D) fr₁.splitFieldPair₃.fdL fr₁.splitFieldPair₃.mu hMr hYs
  have le₂ : L₁ ≤ L₂ := kit.2.2.2.1 _ _ _ ext12
  have e₂ : Ext L L₂ Y' := kit.2.1 L L₁ L₂ Y' Ys e₁ ext12 (le_sup_right.trans hYsle)
  have fd₂ : FiniteDimensional ℚ L₂ := ext12.fd.1.fd
  have hN3 : NumberField (M ⊔ L₂ : Fld) := nf_sup M L₂ fd₂
  have heq : M ⊔ L₁ ⊔ L₂ = M ⊔ L₂ := by rw [sup_assoc, sup_eq_right.2 le₂]
  have : NumberField (M ⊔ L₁ ⊔ L₂ : Fld) := heq ▸ hN3
  obtain ⟨σ₂, s₂, fr₂'⟩ := hup1 Ys L₂ (le_sup_left.trans hYsle) ext12
  have fr₂ : Frame ι K Y r D L₂ (M ⊔ L₂) σ₂ := frame_congr heq fr₂'
  obtain ⟨Yp, hYp, hY'p, hupto⟩ := upto_ex i fu hr.rep hr.fin fr₂ Y' av.fin
  have hsum : ∀ l, e l * d + 1 ≤ ∑ l, (e l * d + 1) := fun l =>
    Finset.single_le_sum (f := fun l => e l * d + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  have mb : 2 * (D.c * (n * d)) + 1 < m ∧ n * d + 1 < m ∧ d + 1 < m ∧ ∀ l, e l * d + 1 < m :=
    ⟨by omega, by omega, by omega, fun l => by have := hsum l; omega⟩
  refine ⟨⟨L₁, σ₁, L₂, σ₂, d, X, u, ν, |κ| + 2 * Cμ, m, A, νA, |κ| + |Cν| + 2 * Cμ + 2 * Cz + 1, Yp, Mr, eZ, eN,
    ρ₀, Z₀, B₀⟩, hN1, hN2, hN3, ?_, hupto⟩
  exact {
    inn := i, fu := fu, hr := hr, fr := fr, av := av, ht := ht, e₁ := e₁, s₁ := s₁, fr₁ := fr₁, dX := hd
    xp := ⟨xp.aut, xp.pcr, xp.str, xp.gap, xp.jw,
      fun l => xp.free (some l)⟩
    repX := repX, rX := ha.reg, freeR := xp.free none
    κ₁ := ⟨by linarith [le_abs_self κ], fun j x hx y hy => by
      linarith [abs_sub_le_two_mul (hCμ j x hx) (hCμ j y hy), abs_nonneg κ]⟩
    ρ₀ := ⟨hρ₀, hρr⟩, Z₀ := ⟨hZ₀, hZr⟩, B₀ := ⟨hB₀, hBr⟩
    mr := ⟨hMr, fun g hg => ⟨k₁ g (gal_anti (le_sup_left.trans hMle) hg), k₂ g (gal_anti (le_sup_right.trans hMle) hg)⟩⟩
    e₂ := e₂, le₂ := le₂, fd₂ := fd₂, s₂ := s₂, fr₂ := fr₂
    mb := mb
    sd := ⟨α₂, sda⟩, gA := gap, rA := fun j => (sda.aut.reg j).1
    κ₂ := fun j => ⟨fun x hx y hy => by linarith [hCν j x hx y hy, le_abs_self Cν, abs_nonneg Cν],
      fun x hx y hy => by
        obtain ⟨a, ha', b, hb, rfl⟩ := exists_add_of_mem_sumset hx
        obtain ⟨a', ha'', b', hb', rfl⟩ := exists_add_of_mem_sumset hy
        linarith [abs_add_sub_add_le₂ a b a' b', abs_sub_le_two_mul (hCμ j a ha') (hCμ j a' ha''), hCν j b hb b' hb', le_abs_self Cν,
          abs_nonneg κ],
      fun x hx y hy => by linarith [abs_sub_le_two_mul (hCz _ j x hx) (hCz _ j y hy), abs_nonneg Cν, hCμ0]⟩
    ab := absb, yp := ⟨hYp, hY'p⟩ }

end PairFieldConstruction
end DeRhamReciprocity.N
end
end
