import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.LocalStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.PolynomialTruncation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Untensoring
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.IntegralCharacterWeights
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.ShapeCharacter
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Substatements
section

open scoped Pointwise Classical

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.WeightGridClusters

theorem grid_eq (m t b : ℕ) (te sg u : ℤ) (hs : sg = 1 ∨ sg = -1) :
    (((Multiset.range m).map fun l : ℕ => 2 * (l : ℤ) - (m - 1)) ×ˢ ({-1, 1} : Multiset ℤ)).map
      (fun q : ℤ × ℤ => u + ((t * b : ℕ) : ℤ) * q.1 + te * q.2) =
    (SemistableCompatibility.grid m (2 * t * b) (te * sg - ((t * b : ℕ) : ℤ) * (m - 1)) (-(te * sg) - ((t * b : ℕ) : ℤ) * (m - 1))).map
      (· + u) := by
  rcases hs with rfl | rfl
  all_goals (
    simp only [SemistableCompatibility.grid, PolarisedDeformation.multisetSumset, SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
    refine Multiset.bind_congr fun l _ => ?_
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Function.comp]
    push_cast
    rw [← Multiset.singleton_add, ← Multiset.singleton_add])
  · rw [add_comm]; congr 2 <;> ring
  · congr 2 <;> ring

theorem mem_prod {m : ℕ} {q : ℤ × ℤ}
    (h : q ∈ ((Multiset.range m).map fun l : ℕ => 2 * (l : ℤ) - (m - 1)) ×ˢ ({-1, 1} : Multiset ℤ)) :
    (q.2 = -1 ∨ q.2 = 1) ∧ -((m : ℤ) - 1) ≤ q.1 ∧ q.1 ≤ (m : ℤ) - 1 := by
  obtain ⟨h1, h2⟩ := Multiset.mem_product.1 h
  obtain ⟨l, hl, e⟩ := Multiset.mem_map.1 h1
  have hl' : (l : ℤ) < m := by exact_mod_cast Multiset.mem_range.1 hl
  refine ⟨by simpa using h2, ?_, ?_⟩ <;> · rw [← e]; omega

theorem ex_prod {m : ℕ} (hm : 0 < m) (d : ℤ) (hd : d = -1 ∨ d = 1) :
    (-((m : ℤ) - 1), d) ∈ ((Multiset.range m).map fun l : ℕ => 2 * (l : ℤ) - (m - 1)) ×ˢ ({-1, 1} : Multiset ℤ) := by
  refine Multiset.mem_product.2 ⟨Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 hm, by simp⟩, ?_⟩
  rcases hd with rfl | rfl <;> simp

theorem grid_cluster_lt (t b e m : ℕ) (ht : 0 < t) (hbe : b * m < e) (u gx gy : ℤ)
    (hx : -((m : ℤ) - 1) ≤ gx ∧ gx ≤ (m : ℤ) - 1) (hy : -((m : ℤ) - 1) ≤ gy ∧ gy ≤ (m : ℤ) - 1) :
    u + ((t * b : ℕ) : ℤ) * gx + ((t * e : ℕ) : ℤ) * (-1) < u + ((t * b : ℕ) : ℤ) * gy + ((t * e : ℕ) : ℤ) * 1 := by
  push_cast
  have h1 : (b : ℤ) * m < e := by exact_mod_cast hbe
  have h2 : (0 : ℤ) < t := by exact_mod_cast ht
  have h3 : (0 : ℤ) ≤ b := by positivity
  have h4 : (b : ℤ) * (gx - gy) ≤ b * (2 * ((m : ℤ) - 1)) := mul_le_mul_of_nonneg_left (by linarith) h3
  nlinarith

theorem gap (te sg T : ℤ) (hs : sg = 1 ∨ sg = -1) (hte : 0 ≤ te) :
    |(-(te * sg) - T) - (te * sg - T)| = 2 * te := by
  rcases hs with rfl | rfl
  · rw [show -(te * 1) - T - (te * 1 - T) = -(2 * te) by ring, abs_neg, abs_of_nonneg (by linarith)]
  · rw [show -(te * -1) - T - (te * -1 - T) = 2 * te by ring, abs_of_nonneg (by linarith)]

end DeRhamReciprocity.DeRhamPotentialAutomorphy.WeightGridClusters
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
namespace WeightClusterLocalForm
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F
open DeRhamWeightShiftStatements LocalPairStatements DeRhamStepExistence

theorem main : LocalCharactersAndGrid := by
  intro p c N m _ ι L M₁ M _ σ₁ σ₂ B₀ bu bg bd t θ X X' A ν ν' νA hS P j hP hp hj uP huP a b e hbe
  have hL := PadicHodge.local_admissibility_laws p
  have hQ : ∀ x, ((prG σ₁ σ₂ x)⁻¹ • P).IsMaximal ∧ (p : Zb) ∈ (prG σ₁ σ₂ x)⁻¹ • P := fun x =>
    HodgeTateCharacterPullback.isMaximal_inv_smul_and_mem P hP hp _
  have hjQ : ∀ x, PadicHodge.Ind (j.comp (prG σ₁ σ₂ x : Qb →+* Qb)) ((prG σ₁ σ₂ x)⁻¹ • P) := fun x =>
    PadicHodge.Ind.smul (by rw [smul_smul, mul_inv_cancel, one_smul]; exact hj)
  choose K hMK hfK hcK using fun x => ((hS.ch.pcr a b e) _ (hQ x).1 (hQ x).2).1
  have hdR := fun x => ((hS.ch.pcr a b e) _ (hQ x).1 (hQ x).2).2
  have hN : 0 < 2 * (c * N) := by have := hS.c0; have := hS.n0; positivity
  let x0 : Fin c × Fin (2 * (c * N)) := (⟨0, hS.c0⟩, ⟨0, hN⟩)
  obtain ⟨K0, hMK0, hfK0, hcK0⟩ := ((hS.ch.pcr 0 0 e) _ (hQ x0).1 (hQ x0).2).1
  have hdR0 := ((hS.ch.pcr 0 0 e) _ (hQ x0).1 (hQ x0).2).2
  let H₂ : Subgroup (PadicHodge.Γ p) := PadicHodge.localGaloisComap (j.comp (prG σ₁ σ₂ x0 : Qb →+* Qb)) K0 ((prG σ₁ σ₂ x0)⁻¹ • P) ⊓
    ⨅ x, PadicHodge.localGaloisComap (j.comp (prG σ₁ σ₂ x : Qb →+* Qb)) (K x) ((prG σ₁ σ₂ x)⁻¹ • P)
  have ho : IsOpen (H₂ : Set (PadicHodge.Γ p)) := by
    simp only [H₂, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (@LarsenPink.isOpen_localGaloisSubgroup _ _ _ _ (hjQ x0) K0 hfK0).inter
      (isOpen_iInter_of_finite fun x => @LarsenPink.isOpen_localGaloisSubgroup _ _ _ _ (hjQ x) (K x) (hfK x))
  obtain ⟨u, hu, hloc, j₁, j₂, hj₁, hj₂, hflip⟩ := hS.wt.loc P hP hp
  have hut : ∀ i, uP i = u i := fun i => (huP i x0.2).symm.trans ((hloc j hj i).1 x0.2)
  obtain ⟨γ₁, e₁⟩ := LarsenPink.exists_gal hP hj hj₁
  obtain ⟨γ₂, e₂⟩ := LarsenPink.exists_gal hP hj hj₂
  have e₁' : (γ₁ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j = j₁ := RingHom.ext e₁
  have e₂' : (γ₂ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j = j₂ := RingHom.ext e₂
  let sg : PadicHodge.Γ p → ℤ := fun γ => bd (((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j).comp (prG σ₁ σ₂ x0 : Qb →+* Qb))
  have hsg : ∀ γ, sg γ = 1 ∨ sg γ = -1 := fun γ => by
    have hm := (hloc _ (LarsenPink.Ind.gal hj γ) x0.1).2
    have h1 := WeightGridClusters.mem_prod (hm ▸ Multiset.mem_map_of_mem (fun y =>
      (bg ((((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j)).comp (prG σ₁ σ₂ (x0.1, y) : Qb →+* Qb)),
       bd ((((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j)).comp (prG σ₁ σ₂ (x0.1, y) : Qb →+* Qb))))
      (Finset.mem_univ_val x0.2))
    exact h1.1.symm
  have hte : (0 : ℤ) < ((t * e : ℕ) : ℤ) := by
    have := hS.ch.pos
    have : 0 < e := by omega
    positivity
  have hs₂ : sg γ₂ = -sg γ₁ := by
    simp only [sg, e₁', e₂']; exact hflip x0
  refine ⟨H₂, fun i y => PadicHodge.pullbackCharacter₂ (j.comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) (θ a b e),
    fun i y γ => ((t * a : ℕ) : ℤ) * bu (((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j).comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) +
      ((t * b : ℕ) : ℤ) * bg (((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j).comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)) +
      ((t * e : ℕ) : ℤ) * bd (((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j).comp (prG σ₁ σ₂ (i, y) : Qb →+* Qb)),
    fun γ => ((t * e : ℕ) : ℤ) * sg γ - ((t * b : ℕ) : ℤ) * (((c * N : ℕ) : ℤ) - 1),
    fun γ => -(((t * e : ℕ) : ℤ) * sg γ) - ((t * b : ℕ) : ℤ) * (((c * N : ℕ) : ℤ) - 1),
    fun g => PadicHodge.pullbackCharacter₂ (j.comp (prG σ₁ σ₂ x0 : Qb →+* Qb)) (θ 0 0 e) g *
      PadicHodge.epsL g ^ (((t * b : ℕ) : ℤ) * (((c * N : ℕ) : ℤ) - 1)),
    fun g => PadicHodge.pullbackCharacter₂ (j.comp (prG σ₁ σ₂ x0 : Qb →+* Qb)) (fun s => (θ 0 0 e s)⁻¹) g *
      PadicHodge.epsL g ^ (((t * b : ℕ) : ℤ) * (((c * N : ℕ) : ℤ) - 1)),
    ho, fun i y γ _ => (congrFun (PadicHodge.pullback_diagonal _ _) γ).symm,
    fun γ => WeightGridClusters.gap _ _ _ (hsg γ) hte.le, ?_, ?_, ?_⟩
  · rcases hsg γ₁ with h | h
    · refine ⟨γ₂, γ₁, ?_, ?_⟩ <;> simp only [hs₂, h] <;> linarith
    · refine ⟨γ₁, γ₂, ?_, ?_⟩ <;> simp only [hs₂, h] <;> linarith
  · intro w γ
    have hl := hloc _ (LarsenPink.Ind.gal hj γ) w
    rw [hut w, ← WeightGridClusters.grid_eq (c * N) t b ((t * e : ℕ) : ℤ) (sg γ) (((t * a : ℕ) : ℤ) * u w) (hsg γ), ← hl.2,
      Multiset.map_map]
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [Function.comp, hl.1 y]
  · intro H' hle hoH
    have hx : ∀ x, H' ≤ PadicHodge.localGaloisComap (j.comp (prG σ₁ σ₂ x : Qb →+* Qb)) (K x) ((prG σ₁ σ₂ x)⁻¹ • P) := fun x =>
      hle.trans (inf_le_right.trans (iInf_le _ x))
    have h0 : H' ≤ PadicHodge.localGaloisComap (j.comp (prG σ₁ σ₂ x0 : Qb →+* Qb)) K0 ((prG σ₁ σ₂ x0)⁻¹ • P) := hle.trans inf_le_left
    have ch := fun x => HodgeTateCharacterPullback.pullChar hL (hfK x) (hMK x) (hjQ x) (θ a b e) (hcK x) (hdR x) hoH (hx x)
    have ch0 := HodgeTateCharacterPullback.pullChar hL hfK0 hMK0 (hjQ x0) (θ 0 0 e) hcK0 hdR0 hoH h0
    have w0 : ∀ γ, PadicHodge.HasHT H' (PadicHodge.dgL fun _ : Fin 1 => PadicHodge.pullbackCharacter₂ (j.comp (prG σ₁ σ₂ x0 : Qb →+* Qb)) (θ 0 0 e)) γ
        {((t * e : ℕ) : ℤ) * sg γ} := fun γ => by
      convert ch0.2.2.2 γ using 2
      simp only [sg, Nat.mul_zero, Nat.cast_zero, zero_mul, zero_add]
      rfl
    have c₁ := HodgeTateCharacterPullback.twChar hL (((t * b : ℕ) : ℤ) * (((c * N : ℕ) : ℤ) - 1)) ch0.1 ch0.2.1 w0
    have d₂ := HodgeTateCharacterPullback.dualChar hL (ψ := PadicHodge.pullbackCharacter₂ (j.comp (prG σ₁ σ₂ x0 : Qb →+* Qb)) fun s => (θ 0 0 e s)⁻¹)
      (fun g => HodgeTateCharacterPullback.pullbackCharacter_inv _ _ g) ch0.1 ch0.2.2.1 w0
    have c₂ := HodgeTateCharacterPullback.twChar hL (((t * b : ℕ) : ℤ) * (((c * N : ℕ) : ℤ) - 1)) d₂.1 (HodgeTateCharacterPullback.integral_pullbackCharacter H' _ _) d₂.2
    refine ⟨fun w => ⟨fun y => ⟨(ch (w, y)).1, (ch (w, y)).2.1, (ch (w, y)).2.2.2⟩, ?_⟩,
      fun γ s hs => ⟨HodgeTateCharacterPullback.ht_inv hL c₁.2.2 γ hs, HodgeTateCharacterPullback.ht_inv hL c₂.2.2 γ hs⟩, c₁, c₂⟩
    have hl1 := hloc j₁ hj₁ w
    have hl2 := hloc j₂ hj₂ w
    have hp1 : ∀ y, _ := fun y => WeightGridClusters.mem_prod (hl1.2 ▸ Multiset.mem_map_of_mem (fun y =>
      (bg (j₁.comp (prG σ₁ σ₂ (w, y) : Qb →+* Qb)), bd (j₁.comp (prG σ₁ σ₂ (w, y) : Qb →+* Qb))))
      (Finset.mem_univ_val y))
    have hp2 : ∀ y, _ := fun y => WeightGridClusters.mem_prod (hl2.2 ▸ Multiset.mem_map_of_mem (fun y =>
      (bg (j₂.comp (prG σ₁ σ₂ (w, y) : Qb →+* Qb)), bd (j₂.comp (prG σ₁ σ₂ (w, y) : Qb →+* Qb))))
      (Finset.mem_univ_val y))
    have hcN : 0 < c * N := by have := hS.c0; have := hS.n0; positivity
    have ex : ∀ d : ℤ, d = -1 ∨ d = 1 → ∃ y, bd (j₁.comp (prG σ₁ σ₂ (w, y) : Qb →+* Qb)) = d := fun d hd => by
      have h := WeightGridClusters.ex_prod hcN d hd
      rw [← hl1.2] at h
      obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 h
      exact ⟨y, congrArg Prod.snd hy⟩
    refine ⟨Finset.univ.filter fun y => bd (j₁.comp (prG σ₁ σ₂ (w, y) : Qb →+* Qb)) = -1, γ₁, γ₂, ?_, ?_, ?_, ?_⟩
    · obtain ⟨y, hy⟩ := ex (-1) (Or.inl rfl)
      exact ⟨y, by simp [hy]⟩
    · obtain ⟨y, hy⟩ := ex 1 (Or.inr rfl)
      exact ⟨y, by simp [hy]⟩
    · intro x hx y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hy' : bd (j₁.comp (prG σ₁ σ₂ (w, y) : Qb →+* Qb)) = 1 := ((hp1 y).1.resolve_left hy)
      simp only [e₁', (hl1.1 x), (hl1.1 y), hx, hy']
      exact WeightGridClusters.grid_cluster_lt t b e (c * N) hS.ch.pos hbe _ _ _ (hp1 x).2 (hp1 y).2
    · intro x hx y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hy' : bd (j₁.comp (prG σ₁ σ₂ (w, y) : Qb →+* Qb)) = 1 := ((hp1 y).1.resolve_left hy)
      have fx := hflip (w, x)
      have fy := hflip (w, y)
      rw [hx] at fx
      rw [hy'] at fy
      simp only [e₂', (hl2.1 x), (hl2.1 y), fx, fy, neg_neg]
      exact WeightGridClusters.grid_cluster_lt t b e (c * N) hS.ch.pos hbe _ _ _ (hp2 y).2 (hp2 x).2

end WeightClusterLocalForm
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamStepExistence

theorem stX2_holds : LocalCharactersAndGrid := DeRhamReciprocity.DeRhamPotentialAutomorphy.WeightClusterLocalForm.main

end DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamStepExistence

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open DeRhamExtensionStep DeRhamLocalMovePreorder
namespace DeRhamAuxiliaryIteration
variable {p : ℕ} [Fact p.Prime]

def GridPartialFactorCondition (ι : Ql p ≃+* ℂ) {n : ℕ} (K Y Y' : Fld) (r : Rep n (Ol p)) (D : DeRhamFrameParameters p n) (L M₁ M : Fld) (σ₁ : Fin D.c → G)
    (σ₂ : Fin (2 * (D.c * D.rk)) → G) (κ : ℤ) {J : Type} {e : J → ℕ} (τ : ∀ l, Rep (e l) (Ol p)) (m : ℕ)
    (tf : Fin m → Fin D.s) (k : Fin m → ℕ) : Prop :=
  ∃ (L₁ : Fld) (_ : NumberField (M₁ ⊔ L₁ : Fld)) (_ : NumberField (M ⊔ L₁ : Fld)) (σ₁' : Fin D.c → G)
    (σ₂' : Fin (2 * (D.c * D.rk)) → G) (d : ℕ) (X : Rep d (Ol p)) (u : ℤ) (ν : Multiset ℤ) (C : ℤ),
    ((L₁ = L ∧ m = 0) ∨ Ext L L₁ Y') ∧ RepresentativesMovedUp M₁ M σ₁ σ₁' σ₂ σ₂' ∧ Frame ι K Y r D L₁ (M₁ ⊔ L₁) (M ⊔ L₁) σ₁' σ₂' ∧
    d = ∏ t, (k t + 1) ∧ DeRhamInductionInvariant ι (M₁ ⊔ L₁) (M ⊔ L₁) X u ν (wz (fun t => D.Uw (tf t)) k) κ C τ ∧ AreUnramifiedDeRhamReps (M ⊔ L₁) τ

theorem st_zero (hI : In) (hB : DeRhamInductionBase) {n : ℕ} {ι : Ql p ≃+* ℂ} {K Y Y' : Fld} {r : Rep n (Ol p)} {D : DeRhamFrameParameters p n}
    {L M₁ M : Fld} [NumberField M₁] [NumberField M] {σ₁ σ₂} {κ : ℤ} {J : Type} [Fintype J] {e : J → ℕ}
    {τ : ∀ l, Rep (e l) (Ol p)} (hF : Frame ι K Y r D L M₁ M σ₁ σ₂) (hτ : AreUnramifiedDeRhamReps M τ)
    (tf : Fin 0 → Fin D.s) (k : Fin 0 → ℕ) : GridPartialFactorCondition ι K Y Y' r D L M₁ M σ₁ σ₂ κ τ 0 tf k := by
  have h1 : M₁ ⊔ L = M₁ := sup_eq_left.mpr hF.fl1.gal.1
  have h2 : M ⊔ L = M := sup_eq_left.mpr hF.fl2.gal.1
  have i1 : NumberField (M₁ ⊔ L : Fld) := by rw [h1]; infer_instance
  have i2 : NumberField (M ⊔ L : Fld) := by rw [h2]; infer_instance
  obtain ⟨u, C, hX⟩ := hB hI p n ι K Y r D L M₁ M σ₁ σ₂ κ J e τ hF hτ
  have hw : wz (fun t => D.Uw (tf t)) k = fun _ => {0} := by
    funext Q; simp [wz, characterListProd]
  refine ⟨L, i1, i2, σ₁, σ₂, 1, c1 (fun _ : G => (1 : (Ol p)ˣ)), u, {0}, C, Or.inl ⟨rfl, rfl⟩, mv_refl _ _ _ _,
    frame_eq h1.symm h2.symm hF, by simp, ?_, by rw [h2]; exact hτ⟩
  rw [hw]; exact xi_eq h1.symm h2.symm hX


theorem st_succ (hI : In) (hU : FrUp) (hSF : XStepF) (hSA : XStepA) {n : ℕ} {ι : Ql p ≃+* ℂ} {K Y Y' : Fld}
    {r : Rep n (Ol p)} {D : DeRhamFrameParameters p n} {L M₁ M : Fld} [NumberField M₁] [NumberField M] {σ₁ σ₂} {κ : ℤ} {J : Type}
    [Fintype J] {e : J → ℕ} {τ : ∀ l, Rep (e l) (Ol p)} (hr : IsRep (Gal K) r) (hY : FiniteDimensional ℚ Y)
    (hY' : IsAvoidField L Y') {m : ℕ} (tf : Fin (m + 1) → Fin D.s) (k : Fin (m + 1) → ℕ)
    (h : GridPartialFactorCondition ι K Y Y' r D L M₁ M σ₁ σ₂ κ τ m (Fin.tail tf) (Fin.tail k)) :
    GridPartialFactorCondition ι K Y Y' r D L M₁ M σ₁ σ₂ κ τ (m + 1) tf k := by
  obtain ⟨L₁, i₁, i₁', σ₁', σ₂', d, X, u, ν, C, hL₁, hmv, hF₁, hd, hX, hτ₁⟩ := h
  have hd0 : 0 < d := hd ▸ Finset.prod_pos fun t _ => Nat.succ_pos _
  obtain ⟨L₂, j₁, j₂, σ₁'', σ₂'', a, b, Yn, πn, π', hle, hE, hmv2, hF₂, hab, hgap, hBl, hAut, hX₂, hD1, hD2, hτ₂⟩ :=
    hSF hI hU p n d ι K Y Y' r D L L₁ (M₁ ⊔ L₁) (M ⊔ L₁) σ₁' σ₂' (tf 0) X u ν
      (wz (fun t => D.Uw (Fin.tail tf t)) (Fin.tail k)) κ C (2 * C + |κ|) J e τ hd0 hr hY hF₁ hY'
      (hL₁.imp And.left id) hτ₁ hX
  obtain ⟨S, u', ν', C', -, hX'⟩ := hSA hI p d (k 0) ι (M₁ ⊔ L₁ ⊔ L₂) (M ⊔ L₁ ⊔ L₂) (D.Uw (tf 0)) a b Yn πn π' X u ν _
    κ C J e τ hF₂.fl1.fdM hF₂.fl2.fdM hF₂.le hd0 hBl hAut hab hgap hX₂ hD1 hD2 hτ₂
  have hM₁ : M₁ ⊔ L₁ ⊔ L₂ = M₁ ⊔ L₂ := by rw [sup_assoc, sup_eq_right.mpr hle]
  have hM : M ⊔ L₁ ⊔ L₂ = M ⊔ L₂ := by rw [sup_assoc, sup_eq_right.mpr hle]
  have k₁ : NumberField (M₁ ⊔ L₂ : Fld) := by rw [← hM₁]; exact j₁
  have k₂ : NumberField (M ⊔ L₂ : Fld) := by rw [← hM]; exact j₂
  have hw : (fun Q => multisetSumset (wz (fun t => D.Uw (Fin.tail tf t)) (Fin.tail k) Q) (symPowerCharacterAtPlace (D.Uw (tf 0)) (k 0) Q)) =
      wz (fun t => D.Uw (tf t)) k := by
    funext Q
    rw [int_sumset_comm]
    simp only [wz, characterListProd, List.ofFn_succ, List.foldr_cons, Fin.tail]
  refine ⟨L₂, k₁, k₂, σ₁'', σ₂'', d * (k 0 + 1), tn X S, u', ν', C', Or.inr hE,
    mv_trans le_sup_left le_sup_left hmv hmv2, frame_eq hM₁ hM hF₂, ?_, ?_, by rw [← hM]; exact hτ₂⟩
  · rw [hd, Fin.prod_univ_succ, mul_comm]; rfl
  · rw [← hw]; exact xi_eq hM₁ hM hX'

theorem xLoop_of (hB : DeRhamInductionBase) (hSF : XStepF) (hSA : XStepA) : XLoopOf := by
  intro hI hU p n _ ι K Y Y' r D L M₁ M _ _ σ₁ σ₂ κ J _ e τ hr hY hF hY' hτ
  have key : ∀ m (tf : Fin m → Fin D.s) (k : Fin m → ℕ), GridPartialFactorCondition ι K Y Y' r D L M₁ M σ₁ σ₂ κ τ m tf k := by
    intro m
    induction m with
    | zero => intro tf k; exact st_zero hI hB hF hτ tf k
    | succ m ih => intro tf k; exact st_succ hI hU hSF hSA hr hY hY' tf k (ih _ _)
  obtain ⟨L₁, i₁, i₁', σ₁', σ₂', d, X, u, ν, C, hL, hmv, hF₁, hd, hX, -⟩ := key D.s id D.k
  have hE : Ext L L₁ Y' := by
    rcases hL with ⟨-, h0⟩ | h
    · obtain ⟨t, -⟩ := hF.lab.odd
      exact absurd h0 (Nat.pos_iff_ne_zero.mp (Fin.pos t))
    · exact h
  exact ⟨L₁, i₁, i₁', σ₁', σ₂', d, X, u, ν, hE, hmv, hF₁, hd, hX.xp⟩

end DeRhamAuxiliaryIteration
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open DeRhamExtensionStep
namespace DeRhamAuxiliaryBase
variable {p : ℕ} [Fact p.Prime]

theorem hyp_of (I : In) : CharacterPowerConstruction.Hyp :=
  ⟨I.old.chr0, I.old.chp, I.old.sharedTransfer.bc, I.old.twistDatum₃, I.old.sharedTransfer.relT, I.old.sharedTransfer.avoidFieldsTransfer, I.old.fl, I.old.sharedTransfer.win,
    I.old.sharedTransfer.brG, I.old.sharedTransfer.brA⟩

theorem xBase : DeRhamInductionBase := by
  intro hI p n _ ι K Y r D L M₁ M _ _ σ₁ σ₂ κ J _ e τ hF hτ
  have hH := hyp_of hI
  have hfd : FiniteDimensional ℚ M₁ := hF.fl1.fdM.1.fd
  obtain ⟨χ, hA, -⟩ := CharacterPowerConstruction.trivialCharacterAutomorphic_holds hH p ι M₁ hF.fl1.fdM
  have hpcr := CharacterPowerConstruction.PotCrystallineCharacterPower.isPotCrystalline_trivial_character (p := p) hH M₁ hF.fl1.fdM
  have hθ : ∀ g : G, (fun _ : G => (1 : (Ol p)ˣ)) g = 1 := fun _ => rfl
  have hrep : IsRep (Gal M₁) (c1 (fun _ : G => (1 : (Ol p)ˣ))) := hA.att.1
  have hP : IsPrd (Gal M₁) (fun _ : G => (1 : (Ol p)ˣ)) (Fin.elim0 : Fin 0 → Rep 2 (Ol p)) (Fin.elim0 : Fin 0 → ℕ)
      (Equiv.ofUnique (Fin 1) ((t : Fin 0) → Fin ((Fin.elim0 : Fin 0 → ℕ) t + 1)))
      (c1 (fun _ : G => (1 : (Ol p)ˣ))) := by
    intro g _ u v
    fin_cases u; fin_cases v
    simp [c1, TensorProductLifting.dg]
  refine ⟨0, 0, ⟨⟨⟨χ, hA⟩, fun P hP' hpP => (hpcr P hP' hpP).2, ?_, ?_, ?_, ?_⟩, hrep,
    ⟨∅, fun P _ _ g _ => AuxiliaryRepBase.c1_one (θ := fun _ : G => (1 : (Ol p)ˣ)) (g := g) rfl⟩, ?_⟩⟩
  · intro N hMN _
    have h1 : (1 : G) ∈ CyclotomicTowerGalois p N := by
      first
        | exact ⟨one_mem _, map_one _⟩
        | exact ⟨one_mem _, by
            simp [eps]
            rw [show AlgEquiv.toRingEquiv (1 : G) = (1 : Qb ≃+* Qb) from rfl, map_one]
            (try simp)⟩
    exact AuxiliaryRepBase.spans_one _ _ 1 h1 (by simp [gen, AuxiliaryRepBase.c1_one (θ := fun _ : G => (1 : (Ol p)ˣ)) (g := 1) rfl])
  · intro j x hx y hy hxy
    simp only [Multiset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  · intro Q hQ
    unfold HasMonodromyCharacter
    split_ifs with hpQ
    · have h6 := ((hI.jordanTypeAtP p M₁ Q hfd hQ hpQ).1 1 _ hrep).2.2.2.2.2.1 (fun _ => {0}) hpcr
      simpa using h6
    · have h4 := (hI.old.jordanTypeHypothesis hI.old.jordanTypeFirst hI.old.lefschetzClebschGordan p M₁ Q hfd hQ hpQ).2.2.2 0 1 (fun _ : G => (1 : (Ol p)ˣ))
        Fin.elim0 Fin.elim0 (Equiv.ofUnique (Fin 1) ((t : Fin 0) → Fin ((Fin.elim0 : Fin 0 → ℕ) t + 1)))
        (c1 (fun _ : G => (1 : (Ol p)ˣ))) (Fin.elim0 : Fin 0 → Set (Ideal Zb)) hrep (fun t => t.elim0) hrep hP
        (fun t => t.elim0)
      simpa [wz, characterListProd] using h4
  · intro l N hMN _ h
    exact AuxiliaryRepBase.spans_on _ _ _ _ (fun g _ => AuxiliaryRepBase.generic_tensor_of_eq_one (τ l) _ g (AuxiliaryRepBase.c1_one (θ := fun _ : G => (1 : (Ol p)ˣ)) (g := g) rfl)) h
  · intro y hy
    simp at hy
    simp [hy]

end DeRhamAuxiliaryBase
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open DeRhamExtensionStep
namespace DeRhamAuxiliaryTensorStep
variable {p : ℕ} [Fact p.Prime]

theorem xStepA : XStepA := by
  intro I p d k _ ι M₁ M _ _ U a b Yn πn π' X u ν x κ C J _ e τ hMd hMd' hle hd hB hAut hab1 hC0 hX hD hDl hτ
  have T := I.old.sharedTransfer
  have hfin : FiniteDimensional ℚ M₁ := inferInstance
  have hfin' : FiniteDimensional ℚ M := inferInstance
  have hab : a ≠ b := by intro h; subst h; omega
  have hC : 2 * C + |κ| < |a - b| :=
    lt_of_lt_of_le hC0 (by rw [abs_sub_comm]; exact le_abs_self _)
  obtain ⟨α, haX⟩ := hX.xp.aut
  have hXrep := hX.rep
  have hYrep : IsRep (Gal M₁) Yn := hAut.att.1
  have hPC := I.old.weightsSymmetricTwistProductHyp T.relT p M₁ hMd
  obtain ⟨S, hS, hSrep⟩ := (hPC.1 k a b Yn hYrep).1
  have hSL := I.old.sepL T.jd0 T.jd1 I.old.symA p M₁ hfin
  obtain ⟨hfrX, hstrS⟩ := hSL.2.2.2.2 d k Yn S X hYrep hXrep hS hD
  have hSirr : Irr (Gal M₁) (gen S) :=
    (T.spanT p (k + 1) (k + 1) M₁ S S S (Nat.succ_pos k) hfin hSrep hSrep hSrep).2.2.2 (hstrS M₁ le_rfl hfin)
  obtain ⟨Ψ, hΨ, -⟩ := I.old.symmetricPowerProperties₂ p k ι M₁ 1 (fun _ => a) (fun _ => b) Yn S π' hMd hAut hS hSrep hSirr
  have hnd : ∀ j : Qb →+* Ql p, (multisetSumset ν (symPowerWeights k a b)).Nodup := fun j =>
    SymPowerWeightBounds.nodup_sumset₂ (haX.reg j).1 (SymPowerWeightBounds.nodup_symmetricPowerWeights hab) (SymPowerWeightBounds.sep_eq hX.bd hC)
  have hstr : IsStronglyCyclotomicIrreducible M₁ (tn X S) := fun N hN hf => hfrX N hN hf (hX.xp.str N hN hf)
  have hXSrep : IsRep (Gal M₁) (tn X S) := (T.auxiliaryHypothesis₃ p d (k + 1) M₁ X X S hMd hXrep hXrep hSrep).1
  have hdk : 0 < d * (k + 1) := Nat.mul_pos hd (Nat.succ_pos k)
  have hXSirr : Irr (Gal M₁) (gen (tn X S)) :=
    (T.spanT p _ _ M₁ _ _ _ hdk hfin hXSrep hXSrep hXSrep).2.2.2 (hstr M₁ le_rfl hfin)
  obtain ⟨Φ, hΦ, -⟩ := T.tensorProductTransfer₂ p d (k + 1) ι M₁ u ((k : ℤ) * 1) (fun _ => ν) (fun _ => symPowerWeights k a b) X S α Ψ hd
    (Nat.succ_pos k) hMd haX hΨ hnd hXSirr
  have hDr := I.drL p ι M₁ hMd
  have hdrS : DrW M₁ (fun _ => symPowerWeights k a b) S := hDr.2.1 k a b Yn S hYrep hS hSrep hB.dr
  have hdr : DrW M₁ (fun _ => multisetSumset ν (symPowerWeights k a b)) (tn X S) :=
    (((hDr.1 d X (fun _ => ν) hXrep hX.xp.dr).2.2.1) (k + 1) S (fun _ => symPowerWeights k a b) hSrep hdrS).1
  have hjw : ∀ Q : Ideal Zb, Q.IsMaximal → HasMonodromyCharacter M₁ Q (tn X S) (multisetSumset (x Q) (symPowerCharacterAtPlace U k Q)) := by
    intro Q hQ
    have hXw := hX.xp.jw Q hQ
    unfold HasMonodromyCharacter at hXw ⊢
    split_ifs with hpQ
    · rw [if_pos hpQ] at hXw
      have hjp := I.jordanTypeAtP p M₁ Q hfin hQ hpQ
      have hSw : HasWp M₁ Q S (symPowerCharacterAtPlace U k Q) := hjp.2.1 ι U a b Yn πn k S hB hS hSrep
      exact (hjp.1 d X hXrep).2.2.2.2.2.2 (k + 1) S (x Q) (symPowerCharacterAtPlace U k Q) hSrep hXw hSw
    · rw [if_neg hpQ] at hXw
      have hXl : IsRep (loc M₁ Q) X := AuxiliaryRepAscent.rep_sub inf_le_right hXrep
      have hSl : IsRep (loc M₁ Q) S := AuxiliaryRepAscent.rep_sub inf_le_right hSrep
      have hYl : IsRep (loc M₁ Q) Yn := AuxiliaryRepAscent.rep_sub inf_le_right hYrep
      have hsym := (I.old.jordanTypeFirst p).2.2.2.2.1 M₁ Q Yn k S hfin hQ hpQ hYl hS
      have hSw : HasJordanCharacter M₁ Q S (symPowerCharacterAtPlace U k Q) := by
        unfold symPowerCharacterAtPlace
        split_ifs with hQU
        · exact ⟨_, hsym.1 ((hB.nz Q hQ hpQ).2 hQU), rfl⟩
        · exact ⟨_, hsym.2 (fun hnz => hQU ((hB.nz Q hQ hpQ).1 hnz)), SymPowerWeightBounds.blockWeights_replicate_one₂ (k + 1)⟩
      exact (I.old.jordanTypeHypothesis I.old.jordanTypeFirst I.old.lefschetzClebschGordan p M₁ Q hfin hQ hpQ).1 d (k + 1) X S (x Q) (symPowerCharacterAtPlace U k Q) hXl hSl hXw hSw
  have hXrepM : IsRep (Gal M) X := AuxiliaryRepAscent.rep_sub (DeRhamLocalMovePreorder.gal_anti hle) hXrep
  have hYrepM : IsRep (Gal M) Yn := AuxiliaryRepAscent.rep_sub (DeRhamLocalMovePreorder.gal_anti hle) hYrep
  have hSM : IsSym k (Gal M) Yn S := fun g hg => hS g (DeRhamLocalMovePreorder.gal_anti hle hg)
  have hSLM := I.old.sepL T.jd0 T.jd1 I.old.symA p M hfin'
  have hfree : ∀ l, TensorPreservesIrreducible M (tn X S) (τ l) := fun l N hN hf hi => by
    have h1 := hX.xp.free l N hN hf hi
    have hτX : IsRep (Gal M) (tn (τ l) X) :=
      (T.auxiliaryHypothesis₃ p _ d M (τ l) (τ l) X hMd' (hτ l).1 (hτ l).1 hXrepM).1
    have h2 := (hSLM.2.2.2.2 (e l * d) k Yn S (tn (τ l) X) hYrepM hτX hSM (hDl l)).1 N hN hf h1
    exact TensorAssocIrreducibility.irreducible_tensor_assoc N (τ l) X S h2
  have hunr := (F.AutomorphyTransferEquivalence.fwd T.win.laws T.brG T.brA ι M₁ _ _ _ Φ hdk hMd hΦ).2.1
  exact ⟨S, u + (k : ℤ) * 1, multisetSumset ν (symPowerWeights k a b), C + k * (|a| + |b|), hS,
    ⟨⟨⟨Φ, hΦ⟩, hdr, hstr, fun j => SymPowerWeightBounds.gap_sum hX.bd (hX.xp.gap j) hC, hjw, hfree⟩, hXSrep, hunr,
      SymPowerWeightBounds.bd_sum hX.bd⟩⟩

end DeRhamAuxiliaryTensorStep
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
section

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy

theorem xLoopOf_of (hSF : DeRhamExtensionStep.XStepF) : XLoopOf :=
  DeRhamAuxiliaryIteration.xLoop_of DeRhamAuxiliaryBase.xBase hSF DeRhamAuxiliaryTensorStep.xStepA

end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N
open SemistableCompatibility (DrW IsWeilDelignePure IsWeilDelignePureZeroMonodromy StBase WeightsSeparateCycles)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter NZp IsStableFinitePlaceSet RankTwoBlockWithMonodromy)
open RegularReciprocity (W0)
namespace DeRhamUninducedWeightSum
open DeRhamInducedPairPreparation
open DeRhamUninductionHyp

variable {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K Y Y' : Fld} {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} {D : DeRhamFrameParameters p n}
  {L₂ M₁ M : Fld} [NumberField M₁] [NumberField M] [NumberField L₂] [NumberField (M₁ ⊔ L₂ : Fld)]
  [NumberField (M ⊔ L₂ : Fld)] {σ₁₂ : Fin D.c → G} {σ₂₂ : Fin (2 * (D.c * D.rk)) → G} {κ : ℤ} {J : Type} {e : J → ℕ}
  {τ : ∀ l, Rep (e l) (Ol p)} {P : DeRhamInducedTensorData p n (InductionIndex D)} {L₃ : Fld} [NumberField L₃] [NumberField (M₁ ⊔ L₃ : Fld)]
  [NumberField (M ⊔ L₃ : Fld)] {σ₁₃ : Fin D.c → G} {σ₂₃ : Fin (2 * (D.c * D.rk)) → G} {e' : ℤ}
  {Ψ : Cusp L₃ (Fin (P.N * P.m))} {α : Cusp (M ⊔ L₃ : Fld) (Fin (P.d * P.m))}

theorem sum (H : Hy ι K Y Y' μ r D L₂ M₁ M σ₁₂ σ₂₂ κ τ P L₃ σ₁₃ σ₂₃ e' Ψ α) :
    ConjugateWeightSumEq ι n μ (e' - (P.u + (AutomorphyLifting.E.hf (P.N * P.m) - P.eB))) ∧
    ∀ j : Qb →+* Ql p, multisetSumset (P.μρ j) (P.νA j) = ∑ x, multisetSumset (μ j)
      (multisetSumset (P.νX (j.comp (prG σ₁₃ σ₂₃ x : Qb →+* Qb))) (P.νA (j.comp (prG σ₁₃ σ₂₃ x : Qb →+* Qb)))) := by
  have T := H.i.old.sharedTransfer
  have ps := H.ps
  have hKL : K ≤ L₂ := CompositumGaloisCancel.chain_le H.f₂.extL.chain
  have hL : L₂ ≤ L₃ := CompositumGaloisCancel.chain_le H.ext.chain
  have s2 : ∀ i, prG σ₁₂ σ₂₂ i ∈ Gal L₂ := H.f₂.fl2.cosetRepresentatives.1
  have s3 : ∀ i, prG σ₁₃ σ₂₃ i ∈ Gal L₂ := fun i => CompositumGaloisCancel.gal_le hL (H.f₃.fl2.cosetRepresentatives.1 i)
  have e1 : ∀ (j : Qb →+* Ql p) i, μ (j.comp (prG σ₁₂ σ₂₂ i : Qb →+* Qb)) = μ j := fun j i =>
    H.hr.inv j _ (CompositumGaloisCancel.gal_le hKL (s2 i))
  have hN : P.N = Fintype.card (InductionIndex D) * (n * P.d) := by
    have := Fintype.card_congr P.eN
    rwa [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at this
  have hd : 0 < P.d := by
    rcases Nat.eq_zero_or_pos P.d with h0 | h0
    · have := ps.n1; rw [hN, h0] at this; simp at this
    · exact h0
  have hm : 0 < P.m := by have := ps.m2; omega
  have hc : 0 < Fintype.card (InductionIndex D) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (InductionIndex D)) with h0 | h0
    · have := ps.n1; rw [hN, h0] at this; simp at this
    · exact h0
  obtain ⟨αX, aX⟩ := ps.autX
  obtain ⟨αA, sA⟩ := ps.sd
  have wX := (T.autPol p P.d ι (M ⊔ L₂) P.u P.νX P.X αX hd H.f₂.fl2.fdM aX).2
  have wA := (T.autPol p P.m ι L₂ _ P.νA P.A αA hm H.f₂.fl2.fdL sA.aut).2
  have gM : ∀ i, (prG σ₁₂ σ₂₂ i)⁻¹ * prG σ₁₃ σ₂₃ i ∈ Gal (M ⊔ L₂) := fun i => by
    rw [CompositumGaloisCancel.gal_sup']
    exact Subgroup.mem_inf.2 ⟨H.mv.2 i, (Gal L₂).mul_mem ((Gal L₂).inv_mem (s2 i)) (s3 i)⟩
  have e2 : ∀ (j : Qb →+* Ql p) i, P.νX (j.comp (prG σ₁₂ σ₂₂ i : Qb →+* Qb)) =
      P.νX (j.comp (prG σ₁₃ σ₂₃ i : Qb →+* Qb)) := fun j i => by
    rw [show prG σ₁₃ σ₂₃ i = prG σ₁₂ σ₂₂ i * ((prG σ₁₂ σ₂₂ i)⁻¹ * prG σ₁₃ σ₂₃ i) by group, CompositumGaloisCancel.comp_mul]
    exact ((wX (j.comp (prG σ₁₂ σ₂₂ i : Qb →+* Qb))).1 _ (gM i)).symm
  have e3 : ∀ (j : Qb →+* Ql p) i, P.νA (j.comp (prG σ₁₃ σ₂₃ i : Qb →+* Qb)) = P.νA j := fun j i =>
    (wA j).1 _ (s3 i)
  refine ⟨fun j j' hcj => ?_, fun j => ?_⟩
  · obtain ⟨uX, -, -⟩ := aX.conjSelfDual₂
    obtain ⟨uα, -, -⟩ := H.aα.conjSelfDual₂
    have hΨ := ConjugateEmbeddingWeightSum.ram_sum T H.ext.fd Ψ H.aΨ.uni H.aΨ.inf H.aΨ.reg j j' hcj
    have hα := ConjugateEmbeddingWeightSum.ram_sum T H.f₃.fl2.fdM α uα H.aα.inf H.aα.reg j j' hcj
    have hX0 := ConjugateEmbeddingWeightSum.ram_sum T H.f₂.fl2.fdM αX uX aX.inf aX.reg j j' hcj
    have hXi : ∀ i, (P.νX (j.comp (prG σ₁₂ σ₂₂ i : Qb →+* Qb))).sum +
        (P.νX (j'.comp (prG σ₁₂ σ₂₂ i : Qb →+* Qb))).sum = (P.d : ℤ) * P.u := fun i =>
      ConjugateEmbeddingWeightSum.ram_sum T H.f₂.fl2.fdM αX uX aX.inf aX.reg _ _ fun x => hcj _
    have hρ : ∀ j : Qb →+* Ql p, (P.μρ j).sum =
        ∑ i, ((P.d : ℤ) * (μ j).sum + (n : ℤ) * (P.νX (j.comp (prG σ₁₂ σ₂₂ i : Qb →+* Qb))).sum) := fun j => by
      rw [ps.wρ]
      simp only [inducedWeights]
      rw [WeightSumConjugation.multiset_sum_finset_sum_int]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [WeightSumConjugation.sum_sumset_eq_card_mul_sum, (aX.reg _).2, (H.hr.reg _).2, e1 j i]
    have hsρ : (P.μρ j).sum + (P.μρ j').sum =
        (Fintype.card (InductionIndex D) : ℤ) * ((P.d : ℤ) * ((μ j).sum + (μ j').sum) + (n : ℤ) * ((P.d : ℤ) * P.u)) := by
      rw [hρ, hρ, ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun i _ => (show ((P.d : ℤ) * (μ j).sum +
          (n : ℤ) * (P.νX (j.comp (prG σ₁₂ σ₂₂ i : Qb →+* Qb))).sum) +
          ((P.d : ℤ) * (μ j').sum + (n : ℤ) * (P.νX (j'.comp (prG σ₁₂ σ₂₂ i : Qb →+* Qb))).sum) =
          (P.d : ℤ) * ((μ j).sum + (μ j').sum) + (n : ℤ) * ((P.d : ℤ) * P.u) by linear_combination (n : ℤ) * hXi i)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [WeightSumConjugation.sum_sumset_eq_card_mul_sum, WeightSumConjugation.sum_sumset_eq_card_mul_sum, (sA.aut.reg j).2, (sA.aut.reg j').2, ps.card j, ps.card j'] at hΨ
    rw [WeightSumConjugation.sum_sumset_eq_card_mul_sum, WeightSumConjugation.sum_sumset_eq_card_mul_sum, (sA.aut.reg j).2, (sA.aut.reg j').2, (aX.reg j).2,
      (aX.reg j').2] at hα
    have hN' : (P.N : ℤ) = (Fintype.card (InductionIndex D) : ℤ) * ((n : ℤ) * (P.d : ℤ)) := by rw [hN]; push_cast; ring
    push_cast at hΨ hα
    exact CompositumGaloisCancel.cancel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by exact_mod_cast hc.ne') (by exact_mod_cast hd.ne')
      (by exact_mod_cast hm.ne') hN' hsρ hΨ hα hX0
  · rw [ps.wρ]
    show multisetSumset (∑ i, multisetSumset (μ (j.comp (prG σ₁₂ σ₂₂ i : Qb →+* Qb))) (P.νX (j.comp (prG σ₁₂ σ₂₂ i : Qb →+* Qb))))
      (P.νA j) = _
    rw [WeightSumConjugation.sumset_finsetSum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e1 j i, e2 j i, e3 j i, WeightSumConjugation.sumset_assoc_of_addCommMonoid]

end DeRhamUninducedWeightSum
end DeRhamReciprocity.DeRhamPotentialAutomorphy
end
end
