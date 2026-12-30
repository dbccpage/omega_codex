import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Statements
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.EquivariantSection
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ Cpc sat)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.FiniteKernelOperator
open IntegralDuality.Top
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [Group Γ] [MulAction Γ S] [MulAction Γ D]

lemma supp_sub (φ : S → S → Module.End Λ N) (f : S → N) (σ : S) :
    (Function.support fun τ => φ σ τ (f τ)) ⊆ {τ | φ σ τ ≠ 0} := by
  intro τ h
  by_contra hτ
  apply h
  simp only [Set.mem_ofPred_eq, not_not] at hτ
  simp [hτ]

def kernelOpLinearMap (φ : S → S → Module.End Λ N) (hr : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) (q : ℕ) :
    AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S D N q where
  toFun := kernelOp φ
  map_add' f g := by
    funext σ x
    simp only [kernelOp, Pi.add_apply, map_add]
    exact finsum_add_distrib ((hr σ).subset (supp_sub φ _ σ)) ((hr σ).subset (supp_sub φ _ σ))
  map_smul' c f := by
    funext σ x
    simp only [kernelOp, Pi.smul_apply, map_smul, RingHom.id_apply]
    exact (smul_finsum' c ((hr σ).subset (supp_sub φ _ σ))).symm

lemma kernelOp_zero (φ : S → S → Module.End Λ N) (q : ℕ) : kernelOp φ (0 : AlexanderSpanierCochain₂ S D N q) = 0 := by
  funext σ x
  simp [kernelOp]

variable (ρ : Representation Λ Γ N)

lemma ker_ne {φ : S → S → Module.End Λ N} (hφ : IsKer ρ φ) (γ : Γ) {σ τ : S} (h : φ σ τ ≠ 0) :
    φ (γ • σ) (γ • τ) ≠ 0 := by
  intro h0
  have e := hφ.inv γ σ τ
  rw [h0, zero_mul] at e
  apply h
  calc φ σ τ = ρ γ⁻¹ * (ρ γ * φ σ τ) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    _ = 0 := by rw [← e, mul_zero]

lemma kernelOp_mem_invariant {φ : S → S → Module.End Λ N} (hφ : IsKer ρ φ) {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q}
    (hf : f ∈ invt ρ q) : kernelOp φ f ∈ invt ρ q := by
  have hf' : ∀ (γ : Γ) σ x, f (γ • σ) (fun i => γ • x i) = ρ γ (f σ x) := hf
  intro γ σ x
  show ∑ᶠ τ, φ (γ • σ) τ (f τ fun i => γ • x i) = ρ γ (∑ᶠ τ, φ σ τ (f τ x))
  rw [map_finsum (ρ γ) ((hφ.row σ).subset (supp_sub φ _ σ)),
    ← finsum_comp_equiv (MulAction.toPerm γ : Equiv.Perm S)]
  congr 1
  funext τ
  simp only [MulAction.toPerm_apply]
  rw [hf' γ τ x, ← Module.End.mul_apply, hφ.inv γ σ τ, Module.End.mul_apply]

variable {Y : Type} [MulAction Γ Y]

theorem kernelOp_mem_relative {φ : S → S → Module.End Λ N} (hφ : IsKer ρ φ) (𝒮 : InvariantDownwardFamily Γ Y) {q : ℕ}
    {f : AlexanderSpanierCochain₂ S (D × Y) N q} (hf : f ∈ Top.relativeEquivariantCochains ρ S D 𝒮 q) : kernelOp φ f ∈ Top.relativeEquivariantCochains ρ S D 𝒮 q := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf
  refine Submodule.mem_inf.2 ⟨kernelOp_mem_invariant ρ hφ h1, ?_⟩
  intro σ y hy
  have h2' : ∀ σ y, 𝒮.mem (Set.range fun i => (y i).2) → f σ y = 0 := h2
  show ∑ᶠ τ, φ σ τ (f τ y) = 0
  simp [h2' _ _ hy]

variable [TopologicalSpace D]

def colSet (φ : S → S → Module.End Λ N) (C : Set (S × D)) : Set (S × D) :=
  {p | ∃ τ, φ p.1 τ ≠ 0 ∧ (τ, p.2) ∈ C}

lemma cpc_colSet_of_isKer {φ : S → S → Module.End Λ N} (hφ : IsKer ρ φ) {C : Set (S × D)} (hC : Cpc C) :
    Cpc (colSet φ C) := by
  refine ⟨(hC.1.biUnion fun τ _ => hφ.col τ).subset ?_, fun σ => ?_⟩
  · rintro _ ⟨⟨σ, x⟩, ⟨τ, h1, h2⟩, rfl⟩
    exact Set.mem_iUnion₂.2 ⟨τ, ⟨_, h2, rfl⟩, h1⟩
  · have e : {x | (σ, x) ∈ colSet φ C} = ⋃ τ ∈ {τ | φ σ τ ≠ 0}, {x | (τ, x) ∈ C} := by
      ext x; simp [colSet]
    rw [e]
    exact (hφ.row σ).isCompact_biUnion fun τ _ => hC.2 τ

lemma kernelOp_mem_neg_compl_saturation {φ : S → S → Module.End Λ N} (hφ : IsKer ρ φ) {C : Set (S × D)} {q : ℕ}
    {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ neg ρ (sat Γ C)ᶜ q) : kernelOp φ f ∈ neg ρ (sat Γ (colSet φ C))ᶜ q := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf
  refine Submodule.mem_inf.2 ⟨kernelOp_mem_invariant ρ hφ h1, ?_⟩
  rintro ⟨σ, x⟩ hp
  have h2' : ∀ p ∈ (sat Γ C)ᶜ, ∀ᶠ z in 𝓝 (fun _ : Fin (q + 1) => p.2), f p.1 z = 0 := h2
  have hn : ∀ τ ∈ {τ | φ σ τ ≠ 0}, ((τ, x) : S × D) ∈ (sat Γ C)ᶜ := by
    rintro τ hτ ⟨γ, hγ⟩
    exact hp ⟨γ, γ • τ, ker_ne ρ hφ γ hτ, hγ⟩
  filter_upwards [(Filter.eventually_all_finite (hφ.row σ)).2 fun τ hτ => h2' (τ, x) (hn τ hτ)] with z hz
  show ∑ᶠ τ, φ σ τ (f τ z) = 0
  refine finsum_eq_zero_of_forall_eq_zero fun τ => ?_
  by_cases h : φ σ τ = 0
  · simp [h]
  · rw [hz τ h, map_zero]

theorem kernelOp_mem_compact_univ {φ : S → S → Module.End Λ N} (hφ : IsKer ρ φ) {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q}
    (hc : c ∈ cpt ρ (Set.univ : Set (S × D)) q) : kernelOp φ c ∈ cpt ρ (Set.univ : Set (S × D)) q := by
  have h : cpt ρ (Set.univ : Set (S × D)) q ≤ (cpt ρ Set.univ q).comap (kernelOpLinearMap φ hφ.row q) := by
    refine iSup₂_le fun C hC f hf => ?_
    exact (le_iSup₂ (f := fun C (_ : C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ Set.univ}) => neg ρ (sat Γ C)ᶜ q)
      (colSet φ C) ⟨cpc_colSet_of_isKer ρ hφ hC.1, Set.subset_univ _⟩) (kernelOp_mem_neg_compl_saturation ρ hφ hf)
  exact h hc

end IntegralDuality.FiniteKernelOperator
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.MinimalHeightPrism
open ArithmeticGroupCohomology.MinimalHeightLines
variable {Γ Y S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n)

def minimalHeightLines₃ (p : S × X.D) : Set Y :=
  if (∃ ℓ, X.ht ℓ p.1 p.2 < 1) then {ℓ | ∀ ℓ', X.ht ℓ p.1 p.2 ≤ X.ht ℓ' p.1 p.2} else Set.univ

lemma smul_mem_amin_smul (γ : Γ) (p : S × X.D) (ℓ : Y) (h : ℓ ∈ minimalHeightLines₃ X p) : γ • ℓ ∈ minimalHeightLines₃ X (γ • p) := by
  obtain ⟨σ, x⟩ := p
  have key : ∀ ℓ', X.ht ℓ' (γ • σ) (γ • x) = X.ht (γ⁻¹ • ℓ') σ x := fun ℓ' => by
    rw [← X.inv γ (γ⁻¹ • ℓ') σ x, smul_inv_smul]
  have hc : (∃ ℓ, X.ht ℓ (γ • σ) (γ • x) < 1) ↔ ∃ ℓ, X.ht ℓ σ x < 1 :=
    ⟨fun ⟨ℓ, h⟩ => ⟨_, (key ℓ) ▸ h⟩, fun ⟨ℓ, h⟩ => ⟨γ • ℓ, by rw [key, inv_smul_smul]; exact h⟩⟩
  simp only [minimalHeightLines₃, Prod.smul_mk] at h ⊢
  by_cases h0 : ∃ ℓ, X.ht ℓ σ x < 1
  · rw [if_pos h0] at h
    rw [if_pos (hc.2 h0)]
    intro ℓ'
    rw [key, key, inv_smul_smul]
    exact h _
  · rw [if_neg (mt hc.1 h0)]
    trivial

lemma amin_nonempty (p : S × X.D) : (minimalHeightLines₃ X p).Nonempty := by
  by_cases h0 : ∃ ℓ, X.ht ℓ p.1 p.2 < 1
  · have hT : {ℓ | X.ht ℓ p.1 p.2 < 1}.Finite :=
      (X.locallyFiniteHeight p.1 {p.2} isCompact_singleton).subset fun ℓ h => ⟨p.2, rfl, h⟩
    obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _ (fun ℓ => X.ht ℓ p.1 p.2) hT h0
    refine ⟨a, ?_⟩
    unfold minimalHeightLines₃
    rw [if_pos h0]
    intro ℓ'
    by_cases h' : X.ht ℓ' p.1 p.2 < 1
    · exact hmin ℓ' h'
    · have ha' : X.ht a p.1 p.2 < 1 := ha
      linarith [not_lt.1 h']
  · unfold minimalHeightLines₃
    rw [if_neg h0]
    exact ⟨X.ne.some, trivial⟩

def equivariantLocallyFiniteSection : S × X.D → Γ := (ArithmeticGroupCohomology.Top.secEx S X.D Γ n X.nice).choose

lemma sec_eq (γ : Γ) (p : S × X.D) : equivariantLocallyFiniteSection X (γ • p) = γ * equivariantLocallyFiniteSection X p :=
  (ArithmeticGroupCohomology.Top.secEx S X.D Γ n X.nice).choose_spec.1 γ p

def chosenMinimalHeightLine (σ : S) (x : X.D) : Y := (eqChoice (equivariantLocallyFiniteSection X) (minimalHeightLines₃ X) (σ, x)).getD X.ne.some

lemma lam_mem (σ : S) (x : X.D) : chosenMinimalHeightLine X σ x ∈ minimalHeightLines₃ X (σ, x) := by
  obtain ⟨ℓ, h⟩ := eqChoice_some (equivariantLocallyFiniteSection X) (minimalHeightLines₃ X) (smul_mem_amin_smul X) (amin_nonempty X (σ, x))
  simp only [chosenMinimalHeightLine, h, Option.getD_some]
  exact eqChoice_mem (equivariantLocallyFiniteSection X) (minimalHeightLines₃ X) (smul_mem_amin_smul X) h

lemma lam_smul (γ : Γ) (σ : S) (x : X.D) : chosenMinimalHeightLine X (γ • σ) (γ • x) = γ • chosenMinimalHeightLine X σ x := by
  obtain ⟨ℓ, h⟩ := eqChoice_some (equivariantLocallyFiniteSection X) (minimalHeightLines₃ X) (smul_mem_amin_smul X) (amin_nonempty X (σ, x))
  have e := eqChoice_smul (equivariantLocallyFiniteSection X) (minimalHeightLines₃ X) (sec_eq X) γ (σ, x)
  rw [Prod.smul_mk] at e
  simp only [chosenMinimalHeightLine, e, h, Option.map_some, Option.getD_some]

lemma lam_min (σ : S) (x : X.D) (h0 : ∃ ℓ, X.ht ℓ σ x < 1) (ℓ' : Y) :
    X.ht (chosenMinimalHeightLine X σ x) σ x ≤ X.ht ℓ' σ x := by
  have hm := lam_mem X σ x
  simp only [minimalHeightLines₃] at hm
  rw [if_pos h0] at hm
  exact hm ℓ'

lemma lam_near (σ : S) (x : X.D) {ε : ℝ} (hε : ε ≤ 1) (hx : ∃ ℓ, X.ht ℓ σ x < ε) :
    ∃ F : Set Y, F.Finite ∧ (∀ ℓ ∈ F, X.ht ℓ σ x < ε) ∧ ∀ᶠ z in 𝓝 x, chosenMinimalHeightLine X σ z ∈ F := by
  obtain ⟨ℓ₁, h1⟩ := hx
  obtain ⟨e⟩ := X.nice.cell
  set K : Set X.D := e ⁻¹' Metric.closedBall (e x) 1
  have hK : IsCompact K := e.isCompact_preimage.2 (isCompact_closedBall _ _)
  have hKx : K ∈ 𝓝 x := e.continuous.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ one_pos)
  have hG := X.locallyFiniteHeight σ K hK
  set G := {ℓ | ∃ y ∈ K, X.ht ℓ σ y < 1}
  set t := (X.ht ℓ₁ σ x + ε) / 2
  have ht1 : X.ht ℓ₁ σ x < t := by simp only [t]; linarith
  have ht2 : t < ε := by simp only [t]; linarith
  refine ⟨{ℓ | ℓ ∈ G ∧ X.ht ℓ σ x < ε}, hG.subset fun ℓ h => h.1, fun ℓ h => h.2, ?_⟩
  have hb : ∀ᶠ z in 𝓝 x, X.ht ℓ₁ σ z < t := ((X.cont ℓ₁ σ).tendsto x).eventually_lt_const ht1
  have hc : ∀ᶠ z in 𝓝 x, ∀ ℓ ∈ G, ε ≤ X.ht ℓ σ x → t < X.ht ℓ σ z := by
    refine (Filter.eventually_all_finite hG).2 fun ℓ _ => ?_
    by_cases hle : ε ≤ X.ht ℓ σ x
    · filter_upwards [((X.cont ℓ σ).tendsto x).eventually_const_lt (by linarith : t < X.ht ℓ σ x)] with z hz _
      exact hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hle
  filter_upwards [hKx, hb, hc] with z hzK hzb hzc
  have hmin := lam_min X σ z ⟨ℓ₁, by linarith⟩ ℓ₁
  have hG' : chosenMinimalHeightLine X σ z ∈ G := ⟨z, hzK, by linarith⟩
  refine ⟨hG', ?_⟩
  by_contra hn
  have := hzc _ hG' (not_lt.1 hn)
  linarith

end IntegralDuality.MinimalHeightPrism

namespace IntegralDuality.MinimalHeightPrism
open IntegralDuality.Top
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂)
variable {Γ Y S Λ N : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] [CommRing Λ] [AddCommGroup N] [Module Λ N]
  {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n) (ρ : Representation Λ Γ N)

def pointWithLine (σ : S) (x : X.D) : X.D × Y := (x, chosenMinimalHeightLine X σ x)

lemma pointWithLine_smul (γ : Γ) (σ : S) (x : X.D) : pointWithLine X (γ • σ) (γ • x) = γ • pointWithLine X σ x := by
  simp [pointWithLine, lam_smul, Prod.smul_mk]

lemma negL_van {ε : ℝ} {q : ℕ} {f : AlexanderSpanierCochain₂ S (X.D × Y) N q} (hf : f ∈ X.negL ρ ε q) :
    ∀ σ (ℓ : Fin (q + 1) → Y) x, (∀ i, X.ht (ℓ i) σ x < ε) →
      ∀ᶠ z in 𝓝 (fun _ : Fin (q + 1) => x), f σ (fun i => (z i, ℓ i)) = 0 :=
  (Submodule.mem_inf.1 hf).2

lemma negL_inv {ε : ℝ} {q : ℕ} {f : AlexanderSpanierCochain₂ S (X.D × Y) N q} (hf : f ∈ X.negL ρ ε q) :
    ∀ (γ : Γ) σ y, f (γ • σ) (fun i => γ • y i) = ρ γ (f σ y) :=
  (Submodule.mem_inf.1 hf).1

lemma eventually_eq_zero_of_lines_mem_finite {ε : ℝ} {q p : ℕ} {f : AlexanderSpanierCochain₂ S (X.D × Y) N q} (hf : f ∈ X.negL ρ ε q) (σ : S) (x : X.D)
    (F : Set Y) (hF : F.Finite) (hFs : ∀ ℓ ∈ F, X.ht ℓ σ x < ε)
    (w : (Fin (p + 1) → X.D) → Fin (q + 1) → X.D × Y)
    (hw1 : Tendsto (fun z i => (w z i).1) (𝓝 fun _ => x) (𝓝 fun _ => x))
    (hw2 : ∀ᶠ z in 𝓝 (fun _ : Fin (p + 1) => x), ∀ i, (w z i).2 ∈ F) :
    ∀ᶠ z in 𝓝 (fun _ : Fin (p + 1) => x), f σ (w z) = 0 := by
  have : Finite F := hF.to_subtype
  have h3 : ∀ᶠ y in 𝓝 (fun _ : Fin (q + 1) => x), ∀ ℓ : Fin (q + 1) → F, f σ (fun i => (y i, (ℓ i : Y))) = 0 :=
    Filter.eventually_all.2 fun ℓ => negL_van X ρ hf σ (fun i => ℓ i) x fun i => hFs _ (ℓ i).2
  filter_upwards [hw1.eventually h3, hw2] with z hz1 hz2
  simpa using hz1 fun i => ⟨(w z i).2, hz2 i⟩

lemma eventually_forall_lamC_mem (σ : S) (x : X.D) (F : Set Y) (hF : ∀ᶠ z in 𝓝 x, chosenMinimalHeightLine X σ z ∈ F) (p : ℕ) :
    ∀ᶠ z in 𝓝 (fun _ : Fin (p + 1) => x), ∀ k, chosenMinimalHeightLine X σ (z k) ∈ F :=
  Filter.eventually_all.2 fun k => ((continuous_apply k).tendsto (fun _ : Fin (p + 1) => x)).eventually hF

theorem pmap_pointWithLine_mem_neg_thin {ε : ℝ} (hε : ε ≤ 1) {q : ℕ} {f : AlexanderSpanierCochain₂ S (X.D × Y) N q} (hf : f ∈ X.negL ρ ε q) :
    pmap Λ (pointWithLine X) q f ∈ neg ρ (X.thin ε) q := by
  refine Submodule.mem_inf.2 ⟨fun γ σ z => ?_, ?_⟩
  · show f (γ • σ) (fun i => pointWithLine X (γ • σ) (γ • z i)) = ρ γ (f σ fun i => pointWithLine X σ (z i))
    simp only [pointWithLine_smul]
    exact negL_inv X ρ hf γ σ _
  · rintro ⟨σ, x⟩ hp
    obtain ⟨F, hF, hFs, hlam⟩ := lam_near X σ x hε hp
    exact eventually_eq_zero_of_lines_mem_finite X ρ hf σ x F hF hFs (fun z i => pointWithLine X σ (z i)) tendsto_id (eventually_forall_lamC_mem X σ x F hlam q)

lemma pmap_pointWithLine_pmap_fst {q : ℕ} (c : AlexanderSpanierCochain₂ S X.D N q) :
    pmap Λ (pointWithLine X) q (pmap Λ (fun _ (y : X.D × Y) => y.1) q c) = c := rfl

lemma pmap_fst_pmap_pointWithLine {q : ℕ} (f : AlexanderSpanierCochain₂ S (X.D × Y) N q) :
    pmap Λ (fun _ (y : X.D × Y) => y.1) q (pmap Λ (pointWithLine X) q f) = pmap Λ (fun σ (y : X.D × Y) => pointWithLine X σ y.1) q f := rfl

theorem prism_negL {ε : ℝ} (hε : ε ≤ 1) {q : ℕ} {f : AlexanderSpanierCochain₂ S (X.D × Y) N (q + 1)} (hf : f ∈ X.negL ρ ε (q + 1)) :
    prism Λ (fun σ (y : X.D × Y) => pointWithLine X σ y.1) (fun _ y => y) q f ∈ X.negL ρ ε q := by
  refine Submodule.mem_inf.2 ⟨fun γ σ y => ?_, ?_⟩
  · simp only [prism, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← negL_inv X ρ hf γ σ]
    congr 1
    funext j
    split_ifs <;> simp [pointWithLine_smul, Prod.smul_fst]
  · intro σ ℓ x hℓ
    obtain ⟨F, hF, hFs, hlam⟩ := lam_near X σ x hε ⟨ℓ 0, hℓ 0⟩
    have hterm : ∀ i : Fin (q + 1), ∀ᶠ z in 𝓝 (fun _ : Fin (q + 1) => x), f σ (fun j : Fin (q + 2) =>
        if (j : ℕ) ≤ i then pointWithLine X σ (z (i.predAbove j)) else (z (i.predAbove j), ℓ (i.predAbove j))) = 0 := by
      intro i
      refine eventually_eq_zero_of_lines_mem_finite X ρ hf σ x (F ∪ Set.range ℓ) (hF.union (Set.finite_range ℓ)) ?_ _ ?_ ?_
      · rintro m (hm | ⟨k, rfl⟩)
        · exact hFs m hm
        · exact hℓ k
      · have e : (fun (z : Fin (q + 1) → X.D) (j : Fin (q + 2)) => ((if (j : ℕ) ≤ i then pointWithLine X σ (z (i.predAbove j))
            else (z (i.predAbove j), ℓ (i.predAbove j))) : X.D × Y).1) = fun z j => z (i.predAbove j) := by
          funext z j; split_ifs <;> rfl
        rw [e]
        exact (continuous_pi fun j => continuous_apply (i.predAbove j)).tendsto _
      · filter_upwards [eventually_forall_lamC_mem X σ x F hlam q] with z hz j
        split_ifs
        · exact Or.inl (hz _)
        · exact Or.inr ⟨_, rfl⟩
    filter_upwards [Filter.eventually_all.2 hterm] with z hz
    simp only [prism, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_eq_zero fun i _ => by rw [hz i, smul_zero]

end IntegralDuality.MinimalHeightPrism
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.Top
open IntegralDuality.FiniteKernelOperator IntegralDuality.MinimalHeightPrism

theorem nvB_of (hAl : Alg) : NvB := by
  intro Γ Y S Λ N _ _ _ _ _ _ 𝒮 n X ρ ε _ hε1 q
  refine ⟨fun c hc => ?_, fun f hf => ?_, fun c hc hb => ?_⟩
  · obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hc
    refine Submodule.mem_inf.2 ⟨fun γ σ y => h1 γ σ (fun i => (y i).1), fun σ ℓ x hℓ => ?_⟩
    have h2' : ∀ p ∈ X.thin ε, ∀ᶠ z in 𝓝 (fun _ : Fin (q + 1) => p.2), c p.1 z = 0 := h2
    exact h2' (σ, x) ⟨ℓ 0, hℓ 0⟩
  · obtain ⟨hfN, hfd⟩ := Submodule.mem_inf.1 hf
    have hd : dif Λ q f = 0 := LinearMap.mem_ker.1 hfd
    refine ⟨pmap Λ (pointWithLine X) q f, Submodule.mem_inf.2 ⟨pmap_pointWithLine_mem_neg_thin X ρ hε1 hfN, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, (hAl S S (X.D × Y) X.D Λ N).2.2.1 (pointWithLine X) q f, hd, map_zero]
    · rw [pmap_fst_pmap_pointWithLine]
      cases q with
      | zero =>
        have e := (hAl S S (X.D × Y) (X.D × Y) Λ N).2.2.2.2.1 (fun σ y => pointWithLine X σ y.1) (fun _ y => y) f
        rw [hd, map_zero] at e
        have e2 : f - pmap Λ (fun σ (y : X.D × Y) => pointWithLine X σ y.1) 0 f = 0 := e
        rw [e2]
        exact Submodule.zero_mem _
      | succ q =>
        have e := (hAl S S (X.D × Y) (X.D × Y) Λ N).2.2.2.1 (fun σ y => pointWithLine X σ y.1) (fun _ y => y) q f
        rw [hd, map_zero, add_zero] at e
        have e2 : f - pmap Λ (fun σ (y : X.D × Y) => pointWithLine X σ y.1) (q + 1) f =
            dif Λ q (prism Λ (fun σ (y : X.D × Y) => pointWithLine X σ y.1) (fun _ y => y) q f) := e
        rw [e2]
        exact Submodule.mem_map_of_mem (prism_negL X ρ hε1 hfN)
  · cases q with
    | zero =>
      have h0 : pmap Λ (fun _ (y : X.D × Y) => y.1) 0 c = 0 := (Submodule.mem_bot Λ).1 hb
      have e : c = pmap Λ (pointWithLine X) 0 (pmap Λ (fun _ (y : X.D × Y) => y.1) 0 c) := rfl
      rw [e, h0, map_zero]
      exact Submodule.zero_mem _
    | succ q =>
      obtain ⟨g, hg, hge⟩ := Submodule.mem_map.1 hb
      have e : c = dif Λ q (pmap Λ (pointWithLine X) q g) := by
        rw [(hAl S S (X.D × Y) X.D Λ N).2.2.1 (pointWithLine X) q g, hge]
        rfl
      rw [e]
      exact Submodule.mem_map_of_mem (pmap_pointWithLine_mem_neg_thin X ρ hε1 hg)

theorem kernelPreservesSupports_of_alg (hAl : Alg) : KernelPreservesSupports := by
  intro Γ Y S Λ N _ _ _ _ _ _ 𝒮 n X ρ φ hφ q
  refine ⟨fun f hf => ?_, fun c hc => ?_⟩
  · obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf
    refine Submodule.mem_inf.2 ⟨kernelOp_mem_relative ρ hφ 𝒮 h1, ?_⟩
    rw [LinearMap.mem_ker, (hAl S S (X.D × Y) (X.D × Y) Λ N).2.2.2.2.2.1 φ q f hφ.row,
      LinearMap.mem_ker.1 h2, kernelOp_zero]
  · obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hc
    refine Submodule.mem_inf.2 ⟨kernelOp_mem_compact_univ ρ hφ h1, ?_⟩
    rw [LinearMap.mem_ker, (hAl S S X.D X.D Λ N).2.2.2.2.2.1 φ q c hφ.row, LinearMap.mem_ker.1 h2, kernelOp_zero]

end IntegralDuality.Top
end
end
section
open scoped Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
variable {Γ S : Type} [Group Γ] [MulAction Γ S]
def permutationGroupRingAction (r : MonoidAlgebra ℤ Γ) (y : S →₀ ℤ) : S →₀ ℤ :=
  r.coeff.sum fun g c => c • Finsupp.mapDomain (g • ·) y
variable (Γ S) in
structure FiniteFreeGroupRingResolution where
  m : ℕ → ℕ
  d : ∀ k, Matrix (Fin (m (k + 1))) (Fin (m k)) (MonoidAlgebra ℤ Γ)
  e : Fin (m 0) → (S →₀ ℤ)
  surj : ∀ y, ∃ x : Fin (m 0) → MonoidAlgebra ℤ Γ, ∑ i, permutationGroupRingAction (x i) (e i) = y
  ex0 : ∀ x : Fin (m 0) → MonoidAlgebra ℤ Γ, ∑ i, permutationGroupRingAction (x i) (e i) = 0 ↔ ∃ z, x = z ᵥ* d 0
  ex : ∀ k (x : Fin (m (k + 1)) → MonoidAlgebra ℤ Γ), x ᵥ* d k = 0 ↔ ∃ z, x = z ᵥ* d (k + 1)
def groupRingAction₂ {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N) (r : MonoidAlgebra ℤ Γ)
    (v : N) : N := r.coeff.sum fun g c => c • ρ g v
def dH {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N) {a b : ℕ}
    (A : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ)) (φ : Fin b → N) : Fin a → N := fun i => ∑ j, groupRingAction₂ ρ (A i j) (φ j)
def dT {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N) {a b : ℕ}
    (A : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ)) (y : Fin a → N) : Fin b → N :=
  fun j => ∑ i, (A i j).coeff.sum fun g c => c • ρ g⁻¹ (y i)
variable (Γ S) in
def CohomologicalDimensionLe {Y : Type} [MulAction Γ Y] (𝒮 : InvariantDownwardFamily Γ Y) (n : ℕ) : Prop :=
  ∀ (Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N) (j : ℕ), n < j →
    Subsingleton (groupCohomology (ArithmeticGroupCohomology.funRep S (Rep.of ρ)) j) ∧ Subsingleton (Hcs 𝒮 (ArithmeticGroupCohomology.funRep S (Rep.of ρ)) j)
end IntegralDuality
end
end
section
open scoped Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.GroupRingExtSplitting
variable {Γ : Type} [Group Γ] {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N)

theorem groupRingAction_single (g : Γ) (c : ℤ) (v : N) : groupRingAction₂ ρ (MonoidAlgebra.single g c) v = c • ρ g v := by
  unfold groupRingAction₂; rw [MonoidAlgebra.coeff_single]; exact Finsupp.sum_single_index (zero_smul _ _)

theorem groupRingAction_add_left (r s : MonoidAlgebra ℤ Γ) (v : N) : groupRingAction₂ ρ (r + s) v = groupRingAction₂ ρ r v + groupRingAction₂ ρ s v := by
  unfold groupRingAction₂; rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem groupRingAction_add_right (r : MonoidAlgebra ℤ Γ) (v w : N) : groupRingAction₂ ρ r (v + w) = groupRingAction₂ ρ r v + groupRingAction₂ ρ r w := by
  unfold groupRingAction₂; simp only [map_add, smul_add]; exact Finsupp.sum_add

def groupRingActionLeftHom (v : N) : MonoidAlgebra ℤ Γ →+ N := AddMonoidHom.mk' (fun r => groupRingAction₂ ρ r v) (fun r s => groupRingAction_add_left ρ r s v)

def groupRingActionRightHom (r : MonoidAlgebra ℤ Γ) : N →+ N := AddMonoidHom.mk' (groupRingAction₂ ρ r) (groupRingAction_add_right ρ r)

theorem groupRingAction_zero_left (v : N) : groupRingAction₂ ρ 0 v = 0 := map_zero (groupRingActionLeftHom ρ v)
theorem groupRingAction_zero_right (r : MonoidAlgebra ℤ Γ) : groupRingAction₂ ρ r (0 : N) = 0 := map_zero (groupRingActionRightHom ρ r)
theorem groupRingAction_sub_left (r s : MonoidAlgebra ℤ Γ) (v : N) : groupRingAction₂ ρ (r - s) v = groupRingAction₂ ρ r v - groupRingAction₂ ρ s v :=
  map_sub (groupRingActionLeftHom ρ v) r s
theorem groupRingAction_sum_left {ι : Type} (s : Finset ι) (f : ι → MonoidAlgebra ℤ Γ) (v : N) :
    groupRingAction₂ ρ (∑ i ∈ s, f i) v = ∑ i ∈ s, groupRingAction₂ ρ (f i) v := map_sum (groupRingActionLeftHom ρ v) f s
theorem groupRingAction_sum_right {ι : Type} (s : Finset ι) (r : MonoidAlgebra ℤ Γ) (f : ι → N) :
    groupRingAction₂ ρ r (∑ i ∈ s, f i) = ∑ i ∈ s, groupRingAction₂ ρ r (f i) := map_sum (groupRingActionRightHom ρ r) f s

theorem groupRingAction_mul (r s : MonoidAlgebra ℤ Γ) (v : N) : groupRingAction₂ ρ (r * s) v = groupRingAction₂ ρ r (groupRingAction₂ ρ s v) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, groupRingAction_zero_left, groupRingAction_zero_left]
  | add r₁ r₂ h₁ h₂ => rw [add_mul, groupRingAction_add_left, groupRingAction_add_left, h₁, h₂]
  | single g a =>
    induction s using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, groupRingAction_zero_left, groupRingAction_zero_right]
    | add s₁ s₂ h₁ h₂ => rw [mul_add, groupRingAction_add_left, groupRingAction_add_left, groupRingAction_add_right, h₁, h₂]
    | single h b =>
      rw [MonoidAlgebra.single_mul_single, groupRingAction_single, groupRingAction_single, groupRingAction_single, map_mul,
        Module.End.mul_apply, map_zsmul, smul_smul]

theorem groupRingAction_one (v : N) : groupRingAction₂ ρ 1 v = v := by
  rw [MonoidAlgebra.one_def, groupRingAction_single, map_one, Module.End.one_apply, one_smul]

def rowVectorPairing {b : ℕ} (x : Fin b → MonoidAlgebra ℤ Γ) (φ : Fin b → N) : N := ∑ k, groupRingAction₂ ρ (x k) (φ k)

theorem rowVectorPairing_vecMul {b c : ℕ} (x : Fin c → MonoidAlgebra ℤ Γ) (M : Matrix (Fin c) (Fin b) (MonoidAlgebra ℤ Γ))
    (φ : Fin b → N) : rowVectorPairing ρ (x ᵥ* M) φ = rowVectorPairing ρ x (dH ρ M φ) := by
  simp only [rowVectorPairing, dH, Matrix.vecMul, dotProduct, groupRingAction_sum_left, groupRingAction_mul, groupRingAction_sum_right]
  exact Finset.sum_comm

theorem rowVectorPairing_zero {b : ℕ} (x : Fin b → MonoidAlgebra ℤ Γ) : rowVectorPairing ρ x (0 : Fin b → N) = 0 := by
  simp [rowVectorPairing, groupRingAction_zero_right]

theorem rowVectorPairing_sub {b : ℕ} (x y : Fin b → MonoidAlgebra ℤ Γ) (φ : Fin b → N) :
    rowVectorPairing ρ (x - y) φ = rowVectorPairing ρ x φ - rowVectorPairing ρ y φ := by
  simp only [rowVectorPairing, Pi.sub_apply, groupRingAction_sub_left, Finset.sum_sub_distrib]

theorem rowVectorPairing_single {b : ℕ} (i : Fin b) (φ : Fin b → N) : rowVectorPairing ρ (Pi.single i 1) φ = φ i := by
  unfold rowVectorPairing
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, groupRingAction_zero_left])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, groupRingAction_one]

theorem matrix_action_mul {a b c : ℕ} (M : Matrix (Fin c) (Fin b) (MonoidAlgebra ℤ Γ)) (P : Matrix (Fin b) (Fin a) (MonoidAlgebra ℤ Γ))
    (φ : Fin a → N) : dH ρ (M * P) φ = dH ρ M (dH ρ P φ) := by
  funext i
  have : dH ρ (M * P) φ i = rowVectorPairing ρ (M i ᵥ* P) φ := by
    simp only [dH, rowVectorPairing, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [this, rowVectorPairing_vecMul]; rfl

theorem ext_split {a b c : ℕ} (A : Matrix (Fin b) (Fin a) (MonoidAlgebra ℤ Γ))
    (B : Matrix (Fin c) (Fin b) (MonoidAlgebra ℤ Γ)) (Q : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ))
    (hA : ∀ x : Fin b → MonoidAlgebra ℤ Γ, x ᵥ* A = 0 → ∃ z, x = z ᵥ* B) (hQ : A * Q * A = A)
    (φ : Fin b → N) (hφ : dH ρ B φ = 0) : φ = dH ρ A (dH ρ Q φ) := by
  funext i
  rw [← matrix_action_mul]
  have hx : ((A * Q) i - Pi.single i 1) ᵥ* A = 0 := by
    rw [Matrix.sub_vecMul, Matrix.single_one_vecMul]
    have : (A * Q) i ᵥ* A = (A * Q * A) i := by
      funext l; simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply]
    rw [this, hQ]; exact sub_self _
  obtain ⟨z, hz⟩ := hA _ hx
  have h0 : rowVectorPairing ρ ((A * Q) i - Pi.single i 1) φ = 0 := by rw [hz, rowVectorPairing_vecMul, hφ, rowVectorPairing_zero]
  rw [rowVectorPairing_sub, rowVectorPairing_single] at h0
  have : rowVectorPairing ρ ((A * Q) i) φ = dH ρ (A * Q) φ i := rfl
  rw [this] at h0
  exact (sub_eq_zero.1 h0).symm

end IntegralDuality.GroupRingExtSplitting
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.TensorShortExact
open CategoryTheory TensorProduct
open scoped Classical
variable {k Γ : Type} [CommRing k] [Group Γ]
abbrev tens (N M : Rep.{0} k Γ) : Rep.{0} k Γ := Rep.of (N.ρ.tprod M.ρ)
def tensL {N N' : Rep.{0} k Γ} (f : N ⟶ N') (M : Rep.{0} k Γ) : tens N M ⟶ tens N' M :=
  Rep.ofHom ⟨TensorProduct.map f.hom.toLinearMap LinearMap.id, fun g => TensorProduct.ext' fun x y => by
    simp [Representation.tprod_apply, Rep.hom_comm_apply]⟩
def tensorMapRight (N : Rep.{0} k Γ) {M M' : Rep.{0} k Γ} (f : M ⟶ M') : tens N M ⟶ tens N M' :=
  Rep.ofHom ⟨TensorProduct.map LinearMap.id f.hom.toLinearMap, fun g => TensorProduct.ext' fun x y => by
    simp [Representation.tprod_apply, Rep.hom_comm_apply]⟩
theorem tensorMapLeft_tmul {N N' : Rep.{0} k Γ} (f : N ⟶ N') (M : Rep.{0} k Γ) (x : N) (y : M) :
    (tensL f M).hom (x ⊗ₜ y) = f.hom x ⊗ₜ y := rfl
theorem tensorMapRight_tmul (N : Rep.{0} k Γ) {M M' : Rep.{0} k Γ} (f : M ⟶ M') (x : N) (y : M) :
    (tensorMapRight N f).hom (x ⊗ₜ y) = x ⊗ₜ f.hom y := rfl
def piRho {J : Type} (N : J → Rep.{0} k Γ) : Representation k Γ (∀ j, N j) where
  toFun γ := LinearMap.pi fun j => (N j).ρ γ ∘ₗ LinearMap.proj j
  map_one' := by ext x j; simp
  map_mul' a b := by ext x j; simp
abbrev piRep {J : Type} (N : J → Rep.{0} k Γ) : Rep.{0} k Γ := Rep.of (piRho N)
def piProj {J : Type} (N : J → Rep.{0} k Γ) (j : J) : piRep N ⟶ N j :=
  Rep.ofHom ⟨LinearMap.proj (R := k) (φ := fun j => N j) j, fun g => LinearMap.ext fun x => by simp [piRho]⟩
theorem piProj_apply {J : Type} (N : J → Rep.{0} k Γ) (j : J) (x : piRep N) : (piProj N j).hom x = x j := by
  simp [piProj]
theorem shortExact_of (X : ShortComplex (Rep.{0} k Γ)) (h1 : Function.Injective X.f.hom)
    (h2 : Function.Surjective X.g.hom) (h3 : ∀ y, X.g.hom y = 0 → ∃ x, X.f.hom x = y) : X.ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful (F := forget₂ (Rep.{0} k Γ) (ModuleCat k)),
      ShortComplex.moduleCat_exact_iff]
    intro y hy
    exact h3 y hy
  mono_f := (Rep.mono_iff_injective _).2 h1
  epi_g := (Rep.epi_iff_surjective _).2 h2
end IntegralDuality.TensorShortExact
namespace IntegralDuality.TensorShortExact
open CategoryTheory TensorProduct Representation
open scoped Classical MonoidAlgebra
variable {k Γ : Type} [CommRing k] [Group Γ]
abbrev inducedFromBot (A : Rep.{0} k Γ) : Rep.{0} k Γ := Rep.ind (⊥ : Subgroup Γ).subtype (Rep.res (⊥ : Subgroup Γ).subtype A)
def toIndL (A : Rep.{0} k Γ) : A ⊗[k] k[Γ] →ₗ[k] (inducedFromBot A : Type) :=
  TensorProduct.lift ((Finsupp.linearCombination k fun g : Γ =>
      IndV.mk (⊥ : Subgroup Γ).subtype (Rep.res (⊥ : Subgroup Γ).subtype A).ρ g⁻¹ ∘ₗ A.ρ g⁻¹) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) ∘ₗ (TensorProduct.comm _ _ _).toLinearMap
theorem toIndL_tmul (A : Rep.{0} k Γ) (a : A) (g : Γ) (c : k) :
    toIndL A (a ⊗ₜ MonoidAlgebra.single g c) = c • IndV.mk (⊥ : Subgroup Γ).subtype (Rep.res (⊥ : Subgroup Γ).subtype A).ρ g⁻¹ (A.ρ g⁻¹ a) := by
  simp [toIndL]
def ofIndL (A : Rep.{0} k Γ) : (inducedFromBot A : Type) →ₗ[k] A ⊗[k] k[Γ] :=
  Coinvariants.lift (Representation.tprod ((Representation.leftRegular k Γ).comp (⊥ : Subgroup Γ).subtype)
      (Rep.res (⊥ : Subgroup Γ).subtype A).ρ)
    (TensorProduct.lift ((Finsupp.linearCombination k fun h : Γ =>
      (TensorProduct.mk k A k[Γ]).flip (MonoidAlgebra.single h⁻¹ 1) ∘ₗ A.ρ h⁻¹) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)) fun x => by
    obtain rfl : x = 1 := Subsingleton.elim _ _
    rw [map_one]; rfl
theorem ofIndL_mk (A : Rep.{0} k Γ) (a : A) (h : Γ) :
    ofIndL A (Coinvariants.mk _ (MonoidAlgebra.single h 1 ⊗ₜ a)) = A.ρ h⁻¹ a ⊗ₜ MonoidAlgebra.single h⁻¹ 1 := by
  simp [ofIndL]
theorem of_to (A : Rep.{0} k Γ) : ofIndL A ∘ₗ toIndL A = LinearMap.id := by
  ext a g
  simp only [LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
    TensorProduct.curry_apply, MonoidAlgebra.lsingle_apply, LinearMap.id_apply]
  rw [toIndL_tmul, one_smul]
  erw [ofIndL_mk]
  simp
theorem to_of (A : Rep.{0} k Γ) : toIndL A ∘ₗ ofIndL A = LinearMap.id := by
  refine IndV.hom_ext _ _ fun h => LinearMap.ext fun a => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  erw [ofIndL_mk, toIndL_tmul, one_smul]
  simp
theorem toIndL_comm (A : Rep.{0} k Γ) (γ : Γ) :
    toIndL A ∘ₗ Representation.tprod A.ρ (Representation.leftRegular k Γ) γ = (inducedFromBot A).ρ γ ∘ₗ toIndL A := by
  ext a g
  simp only [LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
    TensorProduct.curry_apply, Representation.tprod_apply, TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply]
  rw [Representation.ofMulAction_single, toIndL_tmul, toIndL_tmul, one_smul, one_smul]
  erw [Representation.ind_mk]
  rw [smul_eq_mul, mul_inv_rev, map_mul, Module.End.mul_apply, ← Module.End.mul_apply (A.ρ γ⁻¹), ← map_mul,
    inv_mul_cancel, map_one, Module.End.one_apply]
def indEquiv (A : Rep.{0} k Γ) : (A ⊗[k] k[Γ]) ≃ₗ[k] (inducedFromBot A : Type) :=
  LinearEquiv.ofLinearMap (toIndL A) (ofIndL A) (to_of A) (of_to A)
theorem acyc (A : Rep.{0} k Γ) (n : ℕ) :
    Limits.IsZero (groupHomology (MonoidalCategory.tensorObj A (Rep.leftRegular k Γ)) (n + 1)) := by
  have e := groupHomology.mapIso (A := MonoidalCategory.tensorObj A (Rep.leftRegular k Γ)) (B := inducedFromBot A)
    (MulEquiv.refl Γ) (indEquiv A) (fun g => toIndL_comm A g) (n + 1)
  refine Limits.IsZero.of_iso ?_ e
  exact Limits.IsZero.of_iso (isZero_groupHomology_succ_of_subsingleton _ n)
    (groupHomology.indIso _ _ (n + 1))
end IntegralDuality.TensorShortExact
namespace IntegralDuality.TensorShortExact
open CategoryTheory MonoidalCategory
open scoped Classical
variable {k Γ : Type} [CommRing k] [Group Γ]
theorem δ_nat {X X' : ShortComplex (Rep.{0} k Γ)} (hX : X.ShortExact) (hX' : X'.ShortExact) (φ : X ⟶ X')
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hX i j hij ≫ groupHomology.map (MonoidHom.id Γ) φ.τ₁ j =
      groupHomology.map (MonoidHom.id Γ) φ.τ₃ i ≫ groupHomology.δ hX' i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality ((groupHomology.chainsFunctor k Γ).mapShortComplex.map φ)
    (groupHomology.map_chainsFunctor_shortExact hX) (groupHomology.map_chainsFunctor_shortExact hX') i j hij
def freeIso (N : Rep.{0} k Γ) (α : Type) :
    N ⊗ Rep.free k Γ α ≅ (N ⊗ Rep.trivial k Γ (MonoidAlgebra k α)) ⊗ Rep.leftRegular k Γ :=
  whiskerLeftIso N (Rep.leftRegularTensorTrivialIsoFree k Γ α).symm ≪≫ whiskerLeftIso N (β_ _ _) ≪≫ (α_ _ _ _).symm
theorem isZero_groupHomology_tensor_free (N : Rep.{0} k Γ) (α : Type) (n : ℕ) : Limits.IsZero (groupHomology (N ⊗ Rep.free k Γ α) (n + 1)) :=
  (IntegralDuality.TensorShortExact.acyc _ n).of_iso ((groupHomology.functor k Γ (n + 1)).mapIso (freeIso N α))
theorem whiskerLeft_hom_tmul (N : Rep.{0} k Γ) {A B : Rep.{0} k Γ} (f : A ⟶ B) (x : N) (y : A) :
    (N ◁ f).hom (x ⊗ₜ y) = x ⊗ₜ f.hom y := rfl
theorem whiskerRight_hom_tmul {A B : Rep.{0} k Γ} (f : A ⟶ B) (N : Rep.{0} k Γ) (x : A) (y : N) :
    (f ▷ N).hom (x ⊗ₜ y) = f.hom x ⊗ₜ y := rfl
theorem facts {X : ShortComplex (Rep.{0} k Γ)} (hX : X.ShortExact) : Function.Injective X.f.hom ∧
    Function.Surjective X.g.hom ∧ Function.Exact X.f.hom X.g.hom := by
  refine ⟨(Rep.mono_iff_injective _).1 hX.mono_f, (Rep.epi_iff_surjective _).1 hX.epi_g, ?_⟩
  have := (hX.exact.map (forget₂ (Rep.{0} k Γ) (ModuleCat k))).moduleCat_range_eq_ker
  exact LinearMap.exact_iff.2 this.symm
abbrev tX (N : Rep.{0} k Γ) (X : ShortComplex (Rep.{0} k Γ)) : ShortComplex (Rep.{0} k Γ) := X.map (tensorLeft N)
theorem tensor_shortExact_of_projective (N : Rep.{0} k Γ) {X : ShortComplex (Rep.{0} k Γ)} (hX : X.ShortExact)
    [Module.Projective k X.X₃] : (tX N X).ShortExact := by
  obtain ⟨h1, h2, h3⟩ := facts hX
  refine IntegralDuality.TensorShortExact.shortExact_of _ ?_ ?_ ?_
  · exact LinearMap.lTensor_injective_of_exact_of_flat X.g.hom.toLinearMap h2 X.f.hom.toLinearMap h1 h3 N
  · exact LinearMap.lTensor_surjective N (g := X.g.hom.toLinearMap) h2
  · intro y hy
    exact (lTensor_exact N h3 h2 y).1 hy
end IntegralDuality.TensorShortExact
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ProductComparisonFG
open CategoryTheory MonoidalCategory IntegralDuality.TensorShortExact
open scoped Classical
variable {k Γ : Type} [CommRing k] [Group Γ]
def cmp {J : Type} (N : J → Rep.{0} k Γ) (M : Rep.{0} k Γ) (r : ℕ) (x : groupHomology (piRep N ⊗ M) r) :
    ∀ j, groupHomology (N j ⊗ M) r :=
  fun j => (groupHomology.map (MonoidHom.id Γ) (piProj N j ▷ M) r).hom x
theorem cmp_apply {J : Type} (N : J → Rep.{0} k Γ) (M : Rep.{0} k Γ) (r : ℕ) (x : groupHomology (piRep N ⊗ M) r) (j : J) :
    cmp N M r x j = (groupHomology.map (MonoidHom.id Γ) (piProj N j ▷ M) r).hom x := rfl
def HomologyCommutesWithProducts (M : Rep.{0} k Γ) (r : ℕ) : Prop := ∀ (J : Type) (N : J → Rep.{0} k Γ), Function.Bijective (cmp N M r)
def eN (N : Rep.{0} k Γ) (α : Type) : groupHomology (N ⊗ Rep.free k Γ α) 0 ≃ₗ[k] (α →₀ N) :=
  (groupHomology.H0Iso (N ⊗ Rep.free k Γ α)).toLinearEquiv ≪≫ₗ Rep.coinvariantsTensorFreeLEquiv N α
theorem zerothHomology_tensor_free_equiv_naturality {N N' : Rep.{0} k Γ} (f : N ⟶ N') (α : Type) (x : groupHomology (N ⊗ Rep.free k Γ α) 0) :
    eN N' α ((groupHomology.map (MonoidHom.id Γ) (f ▷ Rep.free k Γ α) 0).hom x) =
      Finsupp.mapRange.linearMap f.hom.toLinearMap (eN N α x) := by
  simp only [eN, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]
  rw [groupHomology.map_id_comp_H0Iso_hom_apply]
  generalize (groupHomology.H0Iso (N ⊗ Rep.free k Γ α)).hom.hom x = y
  have key : (Rep.coinvariantsTensorFreeLEquiv N' α).toLinearMap ∘ₗ
      ((Rep.coinvariantsFunctor k Γ).map (f ▷ Rep.free k Γ α)).hom =
      Finsupp.mapRange.linearMap f.hom.toLinearMap ∘ₗ (Rep.coinvariantsTensorFreeLEquiv N α).toLinearMap := by
    refine Representation.Coinvariants.hom_ext <| TensorProduct.ext <| LinearMap.ext fun a =>
      Finsupp.lhom_ext' fun i => MonoidAlgebra.lhom_ext' fun g => LinearMap.ext fun c => ?_
    simp [Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single, Rep.hom_comm_apply]
  exact LinearMap.congr_fun key y
theorem sub_of_isZero {M : ModuleCat k} (h : Limits.IsZero M) : Subsingleton M :=
  (ModuleCat.isZero_iff_subsingleton).1 h
theorem commutes_products_free (m r : ℕ) : HomologyCommutesWithProducts (Rep.free k Γ (Fin m)) r := by
  intro J N
  cases r with
  | succ s =>
    have := sub_of_isZero (IntegralDuality.TensorShortExact.isZero_groupHomology_tensor_free (piRep N) (Fin m) s)
    have : ∀ j, Subsingleton (groupHomology (N j ⊗ Rep.free k Γ (Fin m)) (s + 1)) :=
      fun j => sub_of_isZero (IntegralDuality.TensorShortExact.isZero_groupHomology_tensor_free (N j) (Fin m) s)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  | zero =>
    have h : cmp N (Rep.free k Γ (Fin m)) 0 = fun x j =>
        (eN (N j) (Fin m)).symm (Finsupp.mapRange.linearMap (piProj N j).hom.toLinearMap (eN (piRep N) (Fin m) x)) := by
      funext x j
      rw [← zerothHomology_tensor_free_equiv_naturality, LinearEquiv.symm_apply_apply]
      rfl
    rw [h]
    refine ⟨fun x x' hx => (eN (piRep N) (Fin m)).injective ?_, fun z => ?_⟩
    · ext i j
      have := congrArg (fun t => eN (N j) (Fin m) (t j)) hx
      simp only [LinearEquiv.apply_symm_apply] at this
      exact congrArg (fun t : Fin m →₀ N j => t i) this
    · refine ⟨(eN (piRep N) (Fin m)).symm (Finsupp.equivFunOnFinite.symm fun i j => eN (N j) (Fin m) (z j) i), ?_⟩
      funext j
      simp only
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_eq]
      ext i
      simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
        Representation.IntertwiningMap.toLinearMap_apply]
      exact piProj_apply N j _
end IntegralDuality.ProductComparisonFG
namespace IntegralDuality.ProductComparisonFG
open CategoryTheory MonoidalCategory IntegralDuality.TensorShortExact TensorProduct
open scoped Classical
variable {k Γ : Type} [CommRing k] [Group Γ]
def psi (M : Rep.{0} k Γ) : MonoidAlgebra k Γ ⊗[k] M →ₗ[k] M :=
  TensorProduct.lift ((Finsupp.linearCombination k fun g : Γ => M.ρ g⁻¹) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
theorem psi_tmul (M : Rep.{0} k Γ) (g : Γ) (c : k) (x : M) : psi M (MonoidAlgebra.single g c ⊗ₜ x) = c • M.ρ g⁻¹ x := by
  simp [psi]
theorem psi_inv (M : Rep.{0} k Γ) (γ : Γ) : psi M ∘ₗ (Representation.tprod (Representation.leftRegular k Γ) M.ρ) γ = psi M := by
  ext g x
  simp [psi_tmul, mul_inv_rev]
def gen (M : Rep.{0} k Γ) (s : Finset M) : Submodule k M := Submodule.span k {v | ∃ g : Γ, ∃ x ∈ s, v = M.ρ g x}
theorem gen_mono (M : Rep.{0} k Γ) {s t : Finset M} (h : s ⊆ t) : gen M s ≤ gen M t :=
  Submodule.span_mono fun _ ⟨g, x, hx, e⟩ => ⟨g, x, h hx, e⟩
theorem fin_supp (M : Rep.{0} k Γ) (J : Type) (u : TensorProduct k (piRep fun _ : J => Rep.leftRegular k Γ) M) :
    ∃ s : Finset M, ∀ j, psi M ((piProj (fun _ : J => Rep.leftRegular k Γ) j ▷ M).hom u) ∈ gen M s := by
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun j => by simp⟩
  | tmul p x =>
    refine ⟨{x}, fun j => ?_⟩
    rw [IntegralDuality.TensorShortExact.whiskerRight_hom_tmul]
    generalize (piProj (fun _ : J => Rep.leftRegular k Γ) j).hom p = a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [TensorProduct.add_tmul, map_add]; exact add_mem ha hb
    | single g c =>
      rw [psi_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g⁻¹, x, Finset.mem_singleton_self x, rfl⟩)
  | add u v hu hv =>
    obtain ⟨s, hs⟩ := hu
    obtain ⟨t, ht⟩ := hv
    refine ⟨s ∪ t, fun j => ?_⟩
    rw [map_add, map_add]
    exact add_mem (gen_mono M Finset.subset_union_left (hs j)) (gen_mono M Finset.subset_union_right (ht j))
def regularTensorH0Lift (M : Rep.{0} k Γ) : groupHomology (Rep.leftRegular k Γ ⊗ M) 0 →ₗ[k] M :=
  Representation.Coinvariants.lift _ (psi M) (psi_inv M) ∘ₗ (groupHomology.H0Iso (Rep.leftRegular k Γ ⊗ M)).hom.hom
theorem regularTensorH0Lift_map (M : Rep.{0} k Γ) {P : Rep.{0} k Γ} (f : P ⟶ Rep.leftRegular k Γ) (u : TensorProduct k P M) :
    regularTensorH0Lift M ((groupHomology.map (MonoidHom.id Γ) (f ▷ M) 0).hom
      ((groupHomology.H0Iso (P ⊗ M)).inv.hom (Representation.Coinvariants.mk _ u))) = psi M ((f ▷ M).hom u) := by
  simp only [regularTensorH0Lift, LinearMap.comp_apply]
  rw [groupHomology.map_id_comp_H0Iso_hom_apply]
  simp
theorem regularTensorH0Lift_mk (M : Rep.{0} k Γ) (t : TensorProduct k (Rep.leftRegular k Γ) M) :
    regularTensorH0Lift M ((groupHomology.H0Iso (Rep.leftRegular k Γ ⊗ M)).inv.hom (Representation.Coinvariants.mk _ t)) = psi M t := by
  simp [regularTensorH0Lift]
theorem fg_of (M : Rep.{0} k Γ) (h : Function.Surjective (cmp (fun _ : M => Rep.leftRegular k Γ) M 0)) :
    ∃ s : Finset M, gen M s = ⊤ := by
  obtain ⟨w, hw⟩ := h fun y => (groupHomology.H0Iso _).inv.hom
    (Representation.Coinvariants.mk _ (MonoidAlgebra.single (1 : Γ) (1 : k) ⊗ₜ[k] y))
  obtain ⟨u, hu⟩ := Representation.Coinvariants.mk_surjective _ ((groupHomology.H0Iso _).hom.hom w)
  obtain ⟨s, hs⟩ := fin_supp M M u
  refine ⟨s, eq_top_iff.2 fun y _ => ?_⟩
  have e2 := regularTensorH0Lift_map M (piProj (fun _ : M => Rep.leftRegular k Γ) y) u
  have hw' := congrFun hw y
  rw [cmp_apply] at hw'
  rw [show (groupHomology.H0Iso _).inv.hom (Representation.Coinvariants.mk _ u) = w by
    rw [hu]; simp, hw', regularTensorH0Lift_mk, psi_tmul] at e2
  simp only [inv_one, map_one, Module.End.one_apply, one_smul] at e2
  rw [e2]
  exact hs y
end IntegralDuality.ProductComparisonFG
namespace IntegralDuality.ProductComparisonFG
variable {J A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  {A' B' C' D' : J → Type} [∀ j, AddCommGroup (A' j)] [∀ j, AddCommGroup (B' j)] [∀ j, AddCommGroup (C' j)]
  [∀ j, AddCommGroup (D' j)]
theorem four (f : A →+ B) (g : B →+ C) (h : C →+ D) (f' : ∀ j, A' j →+ B' j) (g' : ∀ j, B' j →+ C' j)
    (h' : ∀ j, C' j →+ D' j) (a : A →+ ∀ j, A' j) (b : B →+ ∀ j, B' j) (c : C →+ ∀ j, C' j) (d : D →+ ∀ j, D' j)
    (hf' : ∀ j, Function.Injective (f' j)) (e1 : Function.Exact f g) (e2 : Function.Exact g h)
    (e1' : ∀ j, Function.Exact (f' j) (g' j)) (e2' : ∀ j, Function.Exact (g' j) (h' j))
    (s1 : ∀ x j, b (f x) j = f' j (a x j)) (s2 : ∀ x j, c (g x) j = g' j (b x j)) (s3 : ∀ x j, d (h x) j = h' j (c x j))
    (ha : Function.Bijective a) (hc : Function.Bijective c) (hd : Function.Injective d) : Function.Bijective b := by
  refine ⟨(injective_iff_map_eq_zero b).2 fun x hx => ?_, fun z => ?_⟩
  · have hg : g x = 0 := (injective_iff_map_eq_zero c).1 hc.1 _ (funext fun j => by rw [s2, hx]; simp)
    obtain ⟨y, rfl⟩ := (e1 x).1 hg
    have : a y = 0 := funext fun j => (injective_iff_map_eq_zero (f' j)).1 (hf' j) _ (by rw [← s1, hx]; rfl)
    rw [(injective_iff_map_eq_zero a).1 ha.1 _ this, map_zero]
  · obtain ⟨w, hw⟩ := hc.2 fun j => g' j (z j)
    have hh : h w = 0 := (injective_iff_map_eq_zero d).1 hd _ (funext fun j => by
      rw [s3, hw]; exact (e2' j (g' j (z j))).2 ⟨z j, rfl⟩)
    obtain ⟨x₀, rfl⟩ := (e2 w).1 hh
    have ht : ∀ j, ∃ t, f' j t = z j - b x₀ j := fun j => (e1' j _).1 (by
      rw [map_sub, ← s2, hw, sub_self])
    choose t ht using ht
    obtain ⟨y, hy⟩ := ha.2 t
    refine ⟨x₀ + f y, funext fun j => ?_⟩
    rw [map_add, Pi.add_apply, s1, hy, ht, add_sub_cancel]
end IntegralDuality.ProductComparisonFG
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.FreeLiftKernelStep
open CategoryTheory MonoidalCategory
open scoped Classical
variable {k Γ : Type} [CommRing k] [Group Γ]
def kerS {F M : Rep.{0} k Γ} (f : F ⟶ M) : Submodule k F := LinearMap.ker f.hom.toLinearMap
theorem kerS_inv {F M : Rep.{0} k Γ} (f : F ⟶ M) (g : Γ) : kerS f ≤ (kerS f).comap (F.ρ g) := fun v hv => by
  simp only [kerS, Submodule.mem_comap, LinearMap.mem_ker, Representation.IntertwiningMap.toLinearMap_apply] at hv ⊢
  rw [Rep.hom_comm_apply, hv, map_zero]
abbrev kernelRep₂ {F M : Rep.{0} k Γ} (f : F ⟶ M) : Rep.{0} k Γ := Rep.subrepresentation F (kerS f) (kerS_inv f)
def sc {F M : Rep.{0} k Γ} (f : F ⟶ M) : ShortComplex (Rep.{0} k Γ) :=
  ShortComplex.mk (Rep.subtype F (kerS f) (kerS_inv f)) f (by
    ext v
    exact v.2)
theorem sc_shortExact {F M : Rep.{0} k Γ} (f : F ⟶ M) (hf : Function.Surjective f.hom) : (sc f).ShortExact :=
  IntegralDuality.TensorShortExact.shortExact_of _ Subtype.val_injective hf fun y hy => ⟨⟨y, hy⟩, rfl⟩
theorem ker_proj {F M : Rep.{0} k Γ} (f : F ⟶ M) (hf : Function.Surjective f.hom) [Module.Projective k M]
    [Module.Projective k F] : Module.Projective k (kernelRep₂ f) := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property f.hom.toLinearMap LinearMap.id hf
  let r : F →ₗ[k] kerS f := LinearMap.codRestrict (kerS f) (LinearMap.id - σ ∘ₗ f.hom.toLinearMap) fun v => by
    simp only [kerS, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    rw [← LinearMap.comp_apply f.hom.toLinearMap σ, hσ]
    simp
  exact Module.Projective.of_split (kerS f).subtype r (LinearMap.ext fun v => Subtype.ext (by
    simp [r, show f.hom v.1 = 0 from v.2]))
end IntegralDuality.FreeLiftKernelStep
namespace IntegralDuality.FreeLiftKernelStep
open CategoryTheory MonoidalCategory IntegralDuality.TensorShortExact IntegralDuality.ProductComparisonFG
open scoped Classical
variable {k Γ : Type} [CommRing k] [Group Γ]
def piTensorHomologyComparison {J : Type} (N : J → Rep.{0} k Γ) (M : Rep.{0} k Γ) (r : ℕ) :
    groupHomology (piRep N ⊗ M) r →ₗ[k] ∀ j, groupHomology (N j ⊗ M) r :=
  LinearMap.pi fun j => (groupHomology.map (MonoidHom.id Γ) (piProj N j ▷ M) r).hom
theorem piTensorHomologyComparison_apply {J : Type} (N : J → Rep.{0} k Γ) (M : Rep.{0} k Γ) (r : ℕ) (x) : piTensorHomologyComparison N M r x = cmp N M r x := rfl
abbrev phi {N N' : Rep.{0} k Γ} (p : N ⟶ N') (X : ShortComplex (Rep.{0} k Γ)) :
    IntegralDuality.TensorShortExact.tX N X ⟶ IntegralDuality.TensorShortExact.tX N' X :=
  X.mapNatTrans ((curriedTensor (Rep.{0} k Γ)).map p)
theorem bij_of_iso {A B : ModuleCat k} (f : A ⟶ B) [IsIso f] : Function.Bijective f.hom :=
  ConcreteCategory.bijective_of_isIso f
theorem pc_kerR_succ_dimensionShift {F M : Rep.{0} k Γ} (f : F ⟶ M) (hf : Function.Surjective f.hom) [Module.Projective k M]
    (hFa : ∀ (N : Rep.{0} k Γ) r, Limits.IsZero (groupHomology (N ⊗ F) (r + 1))) (s : ℕ) (hM : HomologyCommutesWithProducts M (s + 2)) :
    HomologyCommutesWithProducts (kernelRep₂ f) (s + 1) := by
  intro J N
  have hX := sc_shortExact f hf
  have : Module.Projective k (sc f).X₃ := ‹Module.Projective k M›
  have hY := fun N' : Rep.{0} k Γ => IntegralDuality.TensorShortExact.tensor_shortExact_of_projective N' hX
  have hD : ∀ N' : Rep.{0} k Γ, Function.Bijective (groupHomology.δ (hY N') (s + 2) (s + 1) rfl).hom := fun N' => by
    have := groupHomology.isIso_δ_of_isZero (hY N') (s + 1) (hFa N' (s + 1)) (hFa N' s)
    exact bij_of_iso _
  have key : ∀ x j, cmp N (kernelRep₂ f) (s + 1) ((groupHomology.δ (hY (piRep N)) (s + 2) (s + 1) rfl).hom x) j =
      (groupHomology.δ (hY (N j)) (s + 2) (s + 1) rfl).hom (cmp N M (s + 2) x j) := by
    intro x j
    have := IntegralDuality.TensorShortExact.δ_nat (hY (piRep N)) (hY (N j)) (phi (piProj N j) (sc f)) (s + 2) (s + 1) rfl
    exact congrArg (fun t => t.hom x) this
  obtain ⟨hc1, hc2⟩ := hM J N
  refine ⟨fun a b hab => ?_, fun z => ?_⟩
  · obtain ⟨x, rfl⟩ := (hD _).2 a
    obtain ⟨y, rfl⟩ := (hD _).2 b
    refine congrArg _ (hc1 (funext fun j => (hD (N j)).1 ?_))
    rw [← key, ← key, hab]
  · choose w hw using fun j => (hD (N j)).2 (z j)
    obtain ⟨x, hx⟩ := hc2 w
    exact ⟨(groupHomology.δ (hY (piRep N)) (s + 2) (s + 1) rfl).hom x, funext fun j => (key x j).trans (by rw [hx]; exact hw j)⟩
end IntegralDuality.FreeLiftKernelStep
namespace IntegralDuality.FreeLiftKernelStep
open CategoryTheory MonoidalCategory IntegralDuality.TensorShortExact IntegralDuality.ProductComparisonFG
open scoped Classical
variable {k Γ : Type} [CommRing k] [Group Γ]
theorem groupHomology_map_tensor_exchange {P N K F : Rep.{0} k Γ} (p : P ⟶ N) (i : K ⟶ F) (r : ℕ) (x : groupHomology (P ⊗ K) r) :
    (groupHomology.map (B := N ⊗ F) (MonoidHom.id Γ) (p ▷ F) r).hom
      ((groupHomology.map (B := P ⊗ F) (MonoidHom.id Γ) (P ◁ i) r).hom x) =
    (groupHomology.map (B := N ⊗ F) (MonoidHom.id Γ) (N ◁ i) r).hom
      ((groupHomology.map (B := N ⊗ K) (MonoidHom.id Γ) (p ▷ K) r).hom x) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← groupHomology.map_id_comp, ← groupHomology.map_id_comp,
    whisker_exchange]
theorem pc_kerR_zero_dimensionShift {F M : Rep.{0} k Γ} (f : F ⟶ M) (hf : Function.Surjective f.hom) [Module.Projective k M]
    (hFa : ∀ (N : Rep.{0} k Γ) r, Limits.IsZero (groupHomology (N ⊗ F) (r + 1))) (hF0 : HomologyCommutesWithProducts F 0) (hM0 : HomologyCommutesWithProducts M 0)
    (hM1 : HomologyCommutesWithProducts M 1) : HomologyCommutesWithProducts (kernelRep₂ f) 0 := by
  intro J N
  have hX := sc_shortExact f hf
  have : Module.Projective k (sc f).X₃ := ‹Module.Projective k M›
  have hY := fun N' : Rep.{0} k Γ => IntegralDuality.TensorShortExact.tensor_shortExact_of_projective N' hX
  have e1 : ∀ N' : Rep.{0} k Γ, Function.Exact (groupHomology.δ (hY N') 1 0 rfl).hom
      (groupHomology.map (B := N' ⊗ F) (MonoidHom.id Γ) (N' ◁ (sc f).f) 0).hom := fun N' =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (groupHomology.mapShortComplex₁_exact (hY N') (i := 1) (j := 0) rfl)
  have e2 : ∀ N' : Rep.{0} k Γ, Function.Exact (groupHomology.map (B := N' ⊗ F) (MonoidHom.id Γ) (N' ◁ (sc f).f) 0).hom
      (groupHomology.map (B := N' ⊗ M) (MonoidHom.id Γ) (N' ◁ f) 0).hom := fun N' =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (groupHomology.mapShortComplex₂_exact (hY N') 0)
  have hi : ∀ N' : Rep.{0} k Γ, Function.Injective (groupHomology.δ (hY N') 1 0 rfl).hom := fun N' => by
    have := groupHomology.mono_δ_of_isZero (hY N') 0 (hFa N' 0)
    exact (ModuleCat.mono_iff_injective _).1 this
  have s1 : ∀ x j, piTensorHomologyComparison N (kernelRep₂ f) 0 ((groupHomology.δ (hY (piRep N)) 1 0 rfl).hom x) j =
      (groupHomology.δ (hY (N j)) 1 0 rfl).hom (piTensorHomologyComparison N M 1 x j) := by
    intro x j
    have := IntegralDuality.TensorShortExact.δ_nat (hY (piRep N)) (hY (N j)) (phi (piProj N j) (sc f)) 1 0 rfl
    exact congrArg (fun t => t.hom x) this
  have b := IntegralDuality.ProductComparisonFG.four (groupHomology.δ (hY (piRep N)) 1 0 rfl).hom.toAddMonoidHom
    (groupHomology.map (B := piRep N ⊗ F) (MonoidHom.id Γ) (piRep N ◁ (sc f).f) 0).hom.toAddMonoidHom
    (groupHomology.map (B := piRep N ⊗ M) (MonoidHom.id Γ) (piRep N ◁ f) 0).hom.toAddMonoidHom
    (fun j => (groupHomology.δ (hY (N j)) 1 0 rfl).hom.toAddMonoidHom)
    (fun j => (groupHomology.map (B := N j ⊗ F) (MonoidHom.id Γ) (N j ◁ (sc f).f) 0).hom.toAddMonoidHom)
    (fun j => (groupHomology.map (B := N j ⊗ M) (MonoidHom.id Γ) (N j ◁ f) 0).hom.toAddMonoidHom)
    (piTensorHomologyComparison N M 1).toAddMonoidHom (piTensorHomologyComparison N (kernelRep₂ f) 0).toAddMonoidHom (piTensorHomologyComparison N F 0).toAddMonoidHom
    (piTensorHomologyComparison N M 0).toAddMonoidHom (fun j => hi (N j)) (e1 _) (e2 _) (fun j => e1 (N j)) (fun j => e2 (N j)) s1
    (fun x j => groupHomology_map_tensor_exchange (piProj N j) (sc f).f 0 x) (fun x j => groupHomology_map_tensor_exchange (piProj N j) f 0 x)
    (hM1 J N) (hF0 J N) (hM0 J N).1
  exact b
end IntegralDuality.FreeLiftKernelStep
namespace IntegralDuality.FreeLiftKernelStep
open CategoryTheory MonoidalCategory IntegralDuality.TensorShortExact IntegralDuality.ProductComparisonFG
open scoped Classical
variable {k Γ : Type} [CommRing k] [Group Γ]
structure Good (M : Rep.{0} k Γ) : Prop where
  proj : Module.Projective k M
  pc : ∀ r, HomologyCommutesWithProducts M r
theorem freeLift_apply (M : Rep.{0} k Γ) {m : ℕ} (x : Fin m → M) (i : Fin m) (g : Γ) (c : k) :
    (Rep.freeLift k Γ M x).hom (Finsupp.single i (MonoidAlgebra.single g c)) = c • M.ρ g (x i) := by
  simp [Representation.freeLift_single_single]
theorem step (M : Rep.{0} k Γ) (hM : Good M) : ∃ (m : ℕ) (x : Fin m → M),
    Function.Surjective (Rep.freeLift k Γ M x).hom ∧ Good (kernelRep₂ (Rep.freeLift k Γ M x)) := by
  have := hM.proj
  obtain ⟨s, hs⟩ := IntegralDuality.ProductComparisonFG.fg_of M (hM.pc 0 M fun _ => Rep.leftRegular k Γ).2
  let x : Fin s.card → M := fun i => (s.equivFin.symm i : M)
  have hsurj : Function.Surjective (Rep.freeLift k Γ M x).hom := by
    intro y
    have hy : y ∈ IntegralDuality.ProductComparisonFG.gen M s := hs ▸ Submodule.mem_top
    have hle : IntegralDuality.ProductComparisonFG.gen M s ≤ LinearMap.range (Rep.freeLift k Γ M x).hom.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, v, hv, rfl⟩
      refine ⟨Finsupp.single (s.equivFin ⟨v, hv⟩) (MonoidAlgebra.single g 1), ?_⟩
      rw [Representation.IntertwiningMap.toLinearMap_apply, freeLift_apply, one_smul]
      simp [x]
    obtain ⟨z, hz⟩ := hle hy
    exact ⟨z, hz⟩
  have hFa := fun (N : Rep.{0} k Γ) r => IntegralDuality.TensorShortExact.isZero_groupHomology_tensor_free N (Fin s.card) r
  refine ⟨s.card, x, hsurj, ⟨ker_proj _ hsurj, fun r => ?_⟩⟩
  match r with
  | 0 => exact IntegralDuality.FreeLiftKernelStep.pc_kerR_zero_dimensionShift _ hsurj hFa (commutes_products_free _ 0) (hM.pc 0) (hM.pc 1)
  | s' + 1 => exact IntegralDuality.FreeLiftKernelStep.pc_kerR_succ_dimensionShift _ hsurj hFa s' (hM.pc (s' + 2))
end IntegralDuality.FreeLiftKernelStep
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.FiniteFreeResolution
open CategoryTheory
open scoped Classical Matrix
variable {k Γ : Type} [CommRing k] [Group Γ]
def vec {a : ℕ} (x : Fin a → MonoidAlgebra k Γ) : Fin a →₀ MonoidAlgebra k Γ := Finsupp.equivFunOnFinite.symm x
theorem vec_apply {a : ℕ} (x : Fin a → MonoidAlgebra k Γ) (l : Fin a) : vec x l = x l := rfl
theorem vec_inj {a : ℕ} {x y : Fin a → MonoidAlgebra k Γ} (h : vec x = vec y) : x = y :=
  funext fun l => by rw [← vec_apply x, h, vec_apply]
theorem vec_eq {a : ℕ} (x : Fin a → MonoidAlgebra k Γ) : vec x = ∑ j, Finsupp.single j (x j) := by
  ext l; simp [vec_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
theorem lr (g : Γ) (w : MonoidAlgebra k Γ) : Representation.leftRegular k Γ g w = MonoidAlgebra.single g 1 * w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, mul_add]
  | single h r => rw [Representation.ofMulAction_single, MonoidAlgebra.single_mul_single, one_mul]; rfl
theorem free_apply {b : ℕ} (g : Γ) (v : Fin b →₀ MonoidAlgebra k Γ) (l : Fin b) :
    (Representation.free k Γ (Fin b) g v) l = Representation.leftRegular k Γ g (v l) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => rw [map_add, Finsupp.add_apply, hu, hw, Finsupp.add_apply, map_add]
  | single x a =>
    rw [Representation.finsupp_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
theorem freeLift_single {a b : ℕ} (y : Fin a → (Fin b →₀ MonoidAlgebra k Γ)) (j : Fin a) (w : MonoidAlgebra k Γ)
    (l : Fin b) : ((Rep.freeLift k Γ (Rep.free k Γ (Fin b)) y).hom (Finsupp.single j w) : Fin b →₀ MonoidAlgebra k Γ) l =
      w * y j l := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [Finsupp.single_add, map_add, Finsupp.add_apply, hu, hv, add_mul]
  | single g c =>
    rw [IntegralDuality.FreeLiftKernelStep.freeLift_apply, Finsupp.smul_apply]
    rw [free_apply, lr, ← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
theorem freeLift_vec {a b : ℕ} (y : Fin a → (Fin b →₀ MonoidAlgebra k Γ)) (x : Fin a → MonoidAlgebra k Γ) :
    (Rep.freeLift k Γ (Rep.free k Γ (Fin b)) y).hom (vec x) = vec (x ᵥ* Matrix.of fun j l => y j l) := by
  refine Finsupp.ext fun l => ?_
  rw [vec_eq, map_sum, Finsupp.finsetSum_apply, vec_apply]
  exact Finset.sum_congr rfl fun j _ => freeLift_single y j (x j) l
end IntegralDuality.FiniteFreeResolution
namespace IntegralDuality.FiniteFreeResolution
open CategoryTheory IntegralDuality.TensorShortExact IntegralDuality.ProductComparisonFG IntegralDuality.FreeLiftKernelStep
open scoped Classical Matrix
variable {k Γ : Type} [CommRing k] [Group Γ]
variable (k Γ) in
structure Stage where
  M : Rep.{0} k Γ
  good : Good M
def mS (st : Stage k Γ) : ℕ := Classical.choose (step st.M st.good)
def xS (st : Stage k Γ) : Fin (mS st) → st.M := Classical.choose (Classical.choose_spec (step st.M st.good))
theorem hS (st : Stage k Γ) : Function.Surjective (Rep.freeLift k Γ st.M (xS st)).hom ∧
    Good (kernelRep₂ (Rep.freeLift k Γ st.M (xS st))) := Classical.choose_spec (Classical.choose_spec (step st.M st.good))
def next (st : Stage k Γ) : Stage k Γ := ⟨kernelRep₂ (Rep.freeLift k Γ st.M (xS st)), (hS st).2⟩
def stageSeq (st0 : Stage k Γ) : ℕ → Stage k Γ
  | 0 => st0
  | i + 1 => next (stageSeq st0 i)
def gv (st : Stage k Γ) (j : Fin (mS (next st))) : Fin (mS st) →₀ MonoidAlgebra k Γ :=
  (xS (next st) j : kerS (Rep.freeLift k Γ st.M (xS st))).1
def mat (st : Stage k Γ) : Matrix (Fin (mS (next st))) (Fin (mS st)) (MonoidAlgebra k Γ) := Matrix.of fun j l => gv st j l
theorem lift_next (st : Stage k Γ) (z : Fin (mS (next st)) → MonoidAlgebra k Γ) :
    ((Rep.freeLift k Γ (next st).M (xS (next st))).hom (vec z) : kerS (Rep.freeLift k Γ st.M (xS st))).1 =
      vec (z ᵥ* mat st) := by
  have h : Rep.freeLift k Γ (next st).M (xS (next st)) ≫
      Rep.subtype (Rep.free k Γ (Fin (mS st))) (kerS (Rep.freeLift k Γ st.M (xS st))) (kerS_inv _) =
      Rep.freeLift k Γ (Rep.free k Γ (Fin (mS st))) (gv st) := Rep.free_ext k Γ _ _ _ fun i => by
    show ((Rep.freeLift k Γ (next st).M (xS (next st))).hom (Finsupp.single i (MonoidAlgebra.single 1 1)) :
      kerS (Rep.freeLift k Γ st.M (xS st))).1 = _
    rw [freeLift_apply, freeLift_apply]
    simp [gv]
  have := congrArg (fun f => f.hom (vec z)) h
  exact this.trans (freeLift_vec (gv st) z)
theorem vec_of {a : ℕ} (v : Fin a →₀ MonoidAlgebra k Γ) : vec (fun l => v l) = v := Finsupp.ext fun _ => rfl
theorem ker_iff (st : Stage k Γ) (x : Fin (mS st) → MonoidAlgebra k Γ) :
    (Rep.freeLift k Γ st.M (xS st)).hom (vec x) = 0 ↔ ∃ z, x = z ᵥ* mat st := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (hS (next st)).1 (⟨vec x, h⟩ : kerS (Rep.freeLift k Γ st.M (xS st)))
    refine ⟨fun l => v l, vec_inj ?_⟩
    rw [← lift_next, vec_of]
    exact (congrArg Subtype.val hv).symm
  · rintro ⟨z, rfl⟩
    rw [← lift_next]
    exact ((Rep.freeLift k Γ (next st).M (xS (next st))).hom (vec z) : kerS (Rep.freeLift k Γ st.M (xS st))).2
theorem vec_zero {a : ℕ} : vec (0 : Fin a → MonoidAlgebra k Γ) = 0 := Finsupp.ext fun _ => rfl
theorem mat_iff (st : Stage k Γ) (x : Fin (mS (next st)) → MonoidAlgebra k Γ) :
    x ᵥ* mat st = 0 ↔ (Rep.freeLift k Γ (next st).M (xS (next st))).hom (vec x) = 0 := by
  have e := lift_next st x
  constructor
  · intro h
    rw [h, vec_zero] at e
    exact Subtype.ext e
  · intro h
    rw [h] at e
    exact vec_inj (e.symm.trans vec_zero.symm)
end IntegralDuality.FiniteFreeResolution
namespace IntegralDuality.FiniteFreeResolution
open CategoryTheory IntegralDuality.FreeLiftKernelStep
open scoped Classical Matrix
variable {Γ : Type} [Group Γ]
variable (Γ) in
abbrev permutationRepInt (S : Type) [MulAction Γ S] : Rep.{0} ℤ Γ := Rep.of (IntegralDuality.Top.finRho S (Representation.trivial ℤ Γ ℤ))
theorem permutationGroupRingAction_add {S : Type} [MulAction Γ S] (u v : MonoidAlgebra ℤ Γ) (y : S →₀ ℤ) :
    permutationGroupRingAction (u + v) y = permutationGroupRingAction u y + permutationGroupRingAction v y := by
  unfold permutationGroupRingAction
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (f := u.coeff) (g := v.coeff)
    (h := fun (g : Γ) (c : ℤ) => c • Finsupp.mapDomain (g • ·) y) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
theorem freeLift_eq_sum_permutationGroupRingAction {S : Type} [MulAction Γ S] {a : ℕ} (e : Fin a → (S →₀ ℤ)) (x : Fin a → MonoidAlgebra ℤ Γ) :
    (Rep.freeLift ℤ Γ (permutationRepInt Γ S) e).hom (vec x) = ∑ i, permutationGroupRingAction (x i) (e i) := by
  rw [vec_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize x i = w
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp [permutationGroupRingAction]
  | add u v hu hv =>
    rw [Finsupp.single_add, map_add, hu, hv, permutationGroupRingAction_add]
  | single g c =>
    rw [freeLift_apply]
    simp only [permutationGroupRingAction, MonoidAlgebra.coeff_single]
    simp [IntegralDuality.Top.finRho]
theorem nonempty_freeResolution_of_good {S : Type} [MulAction Γ S] (h : Good (permutationRepInt Γ S)) : Nonempty (FiniteFreeGroupRingResolution Γ S) := by
  let st0 : Stage ℤ Γ := ⟨permutationRepInt Γ S, h⟩
  let e : Fin (mS st0) → (S →₀ ℤ) := xS st0
  have A : ∀ y : S →₀ ℤ, ∃ x : Fin (mS st0) → MonoidAlgebra ℤ Γ, ∑ i, permutationGroupRingAction (x i) (e i) = y := by
    intro y
    obtain ⟨v, hv⟩ := (hS st0).1 y
    refine ⟨fun l => v l, (freeLift_eq_sum_permutationGroupRingAction e _).symm.trans ?_⟩
    rw [vec_of]
    exact hv
  have B : ∀ x : Fin (mS st0) → MonoidAlgebra ℤ Γ, ∑ i, permutationGroupRingAction (x i) (e i) = 0 ↔ ∃ z, x = z ᵥ* mat st0 := by
    intro x
    rw [← freeLift_eq_sum_permutationGroupRingAction e x]
    exact ker_iff st0 x
  have C : ∀ (i : ℕ) (x : Fin (mS (stageSeq st0 (i + 1))) → MonoidAlgebra ℤ Γ),
      x ᵥ* mat (stageSeq st0 i) = 0 ↔ ∃ z, x = z ᵥ* mat (stageSeq st0 (i + 1)) := fun i x =>
    (mat_iff (stageSeq st0 i) x).trans (ker_iff (stageSeq st0 (i + 1)) x)
  exact ⟨⟨fun i => mS (stageSeq st0 i), fun i => mat (stageSeq st0 i), e, A, B, C⟩⟩
end IntegralDuality.FiniteFreeResolution
end
end
section
open scoped Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.TorSplittingColumns
variable {Γ : Type} [Group Γ] {a b : ℕ} (A : Matrix (Fin b) (Fin a) (MonoidAlgebra ℤ Γ))

def groupRingMulVecHom : (Fin a → MonoidAlgebra ℤ Γ) →+ (Fin b → MonoidAlgebra ℤ Γ) :=
  AddMonoidHom.mk' (fun v => A *ᵥ v) (Matrix.mulVec_add A)

def columnSpace : AddSubgroup (Fin b → MonoidAlgebra ℤ Γ) := (groupRingMulVecHom A).range

def rmul (s : MonoidAlgebra ℤ Γ) : (Fin b → MonoidAlgebra ℤ Γ) →+ (Fin b → MonoidAlgebra ℤ Γ) :=
  AddMonoidHom.mk' (fun v i => v i * s) (fun v w => by funext i; simp [add_mul])

theorem rmul_le (s : MonoidAlgebra ℤ Γ) : columnSpace A ≤ (columnSpace A).comap (rmul s) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨fun l => v l * s, by
    funext i; simp [groupRingMulVecHom, rmul, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]⟩

abbrev columnCokernel := (Fin b → MonoidAlgebra ℤ Γ) ⧸ columnSpace A

def cokernelRightMul (s : MonoidAlgebra ℤ Γ) : columnCokernel A →+ columnCokernel A := QuotientAddGroup.map (columnSpace A) (columnSpace A) (rmul s) (rmul_le A s)

theorem cokernelRightMul_mk (s : MonoidAlgebra ℤ Γ) (v : Fin b → MonoidAlgebra ℤ Γ) :
    cokernelRightMul A s (v : columnCokernel A) = ((fun i => v i * s : Fin b → MonoidAlgebra ℤ Γ) : columnCokernel A) := rfl

def cokernelRepresentation : Representation ℤ Γ (columnCokernel A) where
  toFun h := (cokernelRightMul A (MonoidAlgebra.single h⁻¹ 1)).toIntLinearMap
  map_one' := by
    refine LinearMap.ext fun q => QuotientAddGroup.induction_on q fun v => ?_
    show cokernelRightMul A _ (v : columnCokernel A) = (v : columnCokernel A)
    rw [cokernelRightMul_mk, inv_one, ← MonoidAlgebra.one_def]; simp
  map_mul' g h := by
    refine LinearMap.ext fun q => QuotientAddGroup.induction_on q fun v => ?_
    show cokernelRightMul A _ (v : columnCokernel A) = cokernelRightMul A _ (cokernelRightMul A _ (v : columnCokernel A))
    rw [cokernelRightMul_mk, cokernelRightMul_mk, cokernelRightMul_mk]
    simp only [mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_rev, one_mul]

theorem cokernelRepresentation_mk (h : Γ) (v : Fin b → MonoidAlgebra ℤ Γ) :
    cokernelRepresentation A h (v : columnCokernel A) = ((fun i => v i * MonoidAlgebra.single h⁻¹ 1 : Fin b → MonoidAlgebra ℤ Γ) : columnCokernel A) := rfl

theorem sum_coeff {V : Type} [AddCommGroup V] (F : MonoidAlgebra ℤ Γ →+ V) (r : MonoidAlgebra ℤ Γ) :
    (r.coeff.sum fun g c => c • F (MonoidAlgebra.single g 1)) = F r := by
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single r]
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  show _ • _ = _
  rw [← map_zsmul, MonoidAlgebra.smul_single', mul_one]

def columnToCokernelHom (u : Fin b → MonoidAlgebra ℤ Γ) : MonoidAlgebra ℤ Γ →+ columnCokernel A :=
  (QuotientAddGroup.mk' (columnSpace A)).comp (AddMonoidHom.mk' (fun r t => u t * r) (fun r s => by funext t; simp [mul_add]))

theorem dT_qrep_mk {e f : ℕ} (M : Matrix (Fin e) (Fin f) (MonoidAlgebra ℤ Γ)) (u : Fin e → Fin b → MonoidAlgebra ℤ Γ) :
    dT (cokernelRepresentation A) M (fun i => (u i : columnCokernel A)) =
      fun j => ((fun t => ∑ i, u i t * M i j : Fin b → MonoidAlgebra ℤ Γ) : columnCokernel A) := by
  funext j
  have h1 : ((fun t => ∑ i, u i t * M i j : Fin b → MonoidAlgebra ℤ Γ) : columnCokernel A) = ∑ i, columnToCokernelHom A (u i) (M i j) := by
    rw [show (fun t => ∑ i, u i t * M i j : Fin b → MonoidAlgebra ℤ Γ) = ∑ i, fun t => u i t * M i j by
      funext t; simp [Finset.sum_apply]]
    exact map_sum (QuotientAddGroup.mk' (columnSpace A)) _ _
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_coeff (columnToCokernelHom A (u i)) (M i j)]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [cokernelRepresentation_mk, inv_inv]; rfl

theorem split_of_tor {c : ℕ} (B : Matrix (Fin c) (Fin b) (MonoidAlgebra ℤ Γ))
    (hT : ∀ (N : Type) [AddCommGroup N] (ρ : Representation ℤ Γ N) (y : Fin b → N),
      dT ρ A y = 0 → ∃ w : Fin c → N, y = dT ρ B w) :
    ∃ (W : Matrix (Fin b) (Fin c) (MonoidAlgebra ℤ Γ)) (Q : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ)),
      W * B + A * Q = 1 := by
  have hy : dT (cokernelRepresentation A) A (fun i => ((Pi.single i 1 : Fin b → MonoidAlgebra ℤ Γ) : columnCokernel A)) = 0 := by
    rw [dT_qrep_mk]
    funext j
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨Pi.single j 1, ?_⟩
    funext t
    simp [groupRingMulVecHom, Pi.single_apply]
  obtain ⟨w, hw⟩ := hT _ (cokernelRepresentation A) _ hy
  choose w' hw' using fun k => QuotientAddGroup.mk_surjective (w k)
  have hw2 : w = fun k => ((w' k : Fin b → MonoidAlgebra ℤ Γ) : columnCokernel A) := funext fun k => (hw' k).symm
  rw [hw2, dT_qrep_mk] at hw
  have hmem : ∀ i, ((Pi.single i 1 : Fin b → MonoidAlgebra ℤ Γ) - fun t => ∑ k, w' k t * B k i) ∈ columnSpace A :=
    fun i => (QuotientAddGroup.eq_iff_sub_mem).1 (congrFun hw i)
  choose v hv using hmem
  refine ⟨Matrix.of fun t k => w' k t, Matrix.of fun l i => v i l, ?_⟩
  refine Matrix.ext fun t i => ?_
  have := congrFun (hv i) t
  simp only [groupRingMulVecHom, AddMonoidHom.mk'_apply, Matrix.mulVec, dotProduct, Pi.sub_apply] at this
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [this, Pi.single_apply, Matrix.one_apply]
  abel

theorem regular_of {c : ℕ} (B : Matrix (Fin c) (Fin b) (MonoidAlgebra ℤ Γ))
    (hBA : ∀ z : Fin c → MonoidAlgebra ℤ Γ, z ᵥ* B ᵥ* A = 0) (W : Matrix (Fin b) (Fin c) (MonoidAlgebra ℤ Γ))
    (Q : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ Γ)) (h : W * B + A * Q = 1) : A * Q * A = A := by
  have h0 : B * A = 0 := by
    refine Matrix.ext fun k l => ?_
    have := hBA (Pi.single k 1)
    rw [Matrix.vecMul_vecMul, Matrix.single_one_vecMul] at this
    exact congrFun this l
  calc A * Q * A = W * (B * A) + A * Q * A := by rw [h0, Matrix.mul_zero, zero_add]
    _ = (W * B + A * Q) * A := by rw [Matrix.add_mul, Matrix.mul_assoc W]
    _ = A := by rw [h, Matrix.one_mul]

end IntegralDuality.TorSplittingColumns
end
end
section
open scoped Classical Matrix
noncomputable section
namespace IntegralDuality

theorem exists_coboundary_of_tor_vanishing {Γ : Type} [Group Γ] (m : ℕ → ℕ) (d : ∀ k, Matrix (Fin (m (k + 1))) (Fin (m k)) (MonoidAlgebra ℤ Γ))
    (ex : ∀ k (x : Fin (m (k + 1)) → MonoidAlgebra ℤ Γ), x ᵥ* d k = 0 ↔ ∃ z, x = z ᵥ* d (k + 1)) (n : ℕ)
    (hT : ∀ (N : Type) [AddCommGroup N] (ρ : Representation ℤ Γ N) (r : ℕ), n ≤ r → ∀ y : Fin (m (r + 1)) → N,
      dT ρ (d r) y = 0 → ∃ w : Fin (m (r + 2)) → N, y = dT ρ (d (r + 1)) w)
    (Λ N : Type) [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N) (j : ℕ) (hj : n ≤ j)
    (φ : Fin (m (j + 1)) → N) (hφ : dH ρ (d (j + 1)) φ = 0) : ∃ ψ : Fin (m j) → N, φ = dH ρ (d j) ψ := by
  obtain ⟨W, Q, h⟩ := TorSplittingColumns.split_of_tor (d j) (d (j + 1)) fun N _ ρ' y hy => hT N ρ' j hj y hy
  have hQ := TorSplittingColumns.regular_of (d j) (d (j + 1)) (fun z => (ex j _).2 ⟨z, rfl⟩) W Q h
  exact ⟨dH ρ Q φ, GroupRingExtSplitting.ext_split ρ (d j) (d (j + 1)) Q (fun x hx => (ex j x).1 hx) hQ φ hφ⟩

end IntegralDuality

end
end
