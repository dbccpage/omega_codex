import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.ClosureProperties
import Gln.Functoriality.SmallRank.Topology.CompactSupportCohomology.Vanishing
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.ClusterValuesTranslates
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.EquivariantSection
section
open Topology Filter CategoryTheory Limits
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.QuotientRepMayerVietoris
open IntegralDuality.Top
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂)
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] {ρ : Representation Λ Γ N}
variable {q : ℕ}

def qMap {P P' Q Q' : Submodule Λ (AlexanderSpanierCochain₂ S D N q)} (hP : Stab ρ P) (hQ : Stab ρ Q)
    (hP' : Stab ρ P') (hQ' : Stab ρ Q') (hle : P ≤ P') (hQle : Q ≤ Q') :
    qRep ρ P Q hP hQ ⟶ qRep ρ P' Q' hP' hQ' :=
  Rep.ofHom ⟨Submodule.mapQ _ _ (Submodule.inclusion hle) fun _ hf => hQle hf, fun γ => by
    apply Submodule.linearMap_qext
    ext f : 1
    rfl⟩

theorem qMap_mk {P P' Q Q' : Submodule Λ (AlexanderSpanierCochain₂ S D N q)} (hP : Stab ρ P) (hQ : Stab ρ Q)
    (hP' : Stab ρ P') (hQ' : Stab ρ Q') (hle : P ≤ P') (hQle : Q ≤ Q') (f : P) :
    (qMap hP hQ hP' hQ' hle hQle).hom (Submodule.mkQ (Q.comap P.subtype) f) =
      Submodule.mkQ (Q'.comap P'.subtype) ⟨f.1, hle f.2⟩ := rfl

theorem qMap_inj {P P' Q : Submodule Λ (AlexanderSpanierCochain₂ S D N q)} (hP : Stab ρ P) (hQ : Stab ρ Q)
    (hP' : Stab ρ P') (hle : P ≤ P') :
    Function.Injective (qMap hP hQ hP' hQ hle le_rfl).hom := by
  intro a b h
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (Q.comap P.subtype) a
  obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective (Q.comap P.subtype) b
  have h' : Submodule.mkQ (Q.comap P'.subtype) ⟨f.1, hle f.2⟩ =
      Submodule.mkQ (Q.comap P'.subtype) ⟨g.1, hle g.2⟩ := h
  have h2 := (Submodule.Quotient.eq _).1 h'
  exact (Submodule.Quotient.eq _).2 h2

theorem seq_A {Z₀ Z₁ Z₂ Z₁₂ Nv : Submodule Λ (AlexanderSpanierCochain₂ S D N q)} (s0 : Stab ρ Z₀) (s1 : Stab ρ Z₁)
    (s2 : Stab ρ Z₂) (s12 : Stab ρ Z₁₂) (sN : Stab ρ Nv) (h01 : Z₀ ≤ Z₁)
    (h112 : Z₁ ≤ Z₁₂) (h02 : Z₀ ≤ Z₂) (hN2 : Nv ≤ Z₂) (hinf : ∀ c ∈ Z₁, c ∈ Z₂ → c ∈ Z₀)
    (hsurj : ∀ z ∈ Z₁₂, ∃ a ∈ Z₁, z - a ∈ Z₂) :
    ∃ w, (ShortComplex.mk (qMap s0 sN s1 sN h01 le_rfl) (qMap s1 sN s12 s2 h112 hN2) w).ShortExact := by
  have w : qMap s0 sN s1 sN h01 le_rfl ≫ qMap s1 sN s12 s2 h112 hN2 = 0 := by
    ext v
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (Nv.comap Z₀.subtype) v
    exact (Submodule.Quotient.mk_eq_zero _).2 (h02 f.2)
  refine ⟨w, ArithmeticGroupCohomology.QuotientChainShortExact.shortExact_of_injective_surjective _ _ w (qMap_inj s0 sN s1 h01) ?_ ?_⟩
  · intro v
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (Z₂.comap Z₁₂.subtype) v
    obtain ⟨a, ha, hza⟩ := hsurj z.1 z.2
    refine ⟨Submodule.mkQ (Nv.comap Z₁.subtype) ⟨a, ha⟩, ?_⟩
    refine (Submodule.Quotient.eq _).2 ?_
    have := Submodule.neg_mem _ hza
    simpa using this
  · intro b hb
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective (Nv.comap Z₁.subtype) b
    have hb' : Submodule.mkQ (Z₂.comap Z₁₂.subtype) ⟨c.1, h112 c.2⟩ = 0 := hb
    have hc0 := (Submodule.Quotient.mk_eq_zero (Z₂.comap Z₁₂.subtype)).1 hb'
    have hc : c.1 ∈ Z₂ := hc0
    exact ⟨Submodule.mkQ (Nv.comap Z₀.subtype) ⟨c.1, hinf c.1 c.2 hc⟩, rfl⟩

theorem seq_B {Z₂ Z₁₂ Nv : Submodule Λ (AlexanderSpanierCochain₂ S D N q)} (s2 : Stab ρ Z₂) (s12 : Stab ρ Z₁₂)
    (sN : Stab ρ Nv) (h212 : Z₂ ≤ Z₁₂) (hN2 : Nv ≤ Z₂) :
    ∃ w, (ShortComplex.mk (qMap s2 sN s12 sN h212 le_rfl) (qMap s12 sN s12 s2 le_rfl hN2) w).ShortExact := by
  have w : qMap s2 sN s12 sN h212 le_rfl ≫ qMap s12 sN s12 s2 le_rfl hN2 = 0 := by
    ext v
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (Nv.comap Z₂.subtype) v
    exact (Submodule.Quotient.mk_eq_zero _).2 f.2
  refine ⟨w, ArithmeticGroupCohomology.QuotientChainShortExact.shortExact_of_injective_surjective _ _ w (qMap_inj s2 sN s12 h212) ?_ ?_⟩
  · intro v
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (Z₂.comap Z₁₂.subtype) v
    exact ⟨Submodule.mkQ (Nv.comap Z₁₂.subtype) z, rfl⟩
  · intro b hb
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective (Nv.comap Z₁₂.subtype) b
    have hb' : Submodule.mkQ (Z₂.comap Z₁₂.subtype) ⟨c.1, c.2⟩ = 0 := hb
    have hc0 := (Submodule.Quotient.mk_eq_zero (Z₂.comap Z₁₂.subtype)).1 hb'
    have hc : c.1 ∈ Z₂ := hc0
    exact ⟨Submodule.mkQ (Nv.comap Z₂.subtype) ⟨c.1, hc⟩, rfl⟩



theorem mv_step {Z₀ Z₁ Z₂ Z₁₂ Nv : Submodule Λ (AlexanderSpanierCochain₂ S D N q)} (s0 : Stab ρ Z₀) (s1 : Stab ρ Z₁)
    (s2 : Stab ρ Z₂) (s12 : Stab ρ Z₁₂) (sN : Stab ρ Nv) (h01 : Z₀ ≤ Z₁)
    (h112 : Z₁ ≤ Z₁₂) (h02 : Z₀ ≤ Z₂) (h212 : Z₂ ≤ Z₁₂) (hN2 : Nv ≤ Z₂)
    (hinf : ∀ c ∈ Z₁, c ∈ Z₂ → c ∈ Z₀) (hsurj : ∀ z ∈ Z₁₂, ∃ a ∈ Z₁, z - a ∈ Z₂)
    (a0 : ∀ j, Subsingleton (groupHomology (qRep ρ Z₀ Nv s0 sN) (j + 1)))
    (a1 : ∀ j, Subsingleton (groupHomology (qRep ρ Z₁ Nv s1 sN) (j + 1)))
    (a2 : ∀ j, Subsingleton (groupHomology (qRep ρ Z₂ Nv s2 sN) (j + 1)))
    (hinj : Mono ((groupHomology.functor Λ Γ 0).map (qMap s0 sN s1 sN h01 le_rfl))) (j : ℕ) :
    Subsingleton (groupHomology (qRep ρ Z₁₂ Nv s12 sN) (j + 1)) := by
  obtain ⟨wA, hX⟩ := seq_A s0 s1 s2 s12 sN h01 h112 h02 hN2 hinf hsurj
  obtain ⟨wB, hY⟩ := seq_B s2 s12 sN h212 hN2
  have hz : ∀ {M : ModuleCat Λ}, Subsingleton M → IsZero M := fun h => ModuleCat.isZero_of_subsingleton _
  have hQ : ∀ j, IsZero (groupHomology (qRep ρ Z₁₂ Z₂ s12 s2) (j + 1)) := by
    intro j
    have E3 := groupHomology.mapShortComplex₃_exact hX (rfl : j + 1 = j + 1)
    have z1 : IsZero (groupHomology.mapShortComplex₃ hX (rfl : j + 1 = j + 1)).X₁ := hz (a1 j)
    have hg : (groupHomology.mapShortComplex₃ hX (rfl : j + 1 = j + 1)).g = 0 := by
      cases j with
      | zero =>
        have e := (groupHomology.mapShortComplex₁ hX (rfl : 0 + 1 = 0 + 1)).zero
        have hm : Mono (groupHomology.mapShortComplex₁ hX (rfl : 0 + 1 = 0 + 1)).g := hinj
        have e2 : (groupHomology.mapShortComplex₁ hX (rfl : 0 + 1 = 0 + 1)).f = 0 :=
          (cancel_mono _).1 (e.trans zero_comp.symm)
        exact e2
      | succ j =>
        have z3 : IsZero (groupHomology.mapShortComplex₃ hX (rfl : j + 1 + 1 = j + 1 + 1)).X₃ := hz (a0 j)
        exact z3.eq_of_tgt _ _
    exact E3.isZero_X₂ (z1.eq_of_src _ _) hg
  have E2 := groupHomology.mapShortComplex₂_exact hY (j + 1)
  have y1 : IsZero (groupHomology.mapShortComplex₂ (ShortComplex.mk _ _ wB) (j + 1)).X₁ := hz (a2 j)
  have y3 : IsZero (groupHomology.mapShortComplex₂ (ShortComplex.mk _ _ wB) (j + 1)).X₃ := hQ j
  have := E2.isZero_X₂ (y1.eq_of_src _ _) (y3.eq_of_tgt _ _)
  exact ModuleCat.subsingleton_of_isZero this



end IntegralDuality.QuotientRepMayerVietoris
end
end
section
open Topology Filter CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.OpenSupportedCocycles
open IntegralDuality.Top
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat IsInvariantOpen Nice IsSec Small)
open IntegralDuality.AveragingCompactCochains
open ArithmeticGroupCohomology.QuotientChainShortExact (clAt clOf clAt_ev clOf_of clOf_fin cpc_preimage_inv_smul)
open ArithmeticGroupCohomology.DiagonalVanishingSplitting (compactSupportSet_union₂ compactSupportSet_empty₂)
open IntegralDuality.CompactCochainsAcyclic
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] {ρ : Representation Λ Γ N}
variable {q : ℕ}

variable (Λ N) in
def cU (U : Set (S × D)) (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D N q) where
  carrier := {c | ∃ C, Cpc C ∧ C ⊆ U ∧ c ∈ van Λ N Cᶜ q}
  add_mem' := by
    rintro f g ⟨C, hC, hU, hf⟩ ⟨C', hC', hU', hg⟩
    refine ⟨C ∪ C', compactSupportSet_union₂ hC hC', Set.union_subset hU hU',
      Submodule.add_mem _ (van_anti ?_ hf) (van_anti ?_ hg)⟩
    · exact Set.compl_subset_compl.2 Set.subset_union_left
    · exact Set.compl_subset_compl.2 Set.subset_union_right
  zero_mem' := ⟨∅, compactSupportSet_empty₂, Set.empty_subset _, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro a f ⟨C, hC, hU, hf⟩
    exact ⟨C, hC, hU, Submodule.smul_mem _ a hf⟩

variable (Λ N) in
def cocyclesSupportedIn (U : Set (S × D)) (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D N q) :=
  cU Λ N U q ⊓ (van Λ N (Set.univ : Set (S × D)) (q + 1)).comap (dif Λ q)

theorem mem_fam {U : Set (S × D)} {c : AlexanderSpanierCochain₂ S D N q} :
    c ∈ (⨆ C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}, van Λ N Cᶜ q) ↔ c ∈ cU Λ N U q := by
  constructor
  · intro h
    have hle : (⨆ C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}, van Λ N Cᶜ q) ≤ cU Λ N U q :=
      iSup₂_le fun C hC g hg => ⟨C, hC.1, hC.2, hg⟩
    exact hle h
  · rintro ⟨C, hC, hU, h⟩
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}) => van Λ N Cᶜ q)
      C ⟨hC, hU⟩ le_rfl) h

theorem cocyclesIn_univ : cocyclesSupportedIn Λ N (Set.univ : Set (S × D)) q = compactSupportCocycles S D Λ N q := by
  ext c
  constructor
  · rintro ⟨⟨C, hC, -, h⟩, h2⟩
    exact ⟨mem_compactCochains.2 ⟨C, hC, h⟩, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨C, hC, h⟩ := mem_compactCochains.1 h1
    exact ⟨⟨C, hC, Set.subset_univ _, h⟩, h2⟩

theorem stable_compactCochainsIn [ContinuousConstSMul Γ D] {U : Set (S × D)} (hU : ∀ (γ : Γ) p, p ∈ U → γ • p ∈ U) :
    Stab ρ (cU Λ N U q) := by
  rintro γ f ⟨C, hC, hCU, hf⟩
  refine ⟨{p | γ⁻¹ • p ∈ C}, cpc_preimage_inv_smul hC γ, fun p hp => ?_, fun p hp => trans_ev hf hp⟩
  have := hU γ _ (hCU hp)
  simpa using this

theorem stable_cocyclesIn [ContinuousConstSMul Γ D] {U : Set (S × D)} (hU : ∀ (γ : Γ) p, p ∈ U → γ • p ∈ U) :
    Stab ρ (cocyclesSupportedIn Λ N U q) := by
  intro γ f hf
  refine ⟨stable_compactCochainsIn hU γ f hf.1, ?_⟩
  show dif Λ q (trans ρ q γ f) ∈ van Λ N Set.univ (q + 1)
  rw [dif_trans]
  exact stab_van γ _ hf.2

theorem differential_cut_eventually_eq_zero {χ : S × D → Prop} {f : AlexanderSpanierCochain₂ S D N q} {p : S × D}
    (hd : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => p.2), dif Λ q f p.1 x = 0)
    (h : VanishesNearDiagonal f p ∨ ∀ᶠ y in 𝓝 p.2, (χ (p.1, y) ↔ χ p)) :
    ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => p.2), dif Λ q (cut χ f) p.1 x = 0 := by
  rcases h with h | h
  · have h1 : cut χ f ∈ van Λ N ({p} : Set (S × D)) q := by
      rintro p' rfl
      exact vanishesNearDiagonal_cut (Or.inl h)
    exact dif_van h1 p rfl
  · have hall : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => p.2), ∀ j, (χ (p.1, x j) ↔ χ p) :=
      eventually_all.2 fun j => ((continuous_apply j).tendsto (fun _ : Fin (q + 2) => p.2)).eventually h
    filter_upwards [hd, hall] with x h1 h2
    change ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) • cut χ f p.1 (fun j => x (i.succAbove j)) = 0
    by_cases hp : χ p
    · have : ∀ i : Fin (q + 2), cut χ f p.1 (fun j => x (i.succAbove j)) = f p.1 (fun j => x (i.succAbove j)) := by
        intro i
        have := (h2 (i.succAbove 0)).2 hp
        simp [cut, this]
      simp only [this]
      exact h1
    · have : ∀ i : Fin (q + 2), cut χ f p.1 (fun j => x (i.succAbove j)) = 0 := by
        intro i
        have : ¬ χ (p.1, x (i.succAbove 0)) := fun h' => hp ((h2 _).1 h')
        simp [cut, this]
      simp [this]

end IntegralDuality.OpenSupportedCocycles
end
end
section
open Topology Filter CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.SmallOpenAcyclic
open IntegralDuality.Top
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat IsInvariantOpen Nice IsSec Small)
open IntegralDuality.AveragingCompactCochains IntegralDuality.CompactCochainsAcyclic IntegralDuality.OpenSupportedCocycles
open ArithmeticGroupCohomology.QuotientChainShortExact (clAt clOf clAt_ev clOf_of clOf_fin cpc_preimage_inv_smul chi chi_uniq chi_off chi_lc exists_cover)
open ArithmeticGroupCohomology.DiagonalVanishingSplitting (compactSupportSet_union₂ compactSupportSet_empty₂)
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] {ρ : Representation Λ Γ N}
variable {q : ℕ} {σ₀ : S} {V : Set D}

theorem cut_mem_cocyclesIn [ContinuousConstSMul Γ D] (hV : Small Γ σ₀ V) {U : Set (S × D)}
    (hUW : U ⊆ sat Γ {p | chi σ₀ V p}) {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ cocyclesSupportedIn Λ N U q) :
    cut (chi σ₀ V) f ∈ cocyclesSupportedIn Λ N U q := by
  obtain ⟨⟨C, hC, hCU, h⟩, hd⟩ := hf
  refine ⟨⟨C, hC, hCU, cut_van h⟩, fun p _ => differential_cut_eventually_eq_zero (hd p trivial) ?_⟩
  by_cases hp : p ∈ C
  · exact Or.inr (chi_lc hV (hUW (hCU hp)))
  · exact Or.inl (h p hp)

theorem rho_inv (δ : Γ) (v : N) : ρ δ (ρ δ⁻¹ v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem sum_chi (hV : Small Γ σ₀ V) (F : Finset Γ) (f : AlexanderSpanierCochain₂ S D N q) :
    ∑ δ ∈ F, trans ρ q δ (cut (chi σ₀ V) (trans ρ q δ⁻¹ f)) =
      cut (fun p => ∃ δ ∈ F, chi σ₀ V (δ⁻¹ • p)) f := by
  funext σ x
  have ht : ∀ δ : Γ, trans ρ q δ (cut (chi σ₀ V) (trans ρ q δ⁻¹ f)) σ x =
      if chi σ₀ V (δ⁻¹ • (σ, x 0)) then f σ x else 0 := by
    intro δ
    by_cases h : chi σ₀ V (δ⁻¹ • (σ, x 0))
    · have h' : chi σ₀ V (δ⁻¹ • σ, δ⁻¹ • x 0) := h
      simp [IntegralDuality.Top.trans, cut, h', smul_smul]
    · have h' : ¬ chi σ₀ V (δ⁻¹ • σ, δ⁻¹ • x 0) := h
      simp [IntegralDuality.Top.trans, cut, h']
  simp only [Finset.sum_apply, ht, cut]
  by_cases hex : ∃ δ ∈ F, chi σ₀ V (δ⁻¹ • (σ, x 0))
  · obtain ⟨δ₀, hδ₀, hc⟩ := hex
    rw [Finset.sum_eq_single δ₀, if_pos hc, if_pos ⟨δ₀, hδ₀, hc⟩]
    · intro δ _ hne
      exact if_neg fun h => hne (chi_uniq hV h hc)
    · exact fun h => (h hδ₀).elim
  · rw [if_neg hex]
    exact Finset.sum_eq_zero fun δ hδ => if_neg fun h => hex ⟨δ, hδ, h⟩

theorem sub_cut (χ : S × D → Prop) (f : AlexanderSpanierCochain₂ S D N q) : f - cut χ f = cut (fun p => ¬ χ p) f := by
  funext σ x
  by_cases h' : χ (σ, x 0) <;> simp [cut, h']

theorem acyc_base [ContinuousConstSMul Γ D] (hV : Small Γ σ₀ V) {U : Set (S × D)}
    (hUW : U ⊆ sat Γ {p | chi σ₀ V p}) (hP : Stab ρ (cocyclesSupportedIn Λ N U q))
    (hQ : Stab ρ (van Λ N (Set.univ : Set (S × D)) q)) (j : ℕ) :
    Subsingleton (groupHomology (qRep ρ (cocyclesSupportedIn Λ N U q) (van Λ N Set.univ q) hP hQ) (j + 1)) := by
  refine IntegralDuality.CompactCochainsAcyclic.acyc_q _ _ hP hQ (cutLinear (chi σ₀ V) q) (fun f hf => by rw [cutLinear_apply]; exact cut_mem_cocyclesIn hV hUW hf)
    (fun f hf => by rw [cutLinear_apply]; exact cut_van hf) ?_ ?_ ?_ j
  · intro f _
    rw [cutLinear_apply, cutLinear_apply, cut_one_idem, sub_self]
    exact Submodule.zero_mem _
  · intro γ hγ f _
    have e : cut (chi σ₀ V) (trans ρ q γ (cut (chi σ₀ V) f)) = 0 := by
      funext σ x
      show (if chi σ₀ V (σ, x 0) then ρ γ (if chi σ₀ V (γ⁻¹ • σ, γ⁻¹ • x 0) then
        f (γ⁻¹ • σ) (fun i => γ⁻¹ • x i) else 0) else 0) = 0
      by_cases h1 : chi σ₀ V (σ, x 0)
      · by_cases h2 : chi σ₀ V (γ⁻¹ • σ, γ⁻¹ • x 0)
        · exfalso
          have h1' : chi σ₀ V ((1 : Γ)⁻¹ • (σ, x 0)) := by simpa using h1
          have h2' : chi σ₀ V (γ⁻¹ • (σ, x 0)) := h2
          exact hγ (chi_uniq hV h1' h2').symm
        · simp [h2]
      · simp [h1]
    rw [cutLinear_apply, cutLinear_apply, e]
    exact Submodule.zero_mem _
  · rintro f ⟨⟨C, hC, hCU, hf⟩, -⟩
    obtain ⟨F, hF⟩ := exists_cover hV hC (hCU.trans hUW)
    refine ⟨F, fun γ hγ p _ => ?_, ?_⟩
    · rw [cutLinear_apply]
      by_cases hp : γ • p ∈ C
      · refine vanishesNearDiagonal_cut (Or.inr ?_)
        obtain ⟨δ, hδ, h⟩ := hF _ hp
        have hne : δ⁻¹ * γ ≠ 1 := fun e => hγ (by
          have := inv_mul_eq_one.1 e
          rwa [← this])
        refine chi_off hV hne ?_
        rw [mul_smul]
        exact h
      · refine vanishesNearDiagonal_cut (Or.inl (trans_ev hf (γ := γ⁻¹) (by simpa using hp)))
    · simp only [cutLinear_apply]
      rw [sum_chi hV]
      rw [sub_cut]
      intro p _
      by_cases hp : p ∈ C
      · refine vanishesNearDiagonal_cut (Or.inr ?_)
        obtain ⟨δ, hδ, h⟩ := hF p hp
        have hg : ∀ᶠ y in 𝓝 p.2, δ⁻¹ • y ∈ V :=
          ((continuous_const_smul δ⁻¹).tendsto p.2).eventually (hV.1.mem_nhds h.2)
        filter_upwards [hg] with y hy
        exact not_not.2 ⟨δ, hδ, h.1, hy⟩
      · exact vanishesNearDiagonal_cut (Or.inl (hf p hp))

end IntegralDuality.SmallOpenAcyclic
end
end
section
open Topology Filter CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.SmallOpenInjectivity
open IntegralDuality.Top
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat IsInvariantOpen Nice IsSec Small)
open IntegralDuality.AveragingCompactCochains IntegralDuality.CompactCochainsAcyclic IntegralDuality.OpenSupportedCocycles
open ArithmeticGroupCohomology.QuotientChainShortExact (clAt clOf clAt_ev clOf_of clOf_fin cpc_preimage_inv_smul chi chi_uniq chi_off chi_lc exists_cover)
open ArithmeticGroupCohomology.DiagonalVanishingSplitting (compactSupportSet_union₂ compactSupportSet_empty₂)
open IntegralDuality.SmallOpenAcyclic
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] {ρ : Representation Λ Γ N}
variable {s : S × D → Γ} {q : ℕ} {σ₀ : S} {V : Set D}

theorem mem_compactCochains_of_mem_cocyclesIn {U : Set (S × D)} {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ cocyclesSupportedIn Λ N U q) : c ∈ compactSupportCochains₃ S D Λ N q := by
  obtain ⟨⟨C, hC, -, h⟩, -⟩ := hc
  exact mem_compactCochains.2 ⟨C, hC, h⟩

theorem sum_cut_eq (χ : S × D → Prop) (F : Finset Γ) (g : Γ → AlexanderSpanierCochain₂ S D N q) :
    ∑ δ ∈ F, cut χ (g δ) = cut χ (∑ δ ∈ F, g δ) := by
  have := map_sum (cutLinear (Λ := ℤ) χ q) g F
  exact this.symm

theorem mem_vanishing_of_average_negligible [ContinuousConstSMul Γ D] (hs : IsSec Γ s) (hV : Small Γ σ₀ V) {U : Set (S × D)}
    (hUW : U ⊆ sat Γ {p | chi σ₀ V p}) {g k : AlexanderSpanierCochain₂ S D N q} (hk : k = cut (chi σ₀ V) g)
    (hkU : k ∈ cocyclesSupportedIn Λ N U q) (hn : avS ρ s k ∈ neg ρ Set.univ q) : k ∈ van Λ N Set.univ q := by
  obtain ⟨⟨C, hC, hCU, hkC⟩, -⟩ := hkU
  have hA : Adm Λ s k C (clOf_fin hs hC).toFinset := ⟨hC, hkC, by simp⟩
  have hav : avA ρ s (clOf_fin hs hC).toFinset k ∈ neg ρ Set.univ q := by
    have := Submodule.sub_mem _ hn (average_sub_finiteAverage_mem_negligible hs hA)
    simpa using this
  intro p _
  by_cases hp : p ∈ C
  · by_cases hc : chi σ₀ V p
    · obtain ⟨T, hT, hev⟩ := finiteAverage_eventually_eq_sum hs hkC hA.2.2 p
      have h1T : (1 : Γ) ∈ T := (hT 1).2 (by simpa using hp)
      have hoff : ∀ γ ∈ T.erase 1, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), tm ρ k γ p.1 x = 0 := by
        intro γ hγ
        have hγ1 : γ⁻¹ ≠ 1 := inv_ne_one.2 (Finset.ne_of_mem_erase hγ)
        have h0 : chi σ₀ V (γ⁻¹ • (γ • p)) := by simpa using hc
        have h1 := chi_off hV hγ1 h0
        have hcont : Continuous fun x : Fin (q + 1) → D => γ • x 0 :=
          (continuous_const_smul γ).comp (continuous_apply 0)
        have h2 := (hcont.tendsto (fun _ => p.2)).eventually h1
        filter_upwards [h2] with x hx
        rw [hk]
        have hx' : ¬ chi σ₀ V (γ • p.1, γ • x 0) := hx
        simp [tm, cut, hx']
      filter_upwards [hev, hav.2 p trivial, (Filter.eventually_all_finset _).2 hoff] with x h1 h2 h3
      rw [h1, ← Finset.add_sum_erase T _ h1T, Finset.sum_eq_zero h3, add_zero] at h2
      simpa [tm] using h2
    · rw [hk]
      refine vanishesNearDiagonal_cut (Or.inr ?_)
      filter_upwards [chi_lc hV (hUW (hCU hp))] with y hy h
      exact hc (hy.1 h)
  · exact hkC p hp

theorem sub_chi_van [ContinuousConstSMul Γ D] (hV : Small Γ σ₀ V) {C : Set (S × D)} {F : Finset Γ}
    {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ van Λ N Cᶜ q) (hF : ∀ p ∈ C, ∃ δ ∈ F, chi σ₀ V (δ⁻¹ • p)) :
    f - cut (fun p => ∃ δ ∈ F, chi σ₀ V (δ⁻¹ • p)) f ∈ van Λ N Set.univ q := by
  rw [sub_cut]
  intro p _
  by_cases hp : p ∈ C
  · refine vanishesNearDiagonal_cut (Or.inr ?_)
    obtain ⟨δ, hδ, h⟩ := hF p hp
    have hg : ∀ᶠ y in 𝓝 p.2, δ⁻¹ • y ∈ V :=
      ((continuous_const_smul δ⁻¹).tendsto p.2).eventually (hV.1.mem_nhds h.2)
    filter_upwards [hg] with y hy
    exact not_not.2 ⟨δ, hδ, h.1, hy⟩
  · exact vanishesNearDiagonal_cut (Or.inl (hf p hp))

theorem inj_small [ContinuousConstSMul Γ D] (hs : IsSec Γ s) (hV : Small Γ σ₀ V) {U : Set (S × D)}
    (hU : ∀ (γ : Γ) p, p ∈ U → γ • p ∈ U) (hUW : U ⊆ sat Γ {p | chi σ₀ V p}) {c : AlexanderSpanierCochain₂ S D N q}
    (hc : c ∈ cocyclesSupportedIn Λ N U q) (hn : avS ρ s c ∈ neg ρ Set.univ q) :
    c ∈ (Submodule.span Λ {f | ∃ γ, ∃ c' ∈ cocyclesSupportedIn Λ N U q, f = trans ρ q γ c' - c'}) ⊔
      van Λ N Set.univ q := by
  obtain ⟨C, hC, hCU, hf⟩ := hc.1
  obtain ⟨F, hF⟩ := exists_cover hV hC (hCU.trans hUW)
  have hkz : ∀ δ : Γ, cut (chi σ₀ V) (trans ρ q δ⁻¹ c) ∈ cocyclesSupportedIn Λ N U q := fun δ =>
    cut_mem_cocyclesIn hV hUW (stable_cocyclesIn hU δ⁻¹ c hc)
  have hspan : ∑ δ ∈ F, (trans ρ q δ (cut (chi σ₀ V) (trans ρ q δ⁻¹ c)) -
      cut (chi σ₀ V) (trans ρ q δ⁻¹ c)) ∈
      Submodule.span Λ {f | ∃ γ, ∃ c' ∈ cocyclesSupportedIn Λ N U q, f = trans ρ q γ c' - c'} :=
    Submodule.sum_mem _ fun δ _ => Submodule.subset_span ⟨δ, _, hkz δ, rfl⟩
  have hspan' : ∑ δ ∈ F, (trans ρ q δ (cut (chi σ₀ V) (trans ρ q δ⁻¹ c)) -
      cut (chi σ₀ V) (trans ρ q δ⁻¹ c)) ∈
      Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactSupportCochains₃ S D Λ N q, f = trans ρ q γ c' - c'} :=
    Submodule.sum_mem _ fun δ _ => Submodule.subset_span ⟨δ, _, mem_compactCochains_of_mem_cocyclesIn (hkz δ), rfl⟩
  have hkb : ∑ δ ∈ F, cut (chi σ₀ V) (trans ρ q δ⁻¹ c) ∈ cocyclesSupportedIn Λ N U q :=
    Submodule.sum_mem _ fun δ _ => hkz δ
  have hv2 := sub_chi_van hV hf hF
  have hcs := (average_mem_negligible_iff hs (mem_compactCochains_of_mem_cocyclesIn hc)).1 hn
  have e0 : ∑ δ ∈ F, cut (chi σ₀ V) (trans ρ q δ⁻¹ c) =
      c - ∑ δ ∈ F, (trans ρ q δ (cut (chi σ₀ V) (trans ρ q δ⁻¹ c)) -
        cut (chi σ₀ V) (trans ρ q δ⁻¹ c)) -
      (c - cut (fun p => ∃ δ ∈ F, chi σ₀ V (δ⁻¹ • p)) c) := by
    rw [Finset.sum_sub_distrib, sum_chi hV]
    abel
  have hker : ∑ δ ∈ F, cut (chi σ₀ V) (trans ρ q δ⁻¹ c) ∈
      (Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactSupportCochains₃ S D Λ N q, f = trans ρ q γ c' - c'}) ⊔
        van Λ N Set.univ q := by
    rw [e0]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hcs (Submodule.mem_sup_left hspan'))
      (Submodule.mem_sup_right hv2)
  have hav := (average_mem_negligible_iff hs (mem_compactCochains_of_mem_cocyclesIn hkb)).2 hker
  have hkv := mem_vanishing_of_average_negligible hs hV hUW (sum_cut_eq (chi σ₀ V) F _) hkb hav
  refine Submodule.mem_sup.2 ⟨_, hspan, _, Submodule.add_mem _ hkv hv2, ?_⟩
  rw [Finset.sum_sub_distrib, sum_chi hV]
  abel

end IntegralDuality.SmallOpenInjectivity
end
end
section
open Topology Filter CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CutoffSplitting
open IntegralDuality.Top
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat IsInvariantOpen Nice IsSec Small)
open IntegralDuality.AveragingCompactCochains IntegralDuality.CompactCochainsAcyclic IntegralDuality.OpenSupportedCocycles IntegralDuality.SmallOpenAcyclic IntegralDuality.SmallOpenInjectivity
open ArithmeticGroupCohomology.QuotientChainShortExact (clAt clOf clAt_ev clOf_of clOf_fin cpc_preimage_inv_smul chi chi_uniq chi_off chi_lc exists_cover)
open ArithmeticGroupCohomology.DiagonalVanishingSplitting (compactSupportSet_union₂ compactSupportSet_empty₂ nice_t2 completelyNormalSpace_of_nice nice_lc nice_sc sat_smul)
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] {ρ : Representation Λ Γ N}
variable {q : ℕ}

theorem vanishing_le_cocyclesIn (U : Set (S × D)) : van Λ N (Set.univ : Set (S × D)) q ≤ cocyclesSupportedIn Λ N U q := fun c hc =>
  ⟨⟨∅, compactSupportSet_empty₂, Set.empty_subset _, by simpa using hc⟩, dif_van hc⟩

theorem compactCochainsIn_mono {U U' : Set (S × D)} (h : U ⊆ U') : cU Λ N U q ≤ cU Λ N U' q := by
  rintro c ⟨C, hC, hCU, hc⟩
  exact ⟨C, hC, hCU.trans h, hc⟩

theorem cocyclesIn_mono {U U' : Set (S × D)} (h : U ⊆ U') : cocyclesSupportedIn Λ N U q ≤ cocyclesSupportedIn Λ N U' q :=
  fun _ hc => ⟨compactCochainsIn_mono h hc.1, hc.2⟩

theorem van_inter {C C' : Set (S × D)} {c : AlexanderSpanierCochain₂ S D N q} (h : c ∈ van Λ N Cᶜ q) (h' : c ∈ van Λ N C'ᶜ q) :
    c ∈ van Λ N (C ∩ C')ᶜ q := by
  intro p hp
  by_cases h1 : p ∈ C
  · exact h' p fun h2 => hp ⟨h1, h2⟩
  · exact h p h1

theorem fiberwiseCompact_inter [T2Space D] {C C' : Set (S × D)} (h : Cpc C) (h' : Cpc C') : Cpc (C ∩ C') :=
  ⟨h.1.subset (Set.image_mono Set.inter_subset_left), fun σ => (h.2 σ).inter (h'.2 σ)⟩

theorem mem_cocyclesIn_inter [T2Space D] {U₁ U₂ : Set (S × D)} {c : AlexanderSpanierCochain₂ S D N q} (h₁ : c ∈ cocyclesSupportedIn Λ N U₁ q)
    (h₂ : c ∈ cocyclesSupportedIn Λ N U₂ q) : c ∈ cocyclesSupportedIn Λ N (U₁ ∩ U₂) q := by
  obtain ⟨C, hC, hCU, hc⟩ := h₁.1
  obtain ⟨C', hC', hCU', hc'⟩ := h₂.1
  exact ⟨⟨C ∩ C', fiberwiseCompact_inter hC hC', Set.inter_subset_inter hCU hCU', van_inter hc hc'⟩, h₁.2⟩

theorem split_cut {n : ℕ} (hN : Nice S D Γ n) {U₁ U₂ : Set (S × D)} (h₁ : IsFibrewiseOpen U₁) (h₂ : IsFibrewiseOpen U₂)
    {z : AlexanderSpanierCochain₂ S D N q} (hz : z ∈ cU Λ N (U₁ ∪ U₂) q) :
    ∃ C₁ C₂ z₁ z₂, Cpc C₁ ∧ Cpc C₂ ∧ C₁ ⊆ U₁ ∧ C₂ ⊆ U₂ ∧ z₁ ∈ van Λ N C₁ᶜ q ∧ z₂ ∈ van Λ N C₂ᶜ q ∧
      z = z₁ + z₂ := by
  have := nice_t2 hN
  have := completelyNormalSpace_of_nice hN
  obtain ⟨C, hC, hCU, hc⟩ := hz
  have hG : ∀ σ, ∃ G : Set D, IsOpen G ∧ {x | (σ, x) ∈ C} \ {x | (σ, x) ∈ U₂} ⊆ G ∧
      closure G ⊆ ({x | (σ, x) ∈ C} \ {x | (σ, x) ∈ U₁})ᶜ := by
    intro σ
    have k1 := ((hC.2 σ).diff (h₂ σ)).isClosed
    have k2 := ((hC.2 σ).diff (h₁ σ)).isClosed
    refine normal_exists_closure_subset k1 k2.isOpen_compl ?_
    rintro x ⟨hx1, hx2⟩ ⟨-, hx3⟩
    rcases hCU hx1 with h | h
    · exact hx3 h
    · exact hx2 h
  choose G hGo hG1 hG2 using hG
  refine ⟨{p | p ∈ C ∧ p.2 ∈ closure (G p.1)}, {p | p ∈ C ∧ p.2 ∉ G p.1},
    cut (fun p => p.2 ∈ G p.1) z, cut (fun p => ¬ p.2 ∈ G p.1) z,
    ⟨hC.1.subset (Set.image_mono fun p hp => hp.1), fun σ => by
      have := (hC.2 σ).inter_right (isClosed_closure (s := G σ))
      exact this⟩,
    ⟨hC.1.subset (Set.image_mono fun p hp => hp.1), fun σ => (hC.2 σ).diff (hGo σ)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨hp1, hp2⟩
    by_contra hn
    exact hG2 p.1 hp2 ⟨hp1, hn⟩
  · rintro p ⟨hp1, hp2⟩
    by_contra hn
    exact hp2 (hG1 p.1 ⟨hp1, hn⟩)
  · intro p hp
    by_cases hpc : p ∈ C
    · refine vanishesNearDiagonal_cut (Or.inr ?_)
      have hnc : p.2 ∉ closure (G p.1) := fun h => hp ⟨hpc, h⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnc] with y hy hg
      exact hy (subset_closure hg)
    · exact vanishesNearDiagonal_cut (Or.inl (hc p hpc))
  · intro p hp
    by_cases hpc : p ∈ C
    · refine vanishesNearDiagonal_cut (Or.inr ?_)
      have hg : p.2 ∈ G p.1 := by
        by_contra hn
        exact hp ⟨hpc, hn⟩
      filter_upwards [(hGo p.1).mem_nhds hg] with y hy
      exact not_not.2 hy
    · exact vanishesNearDiagonal_cut (Or.inl (hc p hpc))
  · exact cut_add _ z

theorem surj_split {n : ℕ} (hN : Nice S D Γ n) (hH : HcTop) {U₁ U₂ : Set (S × D)} (h₁ : IsFibrewiseOpen U₁)
    (h₂ : IsFibrewiseOpen U₂) (hq : n ≤ q) {z : AlexanderSpanierCochain₂ S D N q} (hz : z ∈ cocyclesSupportedIn Λ N (U₁ ∪ U₂) q) :
    ∃ a ∈ cocyclesSupportedIn Λ N U₁ q, z - a ∈ cocyclesSupportedIn Λ N U₂ q := by
  have := nice_t2 hN
  obtain ⟨C₁, C₂, z₁, z₂, hC₁, hC₂, hs₁, hs₂, hz₁, hz₂, e⟩ := split_cut hN h₁ h₂ hz.1
  have hd : dif Λ q z ∈ van Λ N (Set.univ : Set (S × D)) (q + 1) := hz.2
  have hw2 : dif Λ q z₁ ∈ van Λ N C₂ᶜ (q + 1) := by
    have : dif Λ q z₁ = dif Λ q z - dif Λ q z₂ := by rw [e, map_add]; abel
    rw [this]
    exact Submodule.sub_mem _ (van_anti (Set.subset_univ _) hd) (dif_van hz₂)
  have hw : dif Λ q z₁ ∈ van Λ N (C₁ ∩ C₂)ᶜ (q + 1) := van_inter (dif_van hz₁) hw2
  have hopen : IsFibrewiseOpen (U₁ ∩ U₂) := fun σ => (h₁ σ).inter (h₂ σ)
  obtain ⟨e'⟩ := hN.cell
  have hcyc : dif Λ q z₁ ∈ cyc (fun q => ⨆ C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U₁ ∩ U₂}, van Λ N Cᶜ q) (q + 1) := by
    refine ⟨mem_fam.2 ⟨C₁ ∩ C₂, fiberwiseCompact_inter hC₁ hC₂, Set.inter_subset_inter hs₁ hs₂, hw⟩, ?_⟩
    show dif Λ (q + 1) (dif Λ q z₁) = 0
    exact IntegralDuality.RelativeExactnessAlgebra.dif_dif (Λ := Λ) q z₁
  obtain ⟨b, hb, hbd⟩ := hH S D Λ N n ⟨e'⟩ (U₁ ∩ U₂) hopen (q + 1) (by omega) hcyc
  have hb' : b ∈ cU Λ N (U₁ ∩ U₂) q := mem_fam.1 hb
  refine ⟨z₁ - b, ⟨Submodule.sub_mem _ ⟨C₁, hC₁, hs₁, hz₁⟩ (compactCochainsIn_mono Set.inter_subset_left hb'), ?_⟩, ?_⟩
  · show dif Λ q (z₁ - b) ∈ van Λ N Set.univ (q + 1)
    rw [map_sub, hbd, sub_self]
    exact Submodule.zero_mem _
  · have e2 : z - (z₁ - b) = z₂ + b := by rw [e]; abel
    rw [e2]
    refine ⟨Submodule.add_mem _ ⟨C₂, hC₂, hs₂, hz₂⟩ (compactCochainsIn_mono Set.inter_subset_right hb'), ?_⟩
    show dif Λ q (z₂ + b) ∈ van Λ N Set.univ (q + 1)
    have e3 : dif Λ q (z₂ + b) = dif Λ q z := by rw [map_add, hbd, e, map_add]; abel
    rw [e3]
    exact hd

end IntegralDuality.CutoffSplitting
end
end
section
open Topology Filter CategoryTheory Limits
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactCocyclesAcyclic
open IntegralDuality.Top
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat IsInvariantOpen Nice IsSec Small)
open IntegralDuality.AveragingCompactCochains IntegralDuality.CompactCochainsAcyclic IntegralDuality.OpenSupportedCocycles IntegralDuality.SmallOpenAcyclic IntegralDuality.SmallOpenInjectivity
open ArithmeticGroupCohomology.QuotientChainShortExact (clAt clOf clAt_ev clOf_of clOf_fin cpc_preimage_inv_smul chi chi_uniq chi_off chi_lc exists_cover)
open ArithmeticGroupCohomology.DiagonalVanishingSplitting (compactSupportSet_union₂ compactSupportSet_empty₂ nice_t2 completelyNormalSpace_of_nice nice_lc nice_sc sat_smul)
open IntegralDuality.CutoffSplitting IntegralDuality.QuotientRepMayerVietoris
open ArithmeticGroupCohomology.QuotientChainShortExact (h0_mono dlim)
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] {ρ : Representation Λ Γ N}
variable {s : S × D → Γ} {q : ℕ} {σ₀ : S} {V : Set D}

theorem h0_small [ContinuousConstSMul Γ D] (hs : IsSec Γ s) (hV : Small Γ σ₀ V) {U U' : Set (S × D)}
    (hU : ∀ (γ : Γ) p, p ∈ U → γ • p ∈ U) (hUU' : U ⊆ U') (hUW : U' ⊆ sat Γ {p | chi σ₀ V p})
    (s0 : Stab ρ (cocyclesSupportedIn Λ N U q)) (s1 : Stab ρ (cocyclesSupportedIn Λ N U' q))
    (sN : Stab ρ (van Λ N (Set.univ : Set (S × D)) q)) :
    Mono ((groupHomology.functor Λ Γ 0).map (qMap s0 sN s1 sN (cocyclesIn_mono hUU') le_rfl)) := by
  refine h0_mono _ fun v hv => ?_
  set Z₀ := cocyclesSupportedIn Λ N U q with hZ0
  set Z₁ := cocyclesSupportedIn Λ N U' q with hZ1
  set Nv := van Λ N (Set.univ : Set (S × D)) q with hN
  let ρ₀ : Representation Λ Γ (Z₀ ⧸ Nv.comap Z₀.subtype) := (qRep ρ Z₀ Nv s0 sN).ρ
  let ρ₁ : Representation Λ Γ (Z₁ ⧸ Nv.comap Z₁.subtype) := (qRep ρ Z₁ Nv s1 sN).ρ
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective (Nv.comap Z₀.subtype) v
  have hv' : Submodule.mkQ (Nv.comap Z₁.subtype) ⟨c.1, cocyclesIn_mono hUU' c.2⟩ ∈ Representation.Coinvariants.ker ρ₁ := hv
  set G : Submodule Λ (AlexanderSpanierCochain₂ S D N q) :=
    (Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactSupportCochains₃ S D Λ N q, f = trans ρ q γ c' - c'}) ⊔ Nv with hG
  let L : (Z₁ ⧸ Nv.comap Z₁.subtype) →ₗ[Λ] (AlexanderSpanierCochain₂ S D N q ⧸ G) :=
    Submodule.liftQ _ (G.mkQ ∘ₗ Z₁.subtype) (fun x hx => by
      have hx' : x.1 ∈ G := Submodule.mem_sup_right hx
      exact (Submodule.Quotient.mk_eq_zero _).2 hx')
  have hker : Representation.Coinvariants.ker ρ₁ ≤ LinearMap.ker L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨γ, x⟩, rfl⟩
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (Nv.comap Z₁.subtype) x
    have hm : trans ρ q γ z.1 - z.1 ∈ G :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨γ, z.1, mem_compactCochains_of_mem_cocyclesIn z.2, rfl⟩)
    show L (ρ₁ γ (Submodule.mkQ (Nv.comap Z₁.subtype) z) - Submodule.mkQ (Nv.comap Z₁.subtype) z) = 0
    rw [map_sub]
    have e : L (ρ₁ γ (Submodule.mkQ (Nv.comap Z₁.subtype) z)) - L (Submodule.mkQ (Nv.comap Z₁.subtype) z) =
        G.mkQ (trans ρ q γ z.1 - z.1) := by
      rw [map_sub]
      rfl
    rw [e]
    exact (Submodule.Quotient.mk_eq_zero _).2 hm
  have hcG : c.1 ∈ G := by
    have h1 : L (Submodule.mkQ (Nv.comap Z₁.subtype) ⟨c.1, cocyclesIn_mono hUU' c.2⟩) = 0 := hker hv'
    exact (Submodule.Quotient.mk_eq_zero _).1 h1
  have hav := (average_mem_negligible_iff hs (mem_compactCochains_of_mem_cocyclesIn c.2)).2 hcG
  have hinj := inj_small hs hV hU (hUU'.trans hUW) c.2 hav
  set M : Submodule Λ Z₀ := (Representation.Coinvariants.ker ρ₀).comap (Submodule.mkQ (Nv.comap Z₀.subtype)) with hM
  have hle : (Submodule.span Λ {f | ∃ γ, ∃ c' ∈ Z₀, f = trans ρ q γ c' - c'}) ⊔ Nv ≤ M.map Z₀.subtype := by
    refine sup_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨γ, c', hc', rfl⟩
      refine ⟨⟨trans ρ q γ c' - c', Submodule.sub_mem _ (s0 γ c' hc') hc'⟩, ?_, rfl⟩
      have := Representation.Coinvariants.sub_mem_ker (ρ := ρ₀) γ (Submodule.mkQ (Nv.comap Z₀.subtype) ⟨c', hc'⟩)
      exact this
    · intro w hw
      refine ⟨⟨w, vanishing_le_cocyclesIn U hw⟩, ?_, rfl⟩
      have e : Submodule.mkQ (Nv.comap Z₀.subtype) ⟨w, vanishing_le_cocyclesIn U hw⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 hw
      show Submodule.mkQ (Nv.comap Z₀.subtype) ⟨w, vanishing_le_cocyclesIn U hw⟩ ∈ Representation.Coinvariants.ker ρ₀
      rw [e]
      exact Submodule.zero_mem _
  obtain ⟨c'', hc'', e⟩ := hle hinj
  have : c'' = c := Subtype.ext e
  rw [this] at hc''
  exact hc''

end IntegralDuality.CompactCocyclesAcyclic

open Topology Filter CategoryTheory Limits
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactCocyclesAcyclic
open IntegralDuality.Top
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat IsInvariantOpen Nice IsSec Small)
open IntegralDuality.AveragingCompactCochains IntegralDuality.CompactCochainsAcyclic IntegralDuality.OpenSupportedCocycles IntegralDuality.SmallOpenAcyclic IntegralDuality.SmallOpenInjectivity
open ArithmeticGroupCohomology.QuotientChainShortExact (clAt clOf clAt_ev clOf_of clOf_fin cpc_preimage_inv_smul chi chi_uniq chi_off chi_lc exists_cover)
open ArithmeticGroupCohomology.DiagonalVanishingSplitting (compactSupportSet_union₂ compactSupportSet_empty₂ nice_t2 completelyNormalSpace_of_nice nice_lc nice_sc sat_smul)
open IntegralDuality.CutoffSplitting IntegralDuality.QuotientRepMayerVietoris
open ArithmeticGroupCohomology.QuotientChainShortExact (h0_mono dlim unionU isInvariantOpen_union unionU_mono subset_unionU compact_in small_cover isInvariantOpen_saturation_of_small)
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] {ρ : Representation Λ Γ N}
variable {s : S × D → Γ} {q : ℕ}

theorem acyclic_cocyclesModGerms_quotient_of_empty [IsEmpty S] (hZ : Stab ρ (compactSupportCocycles S D Λ N q))
    (hQ : Stab ρ (van Λ N (Set.univ : Set (S × D)) q)) (j : ℕ) :
    Subsingleton (groupHomology (qRep ρ (compactSupportCocycles S D Λ N q) (van Λ N Set.univ q) hZ hQ) (j + 1)) := by
  refine IntegralDuality.CompactCochainsAcyclic.acyc_q _ _ hZ hQ 0 (fun f _ => Submodule.zero_mem _) (fun f _ => Submodule.zero_mem _)
    ?_ ?_ ?_ j
  · intro f _
    simp
  · intro γ _ f _
    simp
  · intro f _
    refine ⟨∅, fun γ _ => by simp, ?_⟩
    have : f = 0 := by
      funext σ
      exact isEmptyElim σ
    simp [this]

theorem acyc_union [ContinuousConstSMul Γ D] [T2Space D] {n : ℕ} (hN : Nice S D Γ n) (hH : HcTop)
    (hs : IsSec Γ s) (hq : n ≤ q) {f : ℕ → S × Set D} (hf : ∀ k, Small Γ (f k).1 (f k).2)
    (hQ : Stab ρ (van Λ N (Set.univ : Set (S × D)) q)) (m : ℕ)
    (hm : Stab ρ (cocyclesSupportedIn Λ N (unionU (fun k => sat Γ {p | chi (f k).1 (f k).2 p}) m) q)) (j : ℕ) :
    Subsingleton (groupHomology (qRep ρ (cocyclesSupportedIn Λ N (unionU (fun k => sat Γ {p | chi (f k).1 (f k).2 p}) m) q)
      (van Λ N Set.univ q) hm hQ) (j + 1)) := by
  have hWo : ∀ k, IsInvariantOpen Γ (sat Γ {p : S × D | chi (f k).1 (f k).2 p}) := fun k => isInvariantOpen_saturation_of_small (hf k)
  induction m generalizing j with
  | zero => exact acyc_base (hf 0) subset_rfl hm hQ j
  | succ m ih =>
    have hUo := isInvariantOpen_union hWo m
    have hW := hWo (m + 1)
    have hi : ∀ (γ : Γ) p, p ∈ sat Γ {p : S × D | chi (f (m + 1)).1 (f (m + 1)).2 p} ∩
        unionU (fun k => sat Γ {p | chi (f k).1 (f k).2 p}) m → γ • p ∈
          sat Γ {p : S × D | chi (f (m + 1)).1 (f (m + 1)).2 p} ∩
            unionU (fun k => sat Γ {p | chi (f k).1 (f k).2 p}) m :=
      fun γ p hp => ⟨hW.2 γ p hp.1, hUo.2 γ p hp.2⟩
    refine mv_step (stable_cocyclesIn hi) (stable_cocyclesIn hW.2) (stable_cocyclesIn hUo.2) hm hQ
      (cocyclesIn_mono Set.inter_subset_left) (cocyclesIn_mono Set.subset_union_left)
      (cocyclesIn_mono Set.inter_subset_right) (cocyclesIn_mono Set.subset_union_right) (vanishing_le_cocyclesIn _)
      (fun c h1 h2 => mem_cocyclesIn_inter h1 h2) (fun z hz => surj_split hN hH hW.1 hUo.1 hq hz)
      (fun j => acyc_base (hf (m + 1)) Set.inter_subset_left _ hQ j)
      (fun j => acyc_base (hf (m + 1)) subset_rfl _ hQ j)
      (fun j => ih (stable_cocyclesIn hUo.2) j)
      (h0_small hs (hf (m + 1)) hi Set.inter_subset_left subset_rfl _ _ _) j

theorem acyclic_cocyclesModGerms_quotient [ContinuousConstSMul Γ D] [T2Space D] {n : ℕ} (hN : Nice S D Γ n) (hH : HcTop)
    (hs : IsSec Γ s) (hq : n ≤ q) (hZ : Stab ρ (compactSupportCocycles S D Λ N q))
    (hQ : Stab ρ (van Λ N (Set.univ : Set (S × D)) q)) (j : ℕ) :
    Subsingleton (groupHomology (qRep ρ (compactSupportCocycles S D Λ N q) (van Λ N Set.univ q) hZ hQ) (j + 1)) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact acyclic_cocyclesModGerms_quotient_of_empty hZ hQ j
  obtain ⟨f, hf, hc⟩ := small_cover hN
  have hWo : ∀ k, IsInvariantOpen Γ (sat Γ {p : S × D | chi (f k).1 (f k).2 p}) := fun k => isInvariantOpen_saturation_of_small (hf k)
  have hU := isInvariantOpen_union hWo
  have hmono := unionU_mono (fun k => sat Γ {p : S × D | chi (f k).1 (f k).2 p})
  have hcov : ∀ p, ∃ m, p ∈ unionU (fun k => sat Γ {p : S × D | chi (f k).1 (f k).2 p}) m := by
    intro p
    obtain ⟨k, h1, h2⟩ := hc p
    refine ⟨k, subset_unionU (fun k => sat Γ {p : S × D | chi (f k).1 (f k).2 p}) k ⟨1, ?_⟩⟩
    show chi (f k).1 (f k).2 ((1 : Γ) • p)
    rw [one_smul]
    exact ⟨h1.symm, h2⟩
  have hle : ∀ m, cocyclesSupportedIn Λ N (unionU (fun k => sat Γ {p : S × D | chi (f k).1 (f k).2 p}) m) q ≤ compactSupportCocycles S D Λ N q :=
    fun m => by
      rw [← cocyclesIn_univ]
      exact cocyclesIn_mono (Set.subset_univ _)
  refine dlim (fun m => qMap (stable_cocyclesIn (hU m).2) hQ hZ hQ (hle m) le_rfl)
    (fun m => qMap_inj _ _ _ _) ?_ j (fun m => acyc_union hN hH hs hq hf hQ m _ j)
  intro F
  have key : ∀ b : qRep ρ (compactSupportCocycles S D Λ N q) (van Λ N Set.univ q) hZ hQ, ∃ m, ∀ m', m ≤ m' → ∃ a,
      (qMap (stable_cocyclesIn (hU m').2) hQ hZ hQ (hle m') le_rfl).hom a = b := by
    intro b
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective
      ((van Λ N (Set.univ : Set (S × D)) q).comap (compactSupportCocycles S D Λ N q).subtype) b
    obtain ⟨C, hC, hzC⟩ := mem_compactCochains.1 z.2.1
    obtain ⟨m, hm⟩ := compact_in hmono (fun m => (hU m).1) hcov hC
    exact ⟨m, fun m' hmm => ⟨Submodule.mkQ _ ⟨z.1, ⟨⟨C, hC, hm.trans (hmono hmm), hzC⟩, z.2.2⟩⟩, rfl⟩⟩
  choose m hm using key
  exact ⟨F.sup m, fun b hb => hm b _ (Finset.le_sup hb)⟩

end IntegralDuality.CompactCocyclesAcyclic
end
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.Top
open IntegralDuality.AveragingCompactCochains IntegralDuality.CompactCochainsAcyclic IntegralDuality.CompactCocyclesAcyclic

theorem compactCochainAcyclicity_of_top_cohomology (h : HcTop) : CompactCochainAcyclicity := by
  intro S D Λ N Γ _ _ _ _ _ _ _ ρ n hN q
  obtain ⟨s, hs⟩ := ArithmeticGroupCohomology.Top.secEx S D Γ n hN
  have := hN.cts
  have := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_t2 hN
  refine ⟨fun γ f hf => translate_mem_compactCochains (ρ := ρ) hs hf γ, stab_van, stable_cocyclesModGerms hs, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact acyclic_compactCochains_quotient hs _ _ j
  · intro hq i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact acyclic_cocyclesModGerms_quotient hN h hs hq _ _ j

end IntegralDuality.Top
end
end
