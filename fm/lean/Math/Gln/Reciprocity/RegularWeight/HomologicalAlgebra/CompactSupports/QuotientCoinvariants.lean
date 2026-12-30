import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Statements
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.InvariantCutoffs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.EquivariantSection
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactSupportCoinvariants
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat Nice IsSec Small IsBox StarHull)
open IntegralDuality.Top
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
  {ρ : Representation Λ Γ N}

section gen
variable {q : ℕ} {P Q : Submodule Λ (AlexanderSpanierCochain₂ S D N q)} {hP : Stab ρ P} {hQ : Stab ρ Q}

abbrev qq (hP : Stab ρ P) (hQ : Stab ρ Q) (c : AlexanderSpanierCochain₂ S D N q) (hc : c ∈ P) :
    (qRep ρ P Q hP hQ).V :=
  Submodule.Quotient.mk (p := Q.comap P.subtype) ⟨c, hc⟩

theorem quotientRepMk_surjective (x : (qRep ρ P Q hP hQ).V) : ∃ c, ∃ hc : c ∈ P, qq hP hQ c hc = x := by
  induction x using Submodule.Quotient.induction_on with
  | _ c => exact ⟨c.1, c.2, rfl⟩

theorem quotientClass_eq_iff_sub_mem {c c' : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ P) (hc' : c' ∈ P) :
    qq hP hQ c hc = qq hP hQ c' hc' ↔ c - c' ∈ Q :=
  Submodule.Quotient.eq _

theorem quotientRepMk_eq_zero_iff {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ P) : qq hP hQ c hc = 0 ↔ c ∈ Q :=
  Submodule.Quotient.mk_eq_zero _

theorem quotientRepMk_add {c c' : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ P) (hc' : c' ∈ P) :
    qq hP hQ (c + c') (P.add_mem hc hc') = qq hP hQ c hc + qq hP hQ c' hc' := rfl

theorem quotientRepMk_smul (a : Λ) {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ P) :
    qq hP hQ (a • c) (P.smul_mem a hc) = a • qq hP hQ c hc := rfl

theorem rho_quotientRepMk (γ : Γ) {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ P) :
    (qRep ρ P Q hP hQ).ρ γ (qq hP hQ c hc) = qq hP hQ (trans ρ q γ c) (hP γ c hc) := rfl

def rel (ρ : Representation Λ Γ N) (P : Submodule Λ (AlexanderSpanierCochain₂ S D N q)) : Submodule Λ (AlexanderSpanierCochain₂ S D N q) :=
  Submodule.span Λ {f | ∃ γ : Γ, ∃ c' ∈ P, f = trans ρ q γ c' - c'}

theorem rel_le (hP : Stab ρ P) : rel ρ P ≤ P := by
  rw [rel, Submodule.span_le]
  rintro f ⟨γ, c', hc', rfl⟩
  exact P.sub_mem (hP γ c' hc') hc'

theorem coinvariants_mk_eq_zero_of_mem {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ P) (h : c ∈ rel ρ P ⊔ Q) :
    Representation.Coinvariants.mk (qRep ρ P Q hP hQ).ρ (qq hP hQ c hc) = 0 := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h
  have hyP : y ∈ P := rel_le hP hy
  have hzP : z ∈ P := by simpa using P.sub_mem hc hyP
  rw [quotientRepMk_add hyP hzP, (quotientRepMk_eq_zero_iff hzP).2 hz, add_zero]
  clear hc hz hzP h
  induction hy using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨γ, c', hc', rfl⟩ := hf
    rw [Representation.Coinvariants.mk_eq_zero]
    have : qq hP hQ (trans ρ q γ c' - c') hyP = (qRep ρ P Q hP hQ).ρ γ (qq hP hQ c' hc') - qq hP hQ c' hc' := rfl
    rw [this]; exact Representation.Coinvariants.sub_mem_ker _ _
  | zero => exact map_zero (Representation.Coinvariants.mk (qRep ρ P Q hP hQ).ρ)
  | add a b ha hb iha ihb =>
    have haP := rel_le hP ha
    have hbP := rel_le hP hb
    rw [show qq hP hQ (a + b) hyP = qq hP hQ a haP + qq hP hQ b hbP from rfl, map_add, iha, ihb, add_zero]
  | smul t a ha iha =>
    have haP := rel_le hP ha
    rw [show qq hP hQ (t • a) hyP = t • qq hP hQ a haP from rfl, map_smul, iha, smul_zero]

theorem coinvariants_mk_eq_zero_iff {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ P) :
    Representation.Coinvariants.mk (qRep ρ P Q hP hQ).ρ (qq hP hQ c hc) = 0 ↔ c ∈ rel ρ P ⊔ Q := by
  refine ⟨fun h => ?_, coinvariants_mk_eq_zero_of_mem hc⟩
  rw [Representation.Coinvariants.mk_eq_zero] at h
  suffices H : ∀ k ∈ Representation.Coinvariants.ker (qRep ρ P Q hP hQ).ρ, ∀ c (hc : c ∈ P),
      qq hP hQ c hc = k → c ∈ rel ρ P ⊔ Q from H _ h c hc rfl
  intro k hk
  induction hk using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨γ, v⟩, rfl⟩ := hf
    obtain ⟨c', hc', rfl⟩ := quotientRepMk_surjective v
    intro c hc he
    have he' : qq hP hQ c hc = qq hP hQ (trans ρ q γ c' - c') (P.sub_mem (hP γ c' hc') hc') := he
    rw [quotientClass_eq_iff_sub_mem] at he'
    have : c = (c - (trans ρ q γ c' - c')) + (trans ρ q γ c' - c') := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_right he')
      (Submodule.mem_sup_left (Submodule.subset_span ⟨γ, c', hc', rfl⟩))
  | zero =>
    intro c hc he
    exact Submodule.mem_sup_right ((quotientRepMk_eq_zero_iff hc).1 he)
  | add a b _ _ iha ihb =>
    intro c hc he
    obtain ⟨ca, hca, rfl⟩ := quotientRepMk_surjective a
    obtain ⟨cb, hcb, rfl⟩ := quotientRepMk_surjective b
    have e1 := iha ca hca rfl
    have e2 := ihb cb hcb rfl
    rw [← quotientRepMk_add hca hcb, quotientClass_eq_iff_sub_mem] at he
    have : c = (c - (ca + cb)) + ca + cb := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_right he) e1) e2
  | smul t a _ iha =>
    intro c hc he
    obtain ⟨ca, hca, rfl⟩ := quotientRepMk_surjective a
    have e1 := iha ca hca rfl
    rw [← quotientRepMk_smul t hca, quotientClass_eq_iff_sub_mem] at he
    have : c = (c - t • ca) + t • ca := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_right he) (Submodule.smul_mem _ t e1)

end gen

section hom
variable {q q' : ℕ} {P Q : Submodule Λ (AlexanderSpanierCochain₂ S D N q)} {hP : Stab ρ P} {hQ : Stab ρ Q}
  {P' Q' : Submodule Λ (AlexanderSpanierCochain₂ S D N q')} {hP' : Stab ρ P'} {hQ' : Stab ρ Q'}

def qHom (hP : Stab ρ P) (hQ : Stab ρ Q) (hP' : Stab ρ P') (hQ' : Stab ρ Q')
    (f : AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S D N q') (hfP : ∀ c ∈ P, f c ∈ P') (hfQ : ∀ c ∈ P, c ∈ Q → f c ∈ Q')
    (hf : ∀ γ c, f (trans ρ q γ c) = trans ρ q' γ (f c)) : qRep ρ P Q hP hQ ⟶ qRep ρ P' Q' hP' hQ' :=
  Rep.ofHom
    { toLinearMap := Submodule.mapQ _ _ (f.restrict hfP) (fun c hc => hfQ c.1 c.2 hc)
      isIntertwining' := fun γ => by
        apply Submodule.linearMap_qext; ext c
        exact congrArg (Submodule.Quotient.mk (p := Q'.comap P'.subtype)) (Subtype.ext (hf γ c.1)) }

theorem quotientRepHom_quotientRepMk (f : AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S D N q') (hfP : ∀ c ∈ P, f c ∈ P') (hfQ : ∀ c ∈ P, c ∈ Q → f c ∈ Q')
    (hf : ∀ γ c, f (trans ρ q γ c) = trans ρ q' γ (f c)) {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ P) :
    (qHom hP hQ hP' hQ' f hfP hfQ hf).hom (qq hP hQ c hc) = qq hP' hQ' (f c) (hfP c hc) := rfl

end hom
end IntegralDuality.CompactSupportCoinvariants
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactSupportCoinvariants
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat Nice IsSec Small IsBox StarHull)
open IntegralDuality.Top
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D]

theorem van_anti {U V : Set (S × D)} (h : U ⊆ V) (q : ℕ) : van Λ N V q ≤ van Λ N U q :=
  fun _ hf p hp => hf p (h hp)

def compactSupportSubmodule (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D N q) where
  carrier := {f | ∃ C, Cpc C ∧ f ∈ van Λ N Cᶜ q}
  add_mem' := by
    rintro f g ⟨C, hC, hf⟩ ⟨C', hC', hg⟩
    refine ⟨C ∪ C', ArithmeticGroupCohomology.DiagonalVanishingSplitting.compactSupportSet_union₂ hC hC', Submodule.add_mem _ ?_ ?_⟩
    · exact van_anti (Set.compl_subset_compl.2 Set.subset_union_left) q hf
    · exact van_anti (Set.compl_subset_compl.2 Set.subset_union_right) q hg
  zero_mem' := ⟨∅, ArithmeticGroupCohomology.DiagonalVanishingSplitting.compactSupportSet_empty₂, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro c f ⟨C, hC, hf⟩
    exact ⟨C, hC, Submodule.smul_mem _ c hf⟩

theorem mem_compactCochains_iff {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} : f ∈ compactSupportCochains₃ S D Λ N q ↔ ∃ C, Cpc C ∧ f ∈ van Λ N Cᶜ q := by
  constructor
  · intro hf
    have hle : compactSupportCochains₃ S D Λ N q ≤ compactSupportSubmodule (S := S) (D := D) (Λ := Λ) (N := N) q := iSup₂_le fun C hC g hg => ⟨C, hC, hg⟩
    exact hle hf
  · rintro ⟨C, hC, hf⟩
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C : Set (S × D) | Cpc C}) => van Λ N Cᶜ q) C hC le_rfl) hf

theorem vanishing_le_compactCochains (q : ℕ) : van Λ N (Set.univ : Set (S × D)) q ≤ compactSupportCochains₃ S D Λ N q := fun f hf =>
  mem_compactCochains_iff.2 ⟨∅, ArithmeticGroupCohomology.DiagonalVanishingSplitting.compactSupportSet_empty₂, by simpa using hf⟩

theorem dif_van {U : Set (S × D)} {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ van Λ N U q) :
    dif Λ q f ∈ van Λ N U (q + 1) := by
  intro p hp
  have h1 : ∀ i : Fin (q + 2), ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => p.2),
      f p.1 (fun j => x (i.succAbove j)) = 0 := fun i => by
    have c : Continuous (fun x : Fin (q + 2) → D => fun j => x (i.succAbove j)) :=
      continuous_pi fun j => continuous_apply _
    exact (c.tendsto (fun _ => p.2)).eventually (hf p hp)
  filter_upwards [eventually_all.2 h1] with x hx
  change ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) • f p.1 (fun j => x (i.succAbove j)) = 0
  simp [hx]

theorem differential_mem_compactCochains {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ compactSupportCochains₃ S D Λ N q) : dif Λ q f ∈ compactSupportCochains₃ S D Λ N (q + 1) := by
  obtain ⟨C, hC, h⟩ := mem_compactCochains_iff.1 hf
  exact mem_compactCochains_iff.2 ⟨C, hC, dif_van h⟩

theorem dif_dif' (hAl : Alg) (q : ℕ) (f : AlexanderSpanierCochain₂ S D N q) : dif Λ (q + 1) (dif Λ q f) = 0 := by
  unfold Alg at hAl; exact (hAl S S D D Λ N).1 q f

section ker
variable (φ : S → S → Module.End Λ N) (hrow : ∀ σ, {τ | φ σ τ ≠ 0}.Finite)
include hrow

theorem kernelOp_finite_support_of_row {q : ℕ} (f : AlexanderSpanierCochain₂ S D N q) (σ : S) (x : Fin (q + 1) → D) :
    (Function.support fun τ => φ σ τ (f τ x)).Finite :=
  (hrow σ).subset fun τ h h' => h (by simp [show φ σ τ = 0 by simpa using h'])

theorem kernelOp_eq_sum_row {q : ℕ} (f : AlexanderSpanierCochain₂ S D N q) (σ : S) (x : Fin (q + 1) → D) :
    kernelOp φ f σ x = ∑ τ ∈ (hrow σ).toFinset, φ σ τ (f τ x) :=
  finsum_eq_sum_of_support_subset _ (by
    intro τ h; simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]; intro h0; exact h (by simp [h0]))

def kernelOpLinear (q : ℕ) : AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S D N q where
  toFun := kernelOp φ
  map_add' f g := by
    funext σ x
    simp only [kernelOp_eq_sum_row φ hrow, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext σ x
    simp only [kernelOp_eq_sum_row φ hrow, Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

theorem kernelOpLinear_apply {q : ℕ} (f : AlexanderSpanierCochain₂ S D N q) : kernelOpLinear φ hrow q f = kernelOp φ f := rfl

theorem kernelOp_eventually_eq_zero {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} {σ : S} {y : D}
    (h : ∀ τ, φ σ τ ≠ 0 → ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), f τ x = 0) :
    ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => y), kernelOp φ f σ x = 0 := by
  have := (hrow σ).eventually_all.2 (fun τ (hτ : τ ∈ {τ | φ σ τ ≠ 0}) => h τ hτ)
  filter_upwards [this] with x hx
  unfold kernelOp
  rw [finsum_eq_zero_of_forall_eq_zero]
  intro τ
  by_cases h0 : φ σ τ = 0
  · simp [h0]
  · simp [hx τ h0]

theorem kernelOp_mem_vanishing {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ van Λ N (Set.univ : Set (S × D)) q) :
    kernelOp φ f ∈ van Λ N (Set.univ : Set (S × D)) q := fun p _ =>
  kernelOp_eventually_eq_zero φ hrow fun τ _ => hf (τ, p.2) trivial

theorem kernelOp_mem_compactSupport (hcol : ∀ τ, {σ | φ σ τ ≠ 0}.Finite) {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ compactSupportCochains₃ S D Λ N q) :
    kernelOp φ f ∈ compactSupportCochains₃ S D Λ N q := by
  obtain ⟨C, hC, h⟩ := mem_compactCochains_iff.1 hf
  refine mem_compactCochains_iff.2 ⟨{p | ∃ τ, φ p.1 τ ≠ 0 ∧ (τ, p.2) ∈ C}, ⟨?_, fun σ => ?_⟩, fun p hp => ?_⟩
  · refine (hC.1.biUnion fun τ _ => hcol τ).subset ?_
    rintro _ ⟨p, ⟨τ, hτ, hp⟩, rfl⟩
    exact Set.mem_biUnion ⟨(τ, p.2), hp, rfl⟩ hτ
  · have : {x | (σ, x) ∈ {p : S × D | ∃ τ, φ p.1 τ ≠ 0 ∧ (τ, p.2) ∈ C}} =
        ⋃ τ ∈ {τ | φ σ τ ≠ 0}, {x | (τ, x) ∈ C} := by ext x; simp
    rw [this]
    exact (hrow σ).isCompact_biUnion fun τ _ => hC.2 τ
  · refine kernelOp_eventually_eq_zero φ hrow fun τ hτ => h (τ, p.2) fun hc => hp ⟨τ, hτ, hc⟩

theorem kernelOp_differential (hAl : Alg) {q : ℕ} (f : AlexanderSpanierCochain₂ S D N q) : kernelOp φ (dif Λ q f) = dif Λ q (kernelOp φ f) := by
  unfold Alg at hAl; exact ((hAl S S D D Λ N).2.2.2.2.2.1 φ q f hrow).symm

end ker

section grp
variable [Group Γ] [MulAction Γ S] [MulAction Γ D]
  {ρ : Representation Λ Γ N}

theorem trans_apply (q : ℕ) (γ : Γ) (f : AlexanderSpanierCochain₂ S D N q) (σ : S) (x : Fin (q + 1) → D) :
    trans ρ q γ f σ x = ρ γ (f (γ⁻¹ • σ) (fun i => γ⁻¹ • x i)) := rfl

theorem trans_dif (q : ℕ) (γ : Γ) (f : AlexanderSpanierCochain₂ S D N q) :
    trans ρ (q + 1) γ (dif Λ q f) = dif Λ q (trans ρ q γ f) := by
  funext σ x
  simp [trans_apply, dif, map_sum, map_smul]

theorem neg_anti {U V : Set (S × D)} (h : U ⊆ V) (q : ℕ) : neg ρ V q ≤ neg ρ U q :=
  fun _ hf => ⟨hf.1, van_anti h q hf.2⟩

def compactModGroupSubmodule (O : Set (S × D)) (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D N q) where
  carrier := {f | ∃ C, Cpc C ∧ C ⊆ O ∧ f ∈ neg ρ (sat Γ C)ᶜ q}
  add_mem' := by
    rintro f g ⟨C, hC, hCO, hf⟩ ⟨C', hC', hg'⟩
    obtain ⟨hCO', hg⟩ := hg'
    refine ⟨C ∪ C', ArithmeticGroupCohomology.DiagonalVanishingSplitting.compactSupportSet_union₂ hC hC', Set.union_subset hCO hCO', Submodule.add_mem _ ?_ ?_⟩
    · exact neg_anti (Set.compl_subset_compl.2 (ArithmeticGroupCohomology.DiagonalVanishingSplitting.sat_mono Set.subset_union_left)) q hf
    · exact neg_anti (Set.compl_subset_compl.2 (ArithmeticGroupCohomology.DiagonalVanishingSplitting.sat_mono Set.subset_union_right)) q hg
  zero_mem' := ⟨∅, ArithmeticGroupCohomology.DiagonalVanishingSplitting.compactSupportSet_empty₂, Set.empty_subset _, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro c f ⟨C, hC, hCO, hf⟩
    exact ⟨C, hC, hCO, Submodule.smul_mem _ c hf⟩

theorem mem_cpt {O : Set (S × D)} {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} :
    f ∈ cpt ρ O q ↔ ∃ C, Cpc C ∧ C ⊆ O ∧ f ∈ neg ρ (sat Γ C)ᶜ q := by
  constructor
  · intro hf
    have hle : cpt ρ O q ≤ compactModGroupSubmodule (ρ := ρ) O q :=
      iSup₂_le fun C hC g hg => ⟨C, hC.1, hC.2, hg⟩
    exact hle hf
  · rintro ⟨C, hC, hCO, hf⟩
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C | Cpc C ∧ C ⊆ O}) => neg ρ (sat Γ C)ᶜ q) C ⟨hC, hCO⟩ le_rfl) hf

variable {φ : S → S → Module.End Λ N} (hφ : IsKer ρ φ)
include hφ

theorem ker_move (γ : Γ) (σ τ : S) (h : φ σ τ ≠ 0) : φ (γ • σ) (γ • τ) ≠ 0 := by
  intro h0
  have e := hφ.inv γ σ τ
  rw [h0, zero_mul] at e
  apply h
  calc φ σ τ = (ρ γ⁻¹ * ρ γ) * φ σ τ := by rw [← map_mul, inv_mul_cancel, map_one, one_mul]
    _ = 0 := by rw [mul_assoc, ← e, mul_zero]

theorem ker_apply (γ : Γ) (σ τ : S) (v : N) : φ (γ • σ) (γ • τ) (ρ γ v) = ρ γ (φ σ τ v) :=
  congrArg (fun g : Module.End Λ N => g v) (hφ.inv γ σ τ)

theorem kernelOp_translate {q : ℕ} (γ : Γ) (f : AlexanderSpanierCochain₂ S D N q) : kernelOp φ (trans ρ q γ f) = trans ρ q γ (kernelOp φ f) := by
  funext σ x
  rw [trans_apply]
  simp only [kernelOp]
  rw [map_finsum (ρ γ) (kernelOp_finite_support_of_row φ hφ.row f _ _)]
  rw [← finsum_comp_equiv (MulAction.toPerm γ : Equiv.Perm S)]
  congr 1; funext τ
  simp only [MulAction.toPerm_apply, trans_apply, inv_smul_smul]
  have := ker_apply hφ γ (γ⁻¹ • σ) τ (f τ fun i => γ⁻¹ • x i)
  rwa [smul_inv_smul] at this

theorem kernelOp_mem_invariants {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ invt ρ q) : kernelOp φ f ∈ invt ρ q := by
  intro γ σ x
  simp only [kernelOp]
  rw [map_finsum (ρ γ) (kernelOp_finite_support_of_row φ hφ.row f _ _)]
  rw [← finsum_comp_equiv (MulAction.toPerm γ : Equiv.Perm S)]
  congr 1; funext τ
  simp only [MulAction.toPerm_apply]
  rw [hf γ τ x, ker_apply hφ]

theorem kernelOp_mem_negligible {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ neg ρ (Set.univ : Set (S × D)) q) :
    kernelOp φ f ∈ neg ρ (Set.univ : Set (S × D)) q :=
  ⟨kernelOp_mem_invariants hφ hf.1, kernelOp_mem_vanishing φ hφ.row hf.2⟩

theorem kernelOp_mem_compactModGroup {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ cpt ρ (Set.univ : Set (S × D)) q) :
    kernelOp φ f ∈ cpt ρ (Set.univ : Set (S × D)) q := by
  obtain ⟨C, hC, -, hf⟩ := mem_cpt.1 hf
  refine mem_cpt.2 ⟨{p | ∃ τ, φ p.1 τ ≠ 0 ∧ (τ, p.2) ∈ C}, ⟨?_, fun σ => ?_⟩, Set.subset_univ _,
    kernelOp_mem_invariants hφ hf.1, fun p hp => ?_⟩
  · refine (hC.1.biUnion fun τ _ => hφ.col τ).subset ?_
    rintro _ ⟨p, ⟨τ, hτ, hp⟩, rfl⟩
    exact Set.mem_biUnion ⟨(τ, p.2), hp, rfl⟩ hτ
  · have : {x | (σ, x) ∈ {p : S × D | ∃ τ, φ p.1 τ ≠ 0 ∧ (τ, p.2) ∈ C}} =
        ⋃ τ ∈ {τ | φ σ τ ≠ 0}, {x | (τ, x) ∈ C} := by ext x; simp
    rw [this]
    exact (hφ.row σ).isCompact_biUnion fun τ _ => hC.2 τ
  · refine kernelOp_eventually_eq_zero φ hφ.row fun τ hτ => hf.2 (τ, p.2) fun ⟨γ, hγ⟩ => hp ⟨γ, ?_⟩
    exact ⟨γ • τ, ker_move hφ γ p.1 τ hτ, hγ⟩

end grp
end IntegralDuality.CompactSupportCoinvariants
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactSupportCoinvariants
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat Nice IsSec Small IsBox StarHull)
open IntegralDuality.Top
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D]

theorem exact_vanishing_univ₂ (hA : Acyc) [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] {n : ℕ}
    (e : D ≃ₜ (Fin n → ℝ)) : IsExactFamily (van Λ N (Set.univ : Set (S × D))) := by
  refine hA S D Λ N Set.univ (fun σ => by simp) (fun σ => ⟨e.symm 0, trivial⟩) ?_
  intro σ C hC _
  obtain ⟨R, hR0, hR⟩ := (hC.image e.continuous).isBounded.subset_closedBall_lt 0 (0 : Fin n → ℝ)
  refine ⟨e.symm '' Metric.closedBall 0 R, (isCompact_closedBall 0 R).image e.symm.continuous, ?_,
    fun _ _ => trivial, n, e, e.isEmbedding, e.symm 0, ⟨0, by simp [hR0.le], rfl⟩, ?_⟩
  · intro x hx
    exact ⟨e x, hR ⟨x, hx, rfl⟩, by simp⟩
  · rintro y ⟨b, hb, rfl⟩ v hv
    have h0 : e (e.symm 0) ∈ Metric.closedBall (0 : Fin n → ℝ) R := by simp [hR0.le]
    have hb' : e (e.symm b) ∈ Metric.closedBall (0 : Fin n → ℝ) R := by simpa using hb
    have hv' : v ∈ Metric.closedBall (0 : Fin n → ℝ) R :=
      (convex_closedBall 0 R).segment_subset h0 hb' hv
    exact ⟨e.symm v, ⟨v, hv', rfl⟩, by simp⟩

theorem exact_negligible_univ (hA : Acyc) (hE : Eqv) [Group Γ] [MulAction Γ S] [MulAction Γ D] (ρ : Representation Λ Γ N) {n : ℕ} (hn : Nice S D Γ n) :
    IsExactFamily (neg ρ (Set.univ : Set (S × D))) := by
  obtain ⟨s, hs⟩ := ArithmeticGroupCohomology.Top.secEx S D Γ n hn
  haveI := hn.cts
  haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_t2 hn
  haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_lc hn
  haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_sc hn
  obtain ⟨e⟩ := hn.cell
  exact hE S D Λ N Γ ρ s Set.univ hs ⟨fun σ => by simp, fun _ _ _ => trivial⟩ (exact_vanishing_univ₂ hA e)

def cellCompactSubmodule (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ Unit D N q) where
  carrier := {f | ∃ C : Set D, IsCompact C ∧ f ∈ cellVanishingCochains Λ N Cᶜ q}
  add_mem' := by
    rintro f g ⟨C, hC, hf⟩ ⟨C', hC', hg⟩
    refine ⟨C ∪ C', hC.union hC', Submodule.add_mem _ ?_ ?_⟩
    · exact van_anti (U := {p | p.2 ∈ (C ∪ C')ᶜ}) (V := {p | p.2 ∈ Cᶜ}) (fun p hp h => hp (Or.inl h)) q hf
    · exact van_anti (U := {p | p.2 ∈ (C ∪ C')ᶜ}) (V := {p | p.2 ∈ C'ᶜ}) (fun p hp h => hp (Or.inr h)) q hg
  zero_mem' := ⟨∅, isCompact_empty, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro c f ⟨C, hC, hf⟩
    exact ⟨C, hC, Submodule.smul_mem _ c hf⟩

theorem mem_cellCompactCochains {q : ℕ} {f : AlexanderSpanierCochain₂ Unit D N q} :
    f ∈ cellCompactCochains Λ N (Set.univ : Set D) q ↔ ∃ C : Set D, IsCompact C ∧ f ∈ cellVanishingCochains Λ N Cᶜ q := by
  constructor
  · intro hf
    have hle : cellCompactCochains Λ N (Set.univ : Set D) q ≤ cellCompactSubmodule (D := D) (Λ := Λ) q := iSup₂_le fun C hC g hg => ⟨C, hC.1, hg⟩
    exact hle hf
  · rintro ⟨C, hC, hf⟩
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C : Set D | IsCompact C ∧ C ⊆ Set.univ}) => cellVanishingCochains Λ N Cᶜ q) C
      ⟨hC, Set.subset_univ _⟩ le_rfl) hf

abbrev cochainFibre {q : ℕ} (c : AlexanderSpanierCochain₂ S D N q) (σ : S) : AlexanderSpanierCochain₂ Unit D N q := fun _ => c σ

theorem fibre_mem_compactSupport {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) (σ : S) :
    cochainFibre c σ ∈ cellCompactCochains Λ N (Set.univ : Set D) q := by
  obtain ⟨K, hK, h⟩ := mem_compactCochains_iff.1 hc
  exact mem_cellCompactCochains.2 ⟨{x | (σ, x) ∈ K}, hK.2 σ, fun p hp => h (σ, p.2) hp⟩

theorem differential_fiber {q : ℕ} (c : AlexanderSpanierCochain₂ S D N q) (σ : S) : dif Λ q (cochainFibre c σ) = cochainFibre (dif Λ q c) σ := rfl

theorem fiber_mem_cocycles {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ cyc (compactSupportCochains₃ S D Λ N) q) (σ : S) :
    cochainFibre c σ ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) q := by
  refine ⟨fibre_mem_compactSupport hc.1 σ, ?_⟩
  have h : dif Λ q c = 0 := hc.2
  change dif Λ q (cochainFibre c σ) = 0
  rw [differential_fiber, h]; rfl

theorem fiber_mem_cellVanishingCochains {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ van Λ N (Set.univ : Set (S × D)) q) (σ : S) :
    cochainFibre c σ ∈ cellVanishingCochains Λ N (Set.univ : Set D) q := fun p _ => hc (σ, p.2) trivial

abbrev pm {q : ℕ} (h : D → D) (c : AlexanderSpanierCochain₂ Unit D N q) : AlexanderSpanierCochain₂ Unit D N q := fun s x => c s (fun i => h (x i))

theorem pullback_mem_cellCompact_cocycles {q : ℕ} (h : D ≃ₜ D) {c : AlexanderSpanierCochain₂ Unit D N q} (hc : c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) q) :
    pm h c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) q := by
  obtain ⟨⟨K, hK, hv⟩, hd⟩ := And.imp_left mem_cellCompactCochains.1 hc
  refine ⟨mem_cellCompactCochains.2 ⟨h.symm '' K, hK.image h.symm.continuous, fun p hp => ?_⟩, ?_⟩
  · have hp' : h p.2 ∈ Kᶜ := fun hk => hp ⟨h p.2, hk, by simp⟩
    have := hv (p.1, h p.2) hp'
    have hc' : Continuous fun x : Fin (q + 1) → D => fun i => h (x i) :=
      continuous_pi fun i => h.continuous.comp (continuous_apply i)
    exact (hc'.tendsto (fun _ => p.2)).eventually this
  · have h0 : dif Λ q c = 0 := hd
    change dif Λ q (pm h c) = 0
    exact congrArg (pm h) h0

abbrev uc {q : ℕ} (u : Module.End Λ N) (c : AlexanderSpanierCochain₂ Unit D N q) : AlexanderSpanierCochain₂ Unit D N q := fun s x => u (c s x)

theorem uc_mem_cyc {q : ℕ} (u : Module.End Λ N) {c : AlexanderSpanierCochain₂ Unit D N q} (hc : c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) q) :
    uc u c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) q := by
  obtain ⟨⟨K, hK, hv⟩, hd⟩ := And.imp_left mem_cellCompactCochains.1 hc
  refine ⟨mem_cellCompactCochains.2 ⟨K, hK, fun p hp => ?_⟩, ?_⟩
  · filter_upwards [hv p hp] with x hx
    simp [uc, hx]
  · have h0 : dif Λ q c = 0 := hd
    change dif Λ q (uc u c) = 0
    have : dif Λ q (uc u c) = uc u (dif Λ q c) := by
      funext s x; simp [uc, dif, map_sum, map_smul]
    rw [this, h0]; funext s x; simp [uc]

section ori
variable {n : ℕ} {I₀ : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n →ₗ[Λ] N}

def IsCellIntegral (I₀ : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n →ₗ[Λ] N) : Prop :=
  (∀ (u : Module.End Λ N) c c' (hc : c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n)
    (hc' : c' ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n), (∀ σ x, c' σ x = u (c σ x)) → I₀ ⟨c', hc'⟩ = u (I₀ ⟨c, hc⟩)) ∧
  ∀ h ∈ Subgroup.closure (Set.range fun h : D ≃ₜ D => h ^ 2), ∀ c c' (hc : c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n)
    (hc' : c' ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n), c' = pmap Λ (fun _ x => h x) n c → I₀ ⟨c', hc'⟩ = I₀ ⟨c, hc⟩

theorem cellIntegral_pullback_smul [Group Γ] [MulAction Γ S] [MulAction Γ D] (hn : Nice S D Γ n) (hB : IsCellIntegral I₀) (γ : Γ)
    {c : AlexanderSpanierCochain₂ Unit D N n} (hc : c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n)
    (hc' : pm (fun x => γ • x) c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n) :
    I₀ ⟨pm (fun x => γ • x) c, hc'⟩ = I₀ ⟨c, hc⟩ := by
  obtain ⟨h, hh, hx⟩ := hn.ori 2 two_pos γ
  refine hB.2 h hh c _ hc hc' ?_
  funext s x
  simp only [pm, IntegralDuality.Top.pmap, LinearMap.coe_mk, AddHom.coe_mk, hx]

theorem fiberIntegral_translate [Group Γ] [MulAction Γ S] [MulAction Γ D] {ρ : Representation Λ Γ N} (hn : Nice S D Γ n)
    (hB : IsCellIntegral I₀) (γ : Γ) (c : AlexanderSpanierCochain₂ S D N n) (σ : S) :
    fiberIntegral I₀ (trans ρ n γ c) σ = ρ γ (fiberIntegral I₀ c (γ⁻¹ • σ)) := by
  haveI := hn.cts
  by_cases h : cochainFibre c (γ⁻¹ • σ) ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n
  · have h1 : pm (fun x => γ⁻¹ • x) (cochainFibre c (γ⁻¹ • σ)) ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n :=
      pullback_mem_cellCompact_cocycles (Homeomorph.smul γ⁻¹) h
    have h2 := uc_mem_cyc (ρ γ) h1
    have h' : cochainFibre (trans ρ n γ c) σ ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n := h2
    unfold fiberIntegral
    rw [dif_pos h, dif_pos h']
    calc I₀ ⟨cochainFibre (trans ρ n γ c) σ, h'⟩ = I₀ ⟨uc (ρ γ) (pm (fun x => γ⁻¹ • x) (cochainFibre c (γ⁻¹ • σ))), h2⟩ := rfl
      _ = ρ γ (I₀ ⟨pm (fun x => γ⁻¹ • x) (cochainFibre c (γ⁻¹ • σ)), h1⟩) := hB.1 _ _ _ h1 h2 fun _ _ => rfl
      _ = ρ γ (I₀ ⟨cochainFibre c (γ⁻¹ • σ), h⟩) := by rw [cellIntegral_pullback_smul hn hB γ⁻¹ h h1]
  · have h' : cochainFibre (trans ρ n γ c) σ ∉ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n := fun h' => h (by
      have e : cochainFibre c (γ⁻¹ • σ) = uc (ρ γ⁻¹) (pm (fun x => γ • x) (cochainFibre (trans ρ n γ c) σ)) := by
        funext s x
        show c (γ⁻¹ • σ) x = ρ γ⁻¹ (ρ γ (c (γ⁻¹ • σ) (fun i => γ⁻¹ • γ • x i)))
        simp only [inv_smul_smul]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rw [e]; exact uc_mem_cyc _ (pullback_mem_cellCompact_cocycles (Homeomorph.smul γ) h'))
    unfold fiberIntegral
    rw [dif_neg h, dif_neg h', map_zero]

end ori
end IntegralDuality.CompactSupportCoinvariants
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactSupportCoinvariants
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat Nice IsSec Small IsBox StarHull)
open IntegralDuality.Top
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D]

variable (S D Λ N) in
abbrev vu (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D N q) := van Λ N (Set.univ : Set (S × D)) q

variable (S D Λ N) in
def coboundariesModGerms : (q : ℕ) → Submodule Λ (AlexanderSpanierCochain₂ S D N q)
  | 0 => vu S D Λ N 0
  | q + 1 => (compactSupportCochains₃ S D Λ N q).map (dif Λ q) ⊔ vu S D Λ N (q + 1)

theorem mem_coboundariesModGerms {q : ℕ} {c : AlexanderSpanierCochain₂ S D N (q + 1)} :
    c ∈ coboundariesModGerms S D Λ N (q + 1) ↔ ∃ x ∈ compactSupportCochains₃ S D Λ N q, ∃ g ∈ vu S D Λ N (q + 1), dif Λ q x + g = c := by
  simp only [coboundariesModGerms, Submodule.mem_sup, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, g, hg, rfl⟩
    exact ⟨x, hx, g, hg, rfl⟩
  · rintro ⟨x, hx, g, hg, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, g, hg, rfl⟩

theorem differential_mem_coboundariesModGerms {q : ℕ} {x : AlexanderSpanierCochain₂ S D N q} (hx : x ∈ compactSupportCochains₃ S D Λ N q) : dif Λ q x ∈ coboundariesModGerms S D Λ N (q + 1) :=
  mem_coboundariesModGerms.2 ⟨x, hx, 0, Submodule.zero_mem _, add_zero _⟩

theorem germs_le_coboundariesModGerms (q : ℕ) : vu S D Λ N q ≤ coboundariesModGerms S D Λ N q := by
  cases q with
  | zero => exact le_rfl
  | succ q => exact le_sup_right

theorem mem_cocyclesModGerms {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} :
    c ∈ compactSupportCocycles S D Λ N q ↔ c ∈ compactSupportCochains₃ S D Λ N q ∧ dif Λ q c ∈ vu S D Λ N (q + 1) := Iff.rfl

theorem germs_le_cocyclesModGerms (q : ℕ) : vu S D Λ N q ≤ compactSupportCocycles S D Λ N q := fun _ hg =>
  mem_cocyclesModGerms.2 ⟨vanishing_le_compactCochains q hg, dif_van hg⟩

theorem coboundariesModGerms_le_cocyclesModGerms (hAl : Alg) (q : ℕ) : coboundariesModGerms S D Λ N q ≤ compactSupportCocycles S D Λ N q := by
  cases q with
  | zero => exact germs_le_cocyclesModGerms 0
  | succ q =>
    intro c hc
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_coboundariesModGerms.1 hc
    refine mem_cocyclesModGerms.2 ⟨Submodule.add_mem _ (differential_mem_compactCochains hx) (vanishing_le_compactCochains _ hg), ?_⟩
    rw [map_add, dif_dif' hAl, zero_add]
    exact dif_van hg

theorem cocyclesModGerms_le_compactCochains (q : ℕ) : compactSupportCocycles S D Λ N q ≤ compactSupportCochains₃ S D Λ N q := inf_le_left

theorem coboundariesModGerms_le_compactCochains (hAl : Alg) (q : ℕ) : coboundariesModGerms S D Λ N q ≤ compactSupportCochains₃ S D Λ N q := (coboundariesModGerms_le_cocyclesModGerms hAl q).trans (cocyclesModGerms_le_compactCochains q)

theorem corr (hAl : Alg) (hV : IsExactFamily (van Λ N (Set.univ : Set (S × D)))) {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCocycles S D Λ N q) :
    ∃ g ∈ vu S D Λ N q, dif Λ q g = dif Λ q c ∧ c - g ∈ cyc (compactSupportCochains₃ S D Λ N) q := by
  have h : dif Λ q c ∈ cyc (van Λ N (Set.univ : Set (S × D))) (q + 1) := ⟨(mem_cocyclesModGerms.1 hc).2, dif_dif' hAl q c⟩
  obtain ⟨g, hg, e⟩ := Submodule.mem_map.1 (hV (q + 1) h)
  refine ⟨g, hg, e, Submodule.sub_mem _ (mem_cocyclesModGerms.1 hc).1 (vanishing_le_compactCochains q hg), ?_⟩
  change dif Λ q (c - g) = 0
  rw [map_sub, e, sub_self]

theorem cocyclesModGerms_le_coboundariesModGerms (hAl : Alg) (hV : IsExactFamily (van Λ N (Set.univ : Set (S × D)))) {q : ℕ}
    (hE : cyc (compactSupportCochains₃ S D Λ N) q ≤ coboundaryFamily (compactSupportCochains₃ S D Λ N) q) : compactSupportCocycles S D Λ N q ≤ coboundariesModGerms S D Λ N q := by
  intro c hc
  obtain ⟨g, hg, -, hcg⟩ := corr hAl hV hc
  have hb := hE hcg
  cases q with
  | zero =>
    have h0 : c - g = 0 := hb
    rw [sub_eq_zero.1 h0]; exact hg
  | succ q =>
    obtain ⟨x, hx, ex⟩ := Submodule.mem_map.1 hb
    exact mem_coboundariesModGerms.2 ⟨x, hx, g, hg, by rw [ex]; abel⟩

section data
variable [Group Γ] [MulAction Γ S] [MulAction Γ D]
  {ρ : Representation Λ Γ N}

variable (S D) in
structure Dat (ρ : Representation Λ Γ N) (n : ℕ) where
  I₀ : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n →ₗ[Λ] N
  e : D ≃ₜ (Fin n → ℝ)
  nice : Nice S D Γ n
  al : Alg
  isOrientation₂ : IsBoxOrientation e I₀
  box : IsCellIntegral I₀
  exV : IsExactFamily (van Λ N (Set.univ : Set (S × D)))
  exN : IsExactFamily (neg ρ (Set.univ : Set (S × D)))
  fib1 : ∀ q, q ≠ n → cyc (compactSupportCochains₃ S D Λ N) q ≤ coboundaryFamily (compactSupportCochains₃ S D Λ N) q
  fib2 : ∀ c ∈ cyc (compactSupportCochains₃ S D Λ N) n, (∀ σ, fiberIntegral I₀ c σ = 0) → c ∈ coboundaryFamily (compactSupportCochains₃ S D Λ N) n
  fib3 : ∀ σ v, ∃ c ∈ cyc (compactSupportCochains₃ S D Λ N) n, fiberIntegral I₀ c σ = v ∧ ∀ σ', σ' ≠ σ → c σ' = 0
  fib4 : ∀ c ∈ cyc (compactSupportCochains₃ S D Λ N) n, {σ | fiberIntegral I₀ c σ ≠ 0}.Finite
  av : ∀ q, AlexanderSpanierCochain₂ S D N q → AlexanderSpanierCochain₂ S D N q
  stC : ∀ q, Stab ρ (compactSupportCochains₃ S D Λ N q)
  stQ : ∀ q, Stab ρ (vu S D Λ N q)
  stZ : ∀ q, Stab ρ (compactSupportCocycles S D Λ N q)
  acC : ∀ q i, 0 < i → Subsingleton (groupHomology (qRep ρ _ _ (stC q) (stQ q)) i)
  acZ : ∀ q, n ≤ q → ∀ i, 0 < i → Subsingleton (groupHomology (qRep ρ _ _ (stZ q) (stQ q)) i)
  avAdd : ∀ q, ∀ c ∈ compactSupportCochains₃ S D Λ N q, ∀ c' ∈ compactSupportCochains₃ S D Λ N q, av q (c + c') - av q c - av q c' ∈ neg ρ Set.univ q
  avSmul : ∀ q, ∀ (x : Λ), ∀ c ∈ compactSupportCochains₃ S D Λ N q, av q (x • c) - x • av q c ∈ neg ρ Set.univ q
  avCpt : ∀ q, ∀ c ∈ compactSupportCochains₃ S D Λ N q, av q c ∈ cpt ρ Set.univ q
  average_translate_sub_mem : ∀ q, ∀ c ∈ compactSupportCochains₃ S D Λ N q, ∀ γ, av q (trans ρ q γ c) - av q c ∈ neg ρ Set.univ q
  avKer : ∀ q, ∀ c ∈ compactSupportCochains₃ S D Λ N q, av q c ∈ neg ρ Set.univ q ↔ c ∈ rel ρ (compactSupportCochains₃ S D Λ N q) ⊔ vu S D Λ N q
  avSur : ∀ q, ∀ f ∈ cpt ρ Set.univ q, ∃ c ∈ compactSupportCochains₃ S D Λ N q, av q c - f ∈ neg ρ Set.univ q
  avDif : ∀ q, ∀ c ∈ compactSupportCochains₃ S D Λ N q, av (q + 1) (dif Λ q c) - dif Λ q (av q c) ∈ neg ρ Set.univ (q + 1)
  avNat : ∀ q, ∀ φ : S → S → Module.End Λ N, IsKer ρ φ → ∀ c ∈ compactSupportCochains₃ S D Λ N q,
    av q (kernelOp φ c) - kernelOp φ (av q c) ∈ neg ρ Set.univ q

variable {n : ℕ} (d : Dat S D ρ n)

include d in
theorem stB (q : ℕ) : Stab ρ (coboundariesModGerms S D Λ N q) := by
  cases q with
  | zero => exact d.stQ 0
  | succ q =>
    intro γ c hc
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_coboundariesModGerms.1 hc
    refine mem_coboundariesModGerms.2 ⟨trans ρ q γ x, d.stC q γ x hx, trans ρ (q + 1) γ g, d.stQ _ γ g hg, ?_⟩
    rw [map_add, trans_dif]

abbrev CochainQuotientRep (q : ℕ) : Rep Λ Γ := qRep ρ _ _ (d.stC q) (d.stQ q)
abbrev CocycleQuotientRep (q : ℕ) : Rep Λ Γ := qRep ρ _ _ (d.stZ q) (d.stQ q)
abbrev CoboundaryQuotientRep (q : ℕ) : Rep Λ Γ := qRep ρ _ _ (stB d q) (d.stQ q)

include d in
theorem cocyclesModGerms_eq_coboundariesModGerms {q : ℕ} (hq : q ≠ n) : compactSupportCocycles S D Λ N q = coboundariesModGerms S D Λ N q :=
  le_antisymm (cocyclesModGerms_le_coboundariesModGerms d.al d.exV (d.fib1 q hq)) (coboundariesModGerms_le_cocyclesModGerms d.al q)

theorem acB (q : ℕ) (hq : n < q) (i : ℕ) (hi : 0 < i) : Subsingleton (groupHomology (CoboundaryQuotientRep d q) i) := by
  have h := d.acZ q hq.le i hi
  have e := cocyclesModGerms_eq_coboundariesModGerms d hq.ne'
  have key : ∀ (P : Submodule Λ (AlexanderSpanierCochain₂ S D N q)) (hP : Stab ρ P), compactSupportCocycles S D Λ N q = P →
      Subsingleton (groupHomology (qRep ρ P _ hP (d.stQ q)) i) := by
    intro P hP hE; subst hE; exact h
  exact key _ _ e

end data
end IntegralDuality.CompactSupportCoinvariants
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactSupportCoinvariants
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat Nice IsSec Small IsBox StarHull)
open IntegralDuality.Top
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
  {ρ : Representation Λ Γ N}

theorem q_ext {q : ℕ} {P Q : Submodule Λ (AlexanderSpanierCochain₂ S D N q)} {hP : Stab ρ P} {hQ : Stab ρ Q}
    {A : Rep Λ Γ} {f g : qRep ρ P Q hP hQ ⟶ A}
    (h : ∀ c hc, f.hom (qq hP hQ c hc) = g.hom (qq hP hQ c hc)) : f = g := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  ext x
  obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective x
  exact h c hc

def sc {A B C : Rep Λ Γ} (f : A ⟶ B) (g : B ⟶ C) (h : ∀ x, g.hom (f.hom x) = 0) : ShortComplex (Rep Λ Γ) :=
  ShortComplex.mk f g (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    ext x; exact h x)

theorem sc_exact {A B C : Rep Λ Γ} {f : A ⟶ B} {g : B ⟶ C} {h : ∀ x, g.hom (f.hom x) = 0}
    (hi : Function.Injective f.hom) (hs : Function.Surjective g.hom) (he : ∀ y, g.hom y = 0 → ∃ x, f.hom x = y) :
    (sc f g h).ShortExact where
  exact := (forget₂ (Rep Λ Γ) (ModuleCat Λ)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 he
  mono_f := (Rep.mono_iff_injective _).2 hi
  epi_g := (Rep.epi_iff_surjective _).2 hs

variable {n : ℕ} (d : Dat S D ρ n)

def iBC (q : ℕ) : CoboundaryQuotientRep d q ⟶ CochainQuotientRep d q :=
  qHom _ _ _ _ LinearMap.id (fun _ h => coboundariesModGerms_le_compactCochains d.al q h) (fun _ _ h => h) (fun _ _ => rfl)
def iZC (q : ℕ) : CocycleQuotientRep d q ⟶ CochainQuotientRep d q :=
  qHom _ _ _ _ LinearMap.id (fun _ h => cocyclesModGerms_le_compactCochains q h) (fun _ _ h => h) (fun _ _ => rfl)
def iBZ (q : ℕ) : CoboundaryQuotientRep d q ⟶ CocycleQuotientRep d q :=
  qHom _ _ _ _ LinearMap.id (fun _ h => coboundariesModGerms_le_cocyclesModGerms d.al q h) (fun _ _ h => h) (fun _ _ => rfl)
def dCB (q : ℕ) : CochainQuotientRep d q ⟶ CoboundaryQuotientRep d (q + 1) :=
  qHom _ _ _ _ (dif Λ q) (fun _ h => differential_mem_coboundariesModGerms h) (fun _ _ h => dif_van h)
    (fun γ c => (trans_dif q γ c).symm)

theorem quotientDifferential_coboundaryInclusion (q : ℕ) (x : (CoboundaryQuotientRep d q).V) : (dCB d q).hom ((iBC d q).hom x) = 0 := by
  obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective x
  exact (quotientRepMk_eq_zero_iff _).2 (mem_cocyclesModGerms.1 (coboundariesModGerms_le_cocyclesModGerms d.al q hc)).2

theorem quotientDifferential_cocycleInclusion (q : ℕ) (x : (CocycleQuotientRep d q).V) : (dCB d q).hom ((iZC d q).hom x) = 0 := by
  obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective x
  exact (quotientRepMk_eq_zero_iff _).2 (mem_cocyclesModGerms.1 hc).2

theorem quotientDifferential_surjective (q : ℕ) : Function.Surjective (dCB d q).hom := by
  intro y
  obtain ⟨b, hb, rfl⟩ := quotientRepMk_surjective y
  obtain ⟨x, hx, g, hg, rfl⟩ := mem_coboundariesModGerms.1 hb
  refine ⟨qq _ _ x hx, (quotientClass_eq_iff_sub_mem _ _).2 ?_⟩
  simpa using Submodule.neg_mem _ hg

abbrev seB (q : ℕ) : ShortComplex (Rep Λ Γ) := sc (iBC d q) (dCB d q) (quotientDifferential_coboundaryInclusion d q)
abbrev seZ (q : ℕ) : ShortComplex (Rep Λ Γ) := sc (iZC d q) (dCB d q) (quotientDifferential_cocycleInclusion d q)

theorem coboundarySequence_shortExact {q : ℕ} (hq : q ≠ n) : (seB d q).ShortExact := by
  refine sc_exact ?_ (quotientDifferential_surjective d q) ?_
  · intro x y h
    obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective x
    obtain ⟨c', hc', rfl⟩ := quotientRepMk_surjective y
    exact (quotientClass_eq_iff_sub_mem _ _).2 ((quotientClass_eq_iff_sub_mem (coboundariesModGerms_le_compactCochains d.al q hc) (coboundariesModGerms_le_compactCochains d.al q hc')).1 h)
  · intro y hy
    obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective y
    have hz : c ∈ compactSupportCocycles S D Λ N q := mem_cocyclesModGerms.2 ⟨hc, (quotientRepMk_eq_zero_iff _).1 hy⟩
    exact ⟨qq _ _ c ((cocyclesModGerms_eq_coboundariesModGerms d hq).le hz), rfl⟩

theorem cocycleSequence_shortExact (q : ℕ) : (seZ d q).ShortExact := by
  refine sc_exact ?_ (quotientDifferential_surjective d q) ?_
  · intro x y h
    obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective x
    obtain ⟨c', hc', rfl⟩ := quotientRepMk_surjective y
    exact (quotientClass_eq_iff_sub_mem _ _).2 ((quotientClass_eq_iff_sub_mem (cocyclesModGerms_le_compactCochains q hc) (cocyclesModGerms_le_compactCochains q hc')).1 h)
  · intro y hy
    obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective y
    exact ⟨qq _ _ c (mem_cocyclesModGerms.2 ⟨hc, (quotientRepMk_eq_zero_iff _).1 hy⟩), rfl⟩

section ker
variable {φ : S → S → Module.End Λ N} (hφ : IsKer ρ φ)
include hφ

theorem kernelOp_mem_cocyclesModGerms (hAl : Alg) {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCocycles S D Λ N q) : kernelOp φ c ∈ compactSupportCocycles S D Λ N q := by
  refine mem_cocyclesModGerms.2 ⟨kernelOp_mem_compactSupport φ hφ.row hφ.col (mem_cocyclesModGerms.1 hc).1, ?_⟩
  rw [← kernelOp_differential φ hφ.row hAl]
  exact kernelOp_mem_vanishing φ hφ.row (mem_cocyclesModGerms.1 hc).2

theorem kernelOp_mem_coboundariesModGerms (hAl : Alg) {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ coboundariesModGerms S D Λ N q) : kernelOp φ c ∈ coboundariesModGerms S D Λ N q := by
  cases q with
  | zero => exact kernelOp_mem_vanishing φ hφ.row hc
  | succ q =>
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_coboundariesModGerms.1 hc
    refine mem_coboundariesModGerms.2 ⟨kernelOp φ x, kernelOp_mem_compactSupport φ hφ.row hφ.col hx, kernelOp φ g, kernelOp_mem_vanishing φ hφ.row hg, ?_⟩
    rw [← kernelOp_differential φ hφ.row hAl, ← kernelOpLinear_apply φ hφ.row, ← kernelOpLinear_apply φ hφ.row, ← kernelOpLinear_apply φ hφ.row, map_add]

omit hφ in
theorem quotientRepMk_congr {q : ℕ} {P Q : Submodule Λ (AlexanderSpanierCochain₂ S D N q)} {hP : Stab ρ P} {hQ : Stab ρ Q}
    {c c' : AlexanderSpanierCochain₂ S D N q} (h : c = c') (hc : c ∈ P) (hc' : c' ∈ P) : qq hP hQ c hc = qq hP hQ c' hc' := by
  subst h; rfl

def kC (q : ℕ) : CochainQuotientRep d q ⟶ CochainQuotientRep d q :=
  qHom _ _ _ _ (kernelOpLinear φ hφ.row q) (fun _ h => kernelOp_mem_compactSupport φ hφ.row hφ.col h) (fun _ _ h => kernelOp_mem_vanishing φ hφ.row h)
    (fun γ c => kernelOp_translate hφ γ c)
def cocycleKernelHom (q : ℕ) : CocycleQuotientRep d q ⟶ CocycleQuotientRep d q :=
  qHom _ _ _ _ (kernelOpLinear φ hφ.row q) (fun _ h => kernelOp_mem_cocyclesModGerms hφ d.al h) (fun _ _ h => kernelOp_mem_vanishing φ hφ.row h)
    (fun γ c => kernelOp_translate hφ γ c)
def kB (q : ℕ) : CoboundaryQuotientRep d q ⟶ CoboundaryQuotientRep d q :=
  qHom _ _ _ _ (kernelOpLinear φ hφ.row q) (fun _ h => kernelOp_mem_coboundariesModGerms hφ d.al h) (fun _ _ h => kernelOp_mem_vanishing φ hφ.row h)
    (fun γ c => kernelOp_translate hφ γ c)

def kernelOnCoboundarySeq (q : ℕ) : seB d q ⟶ seB d q where
  τ₁ := kB d hφ q
  τ₂ := kC d hφ q
  τ₃ := kB d hφ (q + 1)
  comm₁₂ := q_ext (hQ := d.stQ q) fun _ _ => rfl
  comm₂₃ := q_ext (hQ := d.stQ q) fun c hc => (quotientRepMk_congr (hQ := d.stQ (q + 1)) (kernelOp_differential φ hφ.row d.al c) _ _).symm

def kernelOnCocycleSeq (q : ℕ) : seZ d q ⟶ seZ d q where
  τ₁ := cocycleKernelHom d hφ q
  τ₂ := kC d hφ q
  τ₃ := kB d hφ (q + 1)
  comm₁₂ := q_ext (hQ := d.stQ q) fun _ _ => rfl
  comm₂₃ := q_ext (hQ := d.stQ q) fun c hc => (quotientRepMk_congr (hQ := d.stQ (q + 1)) (kernelOp_differential φ hφ.row d.al c) _ _).symm

end ker
end IntegralDuality.CompactSupportCoinvariants
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactSupportCoinvariants
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat Nice IsSec Small IsBox StarHull)
open IntegralDuality.Top
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
  {ρ : Representation Λ Γ N}
variable {n : ℕ} (d : Dat S D ρ n)

theorem fiberIntegral_eq {c : AlexanderSpanierCochain₂ S D N n} (hc : c ∈ cyc (compactSupportCochains₃ S D Λ N) n) (σ : S) :
    fiberIntegral d.I₀ c σ = d.I₀ ⟨cochainFibre c σ, fiber_mem_cocycles hc σ⟩ := dif_pos (fiber_mem_cocycles hc σ)

def e0 (c : AlexanderSpanierCochain₂ S D N n) (hc : c ∈ cyc (compactSupportCochains₃ S D Λ N) n) : S →₀ N :=
  Finsupp.ofSupportFinite (fiberIntegral d.I₀ c) (d.fib4 c hc)

theorem e0_apply {c : AlexanderSpanierCochain₂ S D N n} (hc : c ∈ cyc (compactSupportCochains₃ S D Λ N) n) (σ : S) : e0 d c hc σ = fiberIntegral d.I₀ c σ := rfl

theorem e0_add {c c' : AlexanderSpanierCochain₂ S D N n} (hc : c ∈ cyc (compactSupportCochains₃ S D Λ N) n) (hc' : c' ∈ cyc (compactSupportCochains₃ S D Λ N) n) :
    e0 d (c + c') (Submodule.add_mem _ hc hc') = e0 d c hc + e0 d c' hc' := by
  ext σ
  rw [Finsupp.add_apply, e0_apply, e0_apply, e0_apply, fiberIntegral_eq d (Submodule.add_mem _ hc hc'), fiberIntegral_eq d hc, fiberIntegral_eq d hc', ← map_add]
  rfl

theorem e0_smul (a : Λ) {c : AlexanderSpanierCochain₂ S D N n} (hc : c ∈ cyc (compactSupportCochains₃ S D Λ N) n) :
    e0 d (a • c) (Submodule.smul_mem _ a hc) = a • e0 d c hc := by
  ext σ
  rw [Finsupp.smul_apply, e0_apply, e0_apply, fiberIntegral_eq d (Submodule.smul_mem _ a hc), fiberIntegral_eq d hc, ← map_smul]
  rfl

theorem e0_van {c : AlexanderSpanierCochain₂ S D N n} (hc : c ∈ cyc (compactSupportCochains₃ S D Λ N) n) (hv : c ∈ vu S D Λ N n) : e0 d c hc = 0 := by
  ext σ
  rw [e0_apply, fiberIntegral_eq d hc]
  exact d.isOrientation₂.vanish _ _ (fiber_mem_cellVanishingCochains hv σ)

theorem e0_congr {c c' : AlexanderSpanierCochain₂ S D N n} (h : c = c') (hc : c ∈ cyc (compactSupportCochains₃ S D Λ N) n) (hc' : c' ∈ cyc (compactSupportCochains₃ S D Λ N) n) :
    e0 d c hc = e0 d c' hc' := by subst h; rfl

theorem e0_sub {c c' : AlexanderSpanierCochain₂ S D N n} (hc : c ∈ cyc (compactSupportCochains₃ S D Λ N) n) (hc' : c' ∈ cyc (compactSupportCochains₃ S D Λ N) n)
    (h : c - c' ∈ vu S D Λ N n) : e0 d c hc = e0 d c' hc' := by
  have h1 := e0_add d (Submodule.sub_mem _ hc hc') hc'
  rw [e0_congr d (sub_add_cancel c c') _ hc, e0_van d _ h, zero_add] at h1
  exact h1

theorem finsuppIntegral_eq_zero_of_coboundary {c : AlexanderSpanierCochain₂ S D N n} (hc : c ∈ cyc (compactSupportCochains₃ S D Λ N) n) (hb : c ∈ coboundaryFamily (compactSupportCochains₃ S D Λ N) n) : e0 d c hc = 0 := by
  ext σ
  rw [e0_apply, fiberIntegral_eq d hc]
  refine d.isOrientation₂.eqZeroOfCoboundary _ _ ?_
  cases n with
  | zero =>
    have h0 : c = 0 := hb
    subst h0; exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hb
    exact Submodule.mem_map.2 ⟨cochainFibre x σ, fibre_mem_compactSupport hx σ, rfl⟩

def eps (c : AlexanderSpanierCochain₂ S D N n) (hc : c ∈ compactSupportCocycles S D Λ N n) : S →₀ N :=
  e0 d _ (corr d.al d.exV hc).choose_spec.2.2

theorem eps_eq {c a : AlexanderSpanierCochain₂ S D N n} (hc : c ∈ compactSupportCocycles S D Λ N n) (ha : a ∈ cyc (compactSupportCochains₃ S D Λ N) n) (h : a - c ∈ vu S D Λ N n) :
    eps d c hc = e0 d a ha := by
  obtain ⟨hg, -, hcg⟩ := (corr d.al d.exV hc).choose_spec
  refine e0_sub d hcg ha ?_
  have : c - (corr d.al d.exV hc).choose - a = -((a - c) + (corr d.al d.exV hc).choose) := by abel
  rw [this]
  exact Submodule.neg_mem _ (Submodule.add_mem _ h hg)

theorem mem_cocyclesModGerms_of_cocycle {a : AlexanderSpanierCochain₂ S D N n} (ha : a ∈ cyc (compactSupportCochains₃ S D Λ N) n) : a ∈ compactSupportCocycles S D Λ N n := by
  refine mem_cocyclesModGerms.2 ⟨ha.1, ?_⟩
  have h : dif Λ n a = 0 := ha.2
  rw [h]; exact Submodule.zero_mem _

def epsL : compactSupportCocycles S D Λ N n →ₗ[Λ] (S →₀ N) where
  toFun c := eps d c.1 c.2
  map_add' c c' := by
    obtain ⟨g, hg, -, h⟩ := corr d.al d.exV c.2
    obtain ⟨g', hg', -, h'⟩ := corr d.al d.exV c'.2
    rw [eps_eq d c.2 h (by simpa using Submodule.neg_mem _ hg), eps_eq d c'.2 h' (by simpa using Submodule.neg_mem _ hg'),
      ← e0_add d h h']
    refine eps_eq d _ _ ?_
    have : c.1 - g + (c'.1 - g') - (c + c').1 = -(g + g') := by
      simp only [Submodule.coe_add]; abel
    rw [this]
    exact Submodule.neg_mem _ (Submodule.add_mem _ hg hg')
  map_smul' a c := by
    obtain ⟨g, hg, -, h⟩ := corr d.al d.exV c.2
    rw [RingHom.id_apply, eps_eq d c.2 h (by simpa using Submodule.neg_mem _ hg), ← e0_smul d a h]
    refine eps_eq d _ _ ?_
    have : a • (c.1 - g) - (a • c).1 = -(a • g) := by
      simp only [Submodule.coe_smul, smul_sub]; abel
    rw [this]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ a hg)

def cocycleQuotientIntegral : (CocycleQuotientRep d n).V →ₗ[Λ] (S →₀ N) :=
  Submodule.liftQ _ (epsL d) fun c hc => by
    have h0 : (0 : AlexanderSpanierCochain₂ S D N n) ∈ cyc (compactSupportCochains₃ S D Λ N) n := Submodule.zero_mem _
    have := eps_eq d c.2 h0 (by simpa using Submodule.neg_mem _ hc)
    rw [LinearMap.mem_ker]
    change eps d c.1 c.2 = 0
    rw [this, e0_van d h0 (Submodule.zero_mem _)]

theorem cocycleQuotientIntegral_mk {c : AlexanderSpanierCochain₂ S D N n} (hc : c ∈ compactSupportCocycles S D Λ N n) : cocycleQuotientIntegral d (qq _ _ c hc) = eps d c hc := rfl

omit [TopologicalSpace D] [MulAction Γ D] in
theorem finRho_apply (γ : Γ) (f : S →₀ N) :
    finRho S ρ γ f = Finsupp.mapDomain (γ • ·) (Finsupp.mapRange (ρ γ) (map_zero _) f) := rfl

theorem e0_trans {a : AlexanderSpanierCochain₂ S D N n} (ha : a ∈ cyc (compactSupportCochains₃ S D Λ N) n) (γ : Γ) (ha' : trans ρ n γ a ∈ cyc (compactSupportCochains₃ S D Λ N) n) :
    e0 d _ ha' = finRho S ρ γ (e0 d a ha) := by
  rw [finRho_apply]
  ext σ
  have h1 : Finsupp.mapDomain (γ • ·) (Finsupp.mapRange (ρ γ) (map_zero _) (e0 d a ha)) (γ • γ⁻¹ • σ) =
      Finsupp.mapRange (ρ γ) (map_zero _) (e0 d a ha) (γ⁻¹ • σ) :=
    Finsupp.mapDomain_apply_of_injective (MulAction.injective γ) _ _
  rw [smul_inv_smul] at h1
  rw [h1, Finsupp.mapRange_apply, e0_apply, e0_apply]
  exact fiberIntegral_translate d.nice d.box γ a σ

include d in
theorem stCyc {a : AlexanderSpanierCochain₂ S D N n} (ha : a ∈ cyc (compactSupportCochains₃ S D Λ N) n) (γ : Γ) : trans ρ n γ a ∈ cyc (compactSupportCochains₃ S D Λ N) n := by
  refine ⟨d.stC n γ a ha.1, ?_⟩
  have h : dif Λ n a = 0 := ha.2
  change dif Λ n (trans ρ n γ a) = 0
  rw [← trans_dif, h, map_zero]

theorem cocycleQuotientIntegral_rho (γ : Γ) (x : (CocycleQuotientRep d n).V) :
    cocycleQuotientIntegral d ((CocycleQuotientRep d n).ρ γ x) = finRho S ρ γ (cocycleQuotientIntegral d x) := by
  obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective x
  obtain ⟨g, hg, -, h⟩ := corr d.al d.exV hc
  have h1 : trans ρ n γ (c - g) - trans ρ n γ c ∈ vu S D Λ N n := by
    rw [← map_sub]
    have : c - g - c = -g := by abel
    rw [this]
    exact d.stQ n γ _ (Submodule.neg_mem _ hg)
  rw [rho_quotientRepMk, cocycleQuotientIntegral_mk, cocycleQuotientIntegral_mk, eps_eq d _ (stCyc d h γ) h1, eps_eq d hc h (by simpa using Submodule.neg_mem _ hg)]
  exact e0_trans d h γ _

def cocycleIntegralHom : CocycleQuotientRep d n ⟶ Rep.of (finRho S ρ) :=
  Rep.ofHom
    { toLinearMap := cocycleQuotientIntegral d
      isIntertwining' := fun γ => LinearMap.ext fun x => cocycleQuotientIntegral_rho d γ x }

theorem cocycleIntegralHom_apply (x : (CocycleQuotientRep d n).V) : (cocycleIntegralHom d).hom x = cocycleQuotientIntegral d x := rfl
end IntegralDuality.CompactSupportCoinvariants
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactSupportCoinvariants
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat Nice IsSec Small IsBox StarHull)
open IntegralDuality.Top
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
  {ρ : Representation Λ Γ N}
variable {n : ℕ} (d : Dat S D ρ n)

omit [Group Γ] [MulAction Γ S] [MulAction Γ D] in
theorem exists_coboundary_of_mem_coboundariesModGerms (hAl : Alg) {q : ℕ} {b : AlexanderSpanierCochain₂ S D N q} (hb : b ∈ coboundariesModGerms S D Λ N q) :
    ∃ a ∈ cyc (compactSupportCochains₃ S D Λ N) q, a ∈ coboundaryFamily (compactSupportCochains₃ S D Λ N) q ∧ a - b ∈ vu S D Λ N q := by
  cases q with
  | zero =>
    have hb' : b ∈ vu S D Λ N 0 := hb
    exact ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, by simpa using Submodule.neg_mem _ hb'⟩
  | succ m =>
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_coboundariesModGerms.1 hb
    refine ⟨dif Λ m x, ⟨differential_mem_compactCochains hx, dif_dif' hAl m x⟩, Submodule.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
    have : dif Λ m x - (dif Λ m x + g) = -g := by abel
    rw [this]
    exact Submodule.neg_mem _ hg

omit [Group Γ] [MulAction Γ S] [MulAction Γ D] in
theorem coboundary_add_mem_coboundariesModGerms {q : ℕ} {a g : AlexanderSpanierCochain₂ S D N q} (ha : a ∈ coboundaryFamily (compactSupportCochains₃ S D Λ N) q) (hg : g ∈ vu S D Λ N q) :
    a + g ∈ coboundariesModGerms S D Λ N q := by
  cases q with
  | zero =>
    have h0 : a = 0 := ha
    subst h0
    have hg' : g ∈ coboundariesModGerms S D Λ N 0 := hg
    simpa using hg'
  | succ m =>
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 ha
    exact mem_coboundariesModGerms.2 ⟨x, hx, g, hg, rfl⟩

theorem integral_eq_zero_of_mem_coboundariesModGerms {b : AlexanderSpanierCochain₂ S D N n} (hb : b ∈ coboundariesModGerms S D Λ N n) (hb' : b ∈ compactSupportCocycles S D Λ N n) : eps d b hb' = 0 := by
  obtain ⟨a, hc, hbd, h⟩ := exists_coboundary_of_mem_coboundariesModGerms d.al hb
  rw [eps_eq d hb' hc h, finsuppIntegral_eq_zero_of_coboundary d hc hbd]

theorem cocycleIntegralHom_coboundaryInclusion (x : (CoboundaryQuotientRep d n).V) : (cocycleIntegralHom d).hom ((iBZ d n).hom x) = 0 := by
  obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective x
  rw [cocycleIntegralHom_apply]
  exact integral_eq_zero_of_mem_coboundariesModGerms d hc (coboundariesModGerms_le_cocyclesModGerms d.al n hc)

abbrev seA : ShortComplex (Rep Λ Γ) := sc (iBZ d n) (cocycleIntegralHom d) (cocycleIntegralHom_coboundaryInclusion d)

theorem cocycleQuotientIntegral_surjective (f : S →₀ N) : ∃ x, cocycleQuotientIntegral d x = f := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨x, rfl⟩ := hf
    obtain ⟨y, rfl⟩ := hg
    exact ⟨x + y, map_add _ _ _⟩
  | single σ a =>
    obtain ⟨c, hc, h1, h0⟩ := d.fib3 σ a
    have hz := mem_cocyclesModGerms_of_cocycle hc
    have e : eps d c hz = Finsupp.single σ a := by
      rw [eps_eq d hz hc (by simp)]
      ext τ
      rw [e0_apply]
      by_cases h : τ = σ
      · subst h; simp [h1]
      · have hf : (⟨cochainFibre c τ, fiber_mem_cocycles hc τ⟩ : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n) = 0 :=
          Subtype.ext (by funext u; exact h0 τ h)
        rw [fiberIntegral_eq d hc, hf, map_zero, Finsupp.single_apply, if_neg (Ne.symm h)]
    exact ⟨qq _ _ c hz, by rw [cocycleQuotientIntegral_mk, e]⟩

theorem seA_shortExact : (seA d).ShortExact := by
  refine sc_exact ?_ ?_ ?_
  · intro x y h
    obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective x
    obtain ⟨c', hc', rfl⟩ := quotientRepMk_surjective y
    exact (quotientClass_eq_iff_sub_mem _ _).2 ((quotientClass_eq_iff_sub_mem (coboundariesModGerms_le_cocyclesModGerms d.al n hc) (coboundariesModGerms_le_cocyclesModGerms d.al n hc')).1 h)
  · intro y
    obtain ⟨x, hx⟩ := cocycleQuotientIntegral_surjective d y
    exact ⟨x, hx⟩
  · intro y hy
    obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective y
    obtain ⟨g, hg, -, h⟩ := corr d.al d.exV hc
    have h0 : e0 d _ h = 0 := by
      rw [← eps_eq d hc h (by simpa using Submodule.neg_mem _ hg), ← cocycleQuotientIntegral_mk, ← cocycleIntegralHom_apply, hy]
    have hb : c - g ∈ coboundaryFamily (compactSupportCochains₃ S D Λ N) n := d.fib2 _ h fun σ => by
      rw [← e0_apply d h, h0]; rfl
    have hc' : c ∈ coboundariesModGerms S D Λ N n := by simpa using coboundary_add_mem_coboundariesModGerms hb hg
    exact ⟨qq _ _ c hc', rfl⟩

section ker
variable {φ : S → S → Module.End Λ N} (hφ : IsKer ρ φ)
include hφ

theorem kop_mem_cocycles (hAl : Alg) {a : AlexanderSpanierCochain₂ S D N n} (ha : a ∈ cyc (compactSupportCochains₃ S D Λ N) n) : kernelOp φ a ∈ cyc (compactSupportCochains₃ S D Λ N) n := by
  refine ⟨kernelOp_mem_compactSupport φ hφ.row hφ.col ha.1, ?_⟩
  have h : dif Λ n a = 0 := ha.2
  change dif Λ n (kernelOp φ a) = 0
  rw [← kernelOp_differential φ hφ.row hAl, h, ← kernelOpLinear_apply φ hφ.row, map_zero]

theorem fibI_kop_eq_sum {a : AlexanderSpanierCochain₂ S D N n} (ha : a ∈ cyc (compactSupportCochains₃ S D Λ N) n) (σ : S) :
    fiberIntegral d.I₀ (kernelOp φ a) σ = (e0 d a ha).sum fun τ b => φ σ τ b := by
  classical
  set R := (hφ.row σ).toFinset
  have hsup : ∀ f : S → N, (Function.support fun τ => φ σ τ (f τ)) ⊆ (R : Set S) := by
    intro f τ h; simp only [R, Set.Finite.coe_toFinset, Set.mem_setOf_eq]; intro h0; exact h (by simp [h0])
  have e1 : (⟨cochainFibre (kernelOp φ a) σ, fiber_mem_cocycles (kop_mem_cocycles hφ d.al ha) σ⟩ : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n) =
      ∑ τ ∈ R, (⟨uc (φ σ τ) (cochainFibre a τ), uc_mem_cyc _ (fiber_mem_cocycles ha τ)⟩ : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n) := by
    apply Subtype.ext; funext u x
    rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, Finset.sum_apply]
    exact kernelOp_eq_sum_row φ hφ.row a σ x
  rw [fiberIntegral_eq d (kop_mem_cocycles hφ d.al ha), e1, map_sum]
  have e2 : ∀ τ, d.I₀ ⟨uc (φ σ τ) (cochainFibre a τ), uc_mem_cyc _ (fiber_mem_cocycles ha τ)⟩ = φ σ τ (e0 d a ha τ) := fun τ => by
    rw [e0_apply, fiberIntegral_eq d ha]; exact d.box.1 _ _ _ _ _ fun _ _ => rfl
  simp only [e2]
  rw [← finsum_eq_sum_of_support_subset _ (hsup (e0 d a ha)), Finsupp.sum,
    finsum_eq_sum_of_support_subset (s := (e0 d a ha).support) _ (fun τ h => ?_)]
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0; exact h (by simp [h0])

omit hφ in
theorem F_apply {F : Rep.of (finRho S ρ) ⟶ Rep.of (finRho S ρ)} (hF : IsFinsuppKernelMap φ F) (f : S →₀ N) (σ : S) :
    (F.hom f : S →₀ N) σ = f.sum fun τ b => φ σ τ b := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.sum_add_index' (by simp) (by intros; simp [map_add])]
  | single τ a =>
    rw [hF, Finsupp.sum_single_index (by simp)]

theorem eps_nat {F : Rep.of (finRho S ρ) ⟶ Rep.of (finRho S ρ)} (hF : IsFinsuppKernelMap φ F) (x : (CocycleQuotientRep d n).V) :
    (cocycleIntegralHom d).hom ((cocycleKernelHom d hφ n).hom x) = F.hom ((cocycleIntegralHom d).hom x) := by
  obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective x
  obtain ⟨g, hg, -, h⟩ := corr d.al d.exV hc
  have e1 : (cocycleIntegralHom d).hom (qq _ _ c hc) = e0 d _ h := by
    rw [cocycleIntegralHom_apply, cocycleQuotientIntegral_mk, eps_eq d hc h (by simpa using Submodule.neg_mem _ hg)]
  ext σ
  rw [e1, F_apply hF, ← fibI_kop_eq_sum d hφ h, cocycleIntegralHom_apply]
  have e2 : (cocycleKernelHom d hφ n).hom (qq _ _ c hc) = qq _ _ (kernelOp φ c) (kernelOp_mem_cocyclesModGerms hφ d.al hc) := rfl
  rw [e2, cocycleQuotientIntegral_mk, eps_eq d _ (kop_mem_cocycles hφ d.al h), e0_apply]
  rw [← kernelOpLinear_apply φ hφ.row, ← kernelOpLinear_apply φ hφ.row, ← map_sub]
  refine kernelOp_mem_vanishing φ hφ.row ?_
  simpa using Submodule.neg_mem _ hg

def kernelOnAugmentationSeq {F : Rep.of (finRho S ρ) ⟶ Rep.of (finRho S ρ)}
    (hF : IsFinsuppKernelMap φ F) : seA d ⟶ seA d where
  τ₁ := kB d hφ n
  τ₂ := cocycleKernelHom d hφ n
  τ₃ := F
  comm₁₂ := q_ext (hQ := d.stQ n) fun _ _ => rfl
  comm₂₃ := q_ext (hQ := d.stQ n) fun c hc => eps_nat d hφ hF (qq _ _ c hc)

end ker
end IntegralDuality.CompactSupportCoinvariants
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactSupportCoinvariants
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat Nice IsSec Small IsBox StarHull)
open IntegralDuality.Top

theorem exists_linearEquiv_of_bijective_correspondence {Λ M N : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]
    (R : Submodule Λ (M × N)) (h1 : ∀ m, ∃ x, (m, x) ∈ R) (h2 : ∀ x, ∃ m, (m, x) ∈ R)
    (h3 : ∀ x, ((0 : M), x) ∈ R → x = 0) (h4 : ∀ m, (m, (0 : N)) ∈ R → m = 0) :
    ∃ e : M ≃ₗ[Λ] N, ∀ m x, (m, x) ∈ R → e m = x := by
  choose f hf using h1
  have uniq : ∀ m x x', (m, x) ∈ R → (m, x') ∈ R → x = x' := fun m x x' h h' => by
    have := h3 (x - x') (by simpa using R.sub_mem h h')
    exact sub_eq_zero.1 this
  let L : M →ₗ[Λ] N :=
    { toFun := f
      map_add' := fun a b => uniq (a + b) _ _ (hf _) (by simpa using R.add_mem (hf a) (hf b))
      map_smul' := fun t a => uniq (t • a) _ _ (hf _) (by simpa using R.smul_mem t (hf a)) }
  have hb : Function.Bijective L := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      refine h4 a ?_
      have := hf a
      rwa [show f a = 0 from ha] at this
    · intro x
      obtain ⟨m, hm⟩ := h2 x
      exact ⟨m, uniq m _ _ (hf m) hm⟩
  exact ⟨LinearEquiv.ofBijective L hb, fun m x h => uniq m _ _ (hf m) h⟩

variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
  {ρ : Representation Λ Γ N}

theorem invt_dif {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ invt ρ q) : dif Λ q f ∈ invt ρ (q + 1) := by
  intro γ σ x
  simp only [dif, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hf γ σ]

theorem neg_dif {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ neg ρ (Set.univ : Set (S × D)) q) :
    dif Λ q f ∈ neg ρ (Set.univ : Set (S × D)) (q + 1) :=
  ⟨invt_dif hf.1, dif_van hf.2⟩

theorem neg_le_cpt (q : ℕ) : neg ρ (Set.univ : Set (S × D)) q ≤ cpt ρ (Set.univ : Set (S × D)) q := fun f hf =>
  mem_cpt.2 ⟨∅, ArithmeticGroupCohomology.DiagonalVanishingSplitting.compactSupportSet_empty₂, Set.empty_subset _, neg_anti (Set.subset_univ _) q hf⟩

theorem cpt_dif {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ cpt ρ (Set.univ : Set (S × D)) q) :
    dif Λ q f ∈ cpt ρ (Set.univ : Set (S × D)) (q + 1) := by
  obtain ⟨C, hC, hO, hf⟩ := mem_cpt.1 hf
  exact mem_cpt.2 ⟨C, hC, hO, invt_dif hf.1, dif_van hf.2⟩

variable {n : ℕ} (d : Dat S D ρ n)

abbrev ng (ρ : Representation Λ Γ N) (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D N q) := neg ρ (Set.univ : Set (S × D)) q

theorem average_sub_sub_mem_ng {q : ℕ} {c c' : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) (hc' : c' ∈ compactSupportCochains₃ S D Λ N q) :
    d.av q (c - c') - (d.av q c - d.av q c') ∈ ng (S := S) (D := D) ρ q := by
  have hm : (-1 : Λ) • c' ∈ compactSupportCochains₃ S D Λ N q := Submodule.smul_mem _ _ hc'
  have h1 := d.avAdd q c hc _ hm
  have h2 := d.avSmul q (-1) c' hc'
  have e : c - c' = c + (-1 : Λ) • c' := by simp [sub_eq_add_neg]
  rw [e]
  have := Submodule.add_mem _ h1 h2
  convert this using 1
  simp only [neg_smul, one_smul]; abel

theorem average_zero_mem_ng (q : ℕ) : d.av q 0 ∈ ng (S := S) (D := D) ρ q :=
  (d.avKer q 0 (Submodule.zero_mem _)).2 (Submodule.zero_mem _)

theorem average_mem_ng_of_mem_rel_sup {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) (h : c ∈ rel ρ (compactSupportCochains₃ S D Λ N q) ⊔ vu S D Λ N q) :
    d.av q c ∈ ng (S := S) (D := D) ρ q :=
  (d.avKer q c hc).2 h

theorem sub_mem_rel_of_average_sub_mem {q : ℕ} {c c' : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) (hc' : c' ∈ compactSupportCochains₃ S D Λ N q)
    (h : d.av q c - d.av q c' ∈ ng (S := S) (D := D) ρ q) :
    c - c' ∈ rel ρ (compactSupportCochains₃ S D Λ N q) ⊔ vu S D Λ N q := by
  refine (d.avKer q _ (Submodule.sub_mem _ hc hc')).1 ?_
  simpa using Submodule.add_mem _ (average_sub_sub_mem_ng d hc hc') h

def cB {q : ℕ} (c : AlexanderSpanierCochain₂ S D N q) (hc : c ∈ compactSupportCochains₃ S D Λ N q) : (CoboundaryQuotientRep d (q + 1)).ρ.Coinvariants :=
  Representation.Coinvariants.mk _ (qq _ _ (dif Λ q c) (differential_mem_coboundariesModGerms hc))

theorem dif_rel {q : ℕ} {y : AlexanderSpanierCochain₂ S D N q} (hy : y ∈ rel ρ (compactSupportCochains₃ S D Λ N q)) :
    dif Λ q y ∈ rel ρ (coboundariesModGerms S D Λ N (q + 1)) := by
  have hle : rel ρ (compactSupportCochains₃ S D Λ N q) ≤ (rel ρ (coboundariesModGerms S D Λ N (q + 1))).comap (dif Λ q) := by
    rw [rel, Submodule.span_le]
    rintro f ⟨γ, c', hc', rfl⟩
    exact Submodule.subset_span ⟨γ, dif Λ q c', differential_mem_coboundariesModGerms hc', by rw [map_sub, trans_dif]⟩
  exact hle hy

theorem cB_eq_zero_of_mem_rel_sup {q : ℕ} {x : AlexanderSpanierCochain₂ S D N q} (hx : x ∈ compactSupportCochains₃ S D Λ N q)
    (h : x ∈ rel ρ (compactSupportCochains₃ S D Λ N q) ⊔ vu S D Λ N q) : cB d x hx = 0 := by
  refine coinvariants_mk_eq_zero_of_mem _ ?_
  obtain ⟨y, hy, g, hg, rfl⟩ := Submodule.mem_sup.1 h
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (dif_rel hy)) (Submodule.mem_sup_right (dif_van hg))

theorem cB_eq_of_sub_mem_rel_sup {q : ℕ} {c c' : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) (hc' : c' ∈ compactSupportCochains₃ S D Λ N q)
    (h : c - c' ∈ rel ρ (compactSupportCochains₃ S D Λ N q) ⊔ vu S D Λ N q) : cB d c hc = cB d c' hc' := by
  have h0 := cB_eq_zero_of_mem_rel_sup d (Submodule.sub_mem _ hc hc') h
  refine sub_eq_zero.1 ?_
  rw [← h0, cB, cB, cB, ← map_sub]
  exact congrArg _ (quotientRepMk_congr (map_sub _ _ _).symm _ _)

include d in
theorem exists_rel_cochain_of_rel_coboundary {q : ℕ} {y : AlexanderSpanierCochain₂ S D N (q + 1)} (hy : y ∈ rel ρ (coboundariesModGerms S D Λ N (q + 1))) :
    ∃ w ∈ rel ρ (compactSupportCochains₃ S D Λ N q), y - dif Λ q w ∈ vu S D Λ N (q + 1) := by
  induction hy using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨γ, b, hb, rfl⟩ := hf
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_coboundariesModGerms.1 hb
    refine ⟨trans ρ q γ x - x, Submodule.subset_span ⟨γ, x, hx, rfl⟩, ?_⟩
    have : trans ρ (q + 1) γ (dif Λ q x + g) - (dif Λ q x + g) - dif Λ q (trans ρ q γ x - x) =
        trans ρ (q + 1) γ g - g := by
      rw [map_add, map_sub, trans_dif]; abel
    rw [this]
    exact Submodule.sub_mem _ (d.stQ _ γ g hg) hg
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨w, hw, h⟩ := iha
    obtain ⟨w', hw', h'⟩ := ihb
    refine ⟨w + w', Submodule.add_mem _ hw hw', ?_⟩
    have : a + b - dif Λ q (w + w') = (a - dif Λ q w) + (b - dif Λ q w') := by rw [map_add]; abel
    rw [this]
    exact Submodule.add_mem _ h h'
  | smul t a _ iha =>
    obtain ⟨w, hw, h⟩ := iha
    refine ⟨t • w, Submodule.smul_mem _ t hw, ?_⟩
    have : t • a - dif Λ q (t • w) = t • (a - dif Λ q w) := by rw [map_smul, smul_sub]
    rw [this]
    exact Submodule.smul_mem _ t h

theorem mem_coboundaries_of_average_sub_mem {q : ℕ} {b z : AlexanderSpanierCochain₂ S D N q} (hb : b ∈ coboundariesModGerms S D Λ N q)
    (hz : z ∈ cyc (cpt ρ (Set.univ : Set (S × D))) q)
    (h : d.av q b - z ∈ ng (S := S) (D := D) ρ q) :
    z ∈ coboundaryFamily (cpt ρ (Set.univ : Set (S × D))) q := by
  cases q with
  | zero =>
    have hb' : b ∈ vu S D Λ N 0 := hb
    have h1 := average_mem_ng_of_mem_rel_sup d (vanishing_le_compactCochains 0 hb') (Submodule.mem_sup_right hb')
    have h2 : z ∈ ng (S := S) (D := D) ρ 0 := by
      simpa using Submodule.sub_mem _ h1 h
    have h3 : z ∈ cyc (neg ρ (Set.univ : Set (S × D))) 0 := ⟨h2, hz.2⟩
    exact d.exN 0 h3
  | succ m =>
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_coboundariesModGerms.1 hb
    have hdx := differential_mem_compactCochains hx
    have hg' := vanishing_le_compactCochains _ hg
    have h1 := d.avAdd _ _ hdx _ hg'
    have h2 := average_mem_ng_of_mem_rel_sup d hg' (Submodule.mem_sup_right hg)
    have h3 := d.avDif m x hx
    have h4 : dif Λ m (d.av m x) - z ∈ ng (S := S) (D := D) ρ (m + 1) := by
      have := Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h h1) h2) h3
      convert this using 1
      abel
    have h5 : dif Λ m (d.av m x) - z ∈ cyc (neg ρ (Set.univ : Set (S × D))) (m + 1) := by
      refine ⟨h4, ?_⟩
      have hz0 : dif Λ (m + 1) z = 0 := hz.2
      change dif Λ (m + 1) (dif Λ m (d.av m x) - z) = 0
      rw [map_sub, dif_dif' d.al, hz0, sub_zero]
    obtain ⟨g', hg'', e⟩ := Submodule.mem_map.1 (d.exN _ h5)
    refine Submodule.mem_map.2 ⟨d.av m x - g', Submodule.sub_mem _ (d.avCpt m x hx) (neg_le_cpt m hg''), ?_⟩
    rw [map_sub, e]; abel

end IntegralDuality.CompactSupportCoinvariants
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactSupportCoinvariants
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat Nice IsSec Small IsBox StarHull)
open IntegralDuality.Top
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
  {ρ : Representation Λ Γ N}
variable {n : ℕ} (d : Dat S D ρ n)

abbrev hmk {q : ℕ} (z : AlexanderSpanierCochain₂ S D N q) (hz : z ∈ cyc (cpt ρ (Set.univ : Set (S × D))) q) :
    FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) q :=
  Submodule.mkQ ((coboundaryFamily (cpt ρ (Set.univ : Set (S × D))) q).comap (cyc (cpt ρ (Set.univ : Set (S × D))) q).subtype) ⟨z, hz⟩

theorem familyCohomology_mk_surjective {q : ℕ} (m : FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) q) : ∃ z hz, hmk z hz = m := by
  induction m using Submodule.Quotient.induction_on with
  | _ c => exact ⟨c.1, c.2, rfl⟩

theorem familyCohomology_mk_eq_zero_iff {q : ℕ} {z : AlexanderSpanierCochain₂ S D N q} (hz : z ∈ cyc (cpt ρ (Set.univ : Set (S × D))) q) :
    hmk z hz = 0 ↔ z ∈ coboundaryFamily (cpt ρ (Set.univ : Set (S × D))) q :=
  Submodule.Quotient.mk_eq_zero _

def CoboundaryCoinvariantsKernel (q : ℕ) : Submodule Λ (CoboundaryQuotientRep d q).ρ.Coinvariants :=
  LinearMap.ker (Representation.Coinvariants.map (CoboundaryQuotientRep d q).ρ (CochainQuotientRep d q).ρ (iBC d q).hom)

theorem cochainClass_add {q : ℕ} {c c' : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) (hc' : c' ∈ compactSupportCochains₃ S D Λ N q) :
    cB d (c + c') (Submodule.add_mem _ hc hc') = cB d c hc + cB d c' hc' := by
  rw [cB, cB, cB, ← map_add]
  exact congrArg _ (quotientRepMk_congr (map_add _ _ _) _ _)

theorem cochainClass_smul (t : Λ) {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) :
    cB d (t • c) (Submodule.smul_mem _ t hc) = t • cB d c hc := by
  rw [cB, cB, ← map_smul]
  exact congrArg _ (quotientRepMk_congr (map_smul _ _ _) _ _)

theorem cB_mem_coboundaryCoinvariantsKernel_iff {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) :
    cB d c hc ∈ CoboundaryCoinvariantsKernel d (q + 1) ↔ dif Λ q (d.av q c) ∈ ng (S := S) (D := D) ρ (q + 1) := by
  have h0 : cB d c hc ∈ CoboundaryCoinvariantsKernel d (q + 1) ↔ dif Λ q c ∈ rel ρ (compactSupportCochains₃ S D Λ N (q + 1)) ⊔ vu S D Λ N (q + 1) :=
    coinvariants_mk_eq_zero_iff (differential_mem_compactCochains hc)
  rw [h0, ← d.avKer _ _ (differential_mem_compactCochains hc)]
  have h1 := d.avDif q c hc
  constructor
  · intro h
    simpa using Submodule.sub_mem _ h h1
  · intro h
    simpa using Submodule.add_mem _ h1 h

include d in
theorem correct {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q)
    (h : dif Λ q (d.av q c) ∈ ng (S := S) (D := D) ρ (q + 1)) :
    ∃ z, ∃ _ : z ∈ cyc (cpt ρ (Set.univ : Set (S × D))) q,
      d.av q c - z ∈ ng (S := S) (D := D) ρ q := by
  have h5 : dif Λ q (d.av q c) ∈ cyc (neg ρ (Set.univ : Set (S × D))) (q + 1) := ⟨h, dif_dif' d.al q _⟩
  obtain ⟨g, hg, e⟩ := Submodule.mem_map.1 (d.exN _ h5)
  refine ⟨d.av q c - g, ⟨Submodule.sub_mem _ (d.avCpt q c hc) (neg_le_cpt q hg), ?_⟩, by simpa using hg⟩
  change dif Λ q (d.av q c - g) = 0
  rw [map_sub, e, sub_self]

theorem aux_of_average_sub_mem {q : ℕ} {c z : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q)
    (h : d.av q c - z ∈ ng (S := S) (D := D) ρ q)
    (hb : z ∈ coboundaryFamily (cpt ρ (Set.univ : Set (S × D))) q) :
    ∃ x ∈ coboundariesModGerms S D Λ N q, c - x ∈ rel ρ (compactSupportCochains₃ S D Λ N q) ⊔ vu S D Λ N q := by
  cases q with
  | zero =>
    have h0 : z = 0 := hb
    subst h0
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [sub_zero]
    exact (d.avKer 0 c hc).1 (by simpa using h)
  | succ m =>
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hb
    obtain ⟨x, hx, hxw⟩ := d.avSur m w hw
    refine ⟨dif Λ m x, differential_mem_coboundariesModGerms hx, sub_mem_rel_of_average_sub_mem d hc (differential_mem_compactCochains hx) ?_⟩
    have h1 := d.avDif m x hx
    have h2 := neg_dif hxw
    rw [map_sub] at h2
    convert Submodule.sub_mem _ (Submodule.sub_mem _ h h2) h1 using 1
    abel

def CompactCohomologyCorrespondence (p : ℕ) : Submodule Λ (FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p × CoboundaryCoinvariantsKernel d (p + 1)) where
  carrier := {y | ∃ c, ∃ hc : c ∈ compactSupportCochains₃ S D Λ N p, ∃ z, ∃ hz : z ∈ cyc (cpt ρ (Set.univ : Set (S × D))) p,
    d.av p c - z ∈ ng (S := S) (D := D) ρ p ∧ y.1 = hmk z hz ∧ y.2.1 = cB d c hc}
  add_mem' := by
    rintro a b ⟨c, hc, z, hz, h, h1, h2⟩ ⟨c', hc', z', hz', h', h1', h2'⟩
    refine ⟨c + c', Submodule.add_mem _ hc hc', z + z', Submodule.add_mem _ hz hz', ?_, ?_, ?_⟩
    · convert Submodule.add_mem _ (Submodule.add_mem _ (d.avAdd p c hc c' hc') h) h' using 1
      abel
    · rw [Prod.fst_add, h1, h1']; exact (map_add _ _ _).symm
    · rw [Prod.snd_add, Submodule.coe_add, h2, h2', cochainClass_add]
  zero_mem' := ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simpa using average_zero_mem_ng d p, rfl, by
    refine (?_ : (0 : (CoboundaryQuotientRep d (p + 1)).ρ.Coinvariants) = _)
    rw [cB]
    have : qq (stB d (p + 1)) (d.stQ (p + 1)) (dif Λ p 0) (differential_mem_coboundariesModGerms (Submodule.zero_mem _)) = 0 :=
      (quotientRepMk_eq_zero_iff _).2 (by rw [map_zero]; exact Submodule.zero_mem _)
    rw [this, map_zero]⟩
  smul_mem' := by
    rintro t a ⟨c, hc, z, hz, h, h1, h2⟩
    refine ⟨t • c, Submodule.smul_mem _ t hc, t • z, Submodule.smul_mem _ t hz, ?_, ?_, ?_⟩
    · convert Submodule.add_mem _ (d.avSmul p t c hc) (Submodule.smul_mem _ t h) using 1
      rw [smul_sub]; abel
    · rw [Prod.smul_fst, h1]; exact (map_smul _ _ _).symm
    · rw [Prod.smul_snd, Submodule.coe_smul, h2, cochainClass_smul]

theorem T1 {p : ℕ} (hp : p ≠ n) : ∃ e : FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p ≃ₗ[Λ] CoboundaryCoinvariantsKernel d (p + 1),
    ∀ c (hc : c ∈ compactSupportCochains₃ S D Λ N p) z (hz : z ∈ cyc (cpt ρ (Set.univ : Set (S × D))) p),
      d.av p c - z ∈ ng (S := S) (D := D) ρ p → (e (hmk z hz)).1 = cB d c hc := by
  have mem : ∀ c (hc : c ∈ compactSupportCochains₃ S D Λ N p) z (hz : z ∈ cyc (cpt ρ (Set.univ : Set (S × D))) p),
      d.av p c - z ∈ ng (S := S) (D := D) ρ p → cB d c hc ∈ CoboundaryCoinvariantsKernel d (p + 1) := by
    intro c hc z hz h
    refine (cB_mem_coboundaryCoinvariantsKernel_iff d hc).2 ?_
    have h0 : dif Λ p z = 0 := hz.2
    simpa [h0] using neg_dif h
  have h1 : ∀ m, ∃ x, (m, x) ∈ CompactCohomologyCorrespondence d p := by
    intro m
    obtain ⟨z, hz, rfl⟩ := familyCohomology_mk_surjective m
    obtain ⟨c, hc, h⟩ := d.avSur p z hz.1
    exact ⟨⟨cB d c hc, mem c hc z hz h⟩, c, hc, z, hz, h, rfl, rfl⟩
  have h2 : ∀ x, ∃ m, (m, x) ∈ CompactCohomologyCorrespondence d p := by
    rintro ⟨k, hk⟩
    obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective _ k
    obtain ⟨b, hb, rfl⟩ := quotientRepMk_surjective x
    obtain ⟨c, hc, g, hg, rfl⟩ := mem_coboundariesModGerms.1 hb
    have e1 : Representation.Coinvariants.mk (CoboundaryQuotientRep d (p + 1)).ρ (qq _ _ _ hb) = cB d c hc :=
      congrArg _ ((quotientClass_eq_iff_sub_mem _ _).2 (by simpa using hg))
    have hk' : cB d c hc ∈ CoboundaryCoinvariantsKernel d (p + 1) := e1 ▸ hk
    obtain ⟨z, hz, h⟩ := correct d hc ((cB_mem_coboundaryCoinvariantsKernel_iff d hc).1 hk')
    exact ⟨hmk z hz, c, hc, z, hz, h, rfl, e1⟩
  have h3 : ∀ x, ((0 : FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p), x) ∈ CompactCohomologyCorrespondence d p → x = 0 := by
    rintro ⟨k, hk⟩ ⟨c, hc, z, hz, h, h1, h2⟩
    apply Subtype.ext
    obtain ⟨x, hx, hcx⟩ := aux_of_average_sub_mem d hc h ((familyCohomology_mk_eq_zero_iff hz).1 h1.symm)
    change k = 0
    rw [show k = cB d c hc from h2, cB_eq_of_sub_mem_rel_sup d hc (coboundariesModGerms_le_compactCochains d.al p hx) hcx, cB]
    have : qq (stB d (p + 1)) (d.stQ (p + 1)) (dif Λ p x) (differential_mem_coboundariesModGerms (coboundariesModGerms_le_compactCochains d.al p hx)) = 0 :=
      (quotientRepMk_eq_zero_iff _).2 (mem_cocyclesModGerms.1 (coboundariesModGerms_le_cocyclesModGerms d.al p hx)).2
    rw [this, map_zero]
  have h4 : ∀ m, (m, (0 : CoboundaryCoinvariantsKernel d (p + 1))) ∈ CompactCohomologyCorrespondence d p → m = 0 := by
    rintro m ⟨c, hc, z, hz, h, h1, h2⟩
    have h0 : cB d c hc = 0 := h2.symm
    obtain ⟨y, hy, g, hg, e⟩ := Submodule.mem_sup.1 ((coinvariants_mk_eq_zero_iff (differential_mem_coboundariesModGerms hc)).1 h0)
    obtain ⟨w, hw, hyw⟩ := exists_rel_cochain_of_rel_coboundary d hy
    have hwc : w ∈ compactSupportCochains₃ S D Λ N p := rel_le (d.stC p) hw
    have hz' : c - w ∈ compactSupportCocycles S D Λ N p := by
      refine mem_cocyclesModGerms.2 ⟨Submodule.sub_mem _ hc hwc, ?_⟩
      rw [map_sub, ← e]
      have : y + g - dif Λ p w = (y - dif Λ p w) + g := by abel
      rw [this]
      exact Submodule.add_mem _ hyw hg
    have hb := (cocyclesModGerms_eq_coboundariesModGerms d hp).le hz'
    have h3 := average_sub_sub_mem_ng d hc hwc
    have h4 := average_mem_ng_of_mem_rel_sup d hwc (Submodule.mem_sup_left hw)
    have h5 : d.av p (c - w) - z ∈ ng (S := S) (D := D) ρ p := by
      convert Submodule.sub_mem _ (Submodule.add_mem _ h3 h) h4 using 1
      abel
    have h1' : m = hmk z hz := h1
    rw [h1']
    exact (familyCohomology_mk_eq_zero_iff hz).2 (mem_coboundaries_of_average_sub_mem d hb hz h5)
  obtain ⟨e, he⟩ := exists_linearEquiv_of_bijective_correspondence (CompactCohomologyCorrespondence d p) h1 h2 h3 h4
  exact ⟨e, fun c hc z hz h => congrArg Subtype.val
    (he _ ⟨cB d c hc, mem c hc z hz h⟩ ⟨c, hc, z, hz, h, rfl, rfl⟩)⟩

end IntegralDuality.CompactSupportCoinvariants
end
end
section
open Topology Filter CategoryTheory groupHomology
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactSupportCoinvariants
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat Nice IsSec Small IsBox StarHull)
open IntegralDuality.Top
open ArithmeticGroupCohomology.CochainClassMaps (h0e h0e_naturality h0e_symm_naturality delta_one_zero_injective exists_delta_one_zero_eq map_delta_one_zero delta_bijective_of_subsingleton subsingleton_groupHomology_succ_of_shortExact h0_exact h0_inj d_nat)

section abs
variable {Λ Γ : Type} [CommRing Λ] [Group Γ] {X : ShortComplex (Rep.{0} Λ Γ)} (hX : X.ShortExact)
include hX

theorem coinvariants_map_injective (h : Subsingleton (groupHomology X.X₃ 1)) :
    Function.Injective (Representation.Coinvariants.map X.X₁.ρ X.X₂.ρ X.f.hom) := by
  intro a b hab
  apply (h0e X.X₁).symm.injective
  apply h0_inj hX h
  rw [h0e_symm_naturality, h0e_symm_naturality, hab]

theorem coinvariants_exact (y : X.X₂.ρ.Coinvariants) (hy : Representation.Coinvariants.map X.X₂.ρ X.X₃.ρ X.g.hom y = 0) :
    ∃ x, Representation.Coinvariants.map X.X₁.ρ X.X₂.ρ X.f.hom x = y := by
  have hy' : (map (MonoidHom.id Γ) X.g 0).hom ((h0e X.X₂).symm y) = 0 := by
    rw [h0e_symm_naturality, hy, map_zero]
  obtain ⟨x, hx⟩ := h0_exact hX _ hy'
  refine ⟨h0e X.X₁ x, ?_⟩
  rw [← h0e_naturality, hx, LinearEquiv.apply_symm_apply]

end abs

variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
  {ρ : Representation Λ Γ N}
variable {n : ℕ} (d : Dat S D ρ n)

theorem rel_mono {q : ℕ} {P P' : Submodule Λ (AlexanderSpanierCochain₂ S D N q)} (h : P ≤ P') :
    rel ρ P ≤ rel ρ P' :=
  Submodule.span_mono fun _ ⟨γ, c, hc, e⟩ => ⟨γ, c, h hc, e⟩

def cA (c : AlexanderSpanierCochain₂ S D N n) (hc : c ∈ compactSupportCocycles S D Λ N n) : (Rep.of (finRho S ρ)).ρ.Coinvariants :=
  Representation.Coinvariants.mk _ ((cocycleIntegralHom d).hom (qq _ _ c hc))

theorem auxiliaryMap_add {c c' : AlexanderSpanierCochain₂ S D N n} (hc : c ∈ compactSupportCocycles S D Λ N n) (hc' : c' ∈ compactSupportCocycles S D Λ N n) :
    cA d (c + c') (Submodule.add_mem _ hc hc') = cA d c hc + cA d c' hc' := by
  rw [cA, cA, cA, ← map_add, ← map_add]; rfl

theorem cocycleClass_smul (t : Λ) {c : AlexanderSpanierCochain₂ S D N n} (hc : c ∈ compactSupportCocycles S D Λ N n) :
    cA d (t • c) (Submodule.smul_mem _ t hc) = t • cA d c hc := by
  rw [cA, cA, ← map_smul, ← map_smul]; rfl

theorem cA_coinvariants_map (c : AlexanderSpanierCochain₂ S D N n) (hc : c ∈ compactSupportCocycles S D Λ N n) :
    cA d c hc = Representation.Coinvariants.map (CocycleQuotientRep d n).ρ (Rep.of (finRho S ρ)).ρ (cocycleIntegralHom d).hom
      (Representation.Coinvariants.mk _ (qq _ _ c hc)) := rfl

def CoinvariantsCorrespondence : Submodule Λ (FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) n × (Rep.of (finRho S ρ)).ρ.Coinvariants) where
  carrier := {y | ∃ c, ∃ hc : c ∈ compactSupportCocycles S D Λ N n, ∃ z, ∃ hz : z ∈ cyc (cpt ρ (Set.univ : Set (S × D))) n,
    d.av n c - z ∈ ng (S := S) (D := D) ρ n ∧ y.1 = hmk z hz ∧ y.2 = cA d c hc}
  add_mem' := by
    rintro a b ⟨c, hc, z, hz, h, h1, h2⟩ ⟨c', hc', z', hz', h', h1', h2'⟩
    refine ⟨c + c', Submodule.add_mem _ hc hc', z + z', Submodule.add_mem _ hz hz', ?_, ?_, ?_⟩
    · convert Submodule.add_mem _ (Submodule.add_mem _ (d.avAdd n c hc.1 c' hc'.1) h) h' using 1
      abel
    · rw [Prod.fst_add, h1, h1']; exact (map_add _ _ _).symm
    · rw [Prod.snd_add, h2, h2', auxiliaryMap_add]
  zero_mem' := ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simpa using average_zero_mem_ng d n, rfl, by
    refine (?_ : (0 : (Rep.of (finRho S ρ)).ρ.Coinvariants) = _)
    rw [cA]
    have : qq (d.stZ n) (d.stQ n) 0 (Submodule.zero_mem _) = 0 := rfl
    rw [this, map_zero, map_zero]⟩
  smul_mem' := by
    rintro t a ⟨c, hc, z, hz, h, h1, h2⟩
    refine ⟨t • c, Submodule.smul_mem _ t hc, t • z, Submodule.smul_mem _ t hz, ?_, ?_, ?_⟩
    · convert Submodule.add_mem _ (d.avSmul n t c hc.1) (Submodule.smul_mem _ t h) using 1
      rw [smul_sub]; abel
    · rw [Prod.smul_fst, h1]; exact (map_smul _ _ _).symm
    · rw [Prod.smul_snd, h2, cocycleClass_smul]

theorem zlift (z : AlexanderSpanierCochain₂ S D N n) (hz : z ∈ cyc (cpt ρ (Set.univ : Set (S × D))) n) :
    ∃ c, ∃ _ : c ∈ compactSupportCocycles S D Λ N n, d.av n c - z ∈ ng (S := S) (D := D) ρ n := by
  obtain ⟨x, hx, h⟩ := d.avSur n z hz.1
  have hG : cB d x hx ∈ CoboundaryCoinvariantsKernel d (n + 1) := by
    refine (cB_mem_coboundaryCoinvariantsKernel_iff d hx).2 ?_
    have h0 : dif Λ n z = 0 := hz.2
    simpa [h0] using neg_dif h
  have hB0 : cB d x hx = 0 :=
    coinvariants_map_injective (coboundarySequence_shortExact d (Nat.succ_ne_self n)) (acB d (n + 2) (by omega) 1 one_pos)
      ((LinearMap.mem_ker.1 hG).trans (map_zero _).symm)
  obtain ⟨y, hy, g, hg, e⟩ := Submodule.mem_sup.1 ((coinvariants_mk_eq_zero_iff (differential_mem_coboundariesModGerms hx)).1 hB0)
  obtain ⟨w, hw, hyw⟩ := exists_rel_cochain_of_rel_coboundary d hy
  have hwc : w ∈ compactSupportCochains₃ S D Λ N n := rel_le (d.stC n) hw
  have hz' : x - w ∈ compactSupportCocycles S D Λ N n := by
    refine mem_cocyclesModGerms.2 ⟨Submodule.sub_mem _ hx hwc, ?_⟩
    rw [map_sub, ← e]
    have : y + g - dif Λ n w = (y - dif Λ n w) + g := by abel
    rw [this]
    exact Submodule.add_mem _ hyw hg
  have h3 := average_sub_sub_mem_ng d hx hwc
  have h4 := average_mem_ng_of_mem_rel_sup d hwc (Submodule.mem_sup_left hw)
  have h5 : d.av n (x - w) - z ∈ ng (S := S) (D := D) ρ n := by
    convert Submodule.sub_mem _ (Submodule.add_mem _ h3 h) h4 using 1
    abel
  exact ⟨_, hz', h5⟩

theorem T2 : ∃ e : FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) n ≃ₗ[Λ] (Rep.of (finRho S ρ)).ρ.Coinvariants,
    ∀ c (hc : c ∈ compactSupportCocycles S D Λ N n) z (hz : z ∈ cyc (cpt ρ (Set.univ : Set (S × D))) n),
      d.av n c - z ∈ ng (S := S) (D := D) ρ n → e (hmk z hz) = cA d c hc := by
  have h1 : ∀ m, ∃ x, (m, x) ∈ CoinvariantsCorrespondence d := by
    intro m
    obtain ⟨z, hz, rfl⟩ := familyCohomology_mk_surjective m
    obtain ⟨c, hc, h⟩ := zlift d z hz
    exact ⟨cA d c hc, c, hc, z, hz, h, rfl, rfl⟩
  have h2 : ∀ x, ∃ m, (m, x) ∈ CoinvariantsCorrespondence d := by
    intro k
    obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective _ k
    obtain ⟨x, hx⟩ := cocycleQuotientIntegral_surjective d y
    obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective x
    have hy : (cocycleIntegralHom d).hom (qq _ _ c hc) = y := hx
    have hB0 : cB d c (mem_cocyclesModGerms.1 hc).1 ∈ CoboundaryCoinvariantsKernel d (n + 1) := by
      have : cB d c (mem_cocyclesModGerms.1 hc).1 = 0 := by
        rw [cB, (quotientRepMk_eq_zero_iff _).2 (mem_cocyclesModGerms.1 hc).2, map_zero]
      rw [this]; exact Submodule.zero_mem _
    obtain ⟨z, hz, h⟩ := correct d (mem_cocyclesModGerms.1 hc).1 ((cB_mem_coboundaryCoinvariantsKernel_iff d _).1 hB0)
    exact ⟨hmk z hz, c, hc, z, hz, h, rfl, by rw [cA, hy]⟩
  have h3 : ∀ x, ((0 : FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) n), x) ∈ CoinvariantsCorrespondence d → x = 0 := by
    rintro k ⟨c, hc, z, hz, h, h1, h2⟩
    obtain ⟨x, hx, hcx⟩ := aux_of_average_sub_mem d hc.1 h ((familyCohomology_mk_eq_zero_iff hz).1 h1.symm)
    have hxz := coboundariesModGerms_le_cocyclesModGerms d.al n hx
    have hw : c - x ∈ compactSupportCocycles S D Λ N n := Submodule.sub_mem _ hc hxz
    have hW : Representation.Coinvariants.mk (CocycleQuotientRep d n).ρ (qq _ _ _ hw) = 0 :=
      coinvariants_map_injective (cocycleSequence_shortExact d n) (acB d (n + 1) (by omega) 1 one_pos)
        ((coinvariants_mk_eq_zero_of_mem (hP := d.stC n) (hQ := d.stQ n) (cocyclesModGerms_le_compactCochains n hw) hcx).trans (map_zero _).symm)
    have e1 : cA d (c - x) hw = 0 := by rw [cA_coinvariants_map, hW, map_zero]
    have e2 : cA d x hxz = 0 := by
      rw [cA]
      have : (cocycleIntegralHom d).hom (qq _ _ x hxz) = 0 := cocycleIntegralHom_coboundaryInclusion d (qq _ _ x hx)
      rw [this, map_zero]
    have e3 := auxiliaryMap_add d hw hxz
    rw [e1, e2, add_zero] at e3
    have e4 : cA d (c - x + x) (Submodule.add_mem _ hw hxz) = cA d c hc := by
      congr 1; exact sub_add_cancel c x
    rw [show k = cA d c hc from h2, ← e4, e3]
  have h4 : ∀ m, (m, (0 : (Rep.of (finRho S ρ)).ρ.Coinvariants)) ∈ CoinvariantsCorrespondence d → m = 0 := by
    rintro m ⟨c, hc, z, hz, h, h1, h2⟩
    have h0 : Representation.Coinvariants.map (CocycleQuotientRep d n).ρ (Rep.of (finRho S ρ)).ρ (cocycleIntegralHom d).hom
        (Representation.Coinvariants.mk _ (qq _ _ c hc)) = 0 := h2.symm
    obtain ⟨t, ht⟩ := coinvariants_exact (seA_shortExact d) _ h0
    obtain ⟨u, rfl⟩ := Representation.Coinvariants.mk_surjective _ t
    obtain ⟨b, hb, rfl⟩ := quotientRepMk_surjective (hP := stB d n) (hQ := d.stQ n) u
    have hbz := coboundariesModGerms_le_cocyclesModGerms d.al n hb
    have e1 : Representation.Coinvariants.mk (CocycleQuotientRep d n).ρ (qq _ _ b hbz) =
      Representation.Coinvariants.mk _ (qq _ _ c hc) := ht
    have e2 : Representation.Coinvariants.mk (CocycleQuotientRep d n).ρ (qq _ _ (c - b) (Submodule.sub_mem _ hc hbz)) = 0 := by
      rw [show qq (d.stZ n) (d.stQ n) (c - b) (Submodule.sub_mem _ hc hbz) =
        qq _ _ c hc - qq _ _ b hbz from rfl, map_sub, e1, sub_self]
    have e3 := (coinvariants_mk_eq_zero_iff _).1 e2
    have le := sup_le_sup_right (rel_mono (ρ := ρ) (cocyclesModGerms_le_compactCochains (S := S) (D := D) (Λ := Λ) n)) (vu S D Λ N n)
    have e4 : c - b ∈ rel ρ (compactSupportCochains₃ S D Λ N n) ⊔ vu S D Λ N n := le e3
    have hbc := cocyclesModGerms_le_compactCochains n hbz
    have e5 := average_mem_ng_of_mem_rel_sup d (Submodule.sub_mem _ hc.1 hbc) e4
    have e6 := average_sub_sub_mem_ng d hc.1 hbc
    have h5 : d.av n b - z ∈ ng (S := S) (D := D) ρ n := by
      convert Submodule.add_mem _ (Submodule.sub_mem _ e6 e5) h using 1
      abel
    have h1' : m = hmk z hz := h1
    rw [h1']
    exact (familyCohomology_mk_eq_zero_iff hz).2 (mem_coboundaries_of_average_sub_mem d hb hz h5)
  obtain ⟨e, he⟩ := exists_linearEquiv_of_bijective_correspondence (CoinvariantsCorrespondence d) h1 h2 h3 h4
  exact ⟨e, fun c hc z hz h => he _ _ ⟨c, hc, z, hz, h, rfl, rfl⟩⟩

end IntegralDuality.CompactSupportCoinvariants
end
end
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂)
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.LineCountFiltration
open IntegralDuality.Top
variable {Γ Y D Λ N S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ D] [TopologicalSpace D] [CommRing Λ]
  [AddCommGroup N] [Module Λ N] [MulAction Γ S] (ρ : Representation Λ Γ N)

def tupleLines {q : ℕ} (y : Fin (q + 1) → D × Y) : Set Y := Set.range fun i => (y i).2

theorem tupleLines_card {q : ℕ} (y : Fin (q + 1) → D × Y) : (tupleLines y).ncard ≤ q + 1 := by
  unfold tupleLines; rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ])

theorem tupleLines_fin {q : ℕ} (y : Fin (q + 1) → D × Y) : (tupleLines y).Finite := Set.finite_range _

theorem tupleLines_pos {q : ℕ} (y : Fin (q + 1) → D × Y) : 0 < (tupleLines y).ncard :=
  (Set.ncard_pos (tupleLines_fin y)).2 ⟨_, 0, rfl⟩

theorem tupleLines_smul {q : ℕ} (γ : Γ) (y : Fin (q + 1) → D × Y) : tupleLines (fun i => γ • y i) = γ • tupleLines y := by
  ext l; simp [tupleLines, Set.mem_smul_set]

theorem tupleLines_face {q : ℕ} (y : Fin (q + 2) → D × Y) (i : Fin (q + 2)) :
    tupleLines (fun j => y (i.succAbove j)) ⊆ tupleLines y := by
  rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩

def filt (Φ : S → Set Y → Prop) (W : S → Set Y → Set D) (j : ℕ) : Fam Λ S (D × Y) N := fun q =>
  invt ρ q ⊓
  { carrier := {f | (∀ σ (l : Fin (q + 1) → Y) x, Φ σ (Set.range l) → x ∈ W σ (Set.range l) →
        ∀ᶠ z in 𝓝 (fun _ : Fin (q + 1) => x), f σ (fun i => (z i, l i)) = 0) ∧
      ∀ σ y, Φ σ (tupleLines y) → (tupleLines y).ncard < j → f σ y = 0}
    add_mem' := fun {a b} ha hb => ⟨fun σ l x h1 h2 => by
        filter_upwards [ha.1 σ l x h1 h2, hb.1 σ l x h1 h2] with z e1 e2
        show a σ _ + b σ _ = 0
        rw [e1, e2, add_zero],
      fun σ y h1 h2 => by show a σ y + b σ y = 0; rw [ha.2 σ y h1 h2, hb.2 σ y h1 h2, add_zero]⟩
    zero_mem' := ⟨fun _ _ _ _ _ => Eventually.of_forall fun _ => rfl, fun _ _ _ _ => rfl⟩
    smul_mem' := fun c f hf => ⟨fun σ l x h1 h2 => by
        filter_upwards [hf.1 σ l x h1 h2] with z e1
        show c • f σ _ = 0
        rw [e1, smul_zero],
      fun σ y h1 h2 => by show c • f σ y = 0; rw [hf.2 σ y h1 h2, smul_zero]⟩ }

variable {ρ}
theorem mem_filt {Φ : S → Set Y → Prop} {W : S → Set Y → Set D} {j q : ℕ} {f : AlexanderSpanierCochain₂ S (D × Y) N q} :
    f ∈ filt ρ Φ W j q ↔ f ∈ invt ρ q ∧ (∀ σ (l : Fin (q + 1) → Y) x, Φ σ (Set.range l) → x ∈ W σ (Set.range l) →
        ∀ᶠ z in 𝓝 (fun _ : Fin (q + 1) => x), f σ (fun i => (z i, l i)) = 0) ∧
      ∀ σ y, Φ σ (tupleLines y) → (tupleLines y).ncard < j → f σ y = 0 := Iff.rfl

theorem filt_anti {Φ : S → Set Y → Prop} {W : S → Set Y → Set D} {j j' : ℕ} (h : j ≤ j') (q : ℕ) :
    filt ρ Φ W j' q ≤ filt ρ Φ W j q := fun _ hf =>
  ⟨hf.1, hf.2.1, fun σ y h1 h2 => hf.2.2 σ y h1 (lt_of_lt_of_le h2 h)⟩

theorem invt_dif {q : ℕ} {f : AlexanderSpanierCochain₂ S (D × Y) N q} (hf : f ∈ invt ρ q) : dif Λ q f ∈ invt ρ (q + 1) := by
  intro γ σ x
  show ∑ i : Fin (q + 2), _ = ρ γ (∑ i : Fin (q + 2), _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]; congr 1
  exact hf γ σ _

theorem filt_dif {Φ : S → Set Y → Prop} {W : S → Set Y → Set D} (hΦ : ∀ σ A B, A ⊆ B → Φ σ B → Φ σ A)
    (hW : ∀ σ A B, A ⊆ B → W σ B ⊆ W σ A) (j q : ℕ) :
    (filt ρ Φ W j q).map (dif Λ q) ≤ filt ρ Φ W j (q + 1) := by
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨invt_dif hf.1, fun σ l x h1 h2 => ?_, fun σ y h1 h2 => ?_⟩
  · have key : ∀ i : Fin (q + 2), ∀ᶠ z in 𝓝 (fun _ : Fin (q + 2) => x),
        f σ (fun k => (z (i.succAbove k), l (i.succAbove k))) = 0 := by
      intro i
      have hs : Set.range (fun k => l (i.succAbove k)) ⊆ Set.range l := by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩
      have e := hf.2.1 σ _ x (hΦ σ _ _ hs h1) (hW σ _ _ hs h2)
      have hc : Continuous fun z : Fin (q + 2) → D => fun k => z (i.succAbove k) :=
        continuous_pi fun k => continuous_apply _
      exact (hc.tendsto (fun _ => x)).eventually
        (p := fun w : Fin (q + 1) → D => f σ (fun k => (w k, l (i.succAbove k))) = 0) e
    filter_upwards [Filter.eventually_all.2 key] with z hz
    show ∑ i : Fin (q + 2), _ = 0
    exact Finset.sum_eq_zero fun i _ => by simp only [hz i, smul_zero]
  · show ∑ i : Fin (q + 2), _ = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    have hs := tupleLines_face y i
    rw [hf.2.2 σ _ (hΦ σ _ _ hs h1) (lt_of_le_of_lt (Set.ncard_le_ncard hs (tupleLines_fin y)) h2), smul_zero]

variable (Γ) in
def admissiblePairs (Φ : S → Set Y → Prop) (hΦ : ∀ (γ : Γ) σ B, Φ σ B → Φ (γ • σ) (γ • B)) (j : ℕ) :
    SubMulAction Γ (S × Set Y) where
  carrier := {p | Φ p.1 p.2 ∧ p.2.ncard = j}
  smul_mem' γ p hp := ⟨hΦ γ p.1 p.2 hp.1, by rw [Prod.smul_snd, Set.ncard_smul_set]; exact hp.2⟩

end IntegralDuality.LineCountFiltration
end
end
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂)
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.FiltrationGluing
open IntegralDuality.Top IntegralDuality.LineCountFiltration
variable {Γ Y D Λ N S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ D] [TopologicalSpace D] [CommRing Λ]
  [AddCommGroup N] [Module Λ N] [MulAction Γ S] {ρ : Representation Λ Γ N}
  {Φ : S → Set Y → Prop} {W : S → Set Y → Set D}

theorem lift_vanish {j q : ℕ} {g : AlexanderSpanierCochain₂ S (D × Y) N q} (hg : g ∈ filt ρ Φ W j q)
    (h0 : ∀ σ y, Φ σ (tupleLines y) → (tupleLines y).ncard = j → g σ y = 0) : g ∈ filt ρ Φ W (j + 1) q :=
  ⟨hg.1, hg.2.1, fun σ y h1 h2 => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
    · exact hg.2.2 σ y h1 h
    · exact h0 σ y h1 h⟩

variable (hΦi : ∀ (γ : Γ) σ B, Φ σ B → Φ (γ • σ) (γ • B)) (hΦd : ∀ σ A B, A ⊆ B → Φ σ B → Φ σ A)
  (hWa : ∀ σ A B, A ⊆ B → W σ B ⊆ W σ A)
include hΦd hWa in
theorem pull_mem {j m q : ℕ} {g : AlexanderSpanierCochain₂ S (D × Y) N q} (hg : g ∈ filt ρ Φ W m q) :
    (fun (p : admissiblePairs Γ Φ hΦi j) y => g p.1.1 y) ∈
      filt ρ (fun (p : admissiblePairs Γ Φ hΦi j) B => B ⊆ p.1.2) (fun p _ => W p.1.1 p.1.2) m q :=
  ⟨fun γ p y => hg.1 γ p.1.1 y,
   fun p l x h1 h2 => hg.2.1 p.1.1 l x (hΦd _ _ _ h1 p.2.1) (hWa _ _ _ h1 h2),
   fun p y h1 h2 => hg.2.2 p.1.1 y (hΦd _ _ _ h1 p.2.1) h2⟩

include hΦd hWa in
theorem glue {j : ℕ} (hj : 1 ≤ j)
    (h : IsExactRelative (filt ρ (fun (p : admissiblePairs Γ Φ hΦi j) B => B ⊆ p.1.2) (fun p _ => W p.1.1 p.1.2) j)
      (filt ρ (fun (p : admissiblePairs Γ Φ hΦi j) B => B ⊆ p.1.2) (fun p _ => W p.1.1 p.1.2) (j + 1))) :
    IsExactRelative (filt ρ Φ W j) (filt ρ Φ W (j + 1)) := by
  intro q f hf hdf
  have H := h q _ (pull_mem hΦi hΦd hWa hf) (pull_mem hΦi hΦd hWa (j := j) hdf)
  obtain ⟨b, hb, o, ho, hbo⟩ := Submodule.mem_sup.1 H
  have hbo' : ∀ p y, b p y + o p y = f p.1.1 y := fun p y => congrFun (congrFun hbo p) y
  cases q with
  | zero =>
    have hb0 : b = 0 := by simpa [coboundaryFamily] using hb
    subst hb0
    refine Submodule.mem_sup_right (lift_vanish hf fun σ y h1 h2 => ?_)
    have := hbo' ⟨(σ, tupleLines y), h1, h2⟩ y
    rw [ho.2.2 ⟨(σ, tupleLines y), h1, h2⟩ y subset_rfl (by omega)] at this
    simpa using this.symm
  | succ q =>
    obtain ⟨e, he, rfl⟩ := hb
    let hh : AlexanderSpanierCochain₂ S (D × Y) N q := fun σ y =>
      if hc : Φ σ (tupleLines y) ∧ (tupleLines y).ncard = j then e ⟨(σ, tupleLines y), hc⟩ y else 0
    have heq : ∀ (p : admissiblePairs Γ Φ hΦi j) w, tupleLines w ⊆ p.1.2 → hh p.1.1 w = e p w := by
      intro p w hw
      by_cases hs : tupleLines w = p.1.2
      · have hc : Φ p.1.1 (tupleLines w) ∧ (tupleLines w).ncard = j := hs ▸ p.2
        show dite _ _ _ = _
        rw [dif_pos hc]
        congr 1
        exact Subtype.ext (Prod.ext rfl hs)
      · have hfin : p.1.2.Finite := Set.finite_of_ncard_pos (by rw [p.2.2]; omega)
        have hlt : (tupleLines w).ncard < j := by
          rw [← p.2.2]; exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.2 ⟨hw, hs⟩) hfin
        rw [he.2.2 p w hw hlt]
        show dite _ _ _ = _
        rw [dif_neg fun hc => by omega]
    have hdeq : ∀ (p : admissiblePairs Γ Φ hΦi j) y, tupleLines y ⊆ p.1.2 → dif Λ q hh p.1.1 y = dif Λ q e p y := by
      intro p y hy
      show ∑ i : Fin (q + 2), _ = ∑ i : Fin (q + 2), _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [heq p _ ((tupleLines_face y i).trans hy)]
    have hmem : hh ∈ filt ρ Φ W j q := by
      refine ⟨fun γ σ y => ?_, fun σ l x h1 h2 => ?_, fun σ y h1 h2 => ?_⟩
      · have hl : tupleLines (fun i => γ • y i) = γ • tupleLines y := tupleLines_smul γ y
        show dite _ _ _ = ρ γ (dite _ _ _)
        by_cases hc : Φ σ (tupleLines y) ∧ (tupleLines y).ncard = j
        · have hc' : Φ (γ • σ) (tupleLines (fun i => γ • y i)) ∧ (tupleLines (fun i => γ • y i)).ncard = j := by
            rw [hl, Set.ncard_smul_set]; exact ⟨hΦi _ _ _ hc.1, hc.2⟩
          rw [dif_pos hc', dif_pos hc]
          have hp : (⟨(γ • σ, tupleLines (fun i => γ • y i)), hc'⟩ : admissiblePairs Γ Φ hΦi j) = γ • ⟨(σ, tupleLines y), hc⟩ :=
            Subtype.ext (Prod.ext rfl hl)
          rw [hp]
          exact he.1 γ _ y
        · have hc' : ¬ (Φ (γ • σ) (tupleLines (fun i => γ • y i)) ∧ (tupleLines (fun i => γ • y i)).ncard = j) := by
            intro hc'
            rw [hl, Set.ncard_smul_set] at hc'
            have h3 := hΦi γ⁻¹ _ _ hc'.1
            rw [inv_smul_smul, inv_smul_smul] at h3
            exact hc ⟨h3, hc'.2⟩
          rw [dif_neg hc', dif_neg hc, map_zero]
      · by_cases hc : (Set.range l).ncard = j
        · filter_upwards [he.2.1 ⟨(σ, Set.range l), h1, hc⟩ l x subset_rfl h2] with z hz
          show dite _ _ _ = 0
          rw [dif_pos (show Φ σ (tupleLines fun i => (z i, l i)) ∧ (tupleLines fun i => (z i, l i)).ncard = j from ⟨h1, hc⟩)]
          exact hz
        · refine Eventually.of_forall fun z => ?_
          show dite _ _ _ = 0
          rw [dif_neg fun hc' => hc hc'.2]
      · show dite _ _ _ = 0
        rw [dif_neg fun hc => by omega]
    have hg : f - dif Λ q hh ∈ filt ρ Φ W (j + 1) (q + 1) := by
      refine lift_vanish (Submodule.sub_mem _ hf (filt_dif hΦd hWa j q ⟨hh, hmem, rfl⟩)) fun σ y h1 h2 => ?_
      have e1 := hbo' ⟨(σ, tupleLines y), h1, h2⟩ y
      have e2 := hdeq ⟨(σ, tupleLines y), h1, h2⟩ y subset_rfl
      rw [ho.2.2 ⟨(σ, tupleLines y), h1, h2⟩ y subset_rfl (by omega), add_zero] at e1
      show f σ y - dif Λ q hh σ y = 0
      rw [← e1]; exact sub_eq_zero.2 e2.symm
    exact Submodule.mem_sup.2 ⟨dif Λ q hh, ⟨hh, hmem, rfl⟩, _, hg, add_sub_cancel _ _⟩

end IntegralDuality.FiltrationGluing
end
end
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsSec)
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.PrismHomotopyBase
open IntegralDuality.Top IntegralDuality.LineCountFiltration
variable {Γ Y D Λ N T : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ D] [TopologicalSpace D] [CommRing Λ]
  [AddCommGroup N] [Module Λ N] [MulAction Γ T] {ρ : Representation Λ Γ N}

theorem prism_invt {D' : Type} [MulAction Γ D'] {u v : T → D' → D × Y}
    (hu : ∀ (γ : Γ) t y, u (γ • t) (γ • y) = γ • u t y) (hv : ∀ (γ : Γ) t y, v (γ • t) (γ • y) = γ • v t y)
    {q : ℕ} {f : AlexanderSpanierCochain₂ T (D × Y) N (q + 1)} (hf : f ∈ invt ρ (q + 1)) : prism Λ u v q f ∈ invt ρ q := by
  intro γ t y
  show ∑ i : Fin (q + 1), _ = ρ γ (∑ i : Fin (q + 1), _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← hf γ t]
  congr 2
  funext j
  split_ifs <;> simp [hu, hv]

theorem near_all {A : T → Set Y} (hfin : ∀ t, (A t).Finite) {U : T → Set D} {q : ℕ} {f : AlexanderSpanierCochain₂ T (D × Y) N q}
    (hf : ∀ t (l : Fin (q + 1) → Y) x, Set.range l ⊆ A t → x ∈ U t →
      ∀ᶠ z in 𝓝 (fun _ : Fin (q + 1) => x), f t (fun i => (z i, l i)) = 0) (t : T) {x : D} (hx : x ∈ U t) :
    ∀ᶠ z in 𝓝 (fun _ : Fin (q + 1) => x), ∀ m : Fin (q + 1) → Y, (∀ i, m i ∈ A t) →
      f t (fun i => (z i, m i)) = 0 := by
  have : Finite (A t) := (hfin t).to_subtype
  have key : ∀ m : Fin (q + 1) → A t, ∀ᶠ z in 𝓝 (fun _ : Fin (q + 1) => x),
      f t (fun i => (z i, (m i : Y))) = 0 := fun m =>
    hf t _ x (by rintro _ ⟨i, rfl⟩; exact (m i).2) hx
  filter_upwards [Filter.eventually_all.2 key] with z hz m hm
  exact hz fun i => ⟨m i, hm i⟩

variable {A : T → Set Y} (hA : ∀ (γ : Γ) t, A (γ • t) = γ • A t) (hne : ∀ t, (A t).Nonempty) {s : T × D → Γ}
  (hs : IsSec Γ s)

def pick (t : T) (x : D) : Y := s (t, x) • (hne (((s (t, x))⁻¹ : Γ) • t)).some

include hA hs in
theorem pick_eq (γ : Γ) (t : T) (x : D) : pick hne (s := s) (γ • t) (γ • x) = γ • pick hne (s := s) t x := by
  unfold pick
  have h1 : s (γ • t, γ • x) = γ * s (t, x) := hs.1 γ (t, x)
  have h2 : ((γ * s (t, x))⁻¹ : Γ) • γ • t = ((s (t, x))⁻¹ : Γ) • t := by
    rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  simp only [h1, h2, mul_smul]

include hA in
theorem pick_mem (t : T) (x : D) : pick hne (s := s) t x ∈ A t := by
  unfold pick
  have h := hA (s (t, x)) (((s (t, x))⁻¹ : Γ) • t)
  rw [smul_inv_smul] at h
  rw [h]
  exact Set.smul_mem_smul_set (hne _).some_mem

include hA hne hs in
theorem base (hAl : Alg) (hfin : ∀ t, (A t).Finite) {k : ℕ} (hk : ∀ t, (A t).ncard ≤ k) {U : T → Set D}
    (hEx : IsExactFamily (neg ρ {p : T × D | p.2 ∈ U p.1})) :
    IsExactRelative (filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) 1) (filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) (k + 1)) := by
  intro q f hf hdf
  let a : T → D → Y := pick hne (s := s)
  have ha : ∀ t x, a t x ∈ A t := pick_mem hA hne
  have hae : ∀ (γ : Γ) t x, a (γ • t) (γ • x) = γ • a t x := pick_eq hA hne hs
  let u : T → D × Y → D × Y := fun _ y => y
  let v : T → D × Y → D × Y := fun t y => (y.1, a t y.1)
  have hu : ∀ (γ : Γ) t y, u (γ • t) (γ • y) = γ • u t y := fun _ _ _ => rfl
  have hv : ∀ (γ : Γ) t y, v (γ • t) (γ • y) = γ • v t y := fun γ t y => by
    show ((γ • y).1, a (γ • t) (γ • y).1) = γ • (y.1, a t y.1)
    rw [Prod.smul_fst, hae]; rfl
  have hlk : ∀ t {m : ℕ} (w : Fin (m + 1) → D × Y), tupleLines w ⊆ A t → (tupleLines w).ncard < k + 1 := fun t _ w hw =>
    Nat.lt_succ_of_le ((Set.ncard_le_ncard hw (hfin t)).trans (hk t))
  let g : AlexanderSpanierCochain₂ T D N q := fun t z => f t (fun i => (z i, a t (z i)))
  have hg : g ∈ cyc (neg ρ {p : T × D | p.2 ∈ U p.1}) q := by
    refine ⟨⟨fun γ t z => ?_, fun p hp => ?_⟩, ?_⟩
    · show f (γ • t) (fun i => (γ • z i, a (γ • t) (γ • z i))) = _
      simp_rw [hae]
      exact hf.1 γ t (fun i => (z i, a t (z i)))
    · filter_upwards [near_all hfin (fun t l x h1 h2 => hf.2.1 t l x h1 h2) p.1 hp] with z hz
      exact hz _ fun i => ha _ _
    · show dif Λ q g = 0
      funext t z
      exact hdf.2.2 t (fun i => (z i, a t (z i))) (by rintro _ ⟨i, rfl⟩; exact ha _ _)
        (hlk t _ (by rintro _ ⟨i, rfl⟩; exact ha _ _))
  have hgb := hEx q hg
  have hvg : pmap Λ v q f = pmap Λ (fun _ (y : D × Y) => y.1) q g := rfl
  have huf : pmap Λ u q f = f := rfl
  have hP : prism Λ u v q (dif Λ q f) ∈ filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) (k + 1) q := by
    have pz : ∀ t y, tupleLines y ⊆ A t → prism Λ u v q (dif Λ q f) t y = 0 := by
      intro t y hy
      show ∑ i : Fin (q + 1), _ = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      have hw : tupleLines (fun j : Fin (q + 2) => if (j : ℕ) ≤ i then u t (y (i.predAbove j))
          else v t (y (i.predAbove j))) ⊆ A t := by
        rintro _ ⟨j, rfl⟩
        dsimp only
        split_ifs
        · exact hy ⟨_, rfl⟩
        · exact ha _ _
      rw [hdf.2.2 t _ hw (hlk t _ hw), smul_zero]
    exact ⟨prism_invt hu hv (invt_dif hf.1), fun t l x h1 _ => Eventually.of_forall fun z => pz t _ h1,
      fun t y h1 _ => pz t y h1⟩
  cases q with
  | zero =>
    have hg0 : g = 0 := by simpa [coboundaryFamily] using hgb
    obtain ⟨_, _, _, _, h5, _, _⟩ := hAl T T (D × Y) (D × Y) Λ N
    have E := h5 u v f
    rw [hvg, hg0, map_zero, huf, zero_sub] at E
    refine Submodule.mem_sup_right ?_
    rw [← neg_neg f, E]
    exact Submodule.neg_mem _ hP
  | succ q =>
    obtain ⟨e, he, he'⟩ := hgb
    obtain ⟨_, _, _, h4, _, _, _⟩ := hAl T T (D × Y) (D × Y) Λ N
    obtain ⟨_, _, h3, _, _, _, _⟩ := hAl T T D (D × Y) Λ N
    have E := h4 u v q f
    rw [hvg, ← he', ← h3, huf] at E
    have hpe : pmap Λ (fun _ (y : D × Y) => y.1) q e ∈ filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) 1 q :=
      ⟨fun γ t y => he.1 γ t _, fun t l x _ h2 => he.2 (t, x) h2, fun t y _ h => by
        have := tupleLines_pos y; omega⟩
    have hpr : prism Λ u v q f ∈ filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) 1 q := by
      refine ⟨prism_invt hu hv hf.1, fun t l x h1 h2 => ?_, fun t y _ h => by have := tupleLines_pos y; omega⟩
      have key : ∀ i : Fin (q + 1), ∀ᶠ z in 𝓝 (fun _ : Fin (q + 1) => x), ∀ m : Fin (q + 2) → Y,
          (∀ j, m j ∈ A t) → f t (fun j => (z (i.predAbove j), m j)) = 0 := by
        intro i
        have hc : Continuous fun z : Fin (q + 1) → D => fun j : Fin (q + 2) => z (i.predAbove j) :=
          continuous_pi fun j => continuous_apply _
        exact (hc.tendsto (fun _ => x)).eventually
          (p := fun w : Fin (q + 2) → D => ∀ m : Fin (q + 2) → Y, (∀ j, m j ∈ A t) → f t (fun j => (w j, m j)) = 0)
          (near_all hfin (fun t l x h1 h2 => hf.2.1 t l x h1 h2) t h2)
      filter_upwards [Filter.eventually_all.2 key] with z hz
      show ∑ i : Fin (q + 1), _ = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      have hm := hz i (fun j => if (j : ℕ) ≤ i then l (i.predAbove j) else a t (z (i.predAbove j))) (fun j => by
        split_ifs
        · exact h1 ⟨_, rfl⟩
        · exact ha _ _)
      have hfun : (fun j : Fin (q + 2) => if (j : ℕ) ≤ i then u t ((fun k => (z k, l k)) (i.predAbove j))
          else v t ((fun k => (z k, l k)) (i.predAbove j))) = fun j => (z (i.predAbove j),
            if (j : ℕ) ≤ i then l (i.predAbove j) else a t (z (i.predAbove j))) := by
        funext j; split_ifs <;> rfl
      rw [hfun, hm, smul_zero]
    refine Submodule.mem_sup.2 ⟨dif Λ q (pmap Λ (fun _ (y : D × Y) => y.1) q e - prism Λ u v q f),
      ⟨_, Submodule.sub_mem _ hpe hpr, rfl⟩, -prism Λ u v (q + 1) (dif Λ (q + 1) f), Submodule.neg_mem _ hP, ?_⟩
    rw [map_sub]
    calc _ = dif Λ q (pmap Λ (fun _ (y : D × Y) => y.1) q e) - f -
          (dif Λ q (prism Λ u v q f) + prism Λ u v (q + 1) (dif Λ (q + 1) f)) + f := by abel
      _ = f := by rw [E, sub_self, zero_add]

end IntegralDuality.PrismHomotopyBase
end
end
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsSec StarHull)
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.RelativeExactnessInduction
open IntegralDuality.Top IntegralDuality.LineCountFiltration IntegralDuality.FiltrationGluing IntegralDuality.PrismHomotopyBase
section stepR
variable {Γ Y D Λ N : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ D] [TopologicalSpace D] [CommRing Λ]
  [AddCommGroup N] [Module Λ N] {ρ : Representation Λ Γ N}

theorem isExactRelative_refl {S : Type} {P : Fam Λ S (D × Y) N} : IsExactRelative P P := fun _ _ hf _ => Submodule.mem_sup_right hf

def RelativeExactnessOfCard (ρ : Representation Λ Γ N) (k : ℕ) : Prop := ∀ (T : Type) [MulAction Γ T] (A : T → Set Y) (U : T → Set D),
  (∀ (γ : Γ) t, A (γ • t) = γ • A t) → (∀ t, (A t).ncard = k) → (∀ (γ : Γ) t, U (γ • t) = γ • U t) →
  (∀ t, IsOpen (U t) ∧ (U t).Nonempty ∧ ∀ C, IsCompact C → C ⊆ U t → StarHull (U t) C) →
  (∃ s : T × D → Γ, IsSec Γ s) →
  IsExactRelative (filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) k) (filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) (k + 1))

theorem relativeExactnessOfCard_of_alg_acyc_eqv [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [ContinuousConstSMul Γ D]
    (hAl : Alg) (hAc : Acyc) (hE : Eqv) (k : ℕ) (hk : 1 ≤ k) : RelativeExactnessOfCard (Y := Y) (D := D) ρ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro T _ A U hA hcard hU hUo hsec
  obtain ⟨s, hs⟩ := hsec
  have hfin : ∀ t, (A t).Finite := fun t => Set.finite_of_ncard_pos (by rw [hcard]; omega)
  have hne : ∀ t, (A t).Nonempty := fun t => (Set.ncard_pos (hfin t)).1 (by rw [hcard]; omega)
  have hEx : IsExactFamily (neg ρ {p : T × D | p.2 ∈ U p.1}) := by
    refine hE T D Λ N Γ ρ s _ hs ⟨fun t => (hUo t).1, fun γ p hp => ?_⟩
      (hAc T D Λ N _ (fun t => (hUo t).1) (fun t => (hUo t).2.1) fun t C hC hCU => (hUo t).2.2 C hC hCU)
    show γ • p.2 ∈ U (γ • p.1)
    rw [hU]; exact Set.smul_mem_smul_set hp
  have hΦi : ∀ (γ : Γ) t (B : Set Y), B ⊆ A t → γ • B ⊆ A (γ • t) := fun γ t B h => by
    rw [hA]; exact Set.smul_set_mono h
  have hΦd : ∀ t (B B' : Set Y), B ⊆ B' → B' ⊆ A t → B ⊆ A t := fun _ _ _ h h' => h.trans h'
  have hWa : ∀ (t : T) (B B' : Set Y), B ⊆ B' → (fun t _ => U t : T → Set Y → Set D) t B' ⊆
      (fun t _ => U t : T → Set Y → Set D) t B := fun _ _ _ _ => subset_rfl
  obtain ⟨-, -, -, -, -, -, h7⟩ := hAl T T (D × Y) (D × Y) Λ N
  have hsub : ∀ {j j'}, j ≤ j' → ∀ q, filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) j' q ≤
      filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) j q := fun h q => filt_anti h q
  have hcl : ∀ j q, (filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) j q).map (dif Λ q) ≤
      filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) j (q + 1) := fun j q => filt_dif hΦd hWa j q
  have hchain : ∀ j, 1 ≤ j → j ≤ k →
      IsExactRelative (filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) 1) (filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => isExactRelative_refl
    | succ j hj ihj =>
      intro hjk
      have hstep : IsExactRelative (filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) j)
          (filt ρ (fun t B => B ⊆ A t) (fun t _ => U t) (j + 1)) := by
        refine glue hΦi hΦd hWa hj ?_
        refine ih j (by omega) hj (admissiblePairs Γ (fun t B => B ⊆ A t) hΦi j) (fun p => p.1.2) (fun p => U p.1.1)
          (fun _ _ => rfl) (fun p => p.2.2) (fun γ p => hU γ p.1.1) (fun p => hUo p.1.1)
          ⟨fun p => s (p.1.1.1, p.2), fun γ p => hs.1 γ (p.1.1.1, p.2), fun σ x => hs.2 σ.1.1 x⟩
      exact (h7 _ _ _ (hsub (by omega)) (hsub (by omega)) (hcl 1) (hcl j) (hcl (j + 1))).1 (ihj (by omega)) hstep
  have hbase := base hA hne hs hAl hfin (fun t => (hcard t).le) hEx
  exact (h7 _ _ _ (hsub hk) (hsub (by omega)) (hcl 1) (hcl k) (hcl (k + 1))).2 (hchain k hk le_rfl) hbase

end stepR

variable {Γ Y S Λ N : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] [CommRing Λ] [AddCommGroup N] [Module Λ N]
  {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n) (ρ : Representation Λ Γ N) (ε : ℝ)

def shortW (σ : S) (B : Set Y) : Set X.D := {x | ∀ ℓ ∈ B, X.ht ℓ σ x < ε}

theorem shortW_smul (γ : Γ) (σ : S) (B : Set Y) : shortW X ε (γ • σ) (γ • B) = γ • shortW X ε σ B := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro h ℓ hℓ
    have := h (γ • ℓ) (Set.smul_mem_smul_set hℓ)
    rw [← X.inv γ ℓ σ (γ⁻¹ • x), smul_inv_smul]
    exact this
  · intro h ℓ hℓ
    obtain ⟨ℓ', hℓ', rfl⟩ := Set.mem_smul_set.1 hℓ
    have := X.inv γ ℓ' σ (γ⁻¹ • x)
    rw [smul_inv_smul] at this
    rw [this]
    exact h ℓ' hℓ'

theorem mem_inv (γ : Γ) (B : Set Y) (h : 𝒮.mem B) : 𝒮.mem (γ • B) := by
  rw [← Set.image_smul]; exact 𝒮.inv γ B h

theorem negL_eq (hε1 : ε ≤ 1) (q : ℕ) :
    X.negL ρ ε q = filt ρ (fun (_ : S) B => 𝒮.mem B) (shortW X ε) 1 q := by
  ext f
  constructor
  · intro hf
    exact ⟨hf.1, fun σ l x _ h2 => hf.2 σ l x fun i => h2 (l i) ⟨i, rfl⟩,
      fun σ y _ h => absurd (tupleLines_pos y) (by omega)⟩
  · intro hf
    refine ⟨hf.1, fun σ l x hsh => hf.2.1 σ l x ?_ ?_⟩
    · refine 𝒮.down _ _ ?_ (X.small σ x)
      rintro _ ⟨i, rfl⟩
      exact lt_of_lt_of_le (hsh i) hε1
    · rintro _ ⟨i, rfl⟩
      exact hsh i

theorem relE_eq_filt {q K : ℕ} (hK : q + 2 ≤ K) :
    relativeEquivariantCochains ρ S X.D 𝒮 q = filt ρ (fun (_ : S) B => 𝒮.mem B) (shortW X ε) K q := by
  ext f
  constructor
  · intro hf
    exact ⟨hf.1, fun σ l x h1 _ => Eventually.of_forall fun z => hf.2 σ _ h1, fun σ y h1 _ => hf.2 σ y h1⟩
  · intro hf
    exact ⟨hf.1, fun σ y h => hf.2.2 σ y h (by have := tupleLines_card y; omega)⟩

theorem shortW_props (hε : 0 < ε) {σ : S} {B : Set Y} (hB : 𝒮.mem B) (hfin : B.Finite) (hne : B.Nonempty) :
    IsOpen (shortW X ε σ B) ∧ (shortW X ε σ B).Nonempty ∧
      ∀ C, IsCompact C → C ⊆ shortW X ε σ B → StarHull (shortW X ε σ B) C := by
  have hW : {x | ∀ ℓ ∈ hfin.toFinset, X.ht ℓ σ x < ε} = shortW X ε σ B := by
    ext x; simp [shortW]
  have hm : 𝒮.mem (hfin.toFinset : Set Y) := by simpa using hB
  refine ⟨?_, ?_, fun C hC hCW => ?_⟩
  · have : shortW X ε σ B = ⋂ ℓ ∈ B, {x | X.ht ℓ σ x < ε} := by ext x; simp [shortW]
    rw [this]
    exact hfin.isOpen_biInter fun ℓ _ => isOpen_lt (X.cont ℓ σ) continuous_const
  · obtain ⟨x, hx⟩ := X.meet σ ε hε hfin.toFinset hm
    exact ⟨x, hW ▸ hx⟩
  · have := X.conv σ ε hε hfin.toFinset (by simpa using hne) hm C hC (hW ▸ hCW)
    rwa [hW] at this

theorem main (hAl : Alg) (hAc : Acyc) (hE : Eqv) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsExactRelative (X.negL ρ ε) (relativeEquivariantCochains ρ S X.D 𝒮) := by
  obtain ⟨e⟩ := X.nice.cell
  have := X.nice.cts
  have : T2Space X.D := e.isEmbedding.t2Space
  have : SecondCountableTopology X.D := e.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace X.D := e.isOpenEmbedding.locallyCompactSpace
  obtain ⟨s, hs⟩ := ArithmeticGroupCohomology.Top.secEx S X.D Γ n X.nice
  have hΦi : ∀ (γ : Γ) (σ : S) B, 𝒮.mem B → 𝒮.mem (γ • B) := fun γ _ B h => mem_inv γ B h
  have hΦd : ∀ (σ : S) A B, A ⊆ B → 𝒮.mem B → 𝒮.mem A := fun _ A B h h' => 𝒮.down A B h h'
  have hWa : ∀ (σ : S) A B, A ⊆ B → shortW X ε σ B ⊆ shortW X ε σ A := fun _ _ _ h _ hx ℓ hℓ => hx ℓ (h hℓ)
  obtain ⟨-, -, -, -, -, -, h7⟩ := hAl S S (X.D × Y) (X.D × Y) Λ N
  have hsub : ∀ {j j'}, j ≤ j' → ∀ q, filt ρ (fun (_ : S) B => 𝒮.mem B) (shortW X ε) j' q ≤
      filt ρ (fun (_ : S) B => 𝒮.mem B) (shortW X ε) j q := fun h q => filt_anti h q
  have hcl : ∀ j q, (filt ρ (fun (_ : S) B => 𝒮.mem B) (shortW X ε) j q).map (dif Λ q) ≤
      filt ρ (fun (_ : S) B => 𝒮.mem B) (shortW X ε) j (q + 1) := fun j q => filt_dif hΦd hWa j q
  have hchain : ∀ j, 1 ≤ j → IsExactRelative (filt ρ (fun (_ : S) B => 𝒮.mem B) (shortW X ε) 1)
      (filt ρ (fun (_ : S) B => 𝒮.mem B) (shortW X ε) j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact isExactRelative_refl
    | succ j hj ihj =>
      have hstep : IsExactRelative (filt ρ (fun (_ : S) B => 𝒮.mem B) (shortW X ε) j)
          (filt ρ (fun (_ : S) B => 𝒮.mem B) (shortW X ε) (j + 1)) := by
        refine glue hΦi hΦd hWa hj ?_
        refine relativeExactnessOfCard_of_alg_acyc_eqv hAl hAc hE j hj (admissiblePairs Γ (fun (_ : S) B => 𝒮.mem B) hΦi j) (fun p => p.1.2)
          (fun p => shortW X ε p.1.1 p.1.2) (fun _ _ => rfl) (fun p => p.2.2)
          (fun γ p => shortW_smul X ε γ p.1.1 p.1.2) (fun p => ?_)
          ⟨fun p => s (p.1.1.1, p.2), fun γ p => hs.1 γ (p.1.1.1, p.2), fun σ x => hs.2 σ.1.1 x⟩
        have hfin : p.1.2.Finite := Set.finite_of_ncard_pos (by rw [p.2.2]; omega)
        exact shortW_props X ε hε p.2.1 hfin ((Set.ncard_pos hfin).1 (by rw [p.2.2]; omega))
      exact (h7 _ _ _ (hsub (by omega)) (hsub (by omega)) (hcl 1) (hcl j) (hcl (j + 1))).1 ihj hstep
  intro q f hf hdf
  have hfam : X.negL ρ ε = filt ρ (fun (_ : S) B => 𝒮.mem B) (shortW X ε) 1 := funext (negL_eq X ρ ε hε1)
  rw [hfam] at hf ⊢
  rw [relE_eq_filt X ρ ε (K := q + 3) (by omega)] at hdf ⊢
  exact hchain (q + 3) (by omega) q f hf hdf

end IntegralDuality.RelativeExactnessInduction
end
end
section
noncomputable section
namespace IntegralDuality.Top

theorem nvA_of_alg_of_acyc_of_eqv (hAl : Alg) (hA : Acyc) (hE : Eqv) : NvA := by
  intro Γ Y S Λ N _ _ _ _ _ _ 𝒮 n X ρ ε hε hε1
  exact IntegralDuality.RelativeExactnessInduction.main X ρ ε hAl hA hE hε hε1

end IntegralDuality.Top
end
end
