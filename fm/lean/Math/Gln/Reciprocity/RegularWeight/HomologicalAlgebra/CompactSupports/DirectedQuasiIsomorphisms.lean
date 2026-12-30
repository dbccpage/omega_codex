import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.InvariantCutoffs
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.EquivariantSection
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.DirectedQuasiIsoComparison
open IntegralDuality.Top
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂)
variable {S D D' Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N]

structure CohomologyComparisonData (Q : Fam Λ S D' N) (P : ℝ → Fam Λ S D' N) (T : ℝ → Fam Λ S D N) (C : Fam Λ S D N)
    (pm : ∀ q, AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S D' N q) : Prop where
  dd : ∀ q (f : AlexanderSpanierCochain₂ S D' N q), dif Λ (q + 1) (dif Λ q f) = 0
  pd : ∀ q c, dif Λ q (pm q c) = pm (q + 1) (dif Λ q c)
  qp : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ q, Q q ≤ P ε q
  firstFamily_antitone : ∀ ε ε' : ℝ, 0 < ε' → ε' ≤ ε → ε ≤ 1 → ∀ q, P ε q ≤ P ε' q
  secondFamily_antitone : ∀ ε ε' : ℝ, 0 < ε' → ε' ≤ ε → ε ≤ 1 → ∀ q, T ε q ≤ T ε' q
  exa : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → IsExactRelative (P ε) Q
  b1 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ q, ∀ c ∈ T ε q, pm q c ∈ P ε q
  b2 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ q, ∀ f ∈ cyc (P ε) q, ∃ c ∈ cyc (T ε) q, f - pm q c ∈ coboundaryFamily (P ε) q
  b3 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ q, ∀ c ∈ cyc (T ε) q, pm q c ∈ coboundaryFamily (P ε) q → c ∈ coboundaryFamily (T ε) q
  ct : ∀ q c, c ∈ C q ↔ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ c ∈ T ε q

theorem coboundaryFamily_mono {E : Type} {A B : Fam Λ S E N} (h : ∀ q, A q ≤ B q) (q : ℕ) : coboundaryFamily A q ≤ coboundaryFamily B q := by
  cases q with
  | zero => exact le_rfl
  | succ k => exact Submodule.map_mono (h k)

theorem cyc_mono {E : Type} {A B : Fam Λ S E N} (h : ∀ q, A q ≤ B q) (q : ℕ) : cyc A q ≤ cyc B q :=
  inf_le_inf_right _ (h q)

variable {Q : Fam Λ S D' N} {P : ℝ → Fam Λ S D' N} {T : ℝ → Fam Λ S D N} {C : Fam Λ S D N}
  {pm : ∀ q, AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S D' N q}

theorem dif_eq_zero_of_mem_bnd (h : CohomologyComparisonData Q P T C pm) {A : Fam Λ S D' N} {k : ℕ} {b : AlexanderSpanierCochain₂ S D' N k} (hb : b ∈ coboundaryFamily A k) :
    dif Λ k b = 0 := by
  cases k with
  | zero =>
    have : b = 0 := (Submodule.mem_bot Λ).1 hb
    rw [this, map_zero]
  | succ j =>
    obtain ⟨g, -, rfl⟩ := Submodule.mem_map.1 hb
    exact h.dd j g

theorem mem_bnd_of_mem_bnd_comparison (h : CohomologyComparisonData Q P T C pm) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {q : ℕ} {f : AlexanderSpanierCochain₂ S D' N q}
    (hf : f ∈ Q q) (hb : f ∈ coboundaryFamily (P ε) q) : f ∈ coboundaryFamily Q q := by
  cases q with
  | zero => exact hb
  | succ k =>
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.1 hb
    obtain ⟨b, hb', g', hg', rfl⟩ := Submodule.mem_sup.1 (h.exa ε h0 h1 k g hg hf)
    rw [map_add, dif_eq_zero_of_mem_bnd h hb', zero_add]
    exact Submodule.mem_map_of_mem hg'

theorem exists_cyc_sub_mem_bnd_comparison (h : CohomologyComparisonData Q P T C pm) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {q : ℕ} {f : AlexanderSpanierCochain₂ S D' N q}
    (hf : f ∈ cyc (P ε) q) : ∃ g ∈ cyc Q q, f - g ∈ coboundaryFamily (P ε) q := by
  have hd : dif Λ q f = 0 := LinearMap.mem_ker.1 hf.2
  obtain ⟨b, hb, g, hg, rfl⟩ := Submodule.mem_sup.1
    (h.exa ε h0 h1 q f hf.1 (by rw [hd]; exact zero_mem _))
  refine ⟨g, ⟨hg, ?_⟩, by rw [add_sub_cancel_right]; exact hb⟩
  rw [map_add, dif_eq_zero_of_mem_bnd h hb, zero_add] at hd
  exact LinearMap.mem_ker.2 hd

def cocycleCorrespondence (T : ℝ → Fam Λ S D N) (P : ℝ → Fam Λ S D' N) (pm : ∀ q, AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S D' N q) (q : ℕ)
    (f : AlexanderSpanierCochain₂ S D' N q) (c : AlexanderSpanierCochain₂ S D N q) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ c ∈ cyc (T ε) q ∧ f - pm q c ∈ coboundaryFamily (P ε) q

theorem comparison_family_le (h : CohomologyComparisonData Q P T C pm) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (q : ℕ) : T ε q ≤ C q :=
  fun c hc => (h.ct q c).2 ⟨ε, h0, h1, hc⟩

theorem rel_min (h : CohomologyComparisonData Q P T C pm) {q : ℕ} {f c} {ε ε' : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (h0' : 0 < ε')
    (hc : c ∈ cyc (T ε) q) (hd : f - pm q c ∈ coboundaryFamily (P ε) q) :
    c ∈ cyc (T (min ε ε')) q ∧ f - pm q c ∈ coboundaryFamily (P (min ε ε')) q :=
  ⟨cyc_mono (h.secondFamily_antitone ε _ (lt_min h0 h0') (min_le_left _ _) h1) q hc,
    coboundaryFamily_mono (h.firstFamily_antitone ε _ (lt_min h0 h0') (min_le_left _ _) h1) q hd⟩

theorem rel_ex (h : CohomologyComparisonData Q P T C pm) {q : ℕ} {f : AlexanderSpanierCochain₂ S D' N q} (hf : f ∈ cyc Q q) :
    ∃ c, cocycleCorrespondence T P pm q f c := by
  obtain ⟨c, hc, hd⟩ := h.b2 1 one_pos le_rfl q f (cyc_mono (h.qp 1 one_pos le_rfl) q hf)
  exact ⟨c, 1, one_pos, le_rfl, hc, hd⟩

theorem rel_cyc (h : CohomologyComparisonData Q P T C pm) {q : ℕ} {f c} (hR : cocycleCorrespondence T P pm q f c) : c ∈ cyc C q := by
  obtain ⟨ε, h0, h1, hc, -⟩ := hR
  exact ⟨comparison_family_le h h0 h1 q hc.1, hc.2⟩

theorem rel_zero (_h : CohomologyComparisonData Q P T C pm) (q : ℕ) : cocycleCorrespondence T P pm q 0 0 :=
  ⟨1, one_pos, le_rfl, zero_mem _, by rw [map_zero, sub_zero]; exact zero_mem _⟩

theorem rel_add (h : CohomologyComparisonData Q P T C pm) {q : ℕ} {f f' c c'} (hR : cocycleCorrespondence T P pm q f c)
    (hR' : cocycleCorrespondence T P pm q f' c') : cocycleCorrespondence T P pm q (f + f') (c + c') := by
  obtain ⟨ε, h0, h1, hc, hd⟩ := hR
  obtain ⟨ε', h0', h1', hc', hd'⟩ := hR'
  obtain ⟨hc2, hd2⟩ := rel_min h h0 h1 h0' hc hd
  obtain ⟨hc2', hd2'⟩ := rel_min h h0' h1' h0 hc' hd'
  rw [min_comm] at hc2' hd2'
  refine ⟨min ε ε', lt_min h0 h0', (min_le_left _ _).trans h1, add_mem hc2 hc2', ?_⟩
  have : f + f' - pm q (c + c') = (f - pm q c) + (f' - pm q c') := by rw [map_add]; abel
  rw [this]
  exact add_mem hd2 hd2'

theorem rel_smul (_h : CohomologyComparisonData Q P T C pm) {q : ℕ} {f c} (a : Λ) (hR : cocycleCorrespondence T P pm q f c) :
    cocycleCorrespondence T P pm q (a • f) (a • c) := by
  obtain ⟨ε, h0, h1, hc, hd⟩ := hR
  refine ⟨ε, h0, h1, Submodule.smul_mem _ a hc, ?_⟩
  rw [map_smul, ← smul_sub]
  exact Submodule.smul_mem _ a hd

theorem rel_uniq (h : CohomologyComparisonData Q P T C pm) {q : ℕ} {f f' c c'} (hR : cocycleCorrespondence T P pm q f c)
    (hR' : cocycleCorrespondence T P pm q f' c') (hd0 : f - f' ∈ coboundaryFamily Q q) : c - c' ∈ coboundaryFamily C q := by
  obtain ⟨ε, h0, h1, hc, hd⟩ := hR
  obtain ⟨ε', h0', h1', hc', hd'⟩ := hR'
  obtain ⟨hc2, hd2⟩ := rel_min h h0 h1 h0' hc hd
  obtain ⟨hc2', hd2'⟩ := rel_min h h0' h1' h0 hc' hd'
  rw [min_comm] at hc2' hd2'
  have m0 : 0 < min ε ε' := lt_min h0 h0'
  have m1 : min ε ε' ≤ 1 := (min_le_left _ _).trans h1
  have hp : pm q (c - c') ∈ coboundaryFamily (P (min ε ε')) q := by
    have : pm q (c - c') = (f - f') - (f - pm q c) + (f' - pm q c') := by rw [map_sub]; abel
    rw [this]
    exact add_mem (sub_mem (coboundaryFamily_mono (h.qp _ m0 m1) q hd0) hd2) hd2'
  exact coboundaryFamily_mono (comparison_family_le h m0 m1) q (h.b3 _ m0 m1 q _ (sub_mem hc2 hc2') hp)

theorem rel_inj (h : CohomologyComparisonData Q P T C pm) {q : ℕ} {f c} (hf : f ∈ cyc Q q) (hR : cocycleCorrespondence T P pm q f c)
    (hc : c ∈ coboundaryFamily C q) : f ∈ coboundaryFamily Q q := by
  obtain ⟨ε, h0, h1, -, hd⟩ := hR
  cases q with
  | zero =>
    have h2 : c = 0 := (Submodule.mem_bot Λ).1 hc
    have h3 : f - pm 0 c = 0 := (Submodule.mem_bot Λ).1 hd
    rw [h2, map_zero, sub_zero] at h3
    rw [h3]; exact zero_mem _
  | succ k =>
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hc
    obtain ⟨ε₁, h0₁, h1₁, hb₁⟩ := (h.ct k b).1 hb
    have m0 : 0 < min ε ε₁ := lt_min h0 h0₁
    have m1 : min ε ε₁ ≤ 1 := (min_le_left _ _).trans h1
    have hb2 : b ∈ T (min ε ε₁) k := h.secondFamily_antitone ε₁ _ m0 (min_le_right _ _) h1₁ k hb₁
    have hp : pm (k + 1) (dif Λ k b) ∈ coboundaryFamily (P (min ε ε₁)) (k + 1) := by
      rw [← h.pd]
      exact Submodule.mem_map_of_mem (h.b1 _ m0 m1 k b hb2)
    have hd2 := coboundaryFamily_mono (h.firstFamily_antitone ε _ m0 (min_le_left _ _) h1) (k + 1) hd
    have : f = (f - pm (k + 1) (dif Λ k b)) + pm (k + 1) (dif Λ k b) := by abel
    exact mem_bnd_of_mem_bnd_comparison h m0 m1 hf.1 (this ▸ add_mem hd2 hp)

theorem rel_surj (h : CohomologyComparisonData Q P T C pm) {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ cyc C q) :
    ∃ f, f ∈ cyc Q q ∧ cocycleCorrespondence T P pm q f c := by
  obtain ⟨ε, h0, h1, hT⟩ := (h.ct q c).1 hc.1
  have hz : dif Λ q c = 0 := LinearMap.mem_ker.1 hc.2
  have hp : pm q c ∈ cyc (P ε) q :=
    ⟨h.b1 ε h0 h1 q c hT, LinearMap.mem_ker.2 (by rw [h.pd, hz, map_zero])⟩
  obtain ⟨g, hg, hd⟩ := exists_cyc_sub_mem_bnd_comparison h h0 h1 hp
  refine ⟨g, hg, ε, h0, h1, ⟨hT, hc.2⟩, ?_⟩
  have : g - pm q c = -(pm q c - g) := by abel
  rw [this]; exact neg_mem hd

def chosenPartnerCocycle (h : CohomologyComparisonData Q P T C pm) (q : ℕ) (f : cyc Q q) : AlexanderSpanierCochain₂ S D N q := Classical.choose (rel_ex h f.2)

theorem pick_rel (h : CohomologyComparisonData Q P T C pm) (q : ℕ) (f : cyc Q q) : cocycleCorrespondence T P pm q f.1 (chosenPartnerCocycle h q f) :=
  Classical.choose_spec (rel_ex h f.2)

theorem sub_self_mem_boundaries {q : ℕ} {f : AlexanderSpanierCochain₂ S D' N q} : f - f ∈ coboundaryFamily Q q := by rw [sub_self]; exact zero_mem _

def comparisonCocycleMap (h : CohomologyComparisonData Q P T C pm) (q : ℕ) : cyc Q q →ₗ[Λ] FamilyCohomology C q where
  toFun f := Submodule.Quotient.mk ⟨chosenPartnerCocycle h q f, rel_cyc h (pick_rel h q f)⟩
  map_add' f f' := by
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    show chosenPartnerCocycle h q (f + f') - (chosenPartnerCocycle h q f + chosenPartnerCocycle h q f') ∈ coboundaryFamily C q
    exact rel_uniq h (pick_rel h q _) (rel_add h (pick_rel h q f) (pick_rel h q f')) sub_self_mem_boundaries
  map_smul' a f := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    show chosenPartnerCocycle h q (a • f) - a • chosenPartnerCocycle h q f ∈ coboundaryFamily C q
    exact rel_uniq h (pick_rel h q _) (rel_smul h a (pick_rel h q f)) sub_self_mem_boundaries

theorem phi_ker (h : CohomologyComparisonData Q P T C pm) (q : ℕ) :
    (coboundaryFamily Q q).comap (cyc Q q).subtype ≤ LinearMap.ker (comparisonCocycleMap h q) := by
  intro f hf
  rw [LinearMap.mem_ker]
  show Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  show chosenPartnerCocycle h q f ∈ coboundaryFamily C q
  have := rel_uniq h (pick_rel h q f) (rel_zero h q) (by rw [sub_zero]; exact hf)
  rwa [sub_zero] at this

def comparisonCohomologyMap (h : CohomologyComparisonData Q P T C pm) (q : ℕ) : FamilyCohomology Q q →ₗ[Λ] FamilyCohomology C q :=
  Submodule.liftQ _ (comparisonCocycleMap h q) (phi_ker h q)

theorem psi_mk (h : CohomologyComparisonData Q P T C pm) {q : ℕ} {f c} (hf : f ∈ cyc Q q) (hc : c ∈ cyc C q)
    (hR : cocycleCorrespondence T P pm q f c) : comparisonCohomologyMap h q (hcl hf) = hcl hc := by
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  show chosenPartnerCocycle h q ⟨f, hf⟩ - c ∈ coboundaryFamily C q
  exact rel_uniq h (pick_rel h q _) hR sub_self_mem_boundaries

theorem psi_bij (h : CohomologyComparisonData Q P T C pm) (q : ℕ) : Function.Bijective (comparisonCohomologyMap h q) := by
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H f =>
      rw [LinearMap.mem_ker] at hx
      have hx' : Submodule.Quotient.mk (p := (coboundaryFamily C q).comap (cyc C q).subtype)
          ⟨chosenPartnerCocycle h q f, rel_cyc h (pick_rel h q f)⟩ = 0 := hx
      rw [Submodule.Quotient.mk_eq_zero] at hx'
      rw [Submodule.Quotient.mk_eq_zero]
      exact rel_inj h f.2 (pick_rel h q f) hx'
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H c =>
      obtain ⟨f, hf, hR⟩ := rel_surj h c.2
      exact ⟨hcl hf, psi_mk h hf c.2 hR⟩

def comparisonCohomologyEquiv (h : CohomologyComparisonData Q P T C pm) (q : ℕ) : FamilyCohomology Q q ≃ₗ[Λ] FamilyCohomology C q := LinearEquiv.ofBijective _ (psi_bij h q)

theorem comparisonCohomologyEquiv_hcl (h : CohomologyComparisonData Q P T C pm) {q : ℕ} {f c} (hf : f ∈ cyc Q q) (hc : c ∈ cyc C q)
    (hR : cocycleCorrespondence T P pm q f c) : comparisonCohomologyEquiv h q (hcl hf) = hcl hc := psi_mk h hf hc hR

theorem comparisonCohomologyEquiv_natural (h : CohomologyComparisonData Q P T C pm) {q : ℕ} (k' : AlexanderSpanierCochain₂ S D' N q → AlexanderSpanierCochain₂ S D' N q) (k : AlexanderSpanierCochain₂ S D N q → AlexanderSpanierCochain₂ S D N q)
    (hk : ∀ f c, cocycleCorrespondence T P pm q f c → cocycleCorrespondence T P pm q (k' f) (k c))
    (hkb : ∀ c c₀, c - c₀ ∈ coboundaryFamily C q → k c - k c₀ ∈ coboundaryFamily C q) {f f' c c'} (hf : f ∈ cyc Q q)
    (hf' : f' ∈ cyc Q q) (hc : c ∈ cyc C q) (hc' : c' ∈ cyc C q) (e1 : f' = k' f) (e2 : c' = k c)
    (he : comparisonCohomologyEquiv h q (hcl hf) = hcl hc) : comparisonCohomologyEquiv h q (hcl hf') = hcl hc' := by
  have hR := pick_rel h q ⟨f, hf⟩
  have hc₀ := rel_cyc h hR
  rw [comparisonCohomologyEquiv_hcl h hf hc₀ hR, Submodule.Quotient.eq] at he
  have he' : chosenPartnerCocycle h q ⟨f, hf⟩ - c ∈ coboundaryFamily C q := he
  have hR' : cocycleCorrespondence T P pm q f' (k (chosenPartnerCocycle h q ⟨f, hf⟩)) := e1 ▸ hk _ _ hR
  rw [comparisonCohomologyEquiv_hcl h hf' (rel_cyc h hR') hR', Submodule.Quotient.eq]
  show k (chosenPartnerCocycle h q ⟨f, hf⟩) - c' ∈ coboundaryFamily C q
  rw [e2]
  exact hkb _ _ he'

end IntegralDuality.DirectedQuasiIsoComparison
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ThinPartNegligibleCochains
open IntegralDuality IntegralDuality.Top
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ Cpc sat)
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y] {S : Type} [MulAction Γ S] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n)
  {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N)

theorem thin_mono {ε ε' : ℝ} (h : ε' ≤ ε) : X.thin ε' ⊆ X.thin ε :=
  fun _ ⟨ℓ, hℓ⟩ => ⟨ℓ, hℓ.trans_le h⟩

theorem van_anti {E : Type} [TopologicalSpace E] {U U' : Set (S × E)} (h : U' ⊆ U) (q : ℕ) :
    van Λ N U q ≤ van Λ N U' q :=
  fun _ hf p hp => hf p (h hp)

theorem neg_anti {E : Type} [TopologicalSpace E] [MulAction Γ E] {U U' : Set (S × E)} (h : U' ⊆ U) (q : ℕ) :
    neg ρ U q ≤ neg ρ U' q :=
  inf_le_inf_left _ (van_anti h q)

theorem negL_mono {ε ε' : ℝ} (h : ε' ≤ ε) (q : ℕ) : X.negL ρ ε q ≤ X.negL ρ ε' q :=
  fun _ hf => ⟨hf.1, fun σ ℓ x hx => hf.2 σ ℓ x fun i => (hx i).trans_le h⟩

theorem relE_le_negL {ε : ℝ} (h1 : ε ≤ 1) (q : ℕ) : Top.relativeEquivariantCochains ρ S X.D 𝒮 q ≤ X.negL ρ ε q :=
  fun _ hf => ⟨hf.1, fun σ ℓ x hx => Eventually.of_forall fun z =>
    hf.2 σ _ (𝒮.down _ _ (by rintro _ ⟨i, rfl⟩; exact (hx i).trans_le h1) (X.small σ x))⟩

theorem neg_thin_le {ε : ℝ} (hε : 0 < ε) (q : ℕ) : neg ρ (X.thin ε) q ≤ cpt ρ Set.univ q := by
  obtain ⟨C, hC, hcore⟩ := X.core ε hε
  have hsub : (sat Γ C)ᶜ ⊆ X.thin ε := fun p hp => by
    by_contra h
    exact hp (hcore p.1 p.2 fun ℓ => not_lt.1 fun hl => h ⟨ℓ, hl⟩)
  exact (neg_anti ρ hsub q).trans (le_iSup₂_of_le (f := fun C (_ : C ∈ {C | Cpc C ∧ C ⊆ Set.univ}) =>
    neg ρ (sat Γ C)ᶜ q) C ⟨hC, Set.subset_univ _⟩ le_rfl)

theorem ht_low (σ : S) (K : Set X.D) (hK : IsCompact K) : ∃ m : ℝ, 0 < m ∧ ∀ ℓ, ∀ x ∈ K, m ≤ X.ht ℓ σ x := by
  have key : ∀ ℓ, ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ X.ht ℓ σ x := by
    intro ℓ
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x₀, -, hmin⟩ := hK.exists_isMinOn hne (X.cont ℓ σ).continuousOn
      exact ⟨_, X.pos ℓ σ x₀, fun x hx => hmin hx⟩
  choose m hm₀ hm using key
  obtain ⟨ε, h₀, h₁, h₂⟩ := ArithmeticGroupCohomology.ThickPartCocompact.fin_lower (X.locallyFiniteHeight σ K hK) m fun ℓ _ => hm₀ ℓ
  refine ⟨ε, h₀, fun ℓ x hx => ?_⟩
  by_cases h : X.ht ℓ σ x < 1
  · exact (h₂ ℓ ⟨x, hx, h⟩).trans (hm ℓ x hx)
  · exact h₁.trans (not_lt.1 h)

theorem miss (C : Set (S × X.D)) (hC : Cpc C) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ p ∈ sat Γ C, p ∉ X.thin ε := by
  have key : ∀ σ : S, ∃ m : ℝ, 0 < m ∧ ∀ ℓ, ∀ x ∈ {x | (σ, x) ∈ C}, m ≤ X.ht ℓ σ x :=
    fun σ => ht_low X σ _ (hC.2 σ)
  choose m hm₀ hm using key
  obtain ⟨ε, h₀, h₁, h₂⟩ := ArithmeticGroupCohomology.ThickPartCocompact.fin_lower hC.1 m fun σ _ => hm₀ σ
  refine ⟨ε, h₀, h₁, ?_⟩
  rintro p ⟨γ, hγ⟩ ⟨ℓ, hℓ⟩
  have h₃ : ε ≤ m (γ • p).1 := h₂ _ ⟨_, hγ, rfl⟩
  have h₄ : m (γ • p).1 ≤ X.ht (γ • ℓ) (γ • p).1 (γ • p).2 := hm (γ • p).1 (γ • ℓ) (γ • p).2 hγ
  have h₅ : X.ht (γ • ℓ) (γ • p).1 (γ • p).2 = X.ht ℓ p.1 p.2 := X.inv γ ℓ p.1 p.2
  linarith

def negligibleOnThinPart (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S X.D N q) where
  carrier := {c | ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ c ∈ neg ρ (X.thin ε) q}
  add_mem' := by
    rintro a b ⟨ε, h0, h1, ha⟩ ⟨ε', h0', h1', hb⟩
    exact ⟨min ε ε', lt_min h0 h0', (min_le_left _ _).trans h1,
      add_mem (neg_anti ρ (thin_mono X (min_le_left _ _)) q ha) (neg_anti ρ (thin_mono X (min_le_right _ _)) q hb)⟩
  zero_mem' := ⟨1, one_pos, le_rfl, zero_mem _⟩
  smul_mem' := by
    rintro a c ⟨ε, h0, h1, hc⟩
    exact ⟨ε, h0, h1, Submodule.smul_mem _ a hc⟩

theorem cpt_iff (q : ℕ) (c : AlexanderSpanierCochain₂ S X.D N q) :
    c ∈ cpt ρ Set.univ q ↔ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ c ∈ neg ρ (X.thin ε) q := by
  refine ⟨fun hc => ?_, fun ⟨ε, h0, _, hc⟩ => neg_thin_le X ρ h0 q hc⟩
  have hle : cpt ρ (Set.univ : Set (S × X.D)) q ≤ negligibleOnThinPart X ρ q := by
    refine iSup₂_le fun C hC => ?_
    obtain ⟨ε, h0, h1, hmiss⟩ := miss X C hC.1
    intro c hc
    exact ⟨ε, h0, h1, neg_anti ρ (fun p hp hs => hmiss p hs hp) q hc⟩
  exact hle hc

theorem supp_fin {E : Type} {φ : S → S → Module.End Λ N} (hrow : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) {q : ℕ}
    (f : AlexanderSpanierCochain₂ S E N q) (σ : S) (x : Fin (q + 1) → E) : (Function.support fun τ => φ σ τ (f τ x)).Finite :=
  (hrow σ).subset fun τ hτ h0 => hτ (by show φ σ τ (f τ x) = 0; rw [h0]; rfl)

theorem kernelOp_sub₂ {E : Type} {φ : S → S → Module.End Λ N} (hrow : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) {q : ℕ}
    (f g : AlexanderSpanierCochain₂ S E N q) : kernelOp φ (f - g) = kernelOp φ f - kernelOp φ g := by
  funext σ x
  show ∑ᶠ τ, φ σ τ (f τ x - g τ x) = ∑ᶠ τ, φ σ τ (f τ x) - ∑ᶠ τ, φ σ τ (g τ x)
  simp only [map_sub]
  exact finsum_sub_distrib (supp_fin hrow f σ x) (supp_fin hrow g σ x)

theorem kernelOp_zero₂ {E : Type} {φ : S → S → Module.End Λ N} {q : ℕ} : kernelOp φ (0 : AlexanderSpanierCochain₂ S E N q) = 0 := by
  funext σ x
  show ∑ᶠ τ, φ σ τ 0 = 0
  simp

theorem kop_eventually_eq_zero {E α : Type} {φ : S → S → Module.End Λ N} (hrow : ∀ σ, {τ | φ σ τ ≠ 0}.Finite) {q : ℕ}
    {f : AlexanderSpanierCochain₂ S E N q} {σ : S} {l : Filter α} {g : α → Fin (q + 1) → E}
    (h : ∀ τ, φ σ τ ≠ 0 → ∀ᶠ z in l, f τ (g z) = 0) : ∀ᶠ z in l, kernelOp φ f σ (g z) = 0 := by
  have h' := (Filter.eventually_all_finite (hrow σ)).2 h
  filter_upwards [h'] with z hz
  apply finsum_eq_zero_of_forall_eq_zero
  intro τ
  by_cases h0 : φ σ τ = 0
  · rw [h0]; rfl
  · rw [hz τ h0, map_zero]

theorem kop_mem_invt {E : Type} [MulAction Γ E] {φ : S → S → Module.End Λ N} (hK : IsKer ρ φ) {q : ℕ}
    {f : AlexanderSpanierCochain₂ S E N q} (hf : f ∈ invt ρ q) : kernelOp φ f ∈ invt ρ q := by
  intro γ σ x
  show ∑ᶠ τ, φ (γ • σ) τ (f τ fun i => γ • x i) = ρ γ (∑ᶠ τ, φ σ τ (f τ x))
  have hm := (ρ γ).toAddMonoidHom.map_finsum (supp_fin hK.row f σ x)
  simp only [LinearMap.toAddMonoidHom_coe] at hm
  rw [hm, ← finsum_comp_equiv (MulAction.toPerm γ)]
  apply finsum_congr
  intro τ
  show φ (γ • σ) (γ • τ) (f (γ • τ) fun i => γ • x i) = ρ γ (φ σ τ (f τ x))
  rw [hf γ τ x]
  exact LinearMap.congr_fun (hK.inv γ σ τ) (f τ x)

theorem kop_mem_neg_thin {φ : S → S → Module.End Λ N} (hK : IsKer ρ φ) {κ : ℝ} (hκ : 1 ≤ κ)
    (hB : ∀ σ τ, φ σ τ ≠ 0 → ∀ ℓ x, X.ht ℓ τ x ≤ κ * X.ht ℓ σ x) {ε : ℝ} {q : ℕ} {c : AlexanderSpanierCochain₂ S X.D N q}
    (hc : c ∈ neg ρ (X.thin ε) q) : kernelOp φ c ∈ neg ρ (X.thin (ε / κ)) q := by
  refine ⟨kop_mem_invt ρ hK hc.1, fun p hp => ?_⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, X.ht ℓ p.1 p.2 < ε / κ := hp
  have h2 := (lt_div_iff₀ (by linarith : (0 : ℝ) < κ)).1 hℓ
  refine kop_eventually_eq_zero (g := fun z => z) hK.row fun τ hτ => hc.2 (τ, p.2) ⟨ℓ, ?_⟩
  have h1 := hB p.1 τ hτ ℓ p.2
  show X.ht ℓ τ p.2 < ε
  linarith

theorem kop_mem_negL {φ : S → S → Module.End Λ N} (hK : IsKer ρ φ) {κ : ℝ} (hκ : 1 ≤ κ)
    (hB : ∀ σ τ, φ σ τ ≠ 0 → ∀ ℓ x, X.ht ℓ τ x ≤ κ * X.ht ℓ σ x) {ε : ℝ} {q : ℕ} {g : AlexanderSpanierCochain₂ S (X.D × Y) N q}
    (hg : g ∈ X.negL ρ ε q) : kernelOp φ g ∈ X.negL ρ (ε / κ) q := by
  refine ⟨kop_mem_invt ρ hK hg.1, fun σ ℓ x hx => ?_⟩
  refine kop_eventually_eq_zero (g := fun z : Fin (q + 1) → X.D => fun i => (z i, ℓ i)) hK.row fun τ hτ => hg.2 τ ℓ x fun i => ?_
  have h1 := hB σ τ hτ (ℓ i) x
  have h2 := (lt_div_iff₀ (by linarith : (0 : ℝ) < κ)).1 (hx i)
  linarith

end IntegralDuality.ThinPartNegligibleCochains
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ComparisonDataNaturality
open IntegralDuality IntegralDuality.Top IntegralDuality.DirectedQuasiIsoComparison IntegralDuality.ThinPartNegligibleCochains
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂)
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y] {S : Type} [MulAction Γ S] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n)
  {Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N)

theorem limitComparison_of (hAl : Alg) (hA : NvA) (hB : NvB) :
    CohomologyComparisonData (Top.relativeEquivariantCochains ρ S X.D 𝒮) (fun ε => X.negL ρ ε) (fun ε => neg ρ (X.thin ε)) (cpt ρ Set.univ)
      (fun q => pmap Λ (fun _ (y : X.D × Y) => y.1) q) where
  dd q f := (hAl S S (X.D × Y) (X.D × Y) Λ N).1 q f
  pd q c := (hAl S S X.D (X.D × Y) Λ N).2.2.1 (fun _ y => y.1) q c
  qp _ _ h1 q := relE_le_negL X ρ h1 q
  firstFamily_antitone _ _ _ h _ q := negL_mono X ρ h q
  secondFamily_antitone _ _ _ h _ q := neg_anti ρ (thin_mono X h) q
  exa ε h0 h1 := hA Γ Y S Λ N 𝒮 n X ρ ε h0 h1
  b1 ε h0 h1 q := (hB Γ Y S Λ N 𝒮 n X ρ ε h0 h1 q).1
  b2 ε h0 h1 q := (hB Γ Y S Λ N 𝒮 n X ρ ε h0 h1 q).2.1
  b3 ε h0 h1 q := (hB Γ Y S Λ N 𝒮 n X ρ ε h0 h1 q).2.2
  ct q c := cpt_iff X ρ q c

theorem kop_mem_bnd {E : Type} {φ : S → S → Module.End Λ N}
    (hdk : ∀ k (g : AlexanderSpanierCochain₂ S E N k), dif Λ k (kernelOp φ g) = kernelOp φ (dif Λ k g)) {A A' : Fam Λ S E N}
    (hAA : ∀ k, ∀ g ∈ A k, kernelOp φ g ∈ A' k) {q : ℕ} {x : AlexanderSpanierCochain₂ S E N q} (hx : x ∈ coboundaryFamily A q) :
    kernelOp φ x ∈ coboundaryFamily A' q := by
  cases q with
  | zero =>
    have : x = 0 := (Submodule.mem_bot Λ).1 hx
    rw [this, kernelOp_zero₂]; exact zero_mem _
  | succ k =>
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.1 hx
    rw [← hdk]
    exact Submodule.mem_map_of_mem (hAA k g hg)

theorem nat_of (hAl : Alg) (hA : NvA) (hB : NvB) (q : ℕ) {φ : S → S → Module.End Λ N} (hK : IsKer ρ φ)
    (hBd : X.Bd φ) {f f' : AlexanderSpanierCochain₂ S (X.D × Y) N q} {c c' : AlexanderSpanierCochain₂ S X.D N q} (hf : f ∈ cyc (Top.relativeEquivariantCochains ρ S X.D 𝒮) q)
    (hf' : f' ∈ cyc (Top.relativeEquivariantCochains ρ S X.D 𝒮) q) (hc : c ∈ cyc (cpt ρ Set.univ) q) (hc' : c' ∈ cyc (cpt ρ Set.univ) q)
    (e1 : f' = kernelOp φ f) (e2 : c' = kernelOp φ c)
    (he : comparisonCohomologyEquiv (limitComparison_of X ρ hAl hA hB) q (hcl hf) = hcl hc) :
    comparisonCohomologyEquiv (limitComparison_of X ρ hAl hA hB) q (hcl hf') = hcl hc' := by
  obtain ⟨κ, hκ, hb⟩ := hBd
  have hdk : ∀ k (g : AlexanderSpanierCochain₂ S X.D N k), dif Λ k (kernelOp φ g) = kernelOp φ (dif Λ k g) :=
    fun k g => (hAl S S X.D X.D Λ N).2.2.2.2.2.1 φ k g hK.row
  have hdk' : ∀ k (g : AlexanderSpanierCochain₂ S (X.D × Y) N k), dif Λ k (kernelOp φ g) = kernelOp φ (dif Λ k g) :=
    fun k g => (hAl S S (X.D × Y) (X.D × Y) Λ N).2.2.2.2.2.1 φ k g hK.row
  have hcp : ∀ k, ∀ g ∈ cpt ρ (Set.univ : Set (S × X.D)) k, kernelOp φ g ∈ cpt ρ (Set.univ : Set (S × X.D)) k := by
    intro k g hg
    obtain ⟨ε, h0, _, hg'⟩ := (cpt_iff X ρ k g).1 hg
    exact neg_thin_le X ρ (div_pos h0 (by linarith)) k (kop_mem_neg_thin X ρ hK hκ hb hg')
  refine comparisonCohomologyEquiv_natural (limitComparison_of X ρ hAl hA hB) (kernelOp φ) (kernelOp φ) ?_ ?_ hf hf' hc hc' e1 e2 he
  · rintro f c ⟨ε, h0, h1, hcε, hd⟩
    refine ⟨ε / κ, div_pos h0 (by linarith), (div_le_self h0.le hκ).trans h1,
      ⟨kop_mem_neg_thin X ρ hK hκ hb hcε.1, LinearMap.mem_ker.2 ?_⟩, ?_⟩
    · rw [hdk, LinearMap.mem_ker.1 hcε.2, kernelOp_zero₂]
    · have : kernelOp φ f - pmap Λ (fun _ (y : X.D × Y) => y.1) q (kernelOp φ c) =
          kernelOp φ (f - pmap Λ (fun _ (y : X.D × Y) => y.1) q c) := by
        rw [kernelOp_sub₂ hK.row]; rfl
      show kernelOp φ f - pmap Λ (fun _ (y : X.D × Y) => y.1) q (kernelOp φ c) ∈ coboundaryFamily (X.negL ρ (ε / κ)) q
      rw [this]
      exact kop_mem_bnd hdk' (fun k g hg => kop_mem_negL X ρ hK hκ hb hg) hd
  · intro c c₀ hcc
    rw [← kernelOp_sub₂ hK.row]
    exact kop_mem_bnd hdk hcp hcc

end IntegralDuality.ComparisonDataNaturality

namespace IntegralDuality.Top
open IntegralDuality.DirectedQuasiIsoComparison IntegralDuality.ComparisonDataNaturality

theorem nvC_of_kernelPreservesSupports (hAl : Alg) (hA : NvA) (hB : NvB) (hK : KernelPreservesSupports) : NvC := by
  intro Γ Y S Λ N _ _ _ _ _ _ 𝒮 n X ρ q
  exact ⟨comparisonCohomologyEquiv (limitComparison_of X ρ hAl hA hB) q, fun φ hφ hBd f f' c c' hf hf' hc hc' e1 e2 he =>
    nat_of X ρ hAl hA hB q hφ hBd hf hf' hc hc' e1 e2 he⟩

theorem dual_of (hP : PoincareDualityHomology) (hC : NvC) (hG : RelativeCohomologyComparison) (hK : KernelPreservesSupports) : Dual := by
  intro Γ Y S Λ N _ _ _ _ _ _ 𝒮 n X ρ r
  have hPX := hP S X.D Λ N Γ ρ n X.nice r
  refine ⟨fun hr => ⟨(hPX.1 hr).1, ?_⟩, fun hr => ?_⟩
  · obtain ⟨e3, -⟩ := hG Γ Y S Λ N 𝒮 n X ρ r
    obtain ⟨e2, -⟩ := hC Γ Y S Λ N 𝒮 n X ρ r
    have := (hPX.1 hr).2
    exact (e3.symm.trans e2).toEquiv.subsingleton
  · obtain ⟨e1, h1⟩ := hPX.2 hr
    obtain ⟨e2, h2⟩ := hC Γ Y S Λ N 𝒮 n X ρ (n - r)
    obtain ⟨e3, h3⟩ := hG Γ Y S Λ N 𝒮 n X ρ (n - r)
    refine ⟨e1.trans (e2.symm.trans e3), fun φ F G hφ hBd hF hG' x => ?_⟩
    obtain ⟨⟨c, hc⟩, hcx⟩ := Submodule.Quotient.mk_surjective _ (e1 x)
    obtain ⟨⟨f, hf⟩, hfx⟩ := Submodule.Quotient.mk_surjective _ (e2.symm (e1 x))
    have hK' := hK Γ Y S Λ N 𝒮 n X ρ φ hφ (n - r)
    have hc' := hK'.2 c hc
    have hf' := hK'.1 f hf
    have h1' := h1 φ F hφ hF x c (kernelOp φ c) hc hc' rfl hcx.symm
    have he2 : e2 (hcl hf) = hcl hc := by
      show e2 (Submodule.Quotient.mk ⟨f, hf⟩) = _
      rw [hfx, LinearEquiv.apply_symm_apply, ← hcx]
    have h2' := h2 φ hφ hBd f (kernelOp φ f) c (kernelOp φ c) hf hf' hc hc' rfl rfl he2
    have h3' := h3 φ G hφ hG' f (kernelOp φ f) hf hf' rfl
    have hA : e2.symm (e1 (groupHomology.map (MonoidHom.id Γ) F r x)) = hcl hf' := by
      rw [h1']; exact e2.symm_apply_eq.2 h2'.symm
    have hB : e2.symm (e1 x) = hcl hf := hfx.symm
    simp only [LinearEquiv.trans_apply]
    rw [hA, hB]
    exact h3'

end IntegralDuality.Top
end
end
section
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.RelativeEquivariantCohomologyEquiv
open IntegralDuality.Top
variable {Γ Y S D D' Λ N : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] [MulAction Γ D] [MulAction Γ D']
  [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N) (𝒮 : InvariantDownwardFamily Γ Y)

theorem mem_relE_iff {q : ℕ} {f : AlexanderSpanierCochain₂ S (D × Y) N q} : f ∈ relativeEquivariantCochains ρ S D 𝒮 q ↔
    (∀ (γ : Γ) σ x, f (γ • σ) (fun i => γ • x i) = ρ γ (f σ x)) ∧
      ∀ σ y, 𝒮.mem (Set.range fun i => (y i).2) → f σ y = 0 := Iff.rfl

variable (Γ Y) in
def IsEquivariantLinePreserving (u : S → D' × Y → D × Y) : Prop :=
  (∀ (γ : Γ) σ z, u (γ • σ) (γ • z) = γ • u σ z) ∧ ∀ σ z, (u σ z).2 = z.2

variable {ρ 𝒮}

theorem pmap_mem_relE {u : S → D' × Y → D × Y} (hu : IsEquivariantLinePreserving Γ Y u) {q : ℕ} {f : AlexanderSpanierCochain₂ S (D × Y) N q}
    (hf : f ∈ relativeEquivariantCochains ρ S D 𝒮 q) : pmap Λ u q f ∈ relativeEquivariantCochains ρ S D' 𝒮 q := by
  rw [mem_relE_iff] at hf ⊢
  refine ⟨fun γ σ x => ?_, fun σ y hy => ?_⟩
  · show f (γ • σ) (fun i => u (γ • σ) (γ • x i)) = ρ γ (f σ fun i => u σ (x i))
    simp only [hu.1 γ σ]
    exact hf.1 γ σ _
  · show f σ (fun i => u σ (y i)) = 0
    exact hf.2 σ _ (by simpa only [hu.2 σ] using hy)

theorem prism_mem_relE {u v : S → D' × Y → D × Y} (hu : IsEquivariantLinePreserving Γ Y u) (hv : IsEquivariantLinePreserving Γ Y v) {q : ℕ}
    {f : AlexanderSpanierCochain₂ S (D × Y) N (q + 1)} (hf : f ∈ relativeEquivariantCochains ρ S D 𝒮 (q + 1)) : prism Λ u v q f ∈ relativeEquivariantCochains ρ S D' 𝒮 q := by
  rw [mem_relE_iff] at hf ⊢
  refine ⟨fun γ σ x => ?_, fun σ y hy => ?_⟩
  · show ∑ i : Fin (q + 1), (-1 : Λ) ^ (i : ℕ) • f (γ • σ) (fun j : Fin (q + 2) =>
        if (j : ℕ) ≤ i then u (γ • σ) (γ • x (i.predAbove j)) else v (γ • σ) (γ • x (i.predAbove j))) =
      ρ γ (∑ i : Fin (q + 1), (-1 : Λ) ^ (i : ℕ) • f σ fun j : Fin (q + 2) =>
        if (j : ℕ) ≤ i then u σ (x (i.predAbove j)) else v σ (x (i.predAbove j)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← hf.1 γ σ]
    congr 2
    funext j
    split_ifs
    · exact hu.1 γ σ _
    · exact hv.1 γ σ _
  · show ∑ i : Fin (q + 1), (-1 : Λ) ^ (i : ℕ) • f σ (fun j : Fin (q + 2) =>
        if (j : ℕ) ≤ i then u σ (y (i.predAbove j)) else v σ (y (i.predAbove j))) = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hf.2 σ _ ?_, smul_zero]
    refine 𝒮.down _ _ ?_ hy
    rintro _ ⟨j, rfl⟩
    refine ⟨i.predAbove j, ?_⟩
    dsimp only
    split_ifs
    · exact (hu.2 σ _).symm
    · exact (hv.2 σ _).symm

end IntegralDuality.RelativeEquivariantCohomologyEquiv

namespace IntegralDuality.RelativeEquivariantCohomologyEquiv
open IntegralDuality.Top
variable {Γ Y S D D' Λ N : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] [MulAction Γ D] [MulAction Γ D']
  [CommRing Λ] [AddCommGroup N] [Module Λ N] {ρ : Representation Λ Γ N} {𝒮 : InvariantDownwardFamily Γ Y}

theorem dif_pmap (hAl : Alg) (u : S → D' × Y → D × Y) (q : ℕ) (f : AlexanderSpanierCochain₂ S (D × Y) N q) :
    dif Λ q (pmap Λ u q f) = pmap Λ u (q + 1) (dif Λ q f) :=
  (hAl S S (D × Y) (D' × Y) Λ N).2.2.1 u q f

variable (ρ 𝒮) in
def cycMap (hAl : Alg) (u : S → D' × Y → D × Y) (hu : IsEquivariantLinePreserving Γ Y u) (q : ℕ) :
    cyc (relativeEquivariantCochains ρ S D 𝒮) q →ₗ[Λ] cyc (relativeEquivariantCochains ρ S D' 𝒮) q :=
  ((pmap Λ u q).comp (cyc (relativeEquivariantCochains ρ S D 𝒮) q).subtype).codRestrict _ fun c =>
    ⟨pmap_mem_relE hu c.2.1, by
      show dif Λ q (pmap Λ u q c.1) = 0
      rw [dif_pmap hAl, show dif Λ q c.1 = 0 from c.2.2, map_zero]⟩

theorem cycMap_val (hAl : Alg) (u : S → D' × Y → D × Y) (hu : IsEquivariantLinePreserving Γ Y u) (q : ℕ) (c : cyc (relativeEquivariantCochains ρ S D 𝒮) q) :
    (cycMap ρ 𝒮 hAl u hu q c).1 = pmap Λ u q c.1 := rfl

theorem bnd_le_comap_cycMap (hAl : Alg) (u : S → D' × Y → D × Y) (hu : IsEquivariantLinePreserving Γ Y u) (q : ℕ) :
    (coboundaryFamily (relativeEquivariantCochains ρ S D 𝒮) q).comap (cyc (relativeEquivariantCochains ρ S D 𝒮) q).subtype ≤
      ((coboundaryFamily (relativeEquivariantCochains ρ S D' 𝒮) q).comap (cyc (relativeEquivariantCochains ρ S D' 𝒮) q).subtype).comap (cycMap ρ 𝒮 hAl u hu q) := by
  intro c hc
  cases q with
  | zero =>
    have h0 : c.1 = 0 := hc
    show pmap Λ u 0 c.1 ∈ (⊥ : Submodule Λ _)
    rw [h0, map_zero]; exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨b, hb, hbc⟩ := hc
    exact ⟨pmap Λ u q b, pmap_mem_relE hu hb, by
      show dif Λ q (pmap Λ u q b) = pmap Λ u (q + 1) c.1
      rw [dif_pmap hAl]; exact congrArg _ hbc⟩

variable (ρ 𝒮) in
def hmap (hAl : Alg) (u : S → D' × Y → D × Y) (hu : IsEquivariantLinePreserving Γ Y u) (q : ℕ) :
    FamilyCohomology (relativeEquivariantCochains ρ S D 𝒮) q →ₗ[Λ] FamilyCohomology (relativeEquivariantCochains ρ S D' 𝒮) q :=
  Submodule.mapQ _ _ (cycMap ρ 𝒮 hAl u hu q) (bnd_le_comap_cycMap hAl u hu q)

theorem cohomologyMap_cohomologyClass (hAl : Alg) (u : S → D' × Y → D × Y) (hu : IsEquivariantLinePreserving Γ Y u) (q : ℕ) {c : AlexanderSpanierCochain₂ S (D × Y) N q}
    (hc : c ∈ cyc (relativeEquivariantCochains ρ S D 𝒮) q) :
    hmap ρ 𝒮 hAl u hu q (hcl hc) = hcl (cycMap ρ 𝒮 hAl u hu q ⟨c, hc⟩).2 := rfl

theorem pmap_sub_mem (hAl : Alg) (w : S → D × Y → D × Y) (hw : IsEquivariantLinePreserving Γ Y w) (q : ℕ) (c : cyc (relativeEquivariantCochains ρ S D 𝒮) q) :
    pmap Λ w q c.1 - c.1 ∈ coboundaryFamily (relativeEquivariantCochains ρ S D 𝒮) q := by
  have hdc : dif Λ q c.1 = 0 := c.2.2
  have hid : IsEquivariantLinePreserving Γ Y (fun (_ : S) (z : D × Y) => z) := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  cases q with
  | zero =>
    have h := (hAl S S (D × Y) (D × Y) Λ N).2.2.2.2.1 (fun _ z => z) w c.1
    rw [hdc, map_zero] at h
    have h2 : pmap Λ w 0 c.1 - c.1 = 0 := h
    rw [h2]; exact Submodule.zero_mem _
  | succ q =>
    have h := (hAl S S (D × Y) (D × Y) Λ N).2.2.2.1 (fun _ z => z) w q c.1
    rw [hdc, map_zero, add_zero] at h
    exact ⟨prism Λ (fun _ z => z) w q c.1, prism_mem_relE hid hw c.2.1, h.symm⟩

end IntegralDuality.RelativeEquivariantCohomologyEquiv

namespace IntegralDuality.RelativeEquivariantCohomologyEquiv
open IntegralDuality.Top
variable {Γ Y S D D' Λ N : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] [MulAction Γ D] [MulAction Γ D']
  [CommRing Λ] [AddCommGroup N] [Module Λ N] {ρ : Representation Λ Γ N} {𝒮 : InvariantDownwardFamily Γ Y}

theorem IsEquivariantLinePreserving.comp {D'' : Type} [MulAction Γ D''] {u : S → D' × Y → D × Y} {v : S → D'' × Y → D' × Y}
    (hu : IsEquivariantLinePreserving Γ Y u) (hv : IsEquivariantLinePreserving Γ Y v) : IsEquivariantLinePreserving Γ Y fun σ z => u σ (v σ z) :=
  ⟨fun γ σ z => by simp only [hv.1 γ σ, hu.1 γ σ], fun σ z => by simp only [hu.2, hv.2]⟩

theorem hmap_comp_hmap_eq_id (hAl : Alg) {u : S → D' × Y → D × Y} {v : S → D × Y → D' × Y} (hu : IsEquivariantLinePreserving Γ Y u)
    (hv : IsEquivariantLinePreserving Γ Y v) (q : ℕ) : (hmap ρ 𝒮 hAl v hv q).comp (hmap ρ 𝒮 hAl u hu q) = LinearMap.id := by
  apply Submodule.linearMap_qext
  ext c : 1
  refine (Submodule.Quotient.eq _).2 ?_
  exact pmap_sub_mem hAl _ (hu.comp hv) q c

variable (ρ 𝒮) in
def hEqv (hAl : Alg) (u : S → D' × Y → D × Y) (v : S → D × Y → D' × Y) (hu : IsEquivariantLinePreserving Γ Y u) (hv : IsEquivariantLinePreserving Γ Y v) (q : ℕ) :
    FamilyCohomology (relativeEquivariantCochains ρ S D 𝒮) q ≃ₗ[Λ] FamilyCohomology (relativeEquivariantCochains ρ S D' 𝒮) q :=
  LinearEquiv.ofLinearMap (hmap ρ 𝒮 hAl u hu q) (hmap ρ 𝒮 hAl v hv q) (hmap_comp_hmap_eq_id hAl hv hu q) (hmap_comp_hmap_eq_id hAl hu hv q)

theorem hEqv_cohomologyClass (hAl : Alg) (u : S → D' × Y → D × Y) (v : S → D × Y → D' × Y) (hu : IsEquivariantLinePreserving Γ Y u) (hv : IsEquivariantLinePreserving Γ Y v)
    (q : ℕ) {c : AlexanderSpanierCochain₂ S (D × Y) N q} (hc : c ∈ cyc (relativeEquivariantCochains ρ S D 𝒮) q) :
    hEqv ρ 𝒮 hAl u v hu hv q (hcl hc) = hcl (cycMap ρ 𝒮 hAl u hu q ⟨c, hc⟩).2 := rfl

end IntegralDuality.RelativeEquivariantCohomologyEquiv
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂)
open ArithmeticGroupCohomology (funRep)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.SwapEquivDifferential
open IntegralDuality.Top
variable {Γ Y S Λ N : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S]
  [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N) (𝒮 : InvariantDownwardFamily Γ Y)

variable (S) in
def swapArgumentsEquiv (q : ℕ) : relativeEquivariantCochains ρ S Γ 𝒮 q ≃ₗ[Λ] coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (Rep.of ρ)) q where
  toFun c := ⟨fun y σ => c.1 σ y, fun γ y => funext fun σ => by
      have := c.2.1 γ (γ⁻¹ • σ) y
      rw [smul_inv_smul] at this
      exact this,
    fun y h => by
      rcases h with h | h
      · exact absurd trivial h
      · funext σ
        refine c.2.2 σ y ?_
        have : 𝒮.mem (Prod.snd '' Set.range y) := h
        rwa [← Set.range_comp] at this⟩
  invFun g := ⟨fun σ y => g.1 y σ, fun γ σ x => by
      have := congrFun (g.2.1 γ x) (γ • σ)
      refine this.trans ?_
      show ρ γ (g.1 x (γ⁻¹ • γ • σ)) = _
      rw [inv_smul_smul],
    fun σ y h => by
      show g.1 y σ = 0
      rw [g.2.2 y (Or.inr ?_)]
      · rfl
      · show 𝒮.mem (Prod.snd '' Set.range y)
        rw [← Set.range_comp]; exact h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem swapArgumentsEquiv_val (q : ℕ) (c : relativeEquivariantCochains ρ S Γ 𝒮 q) (y σ) : (swapArgumentsEquiv S ρ 𝒮 q c).1 y σ = c.1 σ y := rfl

theorem zsmul_neg_one_pow (k : ℕ) (x : N) : ((-1 : ℤ) ^ k) • x = ((-1 : Λ) ^ k) • x := by
  rw [← Int.cast_smul_eq_zsmul Λ]; simp

theorem dCo_swapArgumentsEquiv (q : ℕ) (c : relativeEquivariantCochains ρ S Γ 𝒮 q) (y σ) :
    (dCo _ _ _ q (swapArgumentsEquiv S ρ 𝒮 q c)).1 y σ = dif Λ q c.1 σ y := by
  rw [dCo_val, if_pos (show InvariantDownwardFamily.all.fr.mem (Set.range y) from trivial), alternatingFaceSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply]
  exact zsmul_neg_one_pow (Λ := Λ) (N := N) _ _

theorem dif_mem_relE {q : ℕ} {c : AlexanderSpanierCochain₂ S (Γ × Y) N q} (hc : c ∈ relativeEquivariantCochains ρ S Γ 𝒮 q) : dif Λ q c ∈ relativeEquivariantCochains ρ S Γ 𝒮 (q + 1) := by
  have : dif Λ q c = ((swapArgumentsEquiv S ρ 𝒮 (q + 1)).symm (dCo _ _ _ q (swapArgumentsEquiv S ρ 𝒮 q ⟨c, hc⟩))).1 :=
    funext fun σ => funext fun y => (dCo_swapArgumentsEquiv ρ 𝒮 q ⟨c, hc⟩ y σ).symm
  rw [this]; exact Submodule.coe_mem _

theorem swapArgumentsEquiv_dif (q : ℕ) {c : AlexanderSpanierCochain₂ S (Γ × Y) N q} (hc : c ∈ relativeEquivariantCochains ρ S Γ 𝒮 q) :
    swapArgumentsEquiv S ρ 𝒮 (q + 1) ⟨dif Λ q c, dif_mem_relE ρ 𝒮 hc⟩ = dCo _ _ _ q (swapArgumentsEquiv S ρ 𝒮 q ⟨c, hc⟩) :=
  Subtype.ext (funext fun y => funext fun σ => (dCo_swapArgumentsEquiv ρ 𝒮 q ⟨c, hc⟩ y σ).symm)

end IntegralDuality.SwapEquivDifferential
namespace IntegralDuality.CocycleClassUniqueness
open IntegralDuality.Top IntegralDuality.SwapEquivDifferential
variable {Γ Y S Λ N : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S]
  [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N) (𝒮 : InvariantDownwardFamily Γ Y)

theorem cls_uniq (hE : IntegralDuality.Elem) {q : ℕ} {f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (Rep.of ρ)) q} {x x'}
    (h : IsCls f x) (h' : IsCls f x') : x = x' :=
  ((hE.1 Γ (Γ × Y) Λ _ _ _ q).2.2.1 f f x x' h h').1.2 (by rw [sub_self]; exact Submodule.zero_mem _)

theorem dCo_cyc (q : ℕ) (c : cyc (relativeEquivariantCochains ρ S Γ 𝒮) q) :
    dCo _ _ _ q (swapArgumentsEquiv S ρ 𝒮 q ⟨c.1, c.2.1⟩) = 0 := by
  rw [← swapArgumentsEquiv_dif]
  have h0 : dif Λ q c.1 = 0 := c.2.2
  exact Subtype.ext (funext fun y => funext fun σ => show dif Λ q c.1 σ y = 0 by rw [h0]; rfl)

def clsOf (hE : IntegralDuality.Elem) (q : ℕ) (c : cyc (relativeEquivariantCochains ρ S Γ 𝒮) q) : Hcs 𝒮 (funRep S (Rep.of ρ)) q :=
  Classical.choose (((hE.1 Γ (Γ × Y) Λ _ _ _ q).1 _).1 (dCo_cyc ρ 𝒮 q c))

theorem clsOf_spec (hE : IntegralDuality.Elem) (q : ℕ) (c : cyc (relativeEquivariantCochains ρ S Γ 𝒮) q) :
    IsCls (swapArgumentsEquiv S ρ 𝒮 q ⟨c.1, c.2.1⟩) (clsOf ρ 𝒮 hE q c) :=
  Classical.choose_spec (((hE.1 Γ (Γ × Y) Λ _ _ _ q).1 _).1 (dCo_cyc ρ 𝒮 q c))

def cocycleToCompactSupport (hE : IntegralDuality.Elem) (q : ℕ) : cyc (relativeEquivariantCochains ρ S Γ 𝒮) q →ₗ[Λ] Hcs 𝒮 (funRep S (Rep.of ρ)) q where
  toFun := clsOf ρ 𝒮 hE q
  map_add' c c' := by
    have := ((hE.1 Γ (Γ × Y) Λ _ _ _ q).2.2.1 _ _ _ _ (clsOf_spec ρ 𝒮 hE q c) (clsOf_spec ρ 𝒮 hE q c')).2.1
    rw [← map_add] at this
    exact (cls_uniq ρ 𝒮 hE (clsOf_spec ρ 𝒮 hE q (c + c')) this)
  map_smul' t c := by
    have := ((hE.1 Γ (Γ × Y) Λ _ _ _ q).2.2.1 _ _ _ _ (clsOf_spec ρ 𝒮 hE q c) (clsOf_spec ρ 𝒮 hE q c)).2.2 t
    rw [← map_smul] at this
    exact (cls_uniq ρ 𝒮 hE (clsOf_spec ρ 𝒮 hE q (t • c)) this)

theorem cls_zero (hE : IntegralDuality.Elem) (q : ℕ) (c : cyc (relativeEquivariantCochains ρ S Γ 𝒮) q) :
    IsCls (0 : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (Rep.of ρ)) q) 0 := by
  have := ((hE.1 Γ (Γ × Y) Λ _ _ _ q).2.2.1 _ _ _ _ (clsOf_spec ρ 𝒮 hE q c) (clsOf_spec ρ 𝒮 hE q c)).2.2 0
  rwa [zero_smul, zero_smul] at this

end IntegralDuality.CocycleClassUniqueness

namespace IntegralDuality.CocycleClassUniqueness
open IntegralDuality.Top IntegralDuality.SwapEquivDifferential
variable {Γ Y S Λ N : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S]
  [CommRing Λ] [AddCommGroup N] [Module Λ N] (ρ : Representation Λ Γ N) (𝒮 : InvariantDownwardFamily Γ Y)

theorem swapArgumentsEquiv_mem_bdy_iff (q : ℕ) (c : relativeEquivariantCochains ρ S Γ 𝒮 q) :
    swapArgumentsEquiv S ρ 𝒮 q c ∈ boundary₂ _ _ _ q ↔ c.1 ∈ coboundaryFamily (relativeEquivariantCochains ρ S Γ 𝒮) q := by
  cases q with
  | zero =>
    show swapArgumentsEquiv S ρ 𝒮 0 c ∈ (⊥ : Submodule Λ _) ↔ c.1 ∈ (⊥ : Submodule Λ _)
    rw [Submodule.mem_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]
    exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  | succ q =>
    show swapArgumentsEquiv S ρ 𝒮 (q + 1) c ∈ LinearMap.range (dCo _ _ _ q) ↔ c.1 ∈ (relativeEquivariantCochains ρ S Γ 𝒮 q).map (dif Λ q)
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨((swapArgumentsEquiv S ρ 𝒮 q).symm g).1, ((swapArgumentsEquiv S ρ 𝒮 q).symm g).2, ?_⟩
      have := swapArgumentsEquiv_dif ρ 𝒮 q ((swapArgumentsEquiv S ρ 𝒮 q).symm g).2
      rw [LinearEquiv.apply_symm_apply, hg] at this
      exact congrArg Subtype.val ((swapArgumentsEquiv S ρ 𝒮 (q + 1)).injective this)
    · rintro ⟨b, hb, hbc⟩
      refine ⟨swapArgumentsEquiv S ρ 𝒮 q ⟨b, hb⟩, ?_⟩
      rw [← swapArgumentsEquiv_dif]
      congr 1
      exact Subtype.ext hbc

theorem ker_cocycleToCompactSupport (hE : IntegralDuality.Elem) (q : ℕ) :
    (coboundaryFamily (relativeEquivariantCochains ρ S Γ 𝒮) q).comap (cyc (relativeEquivariantCochains ρ S Γ 𝒮) q).subtype = LinearMap.ker (cocycleToCompactSupport ρ 𝒮 hE q) := by
  ext c
  rw [Submodule.mem_comap, LinearMap.mem_ker, Submodule.subtype_apply]
  have := ((hE.1 Γ (Γ × Y) Λ _ _ _ q).2.2.1 _ _ _ _ (clsOf_spec ρ 𝒮 hE q c) (cls_zero ρ 𝒮 hE q c)).1
  rw [sub_zero] at this
  show _ ↔ clsOf ρ 𝒮 hE q c = 0
  rw [this]
  exact (swapArgumentsEquiv_mem_bdy_iff ρ 𝒮 q ⟨c.1, c.2.1⟩).symm

theorem cocycleToCompactSupport_surjective (hE : IntegralDuality.Elem) (q : ℕ) : Function.Surjective (cocycleToCompactSupport (S := S) ρ 𝒮 hE q) := by
  intro x
  obtain ⟨f, hf⟩ := (hE.1 Γ (Γ × Y) Λ _ _ _ q).2.1 x
  have hdf := ((hE.1 Γ (Γ × Y) Λ _ _ _ q).1 f).2 ⟨x, hf⟩
  set b := (swapArgumentsEquiv S ρ 𝒮 q).symm f with hb
  have hsb : swapArgumentsEquiv S ρ 𝒮 q b = f := LinearEquiv.apply_symm_apply _ _
  have h0 : dif Λ q b.1 = 0 := by
    have := swapArgumentsEquiv_dif ρ 𝒮 q b.2
    rw [show (⟨b.1, b.2⟩ : relativeEquivariantCochains ρ S Γ 𝒮 q) = b from rfl, hsb, hdf, LinearEquiv.map_eq_zero_iff] at this
    exact congrArg Subtype.val this
  refine ⟨⟨b.1, b.2, h0⟩, ?_⟩
  refine (cls_uniq ρ 𝒮 hE (clsOf_spec ρ 𝒮 hE q _) ?_)
  show IsCls (swapArgumentsEquiv S ρ 𝒮 q b) x
  rw [hsb]; exact hf

def compactSupportCohomologyEquiv (hE : IntegralDuality.Elem) (q : ℕ) : FamilyCohomology (relativeEquivariantCochains ρ S Γ 𝒮) q ≃ₗ[Λ] Hcs 𝒮 (funRep S (Rep.of ρ)) q :=
  (Submodule.quotEquivOfEq _ _ (ker_cocycleToCompactSupport ρ 𝒮 hE q)).trans
    (LinearMap.quotKerEquivOfSurjective (cocycleToCompactSupport ρ 𝒮 hE q) (cocycleToCompactSupport_surjective ρ 𝒮 hE q))

theorem isCls_compactSupportCohomologyEquiv_hcl (hE : IntegralDuality.Elem) (q : ℕ) {c : AlexanderSpanierCochain₂ S (Γ × Y) N q} (hc : c ∈ cyc (relativeEquivariantCochains ρ S Γ 𝒮) q) :
    IsCls (swapArgumentsEquiv S ρ 𝒮 q ⟨c, hc.1⟩) (compactSupportCohomologyEquiv ρ 𝒮 hE q (hcl hc)) :=
  clsOf_spec ρ 𝒮 hE q ⟨c, hc⟩

end IntegralDuality.CocycleClassUniqueness
namespace IntegralDuality.OrbitSectionPullback
open IntegralDuality.Top IntegralDuality.RelativeEquivariantCohomologyEquiv IntegralDuality.SwapEquivDifferential IntegralDuality.CocycleClassUniqueness
variable {Γ Y S D Λ N : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] [MulAction Γ D]
  [CommRing Λ] [AddCommGroup N] [Module Λ N] {ρ : Representation Λ Γ N} {𝒮 : InvariantDownwardFamily Γ Y}

def orbitProdMap (x₀ : D) : S → Γ × Y → D × Y := fun _ z => (z.1 • x₀, z.2)
def sectionProdMap (s : S × D → Γ) : S → D × Y → Γ × Y := fun σ z => (s (σ, z.1), z.2)

theorem eqm_orbU (x₀ : D) : IsEquivariantLinePreserving Γ Y (orbitProdMap (Γ := Γ) (S := S) (Y := Y) x₀) :=
  ⟨fun γ _ z => Prod.ext (mul_smul γ z.1 x₀) rfl, fun _ _ => rfl⟩

theorem eqm_secV {s : S × D → Γ} (hs : ∀ (γ : Γ) p, s (γ • p) = γ * s p) : IsEquivariantLinePreserving Γ Y (sectionProdMap (Y := Y) s) :=
  ⟨fun γ σ z => Prod.ext (hs γ (σ, z.1)) rfl, fun _ _ => rfl⟩

theorem pullback_swapArgumentsEquiv_kop (x₀ : D) (φ : S → S → Module.End Λ N) (G : funRep S (Rep.of ρ) ⟶ funRep S (Rep.of ρ))
    (hG : IsFunctionKernelMap φ G) (q : ℕ) {f : AlexanderSpanierCochain₂ S (D × Y) N q} (hf : pmap Λ (orbitProdMap x₀) q f ∈ relativeEquivariantCochains ρ S Γ 𝒮 q)
    (hf' : pmap Λ (orbitProdMap x₀) q (kernelOp φ f) ∈ relativeEquivariantCochains ρ S Γ 𝒮 q) :
    (Mor.ofLe (𝒜 := (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y)) (ℬ := 𝒮) (fun _ h => h) fun _ _ h => h).fr.pull G q
      (swapArgumentsEquiv S ρ 𝒮 q ⟨_, hf⟩) = swapArgumentsEquiv S ρ 𝒮 q ⟨_, hf'⟩ := by
  refine Subtype.ext (funext fun y => funext fun σ => ?_)
  have h1 := congrFun (Mor.pull_val (Mor.ofLe (𝒜 := (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y)) (ℬ := 𝒮) (fun _ h => h) fun _ _ h => h).fr
    G q (swapArgumentsEquiv S ρ 𝒮 q ⟨_, hf⟩) y) σ
  rw [if_pos (show (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr.mem (Set.range y) from trivial)] at h1
  exact h1.trans (hG _ σ)

theorem isCls_of_eq {T : Type} [CommRing T] {𝒜 ℬ : InvariantDownwardFamily Γ (Γ × Y)} {M : Rep.{0} T Γ} {q : ℕ}
    {F F' : coch 𝒜 ℬ M q} {x} (h : IsCls F x) (e : F = F') : IsCls F' x := e ▸ h

end IntegralDuality.OrbitSectionPullback
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsSec)
open ArithmeticGroupCohomology (funRep)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.Top
open IntegralDuality.RelativeEquivariantCohomologyEquiv IntegralDuality.SwapEquivDifferential IntegralDuality.CocycleClassUniqueness IntegralDuality.OrbitSectionPullback

theorem brg_of_alg_elem (hAl : Alg) (hE : IntegralDuality.Elem) : RelativeCohomologyComparison := by
  intro Γ Y S Λ N _ _ _ _ _ _ 𝒮 n X ρ q
  obtain ⟨e⟩ := X.nice.cell
  obtain ⟨s, hs⟩ := ArithmeticGroupCohomology.Top.secEx S X.D Γ n X.nice
  let x₀ : X.D := e.symm 0
  have hu := eqm_orbU (Γ := Γ) (S := S) (Y := Y) x₀
  have hv := eqm_secV (Y := Y) hs.1
  refine ⟨(hEqv ρ 𝒮 hAl (orbitProdMap x₀) (sectionProdMap s) hu hv q).trans (compactSupportCohomologyEquiv ρ 𝒮 hE q), ?_⟩
  intro φ G _ hG f f' hf hf' hff'
  subst hff'
  have h1 := isCls_compactSupportCohomologyEquiv_hcl ρ 𝒮 hE q (cycMap ρ 𝒮 hAl (orbitProdMap x₀) hu q ⟨f, hf⟩).2
  have h2 := isCls_compactSupportCohomologyEquiv_hcl ρ 𝒮 hE q (cycMap ρ 𝒮 hAl (orbitProdMap x₀) hu q ⟨_, hf'⟩).2
  have h3 := hE.2 Γ Γ (Γ × Y) (Γ × Y) Λ _ _ _ _ _ _
    (Mor.ofLe (𝒜 := (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y)) (ℬ := 𝒮) (fun _ h => h) fun _ _ h => h).fr G q _ _ h1
  have h4 := pullback_swapArgumentsEquiv_kop (𝒮 := 𝒮) x₀ φ G hG q (cycMap ρ 𝒮 hAl (orbitProdMap x₀) hu q ⟨f, hf⟩).2.1
    (cycMap ρ 𝒮 hAl (orbitProdMap x₀) hu q ⟨_, hf'⟩).2.1
  exact cls_uniq ρ 𝒮 hE h2 (isCls_of_eq h3 h4)

end IntegralDuality.Top
end
end
