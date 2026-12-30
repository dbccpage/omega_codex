import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.StarShapedExhaustion
import Gln.Functoriality.SmallRank.Topology.CompactSupportCohomology.Vanishing
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.QuotientCoinvariants
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.ClosureProperties
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.MayerVietorisStep
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.FiniteKernels
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.DirectedQuasiIsomorphisms
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.TorsionCoefficients
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.UniversalCoefficients
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.CochainAnnihilation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.CupProductLeibniz
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc StarHull)
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
noncomputable section
namespace IntegralDuality.SquareZeroAcyclicity
def opMod (N : Type) [AddCommGroup N] : Module ℤᵐᵒᵖ N := Module.compHom N (RingEquiv.toOpposite ℤ).symm.toRingHom
attribute [local instance] opMod
theorem opCen (N : Type) [AddCommGroup N] : IsCentralScalar ℤ N := ⟨fun _ _ => rfl⟩
attribute [local instance] opCen
abbrev SqRing (N : Type) [AddCommGroup N] : Type := TrivSqZeroExt ℤ N
instance sqRing (N : Type) [AddCommGroup N] : CommRing (SqRing N) := TrivSqZeroExt.commRing

variable {S D Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] {q : ℕ}

def incl (f : AlexanderSpanierCochain₂ S D N q) : AlexanderSpanierCochain₂ S D (SqRing N) q := fun σ x => TrivSqZeroExt.inr (f σ x)
def proj (g : AlexanderSpanierCochain₂ S D (SqRing N) q) : AlexanderSpanierCochain₂ S D N q := fun σ x => (g σ x).snd

theorem sgn_ring (i : ℕ) (y : SqRing N) : (-1 : SqRing N) ^ i * y = ((-1 : ℤ) ^ i) • y := by
  rw [show ((-1 : SqRing N) ^ i) = (((-1 : ℤ) ^ i : ℤ) : SqRing N) by push_cast; rfl, ← zsmul_eq_mul]

theorem sgn_mod (i : ℕ) (n : N) : (-1 : Λ) ^ i • n = ((-1 : ℤ) ^ i) • n := by
  rw [show ((-1 : Λ) ^ i) = (((-1 : ℤ) ^ i : ℤ) : Λ) by push_cast; rfl, Int.cast_smul_eq_zsmul]

theorem sqRing_snd_zsmul (z : ℤ) (y : SqRing N) : (z • y).snd = z • y.snd := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k _ => simp [add_smul]
  | pred k _ => simp [sub_smul]

theorem sqRing_fst_zsmul (z : ℤ) (y : SqRing N) : (z • y).fst = z • y.fst := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k _ => simp [add_smul]; ring
  | pred k _ => simp [sub_smul]; ring

theorem proj_dif (g : AlexanderSpanierCochain₂ S D (SqRing N) q) : proj (ArithmeticGroupCohomology.Top.dif q g) = IntegralDuality.Top.dif Λ q (proj g) := by
  funext σ x
  simp only [proj, ArithmeticGroupCohomology.Top.dif, IntegralDuality.Top.dif, LinearMap.coe_mk, AddHom.coe_mk]
  rw [TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sgn_mod (Λ := Λ), sgn_ring, sqRing_snd_zsmul]

theorem proj_incl (f : AlexanderSpanierCochain₂ S D N q) : proj (incl f) = f := rfl

theorem incl_inj {f f' : AlexanderSpanierCochain₂ S D N q} (h : incl f = incl f') : f = f' := by
  rw [← proj_incl f, h, proj_incl]

theorem dif_incl (f : AlexanderSpanierCochain₂ S D N q) : ArithmeticGroupCohomology.Top.dif q (incl f) = incl (IntegralDuality.Top.dif Λ q f) := by
  funext σ x
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [incl, ArithmeticGroupCohomology.Top.dif, LinearMap.coe_mk, AddHom.coe_mk]
    rw [TrivSqZeroExt.fst_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [sgn_ring, sqRing_fst_zsmul]
    simp
  · exact congrFun (congrFun (proj_dif (Λ := Λ) (incl f)) σ) x

theorem incl_zero : incl (0 : AlexanderSpanierCochain₂ S D N q) = 0 := by
  funext σ x; simp [incl]

variable [TopologicalSpace D]

theorem van_incl {U : Set (S × D)} {f : AlexanderSpanierCochain₂ S D N q} (h : f ∈ IntegralDuality.Top.van Λ N U q) :
    incl f ∈ ArithmeticGroupCohomology.Top.van (SqRing N) U q := fun p hp =>
  (h p hp).mono fun x hx => by simp [incl, hx]

theorem van_proj {U : Set (S × D)} {g : AlexanderSpanierCochain₂ S D (SqRing N) q} (h : g ∈ ArithmeticGroupCohomology.Top.van (SqRing N) U q) :
    proj g ∈ IntegralDuality.Top.van Λ N U q := fun p hp =>
  (h p hp).mono fun x hx => by simp [proj, hx]

theorem vanishing_antitone {U V : Set (S × D)} (h : U ⊆ V) : IntegralDuality.Top.van Λ N V q ≤ IntegralDuality.Top.van Λ N U q :=
  fun _ hf p hp => hf p (h hp)

theorem lift {P : IntegralDuality.Top.Fam Λ S D N} {Q : ArithmeticGroupCohomology.Top.Fam S D (SqRing N)}
    (hPQ : ∀ q f, f ∈ P q → incl f ∈ Q q) (hQP : ∀ q g, g ∈ Q q → proj g ∈ P q) {f : AlexanderSpanierCochain₂ S D N q}
    (hf : f ∈ IntegralDuality.Top.cyc P q) (hE : incl f ∈ ArithmeticGroupCohomology.Top.cyc Q q → incl f ∈ ArithmeticGroupCohomology.Top.coboundaryFamily₂ Q q) : f ∈ IntegralDuality.Top.coboundaryFamily P q := by
  obtain ⟨hP, hk⟩ := hf
  have hk' : IntegralDuality.Top.dif Λ q f = 0 := LinearMap.mem_ker.1 hk
  have h := hE ⟨hPQ q f hP, LinearMap.mem_ker.2 (by rw [dif_incl (Λ := Λ), hk', incl_zero])⟩
  cases q with
  | zero =>
    have h0 : incl f = incl (0 : AlexanderSpanierCochain₂ S D N 0) := by rw [incl_zero]; exact (Submodule.mem_bot _).1 h
    rw [incl_inj h0]; exact zero_mem _
  | succ m =>
    obtain ⟨g, hg, hdg⟩ := Submodule.mem_map.1 h
    refine Submodule.mem_map.2 ⟨proj g, hQP m g hg, ?_⟩
    rw [← proj_dif (Λ := Λ), hdg, proj_incl]

theorem mem_sup {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {U : Set (S × D)}
    (P : Set (S × D) → Submodule R M) (hP : ∀ C C', C ⊆ C' → P C ≤ P C') {x : M} :
    x ∈ (⨆ C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}, P C) ↔ ∃ C, (Cpc C ∧ C ⊆ U) ∧ x ∈ P C := by
  constructor
  · intro hx
    exact ModularityOverCMFields.CompactSupportGluing.mem_bsup (Λ := R) {C : Set (S × D) | Cpc C ∧ C ⊆ U} P
      ⟨∅, ModularityOverCMFields.CompactSupportGluing.compactSupportSet_empty, Set.empty_subset _⟩ (fun a ha b hb =>
        ⟨a ∪ b, ⟨ModularityOverCMFields.CompactSupportGluing.compactSupportSet_union ha.1 hb.1, Set.union_subset ha.2 hb.2⟩,
          hP _ _ Set.subset_union_left, hP _ _ Set.subset_union_right⟩) hx
  · rintro ⟨C, hC, h⟩
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}) => P C) C hC le_rfl) h

theorem acyc' : IntegralDuality.Top.Acyc := by
  intro S D Λ N _ _ _ _ _ _ _ U hU hne hst q f hf
  exact lift (Q := ArithmeticGroupCohomology.Top.van (SqRing N) U) (fun _ _ h => van_incl h) (fun _ _ h => van_proj h) hf
    fun h => ArithmeticGroupCohomology.Top.acyc S D (SqRing N) U hU hne hst q h

theorem hcTop' : IntegralDuality.Top.HcTop := by
  intro S D Λ N _ _ _ _ n hn U hU q hq c hc
  refine lift (P := IntegralDuality.Top.cpU Λ N U)
    (Q := fun q => ⨆ C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}, ArithmeticGroupCohomology.Top.van (SqRing N) Cᶜ q) ?_ ?_ hc
    fun h => ArithmeticGroupCohomology.Top.hcTop ArithmeticGroupCohomology.Top.box ArithmeticGroupCohomology.Top.acyc S D (SqRing N) n hn U hU q hq h
  · intro m f hf
    obtain ⟨C, hC, hv⟩ := (mem_sup (fun C => IntegralDuality.Top.van Λ N Cᶜ m)
      (fun _ _ h => vanishing_antitone (Set.compl_subset_compl.2 h))).1 hf
    exact (mem_sup _ (fun _ _ h => ModularityOverCMFields.CompactSupportGluing.van_anti (Set.compl_subset_compl.2 h) m)).2 ⟨C, hC, van_incl hv⟩
  · intro m g hg
    obtain ⟨C, hC, hv⟩ := (mem_sup _ (fun _ _ h => ModularityOverCMFields.CompactSupportGluing.van_anti (Set.compl_subset_compl.2 h) m)).1 hg
    exact (mem_sup (fun C => IntegralDuality.Top.van Λ N Cᶜ m)
      (fun _ _ h => vanishing_antitone (Set.compl_subset_compl.2 h))).2 ⟨C, hC, van_proj hv⟩

end IntegralDuality.SquareZeroAcyclicity
end
end
section
open Topology Filter IntegralDuality.Top
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc StarHull)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.FibreIntegration
variable {S D Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] {q : ℕ}

theorem mem_bsup {M ι : Type} [AddCommGroup M] [Module Λ M] (A : Set ι) (P : ι → Submodule Λ M)
    (hne : A.Nonempty) (hd : ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, P a ≤ P c ∧ P b ≤ P c) {x : M}
    (hx : x ∈ ⨆ a ∈ A, P a) : ∃ a ∈ A, x ∈ P a := by
  rw [iSup_subtype'] at hx
  have : Nonempty A := hne.to_subtype
  obtain ⟨a, ha⟩ := (Submodule.mem_iSup_of_directed _ (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨c, hc, h1, h2⟩ := hd a ha b hb
    exact ⟨⟨c, hc⟩, h1, h2⟩)).1 hx
  exact ⟨a, a.2, ha⟩

theorem van_anti {U V : Set (S × D)} (h : U ⊆ V) (q : ℕ) : van Λ N V q ≤ van Λ N U q :=
  fun _ hf p hp => hf p (h hp)

theorem compactSupportCondition_empty : Cpc (∅ : Set (S × D)) := ⟨by simp, fun _ => by simp⟩

theorem compactSupportCondition_union {C C' : Set (S × D)} (h : Cpc C) (h' : Cpc C') : Cpc (C ∪ C') :=
  ⟨by rw [Set.image_union]; exact h.1.union h'.1, fun σ => (h.2 σ).union (h'.2 σ)⟩

theorem mem_compactSupport_iff {c : AlexanderSpanierCochain₂ S D N q} : c ∈ compactSupportCochains₃ S D Λ N q ↔ ∃ C : Set (S × D), Cpc C ∧ c ∈ van Λ N Cᶜ q := by
  constructor
  · intro hc
    exact mem_bsup {C : Set (S × D) | Cpc C} (fun C => van Λ N Cᶜ q) ⟨∅, compactSupportCondition_empty⟩
      (fun a ha b hb => ⟨a ∪ b, compactSupportCondition_union ha hb,
        van_anti (Set.compl_subset_compl.2 Set.subset_union_left) q,
        van_anti (Set.compl_subset_compl.2 Set.subset_union_right) q⟩) hc
  · rintro ⟨C, hC, h⟩
    exact (le_iSup₂_of_le (f := fun (C : Set (S × D)) (_ : C ∈ {C : Set (S × D) | Cpc C}) => van Λ N Cᶜ q)
      C hC le_rfl) h

theorem vanishing_compl_mono {K K' : Set D} (h : K' ⊆ K) (q : ℕ) : cellVanishingCochains Λ N K'ᶜ q ≤ cellVanishingCochains Λ N Kᶜ q :=
  fun _ hf p hp => hf p fun hm => hp (h hm)

theorem mem_compact_univ_iff {c : AlexanderSpanierCochain₂ Unit D N q} :
    c ∈ cellCompactCochains Λ N (Set.univ : Set D) q ↔ ∃ K : Set D, IsCompact K ∧ c ∈ cellVanishingCochains Λ N Kᶜ q := by
  constructor
  · intro hc
    obtain ⟨K, hK, h⟩ := mem_bsup {C : Set D | IsCompact C ∧ C ⊆ Set.univ} (fun C => cellVanishingCochains Λ N Cᶜ q)
      ⟨∅, isCompact_empty, Set.empty_subset _⟩
      (fun a ha b hb => ⟨a ∪ b, ⟨ha.1.union hb.1, Set.subset_univ _⟩,
        vanishing_compl_mono Set.subset_union_left q, vanishing_compl_mono Set.subset_union_right q⟩) hc
    exact ⟨K, hK.1, h⟩
  · rintro ⟨K, hK, h⟩
    exact (le_iSup₂_of_le (f := fun (C : Set D) (_ : C ∈ {C : Set D | IsCompact C ∧ C ⊆ Set.univ}) =>
      cellVanishingCochains Λ N Cᶜ q) K ⟨hK, Set.subset_univ _⟩ le_rfl) h

def fibre (c : AlexanderSpanierCochain₂ S D N q) (σ : S) : AlexanderSpanierCochain₂ Unit D N q := fun _ => c σ

theorem fibre_cpt {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) (σ : S) : fibre c σ ∈ cellCompactCochains Λ N (Set.univ : Set D) q := by
  obtain ⟨C, hC, h⟩ := mem_compactSupport_iff.1 hc
  exact mem_compact_univ_iff.2 ⟨{x | (σ, x) ∈ C}, hC.2 σ, fun p hp => h (σ, p.2) hp⟩

theorem fibre_ker {c : AlexanderSpanierCochain₂ S D N q} (hc : dif Λ q c = 0) (σ : S) : dif Λ q (fibre c σ) = 0 := by
  funext _ x
  exact congrFun (congrFun hc σ) x

theorem fibre_cyc {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ cyc (compactSupportCochains₃ S D Λ N) q) (σ : S) :
    fibre c σ ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) q :=
  ⟨fibre_cpt hc.1 σ, LinearMap.mem_ker.2 (fibre_ker (LinearMap.mem_ker.1 hc.2) σ)⟩

theorem fibre_van {c : AlexanderSpanierCochain₂ S D N q} {C : Set (S × D)} (h : c ∈ van Λ N Cᶜ q) {σ : S} (hσ : σ ∉ Prod.fst '' C) :
    fibre c σ ∈ cellVanishingCochains Λ N (Set.univ : Set D) q :=
  fun p _ => h (σ, p.2) fun hm => hσ ⟨_, hm, rfl⟩

theorem dif_congr {S' : Type} {c : AlexanderSpanierCochain₂ S D N q} {c' : AlexanderSpanierCochain₂ S' D N q} {σ : S} {σ' : S'} (h : c σ = c' σ') :
    dif Λ q c σ = dif Λ q c' σ' := by
  funext x
  simp [dif, h]

theorem exact_vanishing_univ (hA : Acyc) {n : ℕ} (e : D ≃ₜ (Fin n → ℝ)) :
    IsExactFamily (van Λ N (Set.univ : Set (S × D))) := by
  have : T2Space D := e.isEmbedding.t2Space
  have : LocallyCompactSpace D := e.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology D := e.isEmbedding.secondCountableTopology
  refine hA S D Λ N Set.univ (fun _ => by simp) (fun _ => ⟨e.symm 0, trivial⟩) fun σ C hC _ => ?_
  obtain ⟨R, hR, hs⟩ := (hC.image e.continuous).isBounded.subset_closedBall_lt 0 (0 : Fin n → ℝ)
  have him : e '' (e ⁻¹' Metric.closedBall 0 R) = Metric.closedBall 0 R :=
    Set.image_preimage_eq _ e.surjective
  refine ⟨e ⁻¹' Metric.closedBall 0 R, ?_, fun x hx => hs ⟨x, hx, rfl⟩, fun _ _ => trivial, n, e,
    e.isEmbedding, e.symm 0, ?_, fun y hy => ?_⟩
  · rw [← e.image_symm]
    exact (isCompact_closedBall 0 R).image e.symm.continuous
  · simp [hR.le]
  · rw [him]
    exact (convex_closedBall 0 R).segment_subset (by simp [hR.le]) hy

theorem glue (hE : IsExactFamily (van Λ N (Set.univ : Set (S × D)))) {c : AlexanderSpanierCochain₂ S D N q}
    (hc : c ∈ cyc (compactSupportCochains₃ S D Λ N) q)
    (hb : ∀ σ, fibre c σ ∈ coboundaryFamily (cellCompactCochains Λ N (Set.univ : Set D)) q) : c ∈ coboundaryFamily (compactSupportCochains₃ S D Λ N) q := by
  cases q with
  | zero =>
    have : c = 0 := by
      funext σ
      exact congrFun (show fibre c σ = 0 from hb σ) ()
    rw [this]; exact zero_mem _
  | succ q =>
    obtain ⟨C, hC, hv⟩ := mem_compactSupport_iff.1 hc.1
    have hker : dif Λ (q + 1) c = 0 := LinearMap.mem_ker.1 hc.2
    set F : Set S := Prod.fst '' C with hF
    let c' : AlexanderSpanierCochain₂ S D N (q + 1) := fun σ => if σ ∈ F then 0 else c σ
    have hc' : c' ∈ cyc (van Λ N (Set.univ : Set (S × D))) (q + 1) := by
      refine ⟨fun p _ => ?_, LinearMap.mem_ker.2 ?_⟩
      · by_cases hp : p.1 ∈ F
        · simp [c', hp]
        · simpa [c', hp] using hv p fun hm => hp ⟨_, hm, rfl⟩
      · funext σ
        by_cases hσ : σ ∈ F
        · have : c' σ = (0 : AlexanderSpanierCochain₂ S D N (q + 1)) σ := by simp [c', hσ]
          rw [dif_congr this, map_zero]
        · have : c' σ = c σ := by simp [c', hσ]
          rw [dif_congr this, hker]
    obtain ⟨b', hb', hdb'⟩ := hE (q + 1) hc'
    have hb2 : ∀ σ, ∃ B : AlexanderSpanierCochain₂ Unit D N q, ∃ K : Set D, IsCompact K ∧ B ∈ cellVanishingCochains Λ N Kᶜ q ∧ dif Λ q B = fibre c σ := by
      intro σ
      obtain ⟨B, hB, h⟩ := hb σ
      obtain ⟨K, hK, hBK⟩ := mem_compact_univ_iff.1 hB
      exact ⟨B, K, hK, hBK, h⟩
    choose B K hK hBK hdB using hb2
    let b : AlexanderSpanierCochain₂ S D N q := fun σ => if σ ∈ F then B σ () else b' σ
    refine ⟨b, mem_compactSupport_iff.2 ⟨{p | p.1 ∈ F ∧ p.2 ∈ K p.1}, ⟨hC.1.subset ?_, fun σ => ?_⟩, fun p hp => ?_⟩, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hp.1
    · by_cases hσ : σ ∈ F
      · simpa [hσ] using hK σ
      · simp [hσ]
    · by_cases h : p.1 ∈ F
      · have : p.2 ∉ K p.1 := fun hm => hp ⟨h, hm⟩
        simpa [b, h] using hBK p.1 ((), p.2) this
      · simpa [b, h] using hb' p trivial
    · funext σ
      by_cases hσ : σ ∈ F
      · have : b σ = B σ () := by simp [b, hσ]
        rw [dif_congr this]
        exact congrFun (hdB σ) ()
      · have : b σ = b' σ := by simp [b, hσ]
        rw [dif_congr this, hdb']
        simp [c', hσ]


theorem fibreIntegral_eq {n : ℕ} {I₀ : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n →ₗ[Λ] N} {c : AlexanderSpanierCochain₂ S D N n} {σ : S}
    (h : fibre c σ ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n) : fiberIntegral I₀ c σ = I₀ ⟨fibre c σ, h⟩ := dif_pos h


theorem fib_of (hA : Acyc) : Fib := by
  intro S D Λ N _ _ _ _ n e I₀ hO
  have hE : IsExactFamily (van Λ N (Set.univ : Set (S × D))) := exact_vanishing_univ hA e
  refine ⟨fun q hq c hc => glue hE hc fun σ => hO.other _ (Or.inl rfl) q hq (fibre_cyc hc σ),
    fun c hc h0 => glue hE hc fun σ => ?_, fun σ v => ?_, fun c hc => ?_⟩
  · have h := fibre_cyc hc σ
    exact hO.inj _ (Or.inl rfl) _ h h.1 (by rw [← fibreIntegral_eq h]; exact h0 σ)
  · classical
    obtain ⟨c₀, hc₀, hm, hI⟩ := hO.sur _ (Or.inl rfl) v
    obtain ⟨K, hK, hv⟩ := mem_compact_univ_iff.1 (hc₀.1)
    let c : AlexanderSpanierCochain₂ S D N n := fun τ => if τ = σ then c₀ () else 0
    have hf : fibre c σ = c₀ := by
      funext u
      simp [fibre, c]
    have hcc : c ∈ cyc (compactSupportCochains₃ S D Λ N) n := by
      refine ⟨mem_compactSupport_iff.2 ⟨{p | p.1 = σ ∧ p.2 ∈ K}, ⟨(Set.finite_singleton σ).subset ?_, fun τ => ?_⟩,
        fun p hp => ?_⟩, LinearMap.mem_ker.2 ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact hp.1
      · by_cases h : τ = σ
        · simpa [h] using hK
        · simp [h]
      · by_cases h : p.1 = σ
        · have hn : p.2 ∉ K := fun hm => hp ⟨h, hm⟩
          simpa [c, h] using hv ((), p.2) hn
        · simp [c, h]
      · funext τ
        by_cases h : τ = σ
        · rw [h]
          have : dif Λ n (fibre c σ) = 0 := by
            rw [hf]
            exact LinearMap.mem_ker.1 hc₀.2
          exact congrFun this ()
        · have : c τ = (0 : AlexanderSpanierCochain₂ S D N n) τ := by simp [c, h]
          rw [dif_congr this, map_zero]
    refine ⟨c, hcc, ?_, fun τ hτ => by simp [c, hτ]⟩
    rw [fibreIntegral_eq (fibre_cyc hcc σ)]
    have : (⟨fibre c σ, fibre_cyc hcc σ⟩ : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n) = ⟨c₀, hc₀⟩ := Subtype.ext hf
    rw [this]
    exact hI
  · obtain ⟨C, hC, hv⟩ := mem_compactSupport_iff.1 hc.1
    refine hC.1.subset fun σ hσ => ?_
    by_contra hn
    apply hσ
    have h := fibre_cyc hc σ
    rw [fibreIntegral_eq h]
    exact hO.vanish _ h (fibre_van hv hn)

end IntegralDuality.FibreIntegration
end
end
section
namespace IntegralDuality.Top

theorem acyc : Acyc := IntegralDuality.SquareZeroAcyclicity.acyc'

theorem hcTop : HcTop := IntegralDuality.SquareZeroAcyclicity.hcTop'

theorem fib : Fib := IntegralDuality.FibreIntegration.fib_of acyc

end IntegralDuality.Top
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
variable {Λ Γ : Type} [CommRing Λ] [Group Γ]

theorem hom_sub (X : Rep.{0} Λ Γ) [Subsingleton X.V] (j : ℕ) : Subsingleton (groupHomology X j) := by
  have h : Limits.IsZero ((inhomogeneousChains X).X j) := by
    apply ModuleCat.isZero_of_subsingleton _
  exact ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂ _ h)

variable {X : ShortComplex (Rep.{0} Λ Γ)} (hX : X.ShortExact)

def Lmap : groupHomology X.X₃ 1 →ₗ[Λ] X.X₁.ρ.Coinvariants :=
  (h0e X.X₁).toLinearMap ∘ₗ (δ hX 1 0 rfl).hom

theorem Lmap_inj (h1 : Subsingleton (groupHomology X.X₂ 1)) : Function.Injective (Lmap hX) :=
  (h0e X.X₁).injective.comp (delta_one_zero_injective hX h1)

theorem Lmap_range (y : X.X₁.ρ.Coinvariants) :
    Representation.Coinvariants.map X.X₁.ρ X.X₂.ρ X.f.hom y = 0 ↔ ∃ x, Lmap hX x = y := by
  constructor
  · intro hy
    have h1 : (map (MonoidHom.id Γ) X.f 0).hom ((h0e X.X₁).symm y) = 0 := by
      rw [h0e_symm_naturality, hy, map_zero]
    obtain ⟨x, hx⟩ := exists_delta_one_zero_eq hX _ h1
    exact ⟨x, by simp [Lmap, hx]⟩
  · rintro ⟨x, rfl⟩
    have h1 := map_delta_one_zero hX x
    have h2 := h0e_naturality X.f ((δ hX 1 0 rfl).hom x)
    rw [h1, map_zero] at h2
    exact h2.symm

theorem Lmap_nat (m : X ⟶ X) (x : groupHomology X.X₃ 1) :
    Lmap hX ((map (MonoidHom.id Γ) m.τ₃ 1).hom x) =
      Representation.Coinvariants.map X.X₁.ρ X.X₁.ρ m.τ₁.hom (Lmap hX x) := by
  simp only [Lmap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [d_nat hX hX m 1 0 rfl x, h0e_naturality]

end abs

variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
  {ρ : Representation Λ Γ N}
variable {n : ℕ} (d : Dat S D ρ n)

theorem subsingleton_groupHomology_coboundaryQuotientRep (q : ℕ) (hq : q ≤ n) (j : ℕ) (hj : q ≤ j) : Subsingleton (groupHomology (CoboundaryQuotientRep d q) j) := by
  induction q generalizing j with
  | zero =>
    haveI : Subsingleton (CoboundaryQuotientRep d 0).V := by
      constructor
      intro x y
      obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective x
      obtain ⟨c', hc', rfl⟩ := quotientRepMk_surjective y
      exact (quotientClass_eq_iff_sub_mem _ _).2 (Submodule.sub_mem _ hc hc')
    exact hom_sub _ j
  | succ q ih =>
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact subsingleton_groupHomology_succ_of_shortExact (coboundarySequence_shortExact d (by omega : q ≠ n)) i (d.acC q (i + 1) (by omega)) (ih (by omega) i (by omega))

include d in
theorem subsingleton_groupHomology_finsupp_of_lt (r : ℕ) (hr : n < r) : Subsingleton (groupHomology (Rep.of (finRho S ρ)) r) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  exact subsingleton_groupHomology_succ_of_shortExact (seA_shortExact d) j (d.acZ n le_rfl (j + 1) (by omega)) (subsingleton_groupHomology_coboundaryQuotientRep d n le_rfl j (by omega))

theorem coinvariant_class_kernelOp {φ : S → S → Module.End Λ N} (hφ : IsKer ρ φ) {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) :
    cB d (kernelOp φ c) (kernelOp_mem_compactSupport φ hφ.row hφ.col hc) =
      Representation.Coinvariants.map _ _ (kB d hφ (q + 1)).hom (cB d c hc) :=
  congrArg _ (quotientRepMk_congr (kernelOp_differential φ hφ.row d.al c).symm _ _)

include d in
theorem average_kernelOp {φ : S → S → Module.End Λ N} (hφ : IsKer ρ φ) {q : ℕ} {c z : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q)
    (h : d.av q c - z ∈ ng (S := S) (D := D) ρ q) :
    d.av q (kernelOp φ c) - kernelOp φ z ∈ ng (S := S) (D := D) ρ q := by
  have h1 := d.avNat q φ hφ c hc
  have h2 := kernelOp_mem_negligible hφ h
  rw [← kernelOpLinear_apply φ hφ.row, map_sub, kernelOpLinear_apply, kernelOpLinear_apply] at h2
  convert Submodule.add_mem _ h1 h2 using 1
  abel

theorem base {M : Type} [AddCommGroup M] [Module Λ M] {p : ℕ} (hp : p ≠ n)
    (L : M →ₗ[Λ] (CoboundaryQuotientRep d (p + 1)).ρ.Coinvariants) (hi : Function.Injective L)
    (hr : ∀ y, y ∈ CoboundaryCoinvariantsKernel d (p + 1) ↔ ∃ x, L x = y) :
    ∃ e : M ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p, ∀ (φ : S → S → Module.End Λ N) (hφ : IsKer ρ φ) (f : M →ₗ[Λ] M),
      (∀ x, L (f x) = Representation.Coinvariants.map _ _ (kB d hφ (p + 1)).hom (L x)) →
      ∀ x z hz z' hz', z' = kernelOp φ z → e x = hmk z hz → e (f x) = hmk z' hz' := by
  obtain ⟨e₁, he₁⟩ := T1 d hp
  let L' : M →ₗ[Λ] CoboundaryCoinvariantsKernel d (p + 1) := L.codRestrict _ fun x => (hr _).2 ⟨x, rfl⟩
  have hb : Function.Bijective L' := by
    refine ⟨fun a b h => hi (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := (hr y.1).1 y.2
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨(LinearEquiv.ofBijective L' hb).trans e₁.symm, ?_⟩
  intro φ hφ f hf x z hz z' hz' hzz he
  subst hzz
  obtain ⟨c, hc, h⟩ := d.avSur p z hz.1
  have e1 : e₁ (hmk z hz) = L' x := by
    rw [← he]; simp
  have e2 : L x = cB d c hc := by
    rw [← he₁ c hc z hz h, e1]; rfl
  have e3 := he₁ _ (kernelOp_mem_compactSupport φ hφ.row hφ.col hc) _ hz' (average_kernelOp d hφ hc h)
  simp only [LinearEquiv.trans_apply]
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [e3, coinvariant_class_kernelOp d hφ hc, ← e2, ← hf]
  rfl

def IsNaturalCoboundaryIso {q j p : ℕ} (e : groupHomology (CoboundaryQuotientRep d q) j ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p) : Prop :=
  ∀ (φ : S → S → Module.End Λ N) (hφ : IsKer ρ φ) x z hz z' hz', z' = kernelOp φ z → e x = hmk z hz →
    e ((map (MonoidHom.id Γ) (kB d hφ q) j).hom x) = hmk z' hz'

theorem W (j : ℕ) : ∀ m, m + (j + 1) + 1 ≤ n → ∃ e : groupHomology (CoboundaryQuotientRep d (m + (j + 1) + 1)) (j + 1) ≃ₗ[Λ]
    FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) m, IsNaturalCoboundaryIso d e := by
  induction j with
  | zero =>
    intro m hm
    have hX := coboundarySequence_shortExact d (q := m + 1) (by omega)
    obtain ⟨e, he⟩ := base d (p := m) (by omega) (Lmap hX) (Lmap_inj hX (d.acC (m + 1) 1 one_pos))
      (fun y => Lmap_range hX y)
    refine ⟨e, fun φ hφ x z hz z' hz' hzz hx => ?_⟩
    exact he φ hφ _ (fun x => Lmap_nat hX (kernelOnCoboundarySeq d hφ (m + 1)) x) x z hz z' hz' hzz hx
  | succ j ih =>
    intro m hm
    obtain ⟨e', he'⟩ := ih m (by omega)
    have hX := coboundarySequence_shortExact d (q := m + (j + 1) + 1) (by omega)
    have hb := delta_bijective_of_subsingleton hX (j + 1) (d.acC _ (j + 2) (by omega)) (d.acC _ (j + 1) (by omega))
    refine ⟨(LinearEquiv.ofBijective _ hb).trans e', fun φ hφ x z hz z' hz' hzz hx => ?_⟩
    have e1 := d_nat hX hX (kernelOnCoboundarySeq d hφ (m + (j + 1) + 1)) (j + 2) (j + 1) rfl x
    have hx' : e' ((δ hX (j + 2) (j + 1) rfl).hom x) = hmk z hz := hx
    have e2 := he' φ hφ _ z hz z' hz' hzz hx'
    exact (congrArg e' e1).trans e2

def IsNaturalPoincareDualityIso {r p : ℕ} (e : groupHomology (Rep.of (finRho S ρ)) r ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p) : Prop :=
  ∀ (φ : S → S → Module.End Λ N) (F : Rep.of (finRho S ρ) ⟶ Rep.of (finRho S ρ)), IsKer ρ φ →
    IsFinsuppKernelMap φ F →
    ∀ x z z' (hz : z ∈ cyc (cpt ρ Set.univ) p) (hz' : z' ∈ cyc (cpt ρ Set.univ) p),
      z' = kernelOp φ z → e x = hmk z hz → e ((map (MonoidHom.id Γ) F r).hom x) = hmk z' hz'

include d in
theorem iso0 : ∃ e : groupHomology (Rep.of (finRho S ρ)) 0 ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) n, IsNaturalPoincareDualityIso e := by
  obtain ⟨e₂, he₂⟩ := T2 d
  refine ⟨(h0e _).trans e₂.symm, fun φ F hφ hF x z z' hz hz' hzz hx => ?_⟩
  subst hzz
  obtain ⟨c, hc, h⟩ := zlift d z hz
  have e1 : e₂ (hmk z hz) = h0e _ x := by
    rw [← hx]; simp
  have e2 := he₂ _ (kernelOp_mem_cocyclesModGerms hφ d.al hc) _ hz' (average_kernelOp d hφ hc.1 h)
  simp only [LinearEquiv.trans_apply]
  rw [LinearEquiv.symm_apply_eq, e2, h0e_naturality, ← e1, he₂ c hc z hz h, cA, cA]
  have e3 := eps_nat d hφ hF (qq _ _ c hc)
  exact (congrArg (Representation.Coinvariants.mk _) e3).symm

include d in
theorem iso1 {p : ℕ} (hp : p + 1 = n) :
    ∃ e : groupHomology (Rep.of (finRho S ρ)) 1 ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p, IsNaturalPoincareDualityIso e := by
  subst hp
  have hX := seA_shortExact d
  have hinj := coinvariants_map_injective (cocycleSequence_shortExact d (p + 1)) (acB d (p + 1 + 1) (by omega) 1 one_pos)
  obtain ⟨e, he⟩ := base d (p := p) (by omega) (Lmap hX)
    (Lmap_inj hX (d.acZ _ le_rfl 1 one_pos)) (fun y => by
      refine Iff.trans ?_ (Lmap_range hX y)
      have comp : ∀ y, Representation.Coinvariants.map (CoboundaryQuotientRep d (p + 1)).ρ (CochainQuotientRep d (p + 1)).ρ (iBC d (p + 1)).hom y =
          Representation.Coinvariants.map (CocycleQuotientRep d (p + 1)).ρ (CochainQuotientRep d (p + 1)).ρ (iZC d (p + 1)).hom
            (Representation.Coinvariants.map (CoboundaryQuotientRep d (p + 1)).ρ (CocycleQuotientRep d (p + 1)).ρ (iBZ d (p + 1)).hom y) := by
        intro y
        obtain ⟨u, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
        obtain ⟨b, hb, rfl⟩ := quotientRepMk_surjective (hP := stB d (p + 1)) (hQ := d.stQ (p + 1)) u
        rfl
      constructor
      · intro h
        have h1 : Representation.Coinvariants.map (CoboundaryQuotientRep d (p + 1)).ρ (CochainQuotientRep d (p + 1)).ρ (iBC d (p + 1)).hom y = 0 := h
        rw [comp] at h1
        exact hinj (h1.trans (map_zero _).symm)
      · intro h
        have h1 : Representation.Coinvariants.map (CoboundaryQuotientRep d (p + 1)).ρ (CocycleQuotientRep d (p + 1)).ρ (iBZ d (p + 1)).hom y = 0 := h
        change Representation.Coinvariants.map (CoboundaryQuotientRep d (p + 1)).ρ (CochainQuotientRep d (p + 1)).ρ (iBC d (p + 1)).hom y = 0
        rw [comp, h1, map_zero])
  refine ⟨e, fun φ F hφ hF x z z' hz hz' hzz hx => ?_⟩
  exact he φ hφ _ (fun x => Lmap_nat hX (kernelOnAugmentationSeq d hφ hF) x) x z hz z' hz' hzz hx

include d in
theorem exists_natural_poincareDuality_iso_add_two {j p : ℕ} (h : p + (j + 1) + 1 = n) :
    ∃ e : groupHomology (Rep.of (finRho S ρ)) (j + 2) ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p, IsNaturalPoincareDualityIso e := by
  subst h
  obtain ⟨e', he'⟩ := W d j p le_rfl
  have hX := seA_shortExact d
  have hb := delta_bijective_of_subsingleton hX (j + 1) (d.acZ _ le_rfl (j + 2) (by omega)) (d.acZ _ le_rfl (j + 1) (by omega))
  refine ⟨(LinearEquiv.ofBijective _ hb).trans e', fun φ F hφ hF x z z' hz hz' hzz hx => ?_⟩
  have e1 := d_nat hX hX (kernelOnAugmentationSeq d hφ hF) (j + 2) (j + 1) rfl x
  have hx' : e' ((δ hX (j + 2) (j + 1) rfl).hom x) = hmk z hz := hx
  have e2 := he' φ hφ _ z hz z' hz' hzz hx'
  exact (congrArg e' e1).trans e2

include d in
theorem exists_natural_poincareDuality_iso (r p : ℕ) (h : r + p = n) :
    ∃ e : groupHomology (Rep.of (finRho S ρ)) r ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p, IsNaturalPoincareDualityIso e := by
  match r, h with
  | 0, h =>
    have hp : p = n := by omega
    subst hp
    exact iso0 d
  | 1, h => exact iso1 d (by omega)
  | j + 2, h => exact exists_natural_poincareDuality_iso_add_two d (by omega)

include d in
theorem hc_van (p : ℕ) (hp : n < p) : Subsingleton (FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p) := by
  obtain ⟨e, -⟩ := T1 d (p := p) (by omega)
  have hX := coboundarySequence_shortExact d (q := p + 1) (by omega)
  have h1 := acB d (p + 1 + 1) (by omega) 1 one_pos
  have h0 : ∀ g : CoboundaryCoinvariantsKernel d (p + 1), g = 0 := by
    intro g
    obtain ⟨x, hx⟩ := (Lmap_range hX g.1).1 g.2
    apply Subtype.ext
    rw [← hx, show x = 0 from @Subsingleton.elim _ h1 x 0, map_zero]; rfl
  constructor
  intro a b
  apply e.injective
  rw [h0 (e a), h0 (e b)]

theorem poincareDualityHomology_of_hypotheses (hAl : Alg) (hB : Box) (hF : Fib) (hI : CompactCochainAveraging) (hJ : CompactCochainAcyclicity) (hA : Acyc) (hE : Eqv) : PoincareDualityHomology := by
  intro S D Λ N Γ _ _ _ _ _ _ _ ρ n hn r
  obtain ⟨e⟩ := hn.cell
  obtain ⟨I₀, hori, hnat, hsq⟩ := hB D Λ N n e
  obtain ⟨f1, f2, f3, f4⟩ := hF S D Λ N n e I₀ hori
  obtain ⟨av, H⟩ := hI S D Λ N Γ ρ n hn
  choose stC stQ stZ h1 h2 using hJ S D Λ N Γ ρ n hn
  have hV : IsExactFamily (van Λ N (Set.univ : Set (S × D))) := by
    haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_t2 hn
    haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_lc hn
    haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_sc hn
    exact exact_vanishing_univ₂ hA e
  let d : Dat S D ρ n :=
    { I₀ := I₀, e := e, nice := hn, al := hAl, isOrientation₂ := hori, box := ⟨hnat, hsq⟩, exV := hV,
      exN := exact_negligible_univ hA hE ρ hn,
      fib1 := f1, fib2 := f2, fib3 := f3, fib4 := f4, av := av, stC := stC, stQ := stQ, stZ := stZ,
      acC := h1, acZ := h2, avAdd := fun q => (H q).1, avSmul := fun q => (H q).2.1,
      avCpt := fun q => (H q).2.2.1, average_translate_sub_mem := fun q => (H q).2.2.2.1, avKer := fun q => (H q).2.2.2.2.1,
      avSur := fun q => (H q).2.2.2.2.2.1, avDif := fun q => (H q).2.2.2.2.2.2.1,
      avNat := fun q => (H q).2.2.2.2.2.2.2 }
  refine ⟨fun hr => ⟨subsingleton_groupHomology_finsupp_of_lt d r hr, hc_van d r hr⟩, fun hr => ?_⟩
  obtain ⟨e', he'⟩ := exists_natural_poincareDuality_iso d r (n - r) (by omega)
  exact ⟨e', fun φ F hφ hF x c c' hc hc' e1 e2 => he' φ F hφ hF x c c' hc hc' e1 e2⟩

end IntegralDuality.CompactSupportCoinvariants
end
end
section
namespace IntegralDuality.Top

theorem poincareDualityHomology_of_acyclic (hAl : Alg) (hB : Box) (hF : Fib) (hI : CompactCochainAveraging) (hJ : CompactCochainAcyclicity) (hA : Acyc) (hE : Eqv) : PoincareDualityHomology :=
  IntegralDuality.CompactSupportCoinvariants.poincareDualityHomology_of_hypotheses hAl hB hF hI hJ hA hE

end IntegralDuality.Top

end
section
noncomputable section
namespace IntegralDuality.Top
theorem indB : CompactCochainAcyclicity := compactCochainAcyclicity_of_top_cohomology hcTop
theorem poincareDualityHomology_holds : PoincareDualityHomology := poincareDualityHomology_of_acyclic alg box fib indA indB acyc eqv
theorem nvA : NvA := nvA_of_alg_of_acyc_of_eqv alg acyc eqv
theorem nvB : NvB := nvB_of alg
theorem kernelPreservesSupports_holds : KernelPreservesSupports := kernelPreservesSupports_of_alg alg
theorem nvC : NvC := nvC_of_kernelPreservesSupports alg nvA nvB kernelPreservesSupports_holds
theorem relativeCohomologyComparison_holds : RelativeCohomologyComparison := brg_of_alg_elem alg IntegralDuality.elem
theorem dual : Dual := dual_of poincareDualityHomology_holds nvC relativeCohomologyComparison_holds kernelPreservesSupports_holds
end IntegralDuality.Top
namespace IntegralDuality
theorem uctDual : UniversalCoefficientDuality := uctDual_of
theorem uctKill : UniversalCoefficientKilling := uctKill_of
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep funRho)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace ProductRepNaturality
variable {Γ S Λ : Type} [Group Γ] [MulAction Γ S] [CommRing Λ]
  {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]
def prodRep (ρ : Representation Λ Γ V) (ρ' : Representation Λ Γ W) : Representation Λ Γ (V × W) where
  toFun γ := (ρ γ).prodMap (ρ' γ)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
theorem prodRep_apply (ρ : Representation Λ Γ V) (ρ' : Representation Λ Γ W) (γ : Γ) (x : V × W) :
    prodRep ρ ρ' γ x = (ρ γ x.1, ρ' γ x.2) := rfl
variable {ρ : Representation Λ Γ V} {ρ' : Representation Λ Γ W}
def IsEquivariantFamily (ρ : Representation Λ Γ V) (ρ' : Representation Λ Γ W) (d : S → V →ₗ[Λ] W) : Prop :=
  ∀ (γ : Γ) σ v, d (γ • σ) (ρ γ v) = ρ' γ (d σ v)
def funDiagonalMap (d : S → V →ₗ[Λ] W) (hd : IsEquivariantFamily ρ ρ' d) : funRep S (Rep.of ρ) ⟶ funRep S (Rep.of ρ') := Rep.ofHom
  { toLinearMap :=
      { toFun := fun f σ => d σ (f σ)
        map_add' := fun f g => funext fun σ => map_add _ _ _
        map_smul' := fun c f => funext fun σ => map_smul _ _ _ }
    isIntertwining' := fun γ => by
      ext f σ
      show d σ (ρ γ (f (γ⁻¹ • σ))) = ρ' γ (d (γ⁻¹ • σ) (f (γ⁻¹ • σ)))
      rw [← hd, smul_inv_smul] }
theorem funDiagonalMap_apply (d : S → V →ₗ[Λ] W) (hd : IsEquivariantFamily ρ ρ' d) (f : S → V) (σ : S) :
    ((funDiagonalMap d hd).hom f : S → W) σ = d σ (f σ) := rfl
def finsuppDiagonalMap (d : S → V →ₗ[Λ] W) (hd : IsEquivariantFamily ρ ρ' d) : Rep.of (Top.finRho S ρ) ⟶ Rep.of (Top.finRho S ρ') := Rep.ofHom
  { toLinearMap := Finsupp.lsum ℕ fun σ => Finsupp.lsingle σ ∘ₗ d σ
    isIntertwining' := fun γ => by
      refine Finsupp.lhom_ext fun τ v => ?_
      show Finsupp.lsum ℕ (fun σ => Finsupp.lsingle σ ∘ₗ d σ) (Top.finRho S ρ γ (Finsupp.single τ v)) =
        Top.finRho S ρ' γ (Finsupp.lsum ℕ (fun σ => Finsupp.lsingle σ ∘ₗ d σ) (Finsupp.single τ v))
      simp only [Top.finRho, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
        Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Finsupp.lsum_single, Finsupp.lsingle_apply]
      rw [hd] }
theorem finsuppDiagonalMap_single (d : S → V →ₗ[Λ] W) (hd : IsEquivariantFamily ρ ρ' d) (σ : S) (v : V) :
    (finsuppDiagonalMap d hd).hom (Finsupp.single σ v) = Finsupp.single σ (d σ v) := by
  show Finsupp.lsum ℕ (fun σ => Finsupp.lsingle σ ∘ₗ d σ) (Finsupp.single σ v) = _
  simp
theorem finRho_single (γ : Γ) (σ : S) (v : V) :
    Top.finRho S ρ γ (Finsupp.single σ v) = Finsupp.single (γ • σ) (ρ γ v) := by
  simp [Top.finRho]
abbrev zerothHomologyClass (ρ : Representation Λ Γ V) (m : S →₀ V) : groupHomology (Rep.of (Top.finRho S ρ)) 0 :=
  (groupHomology.H0π (Rep.of (Top.finRho S ρ))).hom m
theorem cl_add (m m' : S →₀ V) : zerothHomologyClass ρ (m + m') = zerothHomologyClass ρ m + zerothHomologyClass ρ m' := map_add _ _ _
theorem cl_smul (t : Λ) (m : S →₀ V) : zerothHomologyClass ρ (t • m) = t • zerothHomologyClass ρ m := map_smul _ _ _
theorem cl_surj (x : groupHomology (Rep.of (Top.finRho S ρ)) 0) : ∃ m, zerothHomologyClass ρ m = x :=
  (ModuleCat.epi_iff_surjective (groupHomology.H0π (Rep.of (Top.finRho S ρ)))).1 inferInstance x
theorem cl_map (F : Rep.of (Top.finRho S ρ) ⟶ Rep.of (Top.finRho S ρ')) (m : S →₀ V) :
    (groupHomology.map (MonoidHom.id Γ) F 0).hom (zerothHomologyClass ρ m) = zerothHomologyClass ρ' (F.hom m) := by
  have h := groupHomology.H0π_comp_map_apply (A := Rep.of (Top.finRho S ρ)) (B := Rep.of (Top.finRho S ρ')) (MonoidHom.id Γ) F m
  exact h
theorem cl_inv (γ : Γ) (m : S →₀ V) : zerothHomologyClass ρ (Top.finRho S ρ γ m) = zerothHomologyClass ρ m := by
  have e : ∀ x, (groupHomology.H0Iso (Rep.of (Top.finRho S ρ))).hom.hom (zerothHomologyClass ρ x) =
      Representation.Coinvariants.mk (Top.finRho S ρ) x := fun x => by
    exact groupHomology.H0π_comp_H0Iso_hom_apply (Rep.of (Top.finRho S ρ)) x
  apply (groupHomology.H0Iso (Rep.of (Top.finRho S ρ))).toLinearEquiv.injective
  show (groupHomology.H0Iso _).hom.hom _ = (groupHomology.H0Iso _).hom.hom _
  rw [e, e]
  exact Representation.Coinvariants.mk_self_apply _ γ m
theorem cl_single_inv (γ : Γ) (σ : S) (v : V) : zerothHomologyClass ρ (Finsupp.single (γ • σ) (ρ γ v)) = zerothHomologyClass ρ (Finsupp.single σ v) := by
  rw [← finRho_single, cl_inv]
theorem map_zerothHomologyClass (B : Rep.{0} Λ Γ) (F : Rep.of (Top.finRho S ρ) ⟶ B) (m : S →₀ V) :
    (groupHomology.map (MonoidHom.id Γ) F 0).hom (zerothHomologyClass ρ m) = (groupHomology.H0π B).hom (F.hom m) := by
  have h := groupHomology.H0π_comp_map_apply (A := Rep.of (Top.finRho S ρ)) (B := B) (MonoidHom.id Γ) F m
  exact h
def finsuppAugmentation (π : V →ₗ[Λ] Λ) (hπ : ∀ (γ : Γ) v, π (ρ γ v) = π v) :
    Rep.of (Top.finRho S ρ) ⟶ Rep.trivial Λ Γ Λ := Rep.ofHom
  { toLinearMap := Finsupp.lsum ℕ fun _ => π
    isIntertwining' := fun γ => by
      refine Finsupp.lhom_ext fun τ v => ?_
      show Finsupp.lsum ℕ (fun _ => π) (Top.finRho S ρ γ (Finsupp.single τ v)) =
        Finsupp.lsum ℕ (fun _ => π) (Finsupp.single τ v)
      rw [finRho_single, Finsupp.lsum_single, Finsupp.lsum_single, hπ] }
def zerothHomologyAugmentation (π : V →ₗ[Λ] Λ) (hπ : ∀ (γ : Γ) v, π (ρ γ v) = π v) :
    groupHomology (Rep.of (Top.finRho S ρ)) 0 →ₗ[Λ] Λ :=
  (groupHomology.H0IsoOfIsTrivial (Rep.trivial Λ Γ Λ)).hom.hom ∘ₗ (groupHomology.map (MonoidHom.id Γ) (finsuppAugmentation π hπ) 0).hom
theorem zerothHomologyAugmentation_class (π : V →ₗ[Λ] Λ) (hπ : ∀ (γ : Γ) v, π (ρ γ v) = π v) (m : S →₀ V) :
    zerothHomologyAugmentation π hπ (zerothHomologyClass ρ m) = Finsupp.lsum ℕ (fun _ => π) m := by
  show (groupHomology.H0IsoOfIsTrivial (Rep.trivial Λ Γ Λ)).hom.hom
    ((groupHomology.map (MonoidHom.id Γ) (finsuppAugmentation π hπ) 0).hom (zerothHomologyClass ρ m)) = _
  rw [map_zerothHomologyClass]
  exact congrArg (fun g => ModuleCat.Hom.hom g ((finsuppAugmentation π hπ).hom m))
    (groupHomology.H0IsoOfIsTrivial (Rep.trivial Λ Γ Λ)).inv_hom_id
theorem zerothHomologyAugmentation_single (π : V →ₗ[Λ] Λ) (hπ : ∀ (γ : Γ) v, π (ρ γ v) = π v) (σ : S) (v : V) :
    zerothHomologyAugmentation π hπ (zerothHomologyClass ρ (Finsupp.single σ v)) = π v := by
  rw [zerothHomologyAugmentation_class, Finsupp.lsum_single]
def diagonalKernel (d : S → Module.End Λ V) : S → S → Module.End Λ V := fun σ τ => if τ = σ then d σ else 0
theorem diagonalKernel_isKer (d : S → Module.End Λ V) (hd : IsEquivariantFamily ρ ρ d) : Top.IsKer ρ (diagonalKernel d) where
  inv γ σ τ := by
    ext v
    simp only [diagonalKernel, smul_left_cancel_iff, Module.End.mul_apply]
    split_ifs with h
    · exact hd γ σ v
    · simp
  row σ := (Set.finite_singleton σ).subset fun τ h => by
    simp only [diagonalKernel, Set.mem_ofPred_eq] at h; split_ifs at h with e; exact e; exact absurd rfl h
  col τ := (Set.finite_singleton τ).subset fun σ h => by
    simp only [diagonalKernel, Set.mem_ofPred_eq] at h; split_ifs at h with e; exact e.symm; exact absurd rfl h
theorem diagonalKernel_bounded {Y : Type} [MulAction Γ Y] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n) (d : S → Module.End Λ V) :
    X.Bd (diagonalKernel d) := ⟨1, le_rfl, fun σ τ h ℓ x => by
  simp only [diagonalKernel] at h; split_ifs at h with e
  · subst e; simp
  · exact absurd rfl h⟩
theorem diagonalKernel_finsuppDiagonalMap (d : S → Module.End Λ V) (hd : IsEquivariantFamily ρ ρ d) : Top.IsFinsuppKernelMap (diagonalKernel d) (finsuppDiagonalMap d hd) := fun τ v σ => by
  rw [finsuppDiagonalMap_single, Finsupp.single_apply]; simp only [diagonalKernel]; split_ifs with h <;> simp [h]
theorem diagonalKernel_funDiagonalMap (d : S → Module.End Λ V) (hd : IsEquivariantFamily ρ ρ d) : Top.IsFunctionKernelMap (diagonalKernel d) (funDiagonalMap d hd) := fun f σ => by
  rw [funDiagonalMap_apply, finsum_eq_single _ σ]
  · simp [diagonalKernel]
  · intro τ h; simp [diagonalKernel, h]
end ProductRepNaturality
namespace ProductRepNaturality
open ProductRepNaturality
variable {Γ Y Λ : Type} [Group Γ] [MulAction Γ Y] [CommRing Λ]
section cls
variable {Y' : Type} [MulAction Γ Y'] {𝒜 ℬ : InvariantDownwardFamily Γ Y'} {M : Rep.{0} Λ Γ} {q : ℕ}
theorem cls_ex (f : coch 𝒜 ℬ M q) (h : dCo 𝒜 ℬ M q f = 0) : ∃ x, IsCls f x :=
  ((IntegralDuality.elem.1 Γ Y' Λ 𝒜 ℬ M q).1 f).1 h
theorem cyc_of {f : coch 𝒜 ℬ M q} {x} (h : IsCls f x) : dCo 𝒜 ℬ M q f = 0 :=
  ((IntegralDuality.elem.1 Γ Y' Λ 𝒜 ℬ M q).1 f).2 ⟨x, h⟩
theorem rep_ex (x : Hy 𝒜 ℬ M q) : ∃ f, IsCls f x := (IntegralDuality.elem.1 Γ Y' Λ 𝒜 ℬ M q).2.1 x
theorem cls_eq_iff {f f' : coch 𝒜 ℬ M q} {x x'} (h : IsCls f x) (h' : IsCls f' x') : x = x' ↔ f - f' ∈ boundary₂ 𝒜 ℬ M q :=
  ((IntegralDuality.elem.1 Γ Y' Λ 𝒜 ℬ M q).2.2.1 f f' x x' h h').1
theorem cls_uniq {f f' : coch 𝒜 ℬ M q} {x x'} (h : IsCls f x) (h' : IsCls f' x') (e : f = f') : x = x' :=
  (cls_eq_iff h h').2 (by rw [e, sub_self]; exact Submodule.zero_mem _)
theorem cls_zero : IsCls (0 : coch 𝒜 ℬ M q) 0 := by
  obtain ⟨f, hf⟩ := rep_ex (0 : Hy 𝒜 ℬ M q)
  have := ((IntegralDuality.elem.1 Γ Y' Λ 𝒜 ℬ M q).2.2.1 f f 0 0 hf hf).2.2 0
  simpa using this
end cls
section coef
variable {𝒜 ℬ : InvariantDownwardFamily Γ Y} {M M' M'' : Rep.{0} Λ Γ} {q : ℕ}
variable (𝒜 ℬ) in
abbrev idMor : Mor 𝒜.fr ℬ.fr 𝒜.fr ℬ.fr := (Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := ℬ) (fun _ h => h) fun _ _ h => h).fr
theorem pull_val (u : M ⟶ M') (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr M q) (y) :
    ((Mor.ofLe (𝒜 := InvariantDownwardFamily.all) (ℬ := ℬ) (𝒜' := InvariantDownwardFamily.all) (ℬ' := ℬ) (fun _ h => h) fun _ _ h => h).fr.pull u q f).1 y =
      u.hom (f.1 y) := by
  show (if _ then _ else _) = _
  exact (if_pos (show (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr.mem (Set.range y) from trivial)).trans rfl
theorem cls_coef (u : M ⟶ M') {f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr M q} {g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr M' q}
    {x x'} (hf : IsCls f x) (hg : IsCls g x') (h : ∀ y, g.1 y = u.hom (f.1 y)) : x' = coefMap InvariantDownwardFamily.all ℬ u q x :=
  cls_uniq hg ((IntegralDuality.elem.2 Γ Γ _ _ Λ _ _ _ _ M M' (idMor InvariantDownwardFamily.all ℬ) u q f x hf))
    (Subtype.ext (funext fun y => by rw [h, pull_val]))
theorem isCls_coef (u : M ⟶ M') {f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr M q} {x} (hf : IsCls f x) :
    ∃ g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr M' q, IsCls g (coefMap InvariantDownwardFamily.all ℬ u q x) ∧ ∀ y, g.1 y = u.hom (f.1 y) :=
  ⟨_, IntegralDuality.elem.2 Γ Γ _ _ Λ _ _ _ _ M M' (idMor InvariantDownwardFamily.all ℬ) u q f x hf, fun y => pull_val u f y⟩
theorem coef_comp (u : M ⟶ M') (u' : M' ⟶ M'') (u'' : M ⟶ M'') (h : ∀ v, u''.hom v = u'.hom (u.hom v))
    (x : Hrel 𝒜 ℬ M q) : coefMap 𝒜 ℬ u'' q x = coefMap 𝒜 ℬ u' q (coefMap 𝒜 ℬ u q x) :=
  IntegralDuality.mapLaw.2.1 Γ Γ _ _ Λ _ _ _ _ M M' (idMor 𝒜 ℬ) u Γ _ _ _ M'' (idMor 𝒜 ℬ) u' (idMor 𝒜 ℬ) u'' (fun _ => rfl) h q x
theorem coef_id (u : M ⟶ M) (h : ∀ v, u.hom v = v) (x : Hrel 𝒜 ℬ M q) : coefMap 𝒜 ℬ u q x = x :=
  IntegralDuality.mapLaw.1 Γ _ Λ _ _ M (idMor 𝒜 ℬ) u q x (fun _ => rfl) h
end coef
section dual
variable {S : Type} [MulAction Γ S] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n)
  {V : Type} [AddCommGroup V] [Module Λ V]
def IsNaturalDegreeZeroDuality (ρ : Representation Λ Γ V)
    (e : groupHomology (Rep.of (Top.finRho S ρ)) 0 ≃ₗ[Λ] Hcs 𝒮 (funRep S (Rep.of ρ)) (n - 0)) : Prop :=
  ∀ φ F G, Top.IsKer ρ φ → X.Bd φ → Top.IsFinsuppKernelMap φ F → Top.IsFunctionKernelMap φ G → ∀ x,
    e ((groupHomology.map (MonoidHom.id Γ) F 0).hom x) = coefMap InvariantDownwardFamily.all 𝒮 G (n - 0) (e x)
theorem exists_isNaturalDegreeZeroDuality (ρ : Representation Λ Γ V) : ∃ e, IsNaturalDegreeZeroDuality X ρ e :=
  (IntegralDuality.Top.dual Γ Y S Λ V 𝒮 n X ρ 0).2 (Nat.zero_le n)
variable {X}
theorem duality_map_finsuppDiagonalMap {ρ : Representation Λ Γ V} {e} (he : IsNaturalDegreeZeroDuality X ρ e) (d : S → Module.End Λ V) (hd : IsEquivariantFamily ρ ρ d) (x) :
    e ((groupHomology.map (MonoidHom.id Γ) (finsuppDiagonalMap d hd) 0).hom x) = coefMap InvariantDownwardFamily.all 𝒮 (funDiagonalMap d hd) (n - 0) (e x) :=
  he _ _ _ (diagonalKernel_isKer d hd) (diagonalKernel_bounded X d) (diagonalKernel_finsuppDiagonalMap d hd) (diagonalKernel_funDiagonalMap d hd) x
theorem duality_symm_coefMap_funDiagonalMap {ρ : Representation Λ Γ V} {e} (he : IsNaturalDegreeZeroDuality X ρ e) (d : S → Module.End Λ V) (hd : IsEquivariantFamily ρ ρ d) (y) :
    e.symm (coefMap InvariantDownwardFamily.all 𝒮 (funDiagonalMap d hd) (n - 0) y) = (groupHomology.map (MonoidHom.id Γ) (finsuppDiagonalMap d hd) 0).hom (e.symm y) := by
  apply e.injective
  rw [duality_map_finsuppDiagonalMap he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
end dual
end ProductRepNaturality
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep funRho)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace UniversalTraceTranspose
open ProductRepNaturality
variable {Γ Y S Λ : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] [CommRing Λ]
variable (Γ S Λ) in
abbrev translationRep₂ : Representation Λ Γ (S → Λ) := funRho S (Rep.trivial Λ Γ Λ)
variable (Γ S Λ) in
abbrev translationProdTrivialRep : Representation Λ Γ ((S → Λ) × Λ) := prodRep (translationRep₂ Γ S Λ) (Representation.trivial Λ Γ Λ)
theorem translationRep_apply₂ (γ : Γ) (w : S → Λ) (τ : S) : translationRep₂ Γ S Λ γ w τ = w (γ⁻¹ • τ) := rfl
theorem translationProdTrivialRep_apply (γ : Γ) (x : (S → Λ) × Λ) : translationProdTrivialRep Γ S Λ γ x = (translationRep₂ Γ S Λ γ x.1, x.2) := rfl
def dInc : S → Λ →ₗ[Λ] (S → Λ) × Λ := fun _ => LinearMap.inr Λ _ _
theorem dIn_eqv : IsEquivariantFamily (Representation.trivial Λ Γ Λ) (translationProdTrivialRep Γ S Λ) dInc := fun γ σ t => by
  simp [dInc, translationProdTrivialRep_apply]
variable (Γ S Λ) in
abbrev trivialFunInclusion : funRep S (Rep.trivial Λ Γ Λ) ⟶ funRep S (Rep.of (translationProdTrivialRep Γ S Λ)) := funDiagonalMap dInc dIn_eqv
variable (S Λ) in
def piUp : (S → Λ) × Λ →ₗ[Λ] Λ := LinearMap.snd Λ _ _
theorem proj_translationProdTrivialRep (γ : Γ) (x : (S → Λ) × Λ) : piUp S Λ (translationProdTrivialRep Γ S Λ γ x) = piUp S Λ x := rfl
variable {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ}
def trUp (e : groupHomology (Rep.of (Top.finRho S (translationProdTrivialRep Γ S Λ))) 0 ≃ₗ[Λ] Hcs 𝒮 (funRep S (Rep.of (translationProdTrivialRep Γ S Λ))) (n - 0)) :
    Hcs 𝒮 (funRep S (Rep.trivial Λ Γ Λ)) n →ₗ[Λ] Λ :=
  zerothHomologyAugmentation (piUp S Λ) proj_translationProdTrivialRep ∘ₗ e.symm.toLinearMap ∘ₗ coefMap InvariantDownwardFamily.all 𝒮 (trivialFunInclusion Γ S Λ) n
theorem trace_eq_zerothHomologyAugmentation (e : groupHomology (Rep.of (Top.finRho S (translationProdTrivialRep Γ S Λ))) 0 ≃ₗ[Λ] Hcs 𝒮 (funRep S (Rep.of (translationProdTrivialRep Γ S Λ))) (n - 0))
    (x : Hcs 𝒮 (funRep S (Rep.trivial Λ Γ Λ)) n) :
    trUp e x = zerothHomologyAugmentation (piUp S Λ) proj_translationProdTrivialRep (e.symm (coefMap InvariantDownwardFamily.all 𝒮 (trivialFunInclusion Γ S Λ) n x)) := rfl
variable (c : S → S → ℤ) (hr : ∀ σ, {τ | c σ τ ≠ 0}.Finite)
def rowSumFunctional (σ : S) : (S → Λ) →ₗ[Λ] Λ := ∑ τ ∈ (hr σ).toFinset, c σ τ • LinearMap.proj τ
theorem rowSumFunctional_apply (σ : S) (w : S → Λ) : rowSumFunctional c hr σ w = ∑ᶠ τ, c σ τ • w τ := by
  rw [finsum_eq_sum_of_support_subset (s := (hr σ).toFinset)]
  · simp [rowSumFunctional]
  · intro τ h
    rw [Set.Finite.coe_toFinset]
    intro e; apply h; simp only [e, zero_smul]
theorem rowSumFunctional_equivariant (hc : ∀ (γ : Γ) σ τ, c (γ • σ) (γ • τ) = c σ τ) (γ : Γ) (σ : S) (w : S → Λ) :
    rowSumFunctional c hr (γ • σ) (translationRep₂ Γ S Λ γ w) = rowSumFunctional c hr σ w := by
  rw [rowSumFunctional_apply, rowSumFunctional_apply]
  refine (finsum_comp_equiv (MulAction.toPerm γ)).symm.trans ?_
  congr 1; funext τ
  show c (γ • σ) (γ • τ) • w (γ⁻¹ • γ • τ) = _
  rw [hc, inv_smul_smul]
def dOne (σ : S) : Module.End Λ ((S → Λ) × Λ) := LinearMap.inr Λ _ _ ∘ₗ rowSumFunctional c hr σ ∘ₗ LinearMap.fst Λ _ _
theorem dOne_apply (σ : S) (x : (S → Λ) × Λ) : dOne c hr σ x = (0, rowSumFunctional c hr σ x.1) := rfl
theorem dOne_eqv (hc : ∀ (γ : Γ) σ τ, c (γ • σ) (γ • τ) = c σ τ) : IsEquivariantFamily (translationProdTrivialRep Γ S Λ) (translationProdTrivialRep Γ S Λ) (dOne c hr) :=
  fun γ σ x => by
    rw [dOne_apply, dOne_apply, translationProdTrivialRep_apply, translationProdTrivialRep_apply, rowSumFunctional_equivariant c hr hc, map_zero]
def kTwo (σ τ : S) : Module.End Λ ((S → Λ) × Λ) :=
  LinearMap.inr Λ _ _ ∘ₗ (c τ σ • LinearMap.proj σ) ∘ₗ LinearMap.fst Λ _ _
theorem kTwo_apply (σ τ : S) (x : (S → Λ) × Λ) : kTwo c σ τ x = (0, c τ σ • x.1 σ) := rfl
theorem kTwo_zero {σ τ : S} (h : c τ σ = 0) : kTwo (Λ := Λ) c σ τ = 0 := by
  ext x <;> simp [kTwo_apply, h]
include hr in
theorem kTwo_isKer (hc : ∀ (γ : Γ) σ τ, c (γ • σ) (γ • τ) = c σ τ) (hcol : ∀ τ, {σ | c σ τ ≠ 0}.Finite) :
    Top.IsKer (translationProdTrivialRep Γ S Λ) (kTwo c) where
  inv γ σ τ := by
    refine LinearMap.ext fun x => ?_
    show kTwo c (γ • σ) (γ • τ) (translationProdTrivialRep Γ S Λ γ x) = translationProdTrivialRep Γ S Λ γ (kTwo c σ τ x)
    simp only [kTwo_apply, translationProdTrivialRep_apply, map_zero, hc, translationRep_apply₂, inv_smul_smul]
  row σ := (hcol σ).subset fun τ h e => h (kTwo_zero c e)
  col τ := (hr τ).subset fun σ h e => h (kTwo_zero c e)
theorem kTwo_bd (X : HoroballGeometricDatum S 𝒮 n) (hbT : X.Bd fun σ τ => c τ σ) : X.Bd (kTwo (Λ := Λ) c) := by
  obtain ⟨C, h1, h2⟩ := hbT
  exact ⟨C, h1, fun σ τ h => h2 σ τ fun e => h (kTwo_zero c e)⟩
end UniversalTraceTranspose
namespace UniversalTraceTranspose
open ProductRepNaturality UniversalTraceTranspose
variable {Γ Y S Λ : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] [CommRing Λ] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ}
  (h : (Fin (n + 1) → Γ × Y) → S → S → Λ) (hinv : ∀ (γ : Γ) u σ τ, h (γ • u) (γ • σ) (γ • τ) = h u σ τ)
  (hvan : ∀ u, 𝒮.fr.mem (Set.range u) → h u = 0)
def universalCochain : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (Rep.of (translationProdTrivialRep Γ S Λ))) n :=
  ⟨fun u σ => (fun τ => h u σ τ, 0), fun γ u => funext fun σ => Prod.ext (funext fun τ => by
      show h (γ • u) σ τ = h u (γ⁻¹ • σ) (γ⁻¹ • τ)
      conv_lhs => rw [← smul_inv_smul γ σ, ← smul_inv_smul γ τ]
      exact hinv γ u _ _) (by show (0 : Λ) = 0; rfl),
    fun u hu => by
      rcases hu with hu | hu
      · exact absurd trivial hu
      · funext σ; refine Prod.ext (funext fun τ => ?_) rfl
        show h u σ τ = 0
        rw [hvan u hu]; rfl⟩
theorem universalCochain_val (u) (σ : S) : (universalCochain h hinv hvan).1 u σ = (fun τ => h u σ τ, 0) := rfl
theorem alternatingSum_fst {m : ℕ} (g : (Fin m → Γ × Y) → S → (S → Λ) × Λ) (y) (σ τ : S) :
    (alternatingFaceSum m g y σ).1 τ = alternatingFaceSum m (fun u => (g u σ).1 τ) y := by
  simp [alternatingFaceSum, Finset.sum_apply, Prod.fst_sum]
theorem alternatingSum_snd {m : ℕ} (g : (Fin m → Γ × Y) → S → (S → Λ) × Λ) (y) (σ : S) :
    (alternatingFaceSum m g y σ).2 = alternatingFaceSum m (fun u => (g u σ).2) y := by
  simp [alternatingFaceSum, Finset.sum_apply, Prod.snd_sum]
theorem coboundary_universalCochain_eq_zero (hcoc : ∀ u' : Fin (n + 2) → Γ × Y, ∀ σ τ, alternatingFaceSum (n + 1) (fun u => h u σ τ) u' = 0) :
    dCo _ _ _ n (universalCochain h hinv hvan) = 0 := Subtype.ext (funext fun y => by
  rw [dCo_val, if_pos (show (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr.mem (Set.range y) from trivial)]
  funext σ
  refine Prod.ext (funext fun τ => ?_) ?_
  · rw [alternatingSum_fst]; exact hcoc y σ τ
  · rw [alternatingSum_snd]; simp [alternatingFaceSum, universalCochain_val])
theorem trTwoU (X : HoroballGeometricDatum S 𝒮 n) {e} (he : IsNaturalDegreeZeroDuality X (translationProdTrivialRep Γ S Λ) e) (c : S → S → ℤ)
    (hc : ∀ (γ : Γ) σ τ, c (γ • σ) (γ • τ) = c σ τ) (hr : ∀ σ, {τ | c σ τ ≠ 0}.Finite)
    (hcol : ∀ τ, {σ | c σ τ ≠ 0}.Finite) (hbT : X.Bd fun σ τ => c τ σ) :
    ∀ (h : (Fin (n + 1) → Γ × Y) → S → S → Λ),
    (∀ (γ : Γ) u σ τ, h (γ • u) (γ • σ) (γ • τ) = h u σ τ) → (∀ u, 𝒮.fr.mem (Set.range u) → h u = 0) →
    (∀ u' : Fin (n + 2) → Γ × Y, ∀ σ τ, alternatingFaceSum (n + 1) (fun u => h u σ τ) u' = 0) →
    ∀ (v v' : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (Rep.trivial Λ Γ Λ)) n) (x x' : Hcs 𝒮 (funRep S (Rep.trivial Λ Γ Λ)) n),
      (∀ u σ, v.1 u σ = ∑ᶠ τ, c σ τ • h u σ τ) → (∀ u σ, v'.1 u σ = ∑ᶠ τ, c τ σ • h u τ σ) → IsCls v x → IsCls v' x' →
      trUp e x = trUp e x' := by
  intro h hinv hvan hcoc v v' x x' hv hv' hx hx'
  obtain ⟨ξ, hξ⟩ := cls_ex _ (coboundary_universalCochain_eq_zero h hinv hvan hcoc)
  have e1 : coefMap InvariantDownwardFamily.all 𝒮 (funDiagonalMap (dOne c hr) (dOne_eqv c hr hc)) n ξ = coefMap InvariantDownwardFamily.all 𝒮 (trivialFunInclusion Γ S Λ) n x := by
    obtain ⟨g, hg, hgv⟩ := isCls_coef (funDiagonalMap (dOne c hr) (dOne_eqv c hr hc)) hξ
    refine cls_coef (trivialFunInclusion Γ S Λ) hx hg fun y => ?_
    rw [hgv]; funext σ
    show dOne c hr σ ((universalCochain h hinv hvan).1 y σ) = dInc σ (v.1 y σ)
    rw [universalCochain_val, dOne_apply, rowSumFunctional_apply, hv]; rfl
  have e2 : coefMap InvariantDownwardFamily.all 𝒮 (KernelMapFinsum.kerMapG (translationProdTrivialRep Γ S Λ) (kTwo_isKer c hr hc hcol)) n ξ =
      coefMap InvariantDownwardFamily.all 𝒮 (trivialFunInclusion Γ S Λ) n x' := by
    obtain ⟨g, hg, hgv⟩ := isCls_coef (KernelMapFinsum.kerMapG (translationProdTrivialRep Γ S Λ) (kTwo_isKer c hr hc hcol)) hξ
    refine cls_coef (trivialFunInclusion Γ S Λ) hx' hg fun y => ?_
    rw [hgv]; funext σ
    show ∑ᶠ τ, kTwo c σ τ ((universalCochain h hinv hvan).1 y τ) = dInc σ (v'.1 y σ)
    rw [hv']
    have hfin : (Function.support fun τ => c τ σ • h y τ σ).Finite :=
      (hcol σ).subset fun τ h' e => h' (by simp [e])
    exact ((LinearMap.inr Λ (S → Λ) Λ).toAddMonoidHom.map_finsum hfin).symm
  rw [trace_eq_zerothHomologyAugmentation, trace_eq_zerothHomologyAugmentation, ← e1, ← e2]
  obtain ⟨η, rfl⟩ := e.surjective ξ
  erw [← duality_map_finsuppDiagonalMap he, ← he _ _ _ (kTwo_isKer c hr hc hcol) (kTwo_bd c X hbT) (KernelMapFinsum.kerMapF_ker _ (kTwo_isKer c hr hc hcol))
    (KernelMapFinsum.kerMapG_ker _ (kTwo_isKer c hr hc hcol))]
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  clear e1 e2 hξ
  obtain ⟨m, rfl⟩ := cl_surj η
  rw [cl_map, cl_map, zerothHomologyAugmentation_class, zerothHomologyAugmentation_class]
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single σ0 x =>
    rw [finsuppDiagonalMap_single, Finsupp.lsum_single, Finsupp.lsum_apply]
    show rowSumFunctional c hr σ0 x.1 = _
    rw [rowSumFunctional_apply, Finsupp.sum]
    have hM : ∀ a, ((KernelMapFinsum.kerMapF (translationProdTrivialRep Γ S Λ) (kTwo_isKer c hr hc hcol)).hom (Finsupp.single σ0 x) : S →₀ _) a =
        (0, c σ0 a • x.1 a) := fun a => KernelMapFinsum.kerMapF_ker _ _ σ0 x a
    simp only [hM, piUp, LinearMap.snd_apply]
    refine finsum_eq_sum_of_support_subset _ fun a ha => ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hM]
    intro e; apply ha; exact congrArg Prod.snd e
end UniversalTraceTranspose
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep funRho)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace DiagonalFunctionMaps
open ProductRepNaturality
variable {Γ Y S Λ : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] [CommRing Λ]
def funDiagonalRepHom {M M' : Rep.{0} Λ Γ} (d : S → M.V →ₗ[Λ] M'.V) (hd : IsEquivariantFamily M.ρ M'.ρ d) : funRep S M ⟶ funRep S M' :=
  Rep.ofHom
  { toLinearMap :=
      { toFun := fun f σ => d σ (f σ)
        map_add' := fun f g => funext fun σ => map_add _ _ _
        map_smul' := fun c f => funext fun σ => map_smul _ _ _ }
    isIntertwining' := fun γ => by
      ext f σ
      show d σ (M.ρ γ (f (γ⁻¹ • σ))) = M'.ρ γ (d (γ⁻¹ • σ) (f (γ⁻¹ • σ)))
      rw [← hd, smul_inv_smul] }
theorem funDiagonalRepHom_apply {M M' : Rep.{0} Λ Γ} (d : S → M.V →ₗ[Λ] M'.V) (hd : IsEquivariantFamily M.ρ M'.ρ d) (f : S → M.V) (σ : S) :
    ((funDiagonalRepHom d hd).hom f : S → M'.V) σ = d σ (f σ) := rfl
variable {A : Rep.{0} Λ Γ}
def constantCochain (w : S → Module.Dual Λ A.V) (hw : IsEquivariantFamily A.ρ (Representation.trivial Λ Γ Λ) w) :
    coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr (funRep S (Rep.of A.ρ.dual)) 0 :=
  ⟨fun _ => w, fun γ u => funext fun σ => LinearMap.ext fun a => by
      show w σ a = (A.ρ.dual γ (w (γ⁻¹ • σ))) a
      rw [Representation.dual_apply]
      simp only [Module.Dual.transpose_apply, LinearMap.coe_comp, Function.comp_apply]
      have := hw γ⁻¹ σ a
      rw [this]; rfl,
    fun u hu => by
      rcases hu with hu | hu
      · exact absurd trivial hu
      · exact hu.elim⟩
theorem cst_val (w : S → Module.Dual Λ A.V) (hw : IsEquivariantFamily A.ρ (Representation.trivial Λ Γ Λ) w) (u) :
    (constantCochain (Y := Y) w hw).1 u = w := rfl
theorem two_sum {N : Type} [AddCommGroup N] (g : (Fin (0 + 1) → Γ × Y) → N) (a b : Γ × Y) :
    alternatingFaceSum (0 + 1) g ![a, b] = g (fun _ => b) - g (fun _ => a) := by
  rw [alternatingFaceSum, Fin.sum_univ_two]
  have e0 : (fun j : Fin (0 + 1) => (![a, b] : Fin 2 → Γ × Y) ((0 : Fin 2).succAbove j)) = fun _ => b :=
    funext fun j => by fin_cases j; rfl
  have e1 : (fun j : Fin (0 + 1) => (![a, b] : Fin 2 → Γ × Y) ((1 : Fin 2).succAbove j)) = fun _ => a :=
    funext fun j => by fin_cases j; rfl
  simp only [e0, e1]
  rw [show ((0 : Fin (0 + 1 + 1)) : ℕ) = 0 from rfl, show ((1 : Fin (0 + 1 + 1)) : ℕ) = 1 from rfl]
  simp [sub_eq_add_neg]
theorem const_of_cyc {M : Rep.{0} Λ Γ} {f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr M 0}
    (hf : dCo _ _ M 0 f = 0) (u u' : Fin (0 + 1) → Γ × Y) : f.1 u = f.1 u' := by
  have key : ∀ a b : Γ × Y, f.1 (fun _ => a) = f.1 (fun _ => b) := fun a b => by
    have h := congrArg (fun g => g.1 ![a, b]) hf
    rw [dCo_val, if_pos (show (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr.mem _ from trivial), two_sum] at h
    exact (sub_eq_zero.1 h).symm
  have hu : ∀ v : Fin (0 + 1) → Γ × Y, v = fun _ => v 0 := fun v => funext fun j => by fin_cases j; rfl
  rw [hu u, hu u']; exact key _ _
theorem dCo_cst (w : S → Module.Dual Λ A.V) (hw : IsEquivariantFamily A.ρ (Representation.trivial Λ Γ Λ) w) :
    dCo _ _ _ 0 (constantCochain (Y := Y) w hw) = 0 := Subtype.ext (funext fun y => by
  rw [dCo_val, if_pos (show (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr.mem _ from trivial)]
  simp [alternatingFaceSum, Fin.sum_univ_two, cst_val])
end DiagonalFunctionMaps
namespace DiagonalFunctionMaps
open ProductRepNaturality UniversalTraceTranspose DiagonalFunctionMaps
variable {Γ Y S Λ : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] [CommRing Λ]
section sq
variable {𝒜 ℬ : InvariantDownwardFamily Γ Y} {M M₁ M₂ M' : Rep.{0} Λ Γ} {q : ℕ}
theorem coef_sq (u₁ : M ⟶ M₁) (u₂ : M₁ ⟶ M') (u₃ : M ⟶ M₂) (u₄ : M₂ ⟶ M')
    (h : ∀ v, u₂.hom (u₁.hom v) = u₄.hom (u₃.hom v)) (x : Hrel 𝒜 ℬ M q) :
    coefMap 𝒜 ℬ u₂ q (coefMap 𝒜 ℬ u₁ q x) = coefMap 𝒜 ℬ u₄ q (coefMap 𝒜 ℬ u₃ q x) := by
  rw [← coef_comp u₁ u₂ (u₁ ≫ u₂) (fun v => rfl), coef_comp u₃ u₄ (u₁ ≫ u₂) (fun v => h v)]
theorem coef_inv (u₁ : M ⟶ M₁) (u₂ : M₁ ⟶ M) (h : ∀ v, u₂.hom (u₁.hom v) = v) (x : Hrel 𝒜 ℬ M q) :
    coefMap 𝒜 ℬ u₂ q (coefMap 𝒜 ℬ u₁ q x) = x := by
  rw [← coef_comp u₁ u₂ (u₁ ≫ u₂) (fun v => rfl), coef_id _ h]
end sq
section orb
variable {V : Type} [AddCommGroup V] [Module Λ V] {ρ : Representation Λ Γ V}
variable (Γ) in
def dOrb (σ₀ : S) (π : V →ₗ[Λ] Λ) (v₀ : V) (σ : S) : Module.End Λ V :=
  if ∃ γ : Γ, γ • σ₀ = σ then π.smulRight v₀ else 0
theorem orb_smul (σ₀ σ : S) (γ : Γ) : (∃ g : Γ, g • σ₀ = γ • σ) ↔ ∃ g : Γ, g • σ₀ = σ :=
  ⟨fun ⟨g, hg⟩ => ⟨γ⁻¹ * g, by rw [mul_smul, hg, inv_smul_smul]⟩, fun ⟨g, hg⟩ => ⟨γ * g, by rw [mul_smul, hg]⟩⟩
theorem dOrb_eqv (σ₀ : S) (π : V →ₗ[Λ] Λ) (v₀ : V) (hπ : ∀ (γ : Γ) x, π (ρ γ x) = π x) (hv : ∀ γ : Γ, ρ γ v₀ = v₀) :
    IsEquivariantFamily ρ ρ (dOrb Γ σ₀ π v₀) := fun γ σ x => by
  simp only [dOrb, orb_smul]
  split_ifs
  · simp [hπ, hv]
  · simp
theorem dOrb_range (σ₀ : S) (π : V →ₗ[Λ] Λ) (v₀ : V) (hπ : ∀ (γ : Γ) x, π (ρ γ x) = π x) (hv : ∀ γ : Γ, ρ γ v₀ = v₀)
    (η : groupHomology (Rep.of (Top.finRho S ρ)) 0) :
    ∃ t : Λ, (groupHomology.map (MonoidHom.id Γ) (finsuppDiagonalMap _ (dOrb_eqv σ₀ π v₀ hπ hv)) 0).hom η =
      t • zerothHomologyClass ρ (Finsupp.single σ₀ v₀) := by
  obtain ⟨m, rfl⟩ := cl_surj η
  rw [cl_map]
  induction m using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨s, hs⟩ := ha; obtain ⟨t, ht⟩ := hb
    exact ⟨s + t, by rw [map_add, cl_add, hs, ht, add_smul]⟩
  | single σ x =>
    rw [finsuppDiagonalMap_single]
    by_cases h : ∃ γ : Γ, γ • σ₀ = σ
    · obtain ⟨γ, rfl⟩ := h
      refine ⟨π x, ?_⟩
      rw [dOrb, if_pos ⟨γ, rfl⟩, LinearMap.smulRight_apply, ← Finsupp.smul_single, cl_smul, ← hv γ, cl_single_inv, hv]
    · exact ⟨0, by rw [dOrb, if_neg h]; simp⟩
theorem dOrb_fix (σ₀ : S) (π : V →ₗ[Λ] Λ) (v₀ : V) (hπ : ∀ (γ : Γ) x, π (ρ γ x) = π x) (hv : ∀ γ : Γ, ρ γ v₀ = v₀)
    (h1 : π v₀ = 1) :
    (groupHomology.map (MonoidHom.id Γ) (finsuppDiagonalMap _ (dOrb_eqv σ₀ π v₀ hπ hv)) 0).hom (zerothHomologyClass ρ (Finsupp.single σ₀ v₀)) =
      zerothHomologyClass ρ (Finsupp.single σ₀ v₀) := by
  rw [cl_map, finsuppDiagonalMap_single, dOrb, if_pos ⟨1, one_smul _ _⟩, LinearMap.smulRight_apply, h1, one_smul]
end orb
end DiagonalFunctionMaps
namespace DiagonalFunctionMaps
open ProductRepNaturality UniversalTraceTranspose DiagonalFunctionMaps
variable {Γ Y S Λ : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] [CommRing Λ] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ}
variable (S) in
abbrev tripleProdRep (A : Rep.{0} Λ Γ) : Representation Λ Γ (A.V × ((S → Λ) × Λ)) := prodRep A.ρ (translationProdTrivialRep Γ S Λ)
variable (A : Rep.{0} Λ Γ)
theorem tripleProdRep_apply (γ : Γ) (x : A.V × ((S → Λ) × Λ)) : tripleProdRep S A γ x = (A.ρ γ x.1, translationProdTrivialRep Γ S Λ γ x.2) := rfl
def diagonalInr : S → ((S → Λ) × Λ) →ₗ[Λ] A.V × ((S → Λ) × Λ) := fun _ => LinearMap.inr Λ _ _
theorem diagonalInr_equivariant : IsEquivariantFamily (translationProdTrivialRep Γ S Λ) (tripleProdRep S A) (diagonalInr A) := fun γ σ x => by simp [diagonalInr, tripleProdRep_apply]
def diagonalProjSnd : S → A.V × ((S → Λ) × Λ) →ₗ[Λ] ((S → Λ) × Λ) := fun _ => LinearMap.snd Λ _ _
theorem diagonalProjSnd_equivariant : IsEquivariantFamily (tripleProdRep S A) (translationProdTrivialRep Γ S Λ) (diagonalProjSnd A) := fun γ σ x => rfl
variable (S) in
abbrev funInr : funRep S (Rep.of (translationProdTrivialRep Γ S Λ)) ⟶ funRep S (Rep.of (tripleProdRep S A)) := funDiagonalMap (diagonalInr A) (diagonalInr_equivariant A)
variable (S) in
abbrev funProjSnd : funRep S (Rep.of (tripleProdRep S A)) ⟶ funRep S (Rep.of (translationProdTrivialRep Γ S Λ)) := funDiagonalMap (diagonalProjSnd A) (diagonalProjSnd_equivariant A)
def lastCoordinateProj : A.V × ((S → Λ) × Λ) →ₗ[Λ] Λ := LinearMap.snd Λ _ _ ∘ₗ LinearMap.snd Λ _ _
theorem lastCoordinateProj_invariant (γ : Γ) (x : A.V × ((S → Λ) × Λ)) : lastCoordinateProj A (tripleProdRep S A γ x) = lastCoordinateProj A x := rfl
theorem tripleProdRep_fixes_last_unit (γ : Γ) : tripleProdRep S A γ ((0 : A.V), ((0 : S → Λ), (1 : Λ))) = (0, (0, 1)) := by
  simp [tripleProdRep_apply, translationProdTrivialRep_apply]
theorem translationProdTrivialRep_fixes_last_unit (γ : Γ) : translationProdTrivialRep Γ S Λ γ ((0 : S → Λ), (1 : Λ)) = (0, 1) := by
  simp [translationProdTrivialRep_apply]
def LtUp (e : groupHomology (Rep.of (Top.finRho S (translationProdTrivialRep Γ S Λ))) 0 ≃ₗ[Λ] Hcs 𝒮 (funRep S (Rep.of (translationProdTrivialRep Γ S Λ))) (n - 0))
    (e3 : groupHomology (Rep.of (Top.finRho S (tripleProdRep S A))) 0 ≃ₗ[Λ] Hcs 𝒮 (funRep S (Rep.of (tripleProdRep S A))) (n - 0)) :
    groupHomology (Rep.of (Top.finRho S (tripleProdRep S A))) 0 →ₗ[Λ] Λ :=
  zerothHomologyAugmentation (piUp S Λ) proj_translationProdTrivialRep ∘ₗ e.symm.toLinearMap ∘ₗ coefMap InvariantDownwardFamily.all 𝒮 (funProjSnd S A) (n - 0) ∘ₗ e3.toLinearMap
theorem Lt_apply (e : groupHomology (Rep.of (Top.finRho S (translationProdTrivialRep Γ S Λ))) 0 ≃ₗ[Λ] Hcs 𝒮 (funRep S (Rep.of (translationProdTrivialRep Γ S Λ))) (n - 0))
    (e3 : groupHomology (Rep.of (Top.finRho S (tripleProdRep S A))) 0 ≃ₗ[Λ] Hcs 𝒮 (funRep S (Rep.of (tripleProdRep S A))) (n - 0)) (η) :
    LtUp A e e3 η = zerothHomologyAugmentation (piUp S Λ) proj_translationProdTrivialRep (e.symm (coefMap InvariantDownwardFamily.all 𝒮 (funProjSnd S A) (n - 0) (e3 η))) := rfl
theorem lam_unit (X : HoroballGeometricDatum S 𝒮 n) {e} (he : IsNaturalDegreeZeroDuality X (translationProdTrivialRep Γ S Λ) e) {e3} (he3 : IsNaturalDegreeZeroDuality X (tripleProdRep S A) e3) (σ₀ : S) :
    ∃ ν : Λ, ν * LtUp A e e3 (zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ₀ (0, (0, 1)))) = 1 := by
  have h3 := dOrb_eqv (ρ := tripleProdRep S A) σ₀ (lastCoordinateProj A) (0, (0, 1)) (lastCoordinateProj_invariant A) (tripleProdRep_fixes_last_unit A)
  have universalCochain := dOrb_eqv (ρ := translationProdTrivialRep Γ S Λ) σ₀ (piUp S Λ) (0, 1) proj_translationProdTrivialRep translationProdTrivialRep_fixes_last_unit
  have sq1 : ∀ v : S → A.V × ((S → Λ) × Λ), (funProjSnd S A).hom ((funDiagonalMap _ h3).hom v) = (funDiagonalMap _ universalCochain).hom ((funProjSnd S A).hom v) :=
    fun v => funext fun σ => by
      show (dOrb Γ σ₀ (lastCoordinateProj A) ((0 : A.V), ((0 : S → Λ), (1 : Λ))) σ (v σ)).2 = dOrb Γ σ₀ (piUp S Λ) (0, 1) σ (v σ).2
      simp only [dOrb]
      split_ifs <;> simp [lastCoordinateProj, piUp]
  have sq2 : ∀ v : S → (S → Λ) × Λ, (funInr S A).hom ((funDiagonalMap _ universalCochain).hom v) = (funDiagonalMap _ h3).hom ((funInr S A).hom v) :=
    fun v => funext fun σ => by
      show ((0 : A.V), dOrb Γ σ₀ (piUp S Λ) (0, 1) σ (v σ)) = dOrb Γ σ₀ (lastCoordinateProj A) ((0 : A.V), ((0 : S → Λ), (1 : Λ))) σ ((0 : A.V), v σ)
      simp only [dOrb]
      split_ifs <;> simp [lastCoordinateProj, piUp]
  obtain ⟨μ, hμ⟩ : ∃ μ : Λ, e.symm (coefMap InvariantDownwardFamily.all 𝒮 (funProjSnd S A) (n - 0) (e3 (zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ₀ (0, (0, 1)))))) =
      μ • zerothHomologyClass (translationProdTrivialRep Γ S Λ) (Finsupp.single σ₀ (0, 1)) := by
    rw [← dOrb_fix σ₀ (lastCoordinateProj A) (0, (0, 1)) (lastCoordinateProj_invariant A) (tripleProdRep_fixes_last_unit A) rfl, duality_map_finsuppDiagonalMap he3, coef_sq _ _ _ _ sq1, duality_symm_coefMap_funDiagonalMap he]
    exact dOrb_range σ₀ _ _ proj_translationProdTrivialRep translationProdTrivialRep_fixes_last_unit _
  obtain ⟨ν, hν⟩ : ∃ ν : Λ, e3.symm (coefMap InvariantDownwardFamily.all 𝒮 (funInr S A) (n - 0) (e (zerothHomologyClass (translationProdTrivialRep Γ S Λ) (Finsupp.single σ₀ (0, 1))))) =
      ν • zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ₀ (0, (0, 1))) := by
    rw [← dOrb_fix σ₀ (piUp S Λ) (0, 1) proj_translationProdTrivialRep translationProdTrivialRep_fixes_last_unit rfl, duality_map_finsuppDiagonalMap he, coef_sq _ _ _ _ sq2, duality_symm_coefMap_funDiagonalMap he3]
    exact dOrb_range σ₀ _ _ (lastCoordinateProj_invariant A) (tripleProdRep_fixes_last_unit A) _
  have hcomp : zerothHomologyClass (translationProdTrivialRep Γ S Λ) (Finsupp.single σ₀ (0, 1)) = (ν * μ) • zerothHomologyClass (translationProdTrivialRep Γ S Λ) (Finsupp.single σ₀ (0, 1)) := by
    conv_lhs => rw [← e.symm_apply_apply (zerothHomologyClass (translationProdTrivialRep Γ S Λ) (Finsupp.single σ₀ (0, 1))),
      ← coef_inv (funInr S A) (funProjSnd S A) (fun v => rfl) (e _), ← e3.apply_symm_apply (coefMap _ _ (funInr S A) _ (e _)), hν,
      map_smul, map_smul, map_smul, hμ, smul_smul]
  have h1 := congrArg (zerothHomologyAugmentation (piUp S Λ) proj_translationProdTrivialRep) hcomp
  rw [map_smul, zerothHomologyAugmentation_single] at h1
  refine ⟨ν, ?_⟩
  rw [Lt_apply, hμ, map_smul, zerothHomologyAugmentation_single]
  simp only [piUp, LinearMap.snd_apply, smul_eq_mul, mul_one] at h1 ⊢
  linear_combination -h1
end DiagonalFunctionMaps
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep funRho)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace UniversalTracePairingDegreeZero
open ProductRepNaturality UniversalTraceTranspose DiagonalFunctionMaps
variable {Γ Y S Λ : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] [CommRing Λ] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ}
  (A : Rep.{0} Λ Γ)
theorem diagonal_inl_equivariant : IsEquivariantFamily A.ρ (tripleProdRep S A) (fun _ : S => LinearMap.inl Λ A.V ((S → Λ) × Λ)) := fun γ σ a => by
  show (A.ρ γ a, (0 : (S → Λ) × Λ)) = (A.ρ γ a, translationProdTrivialRep Γ S Λ γ 0)
  rw [map_zero]
theorem diagonalIdempotentFst_eqv : IsEquivariantFamily (tripleProdRep S A) A.ρ (fun _ : S => LinearMap.fst Λ A.V ((S → Λ) × Λ)) := fun γ σ x => rfl
variable (S) in
abbrev funInl : funRep S A ⟶ funRep S (Rep.of (tripleProdRep S A)) := funDiagonalRepHom (M := A) (M' := Rep.of (tripleProdRep S A)) _ (diagonal_inl_equivariant A)
variable (S) in
abbrev funProjFst : funRep S (Rep.of (tripleProdRep S A)) ⟶ funRep S A := funDiagonalRepHom (M := Rep.of (tripleProdRep S A)) (M' := A) _ (diagonalIdempotentFst_eqv A)
def diagonalIdempotentFst : S → Module.End Λ (A.V × ((S → Λ) × Λ)) := fun _ => LinearMap.inl Λ _ _ ∘ₗ LinearMap.fst Λ _ _
theorem diagonalIdempotentFst_equivariant : IsEquivariantFamily (tripleProdRep S A) (tripleProdRep S A) (diagonalIdempotentFst (S := S) A) := fun γ σ x => by
  show (A.ρ γ x.1, (0 : (S → Λ) × Λ)) = (A.ρ γ x.1, translationProdTrivialRep Γ S Λ γ 0)
  rw [map_zero]
variable {A} (w : S → Module.Dual Λ A.V) (hw : IsEquivariantFamily A.ρ (Representation.trivial Λ Γ Λ) w)
abbrev functionalFamilyMap : funRep S A ⟶ funRep S (Rep.trivial Λ Γ Λ) := funDiagonalRepHom (M := A) (M' := Rep.trivial Λ Γ Λ) w hw
def functionalFamilyKernel : S → Module.End Λ (A.V × ((S → Λ) × Λ)) := fun σ =>
  LinearMap.inr Λ A.V ((S → Λ) × Λ) ∘ₗ LinearMap.inr Λ (S → Λ) Λ ∘ₗ w σ ∘ₗ LinearMap.fst Λ _ _
theorem functionalFamilyKernel_apply (σ : S) (x : A.V × ((S → Λ) × Λ)) : functionalFamilyKernel w σ x = (0, (0, w σ x.1)) := rfl
include hw in
theorem functionalFamilyKernel_equivariant : IsEquivariantFamily (tripleProdRep S A) (tripleProdRep S A) (functionalFamilyKernel w) := fun γ σ x => by
  have := hw γ σ x.1
  simp only [Representation.trivial_apply] at this
  simp only [functionalFamilyKernel_apply, tripleProdRep_apply, translationProdTrivialRep_apply, map_zero, this]
theorem trW_eq (X : HoroballGeometricDatum S 𝒮 n) {e} {e3} (he3 : IsNaturalDegreeZeroDuality X (tripleProdRep S A) e3)
    (y : Hcs 𝒮 (funRep S A) (n - 0)) :
    trUp e (coefMap InvariantDownwardFamily.all 𝒮 (functionalFamilyMap w hw) n y) =
      LtUp A e e3 ((groupHomology.map (MonoidHom.id Γ) (finsuppDiagonalMap _ (functionalFamilyKernel_equivariant w hw)) 0).hom
        (e3.symm (coefMap InvariantDownwardFamily.all 𝒮 (funInl S A) (n - 0) y))) := by
  have key : coefMap InvariantDownwardFamily.all 𝒮 (trivialFunInclusion Γ S Λ) n (coefMap InvariantDownwardFamily.all 𝒮 (functionalFamilyMap w hw) n y) =
      coefMap InvariantDownwardFamily.all 𝒮 (funProjSnd S A) (n - 0) (coefMap InvariantDownwardFamily.all 𝒮 (funDiagonalMap _ (functionalFamilyKernel_equivariant w hw)) (n - 0)
        (coefMap InvariantDownwardFamily.all 𝒮 (funInl S A) (n - 0) y)) := by
    rw [← coef_comp (funInl S A) (funDiagonalMap _ (functionalFamilyKernel_equivariant w hw)) (funInl S A ≫ funDiagonalMap _ (functionalFamilyKernel_equivariant w hw)) (fun v => rfl)]
    exact coef_sq (functionalFamilyMap w hw) (trivialFunInclusion Γ S Λ) (funInl S A ≫ funDiagonalMap _ (functionalFamilyKernel_equivariant w hw)) (funProjSnd S A) (fun v => rfl) y
  rw [trace_eq_zerothHomologyAugmentation, key, Lt_apply, duality_map_finsuppDiagonalMap he3, LinearEquiv.apply_symm_apply]
theorem functionalFamilyKernel_class_single (e : groupHomology (Rep.of (Top.finRho S (translationProdTrivialRep Γ S Λ))) 0 ≃ₗ[Λ] Hcs 𝒮 (funRep S (Rep.of (translationProdTrivialRep Γ S Λ))) (n - 0))
    (e3 : groupHomology (Rep.of (Top.finRho S (tripleProdRep S A))) 0 ≃ₗ[Λ] Hcs 𝒮 (funRep S (Rep.of (tripleProdRep S A))) (n - 0)) (σ : S) (x : A.V × ((S → Λ) × Λ)) :
    LtUp A e e3 ((groupHomology.map (MonoidHom.id Γ) (finsuppDiagonalMap _ (functionalFamilyKernel_equivariant w hw)) 0).hom (zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ x))) =
      w σ x.1 * LtUp A e e3 (zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ (0, (0, 1)))) := by
  rw [cl_map, finsuppDiagonalMap_single, functionalFamilyKernel_apply]
  have : ((0 : A.V), ((0 : S → Λ), w σ x.1)) = w σ x.1 • ((0 : A.V), ((0 : S → Λ), (1 : Λ))) := by simp
  rw [this, ← Finsupp.smul_single, cl_smul, map_smul, smul_eq_mul]
theorem funProjFst_class_single_inl (X : HoroballGeometricDatum S 𝒮 n) {e3} (he3 : IsNaturalDegreeZeroDuality X (tripleProdRep S A) e3) (σ : S) (a : A.V) :
    e3.symm (coefMap InvariantDownwardFamily.all 𝒮 (funInl S A) (n - 0) (coefMap InvariantDownwardFamily.all 𝒮 (funProjFst S A) (n - 0)
      (e3 (zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ (a, 0)))))) = zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ (a, 0)) := by
  rw [← coef_comp (funProjFst S A) (funInl S A) (funDiagonalMap _ (diagonalIdempotentFst_equivariant A)) (fun v => rfl), duality_symm_coefMap_funDiagonalMap he3,
    LinearEquiv.symm_apply_apply, cl_map, finsuppDiagonalMap_single]
  rfl
theorem funProjFst_class_single_inr (X : HoroballGeometricDatum S 𝒮 n) {e3} (he3 : IsNaturalDegreeZeroDuality X (tripleProdRep S A) e3) (σ : S) (u : (S → Λ) × Λ) :
    coefMap InvariantDownwardFamily.all 𝒮 (funProjFst S A) (n - 0) (e3 (zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ (0, u)))) = 0 := by
  rw [coef_comp (funDiagonalMap _ (diagonalIdempotentFst_equivariant A)) (funProjFst S A) (funProjFst S A) (fun v => rfl), ← duality_map_finsuppDiagonalMap he3, cl_map, finsuppDiagonalMap_single]
  have : diagonalIdempotentFst (S := S) A σ ((0 : A.V), u) = 0 := by simp [diagonalIdempotentFst]
  rw [this, Finsupp.single_zero]
  simp
end UniversalTracePairingDegreeZero
namespace UniversalTracePairingDegreeZero
open ProductRepNaturality UniversalTraceTranspose DiagonalFunctionMaps UniversalTracePairingDegreeZero
variable {Γ Y S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] {𝒮 : InvariantDownwardFamily Γ Y} {n p k : ℕ}
  {A : Rep.{0} (ZMod (p ^ k)) Γ}
theorem cup_cst (w : S → Module.Dual (ZMod (p ^ k)) A.V) (hw : IsEquivariantFamily A.ρ (Representation.trivial _ Γ _) w)
    (g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S A) (n - 0)) (u : Fin (n + 1) → Γ × Y) (σ : S) :
    tupleCupProduct (S := S) (fun (φ : Module.Dual (ZMod (p ^ k)) A.V) v => φ v) (constantCochain (Y := Y) w hw).1 g.1
      (fun i => u (Fin.cast (by omega) i)) σ = w σ (g.1 u σ) := by
  show w σ (g.1 _ σ) = w σ (g.1 u σ)
  exact congrArg (fun t => w σ (g.1 t σ)) (funext fun i => congrArg u (Fin.ext (by simp)))
theorem pairs_eq {w : S → Module.Dual (ZMod (p ^ k)) A.V} {hw : IsEquivariantFamily A.ρ (Representation.trivial _ Γ _) w} {z}
    (hz : IsCls (constantCochain (Y := Y) w hw) z) {y x} (hp : Pairs (𝒮 := 𝒮) (Nat.zero_le n) A z y x) :
    x = coefMap InvariantDownwardFamily.all 𝒮 (functionalFamilyMap w hw) n y := by
  obtain ⟨f, g, h, hf, hg, hh, hval⟩ := hp
  have hf' : f = constantCochain w hw := sub_eq_zero.1 ((Submodule.mem_bot _).1 ((cls_eq_iff hf hz).1 rfl))
  subst hf'
  exact cls_coef (functionalFamilyMap w hw) hg hh fun u => funext fun σ => (hval u σ).trans (cup_cst w hw g u σ)
theorem pairs_ex {w : S → Module.Dual (ZMod (p ^ k)) A.V} {hw : IsEquivariantFamily A.ρ (Representation.trivial _ Γ _) w} {z}
    (hz : IsCls (constantCochain (Y := Y) w hw) z) (y : Hcs 𝒮 (funRep S A) (n - 0)) :
    Pairs (𝒮 := 𝒮) (Nat.zero_le n) A z y (coefMap InvariantDownwardFamily.all 𝒮 (functionalFamilyMap w hw) n y) := by
  obtain ⟨g, hg⟩ := rep_ex y
  obtain ⟨h, hh, hv⟩ := isCls_coef (functionalFamilyMap w hw) hg
  exact ⟨_, g, h, hz, hg, hh, fun u σ => (congrFun (hv u) σ).trans (cup_cst w hw g u σ).symm⟩
theorem rep_cst (hY : Nonempty Y) (z : Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep A)) 0) :
    ∃ w : S → Module.Dual (ZMod (p ^ k)) A.V, ∃ hw : IsEquivariantFamily A.ρ (Representation.trivial _ Γ _) w,
      IsCls (constantCochain (Y := Y) w hw) z := by
  obtain ⟨f, hf⟩ := rep_ex z
  have hc := const_of_cyc (cyc_of hf)
  let u₀ : Fin (0 + 1) → Γ × Y := fun _ => (1, hY.some)
  have hw : IsEquivariantFamily A.ρ (Representation.trivial _ Γ _) (f.1 u₀) := fun γ σ a => by
    have h1 := f.2.1 γ u₀
    rw [hc (γ • u₀) u₀] at h1
    have h2 := LinearMap.congr_fun (congrFun h1 (γ • σ)) (A.ρ γ a)
    rw [h2, Representation.trivial_apply]
    show (A.ρ.dual γ (f.1 u₀ (γ⁻¹ • γ • σ))) (A.ρ γ a) = f.1 u₀ σ a
    rw [inv_smul_smul, Representation.dual_apply]
    simp only [Module.Dual.transpose_apply, LinearMap.coe_comp, Function.comp_apply]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have e : f = constantCochain (Y := Y) (f.1 u₀) hw := Subtype.ext (funext fun u => hc u u₀)
  exact ⟨_, hw, e ▸ hf⟩
end UniversalTracePairingDegreeZero
namespace UniversalTracePairingDegreeZero
open ProductRepNaturality UniversalTraceTranspose DiagonalFunctionMaps UniversalTracePairingDegreeZero
variable {Γ Y S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] {𝒮 : InvariantDownwardFamily Γ Y} {n p k : ℕ}
theorem trOneU (X : HoroballGeometricDatum S 𝒮 n) {e} (he : IsNaturalDegreeZeroDuality X (translationProdTrivialRep Γ S (ZMod (p ^ k))) e) (A : Rep.{0} (ZMod (p ^ k)) Γ) :
    (∀ z : Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep A)) 0,
      (∀ y x, Pairs (Nat.zero_le n) A z y x → trUp e x = 0) → z = 0) ∧
    ∀ ψ : Module.Dual (ZMod (p ^ k)) (Hcs 𝒮 (funRep S A) (n - 0)),
      ∃ z : Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep A)) 0,
        ∀ y x, Pairs (Nat.zero_le n) A z y x → trUp e x = ψ y := by
  obtain ⟨e3, he3⟩ := exists_isNaturalDegreeZeroDuality X (tripleProdRep S A)
  refine ⟨fun z hz => ?_, fun ψ => ?_⟩
  · obtain ⟨w, hw, hcz⟩ := rep_cst X.ne z
    have hw0 : w = 0 := by
      funext σ; refine LinearMap.ext fun a => ?_
      obtain ⟨ν, hν⟩ := lam_unit A X he he3 σ
      have h1 := hz _ _ (pairs_ex hcz (coefMap InvariantDownwardFamily.all 𝒮 (funProjFst S A) (n - 0) (e3 (zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ (a, 0))))))
      rw [trW_eq w hw X he3, funProjFst_class_single_inl X he3, functionalFamilyKernel_class_single w hw] at h1
      simp only [Pi.zero_apply, LinearMap.zero_apply]
      calc w σ a = w σ a * (ν * LtUp A e e3 (zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ (0, (0, 1))))) := by rw [hν, mul_one]
        _ = ν * (w σ (a, (0 : (S → ZMod (p ^ k)) × ZMod (p ^ k))).1 * LtUp A e e3 (zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ (0, (0, 1))))) := by ring
        _ = 0 := by rw [h1, mul_zero]
    have e0 : constantCochain (Y := Y) w hw = 0 := Subtype.ext (funext fun u => hw0)
    exact cls_uniq hcz cls_zero e0
  · choose μ hμ using lam_unit A X he he3
    have hL : ∀ (γ : Γ) (σ : S), LtUp A e e3 (zerothHomologyClass (tripleProdRep S A) (Finsupp.single (γ • σ) (0, (0, 1)))) =
        LtUp A e e3 (zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ (0, (0, 1)))) := fun γ σ => by
      conv_lhs => rw [← tripleProdRep_fixes_last_unit A γ, cl_single_inv]
    have hμi : ∀ (γ : Γ) (σ : S), μ (γ • σ) = μ σ := fun γ σ => by
      have h1 := hμ (γ • σ)
      have h2 := hμ σ
      rw [hL] at h1
      calc μ (γ • σ) = μ (γ • σ) * (μ σ * LtUp A e e3 (zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ (0, (0, 1))))) := by rw [h2, mul_one]
        _ = μ σ * (μ (γ • σ) * LtUp A e e3 (zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ (0, (0, 1))))) := by ring
        _ = μ σ := by rw [h1, mul_one]
    let P : S → Module.Dual (ZMod (p ^ k)) A.V := fun σ =>
      ψ ∘ₗ coefMap InvariantDownwardFamily.all 𝒮 (funProjFst S A) (n - 0) ∘ₗ e3.toLinearMap ∘ₗ
        (groupHomology.H0π (Rep.of (Top.finRho S (tripleProdRep S A)))).hom ∘ₗ Finsupp.lsingle σ ∘ₗ
        LinearMap.inl (ZMod (p ^ k)) A.V ((S → ZMod (p ^ k)) × ZMod (p ^ k))
    have hP : ∀ σ a, P σ a = ψ (coefMap InvariantDownwardFamily.all 𝒮 (funProjFst S A) (n - 0) (e3 (zerothHomologyClass (tripleProdRep S A) (Finsupp.single σ (a, 0))))) :=
      fun _ _ => rfl
    let w : S → Module.Dual (ZMod (p ^ k)) A.V := fun σ => μ σ • P σ
    have hw : IsEquivariantFamily A.ρ (Representation.trivial _ Γ _) w := fun γ σ a => by
      show μ (γ • σ) • P (γ • σ) (A.ρ γ a) = Representation.trivial _ Γ _ γ (μ σ • P σ a)
      rw [Representation.trivial_apply, hμi, hP, hP]
      have : ((A.ρ γ a, 0) : A.V × ((S → ZMod (p ^ k)) × ZMod (p ^ k))) = tripleProdRep S A γ (a, 0) := by
        rw [tripleProdRep_apply, map_zero]
      rw [this, cl_single_inv]
    obtain ⟨z, hz⟩ := cls_ex _ (dCo_cst (Y := Y) w hw)
    refine ⟨z, fun y x hp => ?_⟩
    rw [pairs_eq hz hp, trW_eq w hw X he3]
    conv_rhs => rw [← coef_inv (funInl S A) (funProjFst S A) (fun v => rfl) y,
      ← e3.apply_symm_apply (coefMap InvariantDownwardFamily.all 𝒮 (funInl S A) (n - 0) y)]
    generalize e3.symm (coefMap InvariantDownwardFamily.all 𝒮 (funInl S A) (n - 0) y) = η
    obtain ⟨m, rfl⟩ := cl_surj η
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single σ x =>
      rw [functionalFamilyKernel_class_single w hw]
      have hx : Finsupp.single σ x = Finsupp.single σ (x.1, 0) + Finsupp.single σ (0, x.2) := by
        rw [← Finsupp.single_add]; simp
      rw [hx, cl_add, map_add, map_add, funProjFst_class_single_inr X he3, add_zero, ← hP]
      show (μ σ • P σ) x.1 * _ = P σ x.1
      rw [LinearMap.smul_apply, smul_eq_mul, mul_comm (μ σ), mul_assoc, hμ σ, mul_one]
end UniversalTracePairingDegreeZero
end IntegralDuality
end
end
section
noncomputable section
namespace IntegralDuality
theorem trEx : TrEx := by
  intro Γ Y S _ _ _ 𝒮 n X p k hp c hc hr hcol hb hbT
  obtain ⟨e, he⟩ := ProductRepNaturality.exists_isNaturalDegreeZeroDuality X (UniversalTraceTranspose.translationProdTrivialRep Γ S (ZMod (p ^ k)))
  exact ⟨UniversalTraceTranspose.trUp e, fun A => UniversalTracePairingDegreeZero.trOneU X he A, UniversalTraceTranspose.trTwoU X he c hc hr hcol hbT⟩
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.CoinducedVanishing
section coind
open IntegralDuality.InducedRepExactSequence
variable {Γ Λ : Type} [Group Γ] [CommRing Λ]
theorem coindV_top (W : Type) [AddCommGroup W] [Module Λ W] :
    Representation.coindV (⊥ : Subgroup Γ).subtype (Representation.trivial Λ (⊥ : Subgroup Γ) W) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  rintro ⟨g, hg⟩ h
  rw [Subgroup.mem_bot] at hg
  subst hg
  simp
theorem coind_van (M : Rep.{0} Λ Γ) (W : Type) [AddCommGroup W] [Module Λ W] (e : M.V ≃ₗ[Λ] (Γ → W))
    (he : ∀ γ v x, e (M.ρ γ v) x = e v (x * γ)) (r : ℕ) : Subsingleton (groupCohomology M (r + 1)) := by
  let T : Rep.{0} Λ (⊥ : Subgroup Γ) := Rep.trivial Λ (⊥ : Subgroup Γ) W
  let e' : M.V ≃ₗ[Λ] (Rep.coind (⊥ : Subgroup Γ).subtype T).V := e.trans (LinearEquiv.ofTop _ (coindV_top W)).symm
  have he' : ∀ g, e'.toLinearMap ∘ₗ M.ρ g = (Rep.coind (⊥ : Subgroup Γ).subtype T).ρ ((MulEquiv.refl Γ) g) ∘ₗ e'.toLinearMap :=
    fun g => LinearMap.ext fun v => Subtype.ext (funext fun x => he g v x)
  have h0 := isZero_groupCohomology_succ_of_subsingleton T r
  have h1 := h0.of_iso ((groupCohomology.mapIso (MulEquiv.refl Γ) e' he' (r + 1)) ≪≫ groupCohomology.coindIso T (r + 1))
  exact ModuleCat.isZero_iff_subsingleton.1 h1
section dualB
variable (S : Type) [MulAction Γ S] (A : Rep.{0} Λ Γ)
def funDualInducedEquiv : (funRep S (dualRep (inducedFinsuppRep A))).V ≃ₗ[Λ] (Γ → S → Module.Dual Λ A.V) where
  toFun F x σ := (F (x⁻¹ • σ) : Module.Dual Λ (Γ →₀ A.V)) ∘ₗ Finsupp.lsingle x⁻¹
  invFun G s := Finsupp.lsum Λ fun y => G y⁻¹ (y⁻¹ • s)
  map_add' F F' := by funext x σ; exact LinearMap.add_comp _ _ _
  map_smul' t F := by funext x σ; exact LinearMap.smul_comp _ _ _
  left_inv F := by
    funext s
    refine Finsupp.lhom_ext fun y a => ?_
    simp [smul_smul]
  right_inv G := by
    funext x σ
    refine LinearMap.ext fun a => ?_
    simp [smul_smul]
theorem funDualInducedEquiv_rho (γ : Γ) (F : (funRep S (dualRep (inducedFinsuppRep A))).V) (x : Γ) :
    funDualInducedEquiv S A ((funRep S (dualRep (inducedFinsuppRep A))).ρ γ F) x = funDualInducedEquiv S A F (x * γ) := by
  funext σ
  refine LinearMap.ext fun a => ?_
  show ((dualRep (inducedFinsuppRep A)).ρ γ (F (γ⁻¹ • x⁻¹ • σ))) (Finsupp.single x⁻¹ a) = F ((x * γ)⁻¹ • σ) (Finsupp.single (x * γ)⁻¹ a)
  rw [Representation.dual_apply]
  show F (γ⁻¹ • x⁻¹ • σ) (indRho A γ⁻¹ (Finsupp.single x⁻¹ a)) = _
  rw [indRho_single, smul_smul, mul_inv_rev]
theorem subsingleton_groupCohomology_fun_dual_induced (r : ℕ) : Subsingleton (groupCohomology (funRep S (dualRep (inducedFinsuppRep A))) (r + 1)) :=
  coind_van _ _ (funDualInducedEquiv S A) (fun γ v x => funDualInducedEquiv_rho S A γ v x) r
theorem subsingleton_relative_cohomology_fun_dual_induced {Y : Type} [MulAction Γ Y] (hY : Nonempty Y) (r : ℕ) :
    Subsingleton (Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep (inducedFinsuppRep A))) (r + 1)) := by
  have := subsingleton_groupCohomology_fun_dual_induced S A r
  obtain ⟨-, hs⟩ := IntegralDuality.cmp Γ Y Λ InvariantDownwardFamily.all InvariantDownwardFamily.emp (funRep S (dualRep (inducedFinsuppRep A))) hY (r + 1)
  refine ⟨fun x x' => ?_⟩
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨a', rfl⟩ := hs x'
  rw [Subsingleton.elim a a']
end dualB
end coind
section homol
open IntegralDuality.InducedRepExactSequence IntegralDuality.ContragredientCharacterModule
variable {Γ Λ : Type} [Group Γ] [CommRing Λ] (S : Type) [MulAction Γ S] (A : Rep.{0} Λ Γ)
def characterInducedEquiv : CharacterModule (S →₀ Γ →₀ A.V) ≃ₗ[Λ] (Γ → S → CharacterModule A.V) where
  toFun φ x σ := (φ : (S →₀ Γ →₀ A.V) →+ AddCircle (1 : ℚ)).comp
    ((Finsupp.singleAddHom (x⁻¹ • σ)).comp (Finsupp.singleAddHom x⁻¹))
  invFun G := Finsupp.liftAddHom fun s => Finsupp.liftAddHom fun y => G y⁻¹ (y⁻¹ • s)
  map_add' φ φ' := by funext x σ; ext a; rfl
  map_smul' t φ := by
    funext x σ; ext a
    show φ (t • Finsupp.single (x⁻¹ • σ) (Finsupp.single x⁻¹ a)) = φ (Finsupp.single (x⁻¹ • σ) (Finsupp.single x⁻¹ (t • a)))
    rw [Finsupp.smul_single, Finsupp.smul_single]
  left_inv φ := by
    show (Finsupp.liftAddHom _ : (S →₀ Γ →₀ A.V) →+ AddCircle (1 : ℚ)) = φ
    ext s y a
    simp [smul_smul]
    rfl
  right_inv G := by
    funext x σ; ext a
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, Finsupp.singleAddHom_apply, Finsupp.liftAddHom_apply_single]
    erw [Finsupp.liftAddHom_apply_single]
    simp [smul_smul]
theorem characterInducedEquiv_rho (γ : Γ) (φ : CharacterModule (S →₀ Γ →₀ A.V)) (x : Γ) :
    characterInducedEquiv S A ((chRep (Rep.of (IntegralDuality.Top.finRho S (indRho A)))).ρ γ φ) x = characterInducedEquiv S A φ (x * γ) := by
  funext σ; ext a
  show φ (IntegralDuality.Top.finRho S (indRho A) γ⁻¹ (Finsupp.single (x⁻¹ • σ) (Finsupp.single x⁻¹ a))) =
    φ (Finsupp.single ((x * γ)⁻¹ • σ) (Finsupp.single (x * γ)⁻¹ a))
  congr 1
  simp [IntegralDuality.Top.finRho, indRho_single, smul_smul, mul_inv_rev]
theorem subsingleton_groupHomology_finsupp_induced (r : ℕ) : Subsingleton (groupHomology (Rep.of (IntegralDuality.Top.finRho S (indRho A))) (r + 1)) :=
  (IntegralDuality.uctKill Λ Γ _ (𝟙 _) (r + 1)).2.2 (coind_van _ _ (characterInducedEquiv S A) (fun γ v x => characterInducedEquiv_rho S A γ v x) r)
theorem subsingleton_compact_cohomology_fun_induced {Y : Type} [MulAction Γ Y] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n) (b : ℕ) (hb : b < n) :
    Subsingleton (Hcs 𝒮 (funRep S (inducedFinsuppRep A)) b) := by
  obtain ⟨r, hr⟩ : ∃ r, n - b = r + 1 := ⟨n - b - 1, by omega⟩
  obtain ⟨-, h2⟩ := IntegralDuality.Top.dual Γ Y S Λ (Γ →₀ A.V) 𝒮 n X (indRho A) (r + 1)
  obtain ⟨e, -⟩ := h2 (by omega)
  rw [show n - (r + 1) = b by omega] at e
  have := subsingleton_groupHomology_finsupp_induced S A r
  exact e.symm.toEquiv.subsingleton
end homol
end IntegralDuality.CoinducedVanishing
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.DualityDegreeInduction
open IntegralDuality.ConnectingMapExactness IntegralDuality.CoefficientLongExactSequenceProof IntegralDuality.CupPairingBilinearity IntegralDuality.InducedRepExactSequence IntegralDuality.CoinducedVanishing IntegralDuality.DualSequenceLeibnizRule
variable {Γ Y S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] {𝒮 : InvariantDownwardFamily Γ Y} {n p k : ℕ}
  (tr : Hcs 𝒮 (funRep S (trivialZModPowRep Γ p k)) n →ₗ[ZMod (p ^ k)] ZMod (p ^ k))
def DualityInDegree (q : ℕ) : Prop := ∀ (A : Rep.{0} (ZMod (p ^ k)) Γ) (b : ℕ) (e : q + b = n)
  (z : Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep A)) q),
  (∀ y x, PairsG e A z y x → tr x = 0) → z = 0
theorem dualityInDegree_zero (X : HoroballGeometricDatum S 𝒮 n) (hT : TrOne X p k tr) : DualityInDegree tr 0 := by
  intro A b e z hz
  obtain rfl : b = n - 0 := by omega
  exact (hT A).1 z hz
theorem exists_pairing_rep_degree_zero (X : HoroballGeometricDatum S 𝒮 n) (hT : TrOne X p k tr) (A : Rep.{0} (ZMod (p ^ k)) Γ) (b : ℕ) (e : 0 + b = n)
    (ψ : Module.Dual (ZMod (p ^ k)) (Hcs 𝒮 (funRep S A) b)) :
    ∃ z, ∀ y x, PairsG e A z y x → tr x = ψ y := by
  obtain rfl : b = n - 0 := by omega
  exact (hT A).2 ψ
theorem keyW (hC : CupLaw) (hE : Elem) (A : Rep.{0} (ZMod (p ^ k)) Γ) {a b : ℕ} (e1 : a + 1 + b = n)
    (e2 : a + (b + 1) = n) (w : Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep (seqA A).X₁)) a)
    (hz : ∀ y x, PairsG e1 A (dlt hE (shortExact_dual Y S A) a w) y x → tr x = 0) :
    ∀ y x', PairsG e2 (seqA A).X₁ w (dlt hE (shortExact_augmentation S 𝒮 A) b y) x' → tr x' = 0 := by
  intro y x' h2
  obtain ⟨x, h1⟩ := exists_cup_pairing hC hE e1 (dlt hE (shortExact_dual Y S A) a w) y
  have hl := congrArg tr (leib hC hE A e1 e2 w y x x' h1 h2)
  rw [map_add, map_smul, hz y x h1, zero_add, map_zero] at hl
  have hs : ((-1 : ZMod (p ^ k)) ^ a) * (-1) ^ a = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc tr x' = ((-1 : ZMod (p ^ k)) ^ a * (-1) ^ a) • tr x' := by rw [hs, one_smul]
    _ = 0 := by rw [mul_smul, hl, smul_zero]
theorem step (hC : CupLaw) (hE : Elem) (X : HoroballGeometricDatum S 𝒮 n) (hp : 0 < p) (hT : TrOne X p k tr) (q : ℕ)
    (ih : DualityInDegree tr q) : DualityInDegree tr (q + 1) := by
  intro A b e z hz
  have hv := subsingleton_relative_cohomology_fun_dual_induced S A X.ne q
  obtain ⟨w, rfl⟩ : ∃ w : Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep (seqA A).X₁)) q,
      dlt hE (shortExact_dual Y S A) q w = z :=
    ((exact_connecting_map hE (shortExact_dual Y S A) q) z).1 (@Subsingleton.elim _ hv _ _)
  have e2 : q + (b + 1) = n := by omega
  have hk := keyW tr hC hE A e e2 w hz
  rcases q with _ | q
  · have hN : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne'⟩
    let α := coefMap (T := ZMod (p ^ k)) InvariantDownwardFamily.all 𝒮 (fnMap S (seqA A).f) (b + 1)
    let L : Hcs 𝒮 (funRep S (seqA A).X₁) (b + 1) →ₗ[ZMod (p ^ k)] ZMod (p ^ k) :=
      { toFun := fun y'' => tr (Classical.choose (exists_cup_pairing hC hE e2 w y''))
        map_add' := fun y y' => by
          rw [← map_add]; congr 1
          exact cup_pairing_unique hC hE (Classical.choose_spec (exists_cup_pairing hC hE e2 w (y + y')))
            (cup_pairing_add_right hC hE (Classical.choose_spec (exists_cup_pairing hC hE e2 w y))
              (Classical.choose_spec (exists_cup_pairing hC hE e2 w y')))
        map_smul' := fun t y => by
          rw [RingHom.id_apply, ← map_smul]; congr 1
          exact cup_pairing_unique hC hE (Classical.choose_spec (exists_cup_pairing hC hE e2 w (t • y)))
            (cup_pairing_smul_right hC hE t (Classical.choose_spec (exists_cup_pairing hC hE e2 w y))) }
    have hL : ∀ y'' x, PairsG e2 (seqA A).X₁ w y'' x → L y'' = tr x := fun y'' x h =>
      congrArg tr (cup_pairing_unique hC hE (Classical.choose_spec (exists_cup_pairing hC hE e2 w y'')) h)
    have hker : LinearMap.ker α ≤ LinearMap.ker L := fun y'' hy => by
      obtain ⟨y, rfl⟩ := ((exact_connecting_map hE (shortExact_augmentation S 𝒮 A) b) y'').1 hy
      obtain ⟨x', hx'⟩ := exists_cup_pairing hC hE e2 w (dlt hE (shortExact_augmentation S 𝒮 A) b y)
      exact LinearMap.mem_ker.2 ((hL _ _ hx').trans (hk y x' hx'))
    let Lb := (LinearMap.ker α).liftQ L hker ∘ₗ α.quotKerEquivRange.symm.toLinearMap
    obtain ⟨ψ, hψ⟩ := IntegralDuality.DualSequenceLeibnizRule.extend (LinearMap.range α).subtype (Submodule.injective_subtype _) Lb
    have hψα : ∀ y'', ψ (α y'') = L y'' := fun y'' => by
      refine (hψ ⟨α y'', LinearMap.mem_range_self α y''⟩).trans ?_
      show (LinearMap.ker α).liftQ L hker (α.quotKerEquivRange.symm ⟨α y'', _⟩) = L y''
      rw [LinearMap.quotKerEquivRange_symm_apply_image]
      exact Submodule.liftQ_apply _ _ _
    obtain ⟨w', hw'⟩ := exists_pairing_rep_degree_zero tr X hT (inducedFinsuppRep A) (b + 1) e2 ψ
    have hdiff : w - (mco InvariantDownwardFamily.all InvariantDownwardFamily.emp).map (fnMap S (dualMap (seqA A).f)) 0 w' = 0 := by
      refine dualityInDegree_zero tr X hT (seqA A).X₁ (b + 1) e2 _ fun y'' x h => ?_
      obtain ⟨x1, h1⟩ := exists_cup_pairing hC hE e2 w y''
      obtain ⟨x2, h2⟩ := exists_cup_pairing hC hE e2 w' (α y'')
      have h2' := cup_pairing_naturality hC hE (seqA A).f e2 w' y'' x2 h2
      have h3 := cup_pairing_add_left hC hE h1 (cup_pairing_smul_left hC hE (-1) h2')
      rw [neg_one_smul, ← sub_eq_add_neg, neg_one_smul, ← sub_eq_add_neg] at h3
      rw [cup_pairing_unique hC hE h h3, map_sub, ← hL _ _ h1, hw' _ _ h2]
      exact sub_eq_zero.2 (hψα y'').symm
    rw [sub_eq_zero] at hdiff
    rw [hdiff]
    exact ((exact_map_connecting hE (shortExact_dual Y S A) 0) _).2 ⟨w', rfl⟩
  · have hw : w = 0 := ih (seqA A).X₁ (b + 1) e2 w fun y'' x' h => by
      have hv1 := subsingleton_compact_cohomology_fun_induced S A X (b + 1) (by omega)
      obtain ⟨y, rfl⟩ : ∃ y, dlt hE (shortExact_augmentation S 𝒮 A) b y = y'' :=
        ((exact_connecting_map hE (shortExact_augmentation S 𝒮 A) b) y'').1 (@Subsingleton.elim _ hv1 _ _)
      exact hk y x' h
    rw [hw]
    exact map_zero _
theorem main (hC : CupLaw) (hE : Elem) (X : HoroballGeometricDatum S 𝒮 n) (hp : 0 < p) (hT : TrOne X p k tr) (q : ℕ) : DualityInDegree tr q := by
  induction q with
  | zero => exact dualityInDegree_zero tr X hT
  | succ q ih => exact step tr hC hE X hp hT q ih
end IntegralDuality.DualityDegreeInduction
end
end
section
noncomputable section
namespace IntegralDuality
theorem psiBij_of (hC : CupLaw) : PsiBij := by
  intro Γ Y S _ _ _ 𝒮 n X p k tr hp hT A q hq z hz
  exact IntegralDuality.DualityDegreeInduction.main tr hC IntegralDuality.elem X hp hT q A (n - q) (Nat.add_sub_cancel' hq) z hz
end IntegralDuality
end
end
section
noncomputable section
namespace IntegralDuality
theorem intDual : IntDual := intDual_of cupLaw trEx (psiBij_of cupLaw)
end IntegralDuality
end
end
