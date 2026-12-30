import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.IwahoriModelModification
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.ReducedCountTransport
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.CornerCell
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.CartesianArrows
import Gln.Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.NearbyCyclesUnit
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace KernelRealisationAlgebra
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable (Rl : ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), (∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b) →
  (A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) → Prop)

def KernelRelationComp : Prop := ∀ A'' A' A s'' s' s T' T ρ' ρ, A''.HasProperBaseChange Λ → A'.HasProperBaseChange Λ → Rl A'' A' s'' s' T' ρ' → Rl A' A s' s T ρ →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∉ s'.L → ρ x x' = 0) →
    Rl A'' A s'' s (fun b => T b ∘ₗ T' b) fun x => lin ρ' (ρ x)

def KernelRealisationLinearComb : Prop := ∀ A' A s' s T₁ T₂ ρ₁ ρ₂ (a₁ a₂ : ℤ), A'.HasProperBaseChange Λ → Rl A' A s' s T₁ ρ₁ → Rl A' A s' s T₂ ρ₂ →
    Rl A' A s' s (fun b => a₁ • T₁ b + a₂ • T₂ b) fun x => a₁ • ρ₁ x + a₂ • ρ₂ x

def KernelRelationVanishing : Prop := ∀ A' A s' s T ρ, Rl A' A s' s T ρ →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ x x' = 0) → ∀ b, T b = 0

def IsRealisedByKernelLocallyClosed {A' A : IntegralModel₂ O K} (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (T : ∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b)
    (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) : Prop :=
  ∃ ρ₀, Rl A' A s' s T ρ₀ ∧ ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ₀ x x' = ρ x x'

variable {Rl}

theorem isRealisedByKernelLocallyClosed_of_isRealised {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} {T : ∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b}
    {ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ} (h : Rl A' A s' s T ρ) : IsRealisedByKernelLocallyClosed Rl s' s T ρ :=
  ⟨ρ, h, fun _ _ _ _ => rfl⟩

theorem congr {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} {T : ∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b}
    {ρ ρ₂ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ} (h : IsRealisedByKernelLocallyClosed Rl s' s T ρ)
    (e : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ x x' = ρ₂ x x') : IsRealisedByKernelLocallyClosed Rl s' s T ρ₂ := by
  obtain ⟨ρ₀, h0, he⟩ := h
  exact ⟨ρ₀, h0, fun x hx x' hx' => (he x hx x' hx').trans (e x hx x' hx')⟩

theorem congr_map {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} {T T₂ : ∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b}
    {ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ} (h : IsRealisedByKernelLocallyClosed Rl s' s T ρ) (e : T = T₂) : IsRealisedByKernelLocallyClosed Rl s' s T₂ ρ := e ▸ h

theorem lin_eq_on {A' A : Type} {L' : Set A'} (ρ₀ ρ' : A' → A →₀ ℤ) (v : A' →₀ ℤ) (x'' : A)
    (hv : ∀ x', v x' ≠ 0 → x' ∈ L') (he : ∀ x' ∈ L', ρ₀ x' x'' = ρ' x' x'') : lin ρ₀ v x'' = lin ρ' v x'' := by
  simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun x' hx' => ?_
  simp only [Finsupp.smul_apply, he x' (hv x' (Finsupp.mem_support_iff.mp hx'))]

theorem comp (r2 : KernelRelationComp Rl) {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
    {T' : ∀ b, HS Λ A'' s'' b →ₗ[Λ] HS Λ A' s' b} {T : ∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b}
    {ρ' : A'.SpecialFibrePoints₂ → A''.SpecialFibrePoints₂ →₀ ℤ} {ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ} (p'' : A''.HasProperBaseChange Λ) (p' : A'.HasProperBaseChange Λ)
    (hT' : IsRealisedByKernelLocallyClosed Rl s'' s' T' ρ') (hT : Rl A' A s' s T ρ)
    (hs : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∉ s'.L → ρ x x' = 0) :
    IsRealisedByKernelLocallyClosed Rl s'' s (fun b => T b ∘ₗ T' b) fun x => lin ρ' (ρ x) := by
  obtain ⟨ρ₀, h0, he⟩ := hT'
  refine ⟨fun x => lin ρ₀ (ρ x), r2 _ _ _ _ _ _ _ _ _ _ p'' p' h0 hT hs, fun x hx x'' hx'' => ?_⟩
  exact lin_eq_on (L' := {x' : A'.SpecialFibrePoints₂ | x'.pt ∈ s'.L}) ρ₀ ρ' (ρ x) x''
    (fun x' h' => by_contra fun hn => h' (hs x hx x' hn)) fun x' hx' => he x' hx' x'' hx''

theorem comb (r3 : KernelRealisationLinearComb Rl) {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} {T₁ T₂ : ∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b}
    {ρ₁ ρ₂ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ} (a₁ a₂ : ℤ) (p' : A'.HasProperBaseChange Λ) (h₁ : IsRealisedByKernelLocallyClosed Rl s' s T₁ ρ₁) (h₂ : IsRealisedByKernelLocallyClosed Rl s' s T₂ ρ₂) :
    IsRealisedByKernelLocallyClosed Rl s' s (fun b => a₁ • T₁ b + a₂ • T₂ b) fun x => a₁ • ρ₁ x + a₂ • ρ₂ x := by
  obtain ⟨σ₁, g₁, e₁⟩ := h₁
  obtain ⟨σ₂, g₂, e₂⟩ := h₂
  refine ⟨fun x => a₁ • σ₁ x + a₂ • σ₂ x, r3 _ _ _ _ _ _ _ _ a₁ a₂ p' g₁ g₂, fun x hx x' hx' => ?_⟩
  simp only [Finsupp.add_apply, Finsupp.smul_apply, e₁ x hx x' hx', e₂ x hx x' hx']

theorem uniq (r3 : KernelRealisationLinearComb Rl) (r4 : KernelRelationVanishing Rl) {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
    {T₁ T₂ : ∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b} {ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ} (p' : A'.HasProperBaseChange Λ)
    (h₁ : IsRealisedByKernelLocallyClosed Rl s' s T₁ ρ) (h₂ : IsRealisedByKernelLocallyClosed Rl s' s T₂ ρ) (b : ℤ) : T₁ b = T₂ b := by
  obtain ⟨σ, g, e⟩ := comb r3 1 (-1) p' h₁ h₂
  have hz := r4 _ _ _ _ _ _ g (fun x hx x' hx' => by
    rw [e x hx x' hx']; simp) b
  have : (1 : ℤ) • T₁ b + (-1 : ℤ) • T₂ b = T₁ b - T₂ b := by
    rw [one_smul, neg_one_smul, sub_eq_add_neg]
  rw [this] at hz
  exact sub_eq_zero.mp hz

theorem lin_single {α β : Type} (f : α → β) (v : α →₀ ℤ) :
    lin (fun x => Finsupp.single (f x) 1) v = v.mapDomain f := by
  simp [lin, Finsupp.linearCombination_apply, Finsupp.mapDomain]

theorem lin_single' {α β : Type} (ρ : α → β →₀ ℤ) (a : α) : lin ρ (Finsupp.single a 1) = ρ a := by
  simp [lin]

end KernelRealisationAlgebra
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
set_option linter.unusedSectionVars false
namespace PullbackCountSupport
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}

theorem pullbackCount_support {P P₀ : Type} {φ : P → P₀} {L₀ : Set P₀} {hφ : Set.InjOn φ (φ ⁻¹' L₀)} {r : P₀ → P₀ →₀ ℤ}
    {x x' : P} (h : TransportedCounts.pullbackCount φ L₀ hφ r x x' ≠ 0) : φ x ∈ L₀ ∧ φ x' ∈ L₀ ∧ r (φ x) (φ x') ≠ 0 := by
  rw [TransportedCounts.pullbackCount_apply] at h
  split_ifs at h with hc
  · exact ⟨hc.1, hc.2, h⟩
  · exact absurd rfl h

theorem mapDomain_pullbackCount {P P₀ : Type} (φ : P → P₀) (L₀ : Set P₀) (hφ : Set.InjOn φ (φ ⁻¹' L₀)) (r : P₀ → P₀ →₀ ℤ) (x : P)
    (hx : φ x ∈ L₀) (hr : ∀ y, r (φ x) y ≠ 0 → y ∈ L₀) (hs : ∀ y ∈ L₀, ∃ x', φ x' = y) :
    (TransportedCounts.pullbackCount φ L₀ hφ r x).mapDomain φ = r (φ x) := by
  have hu : ∀ z, TransportedCounts.pullbackCount φ L₀ hφ r x z ≠ 0 → z ∈ φ ⁻¹' L₀ := fun z hz => (pullbackCount_support hz).2.1
  ext y
  by_cases hy : y ∈ L₀
  · obtain ⟨x', rfl⟩ := hs y hy
    rw [FinsuppPullbackInjOn.mapDomain_mem hφ hu hy, TransportedCounts.pullbackCount_apply, if_pos ⟨hx, hy⟩]
  · rw [FinsuppPullbackInjOn.mapDomain_eq_zero_of_forall_ne hu fun z hz e => hy (by rw [← e]; exact hz)]
    by_contra hne
    exact hy (hr y (Ne.symm hne))

variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}

include hL in
theorem mem_parahoricLocus_iff (c : IwahoriCoverData.SwapTransportData Λ w b) (x : c.μP.B.SpecialFibrePoints₂) :
    x.pt ∈ c.sP.L ↔ (x.map c.μP.a c.μP.ov).pt ∈ w.YP ∧ (x.map c.μP.a c.μP.ov).pt ∉ w.Z := by
  obtain ⟨y, rfl⟩ := LocusPointBijection.lift hL x
  rw [LocusPointBijection.mem_L c.repsP y, ← PointMapFunctoriality.red_map, w.lim.mem]
  simp only [DegreeSwap.pm, DegreeSwap.tN, DegreeSwap.pointsReducingIntoZ, Set.mem_ofPred_eq, Set.mem_univ, not_exists, not_not, true_and]

include hL in
theorem mem_locallyClosed_iff_map_mem_stratum (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) (x : c.μ.B.SpecialFibrePoints₂) :
    x.pt ∈ c.sc.L ↔ (x.map c.μ.a c.μ.ov).pt ∈ S.Y d := by
  obtain ⟨y, rfl⟩ := LocusPointBijection.lift hL x
  rw [LocusPointBijection.mem_L c.repsC y, ← PointMapFunctoriality.red_map, (S.lim d hd).mem]
  simp only [Sys.starShriekPiece, Set.mem_ofPred_eq, Set.mem_univ, true_and, not_exists, not_and, not_not, not_lt]
  constructor
  · rintro ⟨hN, hi⟩ j
    by_cases e : j = i
    · subst e; exact le_antisymm hi (CornerStability.deg_ge w _ hN)
    · exact hN j e
  · intro hj
    exact ⟨fun j _ => hj j, (hj i).le⟩

include hL in
theorem cover_pieces_mem_locallyClosed_iff (c : IwahoriCoverData.SwapTransportData Λ w b) (x : c.μ.B.SpecialFibrePoints₂) : x.pt ∈ c.sr.L ↔ x.pt ∈ c.sc.L := by
  obtain ⟨y, rfl⟩ := LocusPointBijection.lift hL x
  rw [RestrictedPieceLimit.reps_L c.μ c.sr _ c.repsR y, RestrictedPieceLimit.reps_L c.μ c.sc _ c.repsC y, CornerBoundaryAdmissibility.sr_L w]

include h hl hL in
theorem injOn_preimage_parahoricOpen (c : IwahoriCoverData.SwapTransportData Λ w b) : Set.InjOn (fun x : c.μP.B.SpecialFibrePoints₂ => x.map c.μP.a c.μP.ov)
    ((fun x : c.μP.B.SpecialFibrePoints₂ => x.map c.μP.a c.μP.ov) ⁻¹' {x₀ : w.XP.SpecialFibrePoints₂ | x₀.pt ∈ w.YP}) := by
  intro x₁ h₁ x₂ _ he
  have : IsIso (c.μP.a ∣_ w.YP) := c.fineP _ _ _ w.lim
  exact PointMapFunctoriality.closedPoint_map_inj_of_mem_isoLocus c.μP.a c.μP.ov w.YP ((h.md O K hl hL).1 c.μP.B).2.2.2.2.2.1 h₁ he

include h hl hL in
theorem injOn_preimage_cellOpen (c : IwahoriCoverData.SwapTransportData Λ w b) : Set.InjOn (fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov)
    ((fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov) ⁻¹' {x₀ : S.X.SpecialFibrePoints₂ | x₀.pt ∈ S.Y d}) := by
  intro x₁ h₁ x₂ _ he
  have := c.isoX
  exact PointMapFunctoriality.closedPoint_map_inj_of_mem_isoLocus c.μ.a c.μ.ov (S.Y d) ((h.md O K hl hL).1 c.μ.B).2.2.2.2.2.1 h₁ he

include h hl hL in
theorem injOn_parahoric_locallyClosed (c : IwahoriCoverData.SwapTransportData Λ w b) : Set.InjOn (fun x : c.μP.B.SpecialFibrePoints₂ => x.map c.μP.a c.μP.ov) {x | x.pt ∈ c.sP.L} :=
  fun x₁ h₁ x₂ h₂ he => injOn_preimage_parahoricOpen h hl hL c ((mem_parahoricLocus_iff hL c x₁).mp h₁).1 ((mem_parahoricLocus_iff hL c x₂).mp h₂).1 he

include hL in
theorem mem_cellOpen_of_operatorCount_ne_zero (x₀ : S.X.SpecialFibrePoints₂) (hx : x₀.pt ∈ S.Y d) (y : S.X.SpecialFibrePoints₂) (hy : w.ρU false x₀ y ≠ 0) : y.pt ∈ S.Y d := by
  have hR := w.hρU false
  rw [SpecialPointUniqueness.degree_add_ite_false] at hR
  obtain ⟨y₀, rfl⟩ := LocusPointBijection.lift hL x₀
  by_contra hn
  exact hy ((hR y₀ hx).2 y hn)

include hL in
theorem swapCount_map_eq_mapDomain (x₀ : S.X.SpecialFibrePoints₂) (hx : x₀.pt ∈ S.Y d) :
    w.ρS false (x₀.map w.p.π w.p.ov) = (w.ρU false x₀).mapDomain fun x => x.map w.p.π w.p.ov := by
  have := w.hρS false x₀
  rw [SpecialPointUniqueness.degree_add_ite_false] at this
  exact this hx

end PullbackCountSupport
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
set_option linter.unusedSectionVars false
namespace SwapKernel
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}

def conjugatedOperatorCount (c : IwahoriCoverData.SwapTransportData Λ w b) [Nonempty c.μ.B.SpecialFibrePoints₂] (hX : Set.InjOn (fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov)
    ((fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov) ⁻¹' {x₀ : S.X.SpecialFibrePoints₂ | x₀.pt ∈ S.Y d})) (x : c.μP.B.SpecialFibrePoints₂) : c.μP.B.SpecialFibrePoints₂ →₀ ℤ :=
  (TransportedCounts.pullbackCount (fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov) {x₀ : S.X.SpecialFibrePoints₂ | x₀.pt ∈ S.Y d} hX (w.ρU false)
    (InverseKernelExistence.beta c x)).mapDomain fun x => x.map c.p'.π c.p'.ov

include h h1 hl hL

theorem conjugatedOperatorCount_support (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) [Nonempty c.μ.B.SpecialFibrePoints₂] (hX : Set.InjOn (fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov)
    ((fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov) ⁻¹' {x₀ : S.X.SpecialFibrePoints₂ | x₀.pt ∈ S.Y d})) (x x' : c.μP.B.SpecialFibrePoints₂)
    (hk : conjugatedOperatorCount c hX x x' ≠ 0) : x'.pt ∈ c.sP.L := by
  classical
  have hm := Finsupp.mapDomain_support (f := fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.p'.π c.p'.ov) (Finsupp.mem_support_iff.mpr hk)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
  have hz' := (PullbackCountSupport.pullbackCount_support (Finsupp.mem_support_iff.mp hz)).2.1
  have hzc := (PullbackCountSupport.mem_locallyClosed_iff_map_mem_stratum hL hd c z).mpr hz'
  exact (PointSquareBijection.fwd h h1 hl hL hd c z ((PullbackCountSupport.cover_pieces_mem_locallyClosed_iff hL c z).mpr hzc)).1

theorem mapDomain_conjugatedOperatorCount (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) [Nonempty c.μ.B.SpecialFibrePoints₂] (hX : Set.InjOn (fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov)
    ((fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov) ⁻¹' {x₀ : S.X.SpecialFibrePoints₂ | x₀.pt ∈ S.Y d})) {x : c.μP.B.SpecialFibrePoints₂} (hx : x.pt ∈ c.sP.L) :
    (conjugatedOperatorCount c hX x).mapDomain (fun x => x.map c.μP.a c.μP.ov) = w.ρS false (x.map c.μP.a c.μP.ov) := by
  obtain ⟨hb1, hb2⟩ := InverseKernelExistence.beta_mem_and_map_eq h h1 hl hL hd c x hx
  have hbY := (PullbackCountSupport.mem_locallyClosed_iff_map_mem_stratum hL hd c _).mp ((PullbackCountSupport.cover_pieces_mem_locallyClosed_iff hL c _).mp hb1)
  rw [conjugatedOperatorCount, ← Finsupp.mapDomain_comp]
  have e : ((fun x : c.μP.B.SpecialFibrePoints₂ => x.map c.μP.a c.μP.ov) ∘ fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.p'.π c.p'.ov) =
      (fun x : S.X.SpecialFibrePoints₂ => x.map w.p.π w.p.ov) ∘ fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov := by
    funext z; exact SpecialPointUniqueness.iwahoriCover_closedPoint_map_comm c z
  rw [e, Finsupp.mapDomain_comp, PullbackCountSupport.mapDomain_pullbackCount (fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov) {x₀ : S.X.SpecialFibrePoints₂ | x₀.pt ∈ S.Y d} _ _ _ hbY (fun y hy => PullbackCountSupport.mem_cellOpen_of_operatorCount_ne_zero (w := w) hL _ hbY y hy)
    (fun y _ => by obtain ⟨x', hx'⟩ := PointMapFunctoriality.exists_closedPoint_map_eq hL c.μ ((h.md O K hl hL).2.2.1 S.X c.μ).2.1 y; exact ⟨x', hx'⟩), ← PullbackCountSupport.swapCount_map_eq_mapDomain (w := w) hL _ hbY,
    ← SpecialPointUniqueness.iwahoriCover_closedPoint_map_comm, hb2]

theorem conjugatedOperatorCount_apply (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) [Nonempty c.μ.B.SpecialFibrePoints₂] (hX : Set.InjOn (fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov)
    ((fun x : c.μ.B.SpecialFibrePoints₂ => x.map c.μ.a c.μ.ov) ⁻¹' {x₀ : S.X.SpecialFibrePoints₂ | x₀.pt ∈ S.Y d})) {x x'' : c.μP.B.SpecialFibrePoints₂}
    (hx : x.pt ∈ c.sP.L) (hx'' : x''.pt ∈ c.sP.L) :
    conjugatedOperatorCount c hX x x'' = w.ρS false (x.map c.μP.a c.μP.ov) (x''.map c.μP.a c.μP.ov) := by
  rw [← mapDomain_conjugatedOperatorCount h h1 hl hL hd c hX hx]
  exact (FinsuppPullbackInjOn.mapDomain_mem (PullbackCountSupport.injOn_parahoric_locallyClosed h hl hL c) (conjugatedOperatorCount_support h h1 hl hL hd c hX x) hx'').symm


end SwapKernel
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
set_option linter.unusedSectionVars false
namespace ParahoricKernelChain
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}
include h h1 hl hL

theorem parahoricKernel_support (c : IwahoriCoverData.SwapTransportData Λ w b) (g : Option {g // g ≠ S.st i}) (hg : g = none ∨ g = some w.g₁ ∨ g = some w.g₂)
    {x : c.μP.B.SpecialFibrePoints₂} (hx : x.pt ∈ c.sP.L) (x' : c.μP.B.SpecialFibrePoints₂)
    (hk : TransportedCounts.pullbackCount (ParahoricKernelRealisation.φP c) (ParahoricKernelRealisation.ParahoricPointsInLocus w) (ParahoricKernelRealisation.iwahoriCover_injOn_parahoricMap h h1 hl hL c) (w.ρ g) x x' ≠ 0) : x'.pt ∈ c.sP.L := by
  obtain ⟨-, -, h3⟩ := PullbackCountSupport.pullbackCount_support hk
  exact (PullbackCountSupport.mem_parahoricLocus_iff hL c x').mpr (ReducedRelationSupport.supp h hl hL g hg _ ((PullbackCountSupport.mem_parahoricLocus_iff hL c x).mp hx) _ h3)

theorem mapDomain_parahoricKernel (c : IwahoriCoverData.SwapTransportData Λ w b) (g : Option {g // g ≠ S.st i}) (hg : g = none ∨ g = some w.g₁ ∨ g = some w.g₂)
    {x : c.μP.B.SpecialFibrePoints₂} (hx : x.pt ∈ c.sP.L) :
    (TransportedCounts.pullbackCount (ParahoricKernelRealisation.φP c) (ParahoricKernelRealisation.ParahoricPointsInLocus w) (ParahoricKernelRealisation.iwahoriCover_injOn_parahoricMap h h1 hl hL c) (w.ρ g) x).mapDomain
      (fun x => x.map c.μP.a c.μP.ov) = w.ρ g (x.map c.μP.a c.μP.ov) := by
  have hx' := (PullbackCountSupport.mem_parahoricLocus_iff hL c x).mp hx
  exact PullbackCountSupport.mapDomain_pullbackCount (ParahoricKernelRealisation.φP c) (ParahoricKernelRealisation.ParahoricPointsInLocus w) _ _ _ hx'.1
    (fun y hy => (ReducedRelationSupport.supp h hl hL g hg _ hx' y hy).1)
    (fun y _ => by obtain ⟨x', hx'⟩ := PointMapFunctoriality.exists_closedPoint_map_eq hL c.μP ((h.md O K hl hL).2.2.1 w.XP c.μP).2.1 y; exact ⟨x', hx'⟩)

theorem parahoricKernel_apply (c : IwahoriCoverData.SwapTransportData Λ w b) (g : Option {g // g ≠ S.st i}) {x x'' : c.μP.B.SpecialFibrePoints₂} (hx : x.pt ∈ c.sP.L)
    (hx'' : x''.pt ∈ c.sP.L) :
    TransportedCounts.pullbackCount (ParahoricKernelRealisation.φP c) (ParahoricKernelRealisation.ParahoricPointsInLocus w) (ParahoricKernelRealisation.iwahoriCover_injOn_parahoricMap h h1 hl hL c) (w.ρ g) x x'' =
      w.ρ g (x.map c.μP.a c.μP.ov) (x''.map c.μP.a c.μP.ov) := by
  rw [TransportedCounts.pullbackCount_apply, if_pos ⟨((PullbackCountSupport.mem_parahoricLocus_iff hL c x).mp hx).1, ((PullbackCountSupport.mem_parahoricLocus_iff hL c x'').mp hx'').1⟩]
  rfl

variable (Rl : ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), (∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b) →
  (A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) → Prop)

theorem chain (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) [Nonempty c.μ.B.SpecialFibrePoints₂] (r2 : KernelRealisationAlgebra.KernelRelationComp Rl)
    {I : ∀ b, HS Λ c.μ.B c.sr b →ₗ[Λ] HS Λ c.μP.B c.sP b} {Di : ∀ b, HS Λ c.μ.B c.sr b →ₗ[Λ] HS Λ c.μ.B c.sc b}
    {U : ∀ b, HS Λ c.μ.B c.sc b →ₗ[Λ] HS Λ c.μ.B c.sc b} {Y : ∀ b, HS Λ c.μP.B c.sP b →ₗ[Λ] HS Λ c.μ.B c.sr b}
    {ρY : c.μ.B.SpecialFibrePoints₂ → c.μP.B.SpecialFibrePoints₂ →₀ ℤ}
    (hI : Rl c.μ.B c.μP.B c.sr c.sP I fun x => Finsupp.single (InverseKernelExistence.beta c x) 1)
    (hD : Rl c.μ.B c.μ.B c.sc c.sr (dgo Λ c.μ.B c.sc c.sr) fun x => Finsupp.single x 1)
    (hU : Rl c.μ.B c.μ.B c.sc c.sc U (TransportedCounts.pullbackCount (ParahoricKernelRealisation.φX c) (ParahoricKernelRealisation.PointsInDegreeLocus S d) (ParahoricKernelRealisation.iwahoriCover_injOn_iwahoriMap h h1 hl hL c) (w.ρU false)))
    (hDi : Rl c.μ.B c.μ.B c.sr c.sc Di fun x => Finsupp.single x 1)
    (hY : KernelRealisationAlgebra.IsRealisedByKernelLocallyClosed Rl c.sP c.sr Y ρY) :
    KernelRealisationAlgebra.IsRealisedByKernelLocallyClosed Rl c.sP c.sP (fun b => I b ∘ₗ (dgo Λ c.μ.B c.sc c.sr b ∘ₗ (U b ∘ₗ (Di b ∘ₗ Y b))))
      (fun x => lin ρY (TransportedCounts.pullbackCount (ParahoricKernelRealisation.φX c) (ParahoricKernelRealisation.PointsInDegreeLocus S d) (ParahoricKernelRealisation.iwahoriCover_injOn_iwahoriMap h h1 hl hL c) (w.ρU false)
        (InverseKernelExistence.beta c x))) := by
  classical
  have pP := PieceMapBijectivity.pbP h h1 hl hL c
  have pX := PieceMapBijectivity.pbX h h1 hl hL c
  have s1 := KernelRealisationAlgebra.comp r2 pP pX hY hDi fun x hx x' hx' => by
    rw [Finsupp.single_apply, if_neg]; rintro rfl; exact hx' ((PullbackCountSupport.cover_pieces_mem_locallyClosed_iff hL c x).mpr hx)
  have s2 := KernelRealisationAlgebra.comp r2 pP pX s1 hU fun x hx x' hx' => by
    rw [TransportedCounts.pullbackCount_apply, if_neg]; rintro ⟨-, h2⟩; exact hx' ((PullbackCountSupport.mem_locallyClosed_iff_map_mem_stratum hL hd c x').mpr h2)
  have s3 := KernelRealisationAlgebra.comp r2 pP pX s2 hD fun x hx x' hx' => by
    rw [Finsupp.single_apply, if_neg]; rintro rfl; exact hx' ((PullbackCountSupport.cover_pieces_mem_locallyClosed_iff hL c x).mp hx)
  have s4 := KernelRealisationAlgebra.comp r2 pP pX s3 hI fun x hx x' hx' => by
    rw [Finsupp.single_apply, if_neg]; rintro rfl; exact hx' (InverseKernelExistence.beta_mem_and_map_eq h h1 hl hL hd c x hx).1
  refine KernelRealisationAlgebra.congr s4 fun x _ x' _ => ?_
  simp only [KernelRealisationAlgebra.lin_single']

end ParahoricKernelChain
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial
set_option linter.unusedSectionVars false
namespace KernelOperatorLinearity₂
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q B r : ℕ}
theorem lin_map {α β γ : Type} (ρ : β → α →₀ ℤ) (f : γ → β) (v : γ →₀ ℤ) :
    lin (fun y => ρ (f y)) v = lin ρ (v.mapDomain f) := by
  rw [lin, lin, Finsupp.linearCombination_mapDomain]; rfl

variable {l : ℕ} [CharZero K] (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K)
  {S : Sys (K := K) ν n q B r} {d : S.J → ℕ} {i : S.J} {w : DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i} {b : ℤ}
  (Rl : ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), (∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b) →
    (A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) → Prop)
include h h1 hl hL

theorem main (hd : d ∈ S.Cl) (c : IwahoriCoverData.SwapTransportData Λ w b) [Nonempty c.μ.B.SpecialFibrePoints₂] (r2 : KernelRealisationAlgebra.KernelRelationComp Rl) (r3 : KernelRealisationAlgebra.KernelRealisationLinearComb Rl)
    (r4 : KernelRealisationAlgebra.KernelRelationVanishing Rl)
    {I : ∀ b, HS Λ c.μ.B c.sr b →ₗ[Λ] HS Λ c.μP.B c.sP b} {Di : ∀ b, HS Λ c.μ.B c.sr b →ₗ[Λ] HS Λ c.μ.B c.sc b}
    {U : ∀ b, HS Λ c.μ.B c.sc b →ₗ[Λ] HS Λ c.μ.B c.sc b} {T U₁ U₂ : ∀ b, HS Λ c.μP.B c.sP b →ₗ[Λ] HS Λ c.μP.B c.sP b}
    (hI : Rl c.μ.B c.μP.B c.sr c.sP I fun x => Finsupp.single (InverseKernelExistence.beta c x) 1)
    (hD : Rl c.μ.B c.μ.B c.sc c.sr (dgo Λ c.μ.B c.sc c.sr) fun x => Finsupp.single x 1)
    (hU : Rl c.μ.B c.μ.B c.sc c.sc U (TransportedCounts.pullbackCount (ParahoricKernelRealisation.φX c) (ParahoricKernelRealisation.PointsInDegreeLocus S d) (ParahoricKernelRealisation.iwahoriCover_injOn_iwahoriMap h h1 hl hL c) (w.ρU false)))
    (hDi : Rl c.μ.B c.μ.B c.sr c.sc Di fun x => Finsupp.single x 1)
    (hG : Rl c.μP.B c.μ.B c.sP c.sr (c.γ.op Λ c.sP c.sr) fun x => Finsupp.single (x.map c.p'.π c.p'.ov) 1)
    (hT : Rl c.μP.B c.μP.B c.sP c.sP T (TransportedCounts.pullbackCount (ParahoricKernelRealisation.φP c) (ParahoricKernelRealisation.ParahoricPointsInLocus w) (ParahoricKernelRealisation.iwahoriCover_injOn_parahoricMap h h1 hl hL c) (w.ρ none)))
    (hU₁ : Rl c.μP.B c.μP.B c.sP c.sP U₁
      (TransportedCounts.pullbackCount (ParahoricKernelRealisation.φP c) (ParahoricKernelRealisation.ParahoricPointsInLocus w) (ParahoricKernelRealisation.iwahoriCover_injOn_parahoricMap h h1 hl hL c) (w.ρ (some w.g₁))))
    (hU₂ : Rl c.μP.B c.μP.B c.sP c.sP U₂
      (TransportedCounts.pullbackCount (ParahoricKernelRealisation.φP c) (ParahoricKernelRealisation.ParahoricPointsInLocus w) (ParahoricKernelRealisation.iwahoriCover_injOn_parahoricMap h h1 hl hL c) (w.ρ (some w.g₂)))) :
    (∀ b', I b' ∘ₗ (dgo Λ c.μ.B c.sc c.sr b' ∘ₗ (U b' ∘ₗ (Di b' ∘ₗ (c.γ.op Λ c.sP c.sr b' ∘ₗ T b')))) =
      T b' ∘ₗ (I b' ∘ₗ (dgo Λ c.μ.B c.sc c.sr b' ∘ₗ (U b' ∘ₗ (Di b' ∘ₗ c.γ.op Λ c.sP c.sr b'))))) ∧
    ∀ b', I b' ∘ₗ (dgo Λ c.μ.B c.sc c.sr b' ∘ₗ (U b' ∘ₗ (Di b' ∘ₗ (c.γ.op Λ c.sP c.sr b' ∘ₗ T b')))) =
      w.a false • (I b' ∘ₗ (dgo Λ c.μ.B c.sc c.sr b' ∘ₗ (U b' ∘ₗ (Di b' ∘ₗ (c.γ.op Λ c.sP c.sr b' ∘ₗ
        (I b' ∘ₗ (dgo Λ c.μ.B c.sc c.sr b' ∘ₗ (U b' ∘ₗ (Di b' ∘ₗ c.γ.op Λ c.sP c.sr b'))))))))) +
      ((q : ℤ) ^ w.b false) • (U₂ b' ∘ₗ U₁ b') := by
  classical
  have pP := PieceMapBijectivity.pbP h h1 hl hL c
  have hX := ParahoricKernelRealisation.iwahoriCover_injOn_iwahoriMap h h1 hl hL c
  have sG : ∀ x : c.μ.B.SpecialFibrePoints₂, x.pt ∈ c.sr.L → ∀ x' : c.μP.B.SpecialFibrePoints₂, x'.pt ∉ c.sP.L →
      Finsupp.single (x.map c.p'.π c.p'.ov) (1 : ℤ) x' = 0 := fun x hx x' hx' => by
    rw [Finsupp.single_apply, if_neg]; rintro rfl; exact hx' (PointSquareBijection.fwd h h1 hl hL hd c x hx).1
  have hK := KernelRealisationAlgebra.congr (ParahoricKernelChain.chain h h1 hl hL Rl hd c r2 hI hD hU hDi (KernelRealisationAlgebra.isRealisedByKernelLocallyClosed_of_isRealised hG))
    (ρ₂ := SwapKernel.conjugatedOperatorCount c hX) fun x _ x' _ => by rw [KernelRealisationAlgebra.lin_single]; rfl
  have kX : ∀ {X : ∀ b, HS Λ c.μP.B c.sP b →ₗ[Λ] HS Λ c.μP.B c.sP b} {ρX}, KernelRealisationAlgebra.IsRealisedByKernelLocallyClosed Rl c.sP c.sP X ρX →
      KernelRealisationAlgebra.IsRealisedByKernelLocallyClosed Rl c.sP c.sP (fun b => I b ∘ₗ (dgo Λ c.μ.B c.sc c.sr b ∘ₗ (U b ∘ₗ (Di b ∘ₗ
        (c.γ.op Λ c.sP c.sr b ∘ₗ X b))))) fun x => lin ρX (SwapKernel.conjugatedOperatorCount c hX x) := fun {X ρX} hXr => by
    refine KernelRealisationAlgebra.congr (ParahoricKernelChain.chain h h1 hl hL Rl hd c r2 hI hD hU hDi (KernelRealisationAlgebra.comp r2 pP pP hXr hG sG))
      fun x _ x' _ => ?_
    simp only [KernelRealisationAlgebra.lin_single']
    rw [lin_map]; rfl
  have hF1 := kX (KernelRealisationAlgebra.isRealisedByKernelLocallyClosed_of_isRealised hT)
  have hF2 := KernelRealisationAlgebra.comp r2 pP pP hK hT fun x hx x' hx' => by
    by_contra hne; exact hx' (ParahoricKernelChain.parahoricKernel_support h h1 hl hL c none (Or.inl rfl) hx x' hne)
  have hF3 := kX hK
  have hF4 := KernelRealisationAlgebra.comp r2 pP pP (KernelRealisationAlgebra.isRealisedByKernelLocallyClosed_of_isRealised hU₁) hU₂ fun x hx x' hx' => by
    by_contra hne; exact hx' (ParahoricKernelChain.parahoricKernel_support h h1 hl hL c _ (Or.inr (Or.inr rfl)) hx x' hne)
  have E1 : ∀ x : c.μP.B.SpecialFibrePoints₂, x.pt ∈ c.sP.L → ∀ x'' : c.μP.B.SpecialFibrePoints₂, x''.pt ∈ c.sP.L →
      lin (TransportedCounts.pullbackCount (ParahoricKernelRealisation.φP c) (ParahoricKernelRealisation.ParahoricPointsInLocus w) (ParahoricKernelRealisation.iwahoriCover_injOn_parahoricMap h h1 hl hL c) (w.ρ none)) (SwapKernel.conjugatedOperatorCount c hX x) x'' =
      lin (w.ρ none) (w.ρS false (x.map c.μP.a c.μP.ov)) (x''.map c.μP.a c.μP.ov) := by
    intro x hx x'' hx''
    rw [FinsuppPullbackInjOn.lin_pull (f := fun x : c.μP.B.SpecialFibrePoints₂ => x.map c.μP.a c.μP.ov) (L := {x | x.pt ∈ c.sP.L}) _ (w.ρ none) _
      (SwapKernel.conjugatedOperatorCount_support h h1 hl hL hd c hX x) hx'' (fun y hy => ParahoricKernelChain.parahoricKernel_apply h h1 hl hL c none hy hx''),
      SwapKernel.mapDomain_conjugatedOperatorCount h h1 hl hL hd c hX hx]
  have E2 : ∀ x : c.μP.B.SpecialFibrePoints₂, x.pt ∈ c.sP.L → ∀ x'' : c.μP.B.SpecialFibrePoints₂, x''.pt ∈ c.sP.L →
      lin (SwapKernel.conjugatedOperatorCount c hX) (TransportedCounts.pullbackCount (ParahoricKernelRealisation.φP c) (ParahoricKernelRealisation.ParahoricPointsInLocus w) (ParahoricKernelRealisation.iwahoriCover_injOn_parahoricMap h h1 hl hL c) (w.ρ none) x) x'' =
      lin (w.ρS false) (w.ρ none (x.map c.μP.a c.μP.ov)) (x''.map c.μP.a c.μP.ov) := by
    intro x hx x'' hx''
    rw [FinsuppPullbackInjOn.lin_pull (f := fun x : c.μP.B.SpecialFibrePoints₂ => x.map c.μP.a c.μP.ov) (L := {x | x.pt ∈ c.sP.L}) _ (w.ρS false) _
      (fun x' hne => ParahoricKernelChain.parahoricKernel_support h h1 hl hL c none (Or.inl rfl) hx x' hne) hx''
      (fun y hy => SwapKernel.conjugatedOperatorCount_apply h h1 hl hL hd c hX hy hx''), ParahoricKernelChain.mapDomain_parahoricKernel h h1 hl hL c none (Or.inl rfl) hx]
  have E3 : ∀ x : c.μP.B.SpecialFibrePoints₂, x.pt ∈ c.sP.L → ∀ x'' : c.μP.B.SpecialFibrePoints₂, x''.pt ∈ c.sP.L →
      lin (SwapKernel.conjugatedOperatorCount c hX) (SwapKernel.conjugatedOperatorCount c hX x) x'' =
      lin (w.ρS false) (w.ρS false (x.map c.μP.a c.μP.ov)) (x''.map c.μP.a c.μP.ov) := by
    intro x hx x'' hx''
    rw [FinsuppPullbackInjOn.lin_pull (f := fun x : c.μP.B.SpecialFibrePoints₂ => x.map c.μP.a c.μP.ov) (L := {x | x.pt ∈ c.sP.L}) _ (w.ρS false) _
      (SwapKernel.conjugatedOperatorCount_support h h1 hl hL hd c hX x) hx'' (fun y hy => SwapKernel.conjugatedOperatorCount_apply h h1 hl hL hd c hX hy hx''),
      SwapKernel.mapDomain_conjugatedOperatorCount h h1 hl hL hd c hX hx]
  have E4 : ∀ x : c.μP.B.SpecialFibrePoints₂, x.pt ∈ c.sP.L → ∀ x'' : c.μP.B.SpecialFibrePoints₂, x''.pt ∈ c.sP.L →
      lin (TransportedCounts.pullbackCount (ParahoricKernelRealisation.φP c) (ParahoricKernelRealisation.ParahoricPointsInLocus w) (ParahoricKernelRealisation.iwahoriCover_injOn_parahoricMap h h1 hl hL c) (w.ρ (some w.g₁)))
        (TransportedCounts.pullbackCount (ParahoricKernelRealisation.φP c) (ParahoricKernelRealisation.ParahoricPointsInLocus w) (ParahoricKernelRealisation.iwahoriCover_injOn_parahoricMap h h1 hl hL c) (w.ρ (some w.g₂)) x) x'' =
      lin (w.ρ (some w.g₁)) (w.ρ (some w.g₂) (x.map c.μP.a c.μP.ov)) (x''.map c.μP.a c.μP.ov) := by
    intro x hx x'' hx''
    rw [FinsuppPullbackInjOn.lin_pull (f := fun x : c.μP.B.SpecialFibrePoints₂ => x.map c.μP.a c.μP.ov) (L := {x | x.pt ∈ c.sP.L}) _
      (w.ρ (some w.g₁)) _ (fun x' hne => ParahoricKernelChain.parahoricKernel_support h h1 hl hL c _ (Or.inr (Or.inr rfl)) hx x' hne) hx''
      (fun y hy => ParahoricKernelChain.parahoricKernel_apply h h1 hl hL c _ hy hx''), ParahoricKernelChain.mapDomain_parahoricKernel h h1 hl hL c _ (Or.inr (Or.inr rfl)) hx]
  have R : ∀ x : c.μP.B.SpecialFibrePoints₂, x.pt ∈ c.sP.L → _ := fun x hx =>
    w.rel false (x.map c.μP.a c.μP.ov) ((PullbackCountSupport.mem_parahoricLocus_iff hL c x).mp hx).1 ((PullbackCountSupport.mem_parahoricLocus_iff hL c x).mp hx).2
  refine ⟨fun b' => KernelRealisationAlgebra.uniq r3 r4 pP hF1 (KernelRealisationAlgebra.congr hF2 fun x hx x'' hx'' => ?_) b',
    fun b' => KernelRealisationAlgebra.uniq r3 r4 pP hF1 (KernelRealisationAlgebra.congr (KernelRealisationAlgebra.comb r3 (w.a false) ((q : ℤ) ^ w.b false) pP hF3 hF4)
      fun x hx x'' hx'' => ?_) b'⟩
  · rw [E2 x hx x'' hx'', E1 x hx x'' hx'', (R x hx).1]
  · simp only [Finsupp.add_apply, Finsupp.smul_apply]
    rw [E3 x hx x'' hx'', E4 x hx x'' hx'', E1 x hx x'' hx'', (R x hx).2]
    simp only [Finsupp.add_apply, Finsupp.smul_apply]

end KernelOperatorLinearity₂
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing MvPolynomial

theorem swapRelation_of_operatorFacts (Λ : Type) [CommRing Λ] (l : ℕ) (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) : SwapRelation Λ l := by
  intro O K _ _ _ _ _ hl hL ν n q B r S hs hq d i hd hd' w b c hγ hdg
  have pP := PieceMapBijectivity.pbP h h1 hl hL c
  by_cases hne : Nonempty c.μ.B.SpecialFibrePoints₂
  · obtain ⟨Rl, r1, r2, r3, r4, r5⟩ := h.rl O K hl hL
    obtain ⟨I, hIi, hI⟩ := InverseKernelExistence.inv_ex h h1 hl hL hd c Rl r5
    obtain ⟨Di, hDii, hDi⟩ := IdentityCoverInverse.dgo_inv h h1 hl hL hd c Rl r5
    obtain ⟨G, hG, eG⟩ := SwapIsomorphismLifts.lift_st h hl hL c
    obtain ⟨GT, hGT, eT⟩ := SwapIsomorphismLifts.lift_P h hl hL c none
    obtain ⟨G1, hG1, e1⟩ := SwapIsomorphismLifts.lift_P h hl hL c (some w.g₁)
    obtain ⟨G2, hG2, e2⟩ := SwapIsomorphismLifts.lift_P h hl hL c (some w.g₂)
    obtain ⟨m1, m2⟩ := KernelOperatorLinearity₂.main h h1 hl hL Rl hd c r2 r3 r4 hI (PieceMapKernelRelation.isRealised_pieceMap_corner_cornerTube h h1 hl hL hd c Rl r1)
      (CornerKernelRealisation.isRealisedByCorrespondence_corner_op h h1 hl hL hd c Rl r1 G hG) hDi (PieceMapKernelRelation.isRealised_cover_pullback h h1 hl hL hd c Rl r1)
      (ParahoricKernelRealisation.isRealisedByCorrespondence_parahoric_op h h1 hl hL c Rl r1 none (Or.inl rfl) GT hGT)
      (ParahoricKernelRealisation.isRealisedByCorrespondence_parahoric_op h h1 hl hL c Rl r1 _ (Or.inr (Or.inl rfl)) G1 hG1)
      (ParahoricKernelRealisation.isRealisedByCorrespondence_parahoric_op h h1 hl hL c Rl r1 _ (Or.inr (Or.inr rfl)) G2 hG2)
    have cm : ∀ z, c.ρ' (X (some w.g₁)) (c.ρ' (X (some w.g₂)) z) =
        c.ρ' (X (some w.g₂)) (c.ρ' (X (some w.g₁)) z) := fun z => by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
    have gi : ∀ v, c.γ.op Λ c.sP c.sr b (I b v) = v := fun v => LinearMap.congr_fun (hIi b).2 v
    have dd : ∀ v, Di b (dgo Λ c.μ.B c.sc c.sr b v) = v := fun v => LinearMap.congr_fun (hDii b).1 v
    refine ⟨fun z => ?_, fun z => ?_⟩
    · simp only [SwapIsomorphismLifts.phi_symm_eq c hγ hdg I hIi, SwapIsomorphismLifts.phi_eq c hγ hdg Di hDii, eG, eT]
      simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (m1 b) z
    · rw [cm]
      simp only [SwapIsomorphismLifts.phi_symm_eq c hγ hdg I hIi, SwapIsomorphismLifts.phi_eq c hγ hdg Di hDii, eG, eT, e1, e2]
      have := LinearMap.congr_fun (m2 b) z
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, gi, dd] at this
      exact this
  · have : Subsingleton (HS Λ c.μP.B c.sP b) := CoverPullbackBijective.sub0 h h1 hl hL pP c.sP (RestrictedPieceLimit.iwahoriCover_isLimitPiece_parahoric h h1 hl hL c).1
      fun x hx => hne ⟨(PointSquareBijection.bwd h h1 hl hL hd c x hx).choose⟩
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PartialVanishingClosedPoints
variable {Λ : Type} [CommRing Λ]

theorem partVan_mono {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A : IntegralModel₂ O K} (γ : WeightedCorrespondence A A)
    (Y : A.M.Opens) {N : D Λ A.M} (hN : Bdd N)
    (a : DerivedArrowOver (𝟙 Y.toScheme) 0 ((derivedEtalePullback Λ Y.ι).obj N) ((derivedEtalePullback Λ Y.ι).obj (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N))))
    {T : SmallScheme₂} (x : T ⟶ Y.toScheme) {U U' : γ.C.M.Opens} (h : U' ≤ U) (hU : PartVan Λ γ Y N a x U) :
    PartVan Λ γ Y N a x U' := by
  intro JF' e' he' κ' hκ'
  have hF : Bdd ((derivedEtalePullback Λ γ.c₁).obj N) := BaseChangeArrow.bdd_pull _ hN
  obtain ⟨JF, e, he, -, -⟩ := exists_isExt0 U.ι ((derivedEtalePullback Λ U.ι).obj ((derivedEtalePullback Λ γ.c₁).obj N))
  obtain ⟨κ, hκ⟩ := ComparisonMapRestriction.kap_ex U.ι _ he
  obtain ⟨κ'', hκ''⟩ := ComparisonMapRestriction.kap_res _ h he hκ he' hκ'
  have hJ : Bdd JF := DerivedArrowOver.IsExt0.bdd_c3 he (BaseChangeArrow.bdd_pull _ hF)
  have h0 := hU e he κ hκ
  rw [← hκ'', PushPullArrowCalculus.chosenDerivedPushMap_comp γ.c₂ κ κ'' hF hJ, PushPullArrowCalculus.pullbackMap_comp₂]
  have e1 : (DerivedArrowOver.cartesianArrow x ((derivedEtalePullback Λ Y.ι).obj N)).comp (a.comp ((pullbackArrow₃ Y.ι (chosenDerivedPushMap γ.c₂ κ)).comp (pullbackArrow₃ Y.ι (chosenDerivedPushMap γ.c₂ κ''))
      (𝟙 _) 0) (𝟙 _) 0) x 0 = ((DerivedArrowOver.cartesianArrow x ((derivedEtalePullback Λ Y.ι).obj N)).comp (a.comp (pullbackArrow₃ Y.ι (chosenDerivedPushMap γ.c₂ κ)) (𝟙 _) 0)
      x 0).comp (pullbackArrow₃ Y.ι (chosenDerivedPushMap γ.c₂ κ'')) x 0 := by
    rw [ComparisonMapRestriction.assocId, ComparisonMapRestriction.assocId]
  rw [e1, h0, DerivedArrowOver.zero_comp]

theorem pt_closed {O : Type} [CommRing O] [IsLocalRing O] {X : SmallScheme₂} (f : X ⟶ Sp O) [LocallyOfFiniteType f]
    (z : Sp (ResidueField O) ⟶ X) (hz : z ≫ f = specMapOfRingHom₂ (residue O)) : IsClosed {z (closedPoint (ResidueField O))} := by
  have : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let zs : Sp (ResidueField O) ⟶ pullback f (specMapOfRingHom₂ (residue O)) := pullback.lift z (𝟙 _) (by rw [hz, Category.id_comp])
  have h1 : zs ≫ pullback.snd f (specMapOfRingHom₂ (residue O)) = 𝟙 _ := pullback.lift_snd _ _ _
  have h2 := MiddleDegreeVanishing.HeckeCorrespondence.GroundPointFibreDim.pt_closed (pullback.snd f (specMapOfRingHom₂ (residue O))) ⟨zs, h1⟩
  have h3 := (pullback.fst f (specMapOfRingHom₂ (residue O))).isClosedEmbedding.isClosedMap _ h2
  rw [Set.image_singleton] at h3
  have e : pullback.fst f (specMapOfRingHom₂ (residue O)) (zs (closedPoint _)) = z (closedPoint _) := by
    show (zs ≫ pullback.fst f (specMapOfRingHom₂ (residue O))) (closedPoint _) = _
    rw [pullback.lift_fst]
  rw [← e]; exact h3

end PartialVanishingClosedPoints
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem fibSpl (hM : ModelProperties Λ l) : FibSpl Λ l := by
  classical
  intro O K _ _ _ _ _ hl hLP A γ n s Z _ hY N ι hι a ha x hx hxZ hU
  have hB : Bdd ((derivedEtalePullback Λ γ.c₁).obj N) := BaseChangeArrow.bdd_pull _ hι.1
  have hpbc : UniversalPushforwardBaseChange Λ γ.c₂ := hY.pb A.f γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm) γ.cl γ.pr₂
  have hbc : BCAlong Λ γ.c₂ (x ≫ s.Y.ι) := hpbc γ.c₂ (𝟙 _) (𝟙 _) IsPullback.of_id_fst _
  obtain ⟨-, hcl⟩ := fibFinQ_of Λ l hM O K hl hLP A γ s Z hY
  obtain ⟨S, hSm, hScov, -⟩ := hcl x hx
  let P : {w : Sp (ResidueField O) ⟶ pullback γ.c₂ (x ≫ s.Y.ι) // w ≫ pullback.snd _ _ = 𝟙 _} → γ.C.M :=
    fun w => pullback.fst γ.c₂ (x ≫ s.Y.ι) (w.1 (closedPoint _))
  let Q : Finset γ.C.M := S.image P
  have hQ : ∀ q ∈ Q, ∃ w ∈ S, P w = q := fun q hq => Finset.mem_image.1 hq
  choose! wq hwqS hwq using hQ
  have hz : ∀ w ∈ S, ∃ U : γ.C.M.Opens, P w ∈ U ∧ PartVan Λ γ s.Y N a x U := fun w hw =>
    hU (w.1 ≫ pullback.fst γ.c₂ (x ≫ s.Y.ι))
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, w.2, Category.id_comp]) (hSm w hw).1 (hSm w hw).2
  choose! Uw hUw hPV using hz
  have hcq : ∀ q ∈ Q, IsClosed ({q} : Set γ.C.M) := fun q hq => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hq
    refine PartialVanishingClosedPoints.pt_closed γ.C.f (w.1 ≫ pullback.fst γ.c₂ (x ≫ s.Y.ι)) ?_
    simp only [← γ.o₂, Category.assoc, pullback.condition_assoc]
    rw [← Category.assoc w.1, w.2, Category.id_comp]
    exact hx
  let D : γ.C.M → Set γ.C.M := fun q => ⋃ q' ∈ Q.erase q, {q'}
  have hD : ∀ q, IsClosed (D q) := fun q =>
    (Q.erase q).finite_toSet.isClosed_biUnion fun q' hq' => hcq q' (Finset.mem_of_mem_erase hq')
  have hmemD : ∀ q q', q' ∈ D q ↔ q' ∈ Q ∧ q' ≠ q := by
    intro q q'
    simp only [D, Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_erase, exists_prop]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨q', ⟨h2, h1⟩, rfl⟩
  let U' : Q → γ.C.M.Opens := fun q => Uw (wq q.1 q.2) ⊓ ⟨(D q.1)ᶜ, (hD q.1).isOpen_compl⟩
  have hPV' : ∀ q : Q, PartVan Λ γ s.Y N a x (U' q) := fun q =>
    PartialVanishingClosedPoints.partVan_mono γ s.Y hι.1 a x inf_le_left (hPV _ (hwqS q.1 q.2))
  have hqU : ∀ q : Q, q.1 ∈ U' q := fun q => by
    refine ⟨?_, ?_⟩
    · have h1 := hUw _ (hwqS q.1 q.2)
      rwa [hwq q.1 q.2] at h1
    · show q.1 ∉ D q.1
      rw [hmemD]; exact fun h => h.2 rfl
  choose JF e he _ _ using fun q : Q => exists_isExt0 (U' q).ι ((derivedEtalePullback Λ (U' q).ι).obj ((derivedEtalePullback Λ γ.c₁).obj N))
  choose κ hκ using fun q : Q => ComparisonMapRestriction.kap_ex (U' q).ι _ (he q)
  set aT := (DerivedArrowOver.cartesianArrow x ((derivedEtalePullback Λ s.Y.ι).obj N)).comp a x 0 with haT
  have hbz : aT.comp (DerivedArrowOver.cartesianArrow s.Y.ι (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N))) (x ≫ s.Y.ι) 0 = 0 := by
    apply SplitVanishing.split_van γ.c₂ (x ≫ s.Y.ι) hbc hB U' JF e he κ hκ
    · intro Ω _ _ v s' hv
      let t := pullback.lift v s' hv
      have hvt : v (closedPoint Ω) = pullback.fst γ.c₂ (x ≫ s.Y.ι) (t (closedPoint Ω)) := by
        show _ = (t ≫ pullback.fst γ.c₂ (x ≫ s.Y.ι)) (closedPoint Ω)
        rw [pullback.lift_fst]
      by_cases hc : γ.c₁ (pullback.fst γ.c₂ (x ≫ s.Y.ι) (t (closedPoint Ω))) ∈ Z ∩ (s.Y : Set A.M)
      · right
        obtain ⟨w, hw, hwt⟩ := hScov _ hc
        have hq : P w ∈ Q := Finset.mem_image_of_mem P hw
        have hPv : P w = v (closedPoint Ω) := by rw [hvt, ← hwt]
        refine ⟨⟨P w, hq⟩, ?_, ?_⟩
        · rw [← hPv]; exact hqU ⟨P w, hq⟩
        · intro j hj hmem
          have hne : P w ≠ j.1 := fun h => hj (Subtype.ext h.symm)
          have hin : v (closedPoint Ω) ∈ D j.1 := by
            rw [hmemD, ← hPv]; exact ⟨hq, hne⟩
          exact hmem.2 hin
      · left
        have hz : IsZero ((derivedEtalePullback Λ (v ≫ γ.c₁)).obj N) := by
          refine hι.2.1 (GPt.mk Ω (v ≫ γ.c₁)) ?_
          show γ.c₁ (v (closedPoint Ω)) ∉ _
          rw [hvt]; exact hc
        exact hz.of_iso (PullbackDegreeBounds.pbIso v γ.c₁ _ rfl N)
    · intro q
      have h0 := hPV' q (e q) (he q) (κ q) (hκ q)
      rw [DerivedArrowOver.comp_assoc aT (DerivedArrowOver.cartesianArrow s.Y.ι _) (chosenDerivedPushMap γ.c₂ (κ q)) rfl (Category.comp_id _) (Category.comp_id _)
          (add_zero 0) (add_zero 0) (add_zero 0), ← PushPullArrowCalculus.pullbackMap_comp_cart s.Y.ι (chosenDerivedPushMap γ.c₂ (κ q)),
        ← DerivedArrowOver.comp_assoc aT (pullbackArrow₃ s.Y.ι (chosenDerivedPushMap γ.c₂ (κ q))) (DerivedArrowOver.cartesianArrow s.Y.ι _) (Category.comp_id _) (Category.id_comp _) rfl
          (add_zero 0) (add_zero 0) (add_zero 0), haT, ComparisonMapRestriction.assocId, h0, DerivedArrowOver.zero_comp]
  apply ((DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (chosenDerivedPush γ.c₂ ((derivedEtalePullback Λ γ.c₁).obj N))).bij x (x ≫ s.Y.ι) rfl 0 0 rfl _).1
  show aT.comp _ _ 0 = (0 : DerivedArrowOver x 0 _ _).comp _ _ 0
  rw [hbz, DerivedArrowOver.zero_comp]

end NearbyCycles
end
end
