import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.ForMathlib.Compatibility.MemLp
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def ModificationRepresentsPieces : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K),
  (∀ (ν : TraitValuation O) (J : Type) (Δ : DegreeFunctions ν A J) (μ : ModelModification Λ A) (𝒮 : Finset (Set A.Pt)), (∀ S ∈ 𝒮, IsCuttable Δ S) →
    ∃ (μ' : ModelModification Λ A) (_ : μ'.Over μ), (μ.Fine Δ → μ'.Fine Δ) ∧ ∀ S ∈ 𝒮, ∃ T, μ'.Rep T S) ∧
  (∀ (μ : ModelModification Λ A) (a : AbstractPiece A.Pt), (∃ T, μ.Rep T a.F) → (∃ T, μ.Rep T a.N) → (∃ T, μ.Rep T a.T) → (∃ T, μ.Rep T a.T') →
    ∃ s, μ.Reps s a) ∧
  (∀ (μ : ModelModification Λ A) T T' S S', μ.Rep T S → μ.Rep T' S' → (T ⊆ T' ↔ S ⊆ S') ∧ μ.Rep (T ∪ T') (S ∪ S') ∧ μ.Rep (T ∩ T') (S ∩ S')) ∧
  (∀ μ : ModelModification Λ A, μ.Rep ∅ ∅ ∧ μ.Rep μ.B.sp Set.univ) ∧
  (∀ (μ : ModelModification Λ A) s s' a, μ.Reps s a → μ.Reps s' a → s = s') ∧
  (∀ (μ' μ : ModelModification Λ A) (o : μ'.Over μ) s a, μ.Reps s a → μ'.Reps (s.pre o.r) a) ∧
  (∀ (μ' μ : ModelModification Λ A) (o : μ'.Over μ) s s' a a', μ.Reps s a → μ'.Reps s' a' → a.HasPieceMap a' → s'.TruncationPieceLeOver o.r s) ∧
  (∀ (μ : ModelModification Λ A) s₁ s₂ s₃ a₁ a₂ a₃, μ.Reps s₁ a₁ → μ.Reps s₂ a₂ → μ.Reps s₃ a₃ → AbstractPiece.IsAbstractPieceTriple a₁ a₂ a₃ → TruncationPiece.IsPieceTriple s₁ s₂ s₃) ∧
  (∀ (A' : IntegralModel₂ O K) (μ' : ModelModification Λ A') (μ : ModelModification Λ A) (G : WeightedCorrespondence μ'.B μ.B) s' s a' a, μ'.Reps s' a' → μ.Reps s a →
    (∀ R : A'.Pt → A.Pt → Prop, (∀ y' y, G.Rel y' y → R (y'.map μ'.a μ'.ov) (y.map μ.a μ.ov)) → AbstractPiece.Adm R a' a → G.Adm s' s))
def FamilyActsOnPieces : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K),
  ∀ (I : Type) (U : I → ModelCorrespondence A A), Fam Λ U →
    (∀ (μ : ModelModification Λ A) s a b, μ.Reps s a → a.IsStablePiece U → ∃! ρ, IsAct U μ s b ρ) ∧
    (∀ (μ' μ : ModelModification Λ A) (o : μ'.Over μ) s s' a a' b ρ ρ', μ.Reps s a → μ'.Reps s' a' → a.HasPieceMap a' → a.IsStablePiece U → a'.IsStablePiece U →
      IsAct U μ s b ρ → IsAct U μ' s' b ρ' → ∀ f z, o.pul s s' b (ρ f z) = ρ' f (o.pul s s' b z)) ∧
    (∀ (μ : ModelModification Λ A) s a b ρ u f, μ.Reps s a → a.IsStablePiece U → IsAct U μ s b ρ → KillsAfterInverting ρ u f → KlA Λ U u f a b) ∧
    ∀ (μ : ModelModification Λ A) (w : List I), ∃ G : WeightedCorrespondence μ.B μ.B,
      (∀ y' y, G.Rel y' y → w.foldr (fun g (R : A.Pt → A.Pt → Prop) y' y => ∃ m, R y' m ∧ (U g).Rel m y) Eq
        (y'.map μ.a μ.ov) (y.map μ.a μ.ov)) ∧
      ∀ s a b ρ, μ.Reps s a → a.IsStablePiece U → IsAct U μ s b ρ → G.Adm s s ∧ G.op Λ s s b = ρ (w.map MvPolynomial.X).prod
theorem stA1_of (h₁ : ModificationRepresentsPieces Λ l) (h₂ : FamilyActsOnPieces Λ l) : StA1 Λ l := by
  intro O K _ _ _ _ _ hl hL A
  exact ⟨(h₁ O K hl hL A).1, (h₁ O K hl hL A).2.1, (h₁ O K hl hL A).2.2.1, (h₁ O K hl hL A).2.2.2.1,
    (h₁ O K hl hL A).2.2.2.2.1, (h₁ O K hl hL A).2.2.2.2.2.1, (h₁ O K hl hL A).2.2.2.2.2.2.1,
    (h₁ O K hl hL A).2.2.2.2.2.2.2.1, (h₁ O K hl hL A).2.2.2.2.2.2.2.2, h₂ O K hl hL A⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace RepresentativePreimage
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable (Λ O K) in
def Hyp : Prop :=
  (∀ (A : IntegralModel₂ O K) (x : A.SpecialFibrePoints₂), x.pt ∈ A.sp) ∧
  (∀ (A : IntegralModel₂ O K) (T : Set A.M), IsLocallyClosed T → T ⊆ A.sp → T.Nonempty → ∃ y : A.Pt, y.red.pt ∈ T) ∧
  (∀ (A : IntegralModel₂ O K) (μ : ModelModification Λ A), Function.Surjective (fun y : μ.B.Pt => y.map μ.a μ.ov)) ∧
  (∀ (A' A : IntegralModel₂ O K) (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G), d ≫ A.g = A'.g ≫ a → a ≫ A.f = A'.f →
    a.base ⁻¹' A.sp = A'.sp)
theorem red_map {A B : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) :
    (y.map a h).red.pt = a.base y.red.pt := by
  simp [Pt.red, SpecialFibrePoints₂.pt, Pt.map]
  rfl
theorem map_map {A B C : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (b : B.M ⟶ C.M) (c : A.M ⟶ C.M) (h : a ≫ B.f = A.f)
    (h' : b ≫ C.f = B.f) (h'' : c ≫ C.f = A.f) (w : a ≫ b = c) : (y.map a h).map b h' = y.map c h'' :=
  Subtype.ext (by simp only [Pt.map, Category.assoc, w])
variable {A : IntegralModel₂ O K}
theorem rep_sub (hS : Hyp Λ O K) (μ : ModelModification Λ A) {T T' : Set μ.B.M} {S S' : Set A.Pt} (hT : μ.Rep T S)
    (hT' : μ.Rep T' S') : T ⊆ T' ↔ S ⊆ S' := by
  constructor
  · intro h s hs
    obtain ⟨y, rfl⟩ := hS.2.2.1 A μ s
    exact (hT'.2.2 y).1 (h ((hT.2.2 y).2 hs))
  · intro h
    by_contra hc
    rw [Set.not_subset] at hc
    obtain ⟨x, hx, hx'⟩ := hc
    obtain ⟨y, hy⟩ := hS.2.1 μ.B (T ∩ T'ᶜ) (hT.1.isLocallyClosed.inter hT'.1.isOpen_compl.isLocallyClosed)
      (Set.inter_subset_left.trans hT.2.1) ⟨x, hx, hx'⟩
    exact hy.2 ((hT'.2.2 y).2 (h ((hT.2.2 y).1 hy.1)))
theorem rep_union (μ : ModelModification Λ A) {T T' : Set μ.B.M} {S S' : Set A.Pt} (hT : μ.Rep T S)
    (hT' : μ.Rep T' S') : μ.Rep (T ∪ T') (S ∪ S') :=
  ⟨hT.1.union hT'.1, Set.union_subset hT.2.1 hT'.2.1, fun y => by
    rw [Set.mem_union, Set.mem_union, hT.2.2, hT'.2.2]⟩
theorem rep_inter (μ : ModelModification Λ A) {T T' : Set μ.B.M} {S S' : Set A.Pt} (hT : μ.Rep T S)
    (hT' : μ.Rep T' S') : μ.Rep (T ∩ T') (S ∩ S') :=
  ⟨hT.1.inter hT'.1, Set.inter_subset_left.trans hT.2.1, fun y => by
    rw [Set.mem_inter_iff, Set.mem_inter_iff, hT.2.2, hT'.2.2]⟩
theorem rep_empty (μ : ModelModification Λ A) : μ.Rep ∅ (∅ : Set A.Pt) :=
  ⟨isClosed_empty, Set.empty_subset _, fun y => by simp⟩
theorem rep_specialFibre_univ (hS : Hyp Λ O K) (μ : ModelModification Λ A) : μ.Rep μ.B.sp (Set.univ : Set A.Pt) :=
  ⟨μ.B.isClosed_sp₂, subset_rfl, fun y => iff_of_true (hS.1 _ _) trivial⟩
theorem rep_unique (hS : Hyp Λ O K) (μ : ModelModification Λ A) {T T' : Set μ.B.M} {S : Set A.Pt} (hT : μ.Rep T S)
    (hT' : μ.Rep T' S) : T = T' :=
  subset_antisymm ((rep_sub hS μ hT hT').2 subset_rfl) ((rep_sub hS μ hT' hT).2 subset_rfl)
theorem modificationOver_comp_structure {μ' μ : ModelModification Λ A} (o : μ'.Over μ) : o.r ≫ μ.B.f = μ'.B.f := by
  rw [← μ.ov, ← Category.assoc, o.w, μ'.ov]
theorem rep_pre (hS : Hyp Λ O K) {μ' μ : ModelModification Λ A} (o : μ'.Over μ) {T : Set μ.B.M} {S : Set A.Pt}
    (hT : μ.Rep T S) : μ'.Rep (o.r.base ⁻¹' T) S := by
  refine ⟨hT.1.preimage o.r.base.hom.continuous, ?_, fun y => ?_⟩
  · rw [← hS.2.2.2 μ'.B μ.B o.r o.d o.wd (modificationOver_comp_structure o)]
    exact Set.preimage_mono hT.2.1
  · rw [Set.mem_preimage, ← red_map y o.r (modificationOver_comp_structure o), hT.2.2, map_map y o.r μ.a μ'.a (modificationOver_comp_structure o) μ.ov μ'.ov o.w]
end RepresentativePreimage
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PieceRepresentativeRelations
open IntegralModel₂ MiddleDegreeVanishing RepresentativePreimage
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A : IntegralModel₂ O K}
theorem reps_ex (hS : Hyp Λ O K) (μ : ModelModification Λ A) (a : AbstractPiece A.Pt) (hF : ∃ T, μ.Rep T a.F) (hN : ∃ T, μ.Rep T a.N)
    (hT : ∃ T, μ.Rep T a.T) (hT' : ∃ T, μ.Rep T a.T') : ∃ s, μ.Reps s a := by
  obtain ⟨TF, hF⟩ := hF
  obtain ⟨TN, hN⟩ := hN
  obtain ⟨TT, hT⟩ := hT
  obtain ⟨TT', hT'⟩ := hT'
  refine ⟨⟨TF, hF.1, ⟨TNᶜ, hN.1.isOpen_compl⟩, ?_, ⟨TT, TT', hT.1, hT'.1⟩⟩, hF, ?_, hT, hT'⟩
  · exact Set.disjoint_compl_right_iff_subset.2 ((rep_sub hS μ hF hN).2 a.le)
  · show μ.Rep TNᶜᶜ a.N
    rw [compl_compl]
    exact hN
theorem reps_unique (hS : Hyp Λ O K) (μ : ModelModification Λ A) (s s' : TruncationPiece μ.B.M) (a : AbstractPiece A.Pt) (h : μ.Reps s a)
    (h' : μ.Reps s' a) : s = s' := by
  obtain ⟨F, cF, Y, dj, ⟨T, T', cT, cT'⟩⟩ := s
  obtain ⟨F₀, cF₀, Y₀, dj₀, ⟨T₀, T₀', cT₀, cT₀'⟩⟩ := s'
  have e₁ : F = F₀ := rep_unique hS μ h.1 h'.1
  have e₂ : (Y : Set μ.B.M)ᶜ = (Y₀ : Set μ.B.M)ᶜ := rep_unique hS μ h.2.1 h'.2.1
  have e₃ : T = T₀ := rep_unique hS μ h.2.2.1 h'.2.2.1
  have e₄ : T' = T₀' := rep_unique hS μ h.2.2.2 h'.2.2.2
  have e₅ : Y = Y₀ := TopologicalSpace.Opens.ext (compl_injective e₂)
  subst e₁ e₃ e₄ e₅
  rfl
theorem reps_pre (hS : Hyp Λ O K) {μ' μ : ModelModification Λ A} (o : μ'.Over μ) (s : TruncationPiece μ.B.M) (a : AbstractPiece A.Pt)
    (h : μ.Reps s a) : μ'.Reps (s.pre o.r) a :=
  ⟨rep_pre hS o h.1, rep_pre hS o h.2.1, rep_pre hS o h.2.2.1, rep_pre hS o h.2.2.2⟩
theorem reps_le (hS : Hyp Λ O K) {μ' μ : ModelModification Λ A} (o : μ'.Over μ) (s : TruncationPiece μ.B.M) (s' : TruncationPiece μ'.B.M)
    (a a' : AbstractPiece A.Pt) (h : μ.Reps s a) (h' : μ'.Reps s' a') (ht : a.HasPieceMap a') : s'.TruncationPieceLeOver o.r s := by
  have P := reps_pre hS o s a h
  have k₀ : s'.F ⊆ o.r.base ⁻¹' s.F := (rep_sub hS μ' h'.1 P.1).2 (fun y hy => (ht y y rfl).1 hy)
  have k₁ : o.r.base ⁻¹' (s.Y : Set μ.B.M)ᶜ ⊆ (s'.Y : Set μ'.B.M)ᶜ ∪ o.r.base ⁻¹' s.F :=
    (rep_sub hS μ' P.2.1 (rep_union μ' h'.2.1 P.1)).2 (fun y hy => by
      by_contra hc
      rw [Set.mem_union, not_or] at hc
      exact ((ht y y rfl).2 hc.1 hc.2).1 hy)
  have k₂ : s'.t.T ⊆ (s'.Y : Set μ'.B.M)ᶜ ∪ o.r.base ⁻¹' s.F ∪ o.r.base ⁻¹' s.t.T :=
    (rep_sub hS μ' h'.2.2.1 (rep_union μ' (rep_union μ' h'.2.1 P.1) P.2.2.1)).2 (fun y hy => by
      by_contra hc
      simp only [Set.mem_union, not_or] at hc
      exact hc.2 (((ht y y rfl).2 hc.1.1 hc.1.2).2.1 hy))
  have k₃ : s'.t.T' ⊆ (s'.Y : Set μ'.B.M)ᶜ ∪ o.r.base ⁻¹' s.F ∪ o.r.base ⁻¹' s.t.T' :=
    (rep_sub hS μ' h'.2.2.2 (rep_union μ' (rep_union μ' h'.2.1 P.1) P.2.2.2)).2 (fun y hy => by
      by_contra hc
      simp only [Set.mem_union, not_or] at hc
      exact hc.2 (((ht y y rfl).2 hc.1.1 hc.1.2).2.2 hy))
  intro x
  refine ⟨fun hx => k₀ hx, fun hY hF => ⟨?_, fun hx => ?_, fun hx => ?_⟩⟩
  · by_contra hc
    rcases k₁ (show x ∈ o.r.base ⁻¹' (s.Y : Set μ.B.M)ᶜ from hc) with h₁ | h₁
    · exact h₁ hY
    · exact hF h₁
  · rcases k₂ hx with (h₁ | h₁) | h₁
    · exact absurd hY h₁
    · exact absurd h₁ hF
    · exact h₁
  · rcases k₃ hx with (h₁ | h₁) | h₁
    · exact absurd hY h₁
    · exact absurd h₁ hF
    · exact h₁
theorem trp_of_reps_of_trp (hS : Hyp Λ O K) (μ : ModelModification Λ A) (s₁ s₂ s₃ : TruncationPiece μ.B.M) (a₁ a₂ a₃ : AbstractPiece A.Pt) (h₁ : μ.Reps s₁ a₁)
    (h₂ : μ.Reps s₂ a₂) (h₃ : μ.Reps s₃ a₃) (ht : AbstractPiece.IsAbstractPieceTriple a₁ a₂ a₃) : TruncationPiece.IsPieceTriple s₁ s₂ s₃ where
  F₁ := rep_unique hS μ h₁.1 (by rw [ht.F₁]; exact h₂.1)
  F₃ := rep_unique hS μ h₃.1 (by rw [ht.F₃]; exact h₂.1)
  Y₁ := TopologicalSpace.Opens.ext (compl_injective (rep_unique hS μ h₁.2.1 (by rw [ht.N₁]; exact h₂.2.1)))
  Y₃ := TopologicalSpace.Opens.ext (compl_injective (rep_unique hS μ h₃.2.1 (by rw [ht.N₃]; exact h₂.2.1)))
  a := rep_unique hS μ h₁.2.2.1 (by rw [ht.a]; exact h₂.2.2.1)
  b := rep_unique hS μ h₃.2.2.2 (by rw [ht.b]; exact h₂.2.2.2)
  c := rep_unique hS μ h₃.2.2.1 (by rw [ht.c]; exact h₁.2.2.2)
  le₁ := fun _ _ hy => (rep_sub hS μ h₂.2.2.2 h₁.2.2.2).2 ht.le₁ hy
  le₂ := fun _ _ hy => (rep_sub hS μ h₁.2.2.2 h₂.2.2.1).2 ht.le₂ hy
end PieceRepresentativeRelations
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CorrespondenceAdmissibility
open IntegralModel₂ MiddleDegreeVanishing RepresentativePreimage
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem weightedCorrespondence_adm_of_rel (hS : Hyp Λ O K) {A' A : IntegralModel₂ O K} (μ' : ModelModification Λ A') (μ : ModelModification Λ A) (G : WeightedCorrespondence μ'.B μ.B) (s' : TruncationPiece μ'.B.M)
    (s : TruncationPiece μ.B.M) (a' : AbstractPiece A'.Pt) (a : AbstractPiece A.Pt) (h' : μ'.Reps s' a') (h : μ.Reps s a) (R : A'.Pt → A.Pt → Prop)
    (hR : ∀ y' y, G.Rel y' y → R (y'.map μ'.a μ'.ov) (y.map μ.a μ.ov)) (ha : AbstractPiece.Adm R a' a) : G.Adm s' s := by
  have pt : ∀ z : G.C.Pt, (G.c₂.base z.red.pt ∈ s.F → G.c₁.base z.red.pt ∈ s'.F) ∧
      (G.c₂.base z.red.pt ∈ s.Y → G.c₁.base z.red.pt ∉ s'.F → G.c₁.base z.red.pt ∈ s'.Y ∧
        (G.c₂.base z.red.pt ∈ s.t.T → G.c₁.base z.red.pt ∈ s'.t.T) ∧
        (G.c₂.base z.red.pt ∈ s.t.T' → G.c₁.base z.red.pt ∈ s'.t.T')) := by
    intro z
    have hz := ha _ _ (hR _ _ ⟨z, rfl, rfl⟩)
    have eF := h.1.2.2 (z.map G.c₂ G.o₂)
    have eN := h.2.1.2.2 (z.map G.c₂ G.o₂)
    have eT := h.2.2.1.2.2 (z.map G.c₂ G.o₂)
    have eT' := h.2.2.2.2.2 (z.map G.c₂ G.o₂)
    have fF := h'.1.2.2 (z.map G.c₁ G.o₁)
    have fN := h'.2.1.2.2 (z.map G.c₁ G.o₁)
    have fT := h'.2.2.1.2.2 (z.map G.c₁ G.o₁)
    have fT' := h'.2.2.2.2.2 (z.map G.c₁ G.o₁)
    rw [red_map] at eF eN eT eT' fF fN fT fT'
    refine ⟨fun k => fF.2 (hz.1 (eF.1 k)), fun k₁ k₂ => ?_⟩
    have hN : (z.map G.c₂ G.o₂).map μ.a μ.ov ∉ a.N := fun k => (eN.2 k) k₁
    have hF' : (z.map G.c₁ G.o₁).map μ'.a μ'.ov ∉ a'.F := fun k => k₂ (fF.2 k)
    obtain ⟨n₁, n₂, n₃⟩ := hz.2 hN hF'
    refine ⟨?_, fun k => fT.2 (n₂ (eT.1 k)), fun k => fT'.2 (n₃ (eT'.1 k))⟩
    by_contra k
    exact n₁ (fN.1 k)
  have none : ∀ (Z : Set G.C.M) (x : G.C.M), IsLocallyClosed Z → Z ⊆ G.C.sp → (∀ z : G.C.Pt, z.red.pt ∉ Z) →
      x ∉ Z := fun Z x hZ hs hn hx => by
    obtain ⟨z, hz⟩ := hS.2.1 G.C Z hZ hs ⟨x, hx⟩
    exact hn z hz
  have sp₁ := hS.2.2.2 G.C μ'.B G.c₁ G.d₁ G.w₁ G.o₁
  have sp₂ := hS.2.2.2 G.C μ.B G.c₂ G.d₂ G.w₂ G.o₂
  have c₁ := G.c₁.base.hom.continuous
  have c₂ := G.c₂.base.hom.continuous
  have oF := (s'.cF.preimage c₁).isOpen_compl.isLocallyClosed
  have oY := (s.Y.isOpen.preimage c₂).isLocallyClosed
  intro x
  refine ⟨fun hx => ?_, fun hY hF => ⟨?_, fun hT => ?_, fun hT => ?_⟩⟩
  · by_contra hc
    exact none (G.c₂.base ⁻¹' s.F ∩ (G.c₁.base ⁻¹' s'.F)ᶜ) x ((s.cF.preimage c₂).isLocallyClosed.inter oF)
      (fun w hw => by rw [← sp₂]; exact h.1.2.1 hw.1) (fun z hz => hz.2 ((pt z).1 hz.1)) ⟨hx, hc⟩
  · by_contra hc
    exact none (G.c₂.base ⁻¹' (s.Y : Set μ.B.M) ∩ (G.c₁.base ⁻¹' s'.F)ᶜ ∩ G.c₁.base ⁻¹' (s'.Y : Set μ'.B.M)ᶜ) x
      ((oY.inter oF).inter (s'.Y.isOpen.isClosed_compl.preimage c₁).isLocallyClosed)
      (fun w hw => by rw [← sp₁]; exact h'.2.1.2.1 hw.2) (fun z hz => hz.2 ((pt z).2 hz.1.1 hz.1.2).1) ⟨⟨hY, hF⟩, hc⟩
  · by_contra hc
    exact none (G.c₂.base ⁻¹' (s.Y : Set μ.B.M) ∩ (G.c₁.base ⁻¹' s'.F)ᶜ ∩ G.c₂.base ⁻¹' s.t.T ∩
        (G.c₁.base ⁻¹' s'.t.T)ᶜ) x
      (((oY.inter oF).inter (s.t.cT.preimage c₂).isLocallyClosed).inter (s'.t.cT.preimage c₁).isOpen_compl.isLocallyClosed)
      (fun w hw => by rw [← sp₂]; exact h.2.2.1.2.1 hw.1.2)
      (fun z hz => hz.2 (((pt z).2 hz.1.1.1 hz.1.1.2).2.1 hz.1.2)) ⟨⟨⟨hY, hF⟩, hT⟩, hc⟩
  · by_contra hc
    exact none (G.c₂.base ⁻¹' (s.Y : Set μ.B.M) ∩ (G.c₁.base ⁻¹' s'.F)ᶜ ∩ G.c₂.base ⁻¹' s.t.T' ∩
        (G.c₁.base ⁻¹' s'.t.T')ᶜ) x
      (((oY.inter oF).inter (s.t.cT'.preimage c₂).isLocallyClosed).inter
        (s'.t.cT'.preimage c₁).isOpen_compl.isLocallyClosed)
      (fun w hw => by rw [← sp₂]; exact h.2.2.2.2.1 hw.1.2)
      (fun z hz => hz.2 (((pt z).2 hz.1.1.1 hz.1.1.2).2.2 hz.1.2)) ⟨⟨⟨hY, hF⟩, hT⟩, hc⟩
end CorrespondenceAdmissibility
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CuttableRepresentatives
open IntegralModel₂ MiddleDegreeVanishing RepresentativePreimage PieceRepresentativeRelations CorrespondenceAdmissibility
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem hyp_of {l : ℕ} [CharZero K] (h : ModelProperties Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) : Hyp Λ O K := by
  have H := h O K hl hL
  exact ⟨fun A x => ((H.1 A).2.2.2.2.1 x).1, fun A => (H.1 A).2.2.2.2.2.2.2.2, fun A μ => (H.2.2.1 A μ).2.1.2,
    fun A' A a d w hf => ((H.2.2.2.1 A' A a d w).2 hf).2⟩
variable {A : IntegralModel₂ O K} {ν : TraitValuation O} {J : Type} {Δ : DegreeFunctions ν A J}
theorem isCuttable_fin (hS : Hyp Λ O K)
    (hm₃ : ∀ (μ : ModelModification Λ A) j r, μ.Cut Δ j r → (∃ T, μ.Rep T {y | (r : ℝ) < Δ.deg j y}) ∧ ∃ T, μ.Rep T {y | Δ.deg j y < r})
    (hm₀ : ∀ j y, 0 ≤ Δ.deg j y) {S : Set A.Pt} (hc : IsCuttable Δ S) :
    ∃ F : Finset (J × ℚ), (∀ x ∈ F, 0 ≤ x.2) ∧ ∀ μ : ModelModification Λ A, (∀ x ∈ F, μ.Cut Δ x.1 x.2) → ∃ T, μ.Rep T S := by
  classical
  induction hc with
  | up j r =>
    by_cases hr : 0 ≤ r
    · exact ⟨{(j, r)}, by simp [hr], fun μ hc => (hm₃ μ j r (hc (j, r) (by simp))).1⟩
    · have e : {y : A.Pt | (r : ℝ) < Δ.deg j y} = Set.univ := Set.eq_univ_of_forall fun y => by
        have : (r : ℝ) < 0 := by exact_mod_cast not_le.1 hr
        show (r : ℝ) < Δ.deg j y
        linarith [hm₀ j y]
      refine ⟨∅, by simp, fun μ _ => ?_⟩
      rw [e]
      exact ⟨_, rep_specialFibre_univ hS μ⟩
  | dn j r =>
    by_cases hr : 0 ≤ r
    · exact ⟨{(j, r)}, by simp [hr], fun μ hc => (hm₃ μ j r (hc (j, r) (by simp))).2⟩
    · have e : {y : A.Pt | Δ.deg j y < r} = ∅ := Set.eq_empty_of_subset_empty fun y hy => by
        have : (r : ℝ) < 0 := by exact_mod_cast not_le.1 hr
        have hy' : Δ.deg j y < r := hy
        linarith [hm₀ j y]
      refine ⟨∅, by simp, fun μ _ => ?_⟩
      rw [e]
      exact ⟨_, rep_empty μ⟩
  | emp => exact ⟨∅, by simp, fun μ _ => ⟨_, rep_empty μ⟩⟩
  | all => exact ⟨∅, by simp, fun μ _ => ⟨_, rep_specialFibre_univ hS μ⟩⟩
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨F₁, p₁, q₁⟩ := ih₁
    obtain ⟨F₂, p₂, q₂⟩ := ih₂
    refine ⟨F₁ ∪ F₂, fun x hx => ?_, fun μ hc => ?_⟩
    · rcases Finset.mem_union.1 hx with hx | hx
      exacts [p₁ x hx, p₂ x hx]
    · obtain ⟨T₁, r₁⟩ := q₁ μ (fun x hx => hc x (Finset.mem_union_left _ hx))
      obtain ⟨T₂, r₂⟩ := q₂ μ (fun x hx => hc x (Finset.mem_union_right _ hx))
      exact ⟨_, rep_union μ r₁ r₂⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨F₁, p₁, q₁⟩ := ih₁
    obtain ⟨F₂, p₂, q₂⟩ := ih₂
    refine ⟨F₁ ∪ F₂, fun x hx => ?_, fun μ hc => ?_⟩
    · rcases Finset.mem_union.1 hx with hx | hx
      exacts [p₁ x hx, p₂ x hx]
    · obtain ⟨T₁, r₁⟩ := q₁ μ (fun x hx => hc x (Finset.mem_union_left _ hx))
      obtain ⟨T₂, r₂⟩ := q₂ μ (fun x hx => hc x (Finset.mem_union_right _ hx))
      exact ⟨_, rep_inter μ r₁ r₂⟩
theorem cut_reps (hS : Hyp Λ O K)
    (hm₁ : ∀ (μ : ModelModification Λ A) (S : Finset (J × ℚ)), (∀ x ∈ S, 0 ≤ x.2) → ∃ (μ' : ModelModification Λ A) (_ : μ'.Over μ),
      (∀ x ∈ S, μ'.Cut Δ x.1 x.2) ∧ (μ.Fine Δ → μ'.Fine Δ))
    (hm₃ : ∀ (μ : ModelModification Λ A) j r, μ.Cut Δ j r → (∃ T, μ.Rep T {y | (r : ℝ) < Δ.deg j y}) ∧ ∃ T, μ.Rep T {y | Δ.deg j y < r})
    (hm₀ : ∀ j y, 0 ≤ Δ.deg j y) (μ : ModelModification Λ A) (𝒮 : Finset (Set A.Pt)) (h𝒮 : ∀ S ∈ 𝒮, IsCuttable Δ S) :
    ∃ (μ' : ModelModification Λ A) (_ : μ'.Over μ), (μ.Fine Δ → μ'.Fine Δ) ∧ ∀ S ∈ 𝒮, ∃ T, μ'.Rep T S := by
  classical
  have hf : ∀ S ∈ 𝒮, ∃ F : Finset (J × ℚ), (∀ x ∈ F, 0 ≤ x.2) ∧
      ∀ μ : ModelModification Λ A, (∀ x ∈ F, μ.Cut Δ x.1 x.2) → ∃ T, μ.Rep T S := fun S hS' => isCuttable_fin hS hm₃ hm₀ (h𝒮 S hS')
  choose! Fs hF₁ hF₂ using hf
  obtain ⟨μ', o, hc, hfine⟩ := hm₁ μ (𝒮.biUnion Fs) (fun x hx => by
    obtain ⟨S, hS', hx⟩ := Finset.mem_biUnion.1 hx
    exact hF₁ S hS' x hx)
  exact ⟨μ', o, hfine, fun S hS' => hF₂ S hS' μ' (fun x hx => hc x (Finset.mem_biUnion.2 ⟨S, hS', hx⟩))⟩
end CuttableRepresentatives
variable (Λ : Type) [CommRing Λ] (l : ℕ)
open RepresentativePreimage PieceRepresentativeRelations CorrespondenceAdmissibility CuttableRepresentatives in
theorem modificationRepresentsPieces_holds (h : NearbyCycleOperatorFacts Λ l) : ModificationRepresentsPieces Λ l := by
  intro O K _ _ _ _ _ hl hL A
  have hS := hyp_of h.md hl hL (K := K)
  refine ⟨fun ν J Δ μ 𝒮 h𝒮 => ?_, fun μ a hF hN hT hT' => reps_ex hS μ a hF hN hT hT',
    fun μ T T' S S' hT hT' => ⟨rep_sub hS μ hT hT', rep_union μ hT hT', rep_inter μ hT hT'⟩,
    fun μ => ⟨rep_empty μ, rep_specialFibre_univ hS μ⟩, fun μ s s' a h₁ h₂ => reps_unique hS μ s s' a h₁ h₂,
    fun μ' μ o s a h₁ => reps_pre hS o s a h₁, fun μ' μ o s s' a a' h₁ h₂ ht => reps_le hS o s s' a a' h₁ h₂ ht,
    fun μ s₁ s₂ s₃ a₁ a₂ a₃ h₁ h₂ h₃ ht => trp_of_reps_of_trp hS μ s₁ s₂ s₃ a₁ a₂ a₃ h₁ h₂ h₃ ht,
    fun A' μ' μ G s' s a' a h' h R hR ha => weightedCorrespondence_adm_of_rel hS μ' μ G s' s a' a h' h R hR ha⟩
  have hm := h.mo O K hl hL ν A J Δ
  exact cut_reps hS hm.1 hm.2.2.1 hm.2.2.2.2.2.1 μ 𝒮 h𝒮
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ModificationOperatorEquality
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]

theorem lhom_eq {α β : Type} (F G : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ))
    (H : ∀ a, F (Finsupp.single a 1) = G (Finsupp.single a 1)) : F = G := by
  refine Finsupp.lhom_ext fun a b => ?_
  have e : Finsupp.single a b = b • Finsupp.single a (1 : ℤ) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e, F.map_smul, G.map_smul, H]

def phiMap {A : IntegralModel₂ O K} (μ : ModelModification Λ A) : (μ.B.Pt →₀ ℤ) →ₗ[ℤ] (A.Pt →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ fun y : μ.B.Pt => y.map μ.a μ.ov

theorem phiMap_single {A : IntegralModel₂ O K} (μ : ModelModification Λ A) (y : μ.B.Pt) :
    phiMap μ (Finsupp.single y 1) = Finsupp.single (y.map μ.a μ.ov) 1 := by
  simp [phiMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem hecke_comm_of_isLift {A' A : IntegralModel₂ O K} {γ : ModelCorrespondence A' A} {μ' : ModelModification Λ A'} {μ : ModelModification Λ A} {G : WeightedCorrespondence μ'.B μ.B}
    (hG : IsLift γ μ' μ G) : phiMap μ' ∘ₗ G.hk = γ.hk ∘ₗ phiMap μ := by
  refine lhom_eq _ _ fun y => ?_
  simp only [LinearMap.comp_apply, phiMap_single]
  rw [← hG.2.1 y]
  simp [phiMap, Finsupp.lmapDomain_apply]

theorem phiMap_inj (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) {A : IntegralModel₂ O K} (μ : ModelModification Λ A) :
    Function.Injective (phiMap μ) := by
  have hb := ((h.md O K hl hL).2.2.1 A μ).2.1
  intro x y hxy
  exact Finsupp.mapDomain_injective hb.1 hxy

theorem modelModification_pb (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) {A : IntegralModel₂ O K} (hA : A.HasProperBaseChange Λ) (μ : ModelModification Λ A) :
    μ.B.HasProperBaseChange Λ := ((h.md O K hl hL).2.2.1 A μ).1 hA

theorem op_eq (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) {A' A : IntegralModel₂ O K} (γ γ' : WeightedCorrespondence A' A)
    (hP : A'.HasProperBaseChange Λ) (hk : γ.hk = γ'.hk) {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (h₁ : γ.Adm s' s) (h₂ : γ'.Adm s' s)
    (hT : s.t.T ⊆ A.sp) (b : ℤ) : γ.op Λ s' s b = γ'.op Λ s' s b := by
  obtain ⟨δ, -, hδ, hop⟩ := h.ol O K hl hL A' A γ γ' 1 (-1) hP
  obtain ⟨hd, hop⟩ := hop s' s h₁ h₂
  have hz := h.oz O K hl hL A' A δ hP (by rw [hδ, hk]; simp) s' s hd hT b
  rw [hop b, one_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hz
  exact hz

end ModificationOperatorEquality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace HeckeOperatorLift
open IntegralModel₂ MiddleDegreeVanishing ModificationOperatorEquality
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]

theorem nonempty_dgs_empty (ν : TraitValuation O) (A : IntegralModel₂ O K) : Nonempty (DegreeFunctions ν A Empty) := by
  refine ⟨⟨A.M.affineOpens, fun a => a.1, fun a => a.2, ?_, fun _ j => j.elim, fun _ _ j => j.elim,
    fun _ j => j.elim, fun j => j.elim, fun _ j => j.elim⟩⟩
  intro x
  obtain ⟨V, hV, hx, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens A.M))
    (show x ∈ (⊤ : A.M.Opens) from trivial)
  exact ⟨⟨V, hV⟩, hx⟩

theorem dgo_self (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) (A : IntegralModel₂ O K) (s : TruncationPiece A.M) (b : ℤ) :
    dgo Λ A s s b = LinearMap.id := by
  have hB : Bdd (A.Ψ Λ) := ((h.md O K hl hL).1 A).2.2.2.1.bdd (bounded_single₂ _)
  ext z
  simp only [dgo, h.pc.id s hB, LinearMap.id_apply]
  exact DerivedArrowOver.id_act_c3 z

theorem lift_ex (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A)
    (μ' : ModelModification Λ A') (μ : ModelModification Λ A) : ∃ G, IsLift γ μ' μ G := by
  obtain ⟨G, h1, h2, h3, -⟩ := (h.gc O K hl hL).1 A' A γ μ' μ
  exact ⟨G, h1, h2, h3⟩

theorem lift_adm (hl : IsUnit (l : O)) (hL : LiftP O K) (ha : ModificationRepresentsPieces Λ l) {A : IntegralModel₂ O K} {γ : ModelCorrespondence A A}
    {μ : ModelModification Λ A} {G : WeightedCorrespondence μ.B μ.B} (hG : IsLift γ μ μ G) {s : TruncationPiece μ.B.M} {a : AbstractPiece A.Pt} (hs : μ.Reps s a)
    (hst : AbstractPiece.Adm γ.Rel a a) : G.Adm s s :=
  (ha O K hl hL A).2.2.2.2.2.2.2.2 A μ μ G s s a a hs hs γ.Rel (fun y' y r => (hG.1 y' y).1 r) hst

theorem hecke_eq_of_isLift (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) {A : IntegralModel₂ O K} {γ : ModelCorrespondence A A}
    {μ : ModelModification Λ A} {G G' : WeightedCorrespondence μ.B μ.B} (hG : IsLift γ μ μ G) (hG' : IsLift γ μ μ G') : G.hk = G'.hk :=
  LinearMap.ext fun x => phiMap_inj hl hL h μ (LinearMap.congr_fun ((hecke_comm_of_isLift hG).trans (hecke_comm_of_isLift hG').symm) x)

theorem lift_op (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) (ha : ModificationRepresentsPieces Λ l) {A : IntegralModel₂ O K}
    (hA : A.HasProperBaseChange Λ) {γ : ModelCorrespondence A A} {μ : ModelModification Λ A} {G G' : WeightedCorrespondence μ.B μ.B} (hG : IsLift γ μ μ G) (hG' : IsLift γ μ μ G')
    {s : TruncationPiece μ.B.M} {a : AbstractPiece A.Pt} (hs : μ.Reps s a) (hst : AbstractPiece.Adm γ.Rel a a) (b : ℤ) :
    G.op Λ s s b = G'.op Λ s s b :=
  op_eq hl hL h G G' (modelModification_pb hl hL h hA μ) (hecke_eq_of_isLift hl hL h hG hG') (lift_adm hl hL ha hG hs hst)
    (lift_adm hl hL ha hG' hs hst) hs.2.2.1.2.1 b

end HeckeOperatorLift
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace OperatorActionExistence
open IntegralModel₂ MiddleDegreeVanishing ModificationOperatorEquality HeckeOperatorLift
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]

theorem le_self {X : SmallScheme₂} (s : TruncationPiece X) : s.TruncationPieceLeOver (𝟙 X) s := fun _ => ⟨id, fun hy _ => ⟨hy, id, id⟩⟩

theorem lift_comm (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) {A : IntegralModel₂ O K} (hA : A.HasProperBaseChange Λ) {I : Type}
    {U : I → ModelCorrespondence A A} (hU : Fam Λ U) {μ : ModelModification Λ A} {g g' : I} {G G' : WeightedCorrespondence μ.B μ.B} (hG : IsLift (U g) μ μ G)
    (hG' : IsLift (U g') μ μ G') {s : TruncationPiece μ.B.M} (h₁ : G.Adm s s) (h₂ : G'.Adm s s) (hT : s.t.T ⊆ μ.B.sp) (b : ℤ) :
    G.op Λ s s b ∘ₗ G'.op Λ s s b = G'.op Λ s s b ∘ₗ G.op Λ s s b := by
  have hP := modelModification_pb hl hL h hA μ
  obtain ⟨δ₁, -, hk₁, -, hop₁⟩ := h.operatorComposition O K hl hL μ.B μ.B μ.B G G' hP hP
  obtain ⟨δ₂, -, hk₂, -, hop₂⟩ := h.operatorComposition O K hl hL μ.B μ.B μ.B G' G hP hP
  obtain ⟨ha₁, hb₁⟩ := hop₁ s s s h₁ h₂
  obtain ⟨ha₂, hb₂⟩ := hop₂ s s s h₂ h₁
  rw [← hb₁ b, ← hb₂ b]
  refine op_eq hl hL h δ₂ δ₁ hP ?_ ha₂ ha₁ hT b
  rw [hk₁, hk₂]
  refine LinearMap.ext fun x => phiMap_inj hl hL h μ ?_
  have e := LinearMap.congr_fun (hecke_comm_of_isLift hG)
  have e' := LinearMap.congr_fun (hecke_comm_of_isLift hG')
  simp only [LinearMap.comp_apply] at e e' ⊢
  simp only [e, e']
  exact LinearMap.congr_fun (hU.comm g' g) (phiMap μ x)

theorem act_uniq (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) {A : IntegralModel₂ O K} {I : Type}
    {U : I → ModelCorrespondence A A} {μ : ModelModification Λ A} {s : TruncationPiece μ.B.M} {b : ℤ}
    {ρ ρ' : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ.B s b)} (h₁ : IsAct U μ s b ρ) (h₂ : IsAct U μ s b ρ') :
    ρ = ρ' := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact (eq_intCast (ρ.comp MvPolynomial.C) r).trans (eq_intCast (ρ'.comp MvPolynomial.C) r).symm
  · intro g
    obtain ⟨G, hG⟩ := lift_ex hl hL h (U g) μ μ
    rw [h₁ g G hG, h₂ g G hG]

theorem act_ex (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) (ha : ModificationRepresentsPieces Λ l) {A : IntegralModel₂ O K} {I : Type}
    {U : I → ModelCorrespondence A A} (hU : Fam Λ U) (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M) (a : AbstractPiece A.Pt) (b : ℤ) (hs : μ.Reps s a)
    (hst : a.IsStablePiece U) : ∃ ρ, IsAct U μ s b ρ := by
  choose G hG using fun g => lift_ex hl hL h (U g) μ μ
  let T : I → Module.End Λ (HS Λ μ.B s b) := fun g => (G g).op Λ s s b
  have hc : ∀ x ∈ Set.range T, ∀ y ∈ Set.range T, x * y = y * x := by
    rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
    exact lift_comm hl hL h hU.pb hU (hG g) (hG g') (lift_adm hl hL ha (hG g) hs (hst g))
      (lift_adm hl hL ha (hG g') hs (hst g')) hs.2.2.1.2.1 b
  letI : CommRing (Algebra.adjoin ℤ (Set.range T)) := Algebra.adjoinCommRingOfComm ℤ (fun a_ ha_ b_ hb_ _ => (hc) a_ ha_ b_ hb_)
  refine ⟨(Algebra.adjoin ℤ (Set.range T)).val.toRingHom.comp (MvPolynomial.aeval fun g =>
    (⟨T g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ : Algebra.adjoin ℤ (Set.range T))).toRingHom, ?_⟩
  intro g G' hG'
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X,
    Subalgebra.coe_val]
  exact lift_op hl hL h ha hU.pb (hG g) hG' hs (hst g) b

end OperatorActionExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace OperatorWords
open IntegralModel₂ MiddleDegreeVanishing ModificationOperatorEquality HeckeOperatorLift OperatorActionExistence
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]

theorem words (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) (ha : ModificationRepresentsPieces Λ l) {A : IntegralModel₂ O K} (hA : A.HasProperBaseChange Λ)
    {I : Type} (U : I → ModelCorrespondence A A) (μ : ModelModification Λ A) (w : List I) : ∃ G : WeightedCorrespondence μ.B μ.B,
      (∀ y' y, G.Rel y' y → w.foldr (fun g (R : A.Pt → A.Pt → Prop) y' y => ∃ m, R y' m ∧ (U g).Rel m y) Eq
        (y'.map μ.a μ.ov) (y.map μ.a μ.ov)) ∧
      ∀ s a b ρ, μ.Reps s a → a.IsStablePiece U → IsAct U μ s b ρ → G.Adm s s ∧ G.op Λ s s b = ρ (w.map MvPolynomial.X).prod := by
  have hP := modelModification_pb hl hL h hA μ
  induction w with
  | nil =>
    obtain ⟨δ, hr, -, hd⟩ := (h.og O K hl hL).1 μ.B
    refine ⟨δ, fun y' y hy => ?_, fun s a b ρ hs hst hρ => ?_⟩
    · rw [List.foldr_nil, (hr y' y).1 hy]
    · refine ⟨(hd s s).1.2 (le_self s), ?_⟩
      rw [(hd s s).2 (le_self s) b, dgo_self hl hL h, List.map_nil, List.prod_nil, map_one]
      rfl
  | cons g w ih =>
    obtain ⟨Gw, hr, hw⟩ := ih
    obtain ⟨Gg, hGg⟩ := lift_ex hl hL h (U g) μ μ
    obtain ⟨δ, hδr, -, -, hδ⟩ := h.operatorComposition O K hl hL μ.B μ.B μ.B Gw Gg hP hP
    refine ⟨δ, fun y' y hy => ?_, fun s a b ρ hs hst hρ => ?_⟩
    · obtain ⟨m, h₁, h₂⟩ := (hδr y' y).1 hy
      exact ⟨_, hr y' m h₁, (hGg.1 m y).1 h₂⟩
    · obtain ⟨h₁, h₂⟩ := hw s a b ρ hs hst hρ
      obtain ⟨h₄, h₅⟩ := hδ s s s h₁ (lift_adm hl hL ha hGg hs (hst g))
      refine ⟨h₄, ?_⟩
      rw [h₅ b, h₂, List.map_cons, List.prod_cons, map_mul, hρ g Gg hGg]
      rfl

end OperatorWords
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ActionEquivariance
open IntegralModel₂ MiddleDegreeVanishing ModificationOperatorEquality HeckeOperatorLift OperatorActionExistence
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]

theorem equiv_X (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) (ha : ModificationRepresentsPieces Λ l) {A : IntegralModel₂ O K} (hA : A.HasProperBaseChange Λ)
    {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J) {I : Type} {U : I → ModelCorrespondence A A} {g : I} {μ' μ : ModelModification Λ A} (o : μ'.Over μ)
    {s : TruncationPiece μ.B.M} {s' : TruncationPiece μ'.B.M} {a a' : AbstractPiece A.Pt} (hs : μ.Reps s a) (hs' : μ'.Reps s' a') (hto : a.HasPieceMap a')
    (hst : a.IsStablePiece U) (hst' : a'.IsStablePiece U) {G : WeightedCorrespondence μ.B μ.B} {G' : WeightedCorrespondence μ'.B μ'.B} (hG : IsLift (U g) μ μ G)
    (hG' : IsLift (U g) μ' μ' G') (b : ℤ) :
    o.pul s s' b ∘ₗ G.op Λ s s b = G'.op Λ s' s' b ∘ₗ o.pul s s' b := by
  have hP := modelModification_pb hl hL h hA μ
  have hP' := modelModification_pb hl hL h hA μ'
  have hle : s'.TruncationPieceLeOver o.r s := (ha O K hl hL A).2.2.2.2.2.2.1 μ' μ o s s' a a' hs hs' hto
  obtain ⟨γ, -, hγk, hγ⟩ := ((h.mo O K hl hL ν A J Δ).2.1 μ' μ o).2.2.2.2.2.2
  have hγa := (hγ s s').1.2 hle
  rw [← (hγ s s').2 hle b]
  obtain ⟨δ₁, -, hk₁, -, hop₁⟩ := h.operatorComposition O K hl hL μ.B μ.B μ'.B G γ hP hP
  obtain ⟨δ₂, -, hk₂, -, hop₂⟩ := h.operatorComposition O K hl hL μ.B μ'.B μ'.B γ G' hP hP'
  obtain ⟨ha₁, hb₁⟩ := hop₁ s s s' (lift_adm hl hL ha hG hs (hst g)) hγa
  obtain ⟨ha₂, hb₂⟩ := hop₂ s s' s' hγa (lift_adm hl hL ha hG' hs' (hst' g))
  rw [← hb₁ b, ← hb₂ b]
  refine op_eq hl hL h δ₁ δ₂ hP ?_ ha₁ ha₂ hs'.2.2.1.2.1 b
  rw [hk₁, hk₂]
  have hφ : ∀ x, phiMap μ (γ.hk x) = phiMap μ' x := by
    intro x
    refine LinearMap.congr_fun (lhom_eq (phiMap μ ∘ₗ γ.hk) (phiMap μ') fun y' => ?_) x
    obtain ⟨y, hy⟩ := ((h.md O K hl hL).2.2.1 A μ).2.1.2 (y'.map μ'.a μ'.ov)
    simp only [LinearMap.comp_apply]
    rw [hγk y y' hy, phiMap_single, phiMap_single]
    exact congrArg (fun t => Finsupp.single t (1 : ℤ)) hy
  refine LinearMap.ext fun x => phiMap_inj hl hL h μ ?_
  have e := LinearMap.congr_fun (hecke_comm_of_isLift hG)
  have e' := LinearMap.congr_fun (hecke_comm_of_isLift hG')
  simp only [LinearMap.comp_apply] at e e' ⊢
  rw [e, hφ, hφ, e']

theorem equiv (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) (ha : ModificationRepresentsPieces Λ l) {A : IntegralModel₂ O K} (hA : A.HasProperBaseChange Λ)
    {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J) {I : Type} {U : I → ModelCorrespondence A A} {μ' μ : ModelModification Λ A} (o : μ'.Over μ)
    {s : TruncationPiece μ.B.M} {s' : TruncationPiece μ'.B.M} {a a' : AbstractPiece A.Pt} (hs : μ.Reps s a) (hs' : μ'.Reps s' a') (hto : a.HasPieceMap a')
    (hst : a.IsStablePiece U) (hst' : a'.IsStablePiece U) {b : ℤ} {ρ : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ.B s b)}
    {ρ' : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ'.B s' b)} (hρ : IsAct U μ s b ρ) (hρ' : IsAct U μ' s' b ρ')
    (f : MvPolynomial I ℤ) : o.pul s s' b ∘ₗ ρ f = ρ' f ∘ₗ o.pul s s' b := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [show ρ (MvPolynomial.C r) = (r : Module.End Λ _) from eq_intCast (ρ.comp MvPolynomial.C) r,
      show ρ' (MvPolynomial.C r) = (r : Module.End Λ _) from eq_intCast (ρ'.comp MvPolynomial.C) r]
    ext z
    simp only [LinearMap.comp_apply, Module.End.intCast_apply, map_zsmul]
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  | mul_X p g hp =>
    obtain ⟨G, hG⟩ := lift_ex hl hL h (U g) μ μ
    obtain ⟨G', hG'⟩ := lift_ex hl hL h (U g) μ' μ'
    rw [map_mul, map_mul, hρ g G hG, hρ' g G' hG', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, hp, LinearMap.comp_assoc, equiv_X hl hL h ha hA Δ o hs hs' hto hst hst' hG hG' b,
      ← LinearMap.comp_assoc]

end ActionEquivariance
end NearbyCycles
end
end
section
namespace NearbyCycles
def TraitHasRealValuation (l : ℕ) : Prop := ForallTraits l fun O K _ _ _ _ => Nonempty (TraitValuation O)
end NearbyCycles
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace AnnihilationIndependence
open IntegralModel₂ MiddleDegreeVanishing ModificationOperatorEquality HeckeOperatorLift OperatorActionExistence OperatorWords ActionEquivariance
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]

theorem killsAfterInverting_of_isAct {A : IntegralModel₂ O K} {I : Type} {U : I → ModelCorrespondence A A} {μ : ModelModification Λ A} {s₁ s₂ : TruncationPiece μ.B.M} (e : s₁ = s₂) {b : ℤ}
    (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l)
    {ρ₁ : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ.B s₁ b)} {ρ₂ : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ.B s₂ b)}
    (h₁ : IsAct U μ s₁ b ρ₁) (h₂ : IsAct U μ s₂ b ρ₂) (u f : MvPolynomial I ℤ) : KillsAfterInverting ρ₁ u f → KillsAfterInverting ρ₂ u f := by
  subst e
  rw [act_uniq hl hL h h₁ h₂]
  exact id

theorem killsAfterInverting_iff_of_isAct (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) (ha : ModificationRepresentsPieces Λ l) {A : IntegralModel₂ O K} (hA : A.HasProperBaseChange Λ)
    {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J) {I : Type} {U : I → ModelCorrespondence A A} {μ' μ : ModelModification Λ A} (o : μ'.Over μ)
    {s : TruncationPiece μ.B.M} {s' : TruncationPiece μ'.B.M} (hss : s' = s.pre o.r) {a : AbstractPiece A.Pt} (hs : μ.Reps s a) (hst : a.IsStablePiece U)
    {b : ℤ} {ρ : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ.B s b)}
    {ρ' : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ'.B s' b)} (hρ : IsAct U μ s b ρ) (hρ' : IsAct U μ' s' b ρ')
    (u f : MvPolynomial I ℤ) : KillsAfterInverting ρ u f ↔ KillsAfterInverting ρ' u f := by
  subst hss
  have hs' := (ha O K hl hL A).2.2.2.2.2.1 μ' μ o s a hs
  have hto : a.HasPieceMap a := fun y' y e => by subst e; exact ⟨id, fun h₁ _ => ⟨h₁, id, id⟩⟩
  have heq : ∀ f z, o.pul s (s.pre o.r) b (ρ f z) = ρ' f (o.pul s (s.pre o.r) b z) := fun f z =>
    LinearMap.congr_fun (equiv hl hL h ha hA Δ o hs hs' hto hst hst hρ hρ' f) z
  have hbij := ((h.mo O K hl hL ν A J Δ).2.1 μ' μ o).2.2.2.2.2.1 s b
  constructor
  · intro hk z'
    obtain ⟨z, rfl⟩ := hbij.2 z'
    obtain ⟨m, hm⟩ := hk z
    exact ⟨m, by rw [← heq, hm, map_zero]⟩
  · intro hk z
    obtain ⟨m, hm⟩ := hk (o.pul s (s.pre o.r) b z)
    exact ⟨m, hbij.1 (by rw [heq, hm, map_zero])⟩

theorem annihilates_of_isAct (hl : IsUnit (l : O)) (hL : LiftP O K) (h : NearbyCycleOperatorFacts Λ l) (ha : ModificationRepresentsPieces Λ l) {A : IntegralModel₂ O K}
    {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J) {I : Type} {U : I → ModelCorrespondence A A} (hU : Fam Λ U) (μ : ModelModification Λ A)
    (s : TruncationPiece μ.B.M) (a : AbstractPiece A.Pt) (b : ℤ) (ρ : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ.B s b))
    (u f : MvPolynomial I ℤ) (hs : μ.Reps s a) (hst : a.IsStablePiece U) (hρ : IsAct U μ s b ρ) (hk : KillsAfterInverting ρ u f) :
    KlA Λ U u f a b := by
  intro μ₂ s₂ ρ₂ hs₂ hρ₂
  obtain ⟨μ', ⟨o⟩, ⟨o₂⟩, -⟩ := ((h.mo O K hl hL ν A J Δ).2.2.2.1 μ).2 μ₂
  have e₁ := (ha O K hl hL A).2.2.2.2.2.1 μ' μ o s a hs
  have e₂ := (ha O K hl hL A).2.2.2.2.2.1 μ' μ₂ o₂ s₂ a hs₂
  have e := (ha O K hl hL A).2.2.2.2.1 μ' _ _ a e₁ e₂
  obtain ⟨ρ', hρ'⟩ := act_ex hl hL h ha hU μ' (s.pre o.r) a b e₁ hst
  obtain ⟨ρ'', hρ''⟩ := act_ex hl hL h ha hU μ' (s₂.pre o₂.r) a b e₂ hst
  have k₁ := (killsAfterInverting_iff_of_isAct hl hL h ha hU.pb Δ o rfl hs hst hρ hρ' u f).1 hk
  exact (killsAfterInverting_iff_of_isAct hl hL h ha hU.pb Δ o₂ rfl hs₂ hst hρ₂ hρ'' u f).2 (killsAfterInverting_of_isAct e hl hL h hρ' hρ'' u f k₁)

end AnnihilationIndependence

variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem familyActsOnPieces_of_representsPieces (h : NearbyCycleOperatorFacts Λ l) (ha : ModificationRepresentsPieces Λ l) (hv : TraitHasRealValuation l) : FamilyActsOnPieces Λ l := by
  intro O K _ _ _ _ _ hl hL A I U hU
  obtain ⟨ν⟩ := hv O K hl hL
  obtain ⟨Δ⟩ := HeckeOperatorLift.nonempty_dgs_empty ν A
  refine ⟨fun μ s a b hs hst => ?_, fun μ' μ o s s' a a' b ρ ρ' hs hs' hto hst hst' hρ hρ' f z => ?_,
    fun μ s a b ρ u f hs hst hρ hk => AnnihilationIndependence.annihilates_of_isAct hl hL h ha Δ hU μ s a b ρ u f hs hst hρ hk,
    fun μ w => OperatorWords.words hl hL h ha hU.pb U μ w⟩
  · obtain ⟨ρ, hρ⟩ := OperatorActionExistence.act_ex hl hL h ha hU μ s a b hs hst
    exact ⟨ρ, hρ, fun ρ' h' => OperatorActionExistence.act_uniq hl hL h h' hρ⟩
  · exact LinearMap.congr_fun (ActionEquivariance.equiv hl hL h ha hU.pb Δ o hs hs' hto hst hst' hρ hρ' f) z

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace NaturalityComposition
open MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]

theorem nat_lo (hPc : PieceCalculus Λ) {X Y : SmallScheme₂} (r : Y ⟶ X) {K' : D Λ Y} {K : D Λ X} (ψ : DerivedArrowOver r 0 K' K)
    (hK' : Bdd K') (hK : Bdd K) {s₁ s₂ : TruncationPiece X} {s₁' s₂' : TruncationPiece Y} (h₁ : s₁'.TruncationPieceLeOver r s₁) (h₂ : s₂'.TruncationPieceLeOver r s₂)
    (h : s₂.TruncationPieceLeOver (𝟙 X) s₁) (h' : s₂'.TruncationPieceLeOver (𝟙 Y) s₁') (b : ℤ) (y : EtaleHypercohomology (s₁.ob K) b) :
    (TruncationPiece.lo s₂' s₂ ψ).act ((TruncationPiece.lo s₂ s₁ (DerivedArrowOver.id K)).act y b) b =
      (TruncationPiece.lo s₂' s₁' (DerivedArrowOver.id K')).act ((TruncationPiece.lo s₁' s₁ ψ).act y b) b := by
  rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id r) (by simp : (0:ℤ) + b = b) (by simp : (0:ℤ) + b = b) (by simp : (0:ℤ) + 0 = 0),
    DerivedArrowOver.act_act _ _ _ (Category.id_comp r) (by simp : (0:ℤ) + b = b) (by simp : (0:ℤ) + b = b) (by simp : (0:ℤ) + 0 = 0),
    hPc.comp r (Category.comp_id r) (by simp : (0:ℤ) + 0 = 0) ψ (DerivedArrowOver.id K) h₂ h hK' hK hK,
    hPc.comp r (Category.id_comp r) (by simp : (0:ℤ) + 0 = 0) (DerivedArrowOver.id K') ψ h' h₁ hK' hK' hK, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]

theorem comp_lo (hPc : PieceCalculus Λ) {X : SmallScheme₂} {K : D Λ X} (hK : Bdd K) {s₁ s₂ s₃ : TruncationPiece X}
    (h₁ : s₂.TruncationPieceLeOver (𝟙 X) s₁) (h₂ : s₃.TruncationPieceLeOver (𝟙 X) s₂) (b : ℤ) (y : EtaleHypercohomology (s₁.ob K) b) :
    (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id K)).act ((TruncationPiece.lo s₂ s₁ (DerivedArrowOver.id K)).act y b) b = (TruncationPiece.lo s₃ s₁ (DerivedArrowOver.id K)).act y b := by
  rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id (𝟙 X)) (by simp : (0:ℤ) + b = b) (by simp : (0:ℤ) + b = b) (by simp : (0:ℤ) + 0 = 0),
    hPc.comp (𝟙 X) (Category.comp_id _) (by simp : (0:ℤ) + 0 = 0) (DerivedArrowOver.id K) (DerivedArrowOver.id K) h₂ h₁ hK hK hK, DerivedArrowOver.comp_id]

end NaturalityComposition
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace RepresentativeMonotonicity
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]

theorem le_pre {X Y : SmallScheme₂} (g : Y ⟶ X) (s : TruncationPiece X) : (s.pre g).TruncationPieceLeOver g s :=
  fun _ => ⟨id, fun hy _ => ⟨hy, id, id⟩⟩

theorem pre_pre_le_pre {X Y Z W : SmallScheme₂} (g : Y ⟶ X) (h : Z ⟶ Y) (k : Z ⟶ W) (g' : W ⟶ X) (e : ∀ z, g (h z) = g' (k z))
    (s : TruncationPiece X) : ((s.pre g).pre h).TruncationPieceLeOver k (s.pre g') := by
  intro z
  refine ⟨fun hz => ?_, fun hy _ => ⟨?_, fun hz => ?_, fun hz => ?_⟩⟩
  · show g' (k z) ∈ s.F; rw [← e]; exact hz
  · show g' (k z) ∈ s.Y; rw [← e]; exact hy
  · show g' (k z) ∈ s.t.T; rw [← e]; exact hz
  · show g' (k z) ∈ s.t.T'; rw [← e]; exact hz

theorem le_id {X : SmallScheme₂} (s₀ s : TruncationPiece X) (hF : ∀ y, y ∈ s₀.F → y ∈ s.F) (hY : ∀ y, y ∈ s₀.Y → y ∉ s.F → y ∈ s.Y)
    (hT : ∀ y, y ∈ s₀.Y → y ∉ s.F → y ∈ s₀.t.T → y ∈ s.t.T) (hT' : ∀ y, y ∈ s₀.Y → y ∉ s.F → y ∈ s₀.t.T' → y ∈ s.t.T') :
    s₀.TruncationPieceLeOver (𝟙 X) s :=
  fun y => ⟨hF y, fun hy hn => ⟨hY y hy hn, hT y hy hn, hT' y hy hn⟩⟩

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem red_map {A B : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) :
    (y.map a h).red.pt = a y.red.pt := by
  simp [IntegralModel₂.SpecialFibrePoints₂.pt, IntegralModel₂.Pt.red, IntegralModel₂.Pt.map]
  rfl

theorem map_map {A B C : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) (c : B.M ⟶ C.M)
    (h' : c ≫ C.f = B.f) (e : A.M ⟶ C.M) (he : a ≫ c = e) :
    (y.map a h).map c h' = y.map e (by rw [← he, Category.assoc, h', h]) := by
  apply Subtype.ext; simp [IntegralModel₂.Pt.map, ← he]

theorem rep_mono {A : IntegralModel₂ O K} (μ : ModelModification Λ A)
    (hpt : ∀ T : Set μ.B.M, IsLocallyClosed T → T ⊆ μ.B.sp → T.Nonempty → ∃ y : μ.B.Pt, y.red.pt ∈ T)
    {T T' : Set μ.B.M} {S S' : Set A.Pt} (h : μ.Rep T S) (h' : μ.Rep T' S') (hS : S ⊆ S') : T ⊆ T' := by
  intro x hx; by_contra hx'
  obtain ⟨y, hy⟩ := hpt (T ∩ T'ᶜ) (h.1.isLocallyClosed.inter h'.1.isOpen_compl.isLocallyClosed)
    (fun z hz => h.2.1 hz.1) ⟨x, hx, hx'⟩
  exact hy.2 ((h'.2.2 y).2 (hS ((h.2.2 y).1 hy.1)))

theorem rep_in {A : IntegralModel₂ O K} {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J) (S : Finset J) (d : J → ℚ) (μ μ' : ModelModification Λ A)
    (R : μ'.B.M ⟶ μ.B.M) (hR : R ≫ μ.a = μ'.a)
    (hpt : ∀ T : Set μ'.B.M, IsLocallyClosed T → T ⊆ μ'.B.sp → T.Nonempty → ∃ y : μ'.B.Pt, y.red.pt ∈ T)
    (hsp : ∀ x, R x ∈ μ.B.sp → x ∈ μ'.B.sp) (s s₀ : TruncationPiece μ.B.M) (hY : s₀.Y ≤ s.Y)
    (hdeg : ∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
      (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j))
    {c : ℚ} (hc : 0 < c) {T : Set μ'.B.M} (hT : μ'.Rep T {y | ∀ j ∈ S, (d j : ℝ) - c < Δ.deg j y})
    (x : μ'.B.M) (hx : R x ∈ s₀.Y) (hs : R x ∈ μ.B.sp) : x ∈ T := by
  by_contra hxT
  have hR' : R ≫ μ.B.f = μ'.B.f := by rw [← μ.ov, ← Category.assoc, hR, μ'.ov]
  obtain ⟨y, hy⟩ := hpt ((R ⁻¹ᵁ s₀.Y : Set μ'.B.M) ∩ μ'.B.sp ∩ Tᶜ)
    ((((R ⁻¹ᵁ s₀.Y).isOpen.isLocallyClosed).inter μ'.B.isClosed_sp₂.isLocallyClosed).inter
      hT.1.isOpen_compl.isLocallyClosed) (fun z hz => hz.1.2) ⟨x, ⟨hx, hsp x hs⟩, hxT⟩
  have h1 : (y.map R hR').red.pt ∈ s₀.Y := by rw [red_map]; exact hy.1.1
  have h2 := (hdeg (y.map R hR') (hY h1)).2.1 h1
  rw [map_map y R hR' μ.a μ.ov μ'.a hR] at h2
  apply hy.2
  refine (hT.2.2 y).2 fun j hj => ?_
  rw [h2 j hj]
  have : (0 : ℝ) < c := by exact_mod_cast hc
  linarith

end RepresentativeMonotonicity
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def CohomologyLimitExistential : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J)
  (d : J → ℚ) (μ : ModelModification Λ A) (s s₀ : TruncationPiece μ.B.M), (∀ j ∈ S, μ.Cut Δ j (d j)) → μ.B.spᶜ ⊆ s₀.Y → s₀.F = s.F → s₀.Y ≤ s.Y →
  s₀.t = spP μ.B → (∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
    (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) → ∀ b : ℤ,
  (∀ z : HS Λ μ.B s₀ b, ∃ (μ₁ : ModelModification Λ A) (o₁ : μ₁.Over μ) (c₀ : ℚ) (T₁ : Set μ₁.B.M)
    (hT₁ : μ₁.Rep T₁ {y | ∀ j ∈ S, (d j : ℝ) - c₀ < Δ.deg j y}), 0 < c₀ ∧
    o₁.pul s₀ (s₀.pre o₁.r) b z ∈ Set.range (dgo Λ μ₁.B ((s.pre o₁.r).wt (ClosedPair.cl T₁ hT₁.1)) (s₀.pre o₁.r) b)) ∧
  ∀ (c₁ : ℚ), 0 < c₁ → s.t.T' = ∅ → μ.Rep s.t.T {y | ∀ j ∈ S, (d j : ℝ) - c₁ < Δ.deg j y} →
    ∀ x : HS Λ μ.B s b, dgo Λ μ.B s s₀ b x = 0 → ∃ (μ₁ : ModelModification Λ A) (o₁ : μ₁.Over μ) (c₀ : ℚ) (T₁ : Set μ₁.B.M)
    (hT₁ : μ₁.Rep T₁ {y | ∀ j ∈ S, (d j : ℝ) - c₀ < Δ.deg j y}), 0 < c₀ ∧ c₀ ≤ c₁ ∧
    o₁.pul s ((s.pre o₁.r).wt (ClosedPair.cl T₁ hT₁.1)) b x = 0
namespace AnnihilationDescent
variable {Λ}
theorem desc (hPc : PieceCalculus Λ) {X Y : SmallScheme₂} (g : Y ⟶ X) {K' : D Λ Y} {K : D Λ X} (ψ : DerivedArrowOver g 0 K' K) (hK' : Bdd K')
    (hK : Bdd K) {p₀ p : TruncationPiece X} (hle : p₀.TruncationPieceLeOver (𝟙 X) p) (hle' : (p₀.pre g).TruncationPieceLeOver (𝟙 Y) (p.pre g)) (b : ℤ)
    (hb : Function.Surjective ((TruncationPiece.lo (p.pre g) p ψ).actLinearMap b b))
    (hb₀ : Function.Injective ((TruncationPiece.lo (p₀.pre g) p₀ ψ).actLinearMap b b)) (v : EtaleHypercohomology (p₀.ob K) b)
    (hv : ((TruncationPiece.lo (p₀.pre g) p₀ ψ).actLinearMap b b) v ∈ Set.range ((TruncationPiece.lo (p₀.pre g) (p.pre g) (DerivedArrowOver.id K')).actLinearMap b b)) :
    v ∈ Set.range ((TruncationPiece.lo p₀ p (DerivedArrowOver.id K)).actLinearMap b b) := by
  obtain ⟨u, hu⟩ := hv
  obtain ⟨w, rfl⟩ := hb u
  refine ⟨w, hb₀ ?_⟩
  rw [← hu]
  exact NaturalityComposition.nat_lo hPc g ψ hK' hK (RepresentativeMonotonicity.le_pre g p) (RepresentativeMonotonicity.le_pre g p₀) hle hle' b w
theorem kill (hPc : PieceCalculus Λ) {X Y : SmallScheme₂} (g : Y ⟶ X) {K' : D Λ Y} {K : D Λ X} (ψ : DerivedArrowOver g 0 K' K) (hK' : Bdd K')
    (hK : Bdd K) {p p₁ : TruncationPiece X} {p' p₁' : TruncationPiece Y} (h₁ : p'.TruncationPieceLeOver g p) (h₂ : p₁'.TruncationPieceLeOver g p₁) (hle : p₁.TruncationPieceLeOver (𝟙 X) p)
    (hle' : p₁'.TruncationPieceLeOver (𝟙 Y) p') (b : ℤ) (v : EtaleHypercohomology (p.ob K) b) (hv : ((TruncationPiece.lo p₁ p (DerivedArrowOver.id K)).actLinearMap b b) v = 0) :
    ((TruncationPiece.lo p₁' p' (DerivedArrowOver.id K')).actLinearMap b b) (((TruncationPiece.lo p' p ψ).actLinearMap b b) v) = 0 := by
  have := NaturalityComposition.nat_lo hPc g ψ hK' hK h₁ h₂ hle hle' b v
  change (TruncationPiece.lo p₁' p' (DerivedArrowOver.id K')).act ((TruncationPiece.lo p' p ψ).act v b) b = 0
  rw [← this]
  change (TruncationPiece.lo p₁' p₁ ψ).act (((TruncationPiece.lo p₁ p (DerivedArrowOver.id K)).actLinearMap b b) v) b = 0
  rw [hv]; exact DerivedArrowOver.act_zero _ _
end AnnihilationDescent
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace EtaleBaseChangeModel
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem g_open (A : IntegralModel₂ O K) : IsOpenImmersion A.g := by
  have := (inferInstance : Trait O K).op
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) A.sq.flip inferInstance

theorem isPullback_genericFibre_baseChange (A : IntegralModel₂ O K) {U : SmallScheme₂} (u : U ⟶ A.M) :
    IsPullback (pullback.snd A.g u) (pullback.fst A.g u ≫ A.fG) (u ≫ A.f) (specMapOfRingHom₂ (algebraMap O K)) :=
  (IsPullback.of_hasPullback A.g u).flip.paste_vert A.sq

theorem dense_range_genericFibre_of_etale (A : IntegralModel₂ O K) {U : SmallScheme₂} (u : U ⟶ A.M) [Etale u] :
    Dense (Set.range (pullback.snd A.g u)) := by
  have := g_open A
  have ho : IsOpenMap u.base := u.isOpenMap
  rw [IsOpenImmersion.range_pullbackSnd]
  exact A.dense.preimage ho

def ebc (A : IntegralModel₂ O K) {U : SmallScheme₂} [IsQuasiCompactSeparated U] (u : U ⟶ A.M) [Etale u] : IntegralModel₂ O K where
  M := U
  f := u ≫ A.f
  G := pullback A.g u
  g := pullback.snd A.g u
  fG := pullback.fst A.g u ≫ A.fG
  sq := isPullback_genericFibre_baseChange A u
  dense := dense_range_genericFibre_of_etale A u

end EtaleBaseChangeModel
end NearbyCycles
end
end
