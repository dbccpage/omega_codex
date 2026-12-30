import Gln.Results.Clauses.Motives.Correspondences.CohomologicalSteps
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver Coef IsQuasiCompactSeparated)
open EtaleCohomologyTheory.Loc

namespace MainClauses.ArithmeticGeometry.Chow

namespace Local

variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] {X C : Scheme.{0}}

theorem etale_of_le (c : C ⟶ X) {V : X.Opens} (h : Etale (c ∣_ V)) {U : C.Opens} (hU : U ≤ c ⁻¹ᵁ V) : Etale (U.ι ≫ c) := by
  rw [← C.homOfLE_ι hU, Category.assoc, ← morphismRestrict_ι]
  infer_instance

theorem closed_image {f : X ⟶ Sp κ} [IsSeparated f] (c : C ⟶ X) (F : Finset (Sp κ ⟶ C)) (hF : ∀ z ∈ F, (z ≫ c) ≫ f = 𝟙 _) :
    IsClosed (⋃ z ∈ F, Set.range (z ≫ c)) :=
  isClosed_biUnion_finset fun z hz => range_pt (z ≫ c) ▸ closed_pt (hF z hz)

theorem finite_image (c : C ⟶ X) (F : Finset (Sp κ ⟶ C)) : (⋃ z ∈ F, Set.range (z ≫ c)).Finite :=
  F.finite_toSet.biUnion fun z _ => range_pt (z ≫ c) ▸ Set.finite_singleton _

variable [IsAlgClosed κ]

theorem exists_point {f : X ⟶ Sp κ} [IsProper f] (c : C ⟶ X) [Etale c] {p : Sp κ ⟶ X} (hp : p ≫ f = 𝟙 _) (y : C) (hy : c y ∈ Set.range p) :
    ∃ z : Sp κ ⟶ C, z ≫ c = p ∧ z (pt κ) = y := by
  have := locallyQuasiFinite_of_etale₅ c
  rw [range_pt, Set.mem_singleton_iff] at hy
  have cl : IsClosed {y} := isClosed_of_closure_subset fun y' h => by
    have s : y ⤳ y' := specializes_iff_mem_closure.2 h
    obtain ⟨O, hO, e⟩ := iso_open c y'
    have : c y' ∈ ({p (pt κ)} : Set X) := (s.map c.continuous).mem_closed (closed_pt hp) hy
    exact (e y (s.mem_open O.2 hO) (hy.trans (Set.mem_singleton_iff.1 this).symm)).symm
  have e := pointOfClosedPoint_apply (c ≫ f) y cl (pt κ)
  refine ⟨pointOfClosedPoint (c ≫ f) y cl, ext_of_apply_closedPoint_eq f ?_ hp ?_, e⟩
  · rw [Category.assoc, pointOfClosedPoint_comp]
  · exact (congrArg c e).trans hy

theorem trace_points {f : X ⟶ Sp κ} [IsProper f] {c : C ⟶ X} [IsFinite c] {P : EtaleCohomologyTheory.D Λ X} {u : DerivedArrowOver c 0 (done Λ C) P} (hu : u.IsPush)
    (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (F : Finset (Sp κ ⟶ C)) (hF : ∀ z ∈ F, (z ≫ c) ≫ f = 𝟙 _) (wt : ∀ z ∈ F, EtaleCohomologyTheory.IsWt u τ (z ≫ c) fun _ => 1)
    (SC : RS (c ⁻¹' ⋃ z ∈ F, Set.range (z ≫ c)) (done Λ C)) {n : ℤ} (η : EtaleHypercohomology SC.R n) (x : EtaleHypercohomology (done Λ X) n)
    (lift : ∀ q : Sp κ ⟶ X, q ≫ f = 𝟙 _ → ∀ S : RS (Set.range q) (done Λ X), ∃ θ : EtaleHypercohomology S.R n, S.T.a.act θ n = x)
    (off : ∀ z : Sp κ ⟶ C, (z ≫ c) ≫ f = 𝟙 _ → z ∉ F → η ∈ G0 z SC.R n)
    (on : ∀ z ∈ F, ∀ (S : RS (Set.range (z ≫ c)) (done Λ X)) (θ : EtaleHypercohomology S.R n) k, S.T.a.act θ n = x → η - (SC.map S (DerivedArrowOver.u c) k).act θ n ∈ G0 z SC.R n) :
    EtaleCohomologyTheory.trL hu τ n (SC.T.a.act η n) = (F.card : Λ) • x := by
  classical
  have cZ := closed_image c F hF
  have fZ := finite_image c F
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  obtain ⟨A⟩ := RS.nonempty cZ (bdd_one (Λ := Λ) X)
  obtain ⟨B⟩ := RS.nonempty cZ (hu.bdd (bdd_one C))
  obtain ⟨w, rfl⟩ : ∃ w : EtaleHypercohomology B.R n, (SC.map B u Set.Subset.rfl).act w n = η := ((RS.map_push SC B hu rfl).acyc n n (zero_add n)).2 η
  have key : ∀ q : Sp κ ⟶ X, ∃ ϑ : EtaleHypercohomology A.R n, (∃ z ∈ F, z ≫ c = q) → A.T.a.act ϑ n = x ∧
      (∀ q' : Sp κ ⟶ X, q' ≫ f = 𝟙 _ → q ≠ q' → ϑ ∈ G0 q' A.R n) ∧
      (A.map B τ id_preimage_subset).act w n - ((F.filter fun z => z ≫ c = q).card : Λ) • ϑ ∈ G0 q A.R n := fun q => by
    by_cases hq : ∃ z ∈ F, z ≫ c = q
    swap
    · exact ⟨0, fun h => (hq h).elim⟩
    obtain ⟨z₀, h₀, e₀⟩ := hq
    have qf : q ≫ f = 𝟙 _ := e₀ ▸ hF z₀ h₀
    obtain ⟨S⟩ := RS.nonempty (Z := Set.range q) (range_pt q ▸ closed_pt qf) (bdd_one (Λ := Λ) X)
    obtain ⟨θ, hθ⟩ := lift q qf S
    have sub₀ : Set.range q ⊆ ⋃ z ∈ F, Set.range (z ≫ c) := fun y hy => Set.mem_biUnion h₀ (e₀ ▸ hy)
    have sub : (𝟙 X : X ⟶ X) ⁻¹' Set.range q ⊆ ⋃ z ∈ F, Set.range (z ≫ c) := sub₀
    refine ⟨(A.map S (DerivedArrowOver.u (𝟙 X)) sub).act θ n, fun _ => ⟨?_, fun q' h' ne => ?_, ?_⟩⟩
    · rw [RS.a_act, hθ]
      exact EtaleCohomologyTheory.puL_id n x
    · refine G0.pull (Category.comp_id q') (G0.of_zero (S.van ⟨κ, q'⟩ fun h => ne ?_) θ) _
      rw [range_pt] at h
      exact ext_of_apply_closedPoint_eq f qf h' (Set.mem_singleton_iff.1 h).symm
    · have count : ∑ᶠ z ∈ {z : Sp κ ⟶ C | z ≫ c = q}, (1 : Λ) * (if z ∈ F then 1 else 0) = (F.filter fun z => z ≫ c = q).card := by
        rw [finsum_mem_eq_sum_of_inter_support_eq _ (t := F.filter fun z => z ≫ c = q), Finset.card_eq_sum_ones, Nat.cast_sum]
        · exact Finset.sum_congr rfl fun z hz => by simp [(Finset.mem_filter.1 hz).1]
        · ext z
          by_cases h : z ∈ F <;> simp [h]
      rw [← count]
      refine proj hu q (e₀ ▸ wt z₀ h₀) (fun z => if z ∈ F then 1 else 0) cZ (TopologicalSpace.NoetherianSpace.isCompact _) A B SC _ w ?_
      rintro z rfl
      rw [RS.map_act SC A S (Category.comp_id c) _ _ _ _ (Set.preimage_mono sub₀), unitArrow_comp]
      by_cases h : z ∈ F
      · rw [if_pos h, one_smul]
        exact on z h S θ _ hθ
      · rw [if_neg h, zero_smul, sub_zero]
        exact off z qf h
  choose ϑ hϑ using key
  have E : (A.map B τ id_preimage_subset).act w n = ∑ z ∈ F, ϑ (z ≫ c) := by
    refine sub_eq_zero.1 (eq_zero_supp f cZ fZ A.van _ fun q qf hq => ?_)
    obtain ⟨z₀, h₀, e₀⟩ := Set.mem_iUnion₂.1 hq
    rw [range_pt] at e₀
    have e : z₀ ≫ c = q := ext_of_apply_closedPoint_eq f (hF z₀ h₀) qf (Set.mem_singleton_iff.1 e₀).symm
    rw [← F.sum_filter_add_sum_filter_not fun z => z ≫ c = q, ← sub_sub,
      Finset.sum_congr rfl fun z hz => congrArg ϑ (Finset.mem_filter.1 hz).2, Finset.sum_const, ← Nat.cast_smul_eq_nsmul Λ]
    exact sub_mem (hϑ q ⟨z₀, h₀, e⟩).2.2 (Submodule.sum_mem _ fun z hz =>
      (hϑ _ ⟨z, (Finset.mem_filter.1 hz).1, rfl⟩).2.1 q qf (Finset.mem_filter.1 hz).2)
  rw [RS.a_act, EtaleCohomologyTheory.trL_act_of_isPush, ← RS.a_act A B τ id_preimage_subset, E]
  refine (map_sum (A.T.a.actLinearMap n n (zero_add n)) _ _).trans ?_
  rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun z hz => (hϑ _ ⟨z, hz, rfl⟩).1

omit [IsAlgClosed κ] in
theorem germ_eq (mtch : St_match) (axes : ProjectiveProductAxesAndTopClasses Λ κ) (join : LinearMapsPreserveStableClasses Λ κ) (germ : FirstOrderChartsLocalClass Λ κ) {d : ℕ} (φ ψ : C ⟶ Space κ d)
    (h : ψ ≫ Space.π κ d = φ ≫ Space.π κ d) (j : X ⟶ C) [IsOpenImmersion j] [Etale (j ≫ φ)] [Etale (j ≫ ψ)] (z : Sp κ ⟶ C)
    (hz : z (pt κ) ∈ Set.range j) {p : Sp κ ⟶ Space κ d} (hp : p ≫ Space.π κ d = 𝟙 _) (zp : z ≫ ψ = p) {Z : Set C} (cZ : IsClosed Z) (fZ : Z.Finite)
    (SC : RS Z (done Λ C)) (S : RS (Set.range (z ≫ φ)) (done Λ _)) (S' : RS (Set.range p) (done Λ _)) (θ : EtaleHypercohomology S.R (2 * d)) (θ' : EtaleHypercohomology S'.R (2 * d))
    (e : S.T.a.act θ (2 * d) = S'.T.a.act θ' (2 * d)) (k k') :
    (SC.map S' (DerivedArrowOver.u ψ) k').act θ' (2 * d) - (SC.map S (DerivedArrowOver.u φ) k).act θ (2 * d) ∈ G0 z SC.R (2 * d) := by
  obtain ⟨z, rfl⟩ := lift_pt j z hz
  have zπ : z ≫ (j ≫ φ) ≫ Space.π κ d = 𝟙 _ := by rw [← hp, ← zp]; simp [h]
  obtain ⟨g, _, lin, hg⟩ := mtch κ d X (j ≫ φ) (j ≫ ψ) z (by simp [h]) zπ
  have sec : spectrumMap₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ spectrumMap₂ (algebraMap κ (DualNumber κ)) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
  have zg : z ≫ (j ≫ φ) ≫ g = p := by
    have := hg (spectrumMap₂ (algebraMap κ (DualNumber κ)) ≫ z) ⟨by rw [← Category.assoc, sec, Category.id_comp], by simp⟩
    have := congrArg (spectrumMap₂ (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ ·) this
    simp only [← Category.assoc, sec, Category.id_comp] at this ⊢
    exact this.trans zp
  have gπ : g ≫ Space.π κ d = Space.π κ d := lin.1.trans (Category.id_comp _)
  have kg : g ⁻¹' Set.range p ⊆ Set.range ((z ≫ j) ≫ φ) := by
    rintro y ⟨t, ht⟩
    refine ⟨t, g.homeomorph.injective ?_⟩
    rw [← zg] at ht
    simpa using ht
  obtain rfl : θ = (S.map S' (DerivedArrowOver.u g) kg).act θ' (2 * d) := (axes.2 d _ (by simpa using zπ) S).1 (by
    dsimp only
    rw [RS.a_act, e]
    exact (join.2 d g lin _ _).symm)
  obtain ⟨SX⟩ := RS.nonempty (cZ.preimage j.continuous) (bdd_one (Λ := Λ) X)
  have k₁ : (φ ≫ g) ⁻¹' Set.range p ⊆ Z := fun y hy => k (kg (by simpa using hy))
  have k₂ : ((j ≫ φ) ≫ g) ⁻¹' Set.range p ⊆ j ⁻¹' Z := fun y hy => k₁ (by simpa using hy)
  have k₃ : (j ≫ ψ) ⁻¹' Set.range p ⊆ j ⁻¹' Z := fun y hy => k' (by simpa using hy)
  refine G0.of_pull rfl (RS.map_isCartesianOfDegree_of_bcAlong SX SC (isCart_unit j) rfl (EtaleCohomologyTheory.baseChangeAlong_etale _ j)) ?_
  rw [← one_smul Λ ((SC.map S (DerivedArrowOver.u φ) k).act _ _), act_sub_smul, one_smul, RS.map_act SC S S' rfl _ _ _ _ k₁, unitArrow_comp,
    RS.map_act SX SC S' rfl _ _ _ _ k₃, unitArrow_comp, RS.map_act SX SC S' (Category.assoc j φ g).symm _ _ _ _ k₂, unitArrow_comp, ← neg_sub]
  refine neg_mem (germ d X ((j ≫ φ) ≫ g) (j ≫ ψ) z p (by simp [h, gπ]) hp zg (fun y hy => hg y ?_) _ (cZ.preimage j.continuous)
    (fZ.preimage j.isOpenEmbedding.injective.injOn) SX S' k₂ k₃ _ θ')
  rwa [Category.assoc, gπ] at hy

end Local

open Local in
theorem st_local (graph : St_graph) (degreeAt : St_degreeAt) (mtch : St_match) (space : All SpaceLevel) (axes : All ProjectiveProductAxesAndTopClasses) (join : All LinearMapsPreserveStableClasses)
    (germ : All FirstOrderChartsLocalClass) : All Local := by
  intro Λ _ l k _ κ _ _ hl d T _ φ ψ _ P u hu V ⟨⟨t, ht⟩⟩ eφ h τ ⟨W, ⟨⟨s, hs⟩⟩, hW⟩ m ⟨V₀, n₀, _, eψ, hm⟩ x
  have := (space Λ l k κ hl d).1.pr
  have : IsIntegral (Space κ d) := DeRhamComparison.integral_proj κ d
  have : IsProper (ψ ≫ Space.π κ d) := by rw [h]; infer_instance
  have : IsProper ψ := .of_comp ψ (Space.π κ d)
  have ne : Nonempty (φ ⁻¹ᵁ (V ⊓ W)) := by
    have := etale_of_le φ eφ le_rfl
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := nonempty_preirreducible_inter ((φ ⁻¹ᵁ V).ι ≫ φ).isOpenMap.isOpen_range W.2 ⟨_, ⟨t, ht⟩, rfl⟩ ⟨s, hs⟩
    exact ⟨⟨y.1, y.2, hy⟩⟩
  obtain ⟨V', le, n', sub⟩ := (graph κ).2.2 T _ ψ V₀ _ n₀ ne eψ
  obtain ⟨p, hp, pV⟩ := (degreeAt κ d T ψ).1 V' n'
  have e₁ := etale_of_le ψ eψ (U := ψ ⁻¹ᵁ V') fun y hy => le hy
  have e₂ := etale_of_le φ eφ (U := ψ ⁻¹ᵁ V') fun y hy => (sub hy).1
  have mem : ∀ z : Sp κ ⟶ T, z ≫ ψ = p → Set.range z ⊆ ψ ⁻¹ᵁ V' := by
    rintro z rfl _ ⟨y, rfl⟩
    exact pV ⟨y, by simp⟩
  have fin : {z : Sp κ ⟶ T | z ≫ ψ = p}.Finite := ((degreeAt κ d T ψ).2.1 p hp fun z hz => ⟨_, mem z hz, e₁⟩).1
  have card : fin.toFinset.card = m := (Nat.card_eq_card_finite_toFinset fin).symm.trans (hm p hp fun y hy => le (pV hy))
  have hF : ∀ z ∈ fin.toFinset, (z ≫ φ) ≫ Space.π κ d = 𝟙 _ := fun z hz => by
    rw [Category.assoc, ← h, ← Category.assoc, fin.mem_toFinset.1 hz, hp]
  have cZ := (closed_image φ _ hF).preimage φ.continuous
  obtain ⟨SC⟩ := RS.nonempty cZ (bdd_one (Λ := Λ) T)
  obtain ⟨S'⟩ := RS.nonempty (Z := Set.range p) (range_pt p ▸ closed_pt hp) (bdd_one (Λ := Λ) _)
  obtain ⟨θ', rfl⟩ := ((axes Λ l k κ hl).2 d p hp S').2 x
  have k' : ψ ⁻¹' Set.range p ⊆ φ ⁻¹' ⋃ z ∈ fin.toFinset, Set.range (z ≫ φ) := fun y hy => by
    obtain ⟨z, hz, e⟩ := exists_point ((ψ ⁻¹ᵁ V').ι ≫ ψ) hp ⟨y, pV hy⟩ hy
    refine Set.mem_biUnion (x := z ≫ (ψ ⁻¹ᵁ V').ι) (fin.mem_toFinset.2 ((Category.assoc _ _ _).trans hz)) ⟨pt κ, ?_⟩
    simp [e]
  rw [← card]
  refine (congrArg (EtaleCohomologyTheory.trL hu τ _) (RS.a_act SC S' (DerivedArrowOver.u ψ) k' θ').symm).trans
    (trace_points hu τ _ hF (fun z hz => hW _ (hF z hz) ?_) SC _ _ (fun q hq S => ((axes Λ l k κ hl).2 d q hq S).2 _) (fun z hz nz => ?_) fun z hz S θ k₀ e => ?_)
  · rintro _ ⟨y, rfl⟩
    simpa using (sub (mem z (fin.mem_toFinset.1 hz) ⟨y, rfl⟩)).2
  · refine G0.pull rfl (G0.of_zero (S'.van ⟨κ, z ≫ ψ⟩ fun hh => nz (fin.mem_toFinset.2 ?_)) θ') _
    rw [range_pt] at hh
    exact ext_of_apply_closedPoint_eq (Space.π κ d) (by rw [Category.assoc, h, ← Category.assoc, hz]) hp (Set.mem_singleton_iff.1 hh)
  · exact germ_eq mtch (axes Λ l k κ hl) (join Λ l k κ hl) (germ Λ l k κ hl) φ ψ h (ψ ⁻¹ᵁ V').ι z
      ⟨⟨_, mem z (fin.mem_toFinset.1 hz) ⟨pt κ, rfl⟩⟩, rfl⟩ hp (fin.mem_toFinset.1 hz) cZ (φ.finite_preimage (finite_image φ _)) SC S S' θ θ' e k₀ k'

end MainClauses.ArithmeticGeometry.Chow
