import Gln.Results.Clauses.Motives.Correspondences.CohomologicalSteps
import Gln.Results.Clauses.Motives.ChowCohomology.MapsToConstantSheaf

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Chow

namespace Generic

variable {κ : Type} [Field κ] {Λ : Type} [CommRing Λ] {d : ℕ}

theorem dense (V : (Space κ d).Opens) (h : Nonempty V) : DenseRange V.ι := by
  have : IsIntegral (Space κ d) := DeRhamComparison.integral_proj κ d
  obtain ⟨x⟩ := h
  have : Dense (Set.range V.ι) := by
    rw [Scheme.Opens.range_ι]
    exact V.2.dense ⟨x.1, x.2⟩
  exact this

theorem sum_comp {X Y Z : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} {K : D Λ X} {L : D Λ Y} {M : D Λ Z} {I : Type} [Fintype I] (α : DerivedArrowOver f 0 K L) (β : I → DerivedArrowOver f 0 K L)
    (ψ : DerivedArrowOver g 0 L M) {fg} (h : f ≫ g = fg) : (α - ∑ i, β i).comp ψ fg 0 = α.comp ψ fg 0 - ∑ i, (β i).comp ψ fg 0 :=
  (map_sub (compRightLinearMap ψ fg 0 h rfl) _ _).trans (congrArg _ (map_sum (compRightLinearMap ψ fg 0 h rfl) _ _))

theorem comp_sum {X Y Z : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} {K : D Λ X} {L : D Λ Y} {M : D Λ Z} {I : Type} [Fintype I] (φ : DerivedArrowOver f 0 K L) (α : DerivedArrowOver g 0 L M)
    (β : I → DerivedArrowOver g 0 L M) {fg} (h : f ≫ g = fg) : φ.comp (α - ∑ i, β i) fg 0 = φ.comp α fg 0 - ∑ i, φ.comp (β i) fg 0 :=
  (map_sub (compLeftLinearMap φ fg 0 h rfl) _ _).trans (congrArg _ (map_sum (compLeftLinearMap φ fg 0 h rfl) _ _))

theorem sum_act {X : Scheme.{0}} {K L : D Λ X} {I : Type} [Fintype I] (α : DerivedArrowOver (𝟙 X) 0 K L) (β : I → DerivedArrowOver (𝟙 X) 0 K L) {n : ℤ} (w : EtaleHypercohomology L n) :
    (α - ∑ i, β i).act w n = α.act w n - ∑ i, (β i).act w n := by
  simp only [DerivedArrowOver.act_id_map _ _ (zero_add n)]
  exact (map_sub (compRightLinearMap w (𝟙 X) n (by simp) (zero_add n)) _ _).trans (congrArg _ (map_sum (compRightLinearMap w (𝟙 X) n (by simp) (zero_add n)) _ _))

theorem weight [IsAlgClosed κ] {T X : Scheme.{0}} {φ : T ⟶ X} [IsFinite φ] {I : Type} [Fintype I] {Z : I → Scheme.{0}} (ι : ∀ i, Z i ⟶ T) [∀ i, IsClosedImmersion (ι i)]
    {P : D Λ X} {u : DerivedArrowOver φ 0 (done Λ T) P} {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P} {Q : I → D Λ X} {v : ∀ i, DerivedArrowOver (ι i ≫ φ) 0 (done Λ _) (Q i)}
    {σ : ∀ i, DerivedArrowOver (𝟙 X) 0 (done Λ X) (Q i)} {ρ : ∀ i, DerivedArrowOver (𝟙 X) 0 (Q i) P} (hρ : ∀ i, (v i).comp (ρ i) (ι i ≫ φ) 0 = (DerivedArrowOver.u (ι i)).comp u (ι i ≫ φ) 0)
    (p : Sp κ ⟶ X) (part : ∀ x : T, φ x ∈ Set.range p → ∃! i, x ∈ Set.range (ι i)) (hτ : IsWt u τ p fun _ => 1) (hσ : ∀ i, IsWt (v i) (σ i) p fun _ => 1) :
    IsWt u (τ - ∑ i, (σ i).comp (ρ i) (𝟙 X) 0) p fun _ => 0 := by
  intro X' g c P' u' χ hb δ hδ n w
  obtain ⟨τ', hτ'⟩ := (hb.c₂.bij (𝟙 _) p (by simp) 0 0 rfl _).2 ((DerivedArrowOver.u p).comp τ p 0)
  have sq (i) : IsPullback (pullback.fst (ι i) g) (pullback.snd (ι i) g ≫ c) (ι i ≫ φ) p := (IsPullback.of_hasPullback _ _).paste_vert hb.sq
  choose v' hv' using fun i => exists_isBC (sq i) (v i) (DerivedArrowOver.u _) (DerivedArrowOver.cartesianArrow p (Q i)) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  choose σ' hσ' using fun i => ((DerivedArrowOver.cart_isCartesianOfDegree p (Q i)).bij (𝟙 _) p (by simp) 0 0 rfl _).2 ((DerivedArrowOver.u p).comp (σ i) p 0)
  choose ρ' hρ' using fun i => (hb.c₂.bij (𝟙 _) p (by simp) 0 0 rfl _).2 ((DerivedArrowOver.cartesianArrow p (Q i)).comp (ρ i) p 0)
  beta_reduce at hτ' hσ' hρ'
  have e : δ = τ' - ∑ i, (σ' i).comp (ρ' i) (𝟙 _) 0 := by
    refine (hb.c₂.bij (𝟙 _) p (by simp) 0 0 rfl _).1 (hδ.trans ?_)
    beta_reduce
    rw [comp_sum, sum_comp, hτ']
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [assoc _ _ _ p, hρ', ← assoc (ef := p) (h₁ := by simp) (h₃ := by simp) (σ' i) _ _ p, hσ', assoc _ _ _ (𝟙 X)]
  have r (i) : (v' i).comp (ρ' i) (pullback.snd (ι i) g ≫ c) 0 = (DerivedArrowOver.u (pullback.snd (ι i) g)).comp u' (pullback.snd (ι i) g ≫ c) 0 := by
    refine (hb.c₂.bij _ _ (sq i).w.symm 0 0 rfl _).1 ?_
    beta_reduce
    rw [assoc _ _ _ p, hρ', ← assoc (ef := pullback.fst (ι i) g ≫ ι i ≫ φ) (h₁ := (sq i).w.symm) (h₃ := by simp) (v' i) _ _ p, (hv' i).w, assoc _ _ _ (ι i ≫ φ), hρ,
      assoc _ _ _ _ hb.sq.w.symm, hb.w, ← assoc (ef := pullback.fst (ι i) g ≫ ι i) (h₁ := rfl) (h₃ := by simp) _ _ _ _ rfl,
      ← assoc (ef := pullback.fst (ι i) g ≫ ι i) (h₁ := pullback.condition.symm) (h₃ := by simp) _ _ _ _ rfl, DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]
  have : IsFinite c := MorphismProperty.of_isPullback hb.sq ‹_›
  have := @Fintype.ofFinite _ (Van.fin_pts c (𝟙 _))
  have := fun i => @Fintype.ofFinite _ (Van.fin_pts (pullback.snd (ι i) g ≫ c) (𝟙 _))
  let m (a : Σ i, {a : Sp κ ⟶ pullback (ι i) g // a ≫ pullback.snd (ι i) g ≫ c = 𝟙 _}) : {a : Sp κ ⟶ X' // a ≫ c = 𝟙 _} :=
    ⟨a.2.1 ≫ pullback.snd _ _, by rw [Category.assoc, a.2.2]⟩
  have above (a : {a : Sp κ ⟶ X' // a ≫ c = 𝟙 _}) (o : Sp κ) : φ ((a.1 ≫ g) o) ∈ Set.range p :=
    ⟨o, by rw [← Scheme.Hom.comp_apply, Category.assoc, hb.sq.w, ← Category.assoc, a.2, Category.id_comp]⟩
  have mem (a) (o : Sp κ) : ((m a).1 ≫ g) o ∈ Set.range (ι a.1) :=
    ⟨(a.2.1 ≫ pullback.fst _ _) o, by rw [← Scheme.Hom.comp_apply, Category.assoc, pullback.condition, ← Category.assoc]⟩
  have bij : Function.Bijective m := by
    constructor
    · rintro ⟨i, a⟩ ⟨i', a'⟩ h
      obtain rfl : i = i' := (part _ (above (m ⟨i, a⟩) (IsLocalRing.closedPoint κ))).unique (mem ⟨i, a⟩ _) (h ▸ mem ⟨i', a'⟩ _)
      rw [Subtype.ext ((cancel_mono (pullback.snd (ι i) g)).1 (congrArg Subtype.val h) : a.1 = a'.1)]
    · intro a
      obtain ⟨i, hi, -⟩ := part _ (above a (IsLocalRing.closedPoint κ))
      obtain ⟨y, hy⟩ := lift_closed4j _ hi
      exact ⟨⟨i, pullback.lift y a.1 hy, by rw [pullback.lift_snd_assoc, a.2]⟩, Subtype.ext (pullback.lift_snd _ _ _)⟩
  rw [e, sum_act, hτ u' χ hb τ' hτ', finsum_eq_sum_of_fintype, ← bij.sum_comp, Fintype.sum_sigma]
  simp only [zero_smul, _root_.finsum_zero]
  refine sub_eq_zero.2 (Finset.sum_congr rfl fun i _ => ?_)
  rw [← DerivedArrowOver.act_act (σ' i) (ρ' i) w (a := n) _ (zero_add n) (zero_add n), hσ i (v' i) _ (hv' i) (σ' i) (hσ' i), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  rw [DerivedArrowOver.act_act (v' i) (ρ' i) w (Category.comp_id _) (zero_add n) (zero_add n) (add_zero 0), r,
    ← DerivedArrowOver.act_act _ u' w (a := n) _ (zero_add n) (zero_add n), DerivedArrowOver.act_act (DerivedArrowOver.u a.1) _ _ rfl (zero_add n) (zero_add n) (add_zero 0), DerivedArrowOver.cst_comp]

end Generic

open Generic

theorem st_generic (space : All SpaceLevel) : All Generic := by
  intro Λ _ l k _ κ _ _ hl d T φ _ P u hu V hV et
  have := (space Λ l k κ hl d).1.sm
  have := SmoothOfRelativeDimension.smooth d (Space.π κ d)
  have : P.IsGE 0 := by
    obtain ⟨L, u₀, hu₀, ge, -⟩ := exists_push_integral φ (done Λ T)
    obtain ⟨e, rfl⟩ := (hu 0 0 rfl L).2 u₀
    have := ge 0 inferInstance
    exact EtaleCohomologyTheory.IsCartesianOfDegree.isGE ((DerivedArrowOver.isPush_iff_isCartesianOfDegree e).1 (DerivedArrowOver.IsPush.of_comp _ _ hu₀ hu)) 0 0 rfl
  have : P.IsLE 0 := isLE_push_integral4h φ _ hu
  constructor
  · obtain ⟨P', u', -, χ, hu', hb, -⟩ := Van.exists_down (isPullback_morphismRestrict φ V).flip hu 0
    have : IsFinite (φ ∣_ V) := MorphismProperty.of_isPullback hb.sq ‹_›
    obtain ⟨τ', hτ', -⟩ := exists_isTr (φ ∣_ V) hu'
    obtain ⟨τ, hτ⟩ := (bijective (Space.π κ d) V.ι (dense V hV) P).2 (τ'.comp χ V.ι 0)
    refine ⟨τ, V, hV, fun p _ hp => ?_⟩
    obtain ⟨x, rfl⟩ := lift3e V.ι p (by rw [Scheme.Opens.range_ι]; exact hp ⟨_, rfl⟩)
    exact (IsWt.bc hb hτ.symm x _).2 (hτ'.isWt x)
  · rintro τ ⟨O, hO, h⟩
    refine (bijective (Space.π κ d) O.ι (dense O hO) P).1 ((zero (O.ι ≫ Space.π κ d) O.ι _ fun x hx P' χ hχ τ' e w => ?_).trans (by simp))
    obtain ⟨u', hb⟩ := exists_isBC (IsPullback.of_hasPullback φ (x ≫ O.ι)) u (DerivedArrowOver.u _) χ (DerivedArrowOver.cst_isCartesianOfDegree _) hχ
    have sub : Set.range (x ≫ O.ι) ⊆ O := by
      rintro _ ⟨y, rfl⟩
      exact (x y).2
    rw [h (x ≫ O.ι) (by rw [Category.assoc, hx]) sub u' χ hb τ' (e.trans ?_)]
    · simp
    · beta_reduce
      rw [← assoc (ef := x ≫ O.ι) (h₁ := rfl) (h₃ := by simp) _ _ _ O.ι, DerivedArrowOver.cst_comp]

theorem st_additive (generic : All Generic) : All Additive := by
  rintro Λ _ l k _ κ _ _ hl d T φ _ C ⟨closed, V, hV, et, -, part⟩ P u hu τ ⟨O, hO, hτ⟩ Q v hv σ hσ a y
  let := C.fin
  choose U hU hσ using hσ
  choose ρ hρ using fun i => (hv i 0 0 rfl P).2 ((DerivedArrowOver.u (C.ι i)).comp u (C.ι i ≫ φ) 0)
  have : IsIntegral (Space κ d) := DeRhamComparison.integral_proj κ d
  have gen (A : (Space κ d).Opens) (h : Nonempty A) : genericPoint (Space κ d) ∈ (A : Set (Space κ d)) :=
    ((genericPoint_spec _).mem_open_set_iff A.2).2 (by obtain ⟨x⟩ := h; exact ⟨x.1, trivial, x.2⟩)
  have z := (generic Λ l k κ hl d T φ P u hu V hV et).2 (τ - ∑ i, (σ i).comp (ρ i) (𝟙 _) 0)
    ⟨⟨(V ∩ O) ∩ ⋂ i, U i, (V.2.inter O.2).inter (isOpen_iInter_of_finite fun i => (U i).2)⟩,
      ⟨⟨genericPoint (Space κ d), ⟨gen V hV, gen O hO⟩, Set.mem_iInter.2 fun i => gen _ (hU i)⟩⟩, fun p hp sub =>
      weight C.ι hρ p (fun x hx => part x (sub hx).1.1) (hτ p hp fun _ hx => (sub hx).1.2) fun i => hσ i p hp fun _ hx => Set.mem_iInter.1 (sub hx).2 i⟩
  obtain ⟨w, rfl⟩ := hu.wtSurj a y
  have e := sum_act τ (fun i => (σ i).comp (ρ i) (𝟙 _) 0) w
  rw [z, Loc.zero_act] at e
  rw [trL_act_of_isPush, sub_eq_zero.1 e.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have r : puL Λ (C.ι i) a (u.act w a) = (v i).act ((ρ i).act w a) a :=
    (DerivedArrowOver.act_act _ u w rfl (zero_add a) (zero_add a) (add_zero 0)).trans ((congrArg (fun t => DerivedArrowOver.act t w a) (hρ i)).symm.trans
      (DerivedArrowOver.act_act _ _ w _ (zero_add a) (zero_add a) (add_zero 0)).symm)
  rw [r, trL_act_of_isPush, DerivedArrowOver.act_act _ _ w (Category.comp_id _) (zero_add a) (zero_add a) (add_zero 0)]

end MainClauses.ArithmeticGeometry.Chow
