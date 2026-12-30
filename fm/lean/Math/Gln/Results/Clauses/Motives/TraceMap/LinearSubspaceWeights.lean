import Gln.Results.Clauses.Motives.CorrespondenceRing.CompositionSteps
import Gln.Results.Clauses.Schemes.ProjectiveSpace.FirstOrderPoints
import Gln.Results.Clauses.Motives.TraceMap.TopDegreeInjectivity
import Gln.Results.Clauses.Motives.TraceMap.SpecialisationWeights

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open EtaleCohomologyTheory (EtaleHypercohomology done puL DerivedArrowOver Coef)

namespace MainClauses.ArithmeticGeometry.Chow.Section

variable {κ : Type} [Field κ]

theorem pull_comp {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) (x : H ℓ Z i) :
    pull (f ≫ g) i x = pull f i (pull g i x) := LinearMap.congr_fun (EtaleCohomologyTheory.W_pull_comp f g i) x

theorem pull_id {ℓ : ℕ} [Fact ℓ.Prime] (K : St_cup ℓ) {X : Scheme.{0}} (i : ℕ) (x : H ℓ X i) : pull (𝟙 X) i x = x := by
  obtain ⟨m, y, h⟩ := K.rat_surj x
  refine smul_right_injective _ (pow_ne_zero m (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero : (ℓ : ℚ_[ℓ]) ≠ 0)) ?_
  change (ℓ : ℚ_[ℓ]) ^ m • _ = (ℓ : ℚ_[ℓ]) ^ m • _
  rw [← map_smul, h, K.rat_pull]
  exact congrArg _ (K.ext _ _ fun n => by rw [K.level_pull, EtaleCohomologyTheory.puL_id])

structure Keeps (d : ℕ) {n N : ℕ} (j : Space κ n ⟶ Space κ N) : Prop where
  base : j ≫ Space.π κ N = Space.π κ n
  hyper (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ κ) : pull j 2 (h.h N) = h.h n
  inj (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] : (l : κ) ≠ 0 → Function.Injective (puL Λ j (2 * d : ℕ))

theorem Keeps.comp {d n N M : ℕ} {j : Space κ n ⟶ Space κ N} {j' : Space κ N ⟶ Space κ M} (h : Keeps d j) (h' : Keeps d j') : Keeps d (j ≫ j') where
  base := by rw [Category.assoc, h'.base, h.base]
  hyper ℓ _ x := by rw [pull_comp, h'.hyper, h.hyper]
  inj Λ _ l k _ hl x y e := by
    rw [EtaleCohomologyTheory.puL_comp, EtaleCohomologyTheory.puL_comp] at e
    exact h'.inj Λ l k hl (h.inj Λ l k hl e)

theorem isLinear {n : ℕ} {ι : Space κ n ⟶ Space κ (n + 1)} (h : IsStandard ι) : IsLinear (𝟙 _) ι := by
  refine ⟨by rw [h.1, Category.id_comp], Matrix.of fun i j => if i = j.castSucc then 1 else 0, fun L _ ρ s a _ ha => ?_⟩
  rw [Category.comp_id] at ha
  have e : (Matrix.of fun (i : Fin (n + 1 + 1)) (j : Fin (n + 1)) => if i = j.castSucc then (1 : κ) else 0).map ρ *ᵥ a =
      Fin.snoc (α := fun _ => L) a 0 := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [Matrix.mulVec, dotProduct, (Fin.castSucc_lt_last _).ne']
    · simp [Matrix.mulVec, dotProduct, apply_ite ρ]
  rw [e]
  exact h.2 (.of L) s a ha

theorem exists_matrix {n : ℕ} {a b : Fin n → κ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ M M' : Matrix (Fin n) (Fin n) κ, M' * M = 1 ∧ M * M' = 1 ∧ M *ᵥ a = b := by
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((LinearEquiv.toSpanNonzeroSingleton κ _ a ha).symm ≪≫ₗ LinearEquiv.toSpanNonzeroSingleton κ _ b hb)
  refine ⟨LinearMap.toMatrix' g.toLinearMap, LinearMap.toMatrix' g.symm.toLinearMap, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  · have := hg (LinearEquiv.toSpanNonzeroSingleton κ _ a ha 1)
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.toSpanNonzeroSingleton_one, LinearEquiv.toSpanNonzeroSingleton_one] at this
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact this.symm

variable [IsAlgClosed κ]

theorem exists_keeps (cup : Cup) (maps : St_maps) (space : All SpaceLevel) (d N : ℕ) (le : d ≤ N) : ∃ j : Space κ d ⟶ Space κ N, Keeps d j := by
  induction N, le using Nat.le_induction with
  | base => exact ⟨𝟙 _, Category.id_comp _, fun ℓ _ _ => pull_id (cup ℓ) _ _, fun Λ _ _ _ _ _ x y e => by rwa [EtaleCohomologyTheory.puL_id, EtaleCohomologyTheory.puL_id] at e⟩
  | succ N le ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨ι, hι⟩ := (maps κ).2.2.2 N
    exact ⟨j ≫ ι, hj.comp ⟨hι.1, fun ℓ _ h => (h.linear (isLinear hι)).trans (pull_id (cup ℓ) _ _),
      fun Λ _ l k _ hl => ((space Λ l k κ hl N).2.2.2.1 ι hι _ (by omega)).1⟩⟩

theorem exists_subspace (cup : Cup) (maps : St_maps) (degreeAt : St_degreeAt) (space : All SpaceLevel) (d N : ℕ) (le : d ≤ N)
    (V : (Space κ N).Opens) (hV : Nonempty V) : ∃ j : Space κ d ⟶ Space κ N, Keeps d j ∧ Nonempty (j ⁻¹ᵁ V) := by
  obtain ⟨j, hj⟩ := exists_keeps (κ := κ) cup maps space d N le
  obtain ⟨q, hq, hqV⟩ := (degreeAt κ N _ (𝟙 _)).1 V hV
  obtain ⟨p, -, hp⟩ := exists_of_coords (R := κ) (N := d) (B := .of κ) (a := fun _ => 1) (𝟙 _) (i := 0) isUnit_one
  obtain ⟨a, ha⟩ := exists_coords_field (p ≫ j)
  obtain ⟨b, hb⟩ := exists_coords_field q
  obtain ⟨i, hi⟩ := ha.unit
  obtain ⟨i', hi'⟩ := hb.unit
  obtain ⟨M, M', h1, h2, h3⟩ := exists_matrix (κ := κ) (a := a) (b := b) (fun e => hi.ne_zero (congrFun e i)) fun e => hi'.ne_zero (congrFun e i')
  obtain ⟨g, hg⟩ := Match.exists_linear maps M M' h1
  obtain ⟨g', hg'⟩ := Match.exists_linear maps M' M h2
  have base : g ≫ Space.π κ N = Space.π κ N := hg.1.trans (Category.id_comp _)
  refine ⟨j ≫ g, hj.comp ⟨base, fun ℓ _ h => (h.linear ⟨hg.1, M, fun L _ => hg.2 L⟩).trans (pull_id (cup ℓ) _ _), fun Λ _ _ _ _ _ x y e => ?_⟩, ?_⟩
  · have := congrArg (puL Λ g' _) e
    rwa [← EtaleCohomologyTheory.puL_comp, ← EtaleCohomologyTheory.puL_comp, Match.comp_eq_id h2 hg' hg, EtaleCohomologyTheory.puL_id, EtaleCohomologyTheory.puL_id] at this
  · have c := hg.2 κ (RingHom.id κ) (p ≫ j) a (by rw [Category.id_comp, Category.assoc, hj.base, hp]; exact (Spec.map_id _).symm)
      (by rw [Category.comp_id]; exact ha)
    have e : M.map (RingHom.id κ) *ᵥ a = b := h3
    rw [e] at c
    have e' : (p ≫ j) ≫ g = q := HasCoords.ext c hb (by rw [Category.assoc, base, Category.assoc, hj.base, hp, hq])
    refine ⟨⟨p (EtaleCohomologyTheory.Loc.pt κ), hqV ⟨EtaleCohomologyTheory.Loc.pt κ, ?_⟩⟩⟩
    rw [← e', Category.assoc, Scheme.Hom.comp_apply]

open _root_.MainClauses.ArithmeticGeometry.Chow.Prime in
theorem isWt (degreeAt : St_degreeAt) {Λ : Type} [CommRing Λ] {N : ℕ} {T : Scheme.{0}} [IrreducibleSpace T] {φ : T ⟶ Space κ N} [IsFinite φ] {P}
    {u : DerivedArrowOver φ 0 (done Λ T) P} (hu : u.IsPush) {τ} (hτ : HasWeight u τ 1) (V : (Space κ N).Opens) (hV : Nonempty V) (hV' : Nonempty (φ ⁻¹ᵁ V))
    (he : Etale (φ ∣_ V)) (p : Sp κ ⟶ Space κ N) (hp : Set.range p ⊆ V) : EtaleCohomologyTheory.IsWt u τ p fun _ => 1 := by
  obtain ⟨w, hw⟩ := exists_val (Ω := κ) hu V
  obtain ⟨τ', hτ'⟩ := exists_pull (φ ∣_ V ≫ V.ι) τ
  have : PreirreducibleSpace (φ ⁻¹ᵁ V).toScheme := (φ ⁻¹ᵁ V).ι.isOpenEmbedding.preirreducibleSpace
  obtain ⟨c, hc⟩ := (val (τ'.act w 0)).exists_eq_const
  have key (p : Sp κ ⟶ Space κ N) (hp : Set.range p ⊆ V) (m) (hm : EtaleCohomologyTheory.IsWt u τ p m) (z) (hz : z ≫ φ = p) : m z = (c : Λ) := by
    obtain ⟨z, rfl⟩ := EtaleCohomologyTheory.Loc.lift_pt (φ ⁻¹ᵁ V).ι z (by
      rw [Scheme.Opens.range_ι]
      exact hp ⟨EtaleCohomologyTheory.Loc.pt κ, by rw [← hz, Scheme.Hom.comp_apply]⟩)
    rw [Category.assoc, ← morphismRestrict_ι] at hz
    subst hz
    rw [← hw τ τ' hτ' z m hm, hc]
    rfl
  obtain ⟨V₁, ⟨x₁⟩, h₁⟩ := hτ
  obtain ⟨m, ⟨V₂, ⟨x₂⟩, -, -, h₂⟩, h0⟩ := (degreeAt κ N T φ).2.2 V hV he
  obtain ⟨x⟩ := hV
  have : IsIntegral (Space κ N) := DeRhamComparison.integral_proj κ N
  obtain ⟨y, hy⟩ := nonempty_preirreducible_inter V.2 (V₁ ⊓ V₂).2 ⟨x.1, x.2⟩ (nonempty_preirreducible_inter V₁.2 V₂.2 ⟨x₁.1, x₁.2⟩ ⟨x₂.1, x₂.2⟩)
  obtain ⟨q, hq, hqV⟩ := (degreeAt κ N T φ).1 (V ⊓ (V₁ ⊓ V₂)) ⟨⟨y, hy⟩⟩
  have pos := h0 hV'
  rw [← h₂ q hq fun x hx => (hqV hx).2.2] at pos
  obtain ⟨⟨z, hz⟩⟩ := (Nat.card_pos_iff.1 pos).1
  have e := key q (fun x hx => (hqV hx).1) _ (h₁ q hq fun x hx => (hqV hx).2.1) z hz
  obtain ⟨m', hm'⟩ := EtaleCohomologyTheory.exists_wt hu τ p
  exact isWt_congr hm' fun z hz => (key p hp m' hm' z hz).trans e.symm

omit [IsAlgClosed κ] in
theorem isProjective (maps : St_maps) {n N d : ℕ} {T T' : Scheme.{0}} (e : T ⟶ Space κ n) [IsClosedImmersion e] {φ : T ⟶ Space κ N}
    {j : Space κ d ⟶ Space κ N} {g : T' ⟶ T} {φ' : T' ⟶ Space κ d} [IsFinite φ'] (sq : IsPullback g φ' φ j)
    (h : (g ≫ e) ≫ Space.π κ n = φ' ≫ Space.π κ d) : IsProjective (φ' ≫ Space.π κ d) := by
  obtain ⟨k, hk, hc, -⟩ := (maps κ).2.1 T' n d (g ≫ e) φ' h ((d + 1) * n + d)
    ((finCongr (by ring)).trans (finProdFinEquiv (m := n + 1) (n := d + 1)).symm)
  refine ⟨_, k, hc ((IsClosedImmersion.iff_isFinite_and_mono _).2 ⟨?_, ⟨fun a b hab => ?_⟩⟩), hk.1.trans h⟩
  · have := Space.isProper κ n
    have : IsFinite (pullback.lift (g ≫ e) φ' h ≫ pullback.snd _ _) := by rwa [pullback.lift_snd]
    exact IsFinite.of_comp _ (pullback.snd _ _)
  · have h1 := hab =≫ pullback.fst _ _
    have h2 := hab =≫ pullback.snd _ _
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at h1 h2
    exact sq.hom_ext ((cancel_mono e).1 (by simpa only [Category.assoc] using h1)) h2

theorem cup_one {ℓ : ℕ} [Fact ℓ.Prime] (K : St_cup ℓ) {X : Scheme.{0}} {i j : ℕ} (h) (x : H ℓ X i) (y : H ℓ X j) (hj : j = 0)
    (hy : HEq y (one ℓ X)) : adicCupProduct i h x y = x := by
  subst hj
  obtain rfl := eq_of_heq hy
  rw [K.comm h (by omega), mul_zero, pow_zero, one_smul, K.one_cup]

theorem prod_succ {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{0}} (x : H ℓ X 2) (d : ℕ) :
    (prod (d + 1) fun _ => x) = adicCupProduct (2 * (d + 1)) (by omega) (prod d fun _ => x) x := prod.eq_2 d _

theorem cup_prod' {ℓ : ℕ} [Fact ℓ.Prime] (K : St_cup ℓ) {X : Scheme.{0}} (x : H ℓ X 2) (c d : ℕ) : ∀ (N : ℕ) (_ : c + d = N) (h),
    adicCupProduct (2 * N) h (prod c fun _ => x) (prod d fun _ => x) = prod N fun _ => x := by
  induction d with
  | zero =>
    intro N e h
    obtain rfl : c = N := e
    exact cup_one K h _ _ rfl (@heq_of_eq (H ℓ X 0) _ _ (prod.eq_1 fun _ => x))
  | succ d ih =>
    intro N e h
    obtain rfl : c + d + 1 = N := e
    rw [prod_succ, prod_succ, ← ih (c + d) rfl (by omega), K.assoc _ (by omega) _ h]

theorem cup_prod {ℓ : ℕ} [Fact ℓ.Prime] (K : St_cup ℓ) {X : Scheme.{0}} (x : H ℓ X 2) (c d : ℕ) (h) :
    adicCupProduct (2 * (c + d)) h (prod c fun _ => x) (prod d fun _ => x) = prod (c + d) fun _ => x := cup_prod' K x c d _ rfl h

end MainClauses.ArithmeticGeometry.Chow.Section
