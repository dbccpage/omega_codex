import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.CellFactorisation
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.DensityOutsideTube
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.PolynomialBounds

namespace SteinbergForms.Factor.Forms

open SteinbergRankThree.Half hiding slash canon gap spread decayingWeightFunction
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology MeasureTheory MulOpposite Function
open SteinbergRankThree (AdicField Bop Jet)
open scoped NNReal Pointwise MatrixGroups

noncomputable section

variable [Datum]

def Trials (R : ℕ) (r : ℝ≥0) (M : ℕ) (N : Set (Fin 2 × Fin 2 → SL(m + 1, ℚ_[ℓ]))) : Prop :=
  ∀ (σ : Scale) (w η : Fin 2 × Fin 2 → ℝ) (O : Set (Fin 2 × Fin 2 → SL(m + 1, ℚ_[ℓ]))), (∀ s, 0 < w s) → (∀ s, w s ≤ M * η s) → (∀ g, ∃ x ∈ O, x⁻¹ * g ∈ N) →
    ∀ y ∈ region Flat R, ∀ (x : Flat) (n : σ → ℕ) (D : ℝ), IsCount n → ∀ ε > 0, ∀ᶠ 𝕜 in atTop, ∃ (S : Finset O) (R' : ℕ) (c : ℝ), ∀ᶠ i : σ in σ.𝒰,
      ∀ e : Fin 2 × Fin 2 → Var (Hs m) →₀ ℕ, (∀ s, (e s).degree ≤ n i) → ∃ q : S → (∀ s, Jet (Hs m) (expo (η s) i)) → Flat → Cl,
        (∀ h d, q h d ∈ Sec 𝕜 .univ fun z => size c i * height z ^ expo ε i) ∧ ∀ f ∈ Sec 𝕜 (region _ R') (canonicalWeightNorm fun s => expo (w s) i),
          ∀ z : Flat, (∀ s, spread (y s) (z s) ≤ r) → ‖hasseDerivMulti e f x - ∑ h : S, movingJetCombination (fun s => expo (w s) i) _ h (q h) f z‖₊ ≤ size D i

theorem exists_ball_subset (r R) : ∃ R', ∀ y ∈ region SquareLeaf R, ball₂ r y ⊆ region SquareLeaf R' :=
  (pow_unbounded_of_one_lt (r * ℓ ^ R) one_lt_ell).imp fun _ l y a z b => mem_region_pi.2 fun k => mem_region_pi.2 fun j => mem_region_iff_height.2 <| by
    grw [height_le_spread (y k j), b k j, mem_region_iff_height.1 (mem_region_pi.1 (mem_region_pi.1 a k) j), l]

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝕜 : Coef} {L L' : Label K SquareLeaf (Fin 2 → Γ) (Fin 2 → LeafGroup)} {S : Set Site} {F : L'.Fun}
  {w η : Width} {α β : Cell 𝔾} {Φ Ψ : L.End} {U : Finset Gd}

variable (L S F w α β U Ψ) in
def Factors : Prop := ∃ Φ : U → L.End, (∀ u, Piece L S F w (α.about u.1) β (Φ u)) ∧ ∑ u, Φ u = Ψ

theorem Factors.zero : Factors L S F w α β 0 U := ⟨0, fun _ => .zero, by simp⟩

theorem Factors.add : Factors L S F w α β Φ U → Factors L S F w α β Ψ U → Factors L S F w α β (Φ + Ψ) U
  | ⟨_, a, b⟩, ⟨_, c, d⟩ => ⟨_, fun u => (a u).add (c u), by rw [Finset.sum_add_distrib, b, d]⟩

theorem Factors.sum {ι : Type*} {s : Finset ι} {Φ : ι → L.End} (h : ∀ a, Factors L S F w α β (Φ a) U) : Factors L S F w α β (∑ a ∈ s, Φ a) U :=
  Finset.sum_induction _ (Factors L S F w α β · U) (fun _ _ => add) .zero fun a _ => h a

open Classical in
theorem Piece.factors {u : Gd} (h : Piece L S F w (α.about u) β Φ) (i : u ∈ U) : Factors L S F w α β Φ U :=
  ⟨fun v => if v = ⟨u, i⟩ then Φ else 0, fun v => by dsimp only; split_ifs with e; exacts [e ▸ h, .zero], by simp⟩

def jetTest (J : Jets K SquareLeaf) (p : SquareLeaf) : Test SquareLeaf J := fun i v => .pi fun _ => .proj v ∘ₗ J.jetMap i p

theorem isTest_jet (J : Jets K SquareLeaf) (p) : IsTest (jetTest J p) :=
  (eventually_atTop.1 (Coef.eventually_has p)).imp fun _ has _ => ⟨SteinbergRankThree.Lam.level p, Fintype.card (Var SquareLeaf) * (SteinbergRankThree.Lam.level p + 1), fun 𝕜 l => .of_forall fun i v f h => by
    change (fun _ => J.jetMap i p f v) ∈ _
    rw [J.jetMap_eq h.1]
    exact ⟨isFn_const (h.1.coeff_mem (has 𝕜 l) _), fun _ _ => (nnnorm_le_pi_nnnorm (J.jet i p f) v).trans ((J.jet_le (B := 1) h (SteinbergRankThree.Lam.level_le.1 le_rfl)).trans_eq (one_mul _))⟩⟩

variable [Lower L.toJets]

theorem Factors.left (h : Factors L S F w α β Φ U) {T} (l : S ⊆ T) (d : Disjoint T L.allSites) {a : Bop K} (o : a.On T) : Factors L T F w α β (L.left a * Φ) U :=
  let ⟨_, h, e⟩ := h
  ⟨_, fun u => (h u).left l d o, by rw [← Finset.mul_sum, e]⟩

omit [Lower L.toJets] in
theorem Grows.isWeight {μ : σ → SquareLeaf → ℝ≥0} (h : Grows fun i (_ : Fin 2 → LeafGroup) => μ i) : IsWeight fun i (_ : Fin 2 → LeafGroup) => μ i :=
  let ⟨n, k⟩ := h.exists
  ⟨fun _ _ _ => ⟨∅, by simp⟩, fun R g => ⟨((R + 1) * n : ℕ), k.mono fun _ k z r => by
    grw [show μ _ z ≤ _ from k g z, mem_region_iff_height.1 r, size_natCast]; exact le_of_eq (by ring)⟩⟩

omit [Lower L.toJets] in
theorem Small.subset {Z Y Y' u} (h : Small L.toCuts S Z Y u Φ) (l : Y' ⊆ Y) : Small L.toCuts S Z Y' u Φ :=
  let ⟨μ, a, b, c, d⟩ := h.2
  ⟨h.1, μ, a, b, c, d.mono fun _ d g m z r => d g m z (l r)⟩

theorem small_peak (S w R) : ∀ᶠ B in atTop, Small L.toCuts S .univ (region SquareLeaf R) B (L.mul (peak₂ w)) ∧ Small L.toCuts S .univ (region SquareLeaf R) B (L.mul (peak₂ w)⁻¹) := by
  have key {f : Hs m → Cl} (h : IsFn ⊥ f) {θ : σ → SquareLeaf → Cl} (k : IsMult θ) (e : ∀ i z, θ i z = ∏ s : Fin 2 × Fin 2, f (uncurry z s) ^ ((m + 4) * expo (w s.2) i)) :
      ∀ᶠ B in atTop, Small L.toCuts S .univ (region SquareLeaf R) B (L.mul θ) := by
    obtain ⟨c, b⟩ := Koszul.Moderate.nnnorm h
    have gr : Grows fun i (_ : Fin 2 → LeafGroup) z => ‖θ i z‖₊ := .of_le (((isCount_sum fun s : Fin 2 × Fin 2 => w s.2).const_mul (m + 4)).const_mul c) <| .of_forall fun i _ z => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, e, nnnorm_prod, ← height_uncurry]
      exact Finset.prod_le_prod fun s _ => by grw [nnnorm_pow, pow_mul _ c, show ‖f _‖₊ ≤ _ from b (uncurry z s), height_apply_le (uncurry z) s]
    obtain ⟨B, s⟩ := Small.exists_small_of_bounded (L := L.toCuts) (S := S) (Z := .univ) (R := R) (.fn k) gr.isWeight gr (fun _ _ w l => l.mul w k) le_rfl
    exact (eventually_ge_atTop B).mono fun _ l => s.mono l
  exact (key isFn_spike (isMult_peak₂ w).1 fun _ _ => rfl).and (key isInv_spike.isFn (isMult_peak₂ w).2 (by simp [peak₂, movingJetFactor]))

theorem small_value {ψ : Test SquareLeaf L'.toJets} {ρ μ R Y u} (A : Away L S F) (h : IsTest ψ) (k : Under 𝕜 L.toJets F ρ) (g : Grows fun i (_ : Fin 2 → LeafGroup) => (μ : σ → _) i)
    (b : Takes 𝕜 ψ ρ μ) (l : ∀ᶠ i in σ.𝒰, ∀ v, ∀ f ∈ Sec 𝕜 (region SquareLeaf R) (ρ i), ∀ z ∈ Y, ‖ψ i v f z‖₊ ≤ size u i) : Small L.toCuts S .univ Y u (value A.d ψ F) := by
  classical
  have g' : Grows fun i (_ : Fin 2 → LeafGroup) z => if z ∈ Y then size u i ⊓ μ i z else μ i z := g.mono (.of_forall fun _ _ _ => by split <;> simp)
  refine ⟨word_value A h k, _, g'.isWeight, g', bounded_value_of_takes A h k fun R₀ => let ⟨R', b⟩ := b R₀; ⟨R ⊔ R', ?_⟩, .of_forall fun _ _ _ _ r => by simp [r]⟩
  filter_upwards [b, l] with i b l v f o
  have ⟨x, y⟩ := b v f (sec_anti o le_sup_right)
  exact ⟨x, fun z r => by dsimp only; split; exacts [le_inf (l v f (sec_anti o le_sup_left) z ‹_›) (y z r), y z r]⟩

theorem Factors.small (h : Factors L S F w α β Φ U) (R) : ∀ᶠ B in atTop, Small L.toCuts S .univ (region SquareLeaf R) B Φ := by
  obtain ⟨Φ, h, rfl⟩ := h
  refine (eventually_all.2 fun u => ?_).mono fun B k => .sum fun u _ => k u
  obtain ⟨c, b⟩ := (h u).bnd
  obtain ⟨B, k⟩ := Small.exists_small_of_bounded (Z := .univ) (R := R) (h u).word ((IsMetric.size c).1.mul (isWeight_weight w)) ((grows_size c).mul (grows_weight w)) b le_rfl
  exact (eventually_ge_atTop B).mono fun _ l => k.mono l

section
variable {T : Type} [Fintype T] {γ : T → Fin 2 → Γ} {q : ∀ i, L'.Idx i → T → (∀ s : Fin 2 × Fin 2, Jet (Hs m) (expo (η s.2) i)) → Flat → Cl} {p : SquareLeaf}

variable (w η γ q p) in
def errors (h : Option T) : Test SquareLeaf L'.toJets := h.elim (twist (fun _ _ => -1) id (jetTest _ p)) fun h => test w η (γ h) fun i v => q i v h

omit [Fintype T] in
theorem isTest_errors (mults : ∀ h, IsBoundedFunctionFamily fun i v => q i v h) : ∀ h, IsTest (errors w η γ q p h)
  | none => (isTest_jet _ p).twist (.const _) isFn_id
  | some h => isTest_test (mults h) _ _

theorem small_error (A : Away L S F) (k : Under 𝕜 L.toJets F (weight w)) (le : η ≤ w) (large : (isTest_jet L'.toJets p).scaled.choose ≤ 𝕜)
    (mults : ∀ h, IsBoundedFunctionFamily fun i v => q i v h) {c ε R' D} {Y : Set SquareLeaf} (hq : ∀ᶠ i in σ.𝒰, ∀ v, (∀ h d, q i v h d ∈ Sec 𝕜 .univ fun z => size c i * height z ^ expo ε i) ∧
      ∀ f ∈ Sec 𝕜 (region SquareLeaf R') (weight w i), ∀ z ∈ Y,
        ‖L'.jet i p f v - ∑ h, movingJetCombination (fun s => expo (w s.2) i) _ (sls (γ h)⁻¹) (q i v h) (f ∘ curry) (uncurry z)‖₊ ≤ size D i) :
    Small L.toCuts S .univ Y D (value A.d (∑ h, errors w η γ q p h) F) := by
  obtain ⟨R₂, t, jet⟩ := (isTest_jet L'.toJets p).scaled.choose_spec (SteinbergRankThree.Lam.level p)
  obtain ⟨t', top⟩ := k.le R₂
  have e (i v f) : (∑ h, errors w η γ q p h) i v f =
      ∑ h, movingJetCombination (fun s => expo (w s.2) i) _ (sls (γ h)⁻¹) (q i v h) (f ∘ curry) ∘ uncurry - jetTest L'.toJets p i v f := by
    ext; simp [errors, twist_apply, test, neg_add_eq_sub, LinearMap.funLeft]
  have slow : Grows fun (i : σ) (_ : Fin 2 → LeafGroup) (z : SquareLeaf) => height z ^ expo ε i :=
    .of_le (.expo ε) (.of_forall fun _ _ _ => pow_le_pow_left' (le_mul_of_one_le_left' one_lt_ell.le) _)
  refine small_value A (.sum (isTest_errors mults)) k (R := R')
    (μ := fun i z => size (t + t') i ⊔ size c i * height z ^ expo ε i * (size 1 i * rates (fun s => expo (w s.2) i) (uncurry z)))
    (((grows_size (t + t')).sup (((grows_size c).mul slow).mul ((grows_size 1).mul (grows_rates w)))).mono (.of_forall fun _ _ _ => by simp only [Pi.sup_apply, Pi.mul_apply, le_refl]))
    (fun R => ?_) (hq.mono fun i a v f o z b => ?_)
  · obtain ⟨R₃, l, b⟩ := ((eventually_ge_atTop R₂).and (eventually_all.2 fun h =>
      trial_le (σ := σ) (w := fun s : Fin 2 × Fin 2 => w s.2) (η := fun s => η s.2) (fun s => le s.2) (sls (γ h)⁻¹) 𝕜 R)).exists
    refine ⟨R₃, ?_⟩
    filter_upwards [jet 𝕜 large, top, hq, eventually_all.2 b] with i jet top a b v f o
    have j := jet v t' f (Sec_mono (region_mono l) top o)
    rw [e]
    refine sub_mem (sum_mem fun h _ => ?_) ⟨j.1, fun z _ => le_sup_of_le_left (by simpa [jetTest] using j.2 p (SteinbergRankThree.Lam.level_le.1 le_rfl))⟩
    have x := sec_uncurry (b h (q i v h) _ ((a v).1 h) (f ∘ curry) (Sec_mono le_rfl (fun z _ => by simp [weight]) (sec_curry o)))
    exact Sec_mono le_rfl (fun z _ => by simp [height_uncurry]) x
  rw [e, ← nnnorm_neg]
  simpa [jetTest, L'.jetMap_eq o.1] using (a v).2 f o z b

end

variable {R M r N} (trials : Trials R r M N) (A : Away L S F) (sub : L'.sites ⊆ S) (bd : L'.Le F fun i _ => weight w i) (pos : η.Pos) (le : η ≤ w)
  (thick : ∀ j, w j ≤ M * η j) {V : Set Gd} (o : IsOpen V) (margin : ∀ u ∈ U, ∀ v ∈ V, ∀ p ∈ β, ((v * u : Gd) * p.1, fun j => p.2 j + 2 * η j) ∈ α.about u)
  {g} (good : Good V N U g) {y} (ry : y ∈ region SquareLeaf R)
include trials A sub bd pos le thick o margin good ry

theorem exists_near_local (p D g') : ∃ X ∈ 𝓝 g', ∀ Z' ⊆ X, MeasurableSet Z' → ∃ Z ∈ 𝓝 g, ∃ Ψ, Factors L S F (wide w) α β Ψ U ∧
    Small L.toCuts S Z (ball₂ r y) D (Ψ - L.mul (peak₂ w) * L.left (L'.only Z' F p)) := by
  obtain ⟨R₁, ball⟩ := exists_ball_subset r R
  replace ball := ball y ry
  obtain ⟨B, peak⟩ := (small_peak (L := L) S w R₁).exists
  have pw (j) := (pos j).trans_le (le j)
  obtain ⟨ε, pε, thin⟩ := (eventually_all.2 fun j => eventually_le_nhds (pw j)).exists_gt
  have := trials σ (w ·.2) (η ·.2) ((sls ·⁻¹) '' {γ | ∃ u ∈ U, ∀ k, (LeafGroup.toTranslationGroup (γ k • g' k))⁻¹ * LeafGroup.toTranslationGroup (g k) * u⁻¹ ∈ V}) (pw ·.2) (thick ·.2)
    (fun h => let ⟨γ, a, b⟩ := good g' h; ⟨_, ⟨γ, a, rfl⟩, by convert b using 2; ext1; simp [sls]⟩) _ (uncurry_mem ry) (uncurry p) (m * σ.N ·) (D - B)
    ⟨m, by simp⟩ ε pε
  obtain ⟨𝕜, ⟨T, R', c, this⟩, field, large⟩ := (this.and (bd.eventually.and (eventually_ge_atTop (isTest_jet L'.toJets p).scaled.choose))).exists
  obtain ⟨q, hq⟩ := skolem.1 (this.mono fun i h => Classical.skolem.1 fun v : L'.Idx i => h (fun s => ((L'.deg i v).split s.1).split s.2) fun s =>
    (Finsupp.degree_eq_sum _).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun x _ => (L'.deg_lt i v ⟨s.1, s.2, x⟩).le).trans (by simp)))
  choose γ hγ eq using fun h : T => h.1.2
  choose u mem inV using hγ
  obtain ⟨X, near, Z₀, near₀, reach⟩ := mem_nhds_prod_iff.1 (eventually_all.2 fun h => eventually_all.2 fun k => (o.preimage
    (f := fun x : (Fin 2 → LeafGroup) × (Fin 2 → LeafGroup) => (LeafGroup.toTranslationGroup (γ h k • x.1 k))⁻¹ * LeafGroup.toTranslationGroup (x.2 k) * (u h)⁻¹) (by fun_prop)).eventually_mem (x := (g', g)) (inV h k))
  refine ⟨X, near, fun Z' inside mZ' => ?_⟩
  have mults (h : T) : IsBoundedFunctionFamily fun i v => q i v h := ⟨𝕜, fun R => (growth_le (σ := σ) (P := Flat) c ε R).imp fun _ l =>
    (l.and hq).mono fun _ a v d => Sec_mono (Set.subset_univ _) a.1 ((a.2 v).1 h d)⟩
  choose Z nhd Φ piece small using fun h : T => exists_piece (α := α.about (u h)) (β := β) (γ := γ h) A sub bd pos le pε thin (hq.mono fun _ a v => (a v).1 h) (mults h) mZ'
    (mem_of_superset near₀ fun x a x' b k p i => by simpa only [inv_mul_cancel_right] using! margin _ (mem h) _ (reach (Set.mk_mem_prod (inside b) a) h k) p i) R₁ D
  refine ⟨⋂ h, Z h, iInter_mem.2 nhd, ∑ h, Φ h, .sum fun h => (piece h).factors (mem h), ?_⟩
  have A' := A.only sub Z'
  have k : Under 𝕜 L.toJets (L'.only Z' F) (weight w) := ⟨fun p => (A'.sites p).mono (A.far.mono_right le_sup_right).subset_compl_right,
    fun R => (isWeight_weight w).le R 1, fun R => L'.coe_only Z' F ▸ field R Z' _ mZ' (by simp)⟩
  let ψ := errors w η γ q p
  have tests : ∀ h, IsTest (ψ h) := isTest_errors mults
  have error : Small L.toCuts S .univ (ball₂ r y) (D - B) (value A.d (∑ h, ψ h) (L'.only Z' F)) := by
    refine small_error A' k le large mults (R' := R') (hq.mono fun i a v => ⟨(a v).1, fun f o z b => ?_⟩)
    have := (a v).2 (f ∘ curry) (Sec_mono le_rfl (fun z _ => by simp [weight]) (sec_curry o)) (uncurry z) fun s => b s.1 s.2
    rw [hasseDerivMulti_curry o.1, hasse_eq o.1] at this
    simpa only [eq, Jets.jet] using this
  convert (Small.sum (F := .univ) fun h _ => ((small h).subset ball).mono le_rfl (Set.iInter_subset Z h)).add
    (((peak.1.subset ball).mul error).mono (u := D) (by simp) (Set.subset_univ _)) using 1
  have neg : L.mul (fun _ _ => -1) = -1 := by
    have := L.mul_sub' (f := fun _ => 0) (g := fun _ => 1) (.const 0) (.const 1)
    rwa [L.mul_zero', L.mul_one', zero_sub, zero_sub] at this
  rw [value_sum _ k tests (.sum tests), Fintype.sum_option]
  simp only [ψ, errors, Option.elim]
  rw [← mul_value A' (isTest_jet ..) k (.const _), value_jet _ (isTest_jet ..) k fun _ _ _ => rfl, neg]
  simp only [mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; noncomm_ring

theorem exists_near (p D) : ∃ Z ∈ 𝓝 g, ∃ Ψ, Factors L S F (wide w) α β Ψ U ∧ Small L.toCuts S Z (ball₂ r y) D (Ψ - L.mul (peak₂ w) * L.left (F p)) := by
  choose X near h using exists_near_local trials A sub bd pos le thick o margin good ry p D
  obtain ⟨s, -, cover⟩ := L'.bounded.elim_nhds_subcover (interior <| X ·) fun x _ => interior_mem_nhds.2 (near x)
  have meas (s : Finset _) := s.measurableSet_biUnion fun x _ => measurableSet_interior (s := X x)
  rw [show F p = L'.only (⋃ x ∈ s, interior (X x)) F p by rw [L'.only_congr (meas s) .univ fun x m => iff_true_intro (cover (subset_closure m)), bd.1]]
  clear cover
  classical
  induction s using Finset.induction with
  | empty => exact ⟨_, univ_mem, 0, .zero, by simpa using Small.zero⟩
  | insert x s _ ih =>
    obtain ⟨⟨Z, a, Ψ, b, c⟩, Z', a', Ψ', b', c'⟩ := And.intro ih (h x _ (Set.sdiff_subset.trans interior_subset) (measurableSet_interior.diff (meas s)))
    refine ⟨_, inter_mem a a', _, b'.add b, ?_⟩
    have off (Z) : L.Off (L'.only Z F p) := .of_on ((A.only sub Z).sites p) (A.far.mono_right le_sup_right)
    rw [Finset.set_biUnion_insert, ← Set.sdiff_union_self, L'.only_union (measurableSet_interior.diff (meas s)) (meas s) Set.disjoint_sdiff_left, LinearMap.add_apply,
      Jets.coe_add, Pi.add_apply, (off _).left_add (off _), mul_add, add_sub_add_comm]
    exact (c'.mono le_rfl Set.inter_subset_right).add (c.mono le_rfl Set.inter_subset_left)

end

end SteinbergForms.Factor.Forms
