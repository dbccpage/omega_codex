import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.MovingJets
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.PoincareSeries
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.Defs
import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.ThickEdgeKernels

namespace SteinbergForms.Factor.Forms

open SteinbergRankThree.Half hiding slash canon gap spread decayingWeightFunction
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology MeasureTheory MulOpposite Function
open SteinbergRankThree (AdicField Bop Jet)
open scoped NNReal Pointwise MatrixGroups

noncomputable section

section

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H Γ : Type} [Leaf P] [Pencils P] {J' : Jets K P}
  {ψ : Test P J'} {θ θ' : P → ℝ≥0} {t t' : ℝ}

def Vanishes (ψ : Test P J') (θ' θ : P → ℝ≥0) (t' t : ℝ) : Prop := ∀ᶠ 𝕜 in atTop, ∀ R, ∃ R', ∀ u, ∃ u', ∀ᶠ i : σ in σ.𝒰, ∀ v,
  ∀ f ∈ Sec 𝕜 (region P R') fun z => size u i * θ' z ^ expo t' i, ψ i v f ∈ Sec 𝕜 (region P R) fun z => size u' i * θ z ^ expo t i

omit [Pencils P] in
theorem Vanishes.twist (h : Vanishes ψ θ' θ t' t) {f φ} (k : IsMult f) (a : IsFn ⊥ φ) : Vanishes (twist f φ ψ) θ' (θ ∘ φ) t' t := by
  filter_upwards [h, k.eventually_isFn] with 𝕜 h fn R
  obtain ⟨R₁, maps⟩ := a.exists_mapsTo R
  obtain ⟨⟨R', h⟩, s, k⟩ := And.intro (h R₁) (k.le R)
  refine ⟨R', fun u => let ⟨u', h⟩ := h u; ⟨s + u', ?_⟩⟩
  filter_upwards [h, k, fn] with i h k fn v x m
  refine ⟨fn.mul ((h v x m).1.comp (a.mono bot_le)), fun z r => ?_⟩
  simpa [twist_apply, size_add, mul_assoc] using mul_le_mul' (k z r) ((h v x m).2 _ (maps r))

variable [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] {L L' : Label K P Γ H} [Lower L.toJets]
  {S : Set Site} {F : L'.Fun}

omit [Pencils P] [Lower L.toJets] [IsLamination P Γ H] in
theorem Away.under (A : Away L S F) {ρ : σ → P → ℝ≥0} (w : IsWeight fun i (_ : H) => ρ i) (l : L'.Le F fun i _ => ρ i) : ∀ᶠ 𝕜 in atTop, Under 𝕜 L.toJets F ρ :=
  l.eventually.mono fun _ h => ⟨fun p => (A.sites p).mono (A.far.mono_right le_sup_right).subset_compl_right, fun R => w.le R L.nonempty.some, fun R => by
    simpa only [← L'.coe_only, l.1] using h R .univ ρ .univ (by simp)⟩

theorem Vanishes.value {ψ : Test P L'.toJets} (v : Vanishes ψ θ' θ t' t) (h : IsTest ψ) (A : Away L S F) (one : ∀ z, θ' z ≤ 1) (m : F ∈ L'.vanishTo θ' t') :
    (∃ 𝕜 ρ, Under 𝕜 L.toJets F ρ) ∧ ∀ s, L.only .univ s = s → value A.d ψ F s ∈ L.vanishTo θ t := by
  lamination_instances P Γ H
  obtain ⟨τ, w, l⟩ := m
  choose b le using fun R => (w.eventually_le R L'.bounded).exists
  have top (R) := (eventually_all_finset (.Iic R)).2 fun R _ => le R
  have w' := (isMetric_stair (σ := σ) (H := H) b).1.mul (isWeight_of_le_one fun i z => pow_le_one' (one z) (expo t' i))
  obtain ⟨𝕜, v, k⟩ := (v.and (A.under (ρ := fun i z => size (b (SteinbergRankThree.Lam.level z)) i * θ' z ^ expo t' i) w' (l.mono fun R => (top R).mono fun i l g m z r =>
    mul_le_mul_left (l _ (Finset.mem_Iic.2 (SteinbergRankThree.Lam.level_le.2 r)) g (subset_closure m) z (SteinbergRankThree.Lam.level_le.1 le_rfl)) _))).exists
  refine ⟨⟨_, _, k⟩, fun s e => ?_⟩
  choose R' u' v using v
  choose u bd using fun R => (isMetric_stair (σ := σ) (P := P) b).le R L.nonempty.some
  obtain ⟨c, l⟩ := Cuts.exists_le e
  refine ⟨_, ((isMetric_stair fun R => u' R (u (R' R))).mul (isMetric_stair c)).1, (bounded_value_of_takes A h k
    (μ := fun i z => size (u' (SteinbergRankThree.Lam.level z) (u (R' (SteinbergRankThree.Lam.level z)))) i * θ z ^ expo t i) (fun R => ⟨(Finset.Iic R).sup R', ?_⟩) (isMetric_stair c).1 l).trans
      fun _ _ _ => (mul_right_comm ..).le⟩
  filter_upwards [(eventually_all_finset (.Iic R)).2 fun R _ => (v R (u (R' R))).and (bd (R' R))] with i a x f m
  have this {n} (l : n ≤ R) := (a n (by simpa)).1 x f (Sec_mono (region_mono (Finset.le_sup (by simpa))) (fun z r => mul_le_mul_left ((a n (by simpa)).2 z r) _) m)
  exact ⟨(this le_rfl).1, fun z r => (this (SteinbergRankThree.Lam.level_le.2 r)).2 z (SteinbergRankThree.Lam.level_le.1 le_rfl)⟩

omit [Pencils P] in
theorem commute_act_left {a : Bop K} (o : a.On S) (d : Disjoint S L.allSites) (j γ) : Commute (L.act j γ) (L.left a) :=
  ((Word.fn (S := ∅) (Cocycle.isMult j γ)).commute (.left o) (by simp) (by simp) d).mul_left (commute_push_left (o.mono d.subset_compl_right) γ)

end

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝕜 : Coef} {R : ℕ}

abbrev SquareLeaf := Fin 2 → Hs₂
abbrev Flat := Fin 2 × Fin 2 → Hs m

theorem isFn_curry : IsFn 𝕜 (curry : Flat → SquareLeaf) := isFn_pi fun k => isFn_pi fun j => isFn_apply (k, j)
theorem isFn_uncurry : IsFn 𝕜 (uncurry : SquareLeaf → Flat) := isFn_pi fun s => (isFn_apply s.2).comp (isFn_apply (A := fun _ => Hs₂) s.1)

theorem sec_curry {f ρ} (h : f ∈ Sec 𝕜 (region SquareLeaf R) ρ) : f ∘ curry ∈ Sec 𝕜 (region Flat R) (ρ ∘ curry) :=
  ⟨h.1.comp isFn_curry, fun z r => h.2 _ (mem_region_pi.2 fun _ => mem_region_pi.2 fun _ => mem_region_pi.1 r _)⟩

theorem uncurry_mem {z} (r : z ∈ region SquareLeaf R) : uncurry z ∈ region Flat R := mem_region_pi.2 fun s => mem_region_pi.1 (mem_region_pi.1 r s.1) s.2

theorem sec_uncurry {f ρ} (h : f ∈ Sec 𝕜 (region Flat R) ρ) : f ∘ uncurry ∈ Sec 𝕜 (region SquareLeaf R) (ρ ∘ uncurry) :=
  ⟨h.1.comp isFn_uncurry, fun _ r => h.2 _ (uncurry_mem r)⟩

theorem height_uncurry (z : SquareLeaf) : height (uncurry z) = height z := eq_of_forall_ge_iff fun c => by
  have this {ι Q : Type} [Fintype ι] [Nonempty ι] [Leaf Q] (z : ι → Q) : height z ≤ c ↔ ∀ a, height (z a) ≤ c :=
    ⟨fun h a => (height_apply_le z a).trans h, fun h => height_le.2 ⟨(one_le_height _).trans (h (Classical.arbitrary _)), fun g m => by
      obtain ⟨a, f, k, rfl⟩ := mem_generators_pi.1 m; exact (le_height k _).trans (h a)⟩⟩
  simp only [this, Prod.forall, uncurry]

theorem hasseDerivMulti_curry {f : SquareLeaf → Cl} (h : IsFn 𝕜 f) (d : Var SquareLeaf →₀ ℕ) (z) :
    hasseDerivMulti (fun s : Fin 2 × Fin 2 => (d.split s.1).split s.2) (f ∘ curry) (uncurry z) = hasse d f z := by
  refine outer_induction (p := fun f => hasseDerivMulti (fun s : Fin 2 × Fin 2 => (d.split s.1).split s.2) (f ∘ curry) (uncurry z) = hasse d f z) h
    (fun c _ f h => ?_) fun f g _ _ a b => by
    rw [map_add, Pi.add_apply, ← a, ← b]; exact congrFun (map_add (hasseDerivMulti _) (f ∘ curry) (g ∘ curry)) _
  · rw [show (c • outer f) ∘ curry = c • (outer f ∘ curry) from rfl, map_smul, map_smul, hasse_eq (isFn_outer h)]
    refine congrArg (c * ·) (.trans ?_ (coeff_taylor_outer h z (d' := d.split) fun _ _ => rfl).symm)
    simp only [← congrFun (hasse_eq (h _) _), comp_def, outer, Fin.prod_univ_two]
    have a := h 0; have b := h 1
    generalize f 0 = x, f 1 = y at a b
    let Q (x y : Hs₂ → Cl) := hasseDerivMulti (fun s : Fin 2 × Fin 2 => (d.split s.1).split s.2) (fun v => x (curry v 0) * y (curry v 1)) (uncurry z) =
      hasse (d.split 0) x (z 0) * hasse (d.split 1) y (z 1)
    refine outer_induction (p := (Q · y)) a (fun c _ x a => ?_) fun f g _ _ a b => by
      dsimp only [Q] at a b ⊢; simp only [map_add, Pi.add_apply, add_mul, ← a, ← b]; exact congrFun (map_add (hasseDerivMulti _) _ _) _
    refine outer_induction (p := Q _) b (fun e _ y b => ?_) fun f g _ _ a b => by
      dsimp only [Q] at a b ⊢; simp only [map_add, Pi.add_apply, mul_add, ← a, ← b]; exact congrFun (map_add (hasseDerivMulti _) _ _) _
    dsimp only [Q]
    rw [show (fun z : Flat => (c • outer x) (curry z 0) * (e • outer y) (curry z 1)) = (c * e) • outer (uncurry ![x, y]) by
      ext; simp [outer, Fintype.prod_prod_type]; ring]
    simp only [map_smul, Pi.smul_apply, hasseDerivMulti_outer (𝕜 := ⊥) (x := uncurry ![x, y]) (by simp [a, b]), Fintype.prod_prod_type, hasse_eq (isFn_outer a),
      hasse_eq (isFn_outer b), coeff_taylor_outer a _ (d := d.split 0) (d' := (d.split 0).split) fun _ _ => rfl,
      coeff_taylor_outer b _ (d := d.split 1) (d' := (d.split 1).split) fun _ _ => rfl]
    simp [hasse_eq (a _), hasse_eq (b _)]; ring

def weight (w : Width) (i : σ) (z : SquareLeaf) : ℝ≥0 := canonicalWeightNorm (fun s : Fin 2 × Fin 2 => expo (w s.2) i) (uncurry z)

theorem metric₂_eq (w : Width) : (metric₂ (σ := σ) fun _ => w) = fun i _ => weight w i := by
  ext1; ext1; ext1; simp only [metric₂, piWeight, metric, weight, canonicalWeightNorm, Fintype.prod_prod_type, uncurry]

theorem isWeight_weight (w) : IsWeight fun (i : σ) (_ : Fin 2 → LeafGroup) => weight w i := metric₂_eq (σ := σ) w ▸ .pi fun _ => (isMetric_metric w).1

theorem keeps_weight (w) : (canonical₂ fun _ => w).Keeps fun (i : σ) (_ : Fin 2 → LeafGroup) => weight w i := metric₂_eq (σ := σ) w ▸ .pi fun _ => keeps_metric w

theorem grows_rates (w : Width) : Grows fun (i : σ) (_ : Fin 2 → LeafGroup) (z : SquareLeaf) => rates (fun s : Fin 2 × Fin 2 => expo (w s.2) i) (uncurry z) :=
  .of_le ((isCount_sum fun s : Fin 2 × Fin 2 => w s.2).const_mul (m + 2)) <| .of_forall fun i _ z => by
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, rates, ← height_uncurry]; gcongr; exact height_apply_le (uncurry z) _

theorem grows_weight (w) : Grows fun (i : σ) (_ : Fin 2 → LeafGroup) => weight w i := (grows_rates w).mono <| .of_forall fun i _ z => by
  rw [weight, canonicalWeightNorm, rates]
  refine Finset.prod_le_prod fun s _ => ?_
  rw [pow_mul]; exact pow_le_pow_left' ((Lam.canon_le _).trans (pow_le_pow (le_mul_of_one_le_left' one_lt_ell.le) (one_le_mul one_lt_ell.le (by simp)) (by simp))) _

def sls (γ : Fin 2 → Γ) (s : Fin 2 × Fin 2) : SL(m + 1, ℚ_[ℓ]) := Γ.toSL (γ s.1) s.2

def test {J : Jets K SquareLeaf} (w η : Width) (γ : Fin 2 → Γ) (q : ∀ i, J.Idx i → (∀ s : Fin 2 × Fin 2, Jet (Hs m) (expo (η s.2) i)) → Flat → Cl) : Test SquareLeaf J :=
  fun i v => .funLeft Cl Cl uncurry ∘ₗ movingJetCombination (fun s => expo (w s.2) i) _ (sls γ⁻¹) (q i v) ∘ₗ .funLeft Cl Cl curry

def peak₂ (w : Width) (i : σ) (z : SquareLeaf) : Cl := movingJetFactor (fun s : Fin 2 × Fin 2 => expo (w s.2) i) (uncurry z)

theorem isMult_peak₂ (w) : IsMult (peak₂ (σ := σ) w) ∧ IsMult (peak₂ (σ := σ) w)⁻¹ := by
  have f (s : Fin 2 × Fin 2) : IsFn ⊥ fun z : SquareLeaf => uncurry z s := (isFn_apply s).comp isFn_uncurry
  unfold peak₂ movingJetFactor
  refine ⟨.prod fun s _ => (Lam.isFn_spike.comp (f s)).isMult_pow (.const_mul (.expo _) _), ?_⟩
  simpa only [inv_pow, Finset.prod_inv_distrib] using! IsMult.prod (s := .univ) fun s _ =>
    (Lam.isInv_spike.isFn.comp (f s)).isMult_pow (.const_mul (.expo (σ := σ) (w s.2)) (m + 4))

def wide (w : Width) : Width := ((peakDeg m * (m + 4) : ℕ) : ℝ) • w

variable {L L' : Label K SquareLeaf (Fin 2 → Γ) (Fin 2 → LeafGroup)} {S : Set Site} {F : L'.Fun} {w η : Width} {α β : Cell 𝔾} {Φ Ψ : L.End}

theorem isTest_test {J : Jets K SquareLeaf} {q} (h : IsBoundedFunctionFamily q) (w γ) : IsTest (test (J := J) w η γ q) :=
  (h.movingJetCombination_mem_sec (η := fun s => η s.2) (w ·.2) (sls γ⁻¹)).imp fun _ h R => (h R).imp fun _ => .imp fun _ h 𝕜 l => (h 𝕜 l).mono fun _ h v _ k =>
    sec_uncurry (h v _ (sec_curry k))

variable (L S F w α β Φ) in
structure Piece : Prop where
  word : Word L.toCuts S Φ
  bnd : ∃ c, IsBoundedOperator L.toCuts (fun i _ z => size c i * weight w i z) Φ
  acts : Acts L (canonical₂ fun _ => w) Φ
  kills {k : Fin 2} {z : Hs₂} {a : Bop K} : a.On L.allSitesᶜ → op a • F ∈ fibreKer L'.toCuts k z α → ∀ s, L.only .univ s = s →
    Φ (L.left a s) ∈ fibreKer L.toCuts k z β

theorem Piece.zero : Piece L S F w α β 0 := ⟨.zero, ⟨0, fun _ _ _ _ => .zero⟩, by simp [Acts], by simp⟩

theorem Piece.add : Piece L S F w α β Φ → Piece L S F w α β Ψ → Piece L S F w α β (Φ + Ψ)
  | ⟨a, ⟨t, b⟩, c, d⟩, ⟨a', ⟨t', b'⟩, c', d'⟩ => ⟨a.add a', ⟨t ⊔ t', (b.mono (.of_forall fun _ _ _ => by gcongr; simp)).add
    (b'.mono (.of_forall fun _ _ _ => by gcongr; simp))⟩, fun j γ s => by simp [c j γ s, c' j γ s], fun o m s e => add_mem (d o m s e) (d' o m s e)⟩

variable [Lower L.toJets]

theorem Piece.left (h : Piece L S F w α β Φ) {T} (l : S ⊆ T) (d : Disjoint T L.allSites) {a : Bop K} (o : a.On T) : Piece L T F w α β (L.left a * Φ) := by
  obtain ⟨⟨t, n⟩, c, b⟩ := And.intro (Jets.exists_norm_le_rpow a) h.bnd
  refine ⟨(Word.left o).mul (h.word.mono l), ⟨t + c, ((bounded_left_of_norm_le o d n).mul b ((IsMetric.size c).1.mul (isWeight_weight w))).mono (by simp [size_add, mul_assoc])⟩,
    fun j γ s => congr($(commute_act_left o d _ γ) (Φ s)).trans (congrArg _ (h.acts j γ s)), fun {k z _} x y s e => Edge.mem_ker.2 fun δ t Z m i => ?_⟩
  have := Edge.mem_ker.1 (h.kills x y s e) δ t Z m i
  have box := Diag.isBox (e := ⟨.inr (1, z), k⟩) (by simp) δ
  have off : L.Off a := .of_on o (d.mono_right le_sup_right)
  rw [box.only_mem_iff m] at this ⊢
  exact congr($(((Word.left o).commute (.only (S := ∅) m) (by simp) d (by simp)).mul_right (off.commute_app (box.isOper t 0))) _).symm.trans
    ((congrArg (L.left a) this).trans (map_zero _))

omit [Lower L.toJets] in
theorem Away.only (A : Away L S F) (l : L'.sites ⊆ S) (Z) : Away L S (L'.only Z F) :=
  ⟨fun p => L'.only_apply Z F p ▸ ((L'.on_cut Z).mono l).mul (A.sites p), A.chart, A.far⟩

theorem value_mem_box (A : Away L S F) {ρ} (u : Under 𝕜 L.toJets F ρ) {ψ : Test SquareLeaf L'.toJets} (h : IsTest ψ) {k} {y y' : Hs₂} {t t' : Width}
    (v : ∀ j, Vanishes ψ (fun z => gap (y' j) (z k j)) (fun z => gap (y j) (z k j)) (t' j) (t j)) {a : Bop K} (o : a.On L.allSitesᶜ) (e : L'.only .univ F = F)
    (b : op a • F ∈ L'.boxIdeal (fun j z => gap (y' j) (z k j)) t') {s} (es : L.only .univ s = s) :
    value A.d ψ F (L.left a s) ∈ L.boxIdeal (fun j z => gap (y j) (z k j)) t := by
  have box := Diag.isBox_point k y'
  have e' : L'.only .univ (op a • F) = op a • F := by rw [map_smul, e]
  have sub := A.far.subset_compl_right
  have on₀ (p) : ((op a • F) p).On L.allSitesᶜ := ((A.sites p).mono sub).mul o
  have on₁ := Jets.on_app ((box.axis 0).isOper (t' 0)) (A.chart.trans sub) on₀
  rw [box.mem_iff e', box.app_eq] at b
  obtain ⟨⟨_, _, u₀⟩, m₀⟩ := (v 0).value (L := L) h ⟨fun p => (on₀ p).sub (on₁ p), A.chart.trans sub, disjoint_compl_left⟩ (by simp) ((box.axis 0).sub_along_mem e' _)
  obtain ⟨⟨_, _, u₁⟩, m₁⟩ := (v 1).value (L := L) h ⟨on₁, A.chart.trans sub, disjoint_compl_left⟩ (by simp)
    (((box.axis 1).mem_iff (((box.axis 0).only_along ..).trans (congrArg _ e'))).2 b)
  rw [value_add A.d h u₀ u₁ u (s := s) fun p z => by
    rw [(Jets.Off.of_on o (disjoint_compl_left.mono_right le_sup_right)).left_apply, ← add_mul, ← mul_assoc]; exact congrArg (· * _) (sub_add_cancel ..).symm]
  exact add_mem (Cuts.vanishTo_le_boxIdeal (fun j (z : SquareLeaf) => gap (y j) (z k j)) t 0 (m₀ s es)) (Cuts.vanishTo_le_boxIdeal (fun j (z : SquareLeaf) => gap (y j) (z k j)) t 1 (m₁ s es))

theorem isFn_peak₂ (w) (i : σ) : IsFn 𝕜 (peak₂ w i) := by
  unfold peak₂ movingJetFactor; exact .prod fun s _ => (Lam.isFn_spike.comp ((isFn_apply s).comp isFn_uncurry)).pow _

theorem takes_test {J : Jets K SquareLeaf} (le : η ≤ w) {c ε} (thin : ∀ j, ε ≤ w j) {q : ∀ i, J.Idx i → (∀ s : Fin 2 × Fin 2, Jet (Hs m) (expo (η s.2) i)) → Flat → Cl}
    (slow : ∀ᶠ i in σ.𝒰, ∀ v d, q i v d ∈ Sec 𝕜 .univ fun z => size c i * height z ^ expo ε i) (γ) :
    ∃ t, Takes 𝕜 (twist (peak₂ w) id (test w η γ q)) (weight w) fun i z => size t i * (height z)⁻¹ ^ expo ε i * weight (wide w) i z := by
  obtain ⟨t, const⟩ := (isCount_sum (σ := σ) fun s : Fin 2 × Fin 2 => w s.2).pow_le_size ((ℓ : ℝ≥0) ^ (m + 2))
  refine ⟨c + 1 + t, fun R => ?_⟩
  obtain ⟨R', b⟩ := (trial_le (σ := σ) (w := fun s : Fin 2 × Fin 2 => w s.2) (η := fun s => η s.2) (fun s => le s.2) (sls γ⁻¹) 𝕜 R).exists
  refine ⟨R', ?_⟩
  filter_upwards [b, slow, const, eventually_all.2 fun j => scaledExponent_mono (thin j), eventually_all.2 fun j => eventually_exponent_nat_mul (peakDeg m * (m + 4)) (w j)]
    with i b slow const thin e v f o
  have x := sec_uncurry (b (q i v) _ (slow v) (f ∘ curry) (Sec_mono le_rfl (fun z _ => by simp [weight]) (sec_curry o)))
  refine ⟨(isFn_peak₂ w i).mul x.1, fun z r => ((nnnorm_mul (peak₂ w i z) _).trans_le (mul_le_mul_right (x.2 z r) _)).trans ?_⟩
  have := spikes_le (k := fun s : Fin 2 × Fin 2 => expo (w s.2) i) (thin ·.2) (uncurry z)
  grw [const] at this
  simp only [← e, height_uncurry] at this
  simp only [comp_apply, size_add, height_uncurry, peak₂, weight, wide, Pi.smul_apply, smul_eq_mul]
  convert mul_le_mul_right this (size c i * size 1 i) using 1 <;> ring

theorem vanishes_test {J : Jets K SquareLeaf} {q} (h : IsBoundedFunctionFamily q) (w γ n j) (y : Hs m) {t} (a : 0 ≤ t) (b : 0 < η j) :
    Vanishes (test (J := J) w η γ q) (fun v => gap (sls γ⁻¹ (n, j) • y) (v n j)) (fun v => gap y (v n j)) (t + 2 * η j) t := by
  refine (h.vanish (η := fun s => η s.2) (w ·.2) (sls γ⁻¹) y (s := (n, j)) a b).mono fun _ h R => (h R).imp fun _ h u => (h u).imp fun _ h => h.mono fun _ h v f o => ?_
  have x := sec_uncurry (h v (f ∘ curry) (sec_curry o))
  exact x

theorem term_mem_box (A : Away L S F) {ρ} (u : Under 𝕜 L.toJets F ρ) {q} (h : IsBoundedFunctionFamily q) (pos : η.Pos) {t : Width} (pt : t.Pos) {γ x : Fin 2 → Γ} {n δ} {z : Hs₂}
    {a : Bop K} (o : a.On L.allSitesᶜ) (e : L'.only .univ F = F) {f} (k : IsMult f) {s} (es : L.only .univ s = s)
    (b : op a • F ∈ L'.boxIdeal (Edge.dist ⟨.inr (1, z), n⟩ (((γ n)⁻¹ * (x n)⁻¹).1 * δ)) fun j => t j + 2 * η j) :
    value A.d (twist f (x⁻¹ • ·) (twist (peak₂ w) id (test w η γ q))) F (L.left a s) ∈ L.boxIdeal (Edge.dist ⟨.inr (1, z), n⟩ δ) t := by
  have fn : IsFn ⊥ fun z : SquareLeaf => x⁻¹ • z := (IsFoliation.leafAction (H := Fin 2 → LeafGroup)).isFn x⁻¹
  refine value_mem_box A u (((isTest_test h w γ).twist (isMult_peak₂ w).1 isFn_id).twist k fn) (k := n) (y := unitMat δ • z)
    (y' := unitMat (((γ n)⁻¹ * (x n)⁻¹).1 * δ) • z) (fun j => ?_) o e b es
  have := ((vanishes_test h w γ n j (((x n)⁻¹ • unitMat δ • z) j) (pt j).le (pos j)).twist (isMult_peak₂ w).1 isFn_id).twist k fn
  have a : sls γ⁻¹ (n, j) • ((x n)⁻¹ • unitMat δ • z) j = (unitMat (((γ n)⁻¹ * (x n)⁻¹).1 * δ) • z) j := by
    simp [sls, Hs.sl_smul, Γ.toGL_toSL, mul_smul, smul_eq_unitMat]
  have b (v : SquareLeaf) : gap (((x n)⁻¹ • unitMat δ • z) j) ((x⁻¹ • v) n j) = gap ((unitMat δ • z) j) (v n j) := by simp [smul_eq_unitMat]
  simpa only [a, comp_def, b] using this

theorem exists_piece (A : Away L S F) (sub : L'.sites ⊆ S) (bd : L'.Le F fun i _ => weight w i) (pos : η.Pos) (le : η ≤ w) {c ε} (pε : 0 < ε) (thin : ∀ j, ε ≤ w j)
    {q} (slow : ∀ᶠ i in σ.𝒰, ∀ v d, (q : ∀ i, L'.Idx i → _ → Flat → Cl) i v d ∈ Sec 𝕜 .univ fun z => size c i * height z ^ expo ε i) (mults : IsBoundedFunctionFamily q)
    {Z'} (mZ' : MeasurableSet Z') {γ : Fin 2 → Γ} {g₀ : Fin 2 → LeafGroup} (reach : ∀ᶠ g in 𝓝 g₀, ∀ g' ∈ Z', ∀ k, ∀ p ∈ β,
      (((LeafGroup.toTranslationGroup ((γ • g' : Fin 2 → LeafGroup) k))⁻¹ * LeafGroup.toTranslationGroup (g k) : Gd) * p.1, fun j => p.2 j + 2 * η j) ∈ α) (R u) :
    ∃ Z ∈ 𝓝 g₀, ∃ Φ, Piece L S F (wide w) α β Φ ∧ Small L.toCuts S Z (region SquareLeaf R) u (Φ - L.mul (peak₂ w) * value A.d (test w η γ q) (L'.only Z' F)) := by
  have A' := A.only sub Z'
  obtain ⟨𝕜', k, big⟩ := ((A'.under (isWeight_weight w) (bd.only mZ' (by simp))).and (eventually_ge_atTop 𝕜)).exists
  have h : IsTest (twist (peak₂ w) id (test w η γ q)) := (isTest_test mults w γ).twist (isMult_peak₂ w).1 isFn_id
  obtain ⟨t, takes⟩ := takes_test (q := q) le thin (slow.mono fun _ h v d => sec_enlarge (h v d) big) γ
  have ws := (IsMetric.size (σ := σ) (H := Fin 2 → LeafGroup) (P := SquareLeaf) t).1
  have low (i : σ) (z : SquareLeaf) : (height z)⁻¹ ^ expo ε i ≤ 1 := pow_le_one' (inv_le_one_of_one_le₀ (by simp)) _
  have dec : (canonical₂ fun _ => wide w).Decays fun (i : σ) (_ : Fin 2 → LeafGroup) z => size t i * (height z)⁻¹ ^ expo ε i * weight (wide w) i z := by
    refine (keeps_weight (wide w)).decays (t := t) (isWeight_weight _) ((ws.mul (isWeight_of_le_one low)).mul (isWeight_weight _)) (half_pos pε)
      ((eventually_mul_lt_exponent (half_lt_self pε)).mono fun i l _ z => ?_)
    grw [← NNReal.rpow_natCast _ (expo ε i), NNReal.rpow_le_rpow_of_exponent_ge (x := (height z)⁻¹) (by simp) (inv_le_one_of_one_le₀ (by simp)) l.le]
  have := eventually_series A' h k takes (ν := fun i z => size t i * weight (wide w) i z) dec
    (fun γ => (keeps_weight (wide w) γ).mono fun i e g z => (mul_left_comm ..).trans (congrArg _ (e g z))) (ws.mul (isWeight_weight _)) ((grows_size t).mul (grows_weight _))
    (fun i z => mul_le_mul_left (mul_le_of_le_one_right' (low i z)) _) g₀ R u
  obtain ⟨Z, near, mZ, this, reach⟩ := (this.and (eventually_smallSets_forall.2 reach)).exists_measurable_mem_of_smallSets
  obtain ⟨Φ, sum, word, bnd, acts, small⟩ := this mZ
  refine ⟨Z, near, Φ, ⟨word, ⟨_, bnd⟩, acts, fun {n z a} o ker s es => Edge.mem_ker.2 fun δ t Y mY cell => ?_⟩,
    by rwa [mul_value A' (isTest_test mults w γ) k (isMult_peak₂ w).1]⟩
  have box := Diag.isBox (e := ⟨.inr (1, z), n⟩) (by simp) δ
  refine (box.only_mem_iff mY).2 ((((sum _).map _ (Jets.continuous_app (box.isOper t 0))).map _ (L.continuous_only Y)).unique (hasSum_zero.congr_fun fun x => ?_))
  refine (box.only_mem_iff mY).1 ?_
  have mx := L.measurable_smul mZ x
  rw [L.only_only mY mx]
  obtain e | ⟨_, y, g, i, rfl⟩ := (Y ∩ x • Z).eq_empty_or_nonempty
  · simp [e]
  refine Cuts.only_mem_boxIdeal (mY.inter mx) (term_mem_box A' k mults pos (Cell.pos (cell _ y)) o (Cuts.only_univ_cut mZ' F) (Cocycle.isMult _ x) es ?_)
  rw [← map_smul]
  refine Edge.mem_ker.1 ker _ _ Z' mZ' fun g' i' => ?_
  refine Set.mem_of_eq_of_mem (congrArg (·, _) ?_) (reach g i g' i' n _ (cell _ y))
  simp [Edge.addr, shift, smul_G, mul_assoc]

end

end SteinbergForms.Factor.Forms
