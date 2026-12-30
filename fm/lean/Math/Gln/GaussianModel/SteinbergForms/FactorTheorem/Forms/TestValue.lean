import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.AnalyticOperators
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.NearbyBuildingPoint

namespace SteinbergForms.Factor.Forms

open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam Filter Topology MeasureTheory MulOpposite
open scoped NNReal Pointwise

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Q : Type} [Leaf P] [Leaf Q] {𝕜 𝕜' : Coef}
  {J : Jets K P} {J' : Jets K Q} {R : ℕ} {t u : ℝ}

variable (J' P) in
abbrev Test := ∀ i, J'.Idx i → (Q → Cl) →ₗ[Cl] P → Cl

def IsTest (ψ : Test P J') : Prop := ∃ 𝕜₀, ∀ R, ∃ R' t, ∀ 𝕜 ≥ 𝕜₀, ∀ᶠ i in σ.𝒰, ∀ v, ∀ f ∈ Sec 𝕜 (region Q R') 1,
  ψ i v f ∈ Sec 𝕜 (region P R) fun _ => size t i

variable (𝕜) in
def Takes (ψ : Test P J') (ρ : σ → Q → ℝ≥0) (μ : σ → P → ℝ≥0) : Prop :=
  ∀ R, ∃ R', ∀ᶠ i in σ.𝒰, ∀ v, ∀ f ∈ Sec 𝕜 (region Q R') (ρ i), ψ i v f ∈ Sec 𝕜 (region P R) (μ i)

variable (J' P) in
structure FiniteJetReading where
  β : Type
  [fintype : Fintype β]
  pt : β → Q
  q : β → ∀ i, J'.Idx i → J'.Idx i → P → Cl
  mults (b) : IsBoundedFunctionFamily (q b)

attribute [instance] FiniteJetReading.fintype

structure Under (𝕜 : Coef) (J : Jets K P) (F : J'.Fun) (ρ : σ → Q → ℝ≥0) : Prop where
  off (p) : (F p).On (↑J.chart.sites)ᶜ
  le : ∀ R, ∃ t, ∀ᶠ i in σ.𝒰, ∀ z ∈ region Q R, ρ i z ≤ size t i
  isIn : ∀ R, J'.In (fun i => Sec 𝕜 (region Q R) (ρ i)) F

variable {ψ : Test P J'} {F : J'.Fun} {ρ : σ → Q → ℝ≥0} {μ : σ → P → ℝ≥0} (d : Disjoint J'.chart.sites J.chart.sites)

theorem IsTest.scaled (h : IsTest ψ) : ∃ 𝕜₀, ∀ R, ∃ R' t, ∀ 𝕜 ≥ 𝕜₀, ∀ᶠ i in σ.𝒰, ∀ v u, ∀ f ∈ Sec 𝕜 (region Q R') fun _ => size u i,
    ψ i v f ∈ Sec 𝕜 (region P R) fun _ => size (t + u) i := h.imp fun _ h R => (h R).imp fun _ ⟨t, h⟩ => ⟨t + 1, fun 𝕜 l => by
  filter_upwards [h 𝕜 l, mul_size_le ℓ (lt_add_one t)] with i h c v u f k
  obtain ⟨a, m, -, l, g, k, rfl⟩ := exists_scale (ρ := 1) (size_pos u i) (by simpa using k)
  rw [map_smul]; exact smul_mem_sec m (h v g ‹_›) fun _ _ => by grw [l, mul_right_comm, c, ← size_add]⟩

theorem mul_mem_size {Y : Set P} {f g} {i : σ} (a : f ∈ Sec 𝕜 Y fun _ => size t i) (b : g ∈ Sec 𝕜 Y fun _ => size u i) :
    f * g ∈ Sec 𝕜 Y fun _ => size (t + u) i := Sec_mono le_rfl (fun _ _ => (size_add ..).ge) (mul_mem_Sec a b)

theorem sec_anti {R' ρ} {f : P → Cl} (h : f ∈ Sec 𝕜 (region P R') ρ) (l : R ≤ R') : f ∈ Sec 𝕜 (region P R) ρ := Sec_mono (region_mono l) (fun _ _ => le_rfl) h

namespace FiniteJetReading

variable (r : FiniteJetReading P J')

def eval (i : σ) (v : J'.Idx i) : (Q → Cl) →ₗ[Cl] P → Cl := ∑ b, ∑ u, (.proj u ∘ₗ J'.jetMap i (r.pt b) : _ →ₗ[Cl] Cl).smulRight (r.q b i v u)

theorem eval_apply (i v f) : r.eval i v f = ∑ b, ∑ u, J'.jetMap i (r.pt b) f u • r.q b i v u := by simp [eval]

def word (F : J'.Fun) : J.End := ∑ b, mat J J'.chart d (r.q b) * J.left (F (r.pt b))

def map (r : FiniteJetReading Q J') (h : IsTest ψ) : FiniteJetReading P J' where
  pt := r.pt
  β := r.β
  q b i v u := ψ i v (r.q b i v u)
  mults b := by
    obtain ⟨⟨𝕜, h⟩, 𝕜', k⟩ := And.intro h.scaled (r.mults b)
    refine ⟨𝕜 ⊔ 𝕜', fun R => let ⟨R', t, h⟩ := h R; let ⟨u, k⟩ := k R'; ⟨t + u, ?_⟩⟩
    filter_upwards [h _ (le_sup_left (b := 𝕜')), k] with i h k v w using h v u _ (sec_enlarge (k v w) le_sup_right)

variable (𝕜 ψ ρ R t) in
def Close : Prop := ∀ᶠ R' in atTop, ∀ᶠ 𝕜' in atTop, ∀ᶠ i in σ.𝒰, ∀ v, ∀ f ∈ Sec 𝕜 (region Q R') (ρ i), r.eval i v f - ψ i v f ∈ Sec 𝕜' (region P R) fun _ => size t i

variable [Lower J]

theorem word_apply (o : ∀ p, (F p).On (↑J.chart.sites)ᶜ) (s) :
    ⇑(r.word d F s) = fun z => ∑ b, ordOp K (J'.chart.tens J.chart d) (block J (r.q b) z) * (F (r.pt b) * s z) := by
  ext1; simp [word, (mat_apply J'.chart_one (r.mults _) ..).1, (Jets.Off.of_on (o _) disjoint_compl_left).left_apply]

theorem isIn (h : Under 𝕜 J F ρ) {Y τ Λ} {s : J.Fun} (k : J.In (fun i => Sec 𝕜' Y ((τ : σ → _) i)) s)
    (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ Sec 𝕜 (region Q R) (ρ i), ∀ g ∈ Sec 𝕜' Y (τ i), ∀ v, r.eval i v f * g ∈ (Λ : σ → Set _) i) : J.In Λ (r.word d F s) := by
  rw [word_apply _ _ h.off]
  refine in_block J'.chart_one r.mults (Spanned.comp (h.isIn R) r.pt (.of_forall fun _ _ => Set.mem_image_of_mem (· ∘ r.pt))) (fun _ => h.off _) k (l.mono ?_)
  rintro i l _ ⟨_, ⟨f, a, rfl⟩, rfl⟩ g b v
  simpa only [eval_apply, J'.jetMap_eq a.1, Function.comp] using l f a g b v

variable {r}

theorem Close.bdd {r' : FiniteJetReading P J'} (a : r.Close 𝕜 R t ψ ρ) (b : r'.Close 𝕜 R t ψ ρ) (h : Under 𝕜 J F ρ) {s : J.Fun} (k : J.Bdd R u s) :
    r.word d F s - r'.word d F s ∈ J.ball R (t + u) := by
  obtain ⟨R', a, b⟩ := (a.and b).exists
  obtain ⟨𝕜', a, b⟩ := (a.and b).exists
  let x : FiniteJetReading P J' := ⟨r.β ⊕ r'.β, Sum.elim r.pt r'.pt, Sum.elim r.q fun b i v u => (fun _ => -1) * r'.q b i v u,
    Sum.rec r.mults fun b => (r'.mults b).mul (.const _)⟩
  have : J.mul (fun _ _ => -1) = -1 := by
    have := J.mul_sub' (f := fun _ => 0) (g := fun _ => 1) (.const 0) (.const 1)
    rwa [J.mul_zero', J.mul_one', zero_sub, zero_sub] at this
  rw [show r.word d F s - r'.word d F s = x.word d F s by simp [word, x, ← mul_mat J'.chart_one (r'.mults _) (.const (-1)), this, sub_eq_add_neg]]
  refine Jets.In.bdd (𝕜 := 𝕜') (x.isIn d (R := R') h k ((a.and b).mono fun i ⟨a, b⟩ f m g n v => mul_mem_size ?_ (sec_enlarge n bot_le)))
  convert sub_mem (a v f m) (b v f m) using 1
  ext; simp [eval_apply, x]; ring

end FiniteJetReading

theorem growth_le (c ε : ℝ) (R) : ∃ t, ∀ᶠ i : σ in σ.𝒰, ∀ z ∈ region P R, size c i * height z ^ expo ε i ≤ size t i :=
  let ⟨t, h⟩ := (IsCount.expo (σ := σ) ε).pow_le_size ((ℓ : ℝ≥0) ^ R)
  ⟨c + t, h.mono fun _ h _ r => by grw [mem_region_iff_height.1 r, h, size_add]⟩

variable [Pencils Q]

variable (J') in
theorem exists_finiteJetReading_approx (𝕜 R) (b : ℕ → ℝ) : ∃ (r : FiniteJetReading Q J') (R' : ℕ), ∀ᶠ i in σ.𝒰, ∀ v, ∀ f ∈ Sec 𝕜 (region Q R') fun _ => size (b R') i,
    ∀ z ∈ region Q R, ‖r.eval i v f z - f z‖₊ ≤ size (-R) i := by
  obtain ⟨y⟩ := Leaf.nonempty (P := Q)
  obtain ⟨R₁, le, ry⟩ : ∃ R₁ ≥ R, y ∈ region Q R₁ := ⟨_, le_sup_left, level_le.1 le_sup_right⟩
  obtain ⟨n, deep⟩ := exists_nat_ge (b (R₁ + 1) + 1 + R)
  obtain ⟨δ, p, S, mem, small⟩ := exists_small_of_jets ry n
  obtain ⟨j, l⟩ := exists_pow_lt_of_lt_one p (inv_lt_one_of_one_lt₀ one_lt_ell)
  obtain ⟨k, big⟩ := exists_nat_ge (j - b (R₁ + 1))
  obtain ⟨𝕜', sub, has⟩ := ((eventually_ge_atTop 𝕜).and (eventually_all.2 fun z : S => Coef.eventually_has z.1)).exists
  obtain ⟨c, slow⟩ := Forms.runge (σ := σ) Q 𝕜' R₁ (k + b (R₁ + 1)) (-R - (b (R₁ + 1) + Fintype.card (Var Q) * (R₁ + 1))) one_pos
  have pow (n : ℕ) (i : σ) : (ℓ : ℝ≥0)⁻¹ ^ (n * σ.N i) = size (-n) i := by rw [size_neg, size_natCast, inv_pow]
  obtain ⟨q, h⟩ : ∃ q : ∀ i, S × J'.Idx i → Q → Cl, ∀ᶠ i in σ.𝒰, (∀ a, q i a ∈ Sec 𝕜' .univ fun z => size c i * height z ^ expo 1 i) ∧
      ∀ f ∈ Sec 𝕜' (region Q (R₁ + 1)) fun _ => size (b (R₁ + 1)) i, ∀ z ∈ region Q R₁, ‖∑ a, J'.jetMap i a.1.1 f a.2 * q i a z - f z‖₊ ≤ size (-R) i := by
    refine (skolem (P := fun i (q : S × J'.Idx i → Q → Cl) => (∀ a, q a ∈ Sec 𝕜' .univ fun z => size c i * height z ^ expo 1 i) ∧
      ∀ f ∈ Sec 𝕜' (region Q (R₁ + 1)) fun _ => size (b (R₁ + 1)) i, ∀ z ∈ region Q R₁, ‖∑ a, J'.jetMap i a.1.1 f a.2 * q a z - f z‖₊ ≤ size (-R) i)).1 ?_
    filter_upwards [slow, mul_size_le ℓ (lt_add_one (b (R₁ + 1)))] with i slow const
    have norm : ‖(ℓ : Cl) ^ (k * σ.N i)‖₊ = size (-k) i := by rw [nnnorm_pow, nnnorm_ell, pow]
    obtain ⟨g, x, y⟩ := exists_pivots (Sec 𝕜' (region Q (R₁ + 1)) fun _ => size (b (R₁ + 1)) i) .univ (fun a : S × J'.Idx i => .proj a.2 ∘ₗ J'.jetMap i a.1)
      (δ := ℓ ^ (k * σ.N i)) (pow_mem (natCast_mem ..) _) (fun a _ => ⟨size (b (R₁ + 1)) i * size (Fintype.card (Var Q) * (R₁ + 1)) i, fun f m => by
        rw [LinearMap.comp_apply, J'.jetMap_eq m.1]
        exact ⟨m.1.coeff_mem (has _) _, (nnnorm_le_pi_nnnorm (J'.jet i a.1 f) a.2).trans (J'.jet_le (sec_anti m R₁.le_succ) (mem _ a.1.2).1)⟩⟩)
      (N := {f | (f ∈ Sec 𝕜' (region Q (R₁ + 1)) fun _ => size (b (R₁ + 1)) i) ∧ ∀ z ∈ region Q R₁, ‖f z‖₊ ≤ size (-R) i}) fun f m e => ⟨m, fun z r => by
        obtain ⟨a, -, u, v, g, o, rfl⟩ := exists_scale (ρ := 1) (size_pos _ i) (by simpa using m)
        grw [Pi.smul_apply, nnnorm_smul, v, const, small 𝕜' (σ.N i) g o (fun y m α s => ?_) z r, pow, ← size_add, size_le_size]
        · linarith
        obtain ⟨w, rfl⟩ := J'.exists_deg i s
        have := e (⟨y, m⟩, w) (by simp)
        rw [map_smul, LinearMap.comp_apply, J'.jetMap_eq o.1, nnnorm_smul, norm] at this
        refine le_of_mul_le_mul_left ((mul_le_mul_left u _).trans (this.trans ?_)) (size_pos _ i)
        grw [← l, ← pow_mul, pow, ← size_add, size_le_size]; linarith⟩
    choose q rate near using fun a => slow (g a) (inv_smul_smul₀ (pow_ne_zero (k * σ.N i) ell_ne_zero) (g a) ▸
      smul_mem_sec (inv_mem (pow_mem (natCast_mem ..) _)) (x a).1 fun _ _ => by rw [nnnorm_inv, norm, size_neg, inv_inv, size_add])
    refine ⟨q, rate, fun f m z r => ?_⟩
    rw [← nnnorm_neg, neg_sub, ← sub_add_sub_cancel _ (∑ a, J'.jetMap i a.1.1 f a.2 * g a z), ← Finset.sum_sub_distrib]
    refine nnnorm_add_le_of_le (by simpa using (y f m).2 z r) (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun a _ => ?_)
    grw [← mul_sub, nnnorm_mul, near a z r, J'.jetMap_eq m.1, nnnorm_le_pi_nnnorm, J'.jet_le (sec_anti m R₁.le_succ) (mem _ a.1.2).1, ← size_add, ← size_add,
      add_sub_cancel]
  refine ⟨⟨S, (↑), fun z i _ u => q i (z, u), fun z => ⟨𝕜', fun R => (growth_le (σ := σ) (P := Q) c 1 R).imp fun t l => ?_⟩⟩, R₁ + 1, h.mono fun i h v f m z r => ?_⟩
  · filter_upwards [h, l] with i h l _ u using Sec_mono (Set.subset_univ _) l (h.1 _)
  · simpa [FiniteJetReading.eval_apply, Fintype.sum_prod_type] using h.2 f (sec_enlarge m sub) z (region_mono le r)

abbrev Accuracy := Coef × ℕ × (ℕ → ℝ)

def IsTest.reading (h : IsTest ψ) (x : Accuracy) : FiniteJetReading P J' := (exists_finiteJetReading_approx J' x.1 x.2.1 x.2.2).choose.map h

theorem IsTest.close (h : IsTest ψ) (k : Under 𝕜 J F ρ) (R t) : ∀ᶠ x in atTop, (h.reading x).Close 𝕜 R t ψ ρ := by
  obtain ⟨𝕜₀, bd⟩ := h.scaled
  obtain ⟨R₁, c, bd⟩ := bd R
  choose b le using k.le
  obtain ⟨n, deep⟩ := exists_nat_ge (c - t)
  filter_upwards [eventually_ge_atTop (𝕜, R₁ ⊔ n, b)] with x l
  obtain ⟨R', near⟩ := (exists_finiteJetReading_approx J' x.1 x.2.1 x.2.2).choose_spec
  unfold IsTest.reading
  generalize (exists_finiteJetReading_approx J' x.1 x.2.1 x.2.2).choose = r at *
  filter_upwards [eventually_ge_atTop R'] with R'' s
  filter_upwards [eventually_ge_atTop 𝕜₀, eventually_ge_atTop 𝕜, eventually_all.2 (r.mults · |>.isFn), eventually_all.2 (Coef.eventually_has <| r.pt ·)] with 𝕜' u w fn has
  filter_upwards [bd 𝕜' u, near, le R', eventually_all.2 fn] with i bd near le fn v f m
  have := bd v (t - c) (r.eval i v f - f) ⟨.sub ?_ (m.1.mono w), fun z a => (near v f (Sec_mono (region_mono s) (fun z a => (le z a).trans (size_mono (l.2.2 R'))) (sec_enlarge m l.1)) z
    (region_mono (le_sup_left.trans l.2.1) a)).trans (size_mono (by linarith [(Nat.cast_le (α := ℝ)).2 (le_sup_right.trans l.2.1)]))⟩
  · rw [add_sub_cancel] at this; simpa only [FiniteJetReading.eval_apply, map_sub, map_sum, map_smul] using! this
  rw [r.eval_apply]
  exact mem_Fn.1 (sum_mem fun b _ => sum_mem fun u _ => mem_Fn.2 ((isFn_const (J'.jetMap_eq m.1 .. ▸ (m.1.mono w).coeff_mem (has b) _)).mul (fn b v u)))

variable [Lower J]

open Classical in
@[irreducible] def value (ψ : Test P J') (F : J'.Fun) : J.End :=
  Classical.epsilon fun Φ : J.End => ∀ (h : IsTest ψ) s, Tendsto (fun x => (h.reading x).word d F s) atTop (𝓝 (Φ s))

variable (h : IsTest ψ) (k : Under 𝕜 J F ρ) {s : J.Fun}
include h k

theorem tendsto_value (s) : Tendsto (fun x => (h.reading x).word d F s) atTop (𝓝 (value d ψ F s)) := by
  have this (s) : ∃ y, Tendsto (fun x => (h.reading x).word d F s) atTop (𝓝 y) := by
    refine cauchy_map_iff_exists_tendsto.1 ((IsUniformAddGroup.cauchy_map_iff_tendsto ..).2 ⟨inferInstance, Jets.tendsto_zero.2 fun R t => ?_⟩)
    obtain ⟨u, b⟩ := s.exists_bdd R
    exact ((h.close k R (t - u)).prod_mk (h.close k R (t - u))).mono fun x a => sub_add_cancel t u ▸ a.1.bdd d a.2 k b
  choose Φ l using this
  rw [value]
  exact Classical.epsilon_spec (p := fun Φ : J.End => ∀ (h : IsTest ψ) s, Tendsto (fun x => (h.reading x).word d F s) atTop (𝓝 (Φ s)))
    ⟨linearMapOfTendsto Φ (fun x => (h.reading x).word d F) (tendsto_pi_nhds.2 l), fun _ => l⟩ h s

theorem value_jet {p} (e : ∀ i v f, ψ i v f = fun _ => J'.jetMap i p f v) : value d ψ F = J.left (F p) := by
  let r : FiniteJetReading P J' := ⟨Unit, fun _ => p, fun _ _ u v => if u = v then 1 else 0, fun _ => ⟨⊥, fun _ => ⟨0, .of_forall fun _ _ _ => by
    dsimp only; split; exacts [⟨isFn_one, by simp⟩, zero_mem _]⟩⟩⟩
  refine LinearMap.ext fun s => (tendsto_nhds_unique (tendsto_value d h k s) (b := r.word d F s) ?_).trans (Jets.Fun.ext fun z => ?_)
  · refine tendsto_sub_nhds_zero_iff.1 (Jets.tendsto_zero.2 fun R t => ?_)
    obtain ⟨u, b⟩ := s.exists_bdd R
    refine (h.close k R (t - u)).mono fun x a => sub_add_cancel t u ▸ a.bdd d (.of_forall fun _ => .of_forall fun _ => .of_forall fun i v f _ => ?_) k b
    convert Submodule.zero_mem _; ext; simp [e, r, FiniteJetReading.eval_apply]
  have : block J (r.q ()) z = fun _ => 1 := by
    classical ext i ⟨u, a⟩ ⟨v, b⟩; by_cases u = v <;> simp [block, r, seriesToeplitzMatrix, Matrix.one_apply, MvPowerSeries.coeff_monomial, *]
  rw [r.word_apply d k.off, (Jets.Off.of_on (k.off _) disjoint_compl_left).left_apply]
  refine (Fintype.sum_unique (ι := Unit) _).trans ?_
  rw [this, ordOp_eq_one.2 (chart_one_tens (ordOp_eq_one.1 J'.chart_one) (ordOp_eq_one.1 J.chart_one) d), one_mul]

theorem bdd_value {R₁} (b : ∀ᶠ i in σ.𝒰, ∀ v, ∀ f ∈ Sec 𝕜 (region Q R₁) (ρ i), ψ i v f ∈ Sec 𝕜' (region P R) fun _ => size t i) (o : J.Bdd R u s) :
    J.Bdd R (t + u) (value d ψ F s) := by
  refine (Jets.Bdd.isClosed.preimage Jets.continuous_coe).mem_of_tendsto (tendsto_value d h k s) ((h.close k R t).mono fun x a => ?_)
  obtain ⟨R', a, le⟩ := (a.and (eventually_ge_atTop R₁)).exists
  obtain ⟨𝕜', a, sub⟩ := (a.and (eventually_ge_atTop 𝕜')).exists
  refine Jets.In.bdd (𝕜 := 𝕜') (FiniteJetReading.isIn d (R := R') _ k o ?_)
  filter_upwards [a, b] with i a b f m g n v
  exact mul_mem_size (by simpa using add_mem (a v f m) (sec_enlarge (b v f (sec_anti m le)) sub)) (sec_enlarge n bot_le)

theorem continuous_value : Continuous (value d ψ F) := Jets.continuous_of_bdd fun R => by
  obtain ⟨𝕜₀, b⟩ := h.scaled
  obtain ⟨R', c, b⟩ := b R
  obtain ⟨t, l⟩ := k.le R'
  exact ⟨R, c + t, fun s u o => add_comm _ u ▸ bdd_value d h k (((b (𝕜₀ ⊔ 𝕜) le_sup_left).and l).mono fun i a v f m =>
    a.1 v t f (Sec_mono le_rfl a.2 (sec_enlarge m le_sup_right))) o⟩

theorem value_add {F' : J'.Fun} {𝕜'' ρ' ρ''} (k' : Under 𝕜' J F' ρ') {F'' : J'.Fun} (k'' : Under 𝕜'' J F'' ρ'') {s' : J.Fun}
    (e : ∀ p z, F'' p * s' z = F p * s z + F' p * s z) : value d ψ F'' s' = value d ψ F s + value d ψ F' s :=
  tendsto_nhds_unique (tendsto_value d h k'' s') (((tendsto_value d h k s).add (tendsto_value d h k' s)).congr fun x => DFunLike.coe_injective <| by
    simp only [Jets.coe_add, FiniteJetReading.word_apply d _ k.off, FiniteJetReading.word_apply d _ k'.off, FiniteJetReading.word_apply d _ k''.off, e, mul_add, Finset.sum_add_distrib, Pi.add_def])

omit h in
theorem value_sum {α : Type} [Fintype α] {φ : α → Test P J'} (h : ∀ a, IsTest (φ a)) (h' : IsTest (∑ a, φ a)) : value d (∑ a, φ a) F = ∑ a, value d (φ a) F := by
  refine LinearMap.ext fun s => ?_
  rw [LinearMap.sum_apply]
  refine tendsto_nhds_unique (tendsto_value d h' k s) ((tendsto_finsetSum _ fun a _ => tendsto_value d (h a) k s).congr fun x => Jets.Fun.ext fun z => ?_)
  simp only [Jets.coe_sum, FiniteJetReading.word_apply d _ k.off, Finset.sum_apply]
  refine (Finset.sum_comm (t := .univ (α := (h'.reading x).β))).trans (Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ (F ((h'.reading x).pt b) * s z)).symm.trans ?_)
  rw [← ordOp_sum _ fun a _ => (((h a).reading x).mults b).ordinary J z]
  obtain ⟨𝕜, fn⟩ := (eventually_all.2 fun a => (((h a).reading x).mults b).isFn).exists
  refine congrArg (· * _) (ordOp_congr _ ((eventually_all.2 fn).mono fun i fn => ?_))
  ext u v
  have : (h'.reading x).q b i u.1 v.1 = fun y => ∑ a, ((h a).reading x).q b i u.1 v.1 y := by ext; simp [IsTest.reading, FiniteJetReading.map]
  simp [block, seriesToeplitzMatrix, Matrix.sum_apply, this, IsFn.taylor_sum fun a _ => fn a u.1 v.1, Finset.sum_mul]

omit h k in
theorem in_of_near {Λ : σ → Set (P → Cl)} {s} (fn : ∀ i, ∀ f ∈ Λ i, IsFn 𝕜 f)
    (h : ∀ᶠ R in atTop, ∀ t, J.In (fun i => {f | ∃ g ∈ Λ i, ∃ 𝕜, f - g ∈ Sec 𝕜 (region P R) fun _ => size t i}) s) : J.In Λ s := fun A q o pass => by
  obtain ⟨R, h, r⟩ := (h.and (A.eventually_all.2 fun z _ => eventually_ge_atTop (level z))).exists
  choose! c _ b using fun z m => J.exists_mulVec_le (o z m)
  obtain ⟨C, l⟩ := (A.eventually_all.2 fun z _ => eventually_ge_atTop (c z)).exists
  refine h (-C - Fintype.card (Var P) * (R + 1)) A q o ?_
  filter_upwards [pass, A.eventually_all.2 b] with i pass b
  rintro _ ⟨f, ⟨g, m, 𝕜', n⟩, rfl⟩
  rw [← add_sub_cancel g f]
  simp only [J.jet_fn_add ((fn i g m).mono le_sup_left) (n.1.mono le_sup_right), Matrix.mulVec_add, Finset.sum_add_distrib]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (pass _ ⟨g, m, rfl⟩) (IsUltrametricDist.nnnorm_sum_le_of_forall_le (C := 1) fun z a => ?_))
  grw [b z a, l z a, J.jet_le n (level_le.1 (r z a))]; simp [← size_add]

omit d k in
theorem leOver_value {H : Type} [TopologicalSpace H] [MeasureSpace H] [OpensMeasurableSpace H] {L : Cuts K P H} [Lower L.toJets] (d) (k : Under 𝕜 L.toJets F ρ)
    (b : Takes 𝕜 ψ ρ μ) (c : ∀ Z, MeasurableSet Z → Commute (L.only Z) (value d ψ F)) (sub : 𝕜 ≤ 𝕜') {τ} {s : L.Fun} (w : IsWeight τ) (o : L.LeOver 𝕜' s τ) :
    L.LeOver 𝕜' (value d ψ F s) fun i g z => μ i z * τ i g z := fun R₀ Z ρ₀ m top => by
  refine in_of_near (fun _ _ m => m.1) ((eventually_ge_atTop R₀).mono fun R le t => L.spanned_of_fine m ((o.fine w R).mono fun Y o in' => ?_))
  obtain ⟨u, l⟩ := w.le R Y.pt
  rw [← L.coe_only, show L.only Y.set _ = value d ψ F (L.only Y.set s) from congr($(c _ Y.measurable) s)]
  refine (Spanned.isClosed.preimage Jets.continuous_coe).mem_of_tendsto (tendsto_value d h k _) ((h.close k R (t - u)).mono fun x a => ?_)
  obtain ⟨R₁, b⟩ := b R
  obtain ⟨R', a, le'⟩ := (a.and (eventually_ge_atTop R₁)).exists
  obtain ⟨𝕜'', a, sub'⟩ := (a.and (eventually_ge_atTop 𝕜')).exists
  refine FiniteJetReading.isIn d (R := R') _ k o ?_
  filter_upwards [a, b, l, top] with i a b l top f m g n v
  refine ⟨_, Sec_mono (region_mono le) (top _ ⟨in' Y.mem, Y.subset Y.mem⟩) (mul_mem_Sec (sec_enlarge (b v f (sec_anti m le')) sub) n), 𝕜'', ?_⟩
  simpa only [sub_add_cancel, sub_mul] using mul_mem_size (a v f m) (sec_enlarge (Sec_mono le_rfl l n) sub')

end

end SteinbergForms.Factor.Forms
