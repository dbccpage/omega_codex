import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.TestValue

namespace SteinbergForms.Factor.Forms

open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam Filter Topology MeasureTheory MulOpposite
open scoped NNReal Pointwise

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Q H Γ : Type} [Leaf P] [Leaf Q] {𝕜 : Coef}
  [TopologicalSpace H] [MeasureSpace H] {S T : Set Site} {Z : Set H} {Y : Set P} {t u : ℝ} {μ ν : σ → H → P → ℝ≥0}

def Grows (μ : σ → H → P → ℝ≥0) : Prop := ∀ᶠ n : ℕ in atTop, ∀ᶠ i in σ.𝒰, ∀ g z, μ i g z ≤ (ℓ * height z) ^ (n * σ.N i)

section
omit [TopologicalSpace H] [MeasureSpace H]
theorem Grows.of_le {n : σ → ℕ} (c : IsCount n) (h : ∀ᶠ i in σ.𝒰, ∀ g z, μ i g z ≤ (ℓ * height z) ^ n i) : Grows μ :=
  (eventually_ge_atTop c.choose).mono fun _ l => (h.and c.choose_spec).mono fun _ h g z =>
    (h.1 g z).trans (pow_le_pow_right₀ (one_le_mul one_lt_ell.le (by simp)) (h.2.trans (by gcongr)))

theorem Grows.mono (h : Grows μ) (l : ∀ᶠ i in σ.𝒰, ∀ g z, ν i g z ≤ μ i g z) : Grows ν :=
  Eventually.mono h fun _ h => (h.and l).mono fun _ h g z => (h.2 g z).trans (h.1 g z)

theorem Grows.sup (h : Grows μ) (k : Grows ν) : Grows (μ ⊔ ν) :=
  (h.and k).mono fun _ h => (h.1.and h.2).mono fun _ h g z => sup_le (h.1 g z) (h.2 g z)

theorem Grows.mul (h : Grows μ) (k : Grows ν) : Grows (μ * ν) :=
  let ⟨n, h, k⟩ := (h.and k).exists
  .of_le ⟨n + n, .of_forall fun _ => le_rfl⟩ ((h.and k).mono fun _ h g z => (mul_le_mul' (h.1 g z) (h.2 g z)).trans_eq (by ring))

theorem grows_size (t) : Grows fun (i : σ) (_ : H) (_ : P) => size t i := .of_le ⟨⌈t⌉₊, .of_forall fun _ => le_rfl⟩ <| .of_forall fun _ _ z => by
  grw [← one_le_height z, mul_one, ← size_natCast, ← Nat.le_ceil]
end

section Bounds

variable {L : Cuts K P H} {Φ Ψ : L.End}

def IsBoundedOperator (L : Cuts K P H) (μ : σ → H → P → ℝ≥0) (Φ : L.End) : Prop := ∀ ⦃ρ s⦄, IsWeight ρ → L.Le s ρ → L.Le (Φ s) (μ * ρ)

theorem IsBoundedOperator.mono (h : IsBoundedOperator L μ Φ) (l : ∀ᶠ i in σ.𝒰, ∀ g z, μ i g z ≤ ν i g z) : IsBoundedOperator L ν Φ := fun _ _ w k =>
  (h w k).mono fun _ => l.mono fun _ l g _ z _ => mul_le_mul_left (l g z) _

theorem IsBoundedOperator.add (h : IsBoundedOperator L μ Φ) (k : IsBoundedOperator L μ Ψ) : IsBoundedOperator L μ (Φ + Ψ) := fun _ _ w l => (h w l).add (k w l)

theorem IsBoundedOperator.mul (h : IsBoundedOperator L μ Φ) (k : IsBoundedOperator L ν Ψ) (v : IsWeight ν) : IsBoundedOperator L (μ * ν) (Φ * Ψ) := fun ρ _ w l => mul_assoc μ ν ρ ▸ h (v.mul w) (k w l)

theorem bounded_left_of_norm_le {a : Bop K} (o : a.On S) (d : Disjoint S L.allSites) (l : ‖a‖ ≤ (ℓ : ℝ) ^ t) : IsBoundedOperator L (fun i _ _ => size t i) (L.left a) := fun _ s _ h =>
  have off : L.Off a := .of_on o (d.mono_right le_sup_right)
  have c (Z) := (L.on_cut Z).commute o (d.mono_right le_sup_left).symm
  ⟨congr($(commute_left (L.off_cut _) off (c .univ)) s).trans (congrArg _ h.1), h.2.imp fun _ h => h.left off (fun Z _ => c Z) l⟩

structure Small (L : Cuts K P H) (S : Set Site) (Z : Set H) (Y : Set P) (u : ℝ) (Φ : L.End) : Prop where
  word : Word L S Φ
  out : ∃ μ, IsWeight μ ∧ Grows μ ∧ IsBoundedOperator L μ Φ ∧ ∀ᶠ i in σ.𝒰, ∀ g ∈ Z, ∀ z ∈ Y, μ i g z ≤ size u i

theorem Word.mono (h : Word L S Φ) (l : S ⊆ T) : Word L T Φ := by
  induction h with
  | const h => exact .const (h.imp_left (·.mono l))
  | mat o h k => exact .mat o h (k.trans l)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | lim f _ c t k => exact .lim f k c t

namespace Small

theorem mono {Z'} (h : Small L S Z Y t Φ) (l : t ≤ u) (a : Z' ⊆ Z := by rfl) (b : S ⊆ T := by rfl) : Small L T Z' Y u Φ :=
  let ⟨μ, w, g, k, o⟩ := h.2
  ⟨h.1.mono b, μ, w, g, k, o.mono fun _ o g m z r => (o g (a m) z r).trans (size_mono l)⟩

protected theorem zero : Small L S Z Y u 0 := ⟨.zero, _, (IsMetric.size u).1, grows_size u, fun _ _ _ _ => .zero, by simp⟩

theorem add : Small L S Z Y u Φ → Small L S Z Y u Ψ → Small L S Z Y u (Φ + Ψ)
  | ⟨a, _, b, c, d, e⟩, ⟨a', _, b', c', d', e'⟩ => ⟨a.add a', _, b.sup b', c.sup c', (d.mono (by simp)).add (d'.mono (by simp)),
    (e.and e').mono fun _ h g m z r => sup_le (h.1 g m z r) (h.2 g m z r)⟩

theorem sum {α : Type*} {F : Finset α} {Φ : α → L.End} (h : ∀ a ∈ F, Small L S Z Y u (Φ a)) : Small L S Z Y u (∑ a ∈ F, Φ a) :=
  Finset.sum_induction _ _ (fun _ _ => add) .zero h

theorem neg : Small L S Z Y u Φ → Small L S Z Y u (-Φ)
  | ⟨a, _, b, c, d, e⟩ => ⟨zero_sub Φ ▸ Word.zero.sub a, _, b, c, fun _ _ w l => (d w l).neg, e⟩

theorem mul : Small L S Z Y t Φ → Small L S Z Y u Ψ → Small L S Z Y (t + u) (Φ * Ψ)
  | ⟨a, _, b, c, d, e⟩, ⟨a', _, b', c', d', e'⟩ => ⟨a.mul a', _, b.mul b', c.mul c', d.mul d' b',
    (e.and e').mono fun _ h g m z r => (mul_le_mul' (h.1 g m z r) (h.2 g m z r)).trans (size_add ..).ge⟩

theorem left {a : Bop K} (o : a.On S) (d : Disjoint S L.allSites) (l : ‖a‖ ≤ (ℓ : ℝ) ^ t) : Small L S Z Y t (L.left a) :=
  ⟨.left o, _, (IsMetric.size t).1, grows_size t, bounded_left_of_norm_le o d l, by simp⟩

theorem pow (h : Small L S Z Y t Φ) : ∀ n : ℕ, Small L S Z Y (n * t) (Φ ^ n)
  | 0 => ⟨.one, _, (IsMetric.size 0).1, grows_size 0, fun _ _ _ l => l.trans fun _ _ _ => by simp, by simp⟩
  | n + 1 => pow_succ Φ n ▸ ((h.pow n).mul h).mono (by simp [add_mul])

theorem pow_sub (h : Small L S Z Y t Ψ) (k : Small L S Z Y (u + t) (Φ - Ψ)) (l : u ≤ 0) : ∀ n : ℕ, Small L S Z Y (u + n * t) (Φ ^ n - Ψ ^ n)
  | 0 => by simpa using Small.zero
  | n + 1 => by
    rw [show Φ ^ (n + 1) - Ψ ^ (n + 1) = (Φ ^ n - Ψ ^ n) * (Φ - Ψ + Ψ) + Ψ ^ n * (Φ - Ψ) by simp [pow_succ, sub_mul, mul_sub]]
    exact (((pow_sub h k l n).mul ((k.mono (by linarith)).add h)).mono (by simp; linarith)).add (((h.pow n).mul k).mono (by simp; linarith))

theorem exists_small_of_bounded {R} (h : Word L S Φ) (w : IsWeight μ) (g : Grows μ) (b : IsBoundedOperator L μ Φ) (l : Y ⊆ region P R) : ∃ u, Small L S Z Y u Φ :=
  let ⟨n, k⟩ := g.exists
  ⟨((R + 1) * n : ℕ), h, μ, w, g, b, k.mono fun _ k g _ z r => by grw [k, mem_region_iff_height.1 (l r), size_natCast]; exact le_of_eq (by ring)⟩

end Small

end Bounds

variable {J' : Jets K Q} {ψ : Test P J'} {F : J'.Fun} {ρ : σ → Q → ℝ≥0}

def twist (f : σ → P → Cl) (φ : P → P) (ψ : Test P J') : Test P J' := fun i v => .mulLeft Cl (f i) ∘ₗ .funLeft Cl Cl φ ∘ₗ ψ i v

theorem twist_apply (f φ) (ψ : Test P J') (i v x) : twist f φ ψ i v x = f i * fun z => ψ i v x (φ z) := rfl

theorem IsTest.twist (h : IsTest ψ) {f φ} (k : IsMult f) (a : IsFn ⊥ φ) : IsTest (twist f φ ψ) := by
  obtain ⟨⟨𝕜, h⟩, 𝕜', fn⟩ := And.intro h k.isFn
  refine ⟨𝕜 ⊔ 𝕜', fun R => ?_⟩
  obtain ⟨R₁, maps⟩ := a.exists_mapsTo R
  obtain ⟨⟨R', t, h⟩, s, k⟩ := And.intro (h R₁) (k.le R)
  refine ⟨R', s + t, fun 𝕜 l => ?_⟩
  filter_upwards [h 𝕜 (le_sup_left.trans l), k, fn] with i h k fn v x m
  exact mul_mem_size (f := f i) ⟨fn.mono (le_sup_right.trans l), k⟩ ⟨(h v x m).1.comp (a.mono bot_le), fun z r => (h v x m).2 _ (maps r)⟩

theorem IsTest.sum {α : Type} [Fintype α] {φ : α → Test P J'} (h : ∀ a, IsTest (φ a)) : IsTest (∑ a, φ a) := by
  choose 𝕜 R' t h using h
  refine ⟨Finset.univ.sup 𝕜, fun R => ?_⟩
  obtain ⟨u, l⟩ := Finite.exists_le (t · R)
  refine ⟨Finset.univ.sup (R' · R), u, fun _ s => (eventually_all.2 fun a => h a R _ ((Finset.le_sup (by simp)).trans s)).mono fun i h v f m => ?_⟩
  simp only [Finset.sum_apply, LinearMap.sum_apply]
  exact sum_mem fun a _ => Sec_mono le_rfl (fun _ _ => size_mono (l a)) (h a v f (sec_anti m (Finset.le_sup (f := (R' · R)) (by simp))))

variable [Pencils Q] [Group Γ] [MulAction Γ P] [MulAction Γ H] [X : IsLamination P Γ H] {L : Label K P Γ H} [Lower L.toJets] {j : Cocycle σ P Γ} {Φ Ψ : L.End}

variable (L j Φ) in
def Acts : Prop := ∀ (j' : Cocycle σ P Γ) γ s, L.act (j' * j) γ (Φ s) = Φ (L.act j' γ s)

structure Away (L : Label K P Γ H) (S : Set Site) (F : J'.Fun) : Prop where
  sites : ∀ p, (F p).On S
  chart : ↑J'.chart.sites ⊆ S
  far : Disjoint S L.allSites

omit [Pencils Q] X [Lower L.toJets] in
theorem Away.d (h : Away L S F) : Disjoint J'.chart.sites L.chart.sites := Finset.disjoint_coe.1 (h.far.mono h.chart le_sup_right)

variable (A : Away L S F) (h : IsTest ψ) (k : Under 𝕜 L.toJets F ρ)
include h k

theorem word_value : Word L.toCuts S (value A.d ψ F) :=
  .lim atTop (fun x => .sum fun b => (Word.mat J'.chart_one ((h.reading x).mults b) A.chart).mul (.left (A.sites _))) (continuous_value _ h k) (tendsto_value _ h k)

theorem mul_value {f} (m : IsMult f) : L.mul f * value A.d ψ F = value A.d (twist f id ψ) F := LinearMap.ext fun s =>
  tendsto_nhds_unique (((Jets.continuous_mul m).tendsto _).comp (tendsto_value _ h k s)) ((tendsto_value A.d (h.twist m isFn_id) k s).congr fun x => by
    simp only [Function.comp, ← Module.End.mul_apply, FiniteJetReading.word, Finset.mul_sum, ← mul_assoc, mul_mat J'.chart_one (FiniteJetReading.mults ..) m]; rfl)

theorem push_value (γ : Γ) (s) : L.push γ (value A.d ψ F s) = value A.d (twist (fun _ => 1) (γ⁻¹ • ·) ψ) F (L.push γ s) := by
  have h' := h.twist (f := fun _ => 1) (.const 1) (X.leafAction.isFn γ⁻¹)
  refine tendsto_nhds_unique (((L.continuous_push γ).tendsto _).comp (tendsto_value _ h k s)) ((tendsto_value A.d h' k _).congr fun x => ?_)
  simp only [Function.comp, ← Module.End.mul_apply, FiniteJetReading.word, Finset.mul_sum, Finset.sum_mul]
  refine congrArg (fun Φ : L.End => Φ s) (Finset.sum_congr rfl fun b _ => ?_)
  refine ((mul_assoc ..).trans (congrArg _ (commute_push_left ((A.sites _).mono A.far.subset_compl_right) γ).eq.symm)).trans ?_
  rw [← mul_assoc, ← mul_assoc, push_mat J'.chart_one ((h.reading x).mults b) (A.far.mono A.chart le_sup_left).symm]
  congr 3; ext1 i; ext1 v; ext1 w; exact one_mul _

theorem le_value {μ} (b : Takes 𝕜 ψ ρ μ) {𝕜' τ} {s : L.Fun} (l : 𝕜 ≤ 𝕜') (w : IsWeight τ) (o : L.LeOver 𝕜' s τ) :
    L.LeOver 𝕜' (value A.d ψ F s) fun i g z => μ i z * τ i g z := by
  lamination_instances P Γ H
  exact leOver_value h _ k b (fun Z m => (Word.only (S := ∅) m).commute (word_value A h k) (by simp) (by simp) A.far) l w o

theorem bounded_value_of_takes {μ} (b : Takes 𝕜 ψ ρ μ) : IsBoundedOperator L.toCuts (fun i _ => μ i) (value A.d ψ F) := fun _ s w ⟨e, _, o⟩ =>
  ⟨congr($((Word.only (S := ∅) .univ).commute (word_value A h k) (by simp) (by simp) A.far) s).trans (congrArg _ e), _,
    le_value A h k b le_sup_left w (o.enlarge le_sup_right)⟩

theorem eventually_series {μ ν : σ → P → ℝ≥0} (b : Takes 𝕜 ψ ρ μ) (dec : j.Decays fun i (_ : H) => μ i) (keeps : j.Keeps fun i (_ : H) => ν i)
    (wν : IsWeight fun i (_ : H) => ν i) (gr : Grows fun i (_ : H) => ν i) (le : μ ≤ ν) (g : H) (R u) : ∀ᶠ Z in (𝓝 g).smallSets, MeasurableSet Z →
      ∃ Φ : L.End, (∀ s, HasSum (fun γ : Γ => L.only (γ • Z) (value A.d (twist (j γ) (γ⁻¹ • ·) ψ) F s)) (Φ s)) ∧ Word L.toCuts S Φ ∧
        IsBoundedOperator L.toCuts (fun i _ => ν i) Φ ∧ Acts L j Φ ∧ Small L.toCuts S Z (region P R) u (Φ - value A.d ψ F) := by
  classical
  lamination_instances P Γ H
  have fn (γ : Γ) := X.leafAction.isFn γ⁻¹
  have test (γ : Γ) := h.twist (j.isMult γ) (fn γ)
  have takes (γ : Γ) : Takes 𝕜 (twist (j γ) (γ⁻¹ • ·) ψ) ρ fun i z => ‖j γ i z‖₊ * μ i (γ⁻¹ • z) := fun R =>
    let ⟨R₁, maps⟩ := (fn γ).exists_mapsTo R
    (b R₁).imp fun _ b => b.mono fun i b v f m => mul_mem_Sec (f := j γ i) ⟨(j.isFn γ i).mono bot_le, fun _ _ => le_rfl⟩
      ⟨(b v f m).1.comp ((fn γ).mono bot_le), fun z r => (b v f m).2 _ (maps r)⟩
  obtain ⟨C, c, near⟩ := exists_compact_mem_nhds g
  have small (R t) := dec.small R t (c.union L.bounded)
  have apart (γ : Γ) : ∀ᶠ Z in (𝓝 g).smallSets, γ ≠ 1 → ∀ x ∈ Z, γ⁻¹ • x ∉ Z := eventually_imp_distrib_left.2 fun n => by
    obtain ⟨U, V, a, b', d⟩ := t2_separation_nhds (show γ⁻¹ • g ≠ g from fun e => n (inv_eq_one.1 (X.free e)))
    exact (eventually_smallSets_subset.2 (inter_mem ((continuous_const_smul γ⁻¹).continuousAt.preimage_mem_nhds a) b')).mono fun Z l x m n => d.notMem_of_mem_left (l m).1 (l n).2
  filter_upwards [eventually_smallSets_subset.2 near, (eventually_cofinite.1 (small R u)).eventually_all.2 fun γ _ => apart γ] with Z sub apart mZ
  have meas (γ : Γ) := L.measurable_smul mZ γ
  let T (γ : Γ) := L.only (γ • Z) * value A.d (twist (j γ) (γ⁻¹ • ·) ψ) F
  have word (γ) : Word L.toCuts S (T γ) := (Word.only (meas γ)).mul (word_value A (test γ) k)
  have tiny (R t) : ∀ᶠ γ in cofinite, ∀ (s : L.Fun) u, L.Bdd R u s → T γ s ∈ L.ball R (t + u) := (small R t).mono fun γ l s u o => by
    by_cases! e : ∀ x ∈ L.window, x ∉ γ • Z
    · simp only [T, L.only_congr (meas γ) .empty (by simpa using e), Cuts.only_empty, zero_mul]; exact zero_mem _
    obtain ⟨x, m, n⟩ := e
    obtain ⟨R₁, b⟩ := takes γ R
    rw [Jets.mem_ball, Module.End.mul_apply, L.coe_only]
    exact Jets.In.left (bdd_value A.d (test γ) k ((b.and l).mono fun i a v f o => Sec_mono le_rfl
      (a.2 x (.inr (subset_closure m)) (.inl (sub (Set.mem_smul_set_iff_inv_smul_mem.1 n)))) (a.1 v f o)) o) (L.off_cut _) (L.norm_cut _)
  obtain ⟨Φ, sum⟩ : ∃ Φ : L.End, ∀ s, HasSum (T · s) (Φ s) := by
    have this (s : L.Fun) : Summable (T · s) := Jets.summable_iff.2 fun R t =>
      let ⟨u, b⟩ := s.exists_bdd R
      (tiny R (t - u)).mono fun γ h => sub_add_cancel t u ▸ h s u b
    exact ⟨linearMapOfTendsto (l := atTop) (∑' γ, T γ ·) (∑ γ ∈ ·, T γ) (tendsto_pi_nhds.2 fun s => by
      simpa only [LinearMap.sum_apply] using! (this s).hasSum), fun s => (this s).hasSum⟩
  have cont : Continuous Φ := by
    refine continuous_of_tendsto_nhds_zero Φ (Jets.tendsto_zero.2 fun R t => ?_)
    filter_upwards [L.ball_mem_nhds R t, (eventually_cofinite.1 (tiny R 0)).eventually_all.2 fun γ _ =>
      Jets.tendsto_zero.1 (((word γ).continuous A.far).tendsto' 0 0 (map_zero _)) R t] with s a b
    refine (sum s).tsum_eq ▸ tsum_mem (s := L.ball R t) (Jets.Bdd.isClosed.preimage Jets.continuous_coe) fun γ => by_contra fun n => n (b γ fun h => n ?_)
    simpa using h s t a
  have term (γ) {𝕜' τ ν'} {s : L.Fun} (w : IsWeight τ) (o : L.LeOver 𝕜' s τ)
      (l : ∀ᶠ i in σ.𝒰, ∀ x ∈ γ • Z ∩ L.window, ∀ z, ‖j γ i z‖₊ * μ i (γ⁻¹ • z) ≤ (ν' : σ → H → P → ℝ≥0) i x z) : L.LeOver (𝕜 ⊔ 𝕜') (T γ s) (ν' * τ) :=
    (le_value A (test γ) k (takes γ) le_sup_left w (o.enlarge le_sup_right)).only (meas γ) fun _ => l.mono fun _ l x m z _ => mul_le_mul_left (l x m z) _
  have top (γ : Γ) : ∀ᶠ i in σ.𝒰, ∀ z, ‖j γ i z‖₊ * μ i (γ⁻¹ • z) ≤ ν i z := (keeps γ).mono fun i e z => (mul_le_mul_right (le i _) _).trans (e g z).le
  have whole (γ s) : L.only .univ (T γ s) = T γ s := (L.only_only .univ (meas γ) _).trans (by rw [Set.univ_inter]; rfl)
  refine ⟨Φ, sum, .lim atTop (Ψ := (∑ γ ∈ ·, T γ)) (fun _ => .sum word) cont fun s => by simpa only [LinearMap.sum_apply] using! sum s,
    fun τ s w ⟨_, _, o⟩ => (sum s).tsum_eq ▸ Cuts.le_tsum (whole · s) fun γ => term γ w o ((top γ).mono fun _ l _ _ => l), fun j' δ s => ?_, ?_⟩
  · refine ((sum s).map _ (L.continuous_act δ)).unique (((Equiv.mulLeft δ).hasSum_iff.2 (sum _)).congr_fun fun γ => ?_)
    have t' := (test γ).twist (f := fun _ => 1) (.const 1) (fn δ)
    simp only [Function.comp, T, Module.End.mul_apply, Equiv.coe_mulLeft]
    rw [L.act_only δ (meas γ), mul_smul, L.act_eq, push_value A (test γ) k, L.act_eq, ← Module.End.mul_apply (value ..) (L.mul _),
      ← ((Word.fn (S := ∅) (j'.isMult δ)).commute (word_value A (test _) k) (by simp) (by simp) A.far).eq,
      show L.mul ((j' * j) δ) = _ from L.mul_mul (j'.isMult δ) (j.isMult δ), Module.End.mul_apply, ← Module.End.mul_apply (L.mul (j δ)), mul_value A t' k (j.isMult δ)]
    refine congrArg (fun ψ => L.only _ (L.mul _ (value A.d ψ F _))) ?_
    ext; simp [twist_apply, j.mul, mul_smul, mul_assoc]
  have word' : Word L.toCuts S Φ := .lim atTop (Ψ := (∑ γ ∈ ·, T γ)) (fun _ => .sum word) cont fun s => by simpa only [LinearMap.sum_apply] using! sum s
  refine ⟨word'.sub (word_value A h k), fun i x z => if x ∈ Z ∧ z ∈ region P R then size u i ⊓ ν i z else ν i z,
    ⟨fun _ _ _ => ⟨{Z}, by simpa, fun x _ y _ e => by simp [e Z (by simp)]⟩, fun R' x => (wν.le R' x).imp fun _ l => l.mono fun _ l z r => le_trans (by split <;> simp) (l z r)⟩,
    gr.mono (.of_forall fun _ _ _ => by split <;> simp), fun τ s w o => ?_, .of_forall fun _ x a z b => by simp [a, b]⟩
  have main := bounded_value_of_takes A h k b w o
  have one : T 1 s = L.only Z (value A.d ψ F s) := by
    simp only [T, one_smul]; exact congrArg (fun ψ => L.only Z (value A.d ψ F s)) (by ext; simp [twist_apply, j.one])
  rw [show (Φ - value A.d ψ F) s = Φ s - T 1 s - L.only Zᶜ (value A.d ψ F s) by
    rw [one, sub_sub, ← LinearMap.add_apply, ← L.only_union mZ mZ.compl disjoint_compl_right, Set.union_compl_self, main.1]; rfl]
  refine .sub ?_ (main.only mZ.compl fun _ => .of_forall fun i x m z _ => mul_le_mul_left (by simpa [show x ∉ Z from m.1] using le i z) _)
  rw [← (hasSum_ite_sub_hasSum (sum s) 1).tsum_eq]
  obtain ⟨𝕜', o⟩ := o.2
  refine Cuts.le_tsum (𝕜 := 𝕜 ⊔ 𝕜') (fun γ => by split <;> simp only [map_zero, whole]) fun γ => ?_
  split_ifs with n; exacts [.zero, term γ w o (by
    by_cases l : ∀ᶠ i in σ.𝒰, ∀ x ∈ C ∪ closure L.window, γ⁻¹ • x ∈ C ∪ closure L.window → ∀ z ∈ region P R, j.translate γ (fun i (_ : H) => μ i) i x z ≤ size u i
    · filter_upwards [l, top γ] with i l top x m z
      split_ifs with e
      exacts [le_inf (l x (.inl (sub e.1)) (.inl (sub (Set.mem_smul_set_iff_inv_smul_mem.1 m.1))) z e.2) (top z), top z]
    · exact (top γ).mono fun i top x m z => (top z).trans (ite_eq_right fun e => apart γ l n x e.1 (Set.mem_smul_set_iff_inv_smul_mem.1 m.1)).ge)]

end

end SteinbergForms.Factor.Forms
