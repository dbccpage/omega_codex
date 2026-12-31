import Gln.GaussianModel.SteinbergForms.ConstantLabels.GaussianModel.RegisterDigitCharts
import Gln.GaussianModel.Ramanujan.Gaussian.Models
import Gln.GaussianModel.Foundations.Statement.Codes

noncomputable section

namespace SteinbergForms.Labels

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass RamanujanBound RamanujanBound.Gauss Filter Topology MeasureTheory ProbabilityTheory

variable {K : Lin} [Tensor K] {A α : Type} [Fintype A] [MeasurableSpace A]

variable (A) in
def weights (c : ℕ) (T : Finset (ℕ × ℕ)) : ℕ × ℕ →₀ ℝ := √(bits A / c) • ones T

theorem weights_sigma {E : Type} [Fintype E] [DecidableEq E] {n : E → ℕ} (t : (Σ k, Fin (n k)) ↪ ℕ × ℕ) (s : Finset E) (c) :
    weights A c ((s.sigma fun _ => .univ).map t) = .embDomain t (Finsupp.equivFunOnFinite.symm fun p => √(bits A / c) * if p.1 ∈ s then 1 else 0) := by
  ext i
  by_cases m : i ∈ Set.range t
  · obtain ⟨p, rfl⟩ := m; simp [weights, ones_apply]
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ m, weights, Finsupp.smul_apply, ones_of_notMem fun h => m ((Finset.mem_map.1 h).imp fun _ => And.right), smul_zero]

variable (K A) in
structure Flags where
  q : Gate (ℕ × ℕ) A → (ℕ × ℕ →₀ ℝ) → GaussianFoundations.Flag (K.Sub Unit)
  site : ℕ × ℕ ↪ Site
  law (γ c) : (q γ c).law = gaussianReal 0 (c.sum fun _ a => a ^ 2).toNNReal
  pair (γ c c') : (q γ c).pair (q γ c') = c.sum fun i a => a * c' i
  on {γ : Gate _ A} {c T} : GateOn T γ.1 → ↑c.support ⊆ T → (q γ c).In (On (site '' T) ·)
  near (c) (r r' : Gate _ A × _) : (q r.1 (weights A c r.2)).d2 (q r'.1 (weights A c r'.2)) ^ 2 ≤ 2 * (infoDist (reading r) (reading r') / c)

theorem exists_flag_in {F : SubField K} {y : GaussianFoundations.Flag (K.Sub Unit)} (h : y.In (F ·)) : ∃ z : GaussianFoundations.Flag (F.lin.Sub Unit), z.map (.ofEmb F.incl.toEmb) = y := by
  choose Y e using fun t => F.exists_incl (h t)
  have r (t) : rk (Y t) = rk (y t) := by rw [← e]; exact (Emb.rk_eq ..).symm
  exact ⟨.ofVar (P := y.law) (X := fun x => x) Y (fun s t l => F.incl.toEmb.le_iff.1 ((e t).trans_le ((y.antitone l).trans (e s).ge))) y.memLp (by simp)
    (fun t => by rw [r]; exact y.law_Ici t), by ext1 t; exact e t⟩

theorem nonempty_flags (L : Lin) [World L] [HasReadings L] (ℓ : ℕ) [Fact (1 < ℓ)] : Nonempty (Flags (Integers.constants L).lin (Fin ℓ)) := by
  obtain ⟨R, near⟩ := HasReadings.sited (L := L) ℓ (ℕ × ℕ)
  choose q e using fun γ c => exists_flag_in (F := Integers.constants L) (y := R.gate γ⁻¹ • R.q c) fun t => show Neutral _ by simpa using R.neutral_q c t
  have i := Flag.Map.isEmb_ofEmb (ι := Unit) (Integers.constants L).incl.toEmb
  refine ⟨q, R.site, fun γ c => ?_, fun γ c c' => by rw [← i.pair, e, e, Aut.pair_smul, R.pair_q], fun {γ c T} g l t => ?_, fun c r r' => ?_⟩
  · rw [← i.law, e, Aut.law_smul, R.law_q]
  · refine (Integers.constants L).incl.on_iff.1 (congr(On _ ($(e γ c) t)).mpr ?_)
    exact Aut.on_smul (R.on_gate (γ := γ⁻¹) g.inv) (On.mono (R.on_q c t) (Set.image_mono l))
  have reads (r : Gate (ℕ × ℕ) (Fin ℓ) × _) : Reads (reading r) r.2.card := (Reads.digits _).gate _
  have flag (r : Gate (ℕ × ℕ) (Fin ℓ) × _) : R.gate r.1⁻¹ • R.q (weights (Fin ℓ) c r.2) = √(bits (Fin ℓ) / c) • R.flag (reading r) := by
    rw [weights, R.q_smul _ (by positivity), R.flag_eq (γ := r.1) (T := r.2) (k := reading r) fun _ _ => restrict_eq_iff_eqOn, smul_comm]
  have := bits_pos (Fin ℓ)
  rw [← i.d2, e, e, flag, flag, Flag.d2_smul _ _ (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  grw [pow_le_pow_left₀ (Flag.d2_nonneg ..) (near (reads r) (reads r')), add_sq_le]
  simp only [Real.sq_sqrt (condEntropy_nonneg (reads _).finitary (reads _).finitary), infoDist]; exact le_of_eq (by ring)

variable [Complete K]

theorem exists_gaussian_limit {y : ℕ → GaussianFoundations.Flag (K.Sub Unit)} {v : ℕ → ℝ} {V : ℝ} (law : ∀ c, (y c).law = gaussianReal 0 (v c).toNNReal)
    (lim : Tendsto v (hyperfilter ℕ) (𝓝 V)) :
    ∃ w, Flag.UnifSq (hyperfilter ℕ) y ∧ (flagLim (hyperfilter ℕ) fun _ => K).Tends y w ∧ w.law = gaussianReal 0 V.toNNReal := by
  have sq (v : ℝ) : (√v ^ 2).toNNReal = v.toNNReal := by ext; simp [Real.sq_sqrt']
  have U : Flag.UnifSq (hyperfilter ℕ) y := fun ε pos => (exists_tail (√V ^ 2 + 1) pos).imp fun R h =>
    ((lim.sqrt.pow 2).eventually_le_const (lt_add_one _)).mono fun c l => by simpa only [Flag.sqTail, law, sq] using h.2 _ l
  obtain ⟨w, t⟩ := exists_tends (K := fun _ => K) U
  refine ⟨w, U, t, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => tendsto_nhds_unique (t.integral U f.continuous ‖f‖ fun x =>
    (f.norm_coe_le_norm _).trans (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_left (by positivity)))) ?_⟩
  have e (v : ℝ) : ∫ x, f x ∂gaussianReal 0 v.toNNReal = ∫ x, f (√v * x) ∂gaussianReal 0 1 := by
    rw [← integral_map (φ := (√v * ·)) (f := f) (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, mul_zero, mul_one, ← sq, Real.toNNReal_of_nonneg]
  simp only [law, e]
  exact ((continuous_of_dominated (μ := gaussianReal 0 1) (F := fun v x => f (√v * x)) (fun _ => by fun_prop) (fun _ => .of_forall fun _ => f.norm_coe_le_norm _)
    (integrable_const _) (.of_forall fun _ => by fun_prop)).tendsto V).comp lim

namespace Flags

variable [Nontrivial A] [MeasurableSingletonClass A] (B : Flags K A) {k : (ℕ → A) → α}

def IsFlagOfFunction (k : (ℕ → A) → α) (y : GaussianFoundations.Flag ((FieldUltrapower (hyperfilter ℕ) K).Sub Unit)) : Prop := ∃ r : Coding A, Codes r k ∧
  let z (c) := B.q (r c).1 (weights A c (r c).2); Flag.UnifSq (hyperfilter ℕ) z ∧ (flagLim (hyperfilter ℕ) fun _ => K).Tends z y

variable {B} in
theorem IsFlagOfFunction.unique {y z} (h : B.IsFlagOfFunction k y) (h' : B.IsFlagOfFunction k z) (f : Finitary k) : y = z := by
  obtain ⟨⟨r, h, U, t⟩, r', h', U', t'⟩ := And.intro h h'
  have lim := (((t.norm U).pow 2).sub ((t.pair t' U U').const_mul 2)).add ((t'.norm U').pow 2)
  simp only [← Flag.d2_sq] at lim
  rw [← Flag.d2_eq_zero, ← sq_nonpos_iff]
  refine le_of_forall_gt_imp_ge_of_dense fun ε pos => le_of_tendsto lim (Nat.hyperfilter_le_atTop ((h.near h' f (half_pos pos)).mono fun c l => ?_))
  exact (B.near ..).trans (by linarith [div_le_of_le_mul₀ c.cast_nonneg (half_pos pos).le l])

variable [AddCommGroup A] {σ E : Type} [Fintype σ] [DecidableEq σ] [Fintype E]

theorem exists_frame (j : σ ↪ ℕ) {e : E → Inc (σ → A)} (h : IsFrame e ⊤) : ∃ u : Label (FieldUltrapower (hyperfilter ℕ) K) (E → ℝ), u.law = normal (e · |>.H) ∧
    ∀ (s : Finset E) {α : Type} (k : _ → α), Builds (e '' s) (.of k) → ∃ y, B.IsFlagOfFunction (fun x => k fun i => x (j i)) y ∧ HasWeight u y (∑ i ∈ s, · i) ∧
      y.In (On (B.site '' Prod.snd ⁻¹' .range j) ·) := by
  classical
  obtain ⟨γ, t, on, mem, codes⟩ := exists_codes j h
  let a (ξ : E → ℝ) (c : ℕ) := Finsupp.embDomain (t c) (Finsupp.equivFunOnFinite.symm fun p => √(bits A / c) * ξ p.1)
  have lim (ξ η) : Tendsto (fun c => (a ξ c).sum fun i x => x * a η c i) (hyperfilter ℕ) (𝓝 (∑ k, (e k).H * (ξ k * η k))) := by
    refine ((tendsto_finsetSum _ fun k _ => (tendsto_digits A (e k)).mul_const _).mono_left Nat.hyperfilter_le_atTop).congr fun c => ?_
    simp only [a, Finsupp.sum_embDomain]
    have e := Real.mul_self_sqrt (div_nonneg (bits_pos A).le c.cast_nonneg)
    generalize √(bits A / c) = r at e
    simp [Finsupp.sum_fintype, Fintype.sum_sigma, ← e, mul_comm, mul_left_comm, mul_assoc]
  choose q U tends law using fun ξ => exists_gaussian_limit (y := fun c => B.q (γ c) (a ξ c)) (fun c => by simp only [B.law, Finsupp.sum, sq]) (lim ξ ξ)
  have pair (ξ η) : (q ξ).pair (q η) = ∑ k, (e k).H * (ξ k * η k) :=
    tendsto_nhds_unique ((tends ξ).pair (tends η) (U ξ) (U η)) (by simpa only [B.pair] using lim ξ η)
  obtain ⟨u, w⟩ := exists_grading (q := q) (Flag.additive_of_pair (by simp [pair, mul_add, Finset.sum_add_distrib])) fun c p ξ => by
    have e (η) : (q η).pair (q (c • ξ)) = c * (q η).pair (q ξ) := by simp [pair, Finset.mul_sum, mul_left_comm]
    refine Flag.eq_of_le_pair ?_
    rw [← Flag.pair_self, ← Flag.pair_self, Flag.pair_smul_right _ _ p, Flag.pair_smul_right _ _ p, Flag.pair_smul_left _ _ p, e, Flag.pair_comm, e]; linarith
  refine ⟨u, law_eq_normal w (fun _ => Inc.H_nonneg _) (by simpa only [sq] using law), fun s α k b => ⟨q fun i => if i ∈ s then 1 else 0,
    ⟨_, codes s k b, ?_⟩, by simpa [dotProduct] using w fun i => if i ∈ s then 1 else 0, ?_⟩⟩
  · simp only [weights_sigma]; exact ⟨U fun i => if i ∈ s then 1 else 0, tends fun i => if i ∈ s then 1 else 0⟩
  obtain ⟨Y, rel, near⟩ := tends fun i => if i ∈ s then 1 else 0
  refine near.isIn (On.closed _ _) fun r => ?_
  rw [← show ulim _ _ = _ from rel r]
  exact on_ultralimit (.of_forall fun c => B.on (on c) (fun i m => by obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 m; exact mem c p) r)

include B in
theorem nonempty_productModel : Nonempty (ProductModel (FieldUltrapower (hyperfilter ℕ) K) fun _ : σ => A) := by
  classical
  have j : σ ↪ ℕ := (Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding
  have fin (P : Var (σ → A)) : Finitary fun x : ℕ → A => P.val fun i => x (j i) := ((Reads.of_digits (register_comp j).eq_iff).finitary).map P.val
  have on (P : Var (σ → A)) {I} (d : DependsOn P.val I) : ∃ y, B.IsFlagOfFunction (fun x => P.val fun i => x (j i)) y ∧ y.In (On (⋃ i ∈ I, B.site '' Prod.snd ⁻¹' {j i}) ·) := by
    have : Nonempty P.Val := ⟨P.val 0⟩
    obtain ⟨k, e⟩ := dependsOn_iff_exists_comp.1 d
    obtain ⟨u, -, h⟩ := B.exists_frame (.trans (.subtype (· ∈ I)) j) ((IsFrame.single (.of k)).extend le_top)
    obtain ⟨y, o, -, on⟩ := h {.inl ()} k (by simpa using .single _)
    refine ⟨y, by rw [e]; exact o, fun t => On.mono (on t) ?_⟩
    rintro _ ⟨p, ⟨i, e⟩, rfl⟩; exact Set.mem_biUnion i.2 ⟨p, e.symm, rfl⟩
  choose y o _ using fun P => on P (dependsOn_univ _)
  refine ⟨⟨y, fun {κ _ P n} c => ?_⟩, fun i => B.site '' Prod.snd ⁻¹' {j i}, fun _ => (Set.to_countable _).image _,
    fun _ _ ne => Set.disjoint_image_of_injective B.site.injective ((Set.disjoint_singleton.2 (j.injective.ne ne)).preimage _),
    fun {P I} d => let ⟨z, a, b⟩ := on P d; (a.unique (o P) (fin P) ▸ b :)⟩
  obtain ⟨u, law, h⟩ := B.exists_frame j (c.isFrame.extend le_top)
  refine ⟨u.map fun x i => x (.inl i), by simp [law, map_normal _ Sum.inl_injective, Inc.H, c.le], fun m l => .map (by fun_prop) ?_⟩
  obtain ⟨z, a, w, -⟩ := h (.map .inl {e | e.2.1 < m e.1}) (⨆ ν, P ν (m ν)).val (by simpa [Set.image_image] using c.builds l)
  simpa only [Finset.sum_map, a.unique (o _) (fin _), coe_inl] using w

end Flags

theorem uniform_mod (a b : ℕ) [NeZero b] {X : Type} [Fintype X] (h : a = Fintype.card X * b) : ∃ f : Fin a → X, Entropy.Uniform f :=
  let e : Fin a ≃ X × Fin b := Fintype.equivOfCardEq (by simpa)
  ⟨fun x => (e x).1, fun g => (Entropy.uniform_equiv e fun p => g p.1).trans (Entropy.uniform_fst g)⟩

instance isGaussian (L : Lin) [World L] [HasReadings L] : RamanujanBound.IsGaussian (FieldUltrapower (hyperfilter ℕ) (Integers.constants L).lin) where
  product {ι} _ _ Ω _ _ := by
    obtain ⟨ℓ, big, dvd⟩ : ∃ ℓ > 1, ∀ i, Fintype.card (Ω i) ∣ ℓ := ⟨2 * Fintype.card (∀ i, Ω i), by have := Fintype.card_pos (α := ∀ i, Ω i); omega,
      fun i => .mul_left (by rw [Fintype.card_pi]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _⟩
    have := Fact.mk big; have : NeZero ℓ := ⟨by omega⟩
    obtain ⟨M⟩ := (nonempty_flags L ℓ).some.nonempty_productModel (σ := ι)
    choose f u using fun i => let ⟨b, e⟩ := dvd i; have : NeZero b := ⟨by rintro rfl; omega⟩; show ∃ f : Fin ℓ → Ω i, Entropy.Uniform f from uniform_mod ℓ b e
    refine ⟨M.toModel.push (f := fun x i => f i (x i)) (Entropy.uniform_iff.2 fun y => ?_), M.sites, M.countable, M.disjoint,
      fun d => M.on_flag fun x y e => (Var.val_comap _).2 (d fun i m => by rw [e i m])⟩
    simp only [funext_iff]; rw [Entropy.probability_pi_eq_prod fun i x => f i x = y i]; simp [Entropy.uniform_iff.1 (u _)]

end SteinbergForms.Labels
