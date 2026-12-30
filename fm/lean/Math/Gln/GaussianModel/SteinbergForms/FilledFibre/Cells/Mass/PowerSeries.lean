import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.ConvergentDualBases

noncomputable section
namespace SteinbergForms.Filling.Cells.Mass
open SteinbergRankThree.Half Set MvPolynomial SteinbergForms.Local
open Filter hiding map
open SteinbergForms.Leaf (toC norm_toC)
open SteinbergRankThree.Datum (ℓ)
open scoped Topology

variable [SteinbergRankThree.Datum] {T ι μ κ ν : Type} [Fintype κ] [Fintype ι] [Fintype ν] {B K L : ℝ} {𝕜 : Coef}

omit [SteinbergRankThree.Datum] in
theorem le_mul_of_gt {x : ℝ} (p : 0 < K) (h : ∀ A > B, x ≤ K * A) : x ≤ K * B :=
  (div_le_iff₀' p).1 (le_of_forall_gt_imp_ge_of_dense fun A l => (div_le_iff₀' p).2 (h A l))

omit [SteinbergRankThree.Datum] in
theorem tendsto_half (L : ℝ) : Tendsto (fun n : ℕ => L / 2 ^ n) atTop (𝓝 0) := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop L

theorem isComplete_coef (𝕜 : Coef) : IsComplete (𝕜 : Set Cl) :=
  have : Module.Finite ℚ_[ℓ] 𝕜.field.toSubalgebra.toSubmodule := 𝕜.finite
  𝕜.field.toSubalgebra.toSubmodule.complete_of_finiteDimensional

theorem exists_lim {x : ℕ → Cl} (m : ∀ n, x n ∈ 𝕜) (h : ∀ n, ‖x (n + 1) - x n‖ ≤ L / 2 ^ n) : ∃ a ∈ 𝕜, ∀ n, ‖x n - a‖ ≤ L / 2 ^ n := by
  have p : 0 ≤ L := by simpa using (norm_nonneg _).trans (h 0)
  obtain ⟨a, m, t⟩ := cauchySeq_tendsto_of_isComplete (isComplete_coef 𝕜) m
    (cauchySeq_of_le_geometric_two (C := L * 2) fun n => by simpa [dist_eq_norm'] using h n)
  refine ⟨a, m, fun n => le_of_tendsto (t.const_sub _).norm ((eventually_ge_atTop n).mono fun k l => ?_)⟩
  induction k, l using Nat.le_induction with
  | base => rw [sub_self, norm_zero]; positivity
  | succ k l i => exact near_trans i (by rw [norm_sub_rev]; exact (h k).trans (by gcongr; exact one_le_two))

theorem eval_power (x : ι → Cl) (J) : eval x (monomial J 1) = power x J := by simp [eval_monomial, power]

theorem norm_power (x : ι → Cl) (J) : ‖power x J‖ = power (‖x ·‖) J := by simp [power]

theorem power_apply (Z : ι → T → Cl) (J z) : power Z J z = power (Z · z) J := by simp [power]

omit [SteinbergRankThree.Datum] in
theorem power_nonneg {r : ι → ℝ} (p : ∀ i, 0 ≤ r i) (J) : 0 ≤ power r J := Finset.prod_nonneg fun i _ => pow_nonneg (p i) _

omit [SteinbergRankThree.Datum] in
theorem power_mono {r s : ι → ℝ} (p : ∀ i, 0 ≤ r i) (l : ∀ i, r i ≤ s i) (J) : power r J ≤ power s J := by
  unfold power; gcongr; exacts [fun i _ => pow_nonneg (p i) _, p _, l _]

omit [SteinbergRankThree.Datum] in
theorem power_le_one {r : ι → ℝ} (p : ∀ i, 0 ≤ r i) (l : ∀ i, r i ≤ 1) (J) : power r J ≤ 1 := (power_mono p l J).trans (by simp [power])

theorem norm_power_le {x : ι → Cl} (l : ∀ i, ‖x i‖ ≤ 1) (J) : ‖power x J‖ ≤ 1 := norm_power x J ▸ power_le_one (by simp) l J

theorem cauchy {f : MvPolynomial ι Cl} {r : ι → ℝ} (p : ∀ i, 0 < r i) (h : ∀ ζ : ι → Cl, (∀ i, ‖ζ i‖ ≤ r i) → ‖eval ζ f‖ ≤ B) (J) : ‖f.coeff J‖ * power r J ≤ B := by
  refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (f := fun t => ‖f.coeff J‖ * power (t * r ·) J)
    ((Continuous.tendsto' (by unfold power; fun_prop) 1 _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with t o
  choose z a b using fun i => exists_norm_btwn Cl (mul_pos o.1 (p i)) (mul_lt_of_lt_one_left (p i) o.2)
  have := Small.coeff (f := aeval (fun j => C (z j) * X j) f) (fun x m => by
    rw [Residue.eval_aeval]; exact h _ fun i => by grw [map_mul, eval_C, eval_X, norm_mul, m i, mul_one, b]) J
  rw [Residue.coeff_rescale, mul_comm, norm_mul, ← power, norm_power] at this
  exact le_trans (by gcongr; exact power_mono (fun i => (mul_pos o.1 (p i)).le) (fun i => (a i).le) J) this

variable {P : Set T} {v : μ → T → Cl}

theorem exists_of_polysIn {s f} (h : f ∈ polysIn v s) : ∃ F : MvPolynomial μ s.1.field, ∀ z, aeval (v · z) F = f z := by
  obtain ⟨F, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval s.1.field v).le (Algebra.adjoin_mono (image_subset_range ..) h)
  exact ⟨F, fun z => (comp_aeval_apply v (Pi.evalAlgHom s.1.field _ z) F).symm⟩

theorem monomial_eq_smul (d : μ →₀ ℕ) (c : Cl) : monomial d c = c • monomial d (1 : Cl) := by simp [smul_monomial]

omit [SteinbergRankThree.Datum] in
theorem exists_section {k V W : Type} [Field k] [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W] (G : Submodule k (V × W)) :
    ∃ φ : V →ₗ[k] W, ∀ v, (∃ w, (v, w) ∈ G) → (v, φ v) ∈ G := by
  let π := LinearMap.fst k V W ∘ₗ G.subtype
  obtain ⟨σ, e⟩ := π.rangeRestrict.exists_rightInverse_of_surjective π.range_rangeRestrict
  obtain ⟨τ, rfl⟩ := σ.exists_extend
  refine ⟨LinearMap.snd k V W ∘ₗ G.subtype ∘ₗ τ, fun v ⟨w, m⟩ => ?_⟩
  have e : (τ v).1.1 = v := congr(($e ⟨v, ⟨_, m⟩, rfl⟩).1)
  exact (show (τ v).1 = (v, (τ v).1.2) from Prod.ext e rfl) ▸ (τ v).2

theorem exists_extend (c : MvPolynomial μ Cl →ₗ[Cl] Cl) (K₀ : 0 < K) (h : ∀ F, ∀ B > 0, (∀ z ∈ P, ‖eval (v · z) F‖ ≤ B) → ‖c F‖ ≤ K * B) (m : ∀ d, c (monomial d 1) ∈ 𝕜) :
    ∃ φ : (T → Cl) →ₗ[Cl] Cl, ∀ f ∈ regular P v, ∀ F, ∀ B > 0, (∀ z ∈ P, ‖eval (v · z) F - f z‖ ≤ B) → ‖c F - φ f‖ ≤ K * B := by
  let G : Submodule Cl ((T → Cl) × Cl) :=
    { carrier := {p | ∀ ε > 0, ∃ F, (∀ z ∈ P, ‖eval (v · z) F - p.1 z‖ ≤ ε) ∧ ‖c F - p.2‖ ≤ K * ε}
      zero_mem' ε p := ⟨0, by simp [p.le, K₀]⟩
      add_mem' a b ε p := let ⟨F, a, x⟩ := a ε p; let ⟨G, b, y⟩ := b ε p
        ⟨F + G, fun z m => by simpa [add_sub_add_comm] using add_le (a z m) (b z m), by simpa [add_sub_add_comm] using add_le x y⟩
      smul_mem' t q a ε p := by
        obtain ⟨δ, p, l⟩ := exists_pos_mul_lt p ‖t‖
        obtain ⟨F, a, x⟩ := a δ p
        refine ⟨t • F, fun z m => ?_, ?_⟩
        · grw [smul_eval, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, a z m, l]
        · grw [map_smul, Prod.smul_snd, ← smul_sub, norm_smul, x, mul_left_comm, l] }
  have diff {f : T → Cl} {F F' B} (p : 0 < B) (a : ∀ z ∈ P, ‖eval (v · z) F - f z‖ ≤ B) (b : ∀ z ∈ P, ‖eval (v · z) F' - f z‖ ≤ B) : ‖c F - c F'‖ ≤ K * B :=
    map_sub c F F' ▸ h _ B p fun z m => by simpa using sub_le (a z m) (b z m)
  obtain ⟨φ, e⟩ := exists_section G
  refine ⟨φ, fun f r F B p a => ?_⟩
  suffices ∃ a, (f, a) ∈ G by
    obtain ⟨F', b, l⟩ := e f this B p
    exact near_trans (diff p a b) l
  obtain ⟨s, le, r⟩ := ((eventually_ge_atTop (𝕜, ∅)).and r).exists
  choose g k l using fun n : ℕ => r.2 (1 / 2 ^ n) (by positivity)
  choose F E using fun n => exists_of_polysIn (k n)
  simp only [← E, aeval_def, ← eval_map] at l
  obtain ⟨a, -, t⟩ := exists_lim (𝕜 := s.1) (L := K) (x := fun n => c (map (algebraMap _ Cl) (F n))) (fun n => by
    induction F n using MvPolynomial.induction_on' with
    | add _ _ a b => simp only [map_add]; exact add_mem a b
    | monomial d t => rw [map_monomial, monomial_eq_smul, map_smul]; exact mul_mem (s := s.1) t.2 (le.1 (m d))) fun n =>
      (diff (by positivity) (fun z m => (l _ z m).trans (by gcongr <;> simp)) (l n)).trans (mul_one_div ..).le
  refine ⟨a, fun ε p => ?_⟩
  obtain ⟨n, o⟩ := ((tendsto_half 1).eventually_le_const p).exists
  exact ⟨_, fun z m => (l n z m).trans o, (t n).trans (by grw [← o, mul_one_div])⟩

structure Covers (e : ι ⊕ κ → (μ → Cl) → Cl) (P : Set T) (v : μ → T → Cl) (Z : ι → T → Cl) (D : ℝ → ℝ) : Prop where
  mem : ∀ z ∈ P, (v · z) ∈ cube μ
  le : ∀ z ∈ P, (Z · z) ∈ cube ι
  zero : ∀ z ∈ P, ∀ j, shift e (Z · z) j (v · z) = 0
  poly (i) : ∃ F, ∀ x, e (.inl i) x = eval x F
  pos : ∀ r > 0, 0 < D r
  low (f) : ∀ r > 0, ∀ ζ ∈ cube ι, ∀ B > 0, (∀ z ∈ P, (∀ i, ‖Z i z - ζ i‖ ≤ r) → ‖eval (v · z) f‖ ≤ B) → Low (thin (shift e ζ) (D r)) (shift e ζ) B f

namespace Jets
variable {e : ι ⊕ κ → (μ → Cl) → Cl} {K D : ℝ → ℝ} {g : ℕ → ν → MvPolynomial μ Cl →ₗ[Cl] MvPolynomial ι Cl} {β : ν → (ι → Cl) → (μ → Cl) → Cl} {Z : ι → T → Cl}
  {c : ν → (ι →₀ ℕ) → (T → Cl) →ₗ[Cl] Cl} {f : T → Cl} (h : Jets e L K g β) (V : Covers e P v Z D)

variable (P v g c) in
def Limit : Prop := ∀ ε > 0, ∃ δ ∈ Ioc 0 ε, ∀ f ∈ regular P v, ∀ F, (∀ z ∈ P, ‖eval (v · z) F - f z‖ ≤ δ) → ∀ᶠ n in atTop, ∀ a J, ‖(g n a F).coeff J - c a J f‖ ≤ ε

theorem exists_near (m : f ∈ regular P v) (p : 0 < B) : ∃ F, ∀ z ∈ P, ‖eval (v · z) F - f z‖ ≤ B :=
  let ⟨_, m, k⟩ := (regular.closed m).2 B p; let ⟨F, e⟩ := exists_of_mem_ring m; ⟨F, fun z m => e z ▸ k z m⟩

include h V

theorem coeff_le {F ε} {r : ι → ℝ} (p : 0 < ε) (o : ∀ i, r i ∈ Icc ε 1) (B₀ : 0 < B) (l : ∀ z ∈ P, (∀ i, ‖Z i z‖ ≤ r i) → ‖eval (v · z) F‖ ≤ B) :
    ∀ᶠ n in atTop, ∀ a J, ‖(g n a F).coeff J‖ * power r J ≤ max 1 (K (D ε)) * B := by
  obtain ⟨N, s⟩ := (eventually_small F).exists
  filter_upwards [h.le N _ (V.pos ε p) B B₀] with n k a
  refine cauchy (fun i => p.trans_le (o i).1) fun ζ b => ?_
  have m (i) := (b i).trans (o i).2
  grw [k F s ζ m (V.low F ε p ζ m B B₀ fun z m d => l z m fun i => le_of_near ((d i).trans (o i).1) (b i)), ← le_max_right]

theorem exists_limit (m : ∀ n a d J, (g n a (monomial d 1)).coeff J ∈ 𝕜) : ∃ c, Limit P v g c ∧
    ∀ F N, Small (cube μ) N F → ∀ a J n, ‖(g n a F).coeff J - c a J fun z => eval (v · z) F‖ ≤ L * N / 2 ^ n := by
  have lim (F a J N) (s : Small (cube μ) N F) : ∃ x, ∀ n, ‖(g n a F).coeff J - x‖ ≤ L * N / 2 ^ n := by
    obtain ⟨k, l, o⟩ := ((eventually_ge_atTop 𝕜).and (F.support.eventually_all.2 fun d _ => Coef.eventually_mem (F.coeff d))).exists
    refine (exists_lim (𝕜 := k) (fun n => ?_) fun n => by simpa using (h.step s a n).coeff J).imp fun _ => And.right
    rw [F.as_sum, map_sum, coeff_sum]
    exact sum_mem fun d i => by rw [monomial_eq_smul, map_smul, coeff_smul]; exact mul_mem (o d i) (l (m ..))
  have t {x : ℕ → Cl} {y L} (k : ∀ n, ‖x n - y‖ ≤ L / 2 ^ n) : Tendsto x atTop (𝓝 y) := tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm k (tendsto_half L))
  have (a : ν) (J) : ∃ c : MvPolynomial μ Cl →ₗ[Cl] Cl, ∀ F, Tendsto (fun n => (g n a F).coeff J) atTop (𝓝 (c F)) := by
    choose c k using fun F => (eventually_small F).exists.elim fun N s => (lim F a J N s).imp fun _ => t
    exact ⟨linearMapOfTendsto c (fun n => lcoeff Cl J ∘ₗ g n a) (tendsto_pi_nhds.2 k), k⟩
  choose c k using this
  have K₁ := le_max_left 1 (K (D 1))
  choose φ l using fun a J => exists_extend (P := P) (v := v) (c a J) (one_pos.trans_le K₁) (fun F B p l => le_of_tendsto (k a J F).norm <|
    (h.coeff_le V (r := 1) one_pos (by simp) p fun z m _ => l z m).mono fun n b => by simpa [power] using b a J)
    fun d => (isComplete_coef 𝕜).isClosed.mem_of_tendsto (k a J _) (.of_forall (m · a d J))
  have rate (F N) (s : Small (cube μ) N F) (a J) : ∀ n, ‖(g n a F).coeff J - c a J F‖ ≤ L * N / 2 ^ n :=
    let ⟨_, b⟩ := lim F a J N s; tendsto_nhds_unique (t b) (k a J F) ▸ b
  refine ⟨φ, fun ε p => ⟨ε / max 1 (K (D 1)), ⟨by positivity, div_le_self p.le K₁⟩, fun f r F b => ?_⟩, fun F N s a J => ?_⟩
  · obtain ⟨N, s⟩ := (eventually_small F).exists
    filter_upwards [(tendsto_half (L * N)).eventually_le_const p] with n o a J
    exact near_trans ((rate F N s a J n).trans o) ((l a J f r F _ (by positivity) b).trans (mul_div_cancel₀ _ (by positivity)).le)
  have := le_mul_of_gt (B := 0) (one_pos.trans_le K₁) fun B p => l a J _ (eval_mem_alg (fun j => regular.gen (V.mem · · j)) F) F B p (by simp [p.le])
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at this
  exact this ▸ rate F N s a J

variable (l : Limit P v g c) (m : f ∈ regular P v)
include l m

theorem limit_le {ε} {r : ι → ℝ} (p : 0 < ε) (o : ∀ i, r i ∈ Icc ε 1) (B₀ : 0 ≤ B) (b : ∀ z ∈ P, (∀ i, ‖Z i z‖ ≤ r i) → ‖f z‖ ≤ B) (a J) :
    ‖c a J f‖ * power r J ≤ max 1 (K (D ε)) * B := le_mul_of_gt (by positivity) fun A lt => by
  have A₀ := B₀.trans_lt lt
  obtain ⟨δ, d, l⟩ := l A A₀
  obtain ⟨F, k⟩ := exists_near m d.1
  obtain ⟨n, x, y⟩ := ((l f m F k).and (h.coeff_le V p o A₀ fun z m i => le_of_near ((k z m).trans d.2) ((b z m i).trans lt.le))).exists
  have r₀ : 0 < power r J := Finset.prod_pos fun i _ => pow_pos (p.trans_le (o i).1) _
  refine (le_div_iff₀ r₀).1 (le_of_near' ((le_div_iff₀ r₀).2 ?_) ((le_div_iff₀ r₀).2 (y a J)))
  grw [x, power_le_one (fun i => p.le.trans (o i).1) (fun i => (o i).2), ← le_max_left, mul_comm]

omit h V [Fintype ι] [Fintype ν] in
theorem Limit.tendsto (a) : Tendsto (c a · f) cofinite (𝓝 0) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => by
  obtain ⟨δ, d, l⟩ := l ε p
  obtain ⟨F, k⟩ := exists_near m d.1
  obtain ⟨n, x⟩ := (l f m F k).exists
  filter_upwards [(g n a F).support.eventually_cofinite_notMem] with J o
  simpa [notMem_support_iff.1 o] using x a J

theorem limit_rest (F : Finset (ι →₀ ℕ)) (B₀ : 0 ≤ B) {z} (i : z ∈ P) (b : ∀ a, ∀ J ∉ F, ‖c a J f‖ * power (‖Z · z‖) J ≤ B) :
    ‖f z - ∑ a, ∑ J ∈ F, c a J f * (power (Z · z) J * β a (Z · z) (v · z))‖ ≤ B := le_of_forall_gt_imp_ge_of_dense fun A lt => by
  classical
  have A₀ := B₀.trans_lt lt
  obtain ⟨δ, d, l⟩ := l A A₀
  obtain ⟨G, k⟩ := exists_near m d.1
  obtain ⟨n, x, y⟩ := ((l f m G k).and (h.dual G A A₀)).exists
  refine near_trans (norm_sub_rev _ (f z) ▸ (k z i).trans d.2) (near_trans (y _ (V.le z i) _ (V.mem z i) (V.zero z i)) ?_)
  rw [← Finset.sum_sub_distrib]
  refine sum_le A₀.le fun a => ?_
  have : eval (Z · z) (g n a G) = ∑ J ∈ (g n a G).support ∪ F, (g n a G).coeff J * power (Z · z) J :=
    (eval_eq' ..).trans (Finset.sum_subset Finset.subset_union_left (by simp +contextual))
  simp only [← mul_assoc, ← Finset.sum_mul]
  grw [← sub_mul, norm_mul, h.int a _ (V.le z i) _ (V.mem z i), mul_one, this, ← Finset.sum_sdiff Finset.subset_union_right, add_sub_assoc, ← Finset.sum_sub_distrib]
  have t (J) : ‖(g n a G).coeff J * power (Z · z) J - c a J f * power (Z · z) J‖ ≤ A := by grw [← sub_mul, norm_mul, x, norm_power_le (V.le z i), mul_one]
  exact add_le (Local.sum_le A₀.le fun J o => le_of_near (t J) (by grw [norm_mul, norm_power, b a J (Finset.mem_sdiff.1 o).2, lt.le])) (sum_le A₀.le t)

open Classical in
theorem limit_shift (r : ∀ i, Z i ∈ regular P v) (a I J) : c a J (power Z I * f) = if I ≤ J then c a (J - I) f else 0 := eq_of_forall_dist_le fun ε p => by
  obtain ⟨δ, d, l⟩ := l ε p
  obtain ⟨F, k⟩ := exists_near m d.1
  choose W w using V.poly
  obtain ⟨N, s, t⟩ := ((eventually_small F).and (eventually_small (power W I * F))).exists
  obtain ⟨B, B₀, o⟩ := exists_pos_mul_lt p (K 1)
  have E (z) (m : z ∈ P) (i) : eval (v · z) (W i) = Z i z := (w i _).symm.trans (sub_eq_zero.1 (V.zero z m (.inl i)))
  obtain ⟨n, x, y, b⟩ := ((l f m F k).and ((l (power Z I * f) (mul_mem (prod_mem fun i _ => pow_mem (r i) _) m) (power W I * F) fun z m => by
    rw [map_mul, show eval (v · z) (power W I) = power (Z · z) I by simp [power, E z m]]
    grw [Pi.mul_apply, power_apply, ← mul_sub, norm_mul, norm_power_le (V.le z m), one_mul, k z m]).and (h.le N 1 one_pos B B₀))).exists
  have := Small.coeff (N := ε) (f := g n a (power W I * F) - monomial I 1 * g n a F) (fun ζ i => by
    obtain ⟨G, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 <| Residue.hom_sub_mem (I := .span (range fun i => W i - C (ζ i))) (eval₂Hom C W) (C.comp (eval ζ)) (by simp)
      (fun i => Ideal.subset_span ⟨i, by simp⟩) (power X I)
    have := b (power W I * F - power ζ I • F) (t.sub fun x m => by grw [smul_eval, norm_mul, norm_power_le i, one_mul, s x m]) ζ i ⟨Sum.elim (G · * F) 0, fun x _ => by
      have e : ∑ i, (eval x (W i) - ζ i) * eval x (G i) = eval x (power W I) - power ζ I := by simpa [power, mul_comm] using congr(eval x $e)
      simp only [Fintype.sum_sum_type, shift, w, Sum.elim_inl, map_mul, ← mul_assoc, ← Finset.sum_mul, e]
      simp [sub_mul, B₀.le]⟩ a
    simpa [eval_power] using this.trans o.le) J
  rw [coeff_sub, coeff_monomial_mul', one_mul] at this
  rw [dist_eq_norm]
  refine near_trans (near_trans (norm_sub_rev _ (c a J _) ▸ y a J) this) ?_
  split <;> simp [x, p.le]

end Jets

end SteinbergForms.Filling.Cells.Mass
