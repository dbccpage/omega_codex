import Gln.GaussianModel.FormsAsCovers.Cover.Model.Places

noncomputable section
namespace FormsAsCovers.Summit.Finer
open FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model Grand Grand.Place Grand.Limit Filter Topology
open Over (Wide val extra)
open Limit.Build (HasOrder maj size size_nonneg)
open _root_.FormsAsCovers.Graph.Measure (orders)
open Inscribed (high le_high exists_high IsLimit divisors)
open Chow (of)

structure Weights (n : ℕ) where
  k : ℕ
  large : ∃ A, ∀ φ : Test (Fin n) ℝ, φ.level ^ (n + 4) * φ.sobolev (n + 6) ≤ A * φ.gauge k
  b : ℕ → ℝ
  pos (i : ℕ) : 0 < b i
  θ : ℕ → ℝ
  mem (i : ℕ) : θ i ∈ Set.Ioc 0 1
  summable : Summable θ

namespace Weights
variable {n m d : ℕ} [HasField n] {Y : Numbers (Wide n) m} {Q : Val (Wide n) → ℝ} {S : Set (Pair n × (ℕ → ℝ))} (W : Weights n)

def Fits (q : Pair n × (ℕ → ℝ)) : Prop := HasOrder (orders n W.k).weak q.1.chain ∧ HasOrder (orders (base n) W.k).weak q.1.det ∧ Summable fun i => |W.b i * q.2 i|

def upper (q : Pair n × (ℕ → ℝ)) : ℝ := maj (orders n W.k).weak q.1.chain + maj (orders (base n) W.k).weak q.1.det + ∑' i, |W.b i * q.2 i|

def strong (q : Pair n × (ℕ → ℝ)) : ℝ := maj (high n W.k) q.1.chain + maj (high (base n) W.k) q.1.det + ∑' i, W.θ i * |W.b i * q.2 i|

structure Suits (Y : Numbers (Wide n) m) (d : ℕ) (Q : Val (Wide n) → ℝ) : Prop where
  old : ∃ C, ∀ φ : Joint n, Below Y d Q (fun G => |G (φ, 0)|) (C * φ.gauge W.k)
  new : ∃ N : ℕ → ℝ, Summable N ∧ ∀ i, Below Y d Q (fun G => |G (0, .single i (W.b i))|) (N i)

structure Weighs {P : Type} [Meets d P] (x : P → Pair n × (ℕ → ℝ)) (S : Set (Pair n × (ℕ → ℝ))) : Prop where
  fits (p : P) : W.Fits (x p) ∧ val (x p) ≠ 0
  all {q : Pair n × (ℕ → ℝ)} : q ∈ S → W.Fits q → val q ≠ 0 → ∃ p, x p = q
  weak_eq (p : P) : weak p = W.upper (x p)
  majorant_eq (p : P) : majorant p = W.strong (x p)

section
variable (p : Over.Place W.k W.b S)

theorem term_nonneg (i : ℕ) : 0 ≤ W.θ i * |W.b i * p.q.2 i| := mul_nonneg (W.mem i).1.le (abs_nonneg _)

theorem term_le (i : ℕ) : W.θ i * |W.b i * p.q.2 i| ≤ |W.b i * p.q.2 i| := mul_le_of_le_one_left (abs_nonneg _) (W.mem i).2

theorem sum' : Summable fun i => W.θ i * |W.b i * p.q.2 i| := p.sum.of_nonneg_of_le (W.term_nonneg p) (W.term_le p)

protected theorem tsum_nonneg : 0 ≤ ∑' i, W.θ i * |W.b i * p.q.2 i| := tsum_nonneg (W.term_nonneg p)

theorem strong_le : W.strong p.q ≤ p.weak := add_le_add_three (p.chain.mono (le_high ..)).2 (p.det.mono (le_high ..)).2 ((W.sum' p).tsum_le_tsum (W.term_le p) p.sum)

theorem abs_chain_le {φ r} (s : size (high n W.k) φ ≤ r) : |p.q.1.chain.val φ| ≤ r * W.strong p.q :=
  ((Inscribed.order_chain p).abs_le s).trans (mul_le_mul_of_nonneg_left (by rw [strong]; linarith [(Inscribed.order_det p).nonneg, (W.tsum_nonneg p)]) ((size_nonneg ..).trans s))

theorem abs_det_le {φ r} (s : size (high (base n) W.k) φ ≤ r) : |p.q.1.det.val φ| ≤ r * W.strong p.q :=
  ((Inscribed.order_det p).abs_le s).trans (mul_le_mul_of_nonneg_left (by rw [strong]; linarith [(Inscribed.order_chain p).nonneg, (W.tsum_nonneg p)]) ((size_nonneg ..).trans s))

theorem exists_le (φ : Wide n) : ∃ M, ∀ p : Over.Place W.k W.b S, |val p.q φ| ≤ M * W.strong p.q := by
  refine ⟨size (high n W.k) φ.1.1 + size (high (base n) W.k) φ.1.2 + ∑ i ∈ φ.2.support, |φ.2 i| / (W.θ i * W.b i), fun p => ?_⟩
  rw [add_mul, add_mul, Finset.sum_mul]
  refine (abs_add_three ..).trans (add_le_add_three (abs_chain_le W p le_rfl) (abs_det_le W p le_rfl) ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)))
  have l := (W.sum' p).le_tsum i fun i _ => W.term_nonneg p i
  have := (W.mem i).1; have := W.pos i
  rw [abs_mul, abs_of_pos this] at l
  change |φ.2 i * p.q.2 i| ≤ _
  rw [abs_mul, div_mul_eq_mul_div, mul_div_assoc]
  gcongr
  rw [le_div_iff₀ (by positivity), strong]; linarith [(Inscribed.order_chain p).nonneg, (Inscribed.order_det p).nonneg]

theorem isLimit : IsLimit (fun p : Over.Place W.k W.b S => val p.q) (W.strong ·.q) (·.weak) (W.strong ·.q) := fun ε e => by
  obtain ⟨⟨Δ, a, x⟩, Δ', c, y⟩ := And.intro ((exists_high n (orders n W.k).weak).choose_spec.2 ε e) ((exists_high (base n) (orders (base n) W.k).weak).choose_spec.2 ε e)
  obtain ⟨N, small⟩ := eventually_atTop.1 (W.summable.tendsto_atTop_zero.eventually_le_const e)
  have abs (φ : Wide n) : IsPolytope fun G : Val _ => |G φ| := by
    convert (isPolytope_unit φ).sup (isPolytope_unit (-φ)) using 1; ext; simp [abs_eq_max_neg]
  refine ⟨_, (((a.comp (.inl _ _)).add (c.comp (.inr _ _))).comp (.inl (Joint n) (ℕ →₀ ℝ))).add
    (.sum (s := Finset.range N) fun i _ => abs (0, .single i (W.θ i * W.b i))), fun p => ?_⟩
  have eq (i) : |val p.q (0, .single i (W.θ i * W.b i))| = W.θ i * |W.b i * p.q.2 i| := by simp [val, extra, mul_assoc, abs_of_pos (W.mem i).1, -Finsupp.single_mul]
  have e₁ : ((val p.q).comp (.inl _ _)).comp (.inl _ _) = p.q.1.chain.val := by simp [val, Pair.val]
  have e₂ : ((val p.q).comp (.inl _ _)).comp (.inr _ _) = p.q.1.det.val := by simp [val, Pair.val]
  have tail : ∑' i, W.θ (i + N) * |W.b (i + N) * p.q.2 (i + N)| ≤ ∑' i, ε * |W.b i * p.q.2 i| := by
    refine Summable.tsum_le_tsum_of_inj (· + N) (add_left_injective N) (fun _ _ => by positivity) (fun i => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      ((summable_nat_add_iff N).2 (W.sum' p)) (p.sum.mul_left ε)
    exact small _ le_add_self
  have pos : 0 ≤ ε * W.strong p.q := mul_nonneg e.le (add_nonneg (add_nonneg (Inscribed.order_chain p).nonneg (Inscribed.order_det p).nonneg) (W.tsum_nonneg p))
  simp only [Pi.add_apply, Finset.sum_apply, eq, e₁, e₂, strong, high, Over.Place.weak, tsum_mul_left] at pos tail ⊢
  constructor <;> linarith [x _ p.chain, y _ p.det, (W.sum' p).sum_add_tsum_nat_add N, (W.sum' p).sum_le_tsum (.range N) fun i _ => W.term_nonneg p i]

abbrev total [Nonempty (Over.Place W.k W.b S)] : Divisors (Over.Place W.k W.b S) :=
  divisors (E := Wide n) (val := fun p : Over.Place W.k W.b S => val p.q) (h := (W.strong ·.q)) (w := (·.weak))
    (fun p => (add_nonneg (add_nonneg (Inscribed.order_chain p).nonneg (Inscribed.order_det p).nonneg) (W.tsum_nonneg p)).lt_of_ne' fun z : W.strong p.q = 0 =>
      p.ne_zero (AddMonoidHom.ext fun φ => by simpa [z] using (exists_le W φ).choose_spec p)) W.strong_le
    (fun p c φ => by exact Over.val_smul p.q c φ) W.isLimit (exists_le W)

end

variable {W}

theorem Suits.exists_series (h : W.Suits Y d Q) (q : IsPolytope Q) :
    ∃ φ, IsMajorant Y d Q φ ∧ (∀ p u, HasSum (fun i => |val p (φ i)|) u → W.Fits p ∧ W.upper p ≤ u) ∧ Summable fun i => (φ i).1.1.gauge W.k := by
  obtain ⟨⟨C, below⟩, N, sum, small⟩ := h
  obtain ⟨φ, s, a⟩ := (orders n W.k).major
  obtain ⟨ψ, t, c⟩ := (orders (base n) W.k).major
  have z (m) : (0 : Exponent m).gauge W.k = 0 := Test.gauge_zero W.k
  let e := (Denumerable.eqv (ℕ ⊕ ℕ ⊕ ℕ)).symm
  let χ : _ → Wide n := Sum.elim (fun i => ((φ i, 0), 0)) (Sum.elim (fun i => ((0, ψ i), 0)) fun i => ((0, 0), .single i (W.b i)))
  let M := Sum.elim (fun i => C * (φ i).gauge W.k) (Sum.elim (fun i => C * (ψ i).gauge W.k) N)
  have le (i) : Below Y d Q (fun G => |G (χ i)|) (M i) := by
    obtain i | i | i := i
    exacts [by simpa only [Joint.gauge, z, add_zero] using! below (φ i, 0), by simpa only [Joint.gauge, z, zero_add] using! below (0, ψ i), small i]
  refine ⟨χ ∘ e, ⟨q, M ∘ e, e.summable_iff.2 (.sum _ (s.mul_left C) (.sum _ (t.mul_left C) sum)), fun _ => le _⟩, fun p u h => ?_,
    (e.summable_iff (f := fun i => (χ i).1.1.gauge W.k)).2 (.sum _ s (summable_zero.congr (by simp [χ, z])))⟩
  replace h := (e.hasSum_iff (f := fun i => |val p (χ i)|)).1 h
  have rest := h.summable.comp_injective Sum.inr_injective
  obtain ⟨⟨x, l⟩, ⟨y, r⟩, w, new⟩ := And.intro (h.summable.comp_injective Sum.inl_injective)
    (And.intro (rest.comp_injective Sum.inl_injective) (rest.comp_injective Sum.inr_injective))
  rw [h.unique (.sum l (.sum r new)), ← add_assoc]
  simp only [Function.comp_def, χ, Sum.elim_inl, Sum.elim_inr, val, Pair.val, extra, AddMonoidHom.coprod_apply, map_zero, add_zero, zero_add,
    LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, smul_eq_mul] at l r new
  exact ⟨⟨(@a p.1.chain x l).1, (@c p.1.det y r).1, new.summable⟩,
    add_le_add_three ((one_mul _).ge.trans (@a p.1.chain x l).2) ((one_mul _).ge.trans (@c p.1.det y r).2) new.tsum_eq.le⟩

theorem _root_.FormsAsCovers.Summit.Finer.exists_suits (z : Over.Sized d Y Q) : ∃ W : Weights n, W.Suits Y d Q := by
  obtain ⟨k, C, below, large⟩ := Inscribed.exists_large z (n + 4) (n + 6)
  choose b pos small using fun i => (z.new i ((1 / 2) ^ i) (by positivity)).exists_gt
  exact ⟨⟨k, large, b, pos, _, fun _ => ⟨by positivity, pow_le_one₀ (by simp) (by norm_num)⟩, summable_geometric_two⟩, ⟨C, below⟩, _, summable_geometric_two, small⟩

theorem Suits.exists_carries (suits : W.Suits Y d Q) (z : Over.Sized d Y Q) (h : LivesOn Y (val '' S)) :
    ∃ (P : Type) (_ : Meets d P) (x : P → _), Carries x Y Q S ∧ W.Weighs x S := by
  obtain ⟨dim, q, big, -, -⟩ := z
  obtain ⟨⟨φ, j, w, sum⟩, A, large⟩ := And.intro (suits.exists_series q) W.large
  have lives : LivesOn Y (.range fun p : Over.Place W.k W.b S => val p.q) := (h.summable j dim).mono <| by
    rintro _ ⟨⟨p, m, rfl⟩, z, u, s⟩; exact ⟨⟨p, m, (w p u s).1.1, (w p u s).1.2.1, (w p u s).1.2.2, z⟩, rfl⟩
  have : Nonempty (Over.Place W.k W.b S) := not_isEmpty_iff.1 fun _ => by
    obtain ⟨H, p, o, e⟩ := exists_nonneg q
    have := lives (D := fun _ => H) (fun _ => p.toric) (fun _ => o) antitone_const (by simp) (pow_mem (of_mem_nef q) d)
    simp [e, ← pow_succ', ← dim, big.ne'] at this
  let _ := W.total (S := S)
  let M : Measure.Model (Over.Place W.k W.b S) Y d Q := ⟨(val ·.q), (·.weak), dim, .rfl, W.strong_le, (·.1.weak W.strong_le), lives, φ, j, fun p u s => (w _ u s).2⟩
  let _ : Module ℚ (Wide n) := .compHom _ (algebraMap ℚ ℝ)
  obtain ⟨Λ⟩ : Nonempty M.Limits := inferInstance
  have chains {m} [HasField m] {c : Over.Place W.k W.b S → Chain m} {s} (f : ∀ p, (c p).IsFixed) (u : ∀ ψ, ∃ φ, ∀ p, val p.q φ = (c p).val ψ)
      (b : ∀ p {φ r}, size s φ ≤ r → |(c p).val φ| ≤ r * W.strong p.q) : IsChains c := by
    obtain ⟨l, C, -, h⟩ := Build.exists_exponent (HasField.pos m).ne' s
    choose ψ l e using h
    exact ⟨f, fun φ => (u (ψ φ)).imp fun _ k => funext fun p => (k p).trans (e ..).symm, _, C, fun φ p => by rw [e, mul_comm C]; exact b p (l φ)⟩
  refine ⟨Over.Place W.k W.b S, Λ.meets, (·.q), @Carries.mk _ _ _ _ _ (_) _ _ _ _ (@Over.Realises.mk _ _ _ _ _ (_) _ _ _ (·.mem)
    (chains (·.q.1.fixed) (fun ψ => ⟨((ψ, 0), 0), by simp [val, Pair.val]⟩) W.abs_chain_le)
    (chains (·.q.1.det_fixed) (fun ψ => ⟨((0, ψ), 0), by simp [val, Pair.val]⟩) W.abs_det_le) (fun _ => .rfl) Λ.computes
    fun h => (Λ.livesOn h).mono (Set.image_subset_iff.2 fun _ m => ⟨_, m, rfl⟩)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl) Λ.size
    ⟨φ, j, fun p u s => (w _ u s).2, fun p m z ⟨u, s⟩ => ⟨⟨p, m, (w p u s).1.1, (w p u s).1.2.1, (w p u s).1.2.2, z⟩, rfl⟩⟩ (fun _ => .rfl)
    ⟨high n W.k + high (base n) W.k + 1, ?_⟩ ⟨φ, j, fun p u s => (w _ u s).2, (sum.mul_left A).of_nonneg_of_le
      (fun _ => mul_nonneg (by positivity) (Build.size_nonneg ..)) fun _ => large _⟩,
    letI := Λ.meets; ⟨fun p => ⟨⟨p.chain, p.det, p.sum⟩, p.ne_zero⟩, fun m f z => ⟨⟨_, m, f.1, f.2.1, f.2.2, z⟩, rfl⟩, fun _ => rfl, fun _ => rfl⟩⟩
  intro R γ γ' f a c maps e e'
  have map {m s} {c c' : Chain m} {γ} (a : Stretches R γ) (e : ∀ φ, c'.val φ = c.val (γ φ)) (h : HasOrder s c) : HasOrder s c' ∧ maj s c' ≤ R ^ (s + 1) * maj s c :=
    h.map fun φ l => ⟨_, (a.le s φ).trans (mul_le_of_le_one_right (by have := a.1; positivity) l), e φ⟩
  have le {s t} (p : Pair n) {v : ℝ} (o : 0 ≤ v) (x : HasOrder s p.chain) (y : HasOrder t p.det) (l : s ≤ Inscribed.high n W.k) (l' : t ≤ Inscribed.high (base n) W.k) :
      maj s (f p).chain + maj t (f p).det + v ≤ R ^ (Inscribed.high n W.k + Inscribed.high (base n) W.k + 1) * (maj s p.chain + maj t p.det + v) := by
    have := a.1; have := x.nonneg; have := y.nonneg
    rw [mul_add]
    refine add_le_add ?_ (le_mul_of_one_le_left o (one_le_pow₀ a.1))
    grw [(map a (e p) x).2, (map c (e' p) y).2, mul_add]
    gcongr <;> first | assumption | omega
  have top (p : Over.Place W.k W.b S) := le _ (W.tsum_nonneg p) (Inscribed.order_chain p) (Inscribed.order_det p) le_rfl le_rfl
  have eq (p : Pair n × _) : val (p.map f id) = (val p).comp ((γ.prodMap γ').prodMap (.id _)) :=
    AddMonoidHom.ext fun φ => congrArg (· + _) (congrArg₂ (· + ·) (e p.1 φ.1.1) (e' p.1 φ.1.2))
  refine ⟨fun p => ⟨p.q.map f id, maps p.mem, (map a (e _) p.chain).1, (map c (e' _) p.det).1, p.sum, fun z => p.ne_zero (AddMonoidHom.ext fun φ => ?_)⟩,
    fun p => ⟨rfl, top p, le _ (tsum_nonneg fun _ => abs_nonneg _) p.chain p.det (Inscribed.le_high ..) (Inscribed.le_high ..)⟩,
    fun {u} v => ⟨fun ε z => ?_, ?_⟩⟩
  · obtain ⟨x, i⟩ := a.onto p.q.1.chain φ.1.1
    obtain ⟨y, j⟩ := c.onto p.q.1.det φ.1.2
    exact (congrArg (· + extra p.q.2 φ.2) (congrArg₂ (· + ·) i j)).symm.trans (DFunLike.congr_fun ((eq _).symm.trans z) ((x, y), φ.2))
  · obtain ⟨δ, d, l⟩ := exists_pos_mul_lt z (R ^ (Inscribed.high n W.k + Inscribed.high (base n) W.k + 1))
    obtain ⟨Δ, r, near⟩ := v.1 δ d
    refine ⟨_, r.comp ((γ.prodMap γ').prodMap (.id _)), fun p => ?_⟩
    simp only [← eq]
    have grow {x y : ℝ} (h : x ≤ R ^ (Inscribed.high n W.k + Inscribed.high (base n) W.k + 1) * y) (o : 0 < y) : δ * x ≤ ε * y := by nlinarith
    exact ⟨le_trans' (near _).1 (sub_le_sub_left (grow (top p) (majorant_pos p)) _), (near _).2.trans
      (add_le_add_right (grow (le _ (tsum_nonneg fun _ => abs_nonneg _) p.chain p.det (Inscribed.le_high ..) (Inscribed.le_high ..)) (M.pos p)) _)⟩
  obtain ⟨B, z, l⟩ := v.isDivisor.exists_le
  exact ⟨B * _, fun p => (l _).trans ((mul_le_mul_of_nonneg_left (top p) z.le).trans_eq (mul_assoc ..).symm)⟩

end Weights
end FormsAsCovers.Summit.Finer
