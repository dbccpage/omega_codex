import Gln.GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.SolutionCount
import Gln.GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.Tensor
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Approximation
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Value

noncomputable section

namespace SteinbergRankThree.Coordinates.Pattern
open GaussianFoundations GaussianFoundations.Galois Half Maass Filter Topology

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] {P : Type} [Leaf P] {𝕜 : Coef} {Z : P → Hs} {ζ : P → Fin 3 → Cl} {β : Addr → ℝ} {n c : ℕ}
  (p : Pattern K) (hZ : IsFn 𝕜 Z) (hζ : IsFn 𝕜 ζ)

def system (b : IsThickness β) (c : ℕ) (τ : ℝ) : System P (Fin p.n ⊕ Fin c) :=
  ⟨p.degreeAt τ, p.degreeAt_pos τ, Sum.elim (p.thickAt τ) fun _ => β, Sum.forall.2 ⟨p.isThickness_thickAt τ, fun _ => b⟩, 𝕜, Z, hZ,
    Sum.elim (fun _ => ζ) 0, Sum.forall.2 ⟨fun _ => hζ, fun _ => isFn_pi fun _ => isFn_zero⟩⟩

def jetStack [NeZero n] (g : Fin n × (Fin p.n ⊕ Fin c) → K.Map Unit Unit) : K.Sub Unit := (p.slots n).mix fun k =>
  Finset.univ.sup fun b => (g (k, .inr b)).image (Finset.univ.inf fun a => (g (k, .inl a)).preimage (p.sub a))

theorem exists_expr (n c) [NeZero n] {C : Class K} (h : p.In C) : ∃ e : Expr C (fun _ : Fin n × (Fin p.n ⊕ Fin c) => Unit ⊕ Unit) Unit,
    ∀ g, (e.eval (.id _) fun j => (g j).graph) = p.jetStack g := by
  let G {κ : Type} [Finite κ] (A : (Fin n × (Fin p.n ⊕ Fin c) → K.Map Unit Unit) → K.Sub κ) : Prop :=
    ∃ e : Expr C (fun _ : Fin n × (Fin p.n ⊕ Fin c) => Unit ⊕ Unit) κ, ∀ g, (e.eval (.id _) fun j => (g j).graph) = A g
  have const {κ : Type} [Finite κ] {X : K.Sub κ} (h : C X) : G fun _ => X := (Expr.exists_const _ h).imp fun _ h _ => by exact h _ _
  have graph (j) : G fun g => (g j).graph := (Expr.exists_gen _ (fun _ => Unit ⊕ Unit) j).imp fun _ h _ => by exact h _ _
  have f : FunClass @G := ⟨const (Class.top _), fun ⟨e, a⟩ ⟨e', b⟩ => (e.exists_inf e').imp fun _ h z => by rw [h, a, b],
    fun f ⟨e, a⟩ => (e.exists_map f).imp fun _ h z => by rw [h, a], fun f ⟨e, a⟩ => (e.exists_comap f).imp fun _ h z => by rw [h, a]⟩
  have sup {m} {A : Fin m → _ → K.Sub Unit} (h : ∀ a, G (A a)) : G fun g => Finset.univ.sup (A · g) := by
    simp only [← Finset.sup_apply]
    refine Finset.sup_induction (p := G) (f := A) (const (Class.bot _)) (fun _ a _ b => ?_) fun a _ => h a
    simp only [Pi.sup_def, Lin.Sub.sup_eq_map]; exact f.map _ (f.inf (f.comap _ a) (f.comap _ b))
  have inf {m} {A : Fin m → _ → K.Sub Unit} (h : ∀ a, G (A a)) : G fun g => Finset.univ.inf (A · g) := by
    simp only [← Finset.inf_apply]; exact Finset.inf_induction (p := G) (f := A) f.top (fun _ a _ => f.inf a) fun a _ => h a
  exact sup fun k => f.inf (sup fun b => f.map _ (f.inf (f.comap _ (inf fun a =>
    f.map _ (f.inf (f.comap _ (const (h.sub a))) (graph _)))) (graph _))) (const (Class.pow _ (h.label _)))

variable [Complete K] [IsRich K] [AdicAction σ K]

theorem dist_jetStack_le [NeZero n] {B δ : ℝ} {T : Set Site} {x : P} (b : p.IsThin B (1 / n) β) (hz : HasBoundedDistortion (Z x).vec B) (t : p.In (On T))
    {g : Fin n × (Fin p.n ⊕ Fin c) → K.Map Unit Unit}
    (h : ∀ k : Fin n, letI S := p.system hZ hζ b.probe.toIsThickness c ((k + 1) / n); 1 - δ ≤ c * mass β / S.total ∧
      ∃ R : Chart (S.Basis (σ := σ)), Disjoint T R.sites ∧ ordMap K R (fun _ => 1) = 1 ∧ ∀ j, g (k, j) = ordMap K R (S.mat j x)) (pos : 0 ≤ δ) :
    dist (p.jetStack g) (p.value (Z x) (ζ x)) ≤ 4 / n + 3 * δ := by
  obtain ⟨𝕜', z, v, ez, ev⟩ := exists_columns (Z x) (ζ x)
  replace hz : HasBoundedDistortion z B := (hasBoundedDistortion_map 𝕜'.field.val fun _ => rfl).1 (by simpa [ez])
  choose l R d one e using h
  let S (k : Fin n) := p.system hZ hζ b.probe.toIsThickness c ((k + 1) / n)
  have o (k) {X : K.Sub Unit} (h : On T X) : On (↑(R k).sites)ᶜ X := On.mono h (d k).subset_compl_right
  let I (k a) := (ordMap K (R k) ((S k).mat (.inr a) x)).image ((S k).solutions (R k) .inl p.sub x)
  have r (k a) {X : K.Sub Unit} (h : On T X) : exc (I k a) X = mass β / (S k).total * p.readingAtParameter (adic K 𝕜') z v ((k + 1) / n) β X := by
    rw [readingAtParameter, reading, mul_comm, div_mul_div_cancel₀ b.mass_pos.ne', eq_div_iff (S k).total_pos.ne', mul_comm]
    exact (S k).total_mul_excess_image_eq .inl (ζ := Sum.elim (fun _ => v) 0) (one k) ez (Sum.forall.2 ⟨fun _ => ev, fun _ _ => rfl⟩) (fun a => o k (t.sub a)) _ (o k h)
  rw [p.value_eq ez ev, show p.jetStack g = (p.slots n).mix fun k => Finset.univ.sup (I k) by simp only [jetStack, e]; rfl]
  refine p.dist_mix_of_steps _ hz.indep (fun k => ?_) (fun k => (excess_eq_zero₂.2 (Finset.sup_le fun a _ => ?_)).trans_le pos) fun k => ?_
  · obtain ⟨U, V, -, -, u, s, w⟩ := p.apart
    have m (a) : p.label.Off.HasMap (ordMap K (R k) a) := t.label.off_of_disjoint (d k).symm (on_ordMap _ _)
    exact Class.finsetSup _ fun a _ => (m _).image (Class.finsetInf _ fun a _ => (m _).preimage (w.off_of_disjoint u (s a)))
  · have := b.readingAt_le_excess_stepAt (adic K 𝕜') hz v (τ := (k + 1) / n) (by positivity) (p.stepAt (adic K 𝕜') z v ((k + 2) / n))
    rw [← add_div, add_assoc, one_add_one_eq_two, excess_self₃] at this
    refine excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..))
    rw [r k a (p.on_stepAt _ hz.indep v t.sub _)]
    exact mul_nonpos_of_nonneg_of_nonpos (div_pos b.mass_pos (S k).total_pos).le this
  · have s : rk (Finset.univ.sup (I k)) = ∑ a, exc (I k a) ⊥ := by
      simpa only [Finset.sup_map, Finset.sum_map, excess_bot₂] using! (S k).rk_sup_image (R k) (.map .inr .univ) x ((S k).solutions (R k) .inl p.sub x)
    have := b.excess_stepAt_le_readingAt (adic K 𝕜') hz v (τ := (k + 1) / n) (by gcongr; simp) ⊥
    rw [← sub_div, add_sub_cancel_right, excess_bot₂] at this
    simp only [s, r k _ (Class.bot _), Fin.sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc (c : ℝ)]
    have u : rk (p.stepAt (adic K 𝕜') z v (k / n)) ≤ 1 := (rk_mono le_top).trans (by simp)
    linarith [mul_le_mul (l k) this (rk_nonneg _) (div_nonneg (mul_nonneg c.cast_nonneg (mass_nonneg _)) (S k).total_pos.le),
      mul_le_of_le_one_right pos u]

include hZ hζ in
theorem exists_formulas (ρ : ℕ) {ε : ℝ} (pos : 0 < ε) {C : Class K} (hC : p.In C) : ∃ (size : ℕ) (δ : ℝ → ℝ), Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
    ∀ (s : ℝ) (T : Set Site), T.Countable → ∃ F : Formula Unit P K, Disjoint T F.chart.sites ∧ Nat.card F.expr.α = size ∧ C F.expr.K ∧
      (∀ x ∈ region P ρ, dist (F.value x) ((p.scale s s).value (Z x) (ζ x)) ≤ ε) ∧
      ∀ η ∈ Set.Ioo 0 p.degree, Serves F.toProblem (Real.exp s * η) (δ η) := by
  obtain ⟨B, hz⟩ := (eventually_hasBoundedDistortion hZ ρ).exists
  obtain ⟨n, small, z⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually_le_const (half_pos pos)).and (eventually_ne_atTop 0)).exists
  have : NeZero n := ⟨z⟩
  obtain ⟨β, b⟩ := (p.eventually_isThin B (ε := 1 / n) (by positivity)).exists
  let S (c) (k : Fin n) := p.system hZ hζ b.probe.toIsThickness c ((k + 1) / n)
  obtain ⟨c, many⟩ := (eventually_all (l := atTop) (p := fun (k : Fin n) (c : ℕ) => 1 - ε / 6 ≤ c * mass β / (S c k).total)).2 (fun k => by
    refine ((tendsto_natCast_div_add_atTop ((S 0 k).total / mass β)).congr fun c => ?_).eventually_const_le (by linarith)
    rw [← mul_div_mul_right _ _ b.mass_pos.ne', add_mul, div_mul_cancel₀ _ b.mass_pos.ne', add_comm]
    simp [S, system, System.total, add_assoc]) |>.exists
  obtain ⟨U, u, o⟩ := p.exists_on
  obtain ⟨e, ev⟩ := p.exists_expr n c (C := C ⊓ On U) ⟨fun a => ⟨hC.sub a, o.sub a⟩, fun V => ⟨hC.label V, o.label V⟩⟩
  refine ⟨Nat.card e.α, fun η => ∑ k, (S c k).loss η, by simpa using tendsto_finsetSum .univ fun k _ => (S c k).tendsto_loss, fun s T t => ?_⟩
  let S' (k : Fin n) : System P (Fin p.n ⊕ Fin c) := (p.scale s s).system hZ hζ (b.scale s).probe.toIsThickness c ((k + 1) / n)
  have r (k) := System.rescale (S := S c k) (S' := S' k) (Real.exp_pos s) (p.degreeAt_scale ..)
    (Sum.forall.2 ⟨p.thickAt_scale s s _, fun _ => rfl⟩)
  obtain ⟨q, d, one, v, h⟩ := exists_problem K S' (t.union u) .univ
  simp only [Finset.mem_univ, forall_const, Set.disjoint_union_left] at h d
  choose R d' one' j h using h
  refine ⟨⟨q, one, e.α, fun a => j (e.g a).1 (e.g a).2, e.K, On.mono e.const.2 d.2.subset_compl_right⟩, d.1, rfl, e.const.1, fun x m => ?_, fun η m => ?_⟩
  · let g (a : Fin n × (Fin p.n ⊕ Fin c)) := ordMap K q.chart (q.mat (j a.1 a.2) x)
    suffices dist (p.jetStack g) ((p.scale s s).value (Z x) (ζ x)) ≤ 4 / n + 3 * (ε / 6) by rw [← ev] at this; exact this.trans (by linarith)
    refine (p.scale s s).dist_jetStack_le hZ hζ (g := g) (b.scale s) (hz x m) (o.scale s s)
      (fun k => ⟨?_, R k, (d' k).2, one' k, fun a => h k a x⟩) (by positivity)
    change _ ≤ _ / (S' k).total
    rw [(r k).1, mass_const_mul _ (Real.exp_nonneg s), mul_left_comm, mul_div_mul_left _ _ (by positivity)]
    exact many k
  · simpa only [(r _).2] using v _ (mul_pos (Real.exp_pos s) m.1) fun k =>
      (mul_lt_mul_of_pos_left m.2 (Real.exp_pos s)).trans_le ((p.scale s s).degree_le_degreeAt _)

end SteinbergRankThree.Coordinates.Pattern
