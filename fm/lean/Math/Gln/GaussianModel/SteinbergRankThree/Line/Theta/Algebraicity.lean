import Gln.GaussianModel.SteinbergRankThree.Line.Theta.Sections
import Gln.GaussianModel.SteinbergRankThree.Line.TwoLines.NoCommonFunction
import Gln.GaussianModel.MaassForms.Descent.AlgebraicFamilies

noncomputable section
namespace SteinbergRankThree.Line.Theta
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Line Maass.Descent Filter Topology Finset
open Maass.Legs (IsFormula)

variable {F : Type} [Field F] [NumberField F] {𝔩 : Ideles.Place F} {L k : Lin} [World L] [Tensor k] {δ ε M M' s s' c : ℝ} {μ μ' : Away 𝔩 → L.Sub Unit} {R : Set Site}
  {C : Curve k (Shift 𝔩) (Away 𝔩)} {emb : PartialFieldEmb (Integers.constants L) k} {O O' : ℝ → Set (Away 𝔩)} {B B' : Set (Away 𝔩)} {α : Profile (Shift 𝔩)} {n : ℕ}

def Thin (O : ℝ → Set (Away 𝔩)) (s ε : ℝ) : Set (Profile (Shift 𝔩)) := {α | ∀ x, α (shift x) ≠ 0 → x ∈ O ε ∧ α (shift x) ≤ ε * s}

theorem thin_mem (h : ∀ ε > 0, O ε ∈ 𝓝 0) (p : 0 < s) (e : 0 < ε) : ∀ᶠ α in thin (Shift 𝔩), α ∈ Thin O s ε := by
  filter_upwards [thin_le (mul_pos e p), thin_support (G := Shift 𝔩) (h ε e)] with α a b x n using ⟨b (subset_tsupport _ n), a _⟩

def modulusOf (h : ∀ ε > 0, O ε ∈ 𝓝 (0 : Away 𝔩)) (p : 0 < s) : Modulus (Shift 𝔩) := ⟨fun ε => Thin O s (ε / 9), fun _ => thin_mem h p (by positivity)⟩

namespace IsTheta
variable {A : Away 𝔩 → k.Sub Unit} (h : IsTheta C emb μ M s c R O B A)
include h

theorem hasSections (m : 0 < M) (p : 0 < s') (l : s' ≤ s) : HasSections C .univ A (1 / 2) (s * M) (modulusOf h.nhds p) := by
  have f : ∀ᶠ v in farIn (Shift 𝔩) .univ, v ∈ B := by simpa [farIn, far_plane] using h.far
  refine ⟨f.mono h.rk_eq, ⟨R, h.countable, f.mono h.on⟩, (eventually_gt_atTop (s * M)).mono fun w g η e => ?_⟩
  obtain ⟨T, t, w, d, S, le, r, -, follows⟩ := h.sections w g
  have u := T.unit_pos; have q := mul_pos (p.trans_le l) m
  refine ⟨T, t, w, f.mono fun v i => On.compl (h.on v i) d.symm, S, le, le_trans (mul_le_mul_of_nonneg_left ?_ u.le) r, fun ε z α a => f.mono fun v i => ?_⟩
  · nlinarith [mul_nonneg q.le (sq_nonneg c)]
  grw [follows (ε / 9) (by positivity) α (fun x n => (a x n).imp_right fun b => by grw [b, l]) v i]
  linarith [mul_nonneg (mul_pos u e).le α.mass_nonneg]

theorem le_count [Complete k] [IsRich k] (e : 0 < ε) (a : α ∈ Thin O s ε) (p : 0 ≤ s * M) (w : s * M < n * α.mass) (x : Fin n ⊕ Fin n → Away 𝔩) (i : ∀ i, x i ∈ B) :
    (1 / 2 - 18 * ε) * (n * α.mass) - s * M ≤ Maass.Line.count C (.range fun i => (α.about (x i), A (x i))) (n * α.mass) := by
  obtain ⟨T, t, w, d, S, le, r, -, follows⟩ := h.sections _ w
  refine le_of_mul_le_mul_left (le_trans ?_ (w ▸ Maass.Line.le_count t (fun j => On.compl (h.on _ (i j)) d.symm) le)) T.unit_pos
  grw [sum_le_card_nsmul _ _ _ fun j _ => follows ε e α a _ (i j), ← r]
  have q := mul_nonneg T.unit_pos.le p
  simp only [card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
  linarith [mul_nonneg q (sq_nonneg c)]

theorem le_sum_excess (m : Marking μ M δ) (p : 0 < s) (e : 0 < ε) (a : α ∈ Thin O s ε) (w : 2 * (s * M) ≤ n * α.mass) {x : ℕ → Away 𝔩} (l : IsList α n x)
    (i : ∀ i, x i ∈ B) {v} (b : v ∈ B) : s * M * (c ^ 2 - δ) ≤ ∑ i ∈ range n, α.mass * (9 * ε + exc (A (x i)) (A v)) := by
  classical
  have q := mul_pos p m.pos
  obtain ⟨T, -, two, d, S, le, r, marks, follows⟩ := h.sections (2 * (s * M)) (by linarith)
  have off {v} (b : v ∈ B) : On T.sitesᶜ (A v) := On.compl (h.on v b) d.symm
  have u := T.unit_pos
  have near : exc S (A v) ≤ T.unit * ∑ i ∈ range n, α.mass * (9 * ε + exc (A (x i)) (A v)) := by
    grw [Line.excess_le_sum_of_pairwiseDisjoint T l (by simpa [two]) le (off b), mul_sum]
    refine sum_le_sum fun j _ => ?_
    grw [Line.excess_mark_le₂ T _ le (off (i j)) (off b), follows ε e α a _ (i j), Divisor.mass_about]; linarith
  refine le_of_forall_pos_le_add fun η z => ?_
  obtain ⟨η', z, small⟩ := exists_pos_mul_lt z (s * M)
  obtain ⟨I, D, below, -, balanced⟩ := m.inner η' z
  obtain ⟨D', mass, above⟩ := m.outer 1 one_pos
  have total : ∑ Y ∈ I, D Y ≤ D' := Divisor.le_def.2 fun v => by
    rw [Divisor.sum_apply, sum_congr rfl (g := fun Y => if μ v = Y then D Y v else 0) fun Y i => by have := (below Y i).2.2 v; grind only, sum_ite_eq]
    split_ifs with i
    exacts [((below _ i).2.2 v).1.trans (above v (below _ i).1), D'.nonneg v]
  have := rk_le_of_marks T (s := I) (E := fun Y => s • D Y) (A := fun Y => emb Y)
    (fun Y i Y' i' n => Divisor.disjoint_def.2 fun v => by
      have := (below Y i).2.2 v; have := (below Y' i').2.2 v
      obtain e | e : D Y v = 0 ∨ D Y' v = 0 := by grind only
      all_goals simp [e])
    (by simp only [Divisor.mass_smul, max_eq_left p.le, ← mul_sum, ← Divisor.mass_sum]; grw [total, mass]; linarith) le (off b)
    (fun Y i => by obtain ⟨v, rfl⟩ := (below Y i).2.1; exact emb.on (m.neutral v) (On.compl (h.on_mark v) d.symm))
    fun Y i => marks _ Y (below Y i).2.1 fun v => by simpa [p.le, p, p.ne'] using (below Y i).2.2 v
  simp only [Divisor.mass_smul, max_eq_left p.le, mul_assoc, ← mul_sum] at this
  grw [← balanced emb (A v), h.rk_eq v b, two, near] at this
  grw [← small]; refine le_of_mul_le_mul_left ?_ u
  linarith

end IsTheta

variable {I : Type} [Countable I] (𝒲 : Ultrafilter I) {A A' : I → Away 𝔩 → k.Sub Unit}

theorem no_limit (h : ∀ i, IsTheta C emb μ M 1 c R O B (A i)) (m : Marking μ M δ) (l : δ < c ^ 2) (Y) :
    ¬Tendsto (fun v => ulim 𝒲 (A · v)) (cocompact _) (𝓝 Y) := fun t => by
  obtain ⟨i₀⟩ := nonempty_of_neBot (𝒲 : Filter I)
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 l) 33
  obtain ⟨α, a, pos, light⟩ := ((thin_mem (h i₀).nhds one_pos e).and (thin_mass_pos.and (tendsto_mass_thin.eventually_lt_const m.pos))).exists
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, 2 * M ≤ n * α.mass ∧ n * α.mass ≤ 3 * M := ⟨⌈2 * M / α.mass⌉₊, (div_le_iff₀ pos).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by have := m.pos; positivity), add_mul, div_mul_cancel₀ _ pos.ne']; linarith⟩
  obtain ⟨x, p, list⟩ := exists_list (P := Away 𝔩) α (Eventually.frequently (far_plane (v := 𝔩) ▸ (Metric.tendsto_nhds.1 t ε e).and (h i₀).far))
  obtain ⟨i, near⟩ := ((range n).eventually_all.2 fun j _ => (tendsto_exc_ultralimit 𝒲 (A · (x j)) (A · (x 0))).eventually_le_const (u := 2 * ε) <| by
    grw [excess_le_dist₂, dist_triangle_right _ _ Y]; linarith [(p j).1, (p 0).1]).exists
  have := (h i).le_sum_excess m one_pos e a (by simpa) (list n) (fun j => (p j).2) (p 0).2
  grw [sum_le_card_nsmul _ _ (α.mass * (11 * ε)) fun j m => by grw [near j m]; linarith, card_range, nsmul_eq_mul, ← mul_assoc, hi] at this
  nlinarith [m.pos]

theorem IsTheta.no_limit {A : Away 𝔩 → k.Sub Unit} (h : IsTheta C emb μ M 1 c R O B A) (m : Marking μ M δ) (l : δ < c ^ 2) (Y) :
    ¬Tendsto A (cocompact _) (𝓝 Y) := fun t =>
  Theta.no_limit (pure ()) (fun _ => h) m l (udiag _ k Y) (((udiag _ k).continuous.tendsto Y).comp t)

variable [Complete k] [IsRich k]

theorem interpolable (h : ∀ i, IsTheta C emb μ M 1 c R O B (A' i)) (m : 0 < M) (f : B' ∈ cocompact _) (o : ∀ i, ∀ v ∈ B', On R (A i v))
    (same : ∀ (J : Type) (x : J → Away 𝔩) Φ, (∀ j, x j ∈ B') → IsFormula Φ →
      Tendsto (fun i => rk (Φ fun j => A' i (x j)) - rk (Φ fun j => A i (x j))) 𝒲 (𝓝 0)) :
    Interpolable (C.map (udiag 𝒲 k)) (cocompact _) (fun v => ulim 𝒲 (A · v)) (1 / 2) := fun δ d => by
  classical
  obtain ⟨i₀⟩ := nonempty_of_neBot (𝒲 : Filter I)
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt d 19
  obtain ⟨α, a, pos⟩ := ((thin_mem (h i₀).nhds one_pos e).and thin_mass_pos).exists
  obtain ⟨n, w, w'⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually ((eventually_gt_atTop M).and (eventually_ge_atTop (M / ε)))).exists
  refine ⟨α, n, m.trans w, _, inter_mem (h i₀).far f, fun x b => ?_⟩
  obtain ⟨T, t, width, off⟩ := C.exists_frame (n * α.mass) (h i₀).countable
  have formula : IsFormula fun Y : _ → k.Sub Unit => T.K 0 ⊓ univ.inf fun j => T.K (α.about (x j)) ⊔ Y j := .inf (.const _) <| by
    induction (univ : Finset (Fin n ⊕ Fin n)) using Finset.induction with
    | empty => exact .const ⊤
    | insert j s _ r => simpa only [inf_insert] using ((IsFormula.const _).sup (.var j)).inf r
  have r := rk_sol (C := C.map (udiag 𝒲 k)) (M := .range fun j => (α.about (x j), ulim 𝒲 (A · (x j)))) ⟨T, t, rfl⟩
    (marksOn_range.2 fun j => On.compl (on_ultralimit (.of_forall fun i => o i _ (b j).2)) off)
  have lim := (tendsto_rk_ultralimit 𝒲 fun i => T.K 0 ⊓ univ.inf fun j => T.K (α.about (x j)) ⊔ A i (x j)).add (same _ x _ (fun j => (b j).2) formula)
  simp only [sol_range, Frame.map_K, Frame.map_unit, Frame.map_width, width] at r
  simp only [add_sub_cancel, add_zero, ultralimit_inf, ultralimit_finsetInf, ultralimit_sup, ulim_const_eq_ultrapowerDiagonal, r] at lim
  refine le_of_mul_le_mul_left (ge_of_tendsto' lim fun i => ?_) T.unit_pos
  rw [← sol_range, rk_sol t (marksOn_range.2 fun j => On.compl ((h i).on _ (b j).1) off), width]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ ((h i).le_count e a (by linarith) (by simpa) x fun j => (b j).1)) T.unit_pos.le
  rw [div_le_iff₀ e] at w'; nlinarith

theorem two_lines {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {Q : Embedding 𝔩 E} {𝒜 : Adic σ E k} {r}
    (line : IsLine Q 𝒜 r C) (t : (Away 𝔩)ˣ) (h : ∀ i, IsTheta C emb μ M 1 c R O B (A i)) (h' : ∀ i, IsTheta C emb μ' M' 1 c R O' B' fun v => A' i (t • v))
    (m : Marking μ M δ) (l : δ < c ^ 2) (m' : 0 < M') (same : ∀ (J : Type) (x : J → Away 𝔩) Φ, (∀ j, x j ∈ B) → IsFormula Φ →
      Tendsto (fun i => rk (Φ fun j => A' i (x j)) - rk (Φ fun j => A i (x j))) 𝒲 (𝓝 0)) : ∃ a, t.1 = addr 𝔩 a := by
  by_contra! n
  obtain ⟨i₀⟩ := nonempty_of_neBot (𝒲 : Filter I)
  have f := (h i₀).far
  obtain ⟨Y, y⟩ := TwoLines.constant n (C' := C.map (udiag 𝒲 k)) (A := fun v => ulim 𝒲 (A · v)) line (udiag 𝒲 k) (fun T m => ⟨T, m, rfl⟩) (h i₀).countable
    (mem_of_superset f fun v b => ⟨on_ultralimit (.of_forall fun i => (h i).on v b), rk_ultralimit_eq (by simp only [(h _).rk_eq v b, tendsto_const_nhds])⟩)
    (interpolable 𝒲 h m.pos f (fun i => (h i).on) (by simp))
    (interpolable 𝒲 (A := fun i v => A i (t • v)) h' m' ((Homeomorph.smul t).isClosedEmbedding.tendsto_cocompact f) (fun i _ => (h i).on _)
      fun J x => same J fun j => t • x j)
  exact no_limit 𝒲 h m l Y y

end SteinbergRankThree.Line.Theta
