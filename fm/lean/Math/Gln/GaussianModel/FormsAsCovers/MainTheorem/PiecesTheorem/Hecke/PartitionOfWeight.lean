import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.PatchCancellation
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.Main

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open Grand FormsAsCovers.Tube FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Hecke FormsAsCovers.Tests.Cusp FormsAsCovers.Tests.Space NumberField Filter Topology Finset
open Grand.Limit (Divisors)
open MvPolynomial (X)
open scoped Matrix.Norms.Operator
attribute [local irreducible] look view duration age

section
variable {P Λ : Type} [PseudoMetricSpace Λ] {Y : Space P} {k : ℕ} {e e₀ : P → ℝ}

structure Clips (π π₀ : Patch Y k Λ) : Prop where
  le (p : P) : π.e p ≤ π₀.e p
  a (i : Fin k) (p : P) : π.a i p = min (π.e p) (π₀.a i p)
  b (i : Fin k) (p : P) : π.b i p = min (π.e p) (π₀.b i p)
  main : π.main = π₀.main

theorem Clips.refl (π : Patch Y k Λ) : Clips π π := ⟨fun _ => le_rfl, by simp [π.left.le], by simp [π.right.le], rfl⟩

theorem exists_clips {g : P → Λ} (π₀ : Patch Y k Λ) (h : Y.IsLabel e g) (l : ∀ p, e p ≤ π₀.e p) : ∃ π, Clips π π₀ ∧ π.e = e ∧ π.label = g := by
  have fr {a : Fin k → P → ℝ} (f : Y.IsFrame π₀.e a) : Y.IsFrame e (e ⊓ a ·) := ⟨fun i => inf_div h.div (f.div i), fun i p => le_inf (h.nonneg p) (f.nonneg i p),
    fun _ _ => inf_le_left, fun p => (f.zero p).imp fun _ z => by simpa [z] using h.nonneg p, fun i j => (f.flat i j).imp fun v c => ⟨c.1, fun p m => by
      have m : a i p < e p ∧ a j p < e p := by simpa using m
      simp [← c.2 ⟨m.1.trans_le (l p), m.2.trans_le (l p)⟩, m.1.le, m.2.le]⟩⟩
  refine ⟨⟨e, g, _, _, π₀.main, π₀.two_le, h, fr π₀.left, fr π₀.right, fun p j => ?_⟩, ⟨l, fun _ _ => rfl, fun _ _ => rfl, rfl⟩, rfl, rfl⟩
  have := π₀.twice p j; have := l p; have := π₀.left.nonneg j p; have := π₀.right.nonneg j p; have : 0 ≤ e p := h.nonneg p
  simp only [Pi.inf_apply]; clear fr l; grind

theorem null_clips {e e' e₀ e₀' a a' a₀ a₀' : P → ℝ} {E : Set P} (z : X a₀ - X a₀' ∈ Y.null (E.indicator ((e₀ - a₀) ⊓ (e₀' - a₀'))))
    (m : ∀ p, 0 < e p → 0 < e' p → p ∈ E) (l : ∀ p, e p ≤ e₀ p) (l' : ∀ p, e' p ≤ e₀' p) (h : ∀ p, a p = min (e p) (a₀ p)) (h' : ∀ p, a' p = min (e' p) (a₀' p))
    (pos : ∀ p, 0 ≤ a p) (pos' : ∀ p, 0 ≤ a' p) (d : a ∈ Y.Div ∧ a' ∈ Y.Div ∧ a₀ ∈ Y.Div ∧ a₀' ∈ Y.Div) : X a - X a' ∈ Y.null ((e - a) ⊓ (e' - a')) := by
  obtain ⟨_, _, _, _⟩ := d
  have on (p) (q : 0 < ((e - a) ⊓ (e' - a')) p) : a p = a₀ p ∧ a' p = a₀' p ∧ p ∈ E := by
    simp only [Pi.inf_apply, Pi.sub_apply] at q; specialize h p; specialize h' p; specialize m p; specialize pos p; specialize pos' p; clear z; grind
  rw [← toChow_eq, mk_X, mk_X, cls_congr fun p q => (on p q).1, cls_congr fun p q => (on p q).2.1]
  refine toChow_eq.2 (null_mono z fun p q => ?_)
  obtain ⟨x, y, m⟩ := on p q
  exact (min_le_min (sub_le_sub (l p) x.ge) (sub_le_sub (l' p) y.ge)).trans_eq (Set.indicator_of_mem m ((e₀ - a₀) ⊓ (e₀' - a₀'))).symm

end

variable {n N : ℕ} {P ι : Type} [Divisors P] {Ω : Set P} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n]
  {c : P → Chain n} {τ : P → ℝ → ℝ} {S U V : Ω → ℝ} {σ R : ℝ} {f : Lattices n N → ℝ} {K : Charts Ω c τ N} {I : Finset ℕ} {x : Frame n} {p : Ω} {i : frames n}

variable (K) in
def IsFine : Prop := ∀ g : GL (Fin n) ℝ, ‖g.1 - 1‖ ≤ max K.δ K.ε → |spot (span N (g, 1))| ≤ 1 / 24

theorem exists_fine (h : Places Ω c τ) {Φ : Matrix (Fin n) (Fin n) ℝ → Prop} (e : ∀ᶠ a in 𝓝 1, Φ a) :
    ∃ K : Charts Ω c τ N, IsFine K ∧ ∀ a, ‖a - 1‖ ≤ K.ε → Φ a := by
  have : ∀ᶠ a : Matrix (Fin n) (Fin n) ℝ in 𝓝 1, abs (-Real.log |a.det|) ≤ 1 / 24 :=
    (continuous_id.matrix_det.abs.continuousAt.log (by simp)).neg.abs.eventually_le_const (by simp)
  obtain ⟨r, pos, b⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (this.and e)
  obtain ⟨K, l⟩ := exists_charts (N := N) h.units h.two (fun p m => h.fixed ⟨p, m⟩) (fun p m => h.sharp ⟨p, m⟩) (fun p m => h.tropical ⟨p, m⟩) pos
  exact ⟨{ K with δ := min K.δ r, pos := lt_min K.pos pos, isChart i := { K.isChart i with core := fun l => (K.isChart i).core (le_min_iff.1 l).1 } },
    fun _ m => (b (mem_closedBall_iff_norm.2 (m.trans (max_le (min_le_right ..) l)))).1, fun _ m => (b (mem_closedBall_iff_norm.2 (m.trans l))).2⟩

theorem in_here (q : 0 < (K.patch i).e p) : In N (view (c p) 1) (here K i p) := ⟨(K.isChart i).stays q, (K.isChart i).accurate q⟩

theorem here_mem (q : 0 < (K.patch i).e p) : here K i p ∈ frames n := mul_mem i.2 ((K.isChart i).linear q)

theorem le_here (q : 0 < (K.patch i).e p) : (K.patch i).e p ≤ duration (look (view (c p) 1) (here K i p)) - (c p).zp N :=
  ((K.isChart i).le q).trans_eq (congrArg _ view_zParameter)

theorem eq_here (t : In N (view (c p) 1) x) (l : (c p).zp N < duration (look (view (c p) 1) x)) (m : span N x ∈ K.core i) :
    (K.patch i).e p = duration (look (view (c p) 1) x) - (c p).zp N ∧ K.point i p = span N x := by
  obtain ⟨g, e, b⟩ := m
  obtain ⟨s, a, d⟩ := same_tube e.symm t.1 t.2
  obtain ⟨u, v⟩ := (K.isChart i).core b s a (by rwa [view_zParameter, d])
  exact ⟨by rw [v, view_zParameter, d], by rw [← e, Charts.point, move, u]⟩

theorem point_here (t : In N (view (c p) 1) x) (q : 0 < (K.patch i).e p) (a : |spot (K.point i p) - σ| ≤ 1 / 3) (b : |spot (span N x) - σ| ≤ 1 / 3) :
    K.point i p = span N x := span_unique (in_here q).1 t.1 (in_here q).2 t.2 (by
  rw [show (look _ _).zp N = (c p).zp N by simp [← view_toGL]]; exact sub_pos.1 (q.trans_le (le_here q))) (by
  change |spot (K.point i p) - _| < _; have := Real.log_two_gt_d9; clear q; grind)

variable (K I σ R) in
structure IsParts : Prop where
  near {l : ℕ} {p : Ω} : l ∈ I → 0 < (K.patch (K.net.chart l)).e p → |spot (K.point (K.net.chart l) p) - σ| ≤ 1 / 3
  sum {x : Frame n} : x ∈ frames n → size x.1 ≤ R → |spot (span N x) - σ| ≤ 1 / 4 → ∑ l ∈ I, K.net.part l (span N x) = 1 ∧ ∀ l ∉ I, K.net.part l (span N x) = 0

theorem IsFine.exists_parts (h : IsFine K) (σ R) : ∃ I, IsParts σ R K I := by
  obtain ⟨M, b⟩ := K.exists_bumps.choose_spec.2
  obtain ⟨m, hm⟩ := exists_nat_ge ((2 * R) ^ M)
  refine ⟨{l ∈ range m | |spot (span N (K.net.chart l).1) - σ| ≤ 7 / 24}, fun {l p} o q => ?_, fun {x} mx s near => ?_⟩
  · have a := h _ (le_max_of_le_right ((K.isChart _).near q)); have b := (mem_filter.1 o).2
    rw [Charts.point, move, spot_mul]; clear * - a b; grind
  obtain ⟨j, l, e⟩ := b x mx
  have := one_le_size x.1
  grw [s, hm] at l
  replace l : j < m := mod_cast l
  have out (i) (o : i ∉ {l ∈ range m | |spot (span N (K.net.chart l).1) - σ| ≤ 7 / 24}) : K.net.part i (span N x) = 0 := by_contra fun z => by
    obtain ⟨g, eq, b⟩ := K.net.part_core i 1 (show (K.net.part i * 1) (span N x) ≠ 0 by simpa)
    refine o (mem_filter.2 ⟨mem_range.2 (not_le.1 fun b => z (K.net.part_eq_zero (l.trans_le b) e)), ?_⟩)
    have a := h _ (le_max_of_le_left b)
    rw [← eq, spot_mul] at near; clear * - a near; grind
  refine ⟨(sum_subset (filter_subset ..) fun i _ => out i).trans ?_, out⟩
  rw [← Finset.sum_apply, K.net.sum_part, Pi.sub_apply, K.net.prod_eq_zero l e]; simp

theorem IsParts.total (h : IsParts σ R K I) (t : In N (view (c p) 1) x) (l : (c p).zp N < duration (look (view (c p) 1) x)) (b : |spot (span N x) - σ| ≤ 1 / 3) :
    ∑ l ∈ univ.filter fun l : I => 0 < (K.patch (K.net.chart l)).e p, K.net.part l (K.point (K.net.chart l) p) = ∑ l ∈ I, K.net.part l (span N x) := by
  rw [sum_filter, ← sum_coe_sort I]
  refine sum_congr rfl fun i _ => ?_
  split <;> rename_i q
  · rw [point_here t q (h.near i.2 q) b]
  · exact by_contra fun z => q ((eq_here t l (K.net.part_core i 1 (by simpa using Ne.symm z))).1 ▸ sub_pos.2 l)

variable (K S f) in
def total : Rule Ω := (K.net.test · f S ·)

variable (K f) in
abbrev share (l : ℕ) := K.atlas.weight (K.net.chart l) (K.net.part l * f)

theorem share_eq (w : IsWeight f) {l} (q : 0 < (K.patch (K.net.chart l)).e p) :
    share f K l ((K.patch (K.net.chart l)).label p) = (K.net.part l * f) (K.point (K.net.chart l) p) :=
  Atlas.weight_eq (A := K.atlas) (K.net.part_smooth _ (w.smooth K)) q

variable (h : IsFibre N c τ S) (w : IsSmall f σ)
include h w

theorem share_admits (l) : ∃ C, (K.patch (K.net.chart l)).Admits (share f K l) S C := (h.admits K σ).imp fun _ a =>
  a.patch (K.net.part_smooth _ (w.weight.smooth K)) (K.net.part_core _ _) fun _ z => w.spot (right_ne_zero_of_mul z)

theorem IsFine.exists_sum (fine : IsFine K) : ∃ R I, IsParts σ R K I ∧ (∀ z, (∑ l ∈ I, K.net.part l z) * f z = f z) ∧
    total S f K - ∑ l : I, far S (K.patch (K.net.chart l)) (share f K l) ∈ zero (space Ω) S S := by
  obtain ⟨R, r⟩ := w.compact
  obtain ⟨I, pa⟩ := fine.exists_parts σ R
  have key {z} (o : f z ≠ 0) : ∑ l ∈ I, K.net.part l z = 1 ∧ ∀ l ∉ I, K.net.part l z = 0 := by obtain ⟨x, m, rfl, s⟩ := r z o; exact pa.sum m s (w.spot o)
  refine ⟨R, I, pa, fun z => by by_cases o : f z = 0; exacts [by simp [o], by rw [(key o).1, one_mul]], mem_zero.2 ?_⟩
  filter_upwards [eventually_countable_forall.2 fun l : {l // l ∉ I} => mem_zero.1 <| far_main (share_admits (K := K) h w l).choose_spec h.div le_rfl fun p _ _ q o => by
    rw [share_eq w.weight q] at o; exact absurd ((key (right_ne_zero_of_mul o)).2 l l.2) (left_ne_zero_of_mul o)] with T z a χ t M m
  simp only [Pi.sub_apply, Finset.sum_apply, sub_eq_zero]
  exact (tsum_eq_sum fun l o => z ⟨l, o⟩ a χ t M m).trans (sum_coe_sort I _).symm

theorem IsFine.piecewise (fine : IsFine K) : total S f K ∈ piecewise (space Ω) S S :=
  let ⟨_, _, _, _, z⟩ := fine.exists_sum h w; piecewise_congr (sum_piecewise h.div fun _ => far_piecewise (share_admits h w _).choose_spec) z

theorem IsFine.partition [Fintype ι] (fine : IsFine K) (dU : U ∈ (space Ω).Div) (dV : V ∈ (space Ω).Div) (pV : ∀ p, 0 ≤ V p) (un : Under τ S U σ) (C : ℝ)
    {π : ι → Patch (space Ω) (frank n) (Flat.Label n)} {v : ι → Weight _} {y : ι → frames n} (cl : ∀ l, Clips (π l) (K.patch (y l)))
    (near : ∀ l p, 0 < (π l).e p → |spot (K.point (y l) p) - σ| ≤ 1 / 3)
    (big : ∀ l p, 0 < S p → 0 < (π l).e p → v l ((π l).label p) ≠ 0 → duration (look (view (c p) 1) (here K (y l) p)) ≤ (π l).e p + C * V p)
    (sum : ∀ p, 0 < S p → ∀ x ∈ frames n, In N (view (c p) 1) x → C * V p < duration (look (view (c p) 1) x) → |spot (span N x) - σ| ≤ 1 / 3 →
      ∑ l with 0 < (π l).e p, v l ((π l).label p) = f (span N x)) :
    ∀ᶠ c : ℝ in atTop, ∀ B ∈ (space Ω).Div, ∀ t : ι → Rule Ω, (∀ l, Fits S B U V c (π l) (v l) (t l)) →
      total S f K - ∑ l, t l ∈ zero (space Ω) S (B ⊓ (U - (128 * c ^ 3) • V)) := by
  obtain ⟨R, I, pa, one, z⟩ := fine.exists_sum h w
  filter_upwards [un, eventually_ge_atTop 2, eventually_ge_atTop (2 * |C|)] with a un two le B dB t fits
  let ρ := Sum.elim (fun l : I => K.patch (K.net.chart l)) π
  let x := Sum.elim (fun l : I => K.net.chart l) y
  have clip : ∀ α, Clips (ρ α) (K.patch (x α)) := Sum.rec (fun _ => .refl _) cl
  have nr : ∀ α p, 0 < (ρ α).e p → |spot (K.point (x α) p) - σ| ≤ 1 / 3 := Sum.rec (fun l _ => pa.near l.2) near
  have up {α p} (q : 0 < (ρ α).e p) := q.trans_le ((clip α).le p)
  have same (α β p) (q : 0 < (ρ α).e p) (q' : 0 < (ρ β).e p) : K.point (x α) p = K.point (x β) p := point_here (in_here (up q')) (up q) (nr α p q) (nr β p q')
  have := cancel (π := ρ) (w := Sum.elim (fun l : I => share f K l) v) (t := Sum.elim (fun l : I => far S (K.patch (K.net.chart l)) (share f K l)) t)
    (r := Sum.elim 1 (-1)) (c := a) h.div dB dU dV pV (by linarith) (Sum.rec (fun l => far_fits (share_admits h w _).choose_spec dU dV pV (by linarith) fun p s q o => ?_) fits)
    (fun β p s l => ?_)
    (fun α β i j => null_clips (K.atlas.left (x α) (x β) i j) (same α β) (clip α).le (clip β).le ((clip α).a i) ((clip β).a j) ((ρ α).left.nonneg i) ((ρ β).left.nonneg j)
      ⟨(ρ α).left.div i, (ρ β).left.div j, (K.patch _).left.div i, (K.patch _).left.div j⟩)
    fun α β i j => null_clips (K.atlas.right (x α) (x β) i j) (same α β) (clip α).le (clip β).le ((clip α).b i) ((clip β).b j) ((ρ α).right.nonneg i) ((ρ β).right.nonneg j)
      ⟨(ρ α).right.div i, (ρ β).right.div j, (K.patch _).right.div i, (K.patch _).right.div j⟩
  on_goal 3 => convert add_mem (zero_all z) this using 1; simp [sub_eq_add_neg, add_assoc]
  · replace o := (share_eq w.weight q).symm.trans_ne o
    have e : (K.patch (K.net.chart l)).e p + (K.patch (K.net.chart l)).main p = τ p (spot (K.point (K.net.chart l) p)) := by
      rw [(K.isChart _).main q, (K.of_core q (K.net.part_core _ _ o)).1, view_zParameter, h.level p s, sub_zero]; exact add_sub_cancel ..
    change _ ≤ a * ((K.patch (K.net.chart l)).e p + (K.patch (K.net.chart l)).main p + _)
    rw [e]
    exact (un p _ s (w.spot (right_ne_zero_of_mul o)) (h.level p s ▸ h.lt_graph K q)).trans (by nlinarith [pV p])
  have deep : 2 * (C * V p) < (ρ β).e p := by grw [← l, ← le, ← le_abs_self, mul_assoc]; exacts [pV p, pV p]
  have q : 0 < (ρ β).e p := (mul_nonneg (by linarith) (pV p)).trans_lt l
  have e := ((clip β).le p).trans (le_here (up q))
  rw [h.level p s] at e
  refine ⟨?_, fun α q' o => ?_⟩
  · have x := pa.total (in_here (up q)) (by linarith [h.level p s]) (nr β p q) ▸ one _
    have y := sum p s _ (here_mem (up q)) (in_here (up q)) (by linarith) (nr β p q)
    refine Eq.trans ?_ (sub_eq_zero.2 (x.trans y.symm))
    rw [sub_eq_add_neg, ← sum_neg_distrib, sum_mul]
    simp only [sum_filter, Fintype.sum_sum_type]
    congr 1 <;> refine sum_congr rfl fun l _ => if_ctx_congr .rfl (fun q' => ?_) fun _ => rfl
    exacts [(one_mul _).trans ((share_eq w.weight q').trans (congrArg (K.net.part l (K.point (K.net.chart l) p) * f ·) (same (.inl l) β p q' q))), neg_one_mul _]
  have : duration (look (view (c p) 1) (here K (x α) p)) ≤ (ρ α).e p + (ρ β).e p / 2 := by
    obtain l | l := α
    · have : (ρ (.inl l)).e p = duration (look (view (c p) 1) (here K (x (.inl l)) p)) - _ :=
        (K.of_core q' (K.net.part_core _ _ ((share_eq w.weight q').symm.trans_ne o))).1
      rw [view_zParameter, h.level p s] at this; linarith
    · exact (big l p s q' o).trans (add_le_add le_rfl (by linarith))
  rw [(same_tube (x := here K (x β) p) (y := here K (x α) p) (same β α p q q') (in_here (up q)).1 (in_here (up q)).2).2.2] at this
  nlinarith

end FormsAsCovers.Summit.Hecke
