import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ExpressionWeight
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Degree
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.SturmLargeNumbers

namespace SteinbergRankThree.Surface.Ext
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Maass Real

variable {K K' : Lin} [Tensor K] [Complete K] [Tensor K'] [Complete K'] [IsRich K'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {S : Surface K G P} {S' : Surface K' G P'} (e : S.Ext S') (v : S'.Var) {w μ : ℝ} {α : Profile G} {R Z : Set Site}

structure Tame (C : ℝ) (B : ℝ → P → K.Sub Unit) : Prop where
  hasValue (s) : e.HasValue v (B s) (e.value v (B s))
  pos : 0 < C
  degree (s) : (v.degreeGauge (exp s * C)).IsBoundedOnFrames (e.value v (B s)) (exp s * C)
  jets {ε : ℝ} : 0 < ε → ∀ᶠ β : Profile G in thin G, ∀ s, (v.jetGauge (exp s * C) (exp s • β)).IsBoundedOnFrames (e.value v (B s)) ε

variable {e v}

theorem Tame.deficit_le {C B T} (h : e.Tame v C B) (s) (m : T ∈ v.frames) (o : On T.sitesᶜ (e.value v (B s))) :
    v.deficit T (e.value v (B s)) ≤ exp s * C / T.width := by
  obtain t | t := le_total (exp s * C) T.width
  · exact (le_div_iff₀' T.width_pos).2 ((h.degree s).2 T ⟨m, t⟩ o)
  · exact (sub_le_self _ (div_nonneg (rk_nonneg _) (rk_nonneg _))).trans ((rk_mono le_top).trans (by simpa [one_le_div T.width_pos]))

theorem Under.hasValue_mix (u : e.Under v) {J : Type} [Fintype J] (Q : Maass.Partition K J) {B : J → P → K.Sub Unit} {A : J → K'.Sub Unit}
    (h : ∀ a, e.HasValue v (B a) (A a)) : e.HasValue v (fun x => Q.mix (B · x)) ((Q.image e.emb.toEmb).mix A) := by
  unfold Partition.mix
  induction (Finset.univ : Finset J) using Finset.cons_induction with
  | empty => simpa using u.hasValue (κ := Unit) ⊥
  | cons a s _ k => simpa using! ((h a).inf (u.hasValue (Q a))).sup k

theorem Under.hasValue_sorted (u : e.Under v) {B : ℕ → P → K.Sub Unit} {A : ℕ → K'.Sub Unit} (h : ∀ j, e.HasValue v (B j) (A j)) :
    ∀ n r, e.HasValue v (fun x => sorted (B · x) n r) (sorted A n r)
  | _, 0 => by simpa using u.hasValue (κ := Unit) ⊤
  | 0, _ + 1 => by simpa using u.hasValue (κ := Unit) ⊥
  | n + 1, r + 1 => by simpa only [sorted_succ] using (u.hasValue_sorted h n (r + 1)).sup ((u.hasValue_sorted h n r).inf (h n))

variable [Datum] (u : e.Under v) (p : Coordinates.Pattern K) (z : Z.Countable) (r : R.Countable) (d : Disjoint Z R) (l : p.label.In (On R))
include u z r d l

theorem Under.exists_sorted {I : P → K.Sub Unit} (h : S.Built w α I μ) (pw : 0 < w) (a : 0 < α.area) (n : ℕ) [NeZero n] :
    ∃ B A, e.HasValue v B A ∧ (∀ x, dist (B x) (p.label.integral (shadow Z (.ind (I x)))) ≤ √(n : ℝ)⁻¹) ∧ (v.degreeGauge w).IsBoundedOnFrames A (8 * w * μ) ∧
      ∀ β, ∀ φ ≤ α, InGraphs α β φ → (v.jetGauge w β).IsBoundedOnFrames A (2 * (1 - φ.area / α.area) * (n * (3 ^ n * μ))) := by
  obtain ⟨U, c, o⟩ := Site.exists_large h.eventually_on
  obtain ⟨g, k, f⟩ := exists_copies ℕ z (c.mono (Set.sdiff_subset (t := Z))) r Set.disjoint_sdiff_right
  have off {L : Lin} [Tensor L] {X : L.Sub Unit} (o : On U X) (j) : On Rᶜ (perm (g j) X) :=
    On.mono (On.image (On.mono o (Set.subset_union_right.trans Set.union_sdiff_self.ge : U ⊆ Z ∪ U \ Z)) (g j)) <| by
      rw [Set.image_union, Site.image_of_fix (k.fix j)]; exact Set.union_subset d.subset_compl_right (f j).subset_compl_left
  obtain ⟨A, i, b⟩ := h.exists_value u
  have m := u.hasValue_mix (p.slots n) fun k => u.hasValue_sorted (fun j => i.copy (g j)) n (k + 1)
  refine ⟨_, _, m, fun x => p.dist_mix_sorted k (On.mono (o x) (by simp)) l d (off (o x)) n, ?_, fun β φ t q => ?_⟩
  · exact Var.degreeGauge_mix (fun _ => u.const ⟨_, trivial, rfl⟩) r (fun _ => e.emb.on (l _)) (fun k => by simpa [Partition.image] using p.rk_slot k)
      (fun j => (b _ (8 * w) (by positivity) fun T m f t => t ▸ v.degreeGauge_K m f).copy _) (off (i.on c o))
  obtain ⟨A', i', b'⟩ := (Built.mix (fun k : Fin n => .sorted (fun j => h.copy (g j)) n (k + 1)) (p.slots n)).exists_value u
  have := sub_nonneg.2 ((div_le_one a).2 (Divisor.area_mono t))
  rw [m.unique i']
  simpa using b' _ (2 * (1 - φ.area / α.area)) (by positivity) fun T m f j => (j ▸ v.jetGauge_K m f q t).mono (le_of_eq (by field_simp))

theorem Under.tame (pw : 0 < w) (pm : 0 ≤ μ) {B : ℝ → P → K.Sub Unit} (h : ∀ ε > 0, ∃ α : Profile G, 0 < α.area ∧ ∀ s, ∃ I,
    S.Built (exp s * w) (exp s • α) I μ ∧ ∀ᶠ x in S.generic, dist (p.label.integral (shadow Z (.ind (I x)))) (B s x) ≤ ε) : e.Tame v ((8 * μ + 1) * w) B := by
  have key (ε) (q : 0 < ε) : ∀ᶠ β in thin G, ∀ s, ∃ B' A, e.HasValue v B' A ∧ (∀ᶠ x in S.generic, dist (B' x) (B s x) ≤ ε) ∧
      (v.degreeGauge (exp s * w)).IsBoundedOnFrames A (8 * (exp s * w) * μ) ∧ (v.jetGauge (exp s * w) (exp s • β)).IsBoundedOnFrames A ε := by
    obtain ⟨α, a, h⟩ := h _ (half_pos q)
    obtain ⟨n, n0, t⟩ := ((eventually_ne_atTop 0).and ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt.eventually_le_const (u := ε / 2) (by simpa))).exists
    have := NeZero.mk n0
    obtain ⟨δ, k, pd⟩ := (((((α.tendsto_area_lower.div_const α.area).const_sub 1).const_mul 2).mul_const (n * (3 ^ n * μ))).eventually_le_const (u := ε)
      (by simpa [a.ne'])).filter_mono (nhdsWithin_le_nhds (s := .Ioi 0)) |>.and self_mem_nhdsWithin |>.exists
    filter_upwards [thin_inGraphs α pd] with β g s
    obtain ⟨I, b, c⟩ := h s
    have x := exp_pos s
    obtain ⟨B', A, i, j, m, o⟩ := u.exists_sorted p z r d l b (by positivity) (by simp [x.le, x, a]) n
    refine ⟨B', A, i, c.mono fun x c => (dist_triangle ..).trans ((add_le_add ((j x).trans t) c).trans (by simp)), m,
      (o _ _ (fun u => by simpa [x.le, x] using α.lower_le_self δ u) (g.smul _)).mono ?_⟩
    simpa [x.le, mul_div_mul_left] using k
  have i (s) := hasValue_of_near (e := e) (v := v) (B := B s) fun ε q => let ⟨_, h⟩ := (key ε q).exists; let ⟨_, _, a, b, _⟩ := h s; ⟨_, _, a, b⟩
  have x (s) : 0 < exp s * w := by positivity
  refine ⟨i, by positivity, fun s => ⟨(i s).field, fun T m o => ?_⟩, fun {ε} q => ?_⟩
  · refine ((Var.degreeGauge_of_near (w := exp s * w) (c := 8 * (exp s * w) * μ) (i s).field fun ε q => ?_).2 T
      ⟨m.1, by nlinarith [x s, m.2]⟩ o).trans (by linarith [x s])
    obtain ⟨_, h⟩ := (key ε q).exists
    obtain ⟨_, A, a, b, c, -⟩ := h s
    exact ⟨A, c, a.dist_le (i s) b⟩
  filter_upwards [key (ε / 3) (by positivity)] with β h s
  obtain ⟨_, A, a, b, -, c⟩ := h s
  exact ⟨(i s).field, fun T m o => ((c.jets_near (i s).field (a.dist_le (i s) b)).2 T ⟨m.1, m.2.1, by nlinarith [x s, m.2.2]⟩ o).trans (by linarith)⟩

end SteinbergRankThree.Surface.Ext
