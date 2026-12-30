import Gln.GaussianModel.MaassForms.Reduction.Valuation.Excess
import Gln.GaussianModel.Foundations.Integers.Basic

namespace Maass.Reduction.Valuation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Sheaf Filter Topology MeasureTheory Remote
open Set (Ioi Iic Ioc univ)
open scoped ENNReal
noncomputable section

theorem real_lt_bounds (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a : ℝ≥0∞) :
    (μ.prod ν).real {e | e.1 < e.2} - (1 - μ.real (Ioi 0)) * ν.real (Ioi 0) ∈
      Set.Icc ((μ.real (Ioi 0) - μ.real (Ioi a)) * ν.real (Ioi a)) (μ.real (Ioi 0) - μ.real (Ioi a) + ν.real (Ioi a)) := by
  have e : μ.real (Ioi 0) - μ.real (Ioi a) = μ.real (Ioc 0 a) := by rw [← measureReal_sdiff (by simp) measurableSet_Ioi]; simp
  have z : 1 - μ.real (Ioi 0) = μ.real (Iic 0) := by rw [← probReal_compl_eq_one_sub measurableSet_Ioi]; simp
  rw [e, z]; constructor
  · rw [le_sub_iff_add_le, ← measureReal_prod_prod, ← measureReal_prod_prod,
      ← measureReal_union (Set.disjoint_left.2 fun _ h k => h.1.1.not_ge k.1) (measurableSet_Iic.prod measurableSet_Ioi)]
    exact measureReal_mono (by rintro _ (h | h); exacts [h.1.2.trans_lt h.2, h.1.out.trans_lt h.2])
  · have : {e : ℝ≥0∞ × ℝ≥0∞ | e.1 < e.2} ⊆ Ioc 0 a ×ˢ univ ∪ univ ×ˢ Ioi a ∪ Iic 0 ×ˢ Ioi 0 := fun e (h : e.1 < e.2) => by
      simp only [Set.mem_union, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioi, Set.mem_Iic, Set.mem_univ]; have := pos_of_gt h; grind
    simpa using ((measureReal_mono (μ := μ.prod ν) this).trans (measureReal_union_le ..)).trans (add_le_add_left (measureReal_union_le ..) _)

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {a b : ℝ}

theorem exists_continuous_between (F : L.Sheaf ι) (p : 0 ≤ a) (l : a < b) :
    ∃ u : L.Place → ℝ, Continuous u ∧ ∀ v, tail F v b ≤ u v ∧ u v ≤ tail F v a := by
  obtain ⟨g, z, o, m⟩ := exists_continuous_zero_one_of_isClosed (isClosed_Iic (a := ENNReal.ofReal a)) (isClosed_Ici (a := .ofReal b))
    (Set.Iic_disjoint_Ici.2 ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg p).2 l).not_ge)
  refine ⟨_, continuous_law F g.continuous, fun v => ?_⟩
  have i : Integrable g (law F v) := g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [tail, ← integral_indicator_one measurableSet_Ioi]
  refine ⟨integral_mono ((integrable_const 1).indicator measurableSet_Ioi) i fun e => ?_,
    integral_mono i ((integrable_const 1).indicator measurableSet_Ioi) fun e => ?_⟩ <;> simp only [Set.indicator] <;> split_ifs with h
  exacts [(o (Set.Ioi_subset_Ici_self h)).ge, (m e).1, (m e).2, (z (x := e) (by simpa using h)).le]

def below (v : L.Place) (f : Mat ι Unit) (g : Mat κ Unit) (Y : L.Sub ι) (B : L.Sub κ) : ℝ :=
  rk Y - rk ((val v (Y.prod B ⊓ ker (f.comp .fst - g.comp .snd))).map .fst) - rk ((val v Y).map f) * (1 - rk ((val v B).map g))

variable (f : Mat ι Unit) (g : Mat κ Unit) {Y : L.Sub ι} {B : L.Sub κ} (y : Bdl Y) (hB : Bdl B) (i : Indep B Y)
include y hB i

theorem ae_below : ∀ᵐ v : L.Place, ∀ a, below v f g Y B ∈ Set.Icc ((share ((sheaf Y).map f) v - tail ((sheaf Y).map f) v a) * tail ((sheaf B).map g) v a)
    (share ((sheaf Y).map f) v - tail ((sheaf Y).map f) v a + tail ((sheaf B).map g) v a) := by
  have k : Bdl (ker (f.comp .fst - g.comp .snd) : L.Sub _) := Bdl.comap (Class.bot _)
  have e : sheaf Y ⊓ ((sheaf B).map g).comap f = (sheaf (Y.prod B ⊓ ker (f.comp .fst - g.comp .snd))).map .fst := by
    rw [sheaf_inf (Bdl.prod y hB) k, sheaf_prod y hB, sheaf_ker]
    ext x; rw [mem_map_fst]; simp [Lin.Sub.Rel, sub_eq_zero, and_assoc, eq_comm (a := f.app x)]
  obtain ⟨S, o, o'⟩ := i
  filter_upwards [tail_inf_comap f y (Lies.apart_compl (Class.map _ (f := g) (lies_sheaf o)) (lies_sheaf o')), ae_tail_zero ((sheaf Y).map f),
    ae_tail_zero ((sheaf B).map g), ae_tail_zero (sheaf Y ⊓ ((sheaf B).map g).comap f)] with v h p q r a
  rw [r, e, share_map _ _ (Bdl.inf (Bdl.prod y hB) k)] at h
  simp only [tail, ENNReal.ofReal_zero] at p q
  have := real_lt_bounds (law ((sheaf Y).map f) v) (law ((sheaf B).map g) v) (.ofReal a)
  rw [p, q] at this
  convert! this using 1
  rw [below, share_map _ _ y, share_map _ _ hB]; simp only [Nat.card_unique, Nat.cast_one]; linarith

theorem below_bounds (p : 0 ≤ a) (l : a < b) (v : L.Place) :
    below v f g Y B ∈ Set.Icc ((share ((sheaf Y).map f) v - tail ((sheaf Y).map f) v a) * tail ((sheaf B).map g) v b)
      (share ((sheaf Y).map f) v - tail ((sheaf Y).map f) v b + tail ((sheaf B).map g) v a) := by
  obtain ⟨m, l, l'⟩ := exists_between l
  have all {u w : L.Place → ℝ} (h : ∀ᵐ v, u v ≤ w v) (c : Continuous u) (d : Continuous w) : u v ≤ w v :=
    (Measure.dense_of_ae h).induction (fun _ => id) (isClosed_le c d) v
  have : Continuous (below · f g Y B) := by unfold below; fun_prop
  constructor
  · obtain ⟨u, _, hu⟩ := exists_continuous_between ((sheaf Y).map f) p l
    obtain ⟨w, _, hw⟩ := exists_continuous_between ((sheaf B).map g) (p.trans l.le) l'
    refine le_trans ?_ (all (u := fun v => (share ((sheaf Y).map f) v - u v) * w v) ?_ (by fun_prop) this)
    · exact mul_le_mul (sub_le_sub_left (hu v).2 _) (hw v).1 (by simp) (sub_nonneg.2 ((hu v).2.trans (tail_le_share ..)))
    · exact (ae_below f g y hB i).mono fun v h => (h m).1.trans'
        (mul_le_mul (sub_le_sub_left (hu v).1 _) (hw v).2 ((tail_nonneg ..).trans (hw v).1) (sub_nonneg.2 (tail_le_share ..)))
  · obtain ⟨u, _, hu⟩ := exists_continuous_between ((sheaf Y).map f) (p.trans l.le) l'
    obtain ⟨w, _, hw⟩ := exists_continuous_between ((sheaf B).map g) p l
    refine (all (w := fun v => share ((sheaf Y).map f) v - u v + w v) ?_ this (by fun_prop)).trans (by linarith [hu v, hw v])
    exact (ae_below f g y hB i).mono fun v h => by linarith [hu v, hw v, (h m).2]

omit y hB i

variable {Z : Flow} {N : SubField L} (σ : Acts Z N) {v : L.Place} {z : Z}

theorem below_act (h : z ∈ σ.periods v) (y : N Y) (m : N B) : below v f g (σ z Y) (σ z B) = below v f g Y B := by
  have k : Neutral (ker (f.comp .fst - g.comp .snd) : L.Sub _) := Class.comap _ (Class.bot _)
  have := h _ _ (N.inf (N.prod y m) (σ.constants_le k))
  rw [(σ z).map_inf (N.prod y m) (σ.constants_le k), σ.const z k, (σ z).map_prod y m] at this
  rw [below, this, h _ _ y, h _ _ m, (σ z).rk_eq y, below]

theorem excessAtDepth₂_act_le (h : z ∈ σ.periods v) (m : N B) (hB : Bdl B) (hB' : Bdl (σ z B))
    (dense : ∀ X : L.Sub Unit, N X → X ∈ closure {X | N X ∧ Bdl X ∧ Bdl (σ z X)}) (pa : 0 < a) (pb : 0 < b) {X Y : L.Sub Unit} (x : N X) (y : N Y) :
    excessAtDepth₂ v (b / 2) (σ z X) (σ z Y) * tail ((sheaf (σ z B)).map g) v b ≤ excessAtDepth₂ v a X Y + tail ((sheaf B).map g) v (a / 2) := by
  obtain ⟨X', hx, tx⟩ := mem_closure_iff_seq_limit.1 (dense X x); obtain ⟨Y', hy, ty⟩ := mem_closure_iff_seq_limit.1 (dense Y y)
  have lim (a) {X' Y' : ℕ → L.Sub Unit} {X Y} (x : Tendsto X' atTop (𝓝 X)) (y : Tendsto Y' atTop (𝓝 Y)) :
      Tendsto (fun n => excessAtDepth₂ v a (X' n) (Y' n)) atTop (𝓝 (excessAtDepth₂ v a X Y)) :=
    ((continuous_excAt v a continuous_fst continuous_snd).tendsto (X, Y)).comp (x.prodMk_nhds y)
  have act {X' : ℕ → L.Sub Unit} {X} (t : Tendsto X' atTop (𝓝 X)) (x : N X) (h : ∀ n, N (X' n)) : Tendsto (fun n => σ z (X' n)) atTop (𝓝 (σ z X)) :=
    ((σ z).continuousOn X x).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t, .of_forall h⟩)
  refine le_of_tendsto_of_tendsto' ((lim _ (act tx x (hx · |>.1)) (act ty y (hy · |>.1))).mul_const _) ((lim a tx ty).add_const _) fun n => ?_
  obtain ⟨x, bx, bx'⟩ := hx n; obtain ⟨y, c, c'⟩ := hy n
  generalize X' n = U at x bx bx'; generalize Y' n = V at y c c'
  obtain ⟨S, n, o⟩ := exists_on (U.prod V)
  obtain ⟨k, o'⟩ := exists_on_compl n B
  have up := (below_bounds (.fst + .snd) g (Bdl.prod bx c) ((subbundle_perm_iff k).2 hB) (Indep.symm ⟨S, o, o'⟩) (half_pos pa).le (half_lt_self pa) v).2
  have lo := (below_bounds (.fst + .snd) g (Y := σ z (U.prod V)) (B := σ z (perm k B)) (by rw [(σ z).map_prod x y]; exact Bdl.prod bx' c')
    (by simpa [(σ z).map_perm k m]) (Indep.symm ⟨S, σ.on z (N.prod x y) o, σ.on z (N.perm_mem k m) o'⟩) (half_pos pb).le (half_lt_self pb) v).1
  have e (a) {U V : L.Sub Unit} (x : Bdl U) (y : Bdl V) : share ((sheaf (U.prod V)).map (.fst + .snd)) v - tail ((sheaf (U.prod V)).map (.fst + .snd)) v a =
      excessAtDepth₂ v a U V - exc (val v U) (val v V) := by
    rw [share_map _ _ (Bdl.prod x y), excAt_eq_rkAt, rkAt_eq _ _ _ (Bdl.prod x y), excess_val_eq]; ring
  have e' (B : L.Sub κ) : tail ((sheaf (perm k B)).map g) = tail ((sheaf B).map g) := by rw [← move_sheaf, ← Hom.map_map, tail_move]
  rw [below_act _ _ σ h (N.prod x y) (N.perm_mem k m), (σ z).map_prod x y, e _ bx' c', h _ _ x, h _ _ y, (σ z).map_perm k m, e'] at lo
  rw [e _ bx c, e'] at up
  nlinarith [exc_nonneg (val v U) (val v V), tail_le_one ((sheaf (σ z B)).map g) v b]

theorem ae_forall_rkAt_zero {κ : Type} [Finite κ] (f : Mat ι κ) {S : Set (L.Sub ι)} (h : TopologicalSpace.IsSeparable S) :
    ∀ᵐ v : L.Place, ∀ X ∈ S, rkAt v 0 f X = rk ((val v X).map f) := by
  obtain ⟨C, n, l⟩ := h
  filter_upwards [(ae_ball_iff n).2 fun X _ => ae_rkAt_zero f X] with v h X m
  exact closure_minimal (t := {X | rkAt v 0 f X = rk ((val v X).map f)}) h (isClosed_eq (by fun_prop) (by fun_prop)) (l m)

end
end Maass.Reduction.Valuation
