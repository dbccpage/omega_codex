import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.FaithfulFibres
import Gln.GaussianModel.SteinbergRankThree.Surface.Sections

noncomputable section
namespace SteinbergRankThree.Gauss.Lists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Fibre

section
variable {Ω : Lin} [Tensor Ω] {I : Type*} [Fintype I] {T R Z Y : Ω.Sub Unit} {K : I → Ω.Sub Unit} {S : Set Site}

theorem abs_sub_of_full {δ e d : ℝ} (t : On S T) (k : ∀ j, On S (K j)) (z : On Sᶜ Z) (y : On Sᶜ Y) (l : R ≤ T)
    (area : ∑ j, exc T (K j) ≤ rk T + d) (d0 : 0 ≤ d) (jets : ∑ j, exc R (K j ⊔ Z) ≤ e) (rank : rk T * rk Z ≤ rk R + d)
    (meet : rk (R ⊓ Y) ≤ δ + ∑ j, exc (R ⊓ Y) (K j)) (join : rk (R ⊔ T ⊓ Y) ≤ δ + ∑ j, exc (R ⊔ T ⊓ Y) (K j)) :
    |rk T * rk (Z ⊓ Y) - rk (R ⊓ Y)| ≤ δ + e + 2 * d := by
  have key (X U : Ω.Sub Unit) (x : X ≤ T) (u : On Sᶜ U) (h : ∀ j, exc X (K j ⊔ U) ≤ exc R (K j ⊔ Z)) : ∑ j, exc X (K j) ≤ e + rk T * rk U + d := by
    have (j : I) : exc X (K j) ≤ exc R (K j ⊔ Z) + exc T (K j) * rk U := by
      have a : exc X (T ⊓ (K j ⊔ U)) ≤ exc X (K j ⊔ U) := by grw [excess_inf_le₂, excess_eq_zero₂.2 x, zero_add]
      have b : exc (T ⊓ (K j ⊔ U)) (K j) = exc T (K j) * rk U := by
        have := excess_inf_sup_of_on_compl₂ t (k j) (Class.top _) u
        rw [inf_top_eq, excess_of_ge₂ le_top, excess_eq_rank_sub_rank_inf₂] at this
        rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right (le_sup_left (a := K j))]
        simp only [rk_top, Nat.card_unique, Nat.cast_one, excess_eq_rank_sub_rank_inf₂] at this ⊢; linarith
      linarith [excess_triangle₄ X (T ⊓ (K j ⊔ U)) (K j), h j]
    grw [sum_le_sum fun j _ => this j, sum_add_distrib, ← sum_mul, area, jets]
    · nlinarith [show rk U ≤ 1 by simpa using rk_mono (le_top (a := U))]
    · simp
  have a := key (R ⊓ Y) (Z ⊓ Y) (inf_le_left.trans l) (Class.inf _ z y) fun j => by
    have := inf_sup_pow (X := Z) (X' := Y) (Q := K j) (On.indep_compl (k j) z).symm (On.indep_compl (k j) y).symm
    simp only [pow_unit, sup_comm _ (K j)] at this
    grw [this, excess_inf_inf, excess_eq_zero₂.2 (le_sup_right (a := K j) (b := Y)), add_zero]
  have b := key (R ⊔ T ⊓ Y) (Z ⊔ Y) (sup_le l inf_le_left) (Class.sup _ z y) fun j => by
    grw [← sup_assoc, excess_sup_sup, excess_eq_zero₂.2 (inf_le_right (a := T)), add_zero]
  have c := rk_sup_add_inf R (T ⊓ Y)
  rw [← inf_assoc, inf_of_le_left l, (On.indep_compl t y).rk_inf] at c
  have := congrArg (rk T * ·) (rk_sup_add_inf Z Y)
  rw [abs_le]; constructor <;> linarith

end

class SmallTileData (G : HaarGroup) where
  V : Set G
  mem : V ∈ 𝓝 1
  R : ℝ

variable {F : Lin} [Tensor F] [Complete F] {G : HaarGroup} [slim : SmallTileData G] {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var)

structure Question where
  T : Frame F G P
  mem : T ∈ v.frames
  n : ℕ
  α : Fin n → Profile G
  fits (j) : S.Fits T (α j)
  thin (j) : tsupport (α j) ⊆ slim.V ∧ slim.R * (α j).peak ≤ T.width
  g : G
  δ : ℝ
  fills : ∃ x : Fin n → P, rk (T.space ⊓ univ.inf fun j => T.K (x j) (α j)) < δ
  (R Q X : F.Sub Unit)
  const_R : v.const R
  const_Q : v.const Q
  R_le : R ≤ T.space
  Q_le : Q ≤ T.space

variable {v} {B : Fibre v.const} {A X : F.Sub Unit} {ε : ℝ}

namespace Question
variable (q : Question v)

abbrev sub (Y : B.κ.Sub Unit) : B.κ.Sub Unit := B.c q.R ⊔ B.c q.Q ⊓ (B.c q.X ⊓ Y)

abbrev K (j : Fin q.n) : F.Sub Unit := q.T.K (q.g • v.pt) (q.α j)

def Holds (τ : B.Test → ℝ) (Y : B.κ.Sub Unit) : Prop := rk (q.sub Y) ≤ q.δ + ∑ j, τ (q.K j, q.sub Y)

theorem sub_le (Y : B.κ.Sub Unit) : q.sub Y ≤ B.c q.T.space :=
  sup_le (B.c.mono q.const_R (v.const_space q.mem) q.R_le) (inf_le_left.trans (B.c.mono q.const_Q (v.const_space q.mem) q.Q_le))

end Question

abbrev Answers (t : Finset (Question v)) (τ : B.Test → ℝ) (Y : B.κ.Sub Unit) : Prop := ∀ q ∈ t, q.Holds τ Y

theorem rk_le_sum {Ω : Lin} [Ranked Ω] {I : Type*} [Fintype I] {T Y : Ω.Sub Unit} (K : I → Ω.Sub Unit) (l : Y ≤ T) :
    rk Y ≤ rk (T ⊓ univ.inf K) + ∑ j, exc Y (K j) := by
  have (s : Finset I) : exc Y (s.inf K) ≤ ∑ j ∈ s, exc Y (K j) := by
    induction s using Finset.cons_induction with
    | empty => exact (excess_eq_zero₂.2 le_top).le
    | cons i s _ h => grw [inf_cons, sum_cons, excess_inf_le₂, h]
  grw [← this, ← l, excess_eq_rank_sub_rank_inf₂]; simp

omit slim in
theorem excess_jetKernel_le_generic {T ψ} (m : T ∈ v.frames) (w : S.Wide T ψ) (c : v.const X) (y : P) : exc X (T.K y ψ) ≤ exc X (T.K v.pt ψ) := by
  have h := S.isMeet_pow w X
  have := le_of_tendsto_of_tendsto' (v.tendsto_rk ((v.values_const c).inf (v.values_K m ψ))) h.tendsto (by simp)
  have := this.trans (ciInf_le h.bddBelow y)
  simp only [pow_unit] at this
  simp only [excess_eq_rank_sub_rank_inf₂]; linarith

variable [IsRich F]

variable (v) in
structure Imitates (Z : Set Site) (A R : F.Sub Unit) (u ε : ℝ) : Prop where
  const : v.const R
  pos : 0 < u
  old {Y : F.Sub Unit} : v.const Y → On Z Y → |u * rk (A ⊓ Y) - rk (R ⊓ Y)| ≤ u * ε
  new {X : F.Sub Unit} : v.const X → On Z X → ∀ᶠ t : Finset (Question v) in atTop, ∀ (B : Fibre v.const) (z : B.Pt) (Y), On Z Y → Answers t z.type Y →
    |u * rk (z.x A ⊓ z.j (B.c X ⊓ Y)) - rk (B.c R ⊓ (B.c X ⊓ Y))| ≤ u * ε

theorem exists_imitates_of_countable (a : v.BoundedDeficitClass A) {Z : Set Site} (c : Z.Countable) (e : 0 < ε) (e1 : ε ≤ 1) : ∃ R u, Imitates v Z A R u (6 * ε) := by
  obtain ⟨a, C, h⟩ := a
  obtain ⟨T, m, d, w, o⟩ := (v.fresh_mem.and ((v.fresh_disjoint c).and ((v.fresh_wide (C / ε)).and (v.fresh_off A)))).exists
  have u0 := T.unit_pos
  have w0 := T.width_pos
  have p : 0 < rk T.space := by rw [T.rk_space]; positivity
  have rank : rk T.space * rk A ≤ rk (v.Γ T A) + rk T.space * ε := by
    have := (h T m o).trans ((div_le_comm₀ e w0).1 w)
    rw [Surface.Var.deficit, sub_le_comm, le_div_iff₀ p] at this; linarith
  obtain ⟨n, x, α, t, area, fills⟩ := S.exists_generic_list (v.subset m) univ_mem ((S.thin_fits (v.subset m)).and ((v.thin_dist_jets m ⟨a, o⟩ (mul_pos e u0)).and
    ((thin_support slim.mem).and ((tendsto_peak_thin.const_mul slim.R).eventually_le_const (u := T.width) (by simpa)))))
    (ε := min (T.width ^ 2 * ε) (rk T.space * ε)) (by positivity)
  have f (j) : S.Fits T (α j) := (t j).2.1
  have l : v.Γ T A ≤ T.space := by simpa using v.Γ_le T A
  have k := v.const_Γ T A
  have s := v.const_space m
  replace area : ∑ j, exc T.space (T.K v.pt (α j)) ≤ rk T.space + rk T.space * ε := by
    simp only [S.exc_K (f _), ← mul_sum]; grw [area, min_le_left, T.rk_space]; linarith
  have jets : ∑ j, exc (v.Γ T A) (T.K v.pt (α j) ⊔ A) ≤ 2 * rk T.space * ε := by
    have (j : Fin n) : exc (v.Γ T A) (T.K v.pt (α j) ⊔ A) ≤ ε * exc T.space (T.K v.pt (α j)) := by
      have := T.excess_mark_right (x := v.pt) (E := α j) (A := A) (v.Γ_le T A)
      rw [pow_unit, sup_comm] at this
      grw [← this, v.Γ_le_jets m (f j) ⟨a, o⟩, excess_le_dist₂, (t j).2.2.1, S.exc_K (f j), mul_assoc]
    grw [sum_le_sum fun j _ => this j, ← mul_sum, area]; nlinarith [mul_pos p e]
  replace fills : rk (T.space ⊓ univ.inf fun j => T.K (x j) (α j)) < 2 * rk T.space * ε := by grw [fills, min_le_right]; linarith [mul_pos p e]
  have off := d.subset_compl_left
  refine ⟨_, _, k, p, fun {Y} y z => ?_, fun {X} y z => ?_⟩
  · have full {U} (c : v.const U) (l : U ≤ T.space) : rk U ≤ 2 * rk T.space * ε + ∑ j, exc U (T.K v.pt (α j)) :=
      (rk_le_sum _ l).trans (add_le_add fills.le (sum_le_sum fun j _ => excess_jetKernel_le_generic m (f j).toWide c _))
    exact (abs_sub_of_full T.on_space (fun _ => T.on_K ..) o (On.mono z off) l area (by positivity) jets rank (full (by in_class) (inf_le_left.trans l))
      (full (by in_class) (sup_le l inf_le_left))).trans (by linarith)
  let q : Question v := ⟨T, m, n, α, f, fun j => (t j).2.2.2, 1, _, ⟨x, fills⟩, ⊥, _, X, Class.bot _, k, bot_le, l⟩
  filter_upwards [eventually_ge_atTop {q}, eventually_ge_atTop {{ q with R := _, Q := _, const_R := k, const_Q := s, R_le := l, Q_le := le_rfl }}]
    with t one two B ξ Y on holds
  have one := holds _ (singleton_subset_iff.1 one)
  have two := holds _ (singleton_subset_iff.1 two)
  have := abs_sub_of_full (K := fun j => ξ.x (T.K v.pt (α j))) (δ := 2 * rk T.space * ε) (e := 2 * rk T.space * ε) (d := rk T.space * ε)
    (ξ.x.on T.on_space) (fun _ => ξ.x.on (T.on_K ..)) (ξ.x.on o) (ξ.j.on (On.mono (Class.inf _ (B.c.on y z) on) off)) (ξ.x.mono l)
    (by grw [ξ.x.rk_eq, ← area]; gcongr; apply ξ.x.excess_spec_le) (by positivity)
    (by grw [← jets]; gcongr with j; rw [← ξ.x.map_sup_of_indep (On.indep_compl (T.on_K ..) o)]; apply ξ.x.excess_spec_le) (by simpa using rank)
    (by simpa only [Question.Holds, q, Question.sub, Question.K, one_smul, Pt.type, B.c.map_bot, bot_sup_eq, ξ.const k, ← ξ.j.map_inf, ξ.j.rk_eq] using one)
    (by simpa only [Question.Holds, q, Question.sub, Question.K, one_smul, Pt.type, ξ.const k, ξ.const s, ← ξ.j.map_inf, ← ξ.j.map_sup, ξ.j.rk_eq] using two)
  rw [ξ.x.rk_eq, ξ.const k, ← ξ.j.map_inf, ξ.j.rk_eq] at this; linarith

theorem exists_imitates (a : v.field A) {Z : Set Site} (c : Z.Countable) (e : 0 < ε) : ∃ R u, Imitates v Z A R u ε := by
  obtain ⟨A', b, d⟩ := v.exists_boundedDeficitClass_dist_lt a (ε := ε / 7) (by positivity)
  obtain ⟨R, u, h⟩ := exists_imitates_of_countable b c (ε := min (ε / 7) 1) (by positivity) (min_le_right ..)
  have key {a a' r : ℝ} (n : |a - a'| ≤ dist A A') (k : |u * a' - r| ≤ u * (6 * min (ε / 7) 1)) : |u * a - r| ≤ u * ε := by
    have := h.pos
    grw [min_le_left] at k; grw [d.le] at n
    rw [abs_le] at *; constructor <;> nlinarith [n.1, n.2, k.1, k.2]
  refine ⟨R, u, h.const, h.pos, fun y z => key ?_ (h.old y z), fun y z => (h.new y z).mono fun t h B ξ Y o q => key ?_ (h B ξ Y o q)⟩
  · grw [abs_rk_sub_le, dist_inf_inf]; simp
  · grw [abs_rk_sub_le, dist_inf_inf, ξ.x.dist_le]; simp

end SteinbergRankThree.Gauss.Lists
