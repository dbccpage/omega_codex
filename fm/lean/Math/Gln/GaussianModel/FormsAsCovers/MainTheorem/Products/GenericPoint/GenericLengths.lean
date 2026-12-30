import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.MacaulayBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.IntervalRounding

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {g e w : Lat.Point} {r : ℝ} {𝒦 : Filter ℕ}
  {L : Leg ι} {T U : ℕ → W.Sub} {Z : W.Sub}

variable (L) in
def excess (g : Lat.Point) (T U : ℕ → W.Sub) : ℝ := limUnder atTop fun j => exc (g + L.up j) ↓(T j) ↓(U j) / j

theorem _root_.FormsAsCovers.Summit.Products.Steps.Scales.neg {u} (h : Scales W u r) : Scales W (-u ·) (-r) := (Tendsto.neg h).congr fun _ => (neg_div ..).symm

theorem scales_near {N : W.Sub} {a} (h : IsLinear g N) (k : IsLinear g Z) (near : F.Near g a) : Scales W (fun n => xs ((N n).1 (a n)) ((Z n).1 _)) (exc g ↓N ↓Z) :=
  ((add_zero g ▸ h.tame 0).tendsto (add_zero g ▸ k.tame 0) h.pos near).congr fun _ => term_eq ..

theorem push_pencilSpan (u : W.Endo e) (Z) : u.push (pencilSpan L Z) = pencilSpan L (u.push Z) := u.gc_push.l_sup.trans (congrArg₂ _ (Scalar.push_comm ..) (Scalar.push_comm ..))

namespace Grows

theorem const (Z : W.Sub) : Grows L fun _ => Z := fun _ => pencilSpan_anti L Z zero_le_one

theorem sup (h : Grows L T) (k : Grows L U) : Grows L fun j => T j ⊔ U j := fun j =>
  ((congrArg₂ _ (Endo.gc_push _).l_sup (Endo.gc_push _).l_sup).trans (sup_sup_sup_comm ..)).trans_le (sup_le_sup (h j) (k j))

theorem inf (h : Grows L T) (k : Grows L U) : Grows L fun j => T j ⊓ U j := fun j => ((pencilSpan_mono L).map_inf_le _ _).trans (inf_le_inf (h j) (k j))

theorem push (h : Grows L T) (u : W.Endo e) : Grows L (u.push <| T ·) := fun j => (push_pencilSpan u _).ge.trans (u.gc_push.monotone_l (h j))

theorem pull (h : Grows L T) (u : W.Endo e) : Grows L (u.pull <| T ·) := fun j => u.gc_push.le_u ((push_pencilSpan u _).trans_le ((pencilSpan_mono L (u.gc_push.l_u_le _)).trans (h j)))

theorem excess_pull_pole_le (h : Grows L T) (g a b) : exc (g + L.up b) ↓((Generic.pole W L 0 a).endo.pull (T (a + b))) ↓(T b) ≤ co L (T a) g a + co L (T b) g b - co L (T (a + b)) g (a + b) := by
  have x := excess_top_eq_push_add_pull (Generic.pole W L 0 a) (g + L.up b) (T (a + b))
  have y := excess_top_eq_push_add_pull (Generic.pole W L 1 b) (g + L.up a) ((Generic.pole W L 0 a).endo.push ⊤ ⊔ T (a + b))
  rw [add_assoc, ← L.up_add] at x y; rw [(gap_eq_zero.1 (gap_poles L _ g a b)).1.eq, zero_add] at y; rw [add_comm b] at x
  grw [excess_swap_le_gap, gap_of_le ((Endo.gc_push _).le_u (add_comm b a ▸ h.pole 0 b a))]
  linarith [y.trans_le (excess_mono₂ le_rfl (down_mono ((Endo.gc_push _).le_u (le_sup_of_le_right (h.pole 1 a b)))) _)]

theorem subadditive (h : Grows L T) (g) : Subadditive fun j => co L (T j) g j := fun a b => sub_nonneg.1 ((excess_nonneg₃ ..).trans (h.excess_pull_pole_le g a b))

theorem tendsto (h : Grows L T) (k : Grows L U) (g) : Tendsto (fun j => exc (g + L.up j) ↓(T j) ↓(U j) / j) atTop (𝓝 (excess L g T U)) := by
  have key {T : ℕ → W.Sub} (h : Grows L T) := (h.subadditive g).tendsto_lim ⟨0, Set.forall_mem_range.2 fun K => div_nonneg (excess_nonneg₃ ..) K.cast_nonneg⟩
  exact tendsto_nhds_limUnder ⟨_, ((key k).sub (key (h.sup k))).congr fun j => by simp only [co, excess_principal, top_sup_eq]; ring⟩

end Grows

theorem Rate.limit_le [𝒦.NeBot] {u s} (h : Rate 𝒦 u r) (l : 𝒦 ≤ atTop) (k : Tendsto (fun K => u K / K) atTop (𝓝 s)) : s ≤ r :=
  le_of_forall_gt_imp_ge_of_dense fun η p => le_of_tendsto (k.mono_left l) (((h η p).and (l (eventually_gt_atTop 0))).mono fun _ k => (div_le_iff₀ (mod_cast k.2)).2 k.1)

theorem Rate.of_le {u} (h : ∀ᶠ K : ℕ in 𝒦, u K ≤ r * K) : Rate 𝒦 u r := (Rate.linear r).mono' h le_rfl

variable (L) in
structure IsFamily (g : Lat.Point) (T : ℕ → W.Sub) : Prop where
  formula (j : ℕ) : W.plain.Formula (g + L.up j) (T j)
  grows : Grows L T
  rational : (plane W L 1).Rational g (T <| 2 ^ ·)

namespace IsFamily

theorem const (h : W.plain.Formula g Z) : IsFamily L g fun _ => Z := ⟨fun _ => h.add _, .const Z, Ruler.rational h⟩

theorem sup (h : IsFamily L g T) (k : IsFamily L g U) : IsFamily L g fun j => T j ⊔ U j := ⟨fun j => (h.1 j).sup (k.1 j), h.2.sup k.2, h.3.sup k.3⟩

theorem inf (h : IsFamily L g T) (k : IsFamily L g U) : IsFamily L g fun j => T j ⊓ U j := ⟨fun j => (h.1 j).inf (k.1 j), h.2.inf k.2, h.3.inf k.3⟩

theorem push (h : IsFamily L g T) (u : W.Endo e) (z : e .slow = 0) : IsFamily L (g + e) (u.push <| T ·) :=
  ⟨fun j => add_right_comm g .. ▸ formula_push (h.1 j) u z, h.2.push u, h.3.push u⟩

theorem pull (h : IsFamily L (g + e) T) (p : g.Pos) (u : W.Endo e) (z : e .slow = 0) : IsFamily L g (u.pull <| T ·) :=
  ⟨fun j => .pull z trivial (p.add _) (add_right_comm g .. ▸ h.1 j), h.2.pull u, h.3.pull p u⟩

theorem pencilSpan (h : W.plain.Formula g Z) : IsFamily L g ((pencilSpan L)^[·] Z) := ⟨formula_pencilSpan L h, fun j => (Function.iterate_succ_apply' _ j Z).ge, rational_pencilSpan L 1 h⟩

theorem tendsto_near (h : IsFamily L g T) (k : IsFamily L g U) {o} (near : F.Near g o) {ρ : ι → ℕ → Deg H}
    (eq : ∀ n i, o n + F.deg (L.up (2 ^ i)) n + F.deg (Dir.slow.by (2 ^ i)) n = ρ n i) : Tendsto (fun x : ι × ℕ => letI a := ρ x.1 x.2
    xs ((T (2 ^ x.2) x.1).1 a) ((U (2 ^ x.2) x.1).1 a) / (4 ^ x.2 * W.unit x.1 / g .slow)) (F.𝒰.1.curry atTop) (𝓝 (excess L g T U)) := by
  have pos := h.3.pos; have s0 := pos .slow; have low := near.near_below pos
  have row n i : (plane W L 1).row o n i = ρ n i := by simp [← eq, Ruler.row, plane, Leg.up, F.deg_add, add_assoc]
  have up := ((h.sup k).3.falls near).add (k.3.keeps.length low); have down := (k.3.falls near).add ((h.sup k).3.keeps.length low)
  rw [show (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 by norm_num] at up down
  have sc (i : ℕ) := scales_near (a := (ρ · i)) ((isLinear (h.1 (2 ^ i))).add (Dir.slow.by (2 ^ i))) ((isLinear (k.1 (2 ^ i))).add _)
    (Frame.Tiny.congr (Frame.Tiny.near_add (near.near_add (F.near_deg (L.up (2 ^ i)))) (F.near_deg (Dir.slow.by (2 ^ i)))) (by simp [eq]))
  have lim : Tendsto (fun i : ℕ => exc (g + L.up (2 ^ i) + Dir.slow.by (2 ^ i)) ↓(T (2 ^ i)) ↓(U (2 ^ i)) / 4 ^ i) atTop (𝓝 (excess L g T U / g .slow)) := by
    convert ((h.2.tendsto k.2 g).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).mul
      ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).inv_tendsto_atTop.add_const (g .slow : ℝ)⁻¹) using 2 with i
    · rw [(isLinear (h.1 _)).excess_add_slow_of_isLinear (isLinear (k.1 _)), show (g + L.up (2 ^ i)) .slow = g .slow by simp [Leg.up], show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; simp; field_simp
    · simp [div_eq_mul_inv]
  refine tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩ <;> obtain ⟨b, p, q⟩ := exists_between l
  · obtain ⟨c, q, t⟩ := exists_between q
    refine eventually_curry_iff.2 (((down.congr (v := fun n i => -xs ((T (2 ^ i) n).1 (ρ n i)) ((U (2 ^ i) n).1 _))
      fun n i => by rw [row, excess_eq_sup_bot_sub_bot ((T _ n).1 _), Pi.sup_apply, GradedSubmodules.sup_apply]; ring).le (r := -(c / g .slow)) (η := -(b / g .slow)) four_pos
      (fun i => (sc i).neg) ((lim.eventually_const_le (u := c / g .slow) (by gcongr)).frequently.mono fun i l => by rw [le_div_iff₀ (by positivity)] at l; linarith)
      (by gcongr)).mono fun n k => k.mono fun i k => p.trans_le ((le_div_iff₀ (by have := W.pos n; positivity)).2 (by linear_combination k)))
  · obtain ⟨c, t, p⟩ := exists_between p
    refine eventually_curry_iff.2 (((up.congr fun n i => by rw [row, excess_eq_sup_bot_sub_bot ((T _ n).1 _), Pi.sup_apply, GradedSubmodules.sup_apply]; ring).le (r := c / g .slow) (η := b / g .slow) four_pos
      sc ((lim.eventually_le_const (u := c / g .slow) (by gcongr)).frequently.mono fun i l => (div_le_iff₀' (by positivity)).1 l)
      (by gcongr)).mono fun n k => k.mono fun i k => q.trans_le' ((div_le_iff₀ (by have := W.pos n; positivity)).2 (by linear_combination k)))

theorem tendsto (h : IsFamily L g T) (k : IsFamily L g U) : Tendsto (fun x : ι × ℕ => letI a := F.deg (g + L.up (2 ^ x.2) + Dir.slow.by (2 ^ x.2)) x.1
    xs ((T (2 ^ x.2) x.1).1 a) ((U (2 ^ x.2) x.1).1 a) / (4 ^ x.2 * W.unit x.1 / g .slow)) (F.𝒰.1.curry atTop) (𝓝 (excess L g T U)) :=
  h.tendsto_near k (F.near_deg g) (ρ := fun n i => F.deg (g + L.up (2 ^ i) + Dir.slow.by (2 ^ i)) n) (by simp [F.deg_add])

end IsFamily

theorem excess_pull_slowAxis_nonpos (h : IsLinear g Z) {t} {k : ℕ} (e : (k + 1 : ℕ) * t = g .slow) : exc g ↓((W.vertex F.slowAxis t 0).endo.pull Z) ↓Z ≤ 0 := by
  let z := W.vertex F.slowAxis ((k + 1 : ℕ) * t)
  have x := excess_top_eq_push_add_pull (z 0) g Z; have y := excess_top_eq_push_add_pull (z 1) g ((z 0).endo.push ⊤ ⊔ Z)
  have onto : Sits (g + Dir.slow.by ((k + 1 : ℕ) * t)) ↓⊤ ↓(⨆ j, (z j).endo.push ⊤) := sits_of_le fun n => le_top.trans (vertex_onto F.slowAxis rfl _
    (F.convex_deg (Function.update g .slow 0) n) (by rw [← F.deg_add, ← F.deg_add, e]; congr 2; ext1 i; cases i <;> simp)).ge
  replace onto := (onto.mono le_rfl (down_mono (show _ ≤ (z 1).endo.push ⊤ ⊔ ((z 0).endo.push ⊤ ⊔ Z) from
    iSup_le (Fin.forall_fin_two.2 ⟨le_sup_of_le_right le_sup_left, le_sup_left⟩)))).eq
  have twice : exc (g + Dir.slow.by ((k + 1 : ℕ) * t)) ↓⊤ ↓Z = 2 * exc g ↓⊤ ↓Z := by rw [(IsLinear.top h.pos).excess_add_slow_of_isLinear h, e, div_self (mod_cast (h.pos _).ne')]; ring
  have le : (W.vertex F.slowAxis t 0).endo.pull Z ≤ (z 0).endo.pull Z := (Endo.gc_push _).le_u (by
    rw [push_vertex, Function.iterate_succ_apply, ← push_vertex]; exact (Scalar.push_le _ _).trans ((Endo.gc_push _).l_u_le _))
  grw [excess_mono₂ (down_mono le) le_rfl, excess_swap_le_gap, gap_of_le (le_pull _ Z)]
  linarith [excess_mono₂ (le_refl ↓⊤) (down_mono ((le_sup_right (a := (z 0).endo.push ⊤) (b := Z)).trans (le_pull (z 1) _))) g]

variable [NeZero d] {S : ℕ}

theorem IsBoxed.mono {s} (h : IsBoxed w g Z S r) (l : r ≤ s) : IsBoxed w g Z S s := fun q m => ⟨(h q m).1.trans l, fun j n => ((h q m).2 j n).trans l⟩

theorem IsBoxed.koszulLength_le_of_isBoxed (h : IsBoxed w g Z S r) (l : 2 * F.centre w + F.span w ≤ S) (p : 0 ≤ r) : quotientIrregularity w g Z ≤ 5 * #(Iic fun _ : Dir => S) * r := by
  have sub : F.wideBox w ⊆ (Iic fun _ : Dir => S).image fun q i => q i * w i := fun o m => by
    choose q k e using Frame.mem_grid.1 m; exact mem_image.2 ⟨q, mem_Iic.2 fun i => (k i).trans l, funext e⟩
  have key o (m : o ∈ F.wideBox w) : jump (g + o) Z ≤ r ∧ ∑ j with w (F.axis j).i ≠ 0, fault (W.vertex (F.axis j) (w (F.axis j).i)) (g + o) Z ⊤ ≤ 4 * r := by
    obtain ⟨q, k, rfl⟩ := mem_image.1 (sub m)
    exact (h q (mem_Iic.1 k)).imp_right fun k => (sum_le_card_nsmul _ _ r fun j m => k j (mem_filter.1 m).2).trans ((nsmul_le_nsmul_left p (card_le_univ _)).trans (by simp))
  grw [quotientIrregularity, sum_le_card_nsmul _ _ _ (key · · |>.1), sum_le_card_nsmul (F.box w) _ _ fun o m => (key o (F.box_subset m)).2, nsmul_eq_mul, nsmul_eq_mul,
    card_le_card (s := F.box w) fun _ => F.box_subset, card_le_card sub, card_image_le]
  linarith

theorem boxed_multiple [𝒦.NeBot] (l : 𝒦 ≤ atTop) (pos : g.Pos) (p : 0 < r) (h : ∀ᶠ K in 𝒦, IsBoxed w (g + L.up K) Z S (r * K)) (n : ℕ) :
    ∀ᶠ K in 𝒦, ∀ j ∈ Ioo 0 n, IsBoxed w (g + L.up (j * K)) Z S (n * r * K) := by
  refine (eventually_all_finset _).2 fun j m => ((eventually_all_finset (Iic fun _ : Dir => S)).2 fun q k => ?_).mono fun _ h q k => h q (mem_Iic.2 k)
  obtain ⟨a, b⟩ := mem_Ioo.1 m
  replace h := h.mono fun _ h => h q (mem_Iic.1 k)
  simp only [add_right_comm g (L.up _)] at h ⊢
  exact (((rate_jump l (pos.add _) (.of_le (h.mono fun _ => And.left))).multiple a).filter l _ (by gcongr)).and (eventually_all.2 fun i => eventually_imp_distrib_left.2 fun z =>
    rate_fault (isIrregularityMeasure_koszul ..) l (.of_le (h.mono fun _ k => k.2 i z)) a _ (by gcongr))

set_option maxHeartbeats 400000 in
theorem rate_test {τ A} (b : F.Bounds w τ A) (l : 𝒦 ≤ atTop) (pos : g.Pos) (n : ℕ) (h : ∀ j ≤ n, Rate 𝒦 (fun K => quotientIrregularity w (g + L.up ((j + 1) * K)) Z) r) :
    letI c k := test τ w (g + L.up k) (⊤ : W.Sub) - test τ w (g + L.up k) Z; Rate 𝒦 (fun K => |c ((n + 1) * K) - (n + 1) * c K|) (n * (F.cost w * A * (6 * r))) := by
  induction n with
  | zero => simpa using Rate.linear (𝒦 := 𝒦) 0
  | succ n ih =>
    have gaps o := rate_gaps L Z (g + o) n.succ_pos
    refine ((ih fun j m => h j (by omega)).add ((((((h _ le_rfl).mul zero_le_four).add (h n n.le_succ)).add (h 0 (by simp))).add (((Rate.sum (F.wideBox w) fun o _ => (gaps o).1).add
      (.sum (F.wideBox w) fun o _ => (gaps o).2)).filter l)).mul (mul_nonneg (F.cost w).cast_nonneg b.nonneg))).mono (fun K => ?_) (by push_cast; linarith)
    rw [Nat.succ_mul (n + 1), add_comm _ K]; simp only [Nat.succ_eq_add_one, zero_add, one_mul]; generalize (n + 1) * K = J
    let V₁ := (pole W L 0 K).endo.push ⊤ ⊔ Z; let V₂ := (pole W L 1 J).endo.push ⊤ ⊔ V₁
    have long := b.long (g := g + L.up (K + J)) 2 (V := fun j => if j = 0 then Z else if j = 1 then V₁ else V₂) (U := fun _ => Z) (Z := fun _ => ⊤)
      (c := fun j => g + L.up (if j = 0 then J else K)) (u := fun j => (pole W L (if j = 0 then 0 else 1) (if j = 0 then K else J)).endo)
      (monotone_nat_of_le_succ fun | 0 | 1 => le_sup_right | _ + 2 => le_rfl)
      fun | 0, _ | 1, _ => ⟨by simp only [↓reduceIte, one_ne_zero, L.up_add]; abel, rfl, le_top, (Scalar.push_le _ Z).trans (by simp [V₁]), rfl⟩
    have full o : gap (g + L.up (K + J) + o) ↓⊤ ↓V₂ = 0 := add_right_comm g .. ▸ gap_poles L Z (g + o) K J
    have small {k} (l : k ≤ K + J) j o (V) := (jump_sup (g + L.up (K + J) + o) ((pole W L j k).endo.push ⊤) V).trans (add_le_of_nonpos_left (by
      obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' l
      rw [e, L.up_add, ← add_assoc]; exact ((((IsLinear.top (pos.add _)).push (pole W L j k).endo rfl)).jump o).le))
    have j₁ := (sum_le_sum fun o _ => small le_self_add 0 o Z).trans (sum_jump_le_defect (w := w)); have j₂ := (sum_le_sum fun o _ => small le_add_self 1 o V₁).trans j₁
    have near := b.near (g + L.up (K + J)) (⊤ : W.Sub) V₂; have c0 := mul_nonneg (F.cost w).cast_nonneg b.nonneg
    grw [quotientIrregularity_le_add_apart_add_jump w _ (⊤ : W.Sub) V₂, j₂] at near
    simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero, top_inf_eq, irregularity_top_eq_zero (pos.add _)] at long
    grw [j₁, j₂] at long; simp only [apart, full, sum_const_zero, irregularity_top_eq_zero (pos.add _)] at near
    refine (le_of_eq_of_le (congrArg _ (by push_cast; ring)) ((abs_add_three _ _ _).trans (add_le_add_three le_rfl near long))).trans_eq ((add_assoc ..).trans (congrArg _ ?_))
    simp only [apart, V₁, add_right_comm g (L.up J), add_right_comm g (L.up K)]
    rw [show (if 0 = 0 then K else J) = K from rfl, show (if 1 = 0 then K else J) = J from rfl]; ring

end FormsAsCovers.Summit.Products.Generic
