import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.PencilSpans

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps

def Rate (𝒦 : Filter ℕ) (u : ℕ → ℝ) (r : ℝ) : Prop := ∀ η > r, ∀ᶠ K in 𝒦, u K ≤ η * K

namespace Rate

variable {𝒦 𝒦' : Filter ℕ} {u v : ℕ → ℝ} {r s c : ℝ}

theorem mono' (h : Rate 𝒦 u r) (a : ∀ᶠ K in 𝒦, v K ≤ u K) (b : r ≤ s) : Rate 𝒦 v s := fun η l => (a.and (h η (b.trans_lt l))).mono fun _ k => k.1.trans k.2

theorem mono (h : Rate 𝒦 u r) (a : ∀ K, v K ≤ u K) (b : r ≤ s := by simp) : Rate 𝒦 v s := h.mono' (.of_forall a) b

theorem filter (h : Rate 𝒦 u r) (l : 𝒦' ≤ 𝒦) : Rate 𝒦' u r := fun η k => l (h η k)

theorem of_tendsto (h : Tendsto (fun K => u K / K) atTop (𝓝 r)) : Rate atTop u r := fun _ l =>
  ((h.eventually_le_const l).and (eventually_gt_atTop 0)).mono fun _ k => (div_le_iff₀ (mod_cast k.2)).1 k.1

theorem const (c : ℝ) : Rate atTop (fun _ => c) 0 := of_tendsto (tendsto_const_div_atTop_nhds_zero_nat c)

theorem linear (r : ℝ) : Rate 𝒦 (r * ·) r := fun _ l => .of_forall fun K => mul_le_mul_of_nonneg_right l.le K.cast_nonneg

theorem add (h : Rate 𝒦 u r) (k : Rate 𝒦 v s) : Rate 𝒦 (fun K => u K + v K) (r + s) := fun η l =>
  ((h ((η + r - s) / 2) (by linarith)).and (k ((η + s - r) / 2) (by linarith))).mono fun _ k => by linarith

theorem mul (h : Rate 𝒦 u r) (p : 0 ≤ c) : Rate 𝒦 (c * u ·) (c * r) := fun η l => by
  obtain ⟨x, q, m⟩ := exists_pos_mul_lt (sub_pos.2 l) c
  exact (h (r + x) (by linarith)).mono fun K k => by beta_reduce; grw [k, ← mul_assoc]; gcongr; linarith

theorem sum {κ : Type} (t : Finset κ) {u : κ → ℕ → ℝ} (h : ∀ k ∈ t, Rate 𝒦 (u k) r) : Rate 𝒦 (fun K => ∑ k ∈ t, u k K) (#t * r) :=
  (mul (u := fun K => if n : t.Nonempty then t.sup' n (u · K) else r * K) (fun η l => ((eventually_all_finset t).2 (h · · η l)).mono fun K k => by
    beta_reduce; split; exacts [sup'_le _ _ k, by gcongr]) (#t).cast_nonneg).mono (fun K => by
      rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun k m => by rw [dite_eq_left ⟨k, m⟩]; exact le_sup' (u · K) m) le_rfl

theorem multiple (h : Rate atTop u r) {j : ℕ} (p : 0 < j) : Rate atTop (u <| j * ·) (j * r) := fun η l =>
  ((tendsto_id.const_mul_atTop' p).eventually (h (η / j) ((lt_div_iff₀' (mod_cast p)).2 l))).mono fun _ k => k.trans_eq (by simp; field_simp)

end Rate

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {g e w : Lat.Point} {r η : ℝ} {𝒦 : Filter ℕ}
  (L : Leg ι) (Z : W.Sub)

variable (W) in
abbrev pole (j : Fin 2) (k : ℕ) : W.Scalar (L.up k) := W.vertex F.fastAxis (k * L.f) j

theorem top_sits (g k) : Sits (g + L.up (k + 1)) ↓⊤ ↓((pencilSpan L)^[k] (⊤ : W.Sub)) := by
  induction k with
  | zero => exact .of_le le_rfl
  | succ k ih =>
    refine (sits_of_le fun n => le_top.trans (vertex_onto F.fastAxis rfl L.f (F.convex_deg (g + L.up k) n) (by simp only [F.deg_add, L.deg_up]; module)).ge).trans ?_
    rw [Function.iterate_succ_apply', L.up_add, L.up_one, ← add_assoc]
    refine ((ih.map (W.vertex F.fastAxis L.f 0)).sup (ih.map (W.vertex F.fastAxis L.f 1))).mono ?_ ?_ <;> simp only [Endo.map_principal, ← principal_sup]
    exacts [down_mono (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩)), le_rfl]

theorem gap_poles (g a b) : gap (g + L.up (a + b)) ↓⊤ ↓((pole W L 1 b).endo.push ⊤ ⊔ ((pole W L 0 a).endo.push ⊤ ⊔ Z)) = 0 := by
  refine gap_eq_zero.2 ⟨?_, .of_le (down_mono le_top)⟩
  obtain _ | b := b
  · exact .of_le (down_mono (le_sup_of_le_left (congrFun (push_vertex F.fastAxis L.f 1 0) ⊤).ge))
  exact (top_sits L g (a + b)).mono le_rfl (down_mono ((pencilSpan_le L ⊤ (a := a) (b := b + 1) le_rfl).trans
    (sup_le (le_sup_of_le_right (le_sup_of_le_left ((Endo.gc_push _).monotone_l le_top))) (le_sup_of_le_left ((Endo.gc_push _).monotone_l le_top)))))

abbrev co (g : Lat.Point) (k : ℕ) : ℝ := exc (g + L.up k) ↓⊤ ↓Z

theorem excess_top_eq_push_add_pull (z : W.Scalar e) (g) (V : W.Sub) : exc (g + e) ↓⊤ ↓V = exc (g + e) ↓⊤ ↓(z.endo.push ⊤ ⊔ V) + exc g ↓⊤ ↓(z.endo.pull V) := by
  rw [← IsSharp.exc (u := z.endo) rfl, principal_sup, ← excess_sup_left₂, sup_of_le_left (down_mono le_top)]

theorem gap_of_le {A B : W.Sub} (l : A ≤ B) (g) : gap g ↓A ↓B = exc g ↓⊤ ↓A - exc g ↓⊤ ↓B := by
  simp only [gap, excess_principal, top_sup_eq, sup_of_le_left l, sup_of_le_right l]; ring

theorem co_add (g a b) : gap (g + L.up b) ↓Z ↓((pole W L 0 a).endo.pull Z) + gap (g + L.up a) ↓Z ↓((pole W L 1 b).endo.pull ((pole W L 0 a).endo.push ⊤ ⊔ Z)) =
    co L Z g a + co L Z g b - co L Z g (a + b) := by
  have x := excess_top_eq_push_add_pull (pole W L 0 a) (g + L.up b) Z
  have y := excess_top_eq_push_add_pull (pole W L 1 b) (g + L.up a) ((pole W L 0 a).endo.push ⊤ ⊔ Z)
  rw [add_assoc, ← L.up_add] at x y; rw [(gap_eq_zero.1 (gap_poles L Z g a b)).1.eq] at y; rw [add_comm b] at x
  rw [gap_of_le (le_pull _ Z), gap_of_le (le_sup_right.trans (le_pull _ _))]; linarith

theorem subadditive (g) : Subadditive (co L Z g) := fun a b => sub_nonneg.1 ((add_nonneg (gap_nonneg ..) (gap_nonneg ..)).trans_eq (co_add L Z g a b))

def mean (g : Lat.Point) : ℝ := (subadditive L Z g).lim

theorem tendsto_mean (g) : Tendsto (fun K => co L Z g K / K) atTop (𝓝 (mean L Z g)) :=
  (subadditive L Z g).tendsto_lim ⟨0, Set.forall_mem_range.2 fun K => div_nonneg (excess_nonneg₃ ..) K.cast_nonneg⟩

theorem rate_co (g) : Rate atTop (co L Z g) (mean L Z g) ∧ Rate atTop (-co L Z g ·) (-mean L Z g) :=
  ⟨.of_tendsto (tendsto_mean L Z g), .of_tendsto (by simpa only [neg_div] using (tendsto_mean L Z g).neg)⟩

theorem rate_defect (g) {j : ℕ} (p : 0 < j) : Rate atTop (fun K => co L Z g K + co L Z g (j * K) - co L Z g (K + j * K)) 0 :=
  (((rate_co L Z g).1.add ((rate_co L Z g).1.multiple p)).add ((rate_co L Z g).2.multiple j.succ_pos)).mono
    (fun K => by rw [Nat.succ_mul, add_comm K, sub_eq_add_neg]) (by push_cast; linarith)

theorem rate_gaps (g) {j : ℕ} (p : 0 < j) : Rate atTop (fun K => gap (g + L.up (j * K)) ↓Z ↓((pole W L 0 K).endo.pull Z)) 0 ∧
    Rate atTop (fun K => gap (g + L.up K) ↓Z ↓((pole W L 1 (j * K)).endo.pull ((pole W L 0 K).endo.push ⊤ ⊔ Z))) 0 :=
  ⟨(rate_defect L Z g p).mono fun _ => (le_add_of_nonneg_right (gap_nonneg ..)).trans_eq (co_add ..),
    (rate_defect L Z g p).mono fun _ => (le_add_of_nonneg_left (gap_nonneg ..)).trans_eq (co_add ..)⟩

variable {L Z}

theorem rate_fault {κ} [Fintype κ] {o : κ → Lat.Point} {C σ} (s : IsIrregularityMeasure o C σ) (l : 𝒦 ≤ atTop) (h : Rate 𝒦 (fun K => σ (g + L.up K) Z) r) {j : ℕ} (p : 1 ≤ j) :
    Rate 𝒦 (fun K => σ (g + L.up (j * K)) Z) (j * r) := by
  induction j, p using Nat.le_induction with
  | base => simpa
  | succ j p ih =>
    refine ((h.add ih).add (((Rate.sum univ fun k _ => (rate_gaps L Z (g + o k) p).1.mul s.nonneg).add
      (.sum univ fun k _ => (rate_gaps L Z (g + o k) p).2.mul s.nonneg)).filter l)).mono (fun K => ?_) (by push_cast; linarith)
    have x := (abs_le.1 (s.exact (u := (pole W L 0 K).endo) rfl (g + L.up (j * K)) Z)).2
    have y := (abs_le.1 (s.exact (u := (pole W L 1 (j * K)).endo) rfl (g + L.up K) ((pole W L 0 K).endo.push ⊤ ⊔ Z))).2
    rw [add_assoc, ← L.up_add] at x y; rw [add_comm (j * K)] at x
    rw [Nat.succ_mul, add_comm (j * K)]; simp only [add_right_comm g (o _)]
    linarith [s.le_add fun k => (add_right_comm g (o k) _ ▸ gap_poles L Z (g + o k) K (j * K)).le, s.top (g + L.up (K + j * K)),
      s.near (g + L.up (j * K)) Z ((pole W L 0 K).endo.pull Z), s.near (g + L.up K) Z ((pole W L 1 (j * K)).endo.pull ((pole W L 0 K).endo.push ⊤ ⊔ Z))]

set_option maxHeartbeats 600000 in
theorem fault_pole (Z : W.Sub) (g) (K : ℕ) : fault (pole W L · K) g Z ⊤ ≤
    2 * gap g ↓Z ↓((pole W L 0 K).endo.pull Z) + (2 * co L Z g K - exc g ↓⊤ ↓Z - co L Z g (K + K)) := by
  let r (k : ℕ) := g + k • L.up K
  have step k n : F.deg (r k) n + F.deg (L.up K) n = F.deg (r (k + 1)) n := by rw [← F.deg_add, add_assoc, ← succ_nsmul]
  have first : fault (W.vertex F.fastAxis (K * L.f)) g Z ⊤ ≤ 2 * Z.size (r 1) + Z.size (r 2) - (Z.size (r 0) + 2 * Sub.size (⨆ j, (pole W L j K).endo.push Z) (r 2)) := by
    refine le_of_tendsto_of_tendsto' (tendsto_fault g Z F.fastAxis _) ((((Z.tendsto_size _).const_mul 2).add (Z.tendsto_size _)).sub ((Z.tendsto_size _).add
      ((Sub.tendsto_size _ _).const_mul 2))) fun n => ?_
    have := le_blockRank (Z n) (fun k => F.deg (r k) n) (fun j => (W.Y n).all.cen (F.deg (L.up K) n) ((pole W L j K).1 n))
      (Model.injective_of_noZero ((W.isTame.regular n).ray (F.convex_deg ..)) (fun j => eq_sub_of_add_eq' (step 0 n) ▸ Tests.Filtration.of_mem ..)
        (divides_vertex F.fastAxis _ n).noZero)
    simp only [exactnessDefectAt, term_eq, ← mul_div_assoc, ← add_div, ← sub_div, dim_step, Pi.bot_apply, GradedSubmodules.bot_apply, Sub.iSup_apply, Scalar.push_apply _ _ (step 1 n)]
    refine div_le_div_of_nonneg_right ((sub_le_sub_left (mul_le_mul_of_nonneg_left this zero_le_two) _).trans_eq ?_) (W.pos n).le
    rw [← powerset_univ]; erw [sum_powerset_apply_card fun k => xs ((Z n).1 (F.deg (r k) n)) ⊥]
    simp [sum_range_succ, Tests.Filtration.cen]; ring
  have top := ((scales (r 0) (⊤ : W.Sub) ⊥).add (scales (r 2) ⊤ ⊥)).eq ((scales (r 1) ⊤ ⊥).add (scales (r 1) ⊤ ⊥)) fun n => by
    simp only [Pi.top_apply, Pi.bot_apply, GradedSubmodules.top_apply, GradedSubmodules.bot_apply, ← dim_eq]
    rw [← step 1, ← step 0, ← two_mul]; exact (divides_vertex F.fastAxis (K * L.f) n).pencil (W.isTame.regular n) (F.convex_deg ..) (F.convex_deg ..)
  set x := pole W L 0 K; set y := pole W L 1 K; set V := ⨆ j, (pole W L j K).endo.push Z
  have le j : (pole W L j K).endo.push Z ≤ V := le_iSup (fun j => (pole W L j K).endo.push Z) j
  have a := excess_top_eq_push_add_pull x (g + L.up K) V; have b := excess_top_eq_push_add_pull y (g + L.up K) (x.endo.push ⊤ ⊔ V); have c := excess_top_eq_push_add_pull x g Z
  have z := (gap_eq_zero.1 (gap_poles L V g K K)).1.eq
  have p := excess_mono₂ (le_refl ↓⊤) (down_mono (x.endo.gc_push.le_u (le 0))) (g + L.up K)
  have q := excess_mono₂ (le_refl ↓⊤) (down_mono (y.endo.gc_push.le_u (y.endo.gc_push.l_sup.trans_le (sup_le_sup (y.push_le (x.endo.push ⊤)) (le 1))))) (g + L.up K)
  rw [gap_of_le (le_pull x Z), co, co]; rw [L.up_add, ← add_assoc] at z ⊢
  simp only [r, zero_smul, one_smul, two_smul, add_zero, ← add_assoc, excess_principal, top_sup_eq, Sub.size_bot] at first top a b c z p q ⊢
  exact first.trans (by linarith)

theorem rate_pole (Z : W.Sub) (g) {j : ℕ} (p : 0 < j) : Rate atTop (fun K => fault (pole W L · K) (g + L.up (j * K)) Z ⊤) 0 :=
  (((rate_gaps L Z g p).1.mul zero_le_two).add (((((rate_co L Z g).1.multiple j.succ_pos).mul zero_le_two).add ((rate_co L Z g).2.multiple p)).add
    ((rate_co L Z g).2.multiple (j + 1).succ_pos))).mono (fun K => (fault_pole Z _ K).trans_eq (by simp only [co, Nat.succ_mul, L.up_add, add_assoc, sub_eq_add_neg]))
      (by push_cast; linarith)

theorem eventually_size (g) (Z : W.Sub) (p : 0 < η) : ∀ᶠ c : ℚ≥0 in 𝓝[>] 0, Z.size (g + fun _ => c) - Z.size g ∈ Set.Icc (-(2 * η)) (jump g Z + η) := by
  filter_upwards [size_above g Z p, eventually_lt_of_limsup_lt (lt_add_of_pos_right _ p) (isBounded_above g Z)] with c a b
  exact ⟨by linarith, by rw [jump]; linarith⟩

theorem rate_jump [𝒦.NeBot] (l : 𝒦 ≤ atTop) (pos : g.Pos) (h : Rate 𝒦 (fun K => jump (g + L.up K) Z) r) : Rate atTop (fun K => jump (g + L.up K) Z) r := by
  refine ((rate_co L Z g).1.add (.linear (r - mean L Z g))).mono' ((eventually_gt_atTop 0).mono fun k k0 => Family.le_of_forall_mul 2 fun η p => ?_) (by simp)
  let T := ∑ i ∈ range k, (Sub.size (⊤ : W.Sub) (g + L.up i) + η)
  obtain ⟨K, far, K0⟩ := (((h.add ((((rate_co L Z g).2.add (.const (T + 3 * η)))).filter l)).mul k.cast_nonneg (k * (r - mean L Z g) + η) (by linarith)).and
    (l (eventually_gt_atTop 0))).exists
  refine jump_le ?_
  filter_upwards [eventually_size (g + L.up K) Z p, (eventually_all_finset (Iic (K + k))).2 fun i _ => eventually_size (g + L.up i) (⊤ : W.Sub) p] with c a top
  simp only [mem_Iic, (Sub.IsTame.top (pos.add _)).jump, Set.mem_Icc] at top a
  have eq i : co L Z (g + fun _ => c) i = Sub.size (⊤ : W.Sub) (g + L.up i + fun _ => c) - Z.size (g + L.up i + fun _ => c) := by rw [co, add_right_comm, excess_principal, top_sup_eq]
  have size g (Z : W.Sub) : 0 ≤ Z.size g := Sub.size_bot (W := W) g ▸ Sub.size_mono g bot_le
  have rest : _ ≤ T := single_le_sum (fun i _ => add_nonneg (size (g + L.up i) ⊤) p.le) (mem_range.2 (K.mod_lt k0))
  have sub := (subadditive L Z (g + fun _ => c)).apply_mul_add_le (K / k) k (K % k)
  rw [Nat.div_add_mod', eq K, eq (K % k)] at sub
  have low : co L Z g K - jump (g + L.up K) Z - (T + 3 * η) ≤ (K / k : ℕ) * co L Z (g + fun _ => c) k := by
    rw [co, excess_principal, top_sup_eq]; linarith [top K (by simp), top (K % k) (by have := K.mod_le k; omega), size (g + L.up (K % k) + fun _ => c) Z]
  grw [mul_le_mul_of_nonneg_right Nat.cast_div_le (excess_nonneg₃ ..), div_mul_eq_mul_div, le_div_iff₀' (by positivity)] at low
  have := le_of_mul_le_mul_left (a := (K : ℝ)) (b := -(k * (r - mean L Z g) + η)) (c := co L Z (g + fun _ => c) k) (by linarith) (mod_cast K0)
  rw [eq] at this; rw [co, excess_principal, top_sup_eq]; linarith [top k (by simp)]

end FormsAsCovers.Summit.Products.Generic
