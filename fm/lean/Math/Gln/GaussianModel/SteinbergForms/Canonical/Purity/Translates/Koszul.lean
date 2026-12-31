import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.SpreadFamilies
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Units

noncomputable section
namespace SteinbergForms.Canonical.Folding.Based
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub Filter Topology Finset Filling Filling.FilledFibreForms
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg)

theorem exists_apart (α : Type) [Countable α] {S A : Set Site} (s : S.Countable) (a : A.Countable) :
    ∃ σ : α → Equiv.Perm Site, (Pairwise fun i j => Disjoint (σ i '' S) (σ j '' S)) ∧ ∀ i, Disjoint A (σ i '' S) :=
  (exists_copies α Set.countable_empty s a (by simp)).imp fun _ h => ⟨h.1.pairwise, h.2⟩

def dif (n : ℕ) (W : ℝ) : ℕ → ℝ → ℝ
  | 0, x => max x 0 ^ (n - 1)
  | c + 1, x => dif n W c x - dif n W c (x - W)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {k : Fin 2} {W : ℝ}
set_option linter.unusedSectionVars false

theorem dif_nonpos (p : 0 ≤ W) {x} (l : x ≤ 0) (c) : dif n W c x = 0 := by
  induction c generalizing x with
  | zero => have := Nat.AtLeastTwo.prop (n := n); simp [dif, l]; omega
  | succ c ih => rw [dif, ih l, ih (by linarith), sub_self]

section
variable {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) {α : Type} {u v w w' : Fin 2 → ℝ} {a b : Y.Pt → Bop K} {f : α → Y.Pt → Bop K} {θ : ℝ} {S U : Set Site}

structure Form (w : Fin 2 → ℝ) (a : Y.Pt → Bop K) : Prop where
  int : Y.gauss.Integral (std n w) a
  off : Off Y.sites a

abbrev whole (v : Fin 2 → ℝ) := Y.gauss.lattice (std n v)

def mult (w v : Fin 2 → ℝ) (a : Y.Pt → Bop K) := (Y.act (std n (v - w)) (std n v) a).act (whole Y (v - w))

def ideal (θ : ℝ) (w v : Fin 2 → ℝ) (f : α → Y.Pt → Bop K) (s : Finset α) := (s.sup fun i => mult Y w v (f i)) ⊔ twist θ (whole Y v)

def col (θ : ℝ) (w v : Fin 2 → ℝ) (f : α → Y.Pt → Bop K) (s : Finset α) : ℝ := len (whole Y v) (ideal Y θ w v f s)

@[simp] theorem flat (w) : Y.gauss.height (std n w) = 0 := by
  rw [Filling.Divisor.std_apply, map_sum]; exact sum_eq_zero fun k _ => by rw [← Finsupp.smul_single_one, map_smul, Y.gauss_height, smul_zero]

theorem rk_parts (p : 0 ≤ W) (s : Finset (Fin n)) (D) :
    rk (Y.frame D) - rk (s.sup fun i => Y.part D (.single (.coord k i) W)) = Y.unit * max (deg D (k + 1)) 0 ^ (n - 1) * dif n W #s (deg D k) := by
  have q (i) : (0 : Filling.Divisor n) ≤ .single (.coord k i) W := Finsupp.single_nonneg.2 p
  induction s using Finset.cons_induction generalizing D with
  | empty => fin_cases k <;> simp [Y.rk_frame, Filling.Divisor.volume, dif] <;> ring
  | cons i s m ih =>
    have b := ih (D - .single (.coord k i) W)
    have c := rk_sup_add_inf (s.sup fun j => Y.part D (.single (.coord k j) W)) (Y.part D (.single (.coord k i) W))
    rw [← Y.gauss.rk_image_one (sub_le_self D (q i)) le_rfl, ← Y.gauss.rk_image_one (sub_le_self D (q i)) (Finset.sup_le fun i _ => Y.part_le _ (q i)),
      (Frames.Acts.one (sub_le_self D (q i))).image_frame, Finset.apply_sup_eq_sup_comp _ (Lin.Map.image_sup _) (Lin.Map.image_bot _), ← Frames.part] at b
    simp only [Function.comp_def, Frames.image_part (q _) (q _)] at b
    rw [Y.graded.sup_inf (fun _ => p) m] at c
    simp at b
    rw [sup_cons, sup_comm, card_cons, dif]; linarith [ih D]

include Y in
theorem dif_top (p : 0 ≤ W) {x} (l : n * W ≤ x) : dif n W n x = 0 := by
  have := rk_parts Y (k := 0) p univ (std n ![x, 1])
  rw [← Y.graded.frame_eq (fun _ => rfl) (fun _ => p) (by simpa)] at this
  simpa [Y.unit_pos.ne'] using this

variable {Y}

theorem on_perm {P : Type} {a : P → Bop K} (o : ∀ y, (a y).On S) (σ : Equiv.Perm Site) (y) : ((σ • a) y).On (σ '' S) := by
  simpa [Bop.On, Bop.val_perm] using On.image (o y) σ

theorem off_of_on {P : Type} {a : P → Bop K} (o : ∀ y, (a y).On S) (d : Disjoint U S) : Off U a := fun y => (o y).mono d.subset_compl_left

theorem mult_eq (e : u + w = v) : mult Y w v a = (Y.act (std n u) (std n v) a).act (whole Y u) := by obtain rfl := eq_sub_of_add_eq e; rfl

theorem below {M s} (l : M ≤ whole Y v) : M ≲ ideal Y θ w v f s := l.trans_within ⟨θ, le_sup_right⟩

namespace Form
variable (h : Form Y w a)
include h

theorem acts (e : u + w = v) : Y.Acts (std n u) (std n v) a := .of_mem h.int.mem h.off (by simp [← e])

theorem mul (k : Form Y w' b) : Form Y (w + w') (a * b) := ⟨h.int.mul k.int (by simp), h.off.mul k.off⟩

theorem mult_le : mult Y w v a ≤ whole Y v := Y.gauss.act_le_lattice (by simpa using h.int) h.off

theorem act_mult (k : Form Y w' b) (e : u + w = v) : (Y.act (std n u) (std n v) a).act (mult Y w' u b) = mult Y (w + w') v (a * b) := by
  rw [mult, ← act_comp, ← (h.acts e).act_mul (k.acts (sub_add_cancel ..)), mult_eq (u := u - w') (by rw [← e]; abel)]

theorem act_ideal (k : ∀ i, Form Y w' (f i)) (e : u + w = v) (s) : (Y.act (std n u) (std n v) a).act (ideal Y θ w' u f s) ≤ ideal Y θ (w + w') v (a * f ·) s := by
  rw [ideal, act_sup, act_twist, ← mult_eq e, Finset.apply_sup_eq_sup_comp _ (act_sup _) (act_bot _)]
  exact sup_le_sup (sup_mono_fun fun i _ => (h.act_mult (k i) e).le) ((twist θ).mono h.mult_le)

theorem mult_mul_le (k : Form Y w' b) : mult Y (w + w') v (a * b) ≤ mult Y w v a := (h.act_mult k (sub_add_cancel ..)).ge.trans (act_mono _ k.mult_le)

theorem stable (k : ∀ i, Form Y w' (f i)) (c : ∀ i, Commute a (f i)) (e : u + w = v) (s) : (Y.act (std n u) (std n v) a).act (ideal Y θ w' u f s) ≤ ideal Y θ w' v f s :=
  (h.act_ideal k e s).trans (sup_le_sup_right (sup_mono_fun fun i _ => by beta_reduce; rw [c i, add_comm]; exact (k i).mult_mul_le h) _)

theorem lies (o : Off U a) (d : Disjoint Y.sites U) : Lies Uᶜ (mult Y w v a) :=
  Lies.act (Lies.mono (Y.gauss.lies_lattice _) d.subset_compl_right) (On.mono ((h.acts (sub_add_cancel ..)).on o) (Set.union_subset d.subset_compl_right le_rfl))

end Form

def step (k : Fin 2) (b : ℝ) (w : Fin 2 → ℝ) (j : ℕ) : Fin 2 → ℝ := Pi.single (k + 1) b + (j : ℝ) • w

theorem hilbert [DecidableEq α] (h : ∀ i, Form Y w (f i)) (c : ∀ i j, Commute (f i) (f j)) (b) : Hilbert fun s j => col Y θ w (step k b w j) f s := by
  have e (j) : step k b w j + w = step k b w (j + 1) := by simp only [step]; push_cast; module
  have split (i s v) : col Y θ w v f s = col Y θ w v f (insert i s) + len (mult Y w v (f i)) (ideal Y θ w v f s) := by
    rw [col, len_eq_of_le_left (h i).mult_le _ (below le_rfl), col, ideal, ideal, sup_insert, sup_assoc]
  have push (i s j) {M} (l : M ≤ _) := len_push _ ((h i).stable (θ := θ) h (c i) (e j) s) (below l)
  refine ⟨fun _ _ => len_nonneg .., fun s => len_of_le ((Y.gauss.lattice_le_sub _).trans ?_), fun i s j => ?_, fun i x s j => ?_⟩
  · simp [Y.frame_eq_bot (D := std n (step k b w 0)) fun p => by simpa [step] using p k]
  · have := push i s j le_rfl
    rw [← mult_eq (e j), ← col] at this
    simp only [kernel]; linarith [split i s (step k b w (j + 1))]
  have p := push x s (j + 1) (h i).mult_le
  have q := len_push (Y.act _ _ (f i)) (M := whole Y _) ((act_sup ..).trans_le (sup_le_sup ((h i).act_mult (h x) (e (j + 1))).le ((h i).stable (θ := θ) h (c i) (e _) s)))
    ⟨θ, le_sup_of_le_right le_sup_right⟩
  rw [(h x).act_mult (h i) (e _), c x i] at p
  rw [← mult_eq (e _)] at q
  have r := len_eq_of_le_left ((h i).mult_mul_le (h x)) (ideal Y θ w (step k b w (j + 1 + 1)) f s) (below (h i).mult_le)
  have t := len_eq_of_le_left (h x).mult_le (ideal Y θ w (step k b w (j + 1)) f s) (below le_rfl)
  rw [← col] at t
  simp only [kernel]; linarith [split i s (step k b w (j + 1)), split x s (step k b w (j + 1)), split i s (step k b w (j + 1 + 1))]

variable (Y) in
theorem exists_coords (k : Fin 2) (p : 0 ≤ w) (q : 0 ≤ θ) (u : U.Countable) : ∃ f : Fin n → _, (∀ i, Form Y w (f i) ∧ Off U (f i) ∧ ∀ j, Commute (f i) (f j)) ∧ ∀ v s,
    col Y θ w v f s = θ * Y.unit * (max (v (k + 1)) 0 ^ (n - 1) * dif n (w k) 0 (v k) - max (v (k + 1) - w (k + 1)) 0 ^ (n - 1) * (dif n (w k) 0 (v k) - dif n (w k) #s (v k))) := by
  classical
  have eff (l i) : (0 : Filling.Divisor n) ≤ .single (.coord l i) (w l) := Finsupp.single_nonneg.2 (p l)
  let E (i) : Filling.Divisor n := .single (.coord k i) (w k) + .single (.coord (k + 1) 0) (w (k + 1))
  have pos (i) : 0 ≤ E i := add_nonneg (eff _ _) (eff _ _)
  have degree (i) : deg (E i) = w := by ext l; fin_cases k <;> fin_cases l <;> simp [E]
  have zero (i) : Y.gauss.height (E i) = 0 := by
    simp only [E]; rw [← Finsupp.smul_single_one, ← Finsupp.smul_single_one _ (w _), map_add, map_smul, map_smul, Y.gauss_height, Y.gauss_height]; simp
  choose a b inv _ using fun i => Y.exists_unit (D := std n w - E i) (by simp [degree]) u
  obtain ⟨S, c, o⟩ := Y.exists_sites (a := Sum.elim a b) (Sum.rec (⟨_, inv · |>.left.mem⟩) (⟨_, inv · |>.right.mem⟩))
  obtain ⟨σ, apart, fresh⟩ := exists_apart (Fin n) c (Y.countable.union u)
  have off (i j) := off_of_on (on_perm (o j) (σ i)) (fresh i)
  have form (i) : Form Y w (σ i • a i) := ⟨((Fibre.integral_iff.2 ((inv i).left.perm _)).vanishes.change (s := 0)
    (Y.forms_mono (sub_le_self _ (pos i)) ((inv i).left.perm _).mem) (by simp [zero])).integral, (off i (.inl i)).left⟩
  refine ⟨fun i => σ i • a i, fun i => ⟨form i, (off i (.inl i)).right, fun j => ?_⟩, fun v s => ?_⟩
  · obtain rfl | ne := eq_or_ne j i
    exacts [.refl _, (off_of_on (on_perm (o (.inl i)) (σ i)) (apart ne)).commute (on_perm (o (.inl j)) _)]
  have e (i) : mult Y w v (σ i • a i) = whole Y v ⊓ sub (Y.part (std n v) (E i)) := by
    have h : Y.Inverse (std n v - E i - std n (v - w)) (σ i • a i) (σ i • b i) := by convert (inv i).perm (σ i) using 1; rw [map_sub]; abel
    rw [Y.gauss.lattice_inf_part (pos i) (sub_add_cancel ..), zero, neg_zero, twist_zero, ← h.act_lattice Y.gauss (by simp [degree]) (form i).off (off i (.inr i)).left,
      ← act_comp, ← (Frames.Acts.one (sub_le_self _ (pos i))).act_mul ⟨h.left.mem, (form i).off⟩, one_mul, mult]
  have sat := Y.graded.saturated (std n v) (s.image fun i => Pi.single k (Pi.single i (w k).toNNReal) + Pi.single (k + 1) (Pi.single 0 (w (k + 1)).toNNReal))
  simp only [sup_image, Function.comp_def, Filling.Divisor.mono_add, Filling.Divisor.mono_single, Real.coe_toNNReal _ (p _)] at sat
  have le := Finset.sup_le (s := s) fun i _ => Y.part_le (std n v) (pos i)
  have x := len_eq_of_le_left (lat_mono le) (twist θ (lat (Y.frame (std n v))))
  rw [len_twist_self _ q, span_lat] at x
  nth_rw 2 [twist_lat] at x
  rw [inf_comm, len_inf_of_le (lat_le_sub_iff.2 le), len_lat_ball _ q] at x
  have y := Y.gauss.rk_image_one (sub_le_self (std n v) (eff (k + 1) 0)) (Finset.sup_le (s := s) fun i _ => Y.part_le _ (eff k i))
  simp only [Finset.apply_sup_eq_sup_comp _ (Lin.Map.image_sup _) (Lin.Map.image_bot _), Function.comp_def, Frames.image_part (eff _ _) (eff _ _)] at y
  have r (s) := rk_parts Y (k := k) (p k) s (std n v - .single (.coord (k + 1) 0) (w (k + 1)))
  have z := rk_parts Y (k := k) (p k) ∅ (std n v)
  have r₀ := r ∅
  simp at r z r₀
  simp only [col, ideal, e]
  rw [whole, ← sat, Y.gauss_lattice, lat_inf_sub, inf_eq_right.2 le]
  linear_combination -x + θ * (z - r₀ + r s - y)

variable (Y) in
def Kleiman (θ : ℝ) (w v : Fin 2 → ℝ) (γ e : ℝ) (U : Set Site) (𝓕 : Set (Y.Pt → Bop K)) : Prop := ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (f : α → _),
  (∀ a, f a ∈ 𝓕 ∧ Form Y w (f a) ∧ ∀ y, (f a y).On U) ∧
    ∀ J, Lies Uᶜ J → twist θ (whole Y v) ≤ J → ∑ a, len (whole Y v) (mult Y w v (f a) ⊔ J) ≤ Fintype.card α * (γ * len (whole Y v) J + e)

end

variable {I : Type*} {l : Filter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {β : Type} [Fintype β] {w : I → Fin 2 → ℝ} {θ : I → ℝ}
  {U : I → β → Set Site} {𝓕 : ∀ i, β → Set ((Y i).Pt → Bop (K i))} {b ε : ℝ}

theorem eventually_generate (pb : 0 ≤ b) (pos : ∀ᶠ i in l, w i k = W ∧ 0 ≤ w i ∧ 0 < θ i) (small : Tendsto (w · (k + 1)) l (𝓝 0))
    (sites : ∀ i c, (U i c).Countable ∧ Disjoint (Y i).sites (U i c)) (apart : ∀ i, Pairwise fun c d => Disjoint (U i c) (U i d))
    (spread : ∀ γ > 0, ∀ᶠ J in atTop, ∀ e > 0, ∀ c, ∀ᶠ i in l, Kleiman (Y i) (θ i) (w i) (step k b (w i) J) γ (θ i * (Y i).unit * e) (U i c) (𝓕 i c)) (pε : 0 < ε) :
    ∀ᶠ i in l, ∃ f : β → _, (∀ c, f c ∈ 𝓕 i c) ∧ ∀ s, #s = n → col (Y i) (θ i) (w i) (step k b (w i) n) f s ≤ θ i * (Y i).unit * ε := by
  classical
  have ne : k ≠ k + 1 := by omega
  have key (B : Finset β) : ∀ ε > 0, ∀ J : ℕ, ∀ᶠ i in l, ∃ f : Fin n ⊕ β → _, (∀ c ∈ B, f (.inr c) ∈ 𝓕 i c) ∧ (∀ a, Form (Y i) (w i) (f a) ∧ ∀ c ∉ B, Off (U i c) (f a)) ∧
      (∀ a c, Commute (f a) (f c)) ∧ ∀ s ⊆ univ.disjSum B, #s ≤ n → ∀ j ≤ J,
        |col (Y i) (θ i) (w i) (step k b (w i) j) f s - θ i * (Y i).unit * (b ^ (n - 1) * dif n W #s (j * W))| ≤ θ i * (Y i).unit * ε := by
    induction B using Finset.induction with
    | empty =>
      intro ε pε J
      have near (c : Fin (n + 1)) (j : Fin (J + 1)) := ((Continuous.tendsto (f := fun δ : ℝ => |max (b + j * δ) 0 ^ (n - 1) * dif n W 0 (j * W) -
        max (b + j * δ - δ) 0 ^ (n - 1) * (dif n W 0 (j * W) - dif n W c (j * W)) - b ^ (n - 1) * dif n W c (j * W)|) (by fun_prop) 0).comp small).eventually_le_const
          (u := ε) (by simpa [pb, mul_sub])
      filter_upwards [pos, eventually_all.2 fun c => eventually_all.2 (near c)] with i ⟨eW, pw, pθ⟩ near
      obtain ⟨f, h, e⟩ := exists_coords (Y i) k pw pθ.le (Set.countable_iUnion (sites i · |>.1))
      have pz := mul_pos pθ (Y i).unit_pos
      refine ⟨f ∘ Sum.elim id 0, by simp, fun a => ⟨(h _).1, fun c _ => (h _).2.1.mono (Set.subset_iUnion _ c)⟩, fun _ _ => (h _).2.2 _, fun s sub few j le => ?_⟩
      rw [disjSum_empty] at sub
      obtain ⟨s, _, rfl⟩ := subset_map_iff.1 sub
      rw [card_map] at few ⊢
      rw [show col (Y i) (θ i) (w i) (step k b (w i) j) (f ∘ Sum.elim id (0 : β → _)) (s.map .inl) = _ from .trans (by rw [col, ideal, sup_map]; rfl) (e (step k b (w i) j) s),
        ← mul_sub, abs_mul, abs_of_pos pz]
      exact mul_le_mul_of_nonneg_left (by simpa [step, ne, eW] using near ⟨#s, by omega⟩ ⟨j, by omega⟩) pz.le
    | insert c B out ih =>
      intro ε pε J
      obtain ⟨e, pe, tiny⟩ := exists_pos_mul_lt pε (3 * (J + 2) ^ n)
      set N := (Fintype.card (Finset (Fin n ⊕ β)) : ℝ)
      set Q := |b ^ (n - 1) * dif n W (n - 1) (n * W)| + e
      obtain ⟨γ, pγ, rare⟩ := exists_pos_mul_lt pe (N * (Q + 1))
      obtain ⟨J', high, spread⟩ := ((eventually_ge_atTop (max J n)).and ((tendsto_add_atTop_nat 1).eventually (spread γ pγ))).exists
      obtain ⟨d, pd, least⟩ := exists_pos_mul_lt pe (3 * (J' + 1))
      have de : 3 * d ≤ e := by nlinarith [J'.cast_nonneg (α := ℝ)]
      filter_upwards [pos, ih d pd (J' + 1), spread γ pγ c] with i ⟨eW, pw, pθ⟩ ⟨f, mem, form, comm, old⟩ ⟨α, _, _, g, good, mean⟩
      have pW : 0 ≤ W := eW ▸ pw k
      have pz := mul_pos pθ (Y i).unit_pos
      generalize θ i * (Y i).unit = z at *
      set A := (univ : Finset (Fin n)).disjSum B
      have const {c} (e : c + 1 = n) (j) (l : n ≤ j) : dif n W c (j * W) = dif n W (n - 1) (n * W) := by
        induction j, l using Nat.le_induction with
        | base => congr; omega
        | succ j l h =>
          have := dif_top (Y i) pW (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l.trans j.le_succ)) pW)
          nth_rw 2 [← e] at this
          simpa [dif, sub_eq_zero, add_mul, h] using this
      obtain ⟨a, _, best⟩ := exists_le_of_sum_le (s := univ) (f := fun a => ∑ s ∈ A.powerset with #s + 1 = n,
          len (whole (Y i) _) (mult (Y i) (w i) _ (g a) ⊔ ideal (Y i) (θ i) (w i) (step k b (w i) (J' + 1)) f s)) (g := fun _ => z * e) univ_nonempty <| by
        rw [sum_comm]
        refine (sum_le_card_nsmul _ _ (Fintype.card α * (γ * (z * Q) + z * γ)) fun s m => ?_).trans ?_
        · simp only [mem_filter, mem_powerset] at m
          have lies := Lies.mono ((Y i).gauss.lies_lattice (std n (step k b (w i) (J' + 1)))) (sites i c).2.subset_compl_right
          refine (mean _ (Class.sup _ (Class.finsetSup _ fun a _ => (form a).1.lies ((form a).2 c out) (sites i c).2) (by sites)) le_sup_right).trans ?_
          have := (abs_sub_le_iff.1 (old s m.1 (by omega) _ le_rfl)).1
          grw [const m.2 _ (by omega), sub_le_iff_le_add', le_abs_self (b ^ _ * _), ← mul_add] at this
          gcongr; exact this.trans (mul_le_mul_of_nonneg_left (add_le_add_right (by linarith) _) pz.le)
        · grw [← rare, nsmul_eq_mul, card_le_univ]; simp only [sum_const, card_univ, nsmul_eq_mul]; linarith
      have off (x) : Commute (f x) (g a) := ((form x).2 c out).commute (good a).2.2
      set f' := Function.update f (.inr c) (g a)
      have form' : ∀ x, Form (Y i) (w i) (f' x) ∧ ∀ c' ∉ insert c B, Off (U i c') (f' x) :=
        (Function.forall_update_iff f fun _ a => Form (Y i) (w i) a ∧ ∀ c' ∉ insert c B, Off (U i c') a).2
          ⟨⟨(good a).2.1, fun _ h => off_of_on (good a).2.2 (apart i fun e => h (by simp [e]))⟩, fun x _ => ⟨(form x).1, fun _ h => (form x).2 _ (mt mem_insert_of_mem h)⟩⟩
      have comm' (x y) : Commute (f' x) (f' y) := by simp only [f', Function.update_apply]; split_ifs; exacts [.refl _, (off _).symm, off _, comm ..]
      have same {s} (l : s ⊆ A) (v) : ideal (Y i) (θ i) (w i) v f' s = ideal (Y i) (θ i) (w i) v f s :=
        congrArg (· ⊔ _) (sup_congr rfl fun x m => congrArg _ (Function.update_of_ne (by rintro rfl; exact out (by simpa [A] using l m)) ..))
      refine ⟨f', fun x m => ?_, form', comm', fun s sub few j le => ?_⟩
      · obtain rfl | ne := eq_or_ne x c
        exacts [by simpa [f'] using (good a).1, by simpa [f', ne] using mem x (by simpa [ne] using m)]
      replace old (s) (l : s ⊆ A) (few j le) := old s l few j le
      simp +contextual only [col, ← same] at old; simp only [← col.eq_1] at old
      have erase : s.erase (.inr c) ⊆ A := by
        rintro (x | x) m
        exacts [by simp [A], by simpa [A, show x ≠ c by simpa using ne_of_mem_erase m] using sub (mem_of_mem_erase m)]
      have one : e ≤ (J + 2) ^ n * e := le_mul_of_one_le_left pe.le (one_le_pow₀ (by linarith [J.cast_nonneg (α := ℝ)]))
      obtain new | new := em' (Sum.inr c ∈ s)
      · exact (old s (by simpa [new] using erase) few j (by omega)).trans (mul_le_mul_of_nonneg_left (by linarith) pz.le)
      have H := hilbert (k := k) (θ := θ i) (form' · |>.1) comm' b
      obtain _ | j := j
      · simp only [H.zero]; simpa [dif_nonpos pW le_rfl] using (mul_pos pz pε).le
      have next (c j : ℕ) : dif n W (c + 1) (↑(j + 1) * W) = dif n W c (↑(j + 1) * W) - dif n W c (j * W) := by simp [dif, add_mul]
      have card := card_erase_add_one new
      have upper := H.kernel_le (A := A) (i := .inr c) (n := n) (J := J) (J' := J') (e := z * e) (e' := z * (3 * d)) (by simp [A]) (by omega) (by positivity) (by positivity)
        (fun s sub few x m out j le => by
          have := old _ (insert_subset m sub) ((card_insert_le ..).trans few) (j + 1) (by omega)
          rw [card_insert_of_notMem out, next] at this
          simp only [kernel]; linarith [abs_le.1 this, abs_le.1 (old s sub few.le (j + 1) (by omega)), abs_le.1 (old s sub few.le j (by omega))])
        (fun s sub few => best.trans' <| (single_le_sum (a := s) (fun _ _ => len_nonneg ..) (by simp [sub, few])).trans' <| by
          rw [← same sub, col, ideal, ideal, sup_insert, sup_assoc]; simp [f']) (n - #s) _ erase (by omega) j (by omega)
      have lower := H.ker (.inr c) (s.erase (.inr c)) j
      grw [pow_le_pow_right₀ (by linarith [J.cast_nonneg (α := ℝ)]) (Nat.sub_le n _), show (J' + 1) * (z * (3 * d)) ≤ z * e by linear_combination z * least] at upper
      simp only [kernel, insert_erase new] at upper lower
      have x := abs_le.1 (old _ erase (by omega) (j + 1) (by omega))
      have y := abs_le.1 (old _ erase (by omega) j (by omega))
      rw [← card, next, abs_le]
      constructor <;> linarith [mul_le_mul_of_nonneg_left de pz.le, mul_le_mul_of_nonneg_left one pz.le, mul_lt_mul_of_pos_left tiny pz, mul_pos pz pd]
  filter_upwards [pos, key univ ε pε n] with i ⟨eW, pw, _⟩ ⟨f, mem, _, _, h⟩
  refine ⟨f ∘ .inr, (mem · (mem_univ _)), fun s e => (le_abs_self _).trans ?_⟩
  simpa [e, dif_top (Y i) (eW ▸ pw k) le_rfl, col, ideal, Function.comp_def] using h (s.map .inr) (by simp) (by simp [e]) n le_rfl

end SteinbergForms.Canonical.Folding.Based
