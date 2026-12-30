import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.BoundedFunctions
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.OperatorMatrices
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.ApproximateInclusions

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Filling.FilledFibreForms Lin.Sub
open SteinbergRankThree (Bop)
open RankTwoForms.Heights (Nearly)
open Filling.Divisor (std deg ample_std)
set_option linter.unusedSectionVars false

variable {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {d d' e e' t θ ε : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {X Z : K.Mod ι}

theorem nearly_act (h : Nearly d e X Z) (f : K.Map ι κ) : Nearly d e (f.act X) (f.act Z) := by simpa only [act_eq_relImage] using h.relImage _

theorem nearly_preact (h : Nearly d e X Z) (f : K.Map κ ι) : Nearly d e (f.submodulePreimage X) (f.submodulePreimage Z) := h.relPreimage _

theorem nearly_sub (f g : K.Map ι κ) (X) : Nearly 0 (rk (f - g).range) (f.act X) (g.act X) := ⟨le_rfl, _, le_rfl, by
  simpa using (act_add_le g (f - g) X).trans (sup_le_sup_left ((act_mono _ (show X ≤ sub ⊤ by simp)).trans (act_sub ..).le) _)⟩

theorem nearly_ball (p : 0 ≤ t) (Z : K.Mod ι) : Nearly t (gens (ball t) Z) (ball 0) Z := .of_twist_left (by simpa using RankTwoForms.Heights.Nearly.of_gens (ball t) Z) p

theorem tail_eq (f : K.Map Unit Unit) : tail t f = gens (twist t (f.act (ball 0))) (ball 0) := by rw [tail, ← gens_twist t]; simp [-gens_twist]

theorem nearly_tail (p : 0 ≤ t) (f : K.Map Unit Unit) : Nearly t (tail t f) (f.act (ball 0)) (ball 0) := by
  rw [tail_eq, ← act_twist, gens_act]
  simpa using (nearly_act (nearly_ball p (f.submodulePreimage (ball 0))) f).trans_le (act_le_iff.2 le_rfl)

@[fun_prop] theorem bdd_gens (A B : P → K.Mod ι) : Bdd fun y => gens (A y) (B y) :=
  ⟨_, fun _ => (abs_of_nonneg (gens_nonneg ..)).trans_le ((gens_le_rk ..).trans (rk_le_card _))⟩

def Mostly (w : Weight P) (d e : ℝ) (A B : P → K.Mod ι) : Prop := ∃ g, Bdd g ∧ w g ≤ e ∧ ∀ y, Nearly d (g y) (A y) (B y)

namespace Mostly
variable {w : Weight P} {A B : P → K.Mod ι}

theorem mono (h : Mostly w d e A B) (a : d ≤ d') (b : e ≤ e') : Mostly w d' e' A B := h.imp fun _ h => ⟨h.1, h.2.1.trans b, (h.2.2 · |>.mono a le_rfl)⟩

theorem gens_le : Mostly w d e A B → (w fun y => gens (twist d (A y)) (B y)) ≤ e := fun ⟨_, b, l, h⟩ => (w.mono' (by fun_prop) b (h · |>.gens_le)).trans l

theorem excess_span_le_of_mostly : Mostly w d e A B → (w fun y => exc (span (A y)) (span (B y))) ≤ e := fun ⟨_, b, l, h⟩ => (w.mono' (by fun_prop) b (h · |>.excess_span_le)).trans l

end Mostly

theorem mostly_of_len {w : Weight P} [w.IsMean] {A : P → K.Mod Unit} (p : 0 < θ) (h : (1 - ε) * θ ≤ w fun y => len (A y ⊓ ball 0) (ball θ)) : Mostly w θ ε (fun _ => ball 0) A := by
  refine ⟨fun y => gens (ball θ) (A y), by fun_prop, ?_, fun _ => nearly_ball p.le _⟩
  have := h.trans (w.mono (g := fun y => (θ - 0) * rk (lead θ (A y))) fun _ => le_mul_rk_lead _ p.le)
  simp only [gens_ball]
  rw [Weight.const_mul] at this; rw [Weight.map_sub, mean_const, Nat.card_unique, Nat.cast_one]
  exact le_of_mul_le_mul_left (by linarith) p

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo]

theorem Flat.mostly {Y : Fibre n K} {u} (h : Flat Y θ ε u) (p : 0 < θ) : Mostly Y.gauss.mean θ ε (fun _ => ball 0) (u · |>.lattice) :=
  mostly_of_len p (h.long.trans (depth_eq h.integral θ).le)

variable (n) in
theorem exists_flat (p : 0 < ε) : ∃ η ∈ Set.Ioo 0 ε, ∀ {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {u}, Y.Narrow η u → ∃ c ∈ Y.forms ((ε - η) • std n 1), Flat Y 1 ε (u * c) := by
  have pv := ((ample_std (n := n)).smul p).volume_pos
  obtain ⟨η, pη, lt, small⟩ := ((eventually_lt_nhds p).and ((continuousAt_const (y := (ε • std n 1).volume * (1 - ε))).eventually_lt
    ((Filling.Divisor.continuous_volume (-std n 1) (ε • std n 1)).mul (g := fun η => 1 - η - η) (by fun_prop)).continuousAt (by simpa [pv]))).exists_gt
  refine ⟨η, ⟨pη, lt⟩, fun h => ?_⟩
  obtain ⟨c, mc, int, long⟩ := Fibre.exists_saturated (E := η • -std n 1 + ε • std n 1) h.1 (fun _ => by simpa) pη
  rw [show η • std n 1 + (η • -std n 1 + ε • std n 1) = ε • std n 1 by module] at int long
  have := (η • -std n 1 + ε • std n 1).volume_nonneg
  exact ⟨c, by convert mc using 2; module, int,
    le_of_mul_le_mul_left (by dsimp at small; linear_combination long 1 zero_le_one + small.le + (η • -std n 1 + ε • std n 1).volume * h.2) pv⟩

end

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {I : Type} {l : Filter (ℕ × I)} {K : ℕ × I → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] {Y : ∀ j, Fibre n (K j)} {M : I → ℝ}
  {x z : Germs l Y} {f g : Ops Y}

variable (Y ι) in
abbrev ModuleFamilies := ∀ j, (Y j).Pt → (K j).Mod ι

variable (l Y M) in
def Below (e : ℝ) (A B : ModuleFamilies ι Y) : Prop := ∀ δ > 0, ∃ t : ℕ → ℝ, ∀ᶠ j in l, Mostly (Y j).gauss.mean (t j.1 * M j.2) (e + δ) (A j) (B j)

namespace Below
variable {A B C : ModuleFamilies ι Y} {A' B' : ModuleFamilies κ Y} {A'' B'' : ModuleFamilies μ Y}

theorem of_mostly {t : ℕ → ℝ} (h : ∀ᶠ j in l, Mostly (Y j).gauss.mean (t j.1 * M j.2) e (A j) (B j)) : Below l Y M e A B := fun _ p =>
  ⟨t, h.mono fun _ h => h.mono le_rfl (by linarith)⟩

theorem of_le (h : ∀ j y, A j y ≤ B j y) : Below l Y M 0 A B := of_mostly (t := 0) <| .of_forall fun j => ⟨fun _ => 0, by fun_prop, by simp, fun y => by simpa using RankTwoForms.Heights.Nearly.of_le (h j y)⟩

theorem mono (h : Below l Y M e A B) (k : e ≤ e' := by linarith) : Below l Y M e' A B := fun δ p => (h δ p).imp fun _ h => h.mono fun _ h => h.mono le_rfl (by linarith)

theorem imp (h : Below l Y M e A B) (k : ∀ j y {d e}, Nearly d e (A j y) (B j y) → Nearly d e (A' j y) (B' j y)) : Below l Y M e A' B' := fun δ p =>
  (h δ p).imp fun _ h => h.mono fun j ⟨g, b, l, h⟩ => ⟨g, b, l, fun y => k j y (h y)⟩

theorem imp₂ (h : Below l Y M e A B) (h' : Below l Y M e' A' B')
    (k : ∀ j y {d d' e e'}, Nearly d e (A j y) (B j y) → Nearly d' e' (A' j y) (B' j y) → Nearly (d + d') (e + e') (A'' j y) (B'' j y)) : Below l Y M (e + e') A'' B'' := fun δ p => by
  obtain ⟨t, h⟩ := h _ (half_pos p)
  obtain ⟨t', h'⟩ := h' _ (half_pos p)
  exact ⟨t + t', (h.and h').mono fun j ⟨⟨g, b, l, h⟩, g', b', l', h'⟩ => ⟨fun y => g y + g' y, by fun_prop, by rw [Weight.map_add]; linarith,
    fun y => by simpa only [Pi.add_apply, add_mul] using k j y (h y) (h' y)⟩⟩

theorem trans (h : Below l Y M e A B) (k : Below l Y M e' B C) : Below l Y M (e + e') A C := h.imp₂ k fun _ _ _ _ _ _ a b => a.trans b

theorem left (h : Below l Y M 0 A B) (k : Below l Y M e B C) : Below l Y M e A C := (h.trans k).mono

theorem right (h : Below l Y M e A B) (k : Below l Y M 0 B C) : Below l Y M e A C := (h.trans k).mono

theorem between {A' B'} (h : Below l Y M e A B) (a : ∀ j y, (A' : ModuleFamilies ι Y) j y ≤ A j y) (b : ∀ j y, B j y ≤ (B' : ModuleFamilies ι Y) j y) : Below l Y M e A' B' :=
  (of_le a).left (h.right (of_le b))

protected theorem act (h : Below l Y M e A B) (f : ∀ j, (Y j).Pt → (K j).Map ι κ) : Below l Y M e (fun j y => (f j y).act (A j y)) fun j y => (f j y).act (B j y) :=
  h.imp fun _ _ _ _ h => nearly_act h _

protected theorem below_preact (h : Below l Y M e A B) (f : ∀ j, (Y j).Pt → (K j).Map κ ι) : Below l Y M e (fun j y => (f j y).submodulePreimage (A j y)) fun j y => (f j y).submodulePreimage (B j y) :=
  h.imp fun _ _ _ _ h => nearly_preact h _

theorem pull {f : ∀ j, (Y j).Pt → (K j).Map ι κ} (h : Below l Y M e (fun j y => (f j y).act (A j y)) B') : Below l Y M e A fun j y => (f j y).submodulePreimage (B' j y) :=
  (of_le fun _ _ => act_le_iff.1 le_rfl).left (h.below_preact f)

protected theorem sup {α : Type} {A : α → ModuleFamilies ι Y} (h : ∀ a, Below l Y M 0 (A a) B) (s : Finset α) : Below l Y M 0 (fun j y => s.sup (A · j y)) B := by
  induction s using Finset.cons_induction with
  | empty => exact of_le (by simp)
  | cons a s _ k => simp only [Finset.sup_cons]; exact ((h a).imp₂ k fun _ _ _ _ _ _ a b => a.sup b).mono

protected theorem inf {α : Type} {B : α → ModuleFamilies ι Y} (h : ∀ a, Below l Y M e A (B a)) (s : Finset α) : Below l Y M (s.card * e) A fun j y => s.inf (B · j y) := by
  induction s using Finset.cons_induction with
  | empty => exact (of_le (by simp)).mono (by simp)
  | cons a s _ k => simp only [Finset.inf_cons, Finset.card_cons, Nat.cast_succ]; exact ((h a).imp₂ k fun _ _ _ _ _ _ a b => a.inf b).mono

theorem of_eq (h : germ l f = germ l g) (A : ModuleFamilies Unit Y) : Below l Y M 0 (fun j y => (f j y).act (A j y)) fun j y => (g j y).act (A j y) := fun δ p =>
  ⟨0, ((germ_eq.1 h).eventually_le_const p).mono fun j h => ⟨fun y => rk (f j y - g j y).range, by fun_prop, h.trans (by simp), fun _ => by simpa using nearly_sub ..⟩⟩

end Below

theorem tight_iff (pos : ∀ i, 0 < M i) : (germ l f).Tight M ↔ Below l Y M 0 (fun j y => (f j y).act (ball 0)) fun _ _ => ball 0 := by
  refine ⟨fun h δ p => ?_, fun h => ⟨f, rfl, fun δ p => (h δ p).imp fun _ h => h.mono fun _ h => by simpa only [tail_eq, zero_add] using h.gens_le⟩⟩
  obtain ⟨t, h⟩ := h.eventually p
  exact ⟨(|t ·|), h.mono fun j h => ⟨_, by fun_prop, (Weight.mono _ fun _ => tail_anti _ (mul_le_mul_of_nonneg_right (le_abs_self _) (pos _).le)).trans (h.trans (by simp)),
    fun _ => nearly_tail (mul_nonneg (abs_nonneg _) (pos _).le) _⟩⟩

theorem Germs.Tight.sum {α : Type} [Fintype α] {x : α → Germs l Y} (pos : ∀ i, 0 < M i) (h : ∀ a, (x a).Tight M) : (∑ a, x a).Tight M :=
  Finset.sum_induction _ _ (fun _ _ => .add pos) (by simpa using tight_form (l := l) (M := M) (Y := Y) (a := 0) (by simp)) fun a _ => h a

theorem Germs.Tight.image (h : x.Tight M) (pos : ∀ i, 0 < M i) (e : germ l f = germ l g * x) : Below l Y M 0 (fun j y => (f j y).act (ball 0)) fun j y => (g j y).act (ball 0) := by
  obtain ⟨x, rfl⟩ := germ_surjective x
  exact (Below.of_eq (e.trans (map_mul ..).symm) _).left (by simpa only [Pi.mul_apply, act_mul] using ((tight_iff pos).1 h).act g)

theorem Germs.Tight.preimage (h : x.Tight M) (pos : ∀ i, 0 < M i) (e : germ l f = x * germ l g) :
    Below l Y M 0 (fun j y => (g j y).submodulePreimage (ball 0)) fun j y => (f j y).submodulePreimage (ball 0) := by
  obtain ⟨x, rfl⟩ := germ_surjective x
  exact .pull ((Below.of_eq (e.trans (map_mul ..).symm) _).left (((tight_iff pos).1 h).between (fun _ _ => (act_mul ..).le.trans (act_mono _ (act_le_iff.2 le_rfl))) fun _ _ => le_rfl))

theorem Germs.Full.cancel (h : x.Full) (e : x * z = 0 ∨ z * x = 0) : z = 0 := by
  obtain ⟨f, rfl, t⟩ := h
  obtain ⟨g, rfl⟩ := germ_surjective z
  have k (f g : Ops Y) (j) : size f j + size g j ≤ size (f * g) j + 1 := by
    simp only [size]; rw [← mean_const (Y j).gauss.mean 1, ← Weight.map_add, ← Weight.map_add]; exact Weight.mono _ fun _ => le_rk_mul ..
  simp only [← map_mul, germ_eq_zero] at e ⊢
  have last {h : Ops Y} (e : Tendsto (size h) l (𝓝 0)) (k : ∀ j, size f j + size g j ≤ size h j + 1) : Tendsto (size g) l (𝓝 0) :=
    squeeze_zero (size_mem _ · |>.1) (le_sub_left_of_add_le <| k ·) (by simpa using (e.add_const 1).sub t)
  exact e.elim (last · (k f g)) (last · fun j => (add_comm ..).trans_le (k g f j))

variable (M) in
structure Germs.IsTightUnit (x : Germs l Y) : Prop where
  tight : x.Tight M
  full : x.Full
  inv : ∃ z : Germs l Y, z.Tight M ∧ x * z = 1 ∧ z * x = 1

namespace Germs.IsTightUnit

theorem mul : x.IsTightUnit M → z.IsTightUnit M → (x * z).IsTightUnit M := fun ⟨a, f, u, t, p, q⟩ ⟨b, g, v, s, r, w⟩ =>
  ⟨a.mul b, f.mul g, v * u, s.mul t, by rw [mul_assoc, ← mul_assoc z, r, one_mul, p], by rw [mul_assoc, ← mul_assoc u, q, one_mul, w]⟩

theorem fills (h : (germ l f).IsTightUnit M) (pos : ∀ i, 0 < M i) : Below l Y M 0 (fun _ _ => ball 0) fun j y => (f j y).act (ball 0) :=
  let ⟨_, t, e, _⟩ := h.inv; by simpa using t.image (f := 1) pos (by simpa using e.symm)

theorem of_fills (pos : ∀ i, 0 < M i) (t : (germ l f).Tight M) (h : Below l Y M 0 (fun _ _ => ball 0) fun j y => (f j y).act (ball 0)) : (germ l f).IsTightUnit M := by
  have full : (germ l f).Full := ⟨f, rfl, tendsto_order.2 ⟨fun c p => let ⟨_, h⟩ := h _ (half_pos (sub_pos.2 p)); h.mono fun j h => by
    have k : ((Y j).gauss.mean fun y => 1 - rk (f j y).range) ≤ _ := le_of_eq_of_le (congrArg _ (by simp [excess_of_ge₂])) h.excess_span_le_of_mostly
    rw [Weight.map_sub, mean_const] at k; rw [size]; linarith, fun _ p => .of_forall fun j => (size_mem f j).2.trans_lt p⟩⟩
  choose g _ k using fun j y => Twigs.exists_section (f := f j y) (k := ⊤) IsRich.out trivial
  have e : germ l f * germ l g * germ l f = germ l f := by
    simp only [← map_mul]; exact congrArg _ (funext₂ fun j y => DFunLike.ext _ _ fun x => k j y _ (Lin.Map.mem_image.2 ⟨x, mem_top, rfl⟩))
  have a : germ l g * germ l f = 1 := sub_eq_zero.1 (full.cancel (.inl (by simp [mul_sub, ← mul_assoc, e])))
  exact ⟨t, full, germ l g, (tight_iff pos).2 ((h.act g).left (by simpa [act_mul] using Below.of_eq (M := M) (f := g * f) (g := 1) (by simpa using a) fun _ _ => ball 0)),
    sub_eq_zero.1 (full.cancel (.inr (by simp [sub_mul, e]))), a⟩

theorem exists_inv (h : x.IsTightUnit M) (pos : ∀ i, 0 < M i) : ∃ z : Germs l Y, z.IsTightUnit M ∧ x * z = 1 ∧ z * x = 1 := by
  obtain ⟨z, t, e⟩ := h.inv
  obtain ⟨z, rfl⟩ := germ_surjective z
  exact ⟨_, of_fills pos t (by simpa using h.tight.image (f := 1) pos (by simpa using e.2.symm)), e⟩

end Germs.IsTightUnit

variable {U : Set Site} {D E F : Filling.Divisor n} {a u : BoundedOperatorFamily Y}

abbrev Germs.Has (D : Filling.Divisor n) (x : Germs l Y) : Prop := x.IsForm fun _ => D

variable (l U D) in
structure Fresh (a : BoundedOperatorFamily Y) : Prop where
  poles : Poles l (fun _ => D) a
  off : ∀ᶠ j in l, Off U (a j)

theorem Poles.ring {D} (h : Poles l D a) : ∀ᶠ j in l, a j ∈ (Y j).ring := (h 1 one_pos).mono fun _ m => ⟨_, m⟩

theorem Fresh.mul (h : Fresh l U D a) (k : Fresh l U 0 u) : Fresh l U D (a * u) :=
  ⟨by simpa [Pi.add_def] using h.poles.mul k.poles, (h.off.and k.off).mono fun _ h => h.1.mul h.2⟩

variable (U) in
def Germs.Avoids (x : Germs l Y) : Prop := ∃ f, germ l f = x ∧ ∀ᶠ j in l, ∃ W : Set Site, W.Countable ∧ Disjoint W U ∧ ∀ y, GaussianFoundations.On W (f j y).graph

theorem Fresh.avoids (h : Fresh l U D a) : (form l a).Avoids U := ⟨_, rfl, (h.poles.ring.and h.off).mono fun j ⟨⟨_, m⟩, o⟩ =>
  let ⟨W, c, k⟩ := (Y j).exists_on m; ⟨W ∩ Uᶜ, c.mono Set.inter_subset_left, disjoint_compl_left.inter_left' _, fun y => GaussianFoundations.On.inter (k y) (o y)⟩⟩

theorem Germs.Avoids.mul : x.Avoids U → z.Avoids U → (x * z).Avoids U := fun ⟨f, a, h⟩ ⟨g, b, k⟩ => ⟨f * g, by rw [map_mul, a, b], (h.and k).mono fun _ ⟨⟨_, c, d, o⟩, _, c', d', o'⟩ =>
  ⟨_, c.union c', d.union_left d', fun y => Class.HasMap.comp (GaussianFoundations.On.inl (o y)) (GaussianFoundations.On.inr (o' y))⟩⟩

theorem Germs.Avoids.commute : x.Avoids U → z.IsGermOnSites U → Commute x z := by
  rintro ⟨f, rfl, h⟩ ⟨g, rfl, k⟩
  refine (map_mul ..).symm.trans (.trans (germ_eq.2 (tendsto_const_nhds.congr' (h.mono fun j ⟨_, _, d, o⟩ => ?_))) (map_mul ..))
  simp [size, fun y => (commute_of_on (o y) (k j y) d).eq, Lin.Map.range]

theorem rk_range_sub_eq_excess_ratio_graph {K : Lin} [Tensor K] [ValuedField K] (f : K.Map Unit Unit) (a b : Bop K) : rk (f * Bop.val a - Bop.val b).range = exc (Cover.ratio a b) f.graph := by
  rw [show f.graph = (f.copair (-1)).ker from Lin.Sub.rel_ext fun x y => f.rel_graph.trans (show _ ↔ Sum.elim x y ∈ (f.copair (-1)).ker by
    simp [add_neg_eq_zero]), ← Lin.Map.rk_image, Cover.ratio, Lin.Map.range, Lin.Map.range, ← Lin.Map.image_comp]
  congr 2; ext1; simp [sub_eq_add_neg]

theorem narrow_mono {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {a} (m : a ∈ Y.forms (D + e • std n 1)) (le : e ≤ e') : a ∈ Y.forms (D + e' • std n 1) :=
  Y.forms_mono (add_le_add le_rfl (smul_le_smul_of_nonneg_right le (Filling.Divisor.std_nonneg zero_le_one))) m

variable [Unbounded l]

theorem Germs.IsForm.times (h : x.Has D) (k : z.Has E) (e : D + E = F := by first | rfl | abel1) : (x * z).Has F := e ▸ Germs.IsForm.mul (fun _ => rfl) h k

theorem Fresh.exists_firm_mul (h : Fresh l U 0 u) (full : (form l u).Full) (count : U.Countable) (one : ∀ i, 1 ≤ M i) : ∃ c, Fresh l U 0 c ∧ (form l (u * c)).IsTightUnit M := by
  obtain ⟨c, k⟩ := exists_slow (l := l) (p := fun δ j (c : (Y j).Pt → Bop (K j)) => c ∈ (Y j).forms (0 + δ • std n 1) ∧ Off U c ∧ ∃ ε ≤ δ, Flat (Y j) 1 ε (u j * c)) fun ε p => by
    obtain ⟨η, ⟨q, -⟩, flat⟩ := exists_flat n p
    filter_upwards [h.poles η q, h.off, full.tendsto.eventually_const_le (sub_lt_self _ q)] with j m o r
    obtain ⟨c, mc, f⟩ := flat (Y := Y j) (u := u j) ⟨by simpa using m, r⟩
    obtain ⟨g, fix, off⟩ := (Y j).exists_perm_off count (fun _ : Unit => ⟨_, m⟩) (fun _ => o) fun _ : Unit => ⟨_, mc⟩
    refine ⟨g • c, fun δ le => ⟨narrow_mono (e := ε - η) (by simpa using (Y j).perm_mem g mc) (by linarith), off (), ε, le, ?_⟩⟩
    rw [← fix (), ← smul_mul']; exact ⟨f.integral.perm g, by simpa only [Frames.List.depth_perm] using f.long⟩
  exact ⟨c, ⟨fun ε p => (k ε p).mono fun _ => And.left, (k 1 one_pos).mono fun _ => (·.2.1)⟩, .of_fills (one_pos.trans_le <| one ·)
    (tight_form (a := u * c) ((k 1 one_pos).mono fun _ ⟨_, _, _, _, f⟩ => f.deep)) fun δ p => ⟨1, (k δ p).mono fun _ ⟨_, _, _, le, f⟩ => (f.mostly one_pos).mono (by simp [one]) (by simpa)⟩⟩

theorem exists_denominator' {x : ι → Germs l Y} {D : ι → _} (h : ∀ i, (x i).Has (D i)) (s : Finset ι) :
    ∃ u, Poles l 0 u ∧ (form l u).Full ∧ ∀ i ∈ s, ∃ a, Poles l (fun _ => D i) a ∧ x i * form l u = form l a := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, .of_mem (.of_forall fun j => (Y j).const_mem 1), by simpa using full_one, by simp⟩
  | cons i s _ k =>
    obtain ⟨u, m, full, k⟩ := k
    obtain ⟨c, a, mc, fc, ma, e⟩ := Germs.IsForm.times (E := 0) (h i) m.isForm (add_zero _)
    exact ⟨u * c, by simpa using m.mul mc, by simpa using full.mul fc, (Finset.forall_mem_cons ..).2 ⟨⟨a, ma, by rwa [map_mul, ← mul_assoc]⟩, fun i m =>
      let ⟨a, m, e⟩ := k i m; ⟨a * c, by simpa using m.mul mc, by simp only [map_mul, ← mul_assoc, e]⟩⟩⟩

theorem perm_denominator {g : ℕ × I → Equiv.Perm Site} (e : germ l f * form l u = form l a) (k : ∀ᶠ j in l, ∀ y, perm (g j) (f j y).graph = (f j y).graph) :
    germ l f * form l (fun j => g j • u j) = form l fun j => g j • a j := by
  have eq (u a : BoundedOperatorFamily Y) : germ l f * form l u = form l a ↔ Tendsto (fun j => (Y j).gauss.mean fun y => exc (Cover.ratio (u j y) (a j y)) (f j y).graph) l (𝓝 0) := by
    simp only [← rk_range_sub_eq_excess_ratio_graph, form, RingHom.comp_apply, ← map_mul, germ_eq]; rfl
  refine (eq ..).2 (((eq ..).1 e).congr' (k.mono fun j k => congrArg _ (funext fun y => ?_)))
  rw [← (perm (g j)).excess_hom_eq, k y, Pi.smul_apply, Pi.smul_apply, Cover.ratio_smul]

theorem exists_firm_common_denominator {x : ι → Germs l Y} {D : ι → _} (h : ∀ i, (x i).Has (D i)) (o : ∀ i, (x i).Avoids U ∨ U = ∅) (count : U.Countable) (one : ∀ i, 1 ≤ M i) :
    ∃ u : BoundedOperatorFamily Y, Fresh l U 0 u ∧ (form l u).IsTightUnit M ∧ ∀ i, ∃ a, Fresh l U (D i) a ∧ x i * form l u = form l a := by
  suffices ∃ u : BoundedOperatorFamily Y, Fresh l U 0 u ∧ (form l u).Full ∧ ∀ i, ∃ a, Fresh l U (D i) a ∧ x i * form l u = form l a by
    obtain ⟨u, m, full, h⟩ := this
    obtain ⟨c, k, firm⟩ := m.exists_firm_mul full count one
    exact ⟨_, m.mul k, firm, fun i => let ⟨a, m, e⟩ := h i; ⟨_, m.mul k, by simp only [map_mul, ← mul_assoc, e]⟩⟩
  have := Fintype.ofFinite ι
  obtain ⟨u, mu, full, k⟩ := exists_denominator' h .univ
  choose a ma e using fun i => k i (by simp)
  obtain rfl | ne := eq_or_ne U ∅
  · have k (a : BoundedOperatorFamily Y) : ∀ᶠ j in l, Off ∅ (a j) := .of_forall fun _ _ => by rw [Set.compl_empty]; exact on_univ _
    exact ⟨u, ⟨mu, k _⟩, full, fun i => ⟨_, ⟨ma i, k _⟩, e i⟩⟩
  choose f eq o using fun i => (o i).resolve_right ne
  have : ∀ᶠ j in l, ∃ g : Equiv.Perm Site, (∀ i y, perm g (f i j y).graph = (f i j y).graph) ∧ Off U (g • u j) ∧ ∀ i, Off U (g • a i j) := by
    filter_upwards [mu.ring, eventually_all.2 (ma · |>.ring), eventually_all.2 o] with j p q o
    choose W c d o using o
    obtain ⟨g, fix, off⟩ := (Y j).exists_fixing (a := Option.elim' (u j) (a · j)) (Option.rec p q) (Set.countable_iUnion c) count (Set.disjoint_iUnion_left.2 d)
    exact ⟨g, fun i y => GaussianFoundations.On.fixed (o i y) fun s m => fix s (Set.mem_iUnion_of_mem i m), off none, (off <| some ·)⟩
  obtain ⟨g, k⟩ := Filter.skolem.1 this
  have poles {D a} (h : Poles l D a) : Poles l D fun j => g j • (a : BoundedOperatorFamily Y) j := fun ε p => (h ε p).mono fun j => (Y j).perm_mem _
  exact ⟨_, ⟨poles mu, k.mono fun _ => (·.2.1)⟩, full_of_rank fun ε p => (full.tendsto.eventually_const_le (sub_lt_self _ p)).mono fun j h => by rwa [Frames.List.rank_perm],
    fun i => ⟨_, ⟨poles (ma i), k.mono fun _ => (·.2.2 i)⟩, eq i ▸ perm_denominator ((eq i).symm ▸ e i) (k.mono fun _ => (·.1 i))⟩⟩

end SteinbergForms.Canonical.Map
