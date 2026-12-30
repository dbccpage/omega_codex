import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.Gluing

namespace SteinbergForms.Canonical.Folding.Cores

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open Tame (wt)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
open Generate (corner)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {σ : Scales} {𝒦 : Kernels X σ} {S U V : Set Site}
  {u v w : Fin 2 → ℝ} {e r δ : ℝ} {T : Tower 𝒦} {f : T.Seq} {x z : Germ Y (outer X)} {O O' : Set X.G}

set_option linter.unusedSectionVars false

structure Twist (T : Tower 𝒦) (O : Set X.G) (w : Fin 2 → ℝ) where
  U : Set Site
  (k h : (Germ Y (outer X))ˣ)
  (F c : T.Seq)
  countable : U.Countable
  on : (∀ j y, ((F j).1 y).On U) ∧ ∀ j y, ((c j).1 y).On U
  good : Good w F ∧ Good 0 c
  first : k.1 * T.val F = T.val c
  second : h.1 * T.θ F = T.θ c
  mem : k ∈ Submonoid.units (integers Y (outer X))
  iso : Iso (T.val c)
  cut : ∃ b : Basis Y (outer X) w, (∀ᶠ i in outer X, Expr X O (b.A i)) ∧ b.read b.P = k.1 ∧
    ∀ f, Sized w f → ∃ s : ∀ j, b.ι j → Bop K, (b.read fun j i _ => s j i) = h.1 * T.θ f
  spans {α : Type} [Fintype α] (g : α → standardPoleForms Y T.S) : (∀ a, (g a).1 ∈ Y.forms (std n w)) → ∀ e > 0, ∃ (m : ℕ) (c : T.Seq) (x : α → Fin m → T.Seq) (τ : Fin m → _),
    Sized (fun _ => e) c ∧ 1 - e ≤ rank (T.val c) ∧ (∀ a l, Sized (fun _ => e) (x a l)) ∧ (∀ a, k.1 * (T.val fun _ => g a) * T.val c = ∑ l, τ l * T.val (x a l)) ∧
      ∀ l, ∃ d F : T.Seq, Near 0 d ∧ IsUnit (T.θ d) ∧ Near w F ∧ τ l * T.θ d = h.1 * T.θ F

theorem exists_glued {ι : ℕ → ℝ × Cell X.G → Type} [∀ j i, Fintype (ι j i)] {A B : ℕ → ℝ × Cell X.G → Y.Pt → K.Sub Unit} {P : ∀ j i, ι j i → Y.Pt → Bop K}
    {ρ : ∀ j i, ι j i → Y.Pt → K.Map Unit Unit} {k : ℕ → Germ Y (inner X)} (kills : ∀ j, ∀ᶠ i in inner X, ∀ l y, B j i y ≤ (ρ j i l y).ker)
    (eq : ∀ j, (Cores.mk (inner X) fun i y => ∑ l, ρ j i l y * Bop.val (P j i l y)) = k j) (unit : IsUnit (glue X k))
    (firm : ∀ η > 0, ∀ᶠ j in 𝒰, ∀ᶠ i in inner X, IsApproximateBasis (A j i) (B j i) (P j i) w η)
    (corank : ∀ j, ∀ᶠ i in inner X, Expr X O (A j i) ∧ ∀ y, Nat.card (ι j i) * exc ⊤ (B j i y) ≤ 1 + err j) :
    ∃ b : Basis Y (outer X) w, (∀ᶠ i in outer X, Expr X O (b.A i)) ∧ b.read b.P = glue X k ∧ ∀ x : ℕ → Germ Y (inner X),
      (∀ᶠ j in 𝒰, ∃ s : ∀ i, ι j i → Bop K, (Cores.mk (inner X) fun i y => ∑ l, ρ j i l y * Bop.val (s i l)) = x j) →
        ∃ s : ∀ j, b.ι j → Bop K, (b.read fun j i _ => s j i) = glue X x := by
  have same (j) : ∀ᶠ i in inner X, ∀ y, B j i y ⊓ univ.inf (fun l => (ρ j i l y).ker) = B j i y := (kills j).mono fun i h y => inf_of_le_left (Finset.le_inf fun l _ => h l y)
  obtain rfl := funext eq
  rw [glue_mk] at unit ⊢
  refine ⟨⟨fun i => ι i.1 i.2, fun i => A i.1 i.2, fun i y => B i.1 i.2 y ⊓ univ.inf fun l => (ρ i.1 i.2 l y).ker, fun i => P i.1 i.2, fun i => ρ i.1 i.2,
    fun i l y => inf_le_of_right_le (Finset.inf_le (f := fun l => (ρ i.1 i.2 l y).ker) (mem_univ l)), fun η p => outer_of ?_, fun η p => outer_of ?_, unit⟩,
    outer_of (.of_forall fun j => (corank j).mono fun _ => And.left), rfl, fun x h => ?_⟩
  · exact (firm η p).mono fun j h => (h.and (same j)).mono fun i h => by simpa only [h.2] using h.1
  · exact (err_le p).mono fun j l => ((corank j).and (same j)).mono fun i h y => by simp only [h.2]; linarith [h.1.2 y]
  obtain ⟨s, h⟩ := Filter.skolem.1 h
  rw [← glue_congr h, glue_mk]
  exact ⟨fun i => s i.1 i.2, rfl⟩

section

variable {w : Width} {v d D : ℕ → ℝ} (M : ∀ j, Model X σ T.S O w (v j) (err j) (d j) (D j))

set_option maxHeartbeats 300000 in
theorem exists_cut (pw : w.Pos) (l : ∀ j, v j ≤ err j) (o : O ∈ 𝓝 1) (unit : IsUnit (glue X fun j => (M j).read (plain X) (M j).P)) :
    ∃ b : Basis Y (outer X) (weight σ w), (∀ᶠ i in outer X, Expr X O (b.A i)) ∧ (b.read b.P = glue X fun j => (M j).read (plain X) (M j).P) ∧
      ∀ f, Sized (weight σ w) f → ∃ s : ∀ j, b.ι j → Bop K, (b.read fun j i _ => s j i) = (glue X fun j => (M j).read (T.A j).θ (M j).P) * T.θ f := by
  choose τ hτ using fun j i => exists_col ((T.A j).integral i)
  have eq (j) := (M j).row_basis (T.A j) (hτ j)
  refine (exists_glued (ι := fun j i => Fin (M j).N × Fin ((T.A j).N i)) (O := O) (w := weight σ w) (A := fun j i y => (M j).line.kernel y ⊔ (T.p j).Z i.2 y)
    (B := fun j i y => (M j).B y ⊔ (T.p j).Z i.2 y) (P := fun j i l y => (M j).P l.1 y * τ j i l.2) (ρ := fun j => (M j).row (T.A j))
    (fun j => (M j).kills_row (T.A j)) eq unit (fun η p => ?_) fun j => ?_).imp fun b h => ⟨h.1, h.2.1, fun f m => ?_⟩
  · filter_upwards [tendsto_err.eventually (eventually_cut X 𝒦 pw p)] with j cut
    have full := (M j).full
    rw [← eq] at full
    filter_upwards [(M j).kills_row (T.A j), inner_thin (X.thin_fits (T.p j).mem),
      (tendsto_rank _ _).eventually_const_le (lt_of_lt_of_le (show 1 - 8 * err j < 1 - 2 * err j by linarith [err_pos j]) full)] with i kills fits big
    exact cut (T.A j) (M j) T.countable (l j) (hτ j i) fits (big.trans (Weight.mono _ fun y => rk_sum_le (kills · y) (fun l y => (M j).P l.1 y * τ j i l.2) y))
  · filter_upwards [inner_thin ((X.thin_fits (T.p j).mem).and (Cell.thin_support o))] with i h
    exact ⟨expr_pad (M j).line (M j).supp (T.p j) h.1 h.2, (M j).corank (T.A j) h.1⟩
  rw [T.θ_def, glue_mul]
  exact h.2.2 _ (Eventually.mono m fun j m => (M j).exists_section (T.A j) (l j) m (f j).2.1)

theorem exists_fraction {τ : ∀ j, Fin (M j).N → Bop K} (o : ∀ᶠ j in 𝒰, ∀ i, (τ j i).On T.Sᶜ) : ∃ d F : T.Seq, Near 0 d ∧ IsUnit (T.θ d) ∧ Near (weight σ w) F ∧
    (glue X fun j => (M j).read (plain X) fun i _ => τ j i) * T.θ d = (glue X fun j => (M j).read (T.A j).θ (M j).P) * T.θ F := by
  have : Unbounded (𝒰 : Filter ℕ) := .of_le_atTop Nat.hyperfilter_le_atTop
  obtain ⟨c, k⟩ := Map.exists_slow (l := 𝒰) (A := fun _ => standardPoleForms Y T.S × standardPoleForms Y T.S) (p := fun e j c => (∃ η ≤ e, Map.Flat Y 1 η c.1.1) ∧
      c.2.1 ∈ Y.forms (std n (weight σ w + fun _ => e)) ∧ (M j).read (plain X) (fun i _ => τ j i) * (T.A j).θ c.1 = (M j).read (T.A j).θ (M j).P * (T.A j).θ c.2) fun e p => by
    filter_upwards [o, tendsto_err.eventually (eventually_fraction X 𝒦 w p)] with j o k
    obtain ⟨c, F, flat, m, eq⟩ := k (T.A j) (M j) (τ j) T.countable o
    exact ⟨(c, F), fun _ l => ⟨⟨e, l, flat⟩, forms_mono (u := weight σ w + fun _ => e) (by simpa only [smul_std, map_add] using! m) (add_le_add le_rfl fun _ => l), eq⟩⟩
  have good : Good 0 (T := T) (c · |>.1) := fun e p => (k e p).mono fun j ⟨⟨η, l, h⟩, _⟩ =>
    Generate.widen h.1 (smul_std (n := n) η ▸ Generate.std_mono fun _ => by simpa) (by simp [smul_std])
  exact ⟨_, (c · |>.2), good.near, isUnit_θ good fun e p => long_of ((k e p).mono fun _ h => ⟨1, by simp, h.1⟩), fun e p => (k e p).mono fun _ h => h.2.1,
    by rw [T.θ_def, T.θ_def, glue_mul, glue_mul]; exact glue_congr ((k 1 one_pos).mono fun _ h => h.2.2)⟩

end

variable (T) in
set_option maxHeartbeats 600000 in
theorem Flats.exists_twist (H : Flats X σ) (pw : ∀ k, 0 < w k) (o : O ∈ 𝓝 1) (c : S.Countable) : ∃ L : Twist T O w, Disjoint S L.U := by
  obtain ⟨w, rfl⟩ := (weight σ).surjective w
  replace pw : w.Pos := σ.swap.surjective.forall.2 fun i => pos_of_mul_pos_right (pw i) (σ.pos i).le
  have this (j : ℕ) : ∃ (v d D : _) (M : Model X σ T.S O w v (err j) d D), v ≤ err j ∧ d ≤ 2 * err j ∧ Disjoint S M.U := by
    obtain ⟨ε, k, m⟩ := ((eventually_model X σ 𝒦.packs pw (err_pos j)).and (Ioc_mem_nhdsGT (err_pos j))).exists
    obtain ⟨U, N, D, B, κ, far, h⟩ := H.flat w pw ε m.1 O o _ (T.countable.union c)
    obtain ⟨M⟩ := k h le_rfl (T.countable.union c) ((T.A 0).le.trans Set.subset_union_left) far
    exact ⟨_, _, _, { M with root := (T.A 0).le, far := M.far.mono_left le_sup_left }, m.2, by linarith [m.2], M.far.mono_left le_sup_right⟩
  choose v d D M lv ld far using this
  let F : T.Seq := fun j => ⟨_, (M j).F_mem⟩
  let c : T.Seq := fun j => ⟨_, (M j).c_mem⟩
  have iso : Iso (T.val c) := iso_of (M · |>.flat)
  have good : Good 0 c := good_of fun j => by simpa using (M j).flat.1
  have first : (glue X fun j => (M j).read (plain X) (M j).P) * T.val F = T.val c := by rw [T.val_def, T.val_def, glue_mul]; exact glue_eq (.of_forall (M · |>.first))
  have second : (glue X fun j => (M j).read (T.A j).θ (M j).P) * T.θ F = T.θ c := by rw [T.θ_def, T.θ_def, glue_mul]; exact glue_eq (.of_forall fun j => (M j).second (T.A j))
  have left {x z t : Germ Y (outer X)} (e : x * z = t) (u : IsUnit t) : IsUnit x := isUnit_iff.2 ((isUnit_iff.1 u).trans (e ▸ (rank_mul x z).1))
  have cut := exists_cut M pw lv o (left first iso.isUnit)
  obtain ⟨k, ek⟩ := left first iso.isUnit
  obtain ⟨h, eh⟩ := left second (isUnit_θ good fun _ => iso.long)
  rw [← ek] at first cut; rw [← eh] at second cut
  have sub := Set.subset_iUnion (M · |>.U)
  refine ⟨⟨⋃ j, (M j).U, k, h, F, c, Set.countable_iUnion (M · |>.solid.countable), ⟨fun j y => ((M j).on y).1.mono (sub j), fun j y => ((M j).on y).2.mono (sub j)⟩,
    ⟨good_of (M · |>.integral), good⟩, first, second, ⟨fun e p => ?_, ?_⟩, iso, cut, @fun α _ g mg e p => ?_⟩, Set.disjoint_iUnion_right.2 far⟩
  · exact (congrArg _ ek).trans_le (le_of_tendsto_of_tendsto (tendsto_germTail_glue e _) tendsto_err
      ((err_le (half_pos p)).mono fun j l => (germTail_anti _ (by linarith [ld j])).trans (M j).tail))
  · obtain ⟨u, m, eq⟩ := iso
    refine (congrArg (· ∈ integers Y _) (Units.inv_eq_of_mul_eq_one_right (a := T.val F * u⁻¹.1) (by rw [← mul_assoc, first, ← eq, u.mul_inv]))).mpr (mul_mem ?_ m.2)
    exact T.val_eq F ▸ mem_integers (germTail_nonpos_of_act_ball_le (.of_forall fun i => by simpa using! Map.deep_of_integral (M i.1).integral (by simp [smul_std, div_eq])))
  obtain ⟨m, gen⟩ := eventually_sum X σ α pw p
  obtain ⟨c, k⟩ := ((tendsto_err.eventually gen).mono fun j h => h (M j) g T.countable mg).choice
  obtain ⟨x, k⟩ := k.choice
  obtain ⟨τ, k⟩ := Filter.skolem.1 k
  refine ⟨m, c, fun a l j => x j a l, fun l => glue X fun j => (M j).read (plain X) fun i _ => τ j l i, k.mono fun _ h => smul_std (n := n) e ▸ h.1.1,
    ge_of_tendsto (rank_glue fun j => plain X (c j)) (k.mono fun _ h => h.1.2.trans (rank_still _).ge), fun a l => k.mono fun _ h => smul_std (n := n) e ▸ h.2.1 a l, fun a => ?_,
    fun l => eh ▸ exists_fraction M (k.mono fun _ h => h.2.2.1 l)⟩
  simp only [ek, Tower.val, RingHom.comp_apply, ← map_mul (glue X), ← map_sum (glue X)]
  exact glue_congr (k.mono fun j h => by rw [Finset.sum_apply]; exact h.2.2.2 a)

theorem commute_of_mul {R : Type} [Monoid R] {x k F c : R} (e : k * F = c) (u : IsUnit F) (a : Commute x F) (b : Commute x c) : Commute x k :=
  u.mul_right_cancel (by rw [mul_assoc, e, mul_assoc, a.eq, ← mul_assoc, e, b.eq])

namespace Twist

variable (L : Twist T O w)

theorem iso_F : Iso (T.val L.F) := by simpa [← L.first] using Iso.mul ⟨_, inv_mem L.mem, rfl⟩ L.iso

theorem unit_c : IsUnit (T.θ L.c) := isUnit_θ L.good.2 fun _ => L.iso.long

theorem commute (h : T.Free L.U x) : Commute x L.k.1 ∧ Commute x L.h.1 := ⟨commute_of_mul L.first L.iso_F.isUnit (h _ L.on.1).2 (h _ L.on.2).2,
  commute_of_mul L.second (isUnit_θ L.good.1 fun _ => L.iso_F.long) (h _ L.on.1).1 (h _ L.on.2).1⟩

theorem free (d : Disjoint V L.U) : T.Free V L.k.1 ∧ T.Free V L.h.1 :=
  have off {f : T.Seq} (o : ∀ j y, ((f j).1 y).On V) (j) : Off L.U (f j).1 := fun y => (o j y).mono d.subset_compl_right
  ⟨fun _ o => ⟨(L.commute (free_θ (off o))).1.symm, (L.commute (free_val (off o))).1.symm⟩, fun _ o => ⟨(L.commute (free_θ (off o))).2.symm, (L.commute (free_val (off o))).2.symm⟩⟩

noncomputable def J : (Germ Y (outer X))ˣ := L.k⁻¹ * L.h

theorem comm (h : T.Free L.U x) : Commute x L.J.1 := (L.commute h).1.units_inv_right.mul_right (L.commute h).2

theorem comm_J (M : Twist T O' v) (d : Disjoint M.U L.U) : Commute L.J M.J := .units_of_val ((M.comm (L.free d).1).units_inv_left.mul_left (M.comm (L.free d).2))

theorem sized (h : Sized w f) : Frac (std n w) (L.J.1 * T.θ f) :=
  let ⟨b, _, e, k⟩ := L.cut
  let ⟨s, k⟩ := k f h
  b.isForm s (by simp [e, k, J, ← mul_assoc])

end Twist

variable (H : Flats X σ)
include H

variable (T) in
theorem Flats.has_of {D} (h : ∀ δ > 0, ∃ e ∈ Set.Ioc 0 δ, ∃ U : Set Site, U.Countable ∧ ∀ L : Twist T .univ fun _ => e, Disjoint U L.U →
    Frac (D + std n fun _ => e) (x * L.J.1)) : Frac D x := .closed fun δ p => by
  obtain ⟨e, m, U, c, k⟩ := h δ p
  obtain ⟨L, far⟩ := H.exists_twist T (fun _ => m.1) univ_mem c
  exact ⟨_, fun _ => by simpa using m.2, L.J, full_iff.2 L.J.isUnit,
    by simpa using L.sized (f := 1) (.of_forall fun _ => Y.one_mem (Filling.Divisor.std_nonneg fun _ => m.1.le)), k L far⟩

theorem Flats.narrow (h : Near 0 f) : Frac 0 (T.θ f) := H.has_of T fun δ p =>
  let ⟨U, c, _, o⟩ := exists_support fun _ : Unit => f
  ⟨δ, ⟨p, le_rfl⟩, U, c, fun L d => by
    rw [(L.comm (free_θ fun j y => (o () j y).mono d.subset_compl_right)).eq, zero_add]; exact L.sized (by simpa using h δ p)⟩

theorem Flats.has (L : Twist T O w) (pw : ∀ k, 0 < w k) (h : Near w f) : Frac (std n w) (L.J.1 * T.θ f) := H.has_of T fun δ p => by
  obtain ⟨e, q, l, small⟩ := ((eventually_le_nhds p).and (eventually_all.2 fun k => ((continuous_const_mul (n : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const (pw k))).exists_gt
  obtain ⟨m, hm, split⟩ := T.exists_corners (u := fun _ => e) (v := w) (fun _ => q.le) Set.countable_empty fun k => by linarith [small k]
  obtain ⟨g, hg, eq⟩ := split f (h e q)
  obtain ⟨U, c, -, o⟩ := exists_support m
  refine ⟨e, ⟨q, l⟩, U, c, fun M d => ?_⟩
  rw [eq, Finset.mul_sum, Finset.sum_mul]
  refine .sum fun I => ?_
  rw [← mul_assoc, mul_assoc, (M.comm (free_θ fun j y => (o I j y).mono d.subset_compl_right)).eq]
  exact (L.sized (hg I)).mul (M.sized (hm I).1)

theorem Flats.expand (L : Twist T O w) {α : Type} [Fintype α] (g : α → standardPoleForms Y T.S) (mg : ∀ a, (g a).1 ∈ Y.forms (std n w)) (p : 0 < e) :
    ∃ (m : ℕ) (c : _) (F : Fin m → T.Seq) (x : α → Fin m → _) (U : Set Site), U.Countable ∧ Frac (std n fun _ => e) c ∧ 1 - e ≤ rank c ∧ (∀ l, Near w (F l)) ∧
      (∀ a l, Frac (std n fun _ => e) (x a l) ∧ ∀ f : T.Seq, (∀ j, Off U (f j).1) → Commute (x a l) (T.θ f)) ∧
        ∀ a, (T.val fun _ => g a) * c = L.J.1 * ∑ l, T.θ (F l) * x a l := by
  obtain ⟨m, c, x, τ, hc, rank, hx, eq, k⟩ := L.spans g mg e p
  choose d F hd unit hF frac using k
  obtain ⟨U, cU, -, o⟩ := exists_support (Sum.elim d x.uncurry)
  refine ⟨m, T.val c, F, fun a l => (unit l).unit⁻¹.1 * T.val (x a l), U, cU, hc.has, rank, hF, fun a l => ⟨Frac.mul (isForm_inv (H.narrow (hd l))) (hx a l).has, fun f off =>
    (Commute.units_inv_left (u := (unit l).unit) (free_θ off _ (o (.inl l))).1.symm).mul_left (commute_val off (o (.inr (a, l))))⟩, fun a => (Units.mul_right_inj L.k).1 ?_⟩
  simp only [← mul_assoc, eq, Twist.J, Units.val_mul, Units.mul_inv, one_mul, Finset.mul_sum, ← frac]
  simp [mul_assoc]

theorem Flats.ratio (L : Twist T O w) (M : Twist T O' w) (pw : ∀ k, 0 < w k) : Frac 0 (L.J * M.J⁻¹).1 := isForm_of_corners (w := w) (pw · |>.le) fun I => by
  obtain ⟨a, b, inv, o, -⟩ := Y.exists_unit (D := std n w - corner I w) (by simp) T.countable
  have ma : a ∈ Y.forms (std n w) := Y.forms_mono (sub_le_self _ (Generate.corner_nonneg (pw · |>.le))) inv.1.1
  let g : standardPoleForms Y T.S := ⟨a, mem_standardForms_of_off ma o⟩
  have one : (T.val fun _ => g) * val (outer X) (fun _ => b) = 1 := by rw [T.val_eq, ← map_mul]; exact Map.form_congr (u := 1) (.of_forall fun _ => inv.mul)
  rw [← mul_one (L.J * _).1, ← one, ← mul_assoc]
  refine Frac.mul (D := std n w) (isForm_of_near fun e p => ?_) (Map.Poles.of_mem (.of_forall fun _ => inv.2.1)).isForm
  obtain ⟨m, c, F, x, _, -, hc, rank, hF, hx, eq⟩ := H.expand M (fun _ : Unit => g) (fun _ => ma) p
  rw [smul_std]
  refine ⟨c, rank, hc, ?_⟩
  rw [mul_assoc, eq (), Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, Finset.mul_sum]
  exact .sum fun l => mul_assoc L.J.1 .. ▸ (H.has L pw (hF l)).mul (hx () l).1

variable (T) in
set_option maxHeartbeats 400000 in
theorem Flats.bezout {B : ℝ} (pw : ∀ k, 0 < w k) (big : ∀ k, n * w k ≤ B) (p : 0 < δ) : ∃ (m : (Fin 2 → Fin n) → T.Seq) (z : _ → _ → _) (x : _), (∀ c, Sized w (m c)) ∧
    (∀ I c, Frac (B • walls I + std n (δ • 1 - w)) (z I c)) ∧ 1 - δ ≤ rank x ∧ ∀ I, ∑ c, z I c * T.θ (m c) = x := by
  have le (k) : w k ≤ B := (le_mul_of_one_le_left (pw k).le (mod_cast NeZero.one_le)).trans (big k)
  have pB := (pw 0).trans_le (le 0)
  choose a b inv o _ using fun I => Y.exists_unit (D := std n (fun _ => B) - corner I fun _ => B) (by simp) T.countable
  have ma (I) : a I ∈ Y.forms (std n fun _ => B) := Y.forms_mono (sub_le_self _ (Generate.corner_nonneg fun _ => pB.le)) (inv I).1.1
  let g (I) : standardPoleForms Y T.S := ⟨a I, mem_standardForms_of_off (ma I) (o I)⟩
  have one (I) : val (outer X) (fun _ => b I) * (T.val fun _ => g I) = 1 := by rw [T.val_eq, ← map_mul]; exact Map.form_congr (u := 1) (.of_forall fun _ => (inv I).symm.mul)
  obtain ⟨V, cV, -, oV⟩ := exists_support (T := T) fun I _ => g I
  obtain ⟨L, dL⟩ := H.exists_twist T (fun _ => pB) univ_mem cV
  obtain ⟨M, dM⟩ := H.exists_twist T (w := (fun _ => B) + (fun _ => δ / 2) - w) (fun k => by simp; linarith [le k]) univ_mem cV
  obtain ⟨N, c, F, x, U, cU, -, rank, hF, hx, eq⟩ := H.expand L g ma (half_pos p)
  obtain ⟨m, hm, split⟩ := T.exists_corners (v := (fun _ => B) + (fun _ => δ / 2) - w) (pw · |>.le) cU fun k => by simp; linarith [big k]
  choose G hG sum using fun l => split (F l) (by simpa using hF l _ (half_pos p))
  refine ⟨m, fun I k => val (outer X) (fun _ => b I) * ∑ l, M.J.1 * T.θ (G l k) * x I l, (M.J * L.J⁻¹).1 * c, (hm · |>.1), fun I k =>
    Frac.mul (Map.Poles.of_mem (.of_forall fun _ => (inv I).2.1)).isForm (.sum fun l => (M.sized (hG l k)).mul (hx I l).1 rfl) ?_,
    by rw [(rank_unit (Units.isUnit _) c).1]; linarith, fun I => ?_⟩
  · rw [show B • walls I = corner I fun _ => B by simp [walls, Generate.corner_apply]]
    simp only [map_sub, map_add, map_smul, ← smul_std]; module
  have comm : Commute (T.val fun _ => g I) (M.J * L.J⁻¹).1 := (M.comm (free_val fun j y => (oV I j y).mono dM.subset_compl_right)).mul_right
    (L.comm (free_val fun j y => (oV I j y).mono dL.subset_compl_right)).units_inv_right
  rw [← one_mul (_ * c), ← one I, mul_assoc, comm.left_comm, eq, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  simp only [sum, Finset.mul_sum, Finset.sum_mul, mul_assoc, fun l k => ((hx I l).2 _ (hm k).2).eq]
  exact Finset.sum_comm

end SteinbergForms.Canonical.Folding.Cores
