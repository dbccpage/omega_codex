import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.InitialGerms
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.Nets

namespace SteinbergForms.Canonical.Folding.Cores
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K}
open Generate (corner)
open Map (Poles form isForm_of germ_eq)
variable {J : Type} {𝒱 : Ultrafilter J} {v w : Fin 2 → ℝ} {e t : ℝ} {x : Germ Y 𝒱} {a : Y.Pt → Bop K} {D E : Filling.Divisor n}

theorem corank_inter {α : Type} [Fintype α] (c : α → Bop K) : 1 - rk (inter fun i => (Bop.val (c i)).ker) ≤ ∑ i, (c i).rank := by
  grw [← show (univ.inf fun i => (Bop.val (c i)).ker) ≤ _ from le_inter_iff.2 fun i => Finset.inf_le (mem_univ i)]
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    have x := Atom.rk_preimage_eq (Bop.val (c a)) ⊥
    have y := rk_le_card ((Bop.val (c a)).ker ⊔ s.inf fun i => (Bop.val (c i)).ker)
    rw [Finset.inf_cons, Finset.sum_cons, Bop.rank]; simp at x y; linarith [rk_sup_add_rk_inf (Bop.val (c a)).ker (s.inf fun i => (Bop.val (c i)).ker)]

variable (Y) in
def Has (D : Filling.Divisor n) (a : Y.Pt → Bop K) : Prop := ∃ b ∈ Y.forms D, b =ᶠ[Y.large] a

theorem Has.inf {k} (p : 0 ≤ t) (h : ∀ i, Has Y (D + .single (.coord k i) t) a) : Has Y D a := by
  have pos (i) : 0 ≤ (.single (.coord k i) t : Filling.Divisor n) := Finsupp.single_nonneg.2 p
  obtain ⟨b, m, e⟩ := h 0
  replace m := Y.forms_mono (le_add_of_nonneg_right (pos 1)) m
  obtain ⟨c, mc, -, eq⟩ := Y.gauss.exists_of_part (add_nonneg (pos 0) (pos 1)) Set.countable_empty m (fun y => (Y.exists_on m).elim fun _ o => (o.2 y).mono (by simp)) fun g o G => by
    have part (i) {F} (m : b ∈ Y.forms F) {E} (q : 0 ≤ E) (sum : D + .single (.coord k i) t + E = F) : (Y.act G (F + G) (g • b)).range ≤ Y.part _ E := by
      obtain ⟨c, mc, eq⟩ := h i
      obtain ⟨σ, fix, off⟩ := Y.exists_perm_off (α := Unit) (β := Unit) Y.countable (fun _ => ⟨_, Y.perm_mem g m⟩) (fun _ => o) fun _ => ⟨_, Y.perm_mem g mc⟩
      have x : Y.Acts G (F + G - E) (σ • g • c) := .of_mem (Y.perm_mem σ (Y.perm_mem g mc)) (off ()) (by rw [← sum]; abel)
      have y : Y.Acts (F + G - E) _ 1 := .one (sub_le_self _ q)
      rw [Y.gauss.act_congr (.of_mem (Y.perm_mem g m) o) (y.mul x) (by rw [← fix ()]; exact (e.trans eq.symm).mono fun _ k => by simp [k]), y.act_mul x]
      exact (image_comp ..).trans_le (image_mono _ le_top)
    have := Y.graded.sup_inf (D := D + .single (.coord k 0) t + .single (.coord k 1) t + G) (k := k) (fun _ => p) (s := {0}) (i := 1) (by simp [Nat.AtLeastTwo.ne_one])
    simp only [Finset.sup_singleton] at this
    exact (le_inf (part 1 m (pos 0) (by abel)) (part 0 m (pos 1) rfl)).trans this.le
  exact ⟨c, by simpa [add_assoc] using mc, eq.trans e⟩

theorem has_of_corners (p : 0 ≤ w) (h : ∀ I, Has Y (corner I w + D) a) : Has Y D a :=
  .inf (k := 0) (p 0) fun i => .inf (k := 1) (p 1) fun j => by simpa [Generate.corner_apply, add_comm _ D, ← add_assoc] using h ![i, j]

theorem Basis.read_eq_zero (b : Basis Y 𝒱 w) {z} (h : ∀ᶠ j in 𝒱, ∀ i, Inside (b.B j) (z j i)) : b.read z = 0 := (mk_eq (g := 0) fun ε p => h.mono fun j h => by
  refine (Y.gauss.mean.mono (g := fun y => ∑ i, exc (rg (z j i y)) (b.B j y)) fun y => ?_).trans (by rw [Weight.map_sum]; exact (Finset.sum_nonpos fun i _ => h i).trans p.le)
  grw [Pi.zero_apply, Pi.zero_apply, sub_zero, Generate.range_sum_le, ← excess_bot₂, exc_sup_le_sum₂]
  exact Finset.sum_le_sum fun i _ => Map.range_mul (K := K) .. ▸ Generate.excess_image_le₂ _ _ (image_le_iff.2 (b.kills ..))).trans (map_zero _)

theorem Basis.read_mul (b : Basis Y 𝒱 w) (z : ∀ j, b.ι j → _) (d : J → _) : (b.read fun j i => z j i * d j) = b.read z * val 𝒱 d := by
  rw [read, read, val_eq, ← map_mul]; congr 1; ext j y : 2; simp only [Pi.mul_apply, map_mul, Finset.sum_mul, mul_assoc]

theorem Basis.read_sub (b : Basis Y 𝒱 w) (z s : ∀ j, b.ι j → _) : (b.read fun j i => z j i - s j i) = b.read z - b.read s := by
  rw [read, read, read, ← map_sub]; congr 1; ext j y : 2; simp only [Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

variable [Unbounded (𝒱 : Filter J)]

theorem isForm_inv {x : (Germ Y 𝒱)ˣ} (h : x.1.IsForm fun _ => 0) : x⁻¹.1.IsForm fun _ => 0 :=
  have ⟨u, a, p, f, q, e⟩ := h; ⟨a, u, q, e ▸ (full_iff.2 x.isUnit).mul f, p, by simp [← e]⟩

theorem exists_denominator {α : Type} {x : α → Germ Y 𝒱} {D : α → _} (h : ∀ i, (x i).IsForm fun _ => D i) (s : Finset α) :
    ∃ u, Poles (Y := fun _ => Y) 𝒱 0 u ∧ (val 𝒱 u).Full ∧ ∀ i ∈ s, ∃ a, Poles (Y := fun _ => Y) 𝒱 (fun _ => D i) a ∧ x i * val 𝒱 u = val 𝒱 a := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, .of_mem (.of_forall fun j => Y.one_mem le_rfl), by simpa using Map.full_one⟩
  | cons i s _ ih =>
    obtain ⟨u, mu, fu, k⟩ := ih
    obtain ⟨c, a, mc, fc, ma, e⟩ := (h i).mul (w := 0) (by simp) mu.isForm
    refine ⟨u * c, by simpa using mu.mul mc, by simpa using fu.mul fc, (Finset.forall_mem_cons ..).2 ⟨⟨a, by simpa using ma, by simp [← e, mul_assoc]⟩, fun i m => ?_⟩⟩
    obtain ⟨b, mb, e⟩ := k i m
    exact ⟨b * c, by simpa using mb.mul mc, by simp [← e, mul_assoc]⟩

theorem isForm_of_corners (p : 0 ≤ w) (h : ∀ I, x.IsForm fun _ => corner I w) : x.IsForm fun _ => 0 := by
  obtain ⟨u, mu, fu, k⟩ := exists_denominator h univ
  choose a ma eq using fun I => k I (mem_univ I)
  obtain ⟨f, rfl⟩ := mk_surjective x
  refine isForm_of fun ε pε => ?_
  have ample := (Filling.Divisor.ample_std (n := n)).smul (show 0 < ε / 3 by positivity)
  generalize eE : (ε / 3) • std n 1 = E at ample
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt pε (volume (∑ I, corner I w + E + E) / volume E * Fintype.card (Fin 2 → Fin n) + 1)
  filter_upwards [mu (ε / 3) (by positivity), eventually_all.2 (ma · (ε / 3) (by positivity)), fu.tendsto.eventually_const_le (sub_lt_self _ pδ),
    (germ_eq.1 ((map_mul ..).trans (eq 0))).eventually_le_const pε, eventually_all.2 fun I => (germ_eq.1 ((eq I).symm.trans (eq 0))).eventually_le_const pδ]
    with j mu ma (full : _ ≤ Y.gauss.rank (u j)) near (agree : ∀ I, Y.gauss.rank (a I j - a 0 j) ≤ δ)
  simp only [eE, Pi.zero_apply, zero_add] at mu ma
  have big (I) := Y.forms_mono (add_le_add (Finset.single_le_sum (f := (corner · w)) (fun I _ => Generate.corner_nonneg p) (mem_univ I)) le_rfl) (ma I)
  obtain ⟨g, off⟩ := Y.exists_off_family Y.countable fun I => ⟨_, sub_mem (big I) (big 0)⟩
  obtain ⟨c, mc, -, zero, rank⟩ := Y.gauss.exists_common_kernel Y.countable (fun I => ⟨Y.perm_mem g (sub_mem (big I) (big 0)), off I⟩) ample
  obtain ⟨c, rfl⟩ := MulAction.surjective g c
  replace mc : c ∈ Y.forms E := by simpa using Y.perm_mem g⁻¹ mc
  obtain ⟨b, mb, same⟩ := has_of_corners (D := E + E) (a := a 0 j * c) p fun I => ⟨_, Y.mul_mem' (ma I) mc, (zero I).mono fun y e =>
    MulAction.injective g (by simpa [sub_mul, smul_sub, sub_eq_zero] using e)⟩
  refine ⟨E + E, fun k => by simp [← eE]; linarith, _, Y.mul_mem mu mc, b, by simpa, ?_, le_trans (Y.gauss.mean.mono_ae (Y.gauss.ae_le (same.mono fun y e => ?_))) near⟩
  · have k := Y.gauss.mean.mono (f := fun y => 1 - rk (inter fun I => (Bop.val ((g • (a I j - a 0 j)) y)).ker)) (g := fun y => ∑ I, ((g • (a I j - a 0 j)) y).rank) fun y =>
      corank_inter _
    have l := Y.gauss.mean.mono fun y => Map.le_rk_mul (Bop.val (u j y)) (Bop.val (c y))
    rw [Weight.map_sub, Map.mean_const, Weight.map_sum] at k
    rw [Weight.map_add, Weight.map_add, Map.mean_const] at l
    replace k := mul_le_mul_of_nonneg_left (k.trans (Finset.sum_le_sum fun I _ => (Y.gauss.rank_perm g).trans_le (agree I)))
      (div_nonneg (∑ I, corner I w + E + E).volume_nonneg E.volume_nonneg)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Frames.List.rank_perm] at k rank
    change Y.gauss.rank _ + Y.gauss.rank c ≤ Y.gauss.rank (u j * c) + 1 at l; linarith
  refine le_of_eq_of_le ?_ (Map.rk_mul_le (f j y * Bop.val (u j y) - Bop.val (a 0 j y)) (Bop.val (c y))).1
  simp only [e, Pi.mul_apply, map_mul, sub_mul, mul_assoc]

theorem isForm_of_near {D} (h : ∀ δ > (0 : ℝ), ∃ y : Germ Y 𝒱, 1 - δ ≤ rank y ∧ (y.IsForm fun _ => δ • std n 1) ∧ (x * y).IsForm fun _ => D + δ • std n 1) :
    x.IsForm fun _ => D := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  refine isForm_of fun ε p => ?_
  obtain ⟨y, full, ⟨u, c, mu, fu, mc, e⟩, k⟩ := h (ε / 3) (by positivity)
  obtain ⟨v, a, mv, fv, ma, q⟩ := k.mul (w := 0) (by simp) mu.isForm
  rw [← (rank_unit (full_iff.1 (fu.mul fv)) y).2, ← mul_assoc, e, ← map_mul] at full
  rw [mul_assoc _ y, e, mul_assoc, ← map_mul] at q
  filter_upwards [mc.mul mv (ε / 3) (by positivity), ma (ε / 3) (by positivity), (tendsto_rank 𝒱 (Map.vals (c * v))).eventually_const_le (lt_of_lt_of_le (a := 1 - ε) (by linarith) full),
    (germ_eq.1 ((map_mul ..).trans q)).eventually_le_const p] with j x y r k
  exact ⟨_, fun k => by simp; linarith, _, x, a j, by simpa [add_assoc] using y, r, k⟩

theorem Basis.eventually (b : Basis Y 𝒱 w) {p : ℝ → Prop} (h : ∀ᶠ η in 𝓝 0, p η) : ∀ᶠ j in 𝒱, ∃ η, p η ∧ IsApproximateBasis (b.A j) (b.B j) (b.P j) w η :=
  have ⟨η, q, h⟩ := h.exists_gt; (b.firm η q).mono fun _ => (⟨η, h, ·⟩)

theorem Basis.isForm (b : Basis Y 𝒱 w) (c : ∀ j, b.ι j → Bop K) (h : b.read b.P * x = b.read fun j i _ => c j i) : x.IsForm fun _ => std n w := isForm_of_near fun δ p => by
  obtain ⟨d, k⟩ := ((b.eventually (eventually_divide Y w p)).mono fun j ⟨_, h, k⟩ => h k (c j)).choice
  obtain ⟨F, l⟩ := (k.mono fun _ => And.right).choice
  have e := b.read_eq_zero (l.mono fun _ => And.right)
  rw [read_sub, read_mul, read_mul, sub_eq_zero, ← h, mul_assoc] at e
  exact ⟨val 𝒱 d, ge_of_tendsto (tendsto_rank 𝒱 (Map.vals d)) (k.mono fun _ => (·.1.rank)), (Poles.of_mem (k.mono fun _ => (·.1.mem))).isForm,
    b.unit.mul_left_cancel e ▸ (Poles.of_mem (l.mono fun _ => And.left)).isForm⟩

end SteinbergForms.Canonical.Folding.Cores
