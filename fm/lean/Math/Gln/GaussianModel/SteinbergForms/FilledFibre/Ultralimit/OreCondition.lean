import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.ValuesDetermineAction
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.InvertingUnits
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (Deep)
open Divisor (Ample std)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Λ : Type}

namespace Limit

theorem lenIn_eq_max (s t : ℝ) (a : Bop K) : lenIn s t a = max (a.len t - a.len s) 0 := by
  obtain l | l := le_total s t
  · rw [Bop.len, len_eq_of_le_right _ (ball_le_ball l) (a.lattice_within_ball t)]; simp [Bop.len, lenIn]
  · rw [max_eq_right (sub_nonpos.2 (a.len_depth_mono l))]; exact len_of_le (inf_le_of_right_le (ball_le_ball l))

theorem abs_len_sub_le (s t : ℝ) (a : Bop K) : |a.len s - a.len t| ≤ |s - t| := by
  wlog l : t ≤ s
  · rw [abs_sub_comm, abs_sub_comm s]; exact this t s a (by linarith)
  rw [abs_of_nonneg (sub_nonneg.2 (a.len_depth_mono l)), abs_of_nonneg (sub_nonneg.2 l)]
  exact (a.len_sub_len_mem l).2.trans (mul_le_of_le_one_right (sub_nonneg.2 l) ((a.count_le_rank s).trans a.rank_le_one))

theorem abs_lenIn_sub_le (s t s' t' : ℝ) (a : Bop K) : |lenIn s t a - lenIn s' t' a| ≤ |t - t'| + |s - s'| := by
  grw [lenIn_eq_max, lenIn_eq_max, abs_max_sub_max_le_abs, sub_sub_sub_comm, abs_sub, abs_len_sub_le, abs_len_sub_le]

theorem lenIn_le_len {t t' : ℝ} (s) (l : t ≤ t') (a : Bop K) : lenIn s t a ≤ a.len t' := by
  rw [lenIn_eq_max]; exact max_le (by linarith [a.len_depth_mono l, a.len_nonneg s]) (a.len_nonneg _)

theorem exists_subseq {X : Type} [TopologicalSpace X] [FirstCountableTopology X] {𝒰 : Ultrafilter ℕ} {f : ℕ → X} {x} (h : Tendsto f 𝒰 (𝓝 x)) :
    ∃ φ : ℕ → ℕ, Tendsto (fun k => f (φ k)) atTop (𝓝 x) := by
  obtain ⟨u, m, t⟩ := mem_closure_iff_seq_limit.1 (mem_closure_of_tendsto h (.of_forall Set.mem_range_self))
  choose φ e using m
  exact ⟨φ, by simpa only [e]⟩

end Limit
open Limit

namespace Frames.List
variable {Y : Frames n K} (v : Y.List) {D : Divisor n} {a b p : Y.Pt → Bop K}

def Limits : Prop := ∀ {J A : Type} [Countable J] [Countable A] {D : J → Divisor n} {E : Divisor n} {ε : ℕ → ℝ} {q : ℕ → J → Y.Pt → Bop K}
    (u : A → Finset J) {c : A → J → Y.Pt → Bop K} {s t L : A → ℝ} {S : Set Site}, S.Countable → Tendsto ε atTop (𝓝 0) →
    (∀ k j, v.Integral (D j + ε k • E) (q k j)) → (∀ a j, ∃ F, Y.IsFraction F (c a j)) →
    (∀ a, Tendsto (fun k => v.length (s a) (t a) (∑ j ∈ u a, c a j * q k j)) atTop (𝓝 (L a))) →
    ∃ x : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (x j)) ∧ ((∀ k j, Off S (q k j)) → ∀ j, Off S (x j)) ∧
      ∀ a, v.length (s a) (t a) (∑ j ∈ u a, c a j * x j) = L a

def Units : Prop := ∀ {p}, v.Integral 0 p → v.length 0 1 p = 1 → Y.Unital p

theorem abs_length_sub_le (s t s' t' a) : |v.length s t a - v.length s' t' a| ≤ |t - t'| + |s - s'| :=
  v.mean.abs_sub_le_const fun _ => abs_lenIn_sub_le ..

theorem length_eq_of_lattice (h : ∀ᶠ y in Y.large, (a y).lattice = (b y).lattice) (s t) : v.length s t a = v.length s t b :=
  v.mean.congr_ae (f := fun y => lenIn s t (a y)) (g := fun y => lenIn s t (b y)) ((h.filter_mono v.ae_le).mono fun _ h => by simp [lenIn, h])

variable {v}

theorem Integral.of_lattice (h : v.Integral D a) (m : b ∈ Y.forms D) (e : ∀ᶠ y in Y.large, (a y).lattice = (b y).lattice) : v.Integral D b :=
  ⟨m, by filter_upwards [h.le, e] with y l e using Bop.norm_eq_of_lattice e ▸ l⟩

theorem _root_.SteinbergForms.Filling.Forms.Unital.integral (h : Y.Unital p) (v : Y.List) : v.Integral 0 p :=
  Integral.one.of_lattice h.mem (h.unit.mono fun _ h => by simp [h])

theorem _root_.SteinbergForms.Filling.Forms.Unital.length (h : Y.Unital p) (v : Y.List) : v.length 0 1 p = 1 := by
  rw [v.length_eq_of_lattice (b := 1) (by simpa using h.unit)]; simp [List.length, lenIn, len_ball_ball]

theorem Limits.ultra (h : v.Limits) {J A : Type} [Countable J] [Countable A] {D : J → Divisor n} {E : Divisor n} {ε : ℕ → ℝ}
    {q : ℕ → J → Y.Pt → Bop K} (𝒰 : Ultrafilter ℕ) (u : A → Finset J) {c : A → J → Y.Pt → Bop K} (e : Tendsto ε 𝒰 (𝓝 0))
    (i : ∀ k j, v.Integral (D j + ε k • E) (q k j)) (r : ∀ a j, ∃ F, Y.IsFraction F (c a j)) {S : Set Site} (s : S.Countable) :
    ∃ x : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (x j)) ∧ ((∀ k j, Off S (q k j)) → ∀ j, Off S (x j)) ∧
      ∀ a s t, Tendsto (fun k => v.length s t (∑ j ∈ u a, c a j * q k j)) 𝒰 (𝓝 (v.length s t (∑ j ∈ u a, c a j * x j))) := by
  have T (a s t) := tendsto_ultrafilterLimitMean 𝒰 (fun k => v.length s t (∑ j ∈ u a, c a j * q k j)) (v.mean.bdd_apply (FilledFibreForms.bdd_lenIn ..))
  obtain ⟨φ, m⟩ := exists_subseq (e.prodMk_nhds (tendsto_pi_nhds.2 fun a : A × ℚ × ℚ => T a.1 a.2.1 a.2.2))
  obtain ⟨x, k, o, l⟩ := h (fun a : A × ℚ × ℚ => u a.1) s m.fst_nhds (fun k => i (φ k)) (fun a => r a.1) (tendsto_pi_nhds.1 m.snd_nhds)
  refine ⟨x, k, fun h => o fun _ => h _, fun a s t => ?_⟩
  convert T a s t using 2
  refine eq_of_forall_dist_le fun δ p => ?_
  obtain ⟨⟨s', y⟩, t', z⟩ := And.intro (exists_rat_near s (by positivity : 0 < δ / 4)) (exists_rat_near t (by positivity : 0 < δ / 4))
  have w := le_of_tendsto' ((T a s t).sub (T a s' t')).abs fun _ => v.abs_length_sub_le ..
  grw [dist_triangle_right _ _ (v.length s' t' (∑ j ∈ u a, c a j * x j)), Real.dist_eq, v.abs_length_sub_le, l (a, s', t'), Real.dist_eq, w]
  linarith

end Frames.List

theorem Frames.Vertex.eq_of_lengths {Y : Frames n K} (v : Y.Vertex) {a b} (h : a - b ∈ Y.ring) (l : ∀ s t, v.length s t (a - b) = 0) :
    a =ᶠ[Y.large] b :=
  let ⟨_, h⟩ := h; (Frames.List.Vanishes.eq_zero fun _ => (v.vanishes_iff_length h).2 (l · _)).mono fun _ => sub_eq_zero.1

theorem Frames.Vertex.ore {Y : Frames n K} (v : Y.Vertex) (L : v.Limits) (U : v.Units)
    (o : ∀ {D p q}, Y.Unital p → q ∈ Y.forms D → ∃ u, Y.Unital u ∧ ∃ w ∈ Y.forms D, p * w =ᶠ[Y.large] q * u) : Y.Ore := by
  refine ⟨o, fun {p} h => ?_⟩
  have f (k : ℕ) : ∃ u, Y.Unital u ∧ ∀ j, ∃ w, Y.Unital w ∧ (j < k → p j * w =ᶠ[Y.large] u) := by
    induction k with
    | zero => exact ⟨1, .one, fun _ => ⟨1, .one, by simp⟩⟩
    | succ k i =>
      obtain ⟨u, x, i⟩ := i
      obtain ⟨u', x', w, m, e⟩ := o (h k) x.mem
      refine ⟨_, x.mul x', fun j => ?_⟩
      obtain rfl | z := eq_or_ne j k
      · refine ⟨w, ⟨m, ?_⟩, fun _ => e⟩
        filter_upwards [e, (x.mul x').unit, (h j).unit] with y e a b
        obtain ⟨c, l, -, r⟩ := Bop.exists_inverse_of_lattice b
        rw [← l, ← Bop.lattice_mul_unit a c, ← e, Pi.mul_apply, ← mul_assoc, r, one_mul]
      · obtain ⟨w, m, e⟩ := i j
        exact ⟨_, m.mul x', fun l => mul_assoc (p j) _ _ ▸ (e (by omega)).mul .rfl⟩
  choose u x w m e using f
  obtain ⟨z, i, -, t⟩ := Frames.List.Limits.ultra L (D := 0) (E := 0) (q := fun k (j : Option ℕ) => j.elim (u k) (w k)) (hyperfilter ℕ)
    (fun a : Option ℕ => {none, a}) (c := fun _ j => j.elim 1 (-p ·)) tendsto_const_nhds
    (fun k j => by cases j; exacts [by simpa using (x k).integral _, by simpa using (m k _).integral _])
    (fun _ j => ⟨0, Forms.isFraction (by cases j; exacts [Y.const_mem 1, neg_mem (h _).mem])⟩) Set.countable_empty
  refine ⟨_, U (i none) (by simpa [(x _).length, eq_comm] using t none 0 1), fun j => ⟨_, (i (some j)).mem, .symm ?_⟩⟩
  refine v.eq_of_lengths ⟨0, sub_mem (i none).mem (Y.mul_mem' (h j).mem (i (some j)).mem (by simp))⟩ fun a b => ?_
  refine tendsto_nhds_unique (by simpa [← sub_eq_add_neg] using t (some j) a b) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop j)] with k l
  exact (v.length_eq_zero (((e k j l).filter_mono v.ae_le).mono fun _ e => by rw [Pi.sub_apply, e]; simp) a).symm

namespace Source
variable (Y : Source n K Λ) {D E : Divisor n} {p q : Y.Pt → Bop K}

theorem lattice_value (h : Y.Unital p) (o : Off Y.sites p) (v) : (Y.value p v).lattice = ball 0 := by
  have d := Bop.deep_iff.1 (Y.deep_value ⟨_, h.mem⟩ o ((h.unit.filter_mono (Y.ae_le v)).mono fun _ h => Bop.deep_iff.2 h.le))
  have l := (Y.lenIn_value v 0 1 ⟨_, h.mem⟩ o).trans (h.length (Y.list v))
  have e := len_eq_of_le_left d (ball 1)
  rw [← FilledFibreForms.lenIn_eq d, l, len_ball_ball zero_le_one] at e
  exact d.antisymm (nakayama (t := 1) ((len_eq_zero (by within)).1 (by simpa using e)) one_pos)

theorem exists_inverse (h : Y.Unital p) (o : Off Y.sites p) :
    ∃ x : Λ → Bop K, (∀ v, (x v).lattice = ball 0) ∧ Y.value p * x = 1 ∧ x * Y.value p = 1 ∧ ∀ D, ∃ B, Y.Carries x D D B := by
  choose x l a b using fun v => Bop.exists_inverse_of_lattice (Y.lattice_value h o v)
  exact ⟨x, l, funext a, funext b, fun D => (Y.carries (by simpa using h.mem) o).exists_inverse (funext b)⟩

theorem exists_near_swap (H : (Y.list Y.gauss).Sections) (h : Y.Unital p) (k : (Y.list Y.gauss).Integral D q) (o : Off Y.sites p)
    (o' : Off Y.sites q) (a : Ample E) (t : ℝ) {δ : ℝ} (d : 0 < δ) : ∃ z : Bool → Y.Pt → Bop K,
    (∀ j, (Y.list Y.gauss).Integral (cond j D 0 + E) (z j)) ∧ 1 - δ ≤ (Y.list Y.gauss).depth E 1 (z false) ∧
      ∀ s, ∀ r ≤ t, (Y.list Y.gauss).length s r (p * z true - q * z false) ≤ δ := by
  obtain ⟨x, l, e, -, B⟩ := Y.exists_inverse h o
  obtain ⟨B, b⟩ := B (D + E)
  have c := Y.carries (D := 0 + E) (E := D + E) (by simpa using k.mem) o'
  have r := Y.frames.rk_frame_pos a
  obtain ⟨θ, p₁, p₂⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (t + Y.height Y.gauss (D + E)))).exists
  obtain ⟨z, i, w⟩ := H (D := fun j => cond j D 0 + E) (F := fun j => cond j D 0 + E) (E := fun _ => E)
    (X := fun j => Bool.rec (Y.proj (0 + E)) (B.comp (Y.act (0 + E) (D + E) q)) j) (c := fun a j => cond a (cond j p (-q)) (cond j 0 1))
    (θ := fun a => cond a θ 1) (mul_pos r d) (by simpa) Set.countable_empty
    (Bool.rec (Y.lattice_eq .. ▸ (Y.proj_act _).le) (by
      have m := (Y.vertex Y.gauss).act_le_lattice (D := 0 + E) (E := D + E) (by simpa using k) o'
      rw [lattice_eq, lattice_eq, ← Y.proj_act, ← act_comp] at m
      rw [lattice_eq]
      exact (act_comp ..).trans_le ((act_mono _ (c.comp_proj ▸ m)).trans ((b.act_le (t := 0) (Bop.deep_iff.2 (by simp [l]))).trans_eq (twist_zero _)))))
    (by simpa using ⟨⟨.one, .zero⟩, ⟨k.neg, o'.neg⟩, h.integral _, o⟩)
  refine ⟨z, fun j => (i j).1, ?_, fun s u m => ?_⟩
  · have := (w false).1
    have z0 (D E) : Y.act D E 0 = 0 := Y.frames.act_zero
    simp only [Fintype.sum_bool, cond, z0, Lin.Map.zero_comp, zero_mul, one_mul] at this
    rw [zero_add (Lin.Map.comp ..), zero_add (z _), Y.act_one, Y.proj_proj, Y.proj_act, lattice_eq, Y.gauss_lattice, len_twist_self _ zero_le_one,
      span_lat, ← frame_eq] at this
    simp only [Y.frames.rk_frame, zero_add] at this r
    nlinarith
  · have f := ((Y.carries (D := D + E) (E := D + E) (by simpa using h.mem) o).comp (b.comp c)).eq c Y.gauss (by rw [← mul_assoc, e, one_mul])
    have g := (Frames.Acts.of_mem (Y := Y.frames) (D := 0 + E) (E := D + E) k.mem o').act_neg
    have := (w true).2 ⊥ bot_le fun _ _ _ => by simp only [Fintype.sum_bool, cond] at g ⊢; simp [f, g, show (-Y.act _ (D + E) q).comp (Y.proj _) = -Y.act (0 + E) _ q from congr(-$c.comp_proj)]
    have j : (Y.list Y.gauss).Integral (D + E) (p * z true - q * z false) := ((h.integral _).mul (i true).1 (zero_add _)).sub (k.mul (i false).1 (by simp))
    simp only [Fintype.sum_bool, cond, len_bot, zero_add, neg_mul, ← sub_eq_add_neg] at this
    refine le_trans ?_ (le_of_mul_le_mul_left this r)
    refine Weight.mono_ae _ (j.vanishes.ae.mono fun y l => ?_) (FilledFibreForms.bdd_lenIn ..) (FilledFibreForms.bdd_lenIn ..)
    exact (lenIn_le_len s (by linarith : u ≤ θ - Y.height Y.gauss (D + E)) _).trans (FilledFibreForms.lenIn_eq (by simpa only [zero_sub] using l) _).ge

theorem ore (H : (Y.list Y.gauss).Sections) (L : (Y.list Y.gauss).Limits) (U : (Y.list Y.gauss).Units) : Y.Ore := by
  refine (Y.vertex Y.gauss).ore L U fun {D p q} h m => ?_
  have := (Y.list Y.gauss).neZero
  wlog k : (Y.list Y.gauss).Integral D q ∧ Off Y.sites p ∧ Off Y.sites q generalizing p q
  · obtain ⟨t, i⟩ := ((Y.vertex Y.gauss).eventually_integral m).exists
    obtain ⟨g, o⟩ := Y.exists_off_family Y.countable (b := fun j => cond j p (pw t * q)) (Bool.rec ⟨_, i.mem⟩ ⟨_, h.mem⟩)
    obtain ⟨u, x, w, m, e⟩ := this (h.perm g) (i.perm g).mem ⟨i.perm g, o true, o false⟩
    refine ⟨_, x.perm g⁻¹, _, Y.mul_mem' (Y.perm_mem g⁻¹ m) (Y.const_mem (Bop.power K t)⁻¹.1), e.mono fun y e => ?_⟩
    replace e := congr(g⁻¹ • $e)
    simp only [Pi.mul_apply, Pi.smul_apply, smul_mul', inv_smul_smul] at e ⊢
    rw [← mul_assoc, e, Units.mul_inv_eq_iff_eq_mul, mul_assoc]; exact congr($(power_comm₂ t (q * g⁻¹ • u)) y)
  have e := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  have P (j : ℕ) : 0 < 1 / (j + 1 : ℝ) := by positivity
  choose z i a b using fun j : ℕ => Y.exists_near_swap H h k.1 k.2.1 k.2.2 (Divisor.ample_std.smul (P j)) j (P j)
  obtain ⟨x, i, -, t⟩ := Frames.List.Limits.ultra L _ (fun _ : Bool => .univ) (c := fun a j => cond a (cond j p (-q)) (cond j 0 1)) e i
    (by simpa using ⟨⟨⟨_, Forms.isFraction (Y.const_mem 1)⟩, 0, Forms.isFraction (zero_mem _)⟩, ⟨_, Forms.isFraction (neg_mem m)⟩, _,
      Forms.isFraction h.mem⟩) Set.countable_empty
  simp only [Fintype.sum_bool, Bool.forall_bool, cond, zero_mul, one_mul, zero_add, neg_mul, ← sub_eq_add_neg] at t i
  refine ⟨_, U i.1 (le_antisymm ?_ ?_), _, i.2.mem, ?_⟩
  · grw [Frames.List.length_le _ zero_le_one, sub_zero, one_mul, Frames.List.rank_le_one]
  · refine le_of_tendsto_of_tendsto' (by simpa only [zero_mul, sub_zero] using (e.mul_const (1 + 2 * |Y.height Y.gauss (std n 1)|)).const_sub 1)
      (t.1 0 1) fun j => ?_
    have := (a j).trans (sub_le_iff_le_add.1 (le_of_abs_le ((Y.list Y.gauss).abs_length_sub_le _ _ 0 1 (z j false))))
    simp only [sub_sub_cancel_left, sub_zero, abs_neg, map_smul, smul_eq_mul, abs_mul, abs_of_pos (P j)] at this
    linarith
  · refine (Y.vertex Y.gauss).eq_of_lengths ⟨D, sub_mem (Y.mul_mem' h.mem i.2.mem) (Y.mul_mem' m i.1.mem)⟩ fun s r => ?_
    refine le_antisymm (le_of_tendsto_of_tendsto (t.2 s r) e ?_) (Frames.List.length_nonneg ..)
    filter_upwards [Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop r)] with j using b j s r

end Source
end SteinbergForms.Filling
