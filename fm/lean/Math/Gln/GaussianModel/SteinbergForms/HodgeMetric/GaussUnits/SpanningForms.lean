import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.PotentialAxioms
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Defs02
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.FilledFibre
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.SpannedSections
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GeneralConstants
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Units
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.GeneralSections

noncomputable section

namespace SteinbergForms.Atom

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub HodgeMetricFramesVote FilledFibreForms
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open Tame (wt)
open scoped NNReal

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {a b : Y.Pt → Bop K} {A : Y.Pt → K.Sub Unit} {ε θ s t w : ℝ}
  {κ : Type} [Fintype κ]

abbrev rg (a : Bop K) : K.Sub Unit := (Bop.val a).range

@[simp] theorem deg_wt : Divisor.deg (wt n w) = fun _ => w := by ext; simp [wt]

theorem wt_eq : wt n w = .std n fun _ => w := by rw [wt, LinearMap.toSpanSingleton_apply, ← map_smul]; congr 1; ext; simp

theorem ample_wt (p : 0 < w) : (wt n w).Ample := fun _ => by simpa

theorem wt_le (l : s ≤ t) : wt n s ≤ wt n t := sub_nonneg.1 (by rw [← map_sub, wt_eq]; exact Divisor.std_nonneg fun _ => sub_nonneg.2 l)

@[simp] theorem height_wt : Y.gauss.height (wt n w) = 0 := by
  simp only [wt, LinearMap.toSpanSingleton_apply, map_smul, Divisor.std_apply, map_sum, Pi.one_apply, Y.gauss_height]; simp

def Flat (y : Y.Pt) : Prop := ∀ k, Y.ord y (.coord k 0) = 0

theorem ae_flat : ∀ᶠ y in Y.gauss.mean.ae, Flat y :=
  eventually_all.2 fun k => (Y.gauss.ae_weight (.single (.coord k 0) 1)).mono fun _ h => by simpa [Y.gauss_height, Filling.Forms.weight] using h

theorem deep_of_flat (h : Y.gauss.Vanishes (wt n w) t a) : ∀ᶠ y in Y.large, Flat y → Deep t (a y) :=
  h.le.mono fun y h f => by simpa [Deep, Filling.Forms.weight, wt_eq, Divisor.std_apply, f _] using h

theorem ae_deep (h : Y.gauss.Integral (wt n w) a) : ∀ᶠ y in Y.gauss.mean.ae, Deep 0 (a y) := ae_flat.mp (Y.gauss.ae_le (deep_of_flat h.vanishes))

theorem widen (h : Y.gauss.Integral (wt n s) a) (l : s ≤ t) : Y.gauss.Integral (wt n t) a := (h.vanishes.change (Y.forms_mono (wt_le l) h.1) (by simp)).integral

theorem lenIn_deep {a : Bop K} (h : Deep 0 a) : lenIn 0 t a = a.len t := lenIn_eq (Bop.deep_iff.1 h) t

@[simp] theorem depth_wt : Y.gauss.depth (wt n w) θ a = Y.gauss.length 0 θ a := by simp [Frames.List.depth]

theorem operatorRange_le_sup_of_lattice_le {a : Bop K} {f : κ → Bop K} (h : a.lattice ≤ Finset.univ.sup fun k => (f k).lattice) : rg a ≤ Finset.univ.sup fun k => rg (f k) := by
  simp only [rg, ← Bop.span_lattice]
  exact span_le_iff.2 (h.trans (Finset.sup_le fun k m => span_le_iff.1 (Finset.le_sup_of_le m le_rfl)))

theorem exists_single {f : κ → Y.Pt → Bop K} {D} (h : ∀ k, f k ∈ Y.forms D) (e : 0 < ε) : ∃ a, Y.gauss.Integral D a ∧
    (∀ y, (a y).lattice ≤ Finset.univ.sup fun k => (f k y).lattice) ∧ (Y.gauss.mean fun y => exc (Finset.univ.sup fun k => rg (f k y)) (rg (a y))) ≤ ε := by
  obtain ⟨c, l⟩ := Y.gauss.exists_column (a := .of fun _ : Unit => f) (b := (0 : Matrix Unit Unit _)) (fun _ k => ⟨D, h k⟩) (fun _ _ => zero_mem _) e
  obtain ⟨a, eq⟩ : ∃ a : Y.Pt → Bop K, a = ∑ k, f k * fun _ => c k () := ⟨_, rfl⟩
  have x (y) : Bop.toMap ((Matrix.of fun _ : Unit => f).map (· y) * c) = Bop.val (a y) := by ext; simp [eq, Matrix.mul_apply]
  have z (y : Y.Pt) : Bop.toMap ((0 : Matrix Unit Unit (_ → Bop K)).map (· y)) = 0 := by ext; simp
  simp only [x, z] at l; simp only [toMap_eq, range_row] at l
  obtain ⟨t, i, k⟩ := ((Y.gauss.eventually_integral (D := D) (a := a) (eq ▸ sum_mem fun k _ => Y.mul_mem' (h k) (Y.const_mem _))).and
    (eventually_all.2 fun k => (eventually_ge_atTop _).mono fun _ l => (twist_le_twist l le_rfl).trans (c k ()).lattice_within.choose_spec)).exists
  have le (y) : ((pw t * a : _ → Bop K) y).lattice ≤ Finset.univ.sup fun k => (f k y).lattice := by
    simp only [eq, Finset.mul_sum, Finset.sum_apply, Pi.mul_apply]
    exact (Bop.lattice_sum_le ..).trans (Finset.sup_mono_fun fun j _ => by rw [lattice_power_mul, Bop.lattice_mul, ← act_twist]; exact act_mono _ (k j))
  refine ⟨_, i, le, ?_⟩
  simp only [exc, sup_eq_left.2 (operatorRange_le_sup_of_lattice_le (le _)), Weight.map_sub]
  change _ - Y.gauss.rank (pw t * a) ≤ ε
  rw [Y.gauss.rank_power_mul₂]; simpa [add_comm, Frames.List.rank, Bop.rank, rk_le_one] using l

theorem exists_inner (h : Definable A) (e : 0 < ε) : ∃ a ∈ Y.ring, (∀ᶠ y in Y.large, rg (a y) ≤ A y) ∧ (Y.gauss.mean fun y => exc (A y) (rg (a y))) ≤ ε := by
  obtain ⟨Φ, h⟩ := h
  obtain ⟨D, p, m⟩ := Y.exists_divisor (a := fun p : _ × _ => Φ.f.fromCols Φ.h p.1 p.2) (by rintro ⟨i, j | j⟩; exacts [(Φ.f_mem ..).1, (Φ.h_mem ..).1])
  obtain ⟨t, small, pos⟩ := ((((((Divisor.ample_std (n := n)).tendsto_volume D).sub_const 1).const_mul (Nat.card Φ.μ : ℝ)).eventually_le_const
    (u := ε / 2) (by simpa)).and (eventually_gt_atTop 0)).exists
  obtain ⟨b, mem, le, big⟩ := Y.gauss.exists_kernel (a := Φ.f.fromCols Φ.h) Set.countable_empty (fun i j => ⟨m (i, j), (mem_all (m (i, j))).2⟩)
    (Divisor.deg_nonneg p) (Divisor.ample_std.smul pos)
  obtain ⟨a, r, l, k⟩ := exists_single (f := b.toRows₁ ()) (fun _ => (mem ..).1) (half_pos e)
  replace l (y) := (operatorRange_le_sup_of_lattice_le (l y)).trans (range_row b.toRows₁ y).ge
  simp only [rg, ← range_row] at k
  have x (y) : (ev b.toRows₁ y).range = (ev b y).range.map .fst := by
    rw [← Lin.Map.image_ofMat, Lin.Map.range, Lin.Map.range, ← Lin.Map.image_comp]; congr 1; ext; simp
  have z (y) : A y = (ev (Φ.f.fromCols Φ.h) y).ker.map .fst := by
    ext v; rw [← h, Φ.mem_sub, mem_map_fst]; simp [Formula.Holds, funext_iff, Lin.Sub.Rel]
  simp only [toMap_eq] at le big
  refine ⟨a, ⟨_, r.1⟩, le.mono fun y h => by grw [l, x, z, h], ?_⟩
  rw [← add_halves ε]; refine le_trans ?_ (add_le_add (big.trans small) k); rw [← Weight.map_add]
  exact Weight.mono _ fun y => (excess_triangle₄ _ (ev b.toRows₁ y).range _).trans (add_le_add (by rw [x, z]; exact excess_map_le₃ ..) le_rfl)

theorem eventually_standard (h : a ∈ Y.ring) : ∀ᶠ w in atTop, ∃ b, Y.gauss.Integral (wt n w) b ∧ ∀ᶠ y in Y.large, rg (b y) = rg (a y) := by
  obtain ⟨D, h⟩ := h
  filter_upwards [eventually_all.2 fun k => eventually_ge_atTop (Divisor.deg D k)] with w l
  obtain ⟨u, v, i, -⟩ := Y.exists_unit (D := .std n (Divisor.deg D) - D) (by simp) Set.countable_empty
  obtain ⟨t, k⟩ := (Y.gauss.eventually_integral (D := wt n w) <| Y.forms_mono
    (sub_nonneg.1 (by rw [add_sub_cancel, wt_eq, ← map_sub]; exact Divisor.std_nonneg fun k => sub_nonneg.2 (l k))) (Y.mul_mem h i.left.mem)).exists
  refine ⟨_, k, i.lattice.mono fun y e => ?_⟩
  simp only [rg, ← Bop.span_lattice, Pi.mul_apply, lattice_power_mul, span_twist]
  rw [Bop.lattice_mul, e, Bop.lattice, span_act, span_act, span_ball, span_ball]

theorem exists_spanning {𝓕} (h : Approx Y 𝓕 A) (m : Y.gauss.mean ∈ 𝓕) (e : 0 < ε) :
    ∃ w > 0, ∃ a, Y.gauss.Integral (wt n w) a ∧ (Y.gauss.mean fun y => dist (rg (a y)) (A y)) ≤ ε := by
  obtain ⟨B, d, near⟩ := h inferInstance _ (half_pos e)
  obtain ⟨a, r, l, k⟩ := exists_inner d (half_pos e)
  obtain ⟨w, p, b, i, eq⟩ := ((eventually_gt_atTop 0).and (eventually_standard r)).exists
  refine ⟨w, p, b, i, ?_⟩
  rw [← add_halves ε]; refine le_trans ?_ (add_le_add k (near _ m)); rw [← Weight.map_add]
  refine Weight.mono_ae _ (Y.gauss.ae_le ((l.and eq).mono fun y h => (dist_triangle _ (B y) _).trans (add_le_add ?_ le_rfl)))
  simp [h.2, dist_eq_excess_add_excess, excess_eq_zero₂.2 h.1]

theorem exists_corank (h : Definable A) (e : 0 < ε) :
    ∃ d ∈ defects Y, (∀ᶠ y in Y.large, 1 - rk (A y) ≤ d y) ∧ Y.gauss.mean d ≤ (Y.gauss.mean fun y => 1 - rk (A y)) + ε := by
  obtain ⟨c, r, l, big⟩ := exists_inner h e
  refine ⟨_, Submodule.subset_span ⟨c, r, rfl⟩, l.mono fun y l => sub_le_sub_left (rk_mono l) _, ?_⟩
  grw [← big, ← Weight.map_add]
  exact Weight.mono _ fun y => by simp only [Bop.rank]; linarith [rk_le_rk_add_excess (A y) (rg (c y))]

theorem definable_range (h : a ∈ Y.ring) : Definable fun y => rg (a y) := by
  simpa only [ev_unit] using Definable.range (g := .of fun (_ _ : Unit) => a) fun _ _ => mem_all h.choose_spec

theorem definable_preimage (h : a ∈ Y.ring) (k : Definable A) : Definable fun y => (Bop.val (a y)).preimage (A y) := by
  simpa only [ev_unit] using k.preimage (g := .of fun (_ _ : Unit) => a) fun _ _ => mem_all h.choose_spec

theorem exists_defect (h : a ∈ Y.ring) (k : b ∈ Y.ring) (e : 0 < ε) : ∃ d ∈ defects Y, (∀ᶠ y in Y.large, exc (rg (a y)) (rg (b y)) ≤ d y) ∧
    Y.gauss.mean d ≤ (Y.gauss.mean fun y => exc (rg (a y)) (rg (b y))) + ε := by
  have eq (y) : exc (rg (a y)) (rg (b y)) = 1 - rk ((Bop.val (a y)).preimage (rg (b y))) := (FilledFibreForms.excess_preimage₄ _ ⊤ _).symm.trans (by simp [exc])
  simpa only [eq] using exists_corank (definable_preimage h (definable_range k)) e

theorem bdd_and_nonneg_of_mem_defects {d} (h : d ∈ defects Y) : Bdd d ∧ 0 ≤ d := by
  refine Submodule.span_induction ?_ ⟨.const 0, le_rfl⟩ (fun _ _ _ _ h k => ⟨h.1.add k.1, add_nonneg h.2 k.2⟩)
    (fun c _ _ h => ⟨(Bdd.const c).mul h.1, fun y => mul_nonneg c.2 (h.2 y)⟩) h
  rintro _ ⟨a, -, rfl⟩; exact ⟨by fun_prop, fun y => sub_nonneg.2 (a y).rank_le_one⟩

theorem exists_saturated (h : Y.gauss.Integral (wt n w) a) (p : 0 < t) (q : 0 ≤ θ) (e : 0 < ε) : ∃ w b, Y.gauss.Integral (wt n w) b ∧
    (∀ᶠ y in Y.large, Flat y → twist t (b y).lattice ≤ (a y).lattice) ∧ θ / t * Y.gauss.length 0 t a ≤ Y.gauss.length 0 θ b + ε := by
  obtain ⟨s, small, pos⟩ := (((((Divisor.ample_std (n := n)).tendsto_volume (wt n w)).mul_const (Y.gauss.length 0 t a)).eventually_le_const
    (u := Y.gauss.length 0 t a + ε) (by simpa)).and (eventually_gt_atTop 0)).exists
  have i := ((h.vanishes.vanishes_power_mul θ).mono (s := 0) (by simpa)).integral
  obtain ⟨b, j, -, z, big⟩ := Y.gauss.exists_kernel_mod (θ := θ + t) Set.countable_empty i (mem_all i.1).2 (ample_wt pos) (by positivity)
  rw [depth_wt, depth_wt, Y.gauss.length_power_mul, add_sub_cancel_left, show Y.gauss.length (0 - θ) t a = Y.gauss.length 0 t a by
    simpa using h.length_eq (s := -θ) (by simpa) t] at big
  rw [mul_assoc, ← map_add] at z
  have k := ((z.vanishes_of_power_mul (map_add (wt n) .. ▸ Y.mul_mem h.1 j.1)).vanishes_power_mul (-t) |>.mono (s := 0) (by simp)).integral
  refine ⟨_, _, k, (deep_of_flat j.vanishes).mono fun y d f => by simpa [twist_twist] using Bop.lattice_mul_le _ (Bop.deep_zero_iff.1 (d f)), ?_⟩
  have := Y.gauss.mean.mono_ae (f := fun y => θ / t * lenIn 0 t (a y) + lenIn 0 t (a y) + lenIn 0 (θ + t) (b y))
    (g := fun y => lenIn 0 θ ((pw (-t) * (a * b) : _ → Bop K) y) + (θ + t)) <| by
      filter_upwards [ae_deep h, ae_deep j, ae_deep k] with y h j k
      have x := h.len_le_mul (θ + t) (b y)
      have u := ((a y).len_sub_len_mem (le_add_of_nonneg_left q (a := t))).1
      have v := (Deep.power_inv (-t)).len_mul_left ((pw (-t) * (a * b) : _ → Bop K) y) (θ := θ + t) (t := θ)
      rw [j.colen (by positivity)] at x; rw [add_sub_cancel_right] at u
      simp only [lenIn_deep, h, j, k]; simp only [Pi.mul_apply, Units.inv_mul_cancel_left] at v ⊢
      nth_grw 1 [h.len_le p.le]; rw [sub_zero, ← mul_assoc, div_mul_cancel₀ _ p.ne']; linarith
  simp only [Weight.map_add, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq] at this
  change Divisor.volume (_ + wt n s) / Divisor.volume (wt n s) * _ ≤ _ at small
  unfold Frames.List.length at *; linarith

end SteinbergForms.Atom
