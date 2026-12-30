import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.KernelFormula
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.FilteredModules

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lifting
open SteinbergRankThree (Bop)

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {θ : ℝ}

theorem eventually_apart_sup {V X : K.Sub ι} {R : K.Mod ι} (l : X ≤ V) (r : R ≤ lat V) {δ} (p : 0 < δ) : ∀ᶠ θ in atTop, ∀ M ≤ lat V,
    apart (M ⊔ R ⊔ twist θ (lat V)) (lat (X ⊔ span R) ⊔ twist θ (lat V)) ≤ apart (M ⊔ twist θ (lat V)) (lat X ⊔ twist θ (lat V)) + θ * δ := by
  have big : lat (X ⊔ span R) ≤ lat V := lat_mono (sup_le l (le_lat_iff.1 r).1)
  have le : lat X ⊔ R ≤ lat (X ⊔ span R) := sup_le (lat_mono le_sup_left) (le_lat_iff.2 ⟨le_sup_right, (le_lat_iff.1 r).2⟩)
  filter_upwards [eventually_gt_atTop 0, ((tendsto_len_twist big (lat_within_ball ..)).sub (tendsto_len_twist (le.trans big) (lat_within_ball ..))).eventually_le_const
    (u := δ) (by simpa)] with θ p h M m
  rw [← sub_div, div_le_iff₀' p] at h
  have w := within_twist θ (lat V)
  generalize twist θ (lat V) = Z, lat (X ⊔ span R) = N at h w le big
  have k {A B C D} (a : A ≤ C ⊔ B) (b : D ≤ B) (c : C ≤ lat V) (d : Z ≤ D) : len A B ≤ len C D := have w := (c.trans_within w).trans d.within
    ((len_mono_left a _ (.sup (w.trans b.within) .rfl)).trans_eq (len_sup ..)).trans (len_mono_right _ b w)
  have x := lat_mono l
  have e := len_sup_eq N (lat X ⊔ R) Z ((sup_le big (le.trans big)).trans_within w)
  rw [sup_eq_left.2 le] at e
  simp only [apart, Subquot.gap_eq_len, len_sup_of_le (le_sup_right : Z ≤ _)]
  linarith [@k (M ⊔ R) (N ⊔ Z) M (lat X ⊔ Z) (by order) (by order) m le_sup_right, @k (lat X ⊔ R ⊔ Z) (M ⊔ R ⊔ Z) _ (M ⊔ Z) (by order) (by order) x le_sup_right,
    len_triangle N (lat X ⊔ R ⊔ Z) (M ⊔ R ⊔ Z) ((big.trans_within w).trans le_sup_right.within) ((Within.sup ((le.trans big).trans_within w) .rfl).trans le_sup_right.within)]

variable [SteinbergRankThree.Datum] {n : ℕ} {Y : Fibre n K} {D E : Divisor n} {a c : Y.Pt → Bop K}

theorem Fibre.apart_le {A : Y.Pt → K.Sub Unit} {ε} (p : 0 ≤ θ) (hD : Y.gauss.height D = 0) (hE : Y.gauss.height E = 0) (i : Y.Integral (E - D) a) (o : Off Y.sites a)
    (pc : Y.Acts D E c) (wide : rk (Y.frame D) ≤ rk (Y.frame E)) (h : (Y.gauss.mean fun y => dist (Bop.val (c y)).range (A y)) ≤ ε)
    (k : (Y.gauss.mean fun y => len ((a y).lattice ⊓ ball 0) (lat (A y) ⊔ ball θ) + len (lat (A y)) ((a y).lattice ⊓ ball 0 ⊔ ball θ)) ≤ ε * θ) :
    apart ((Y.act D E a).act (lat (Y.frame D)) ⊔ twist θ (lat (Y.frame E))) (lat (Y.act D E c).range ⊔ twist θ (lat (Y.frame E))) ≤
      θ * (2 * (rk (Y.frame E) * ε + (rk (Y.frame E) - rk (Y.frame D)))) := by
  have pa : Y.Acts D E a := ⟨i.mem, o⟩
  have la : (Y.act D E a).act (lat (Y.frame D)) ≤ lat (Y.frame E) := le_inf (pa.act_le_sub _) ((act_mono _ (lat_le_ball _)).trans (Y.act_le i o))
  have lc := lat_mono (pc.image_le ⊤)
  have jet (D) (z : Y.gauss.height D = 0) : (Y.gauss.jet D E).act (lat (Y.frame D)) ≤ twist 0 (lat (Y.gauss.jets E)) := by
    simpa only [Y.gauss_lattice, z, neg_zero] using Y.gauss.jet_le D E
  obtain ⟨M, r, m⟩ := (Valued.top.image pc).2 E
  rw [pc.image_frame] at m
  have len_lat {ι : Type} [Finite ι] (X : K.Sub ι) : len (lat X) (ball θ) = θ * rk X := by
    rw [← len_inf_of_le (lat_le_sub X), inf_comm, ← twist_lat, len_twist_self _ p, span_lat]
  have up := (Y.gauss.len_eq_jet θ ((sup_le la lc).trans (Y.gauss_lattice E).ge).within).trans_le ((le_of_eq_of_le (by rw [hE, sub_zero]) (len_mono_left
    (le_inf ((act_sup ..).trans_le (sup_le_sup (by rw [← act_comp, Y.gauss.jet_act E pa.mem o, act_comp]; exact act_mono _ (jet D hD))
      (le_inf ((act_mono _ (lat_le_sub _)).trans ((act_sub ..).trans_le (sub.mono m))) ((act_mono _ lc).trans (jet E hE)))))
      ((act_mono _ (sup_le la lc)).trans ((jet E hE).trans (by simp)))) (ball θ))).trans
    ((((Frames.List.Reads.ball 0).act pa.mem o).sup (r.inf (.ball 0))).len_eq 0 θ).le)
  have x := Y.gauss.le_len_act (integral_iff.2 i) o θ
  have e : len (lat (Y.act D E c).range) (twist θ (lat (Y.frame E))) = θ * rk (Y.act D E c).range := by
    rw [twist_lat, inf_comm, len_inf_of_le (lc.trans (lat_le_sub _)), len_lat]
  have bdd {M : Y.Pt → K.Mod Unit} (l : ∀ y, M y ≤ ball 0) (N : Y.Pt → _) : Bdd fun y => len (M y) (N y ⊔ ball θ) := .of_mem (b := len (ball 0 : K.Mod Unit) (ball θ))
    fun y => ⟨len_nonneg .., (len_mono_left (l y) _).trans (len_mono_right _ le_sup_right)⟩
  have b₁ := bdd (M := fun y => (a y).lattice ⊓ ball 0) (fun _ => inf_le_right) fun y => lat (A y)
  have b₂ := bdd (fun y => lat_le_ball (A y)) fun y => (a y).lattice ⊓ ball 0
  have b₃ (M : Y.Pt → K.Mod Unit) : Bdd fun y => len (M y ⊓ ball 0) (ball θ) := by simpa using bdd (M := (M · ⊓ ball 0)) (fun _ => inf_le_right) ⊥
  have point := Y.gauss.mean.mono_ae (f := fun y => 2 * len (((a y).lattice ⊔ lat (Bop.val (c y)).range) ⊓ ball 0) (ball θ) - len ((a y).lattice ⊓ ball 0) (ball θ) -
    θ * rk (Bop.val (c y)).range) (g := fun y => len ((a y).lattice ⊓ ball 0) (lat (A y) ⊔ ball θ) + len (lat (A y)) ((a y).lattice ⊓ ball 0 ⊔ ball θ) +
      θ * dist (Bop.val (c y)).range (A y)) ((integral_iff.2 i).vanishes.ae.mono fun y l => by
      replace l : (a y).lattice ≤ ball 0 := by simpa only [map_sub, hD, hE, sub_zero] using! l
      have d (U V : K.Sub Unit) : len (lat U) (lat V ⊔ ball θ) ≤ θ * exc U V := by
        simpa using len_le_mul_excess (Y := lat U) (A := V) (Z := lat V ⊔ ball θ) p (by grw [twist_lat, inf_le_right, ← le_sup_right]) (le_sup_of_le_left (by unfold lat; order))
      have w (N) : (a y).lattice ≲ N ⊔ ball θ := l.trans_within (by within)
      have s := len_triangle _ (lat (A y) ⊔ ball θ) (lat (Bop.val (c y)).range ⊔ ball θ) (w _)
      have t := len_triangle (lat (Bop.val (c y)).range) (lat (A y) ⊔ ball θ) ((a y).lattice ⊔ ball θ)
      rw [inf_eq_left.2 l, inf_eq_left.2 (sup_le l (lat_le_ball _)), ← len_lat, ← apart_eq ((sup_le l (lat_le_ball _)).trans_within (by within))]
      simp only [apart, Subquot.gap_eq_len, fun X Y : K.Mod Unit => len_sup_of_le (Y := X) (le_sup_right : ball θ ≤ Y ⊔ _), dist_eq_excess_add_excess] at s t ⊢
      linarith [d (A y) (Bop.val (c y)).range, d (Bop.val (c y)).range (A y)]) ((((Bdd.const 2).mul (b₃ _)).sub (b₃ _)).sub (by fun_prop)) ((b₁.add b₂).add (by fun_prop))
  have z := mul_le_mul_of_nonneg_left ((Y.gauss.length_le p a).trans (mul_le_of_le_one_right (by simpa) (Y.gauss.rank_le_one a))) (sub_nonneg.2 wide)
  have u := mul_le_mul_of_nonneg_left (Y.gauss.rank_le_one c) (sub_nonneg.2 wide)
  have v := Y.gauss.le_rk_act pc
  have := rk_nonneg (Y.frame E)
  simp only [Y.gauss_lattice, Frames.List.depth, Frames.List.length, lenIn, Frames.List.rank, Bop.rank, map_sub, hD, hE, sub_zero, neg_zero, Weight.map_sub,
    Weight.map_add, Weight.const_mul] at up x z u v point k
  replace up : _ ≤ _ * Y.gauss.mean fun y => len (((a y).lattice ⊔ lat (Bop.val (c y)).range) ⊓ ball 0) (ball θ) := up
  rw [apart_eq ((sup_le la lc).trans_within (within_twist ..)), e]
  linear_combination 2 * up + x + θ * (u + v) + z + rk (Y.frame E) * (point + k + θ * h)

end SteinbergForms.Filling
