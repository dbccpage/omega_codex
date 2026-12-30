import Gln.GaussianModel.SteinbergForms.Canonical.Separation.PiecewiseFunctions
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.LatticeFamilyValues
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.VarietyAxioms
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.RungeIdeal

noncomputable section
namespace SteinbergForms.Canonical.Labels
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling PairedFactors FunctionFieldWithConstants
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)
open Cover (Framed)
open Cover.Lengths (Reads value)
open Cover.Points (toric above productValuationModule ray std_toric)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α I : Type} [Finite ι] [Finite κ] [Finite α] {S : Set Site} {θ ε c : ℝ}

def Small (l : Filter I) (ν f : I → ℝ) : Prop := ∀ ε > 0, ∀ᶠ i in l, f i ≤ ε * ν i

namespace Small
variable {l : Filter I} {ν f g : I → ℝ}

theorem of_le (h : Small l ν g) (k : ∀ᶠ i in l, f i ≤ g i) : Small l ν f := fun ε p => by filter_upwards [h ε p, k] with i a b using b.trans a

theorem mono (h : Small l ν g) (k : ∀ i, f i ≤ g i) : Small l ν f := h.of_le (.of_forall k)

theorem add (h : Small l ν f) (k : Small l ν g) : Small l ν fun i => f i + g i := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with i a b; linarith

theorem mul (h : Small l ν f) (p : 0 < c) : Small l ν fun i => c * f i := fun ε e => (h _ (div_pos e p)).mono fun i a => by beta_reduce; grw [a]; field_simp; rfl

end Small

theorem dep_image_le {f : K.Map ι κ} {M N} (h : f.act (ball 0) ≤ ball 0) (i : M ≤ ball 0) : dep θ (f.act M) (f.act N) ≤ dep θ M N :=
  (dep_act h i _).trans_le (dep_mono le_rfl (act_le_iff.1 le_sup_right))

theorem dep_map (f : Mat ι κ) {M : K.Mod ι} (i : M ≤ ball 0) (N) : dep θ (M.map f) N = dep θ M ((ball θ ⊔ N).comap f) := by
  have k := (Lin.Sub.map_mono f i).trans (map_ball_le f 0)
  rw [dep_eq i, dep_eq k, len_map _ _ _ (torsion k le_sup_left), sup_eq_right.2 (Lin.Sub.map_le_iff.1 ((map_ball_le f θ).trans le_sup_left))]

theorem dep_le_sup {M M' : K.Mod ι} (i : M' ≤ ball 0) (N) : dep θ M N ≤ dep θ M (M' ⊔ N) + dep θ M' N := by
  grw [← dep_inf_ball, le_sup_left (a := M ⊓ ball 0) (b := M'), dep_split le_sup_right i]
  exact add_le_add_left ((dep_le_of_le (sup_le_sup_left (le_sup_of_le_right le_sup_left) _) inf_le_right).trans (by simp)) _

theorem dep_swap {M M' : K.Mod ι} (i : M ≤ ball 0) (j : M' ≤ ball 0) (N) : dep θ M (M' ⊔ N) + dep θ M' N = dep θ M' (M ⊔ N) + dep θ M N := by
  simp only [dep_eq i, dep_eq j, sup_left_comm (ball θ)]
  rw [← len_sup_eq _ _ _ (torsion (sup_le i j) le_sup_left), ← len_sup_eq _ _ _ (torsion (sup_le j i) le_sup_left), sup_comm M]

theorem lattice_mul [SteinbergRankThree.Datum] {a b : Bop K} {s t u} (h : a.lattice ≤ ball s) (k : b.lattice ≤ ball t) (e : s + t = u := by simp) : (a * b).lattice ≤ ball u := by
  grw [show (a * b).lattice = (Bop.val a).act b.lattice by simp [Bop.lattice, ← act_comp], k, SteinbergRankThree.Divisible.act_le h, add_comm, e]

theorem diag_act_le [SteinbergRankThree.Datum] {a : Bop K} {N : K.Mod ι} (o : a.On Sᶜ) (l : Lies S N) (i : a.lattice ≤ ball 0) : (diag ι (Bop.val a)).act N ≤ N := by
  exact (o.act_diag_le (t := 0) (by simpa using l) (Bop.norm_le_iff.2 i)).trans (twist_zero N).le

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {D E Ω : Filling.Divisor n} {a b : Y.Pt → Bop K} {η : Fin 2 → ℝ}
set_option linter.unusedSectionVars false

theorem height_toric (h : D ∈ toric n) : Y.gauss.height D = 0 := by
  rw [toric, Finsupp.supported_eq_span_single] at h
  exact Submodule.span_le (p := LinearMap.ker Y.gauss.height).2 (by rintro _ ⟨_, ⟨k, i, rfl⟩, rfl⟩; exact Y.gauss_height k i) h

theorem above_gauss (h : D ∈ toric n) (t) : above Y.gauss D t = twist t (lat (Y.frame D)) := by simp [above, height_toric h, Y.gauss_lattice]

variable (Y) in
abbrev img (D E : Filling.Divisor n) (a : Y.Pt → Bop K) := (Y.act D E a).act (ball 0)

theorem img_self : img Y D D 1 = lat (Y.frame D) := le_antisymm (le_inf ((Frames.Acts.one le_rfl).act_le_sub _) (Y.act_le (by simpa using .one) .one))
  ((Y.act_self (lat_le_sub _)).ge.trans (act_mono _ (lat_le_ball _)))

theorem img_eq (h : Y.Acts D E a) : img Y D E a = (Y.act D E a).act (lat (Y.frame D)) := by rw [← img_self, ← act_comp, h.comp_one]

theorem act_img (h : Y.Acts E Ω a) (k : Y.Acts D E b) : (Y.act E Ω a).act (img Y D E b) = img Y D Ω (a * b) := by rw [← act_comp, ← h.act_mul k]

theorem on_one (l : D ≤ E) : On Y.sites (Y.act D E 1).graph := by simpa using (Frames.Acts.one (Y := Y.toFrames) l).on (S := ∅) fun _ => .one

theorem lies_img (l : D ≤ E) : Lies Y.sites (img Y D E 1) := by have := on_one (Y := Y) l; rw [img, act_eq_relImage]; sites

theorem jet_le_lat (h : D ∈ toric n) (E) : (Y.gauss.jet D E).act (ball 0) ≤ lat (Y.gauss.jets E) := by
  rw [← Y.gauss.jet_one le_rfl, act_comp]; simpa [← img_self, Y.gauss_lattice, height_toric h] using Y.gauss.jet_le D E

variable (Y) in
structure ToricFrameIntegralForm (D E : Filling.Divisor n) (a : Y.Pt → Bop K) : Prop extends Y.Acts D E a where
  source : D ∈ toric n
  target : E ∈ toric n
  ae : ∀ᶠ y in Y.gauss.mean.ae, (a y).lattice ≤ ball 0

namespace ToricFrameIntegralForm

theorem one (d : D ∈ toric n) (e : E ∈ toric n) (l : D ≤ E) : ToricFrameIntegralForm Y D E 1 := ⟨.one l, d, e, by simp⟩

variable (h : ToricFrameIntegralForm Y D E a)
include h

theorem mono (e : Ω ∈ toric n) (l : E ≤ Ω) : ToricFrameIntegralForm Y D Ω a := ⟨one_mul a ▸ (Frames.Acts.one l).mul h.1, h.source, e, h.ae⟩

theorem integral : Y.gauss.Integral (E - D) a :=
  ((Y.gauss.vanishes_iff_ae h.mem).2 (by simpa only [height_toric (sub_mem h.target h.source), sub_self] using h.ae)).integral

theorem le_lat : img Y D E a ≤ lat (Y.frame E) := by simpa only [img_eq h.1, Y.gauss_lattice] using Y.gauss.act_le_lattice h.integral h.off

theorem le_ball : img Y D E a ≤ ball 0 := h.le_lat.trans (lat_le_ball _)

theorem le_img (l : E ≤ Ω) : img Y D Ω a ≤ img Y E Ω 1 := by simpa only [act_img (.one l) h.1, one_mul] using act_mono (Y.act E Ω 1) h.le_ball

theorem dep_img (e : Ω ∈ toric n) (l : E ≤ Ω) : dep θ (img Y E Ω 1) (img Y D Ω a) ≤ dep θ (lat (Y.frame E)) (img Y D E a) := by
  simpa only [act_img (.one l) h.1, one_mul, ← img_eq (.one l)] using dep_image_le (θ := θ) (N := img Y D E a) (one h.target e l).le_ball (lat_le_ball (Y.frame E))

theorem dep_le (p : 0 ≤ θ) : dep θ (lat (Y.frame E)) (img Y D E a) ≤
    θ * rk (Y.frame E) - rk (Y.frame D) * (θ - Y.gauss.mean fun y => dep θ (ball 0) (a y).lattice) := by
  have k := Y.gauss.le_len_act h.integral h.off θ
  have e : Y.gauss.depth (E - D) θ a = Y.gauss.mean fun y => θ - dep θ (ball 0) (a y).lattice := by
    simp only [Frames.List.depth, height_toric (sub_mem h.target h.source), neg_zero, sub_zero]
    refine Y.gauss.mean.congr_ae (h.ae.mono fun y i => ?_)
    have := dep_split (θ := θ) i i ⊥
    simp [dep_eq le_rfl ⊥, dep_eq i ⊥, len_ball_ball p] at this; rw [lenIn, inf_eq_left.2 i]; linarith
  have s := dep_split (θ := θ) h.le_lat h.le_ball ⊥
  rw [dep_eq (lat_le_ball _) ⊥, dep_eq h.le_ball, sup_bot_eq, sup_bot_eq, len_lat_ball _ p] at s
  rw [e, Y.gauss_lattice, Y.gauss_lattice, ← img_eq h.1, show twist θ (lat (Y.frame E)) = ball θ ⊓ sub (Y.frame E) by simp [lat, inf_comm],
    len_inf_of_le (h.1.act_le_sub _), Weight.map_sub, mean_const] at k
  linarith

end ToricFrameIntegralForm

theorem rk_frame_mono (l : D ≤ E) : rk (Y.frame D) ≤ rk (Y.frame E) := by
  simpa only [Y.rk_frame] using mul_le_mul_of_nonneg_left (Filling.Divisor.volume_le (Filling.Divisor.deg_le l)) Y.unit_pos.le

theorem img_one (d : D ∈ toric n) (e : E ∈ toric n) (l : D ≤ E) : img Y D E 1 = lat (Y.act D E 1).range := by
  have := Cover.Points.act_above (t := 0) Y.gauss l
  rwa [above_gauss d, above_gauss e, twist_zero, twist_zero, ← img_eq (.one l), inf_comm, lat_inf_sub, inf_eq_right.2 ((Frames.Acts.one l).image_le _)] at this

theorem dep_img_one (d : D ∈ toric n) (e : E ∈ toric n) (l : D ≤ E) (p : 0 ≤ θ) : dep θ (img Y D E 1) ⊥ = θ * rk (Y.frame D) := by
  rw [img_one d e l, dep_eq (lat_le_ball _), sup_bot_eq, len_lat_ball _ p, ← (Frames.Acts.one l).image_frame, Y.gauss.rk_image_one l le_rfl]

theorem pieces {v : Y.Vertex} {Q : K.Mod (Fin (Y.dim Ω)) → Prop} (g : v.Graded Wall.coord) (bot : Q ⊥) (sup : ∀ A, Q A → ∀ B, Q B → Q (A ⊔ B)) (p : ∀ k, 0 < η k)
    (h : ∀ E ∈ toric n, E ≤ D → deg E = η → Q ((Y.act E Ω 1).act (above v E 0))) (t : D ∈ toric n) (big : D ≤ Ω) (d : η ≤ deg D) :
    Q ((Y.act D Ω 1).act (above v D 0)) := by
  let P (d) := η ≤ d ∧ ∀ E ∈ toric n, E ≤ D → deg E = d → Q ((Y.act E Ω 1).act (above v E 0))
  have step {d e} (h : P d) (k) (z : 0 ≤ e) (s : n * e ≤ η k) : P (d + Pi.single k e) := by
    refine ⟨le_add_of_le_of_nonneg h.1 (by simpa), fun D t l q => ?_⟩
    have le (i) : D - .single (.coord k i) e ≤ D := by simpa
    have := congr(twist (0 + v.height D) $(g.lattice_eq (k := k) (D := D) (e := fun _ => e) (fun _ => rfl) (fun _ => z) (by simp [q]; linarith [h.1 k])))
    rw [above, this, Finset.apply_sup_eq_sup_comp ((Y.act D Ω 1).act <| twist _ ·) (by simp [act_sup]) (by simp)]
    refine Finset.sup_induction bot sup fun i _ => ?_
    have := h.2 _ (sub_mem t (Cover.Points.single_toric k i e)) ((le i).trans l) (by simp [q])
    rw [← Cover.Points.act_act (le i) (l.trans big), Cover.Points.act_above _ (le i), inf_comm] at this
    simpa only [Function.comp, Hom.map_inf, twist_sub] using! this
  obtain ⟨N, s, z⟩ := ((eventually_all.2 fun k => (tendsto_const_div_atTop_nhds_zero_nat (n * (deg D k - η k))).eventually_le_const (p k)).and (eventually_ne_atTop 0)).exists
  have (j : ℕ) : P fun k => η k + j * ((deg D k - η k) / N) := by
    induction j with
    | zero => simpa using show P η from ⟨le_rfl, h⟩
    | succ j i =>
      have f {c} (h : P c) (k) := step h k (div_nonneg (sub_nonneg.2 (d k)) N.cast_nonneg) ((mul_div ..).trans_le (s k))
      convert f (f i 0) 1 using 1; ext k; fin_cases k <;> simp <;> ring
  exact (this N).2 D t le_rfl (by ext; field_simp; ring)

end SteinbergForms.Canonical.Labels
