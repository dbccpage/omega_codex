import Gln.GaussianModel.SteinbergForms.Canonical.Separation.IdealPeaks
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.IdealsFromTests
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.FibreVanishing
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.TameFibres

noncomputable section
namespace SteinbergForms.Canonical.Labels
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling PairedFactors FunctionFieldWithConstants
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)
open Cover (Framed)
open Cover.Lengths (Reads value)
open Cover.Points (IsLabel Recognised)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K Ω : Lin} [Tensor K] [Tensor Ω] [ValuedField K] {P Γ : Type} [Group Γ] {T : Set Site} {c ε : ℝ} [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {𝒯 : Y.Toric Γ}
  {G : DimGroup} [MulAction G P] {V : Variety K G P} {A : Set Y.Pt} {e : Y.Pt → Bop K} {b : Fin 2 → ℝ} {D : Filling.Divisor n}

theorem exists_label (h : IsLabel 𝒯 A e b c) (t : T.Countable) : ∃ e b, IsLabel 𝒯 A e b 1 ∧ Off T e := by
  obtain ⟨N, l, z⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const h.pos).eventually_ge_atTop 1).and (eventually_ne_atTop 0)).exists
  replace h := h.pow z
  generalize e ^ N = e at h
  obtain ⟨g, o⟩ := Y.exists_off (Y.countable.union t) h.form.1
  exact ⟨_, _, { form := ⟨Y.perm_mem g h.form.1, o.left⟩, nonneg := h.nonneg, pos := one_pos, values := fun p => (h.values p).mono fun y k =>
    ⟨fun m => by simp [k.1 m], fun m => by simpa using (k.2 m).trans (ball_le_ball l)⟩ }, o.right⟩

theorem exists_near_kern {pt} (F : Framed Y V pt) (a : D.Ample) {ψ} (f : F.Fits D ψ) (p : 0 < ε) : ∃ B, (exprs V pt).Mem B ∧ ∀ y, dist (B y) (kern F D ψ y) ≤ ε := by
  obtain ⟨M, mem, width, _, ⟨-, ι, _, W, Θ, -, -, -, rfl⟩, near⟩ := F.near a Set.countable_empty (by simp) {ψ} ε p
  have h : (exprs V pt).Mem fun y => M.K (pt y) ψ := mem_span ⟨M, ψ, ⟨mem, f.small, width ▸ f.wide⟩, rfl⟩
  refine ⟨_, ((FunctionFieldWithConstants.inf _ (FunctionFieldWithConstants.const _ W) h.pow).relImage Θ).preimage (Y.act D D 1), fun y => le_trans ?_ (near ψ (by simp) (pt y))⟩
  rw [kern, dist_eq_excess_add_excess, dist_eq_excess_add_excess]; exact add_le_add (Lin.Map.excess_preimage_le₄ ..) (Lin.Map.excess_preimage_le₄ ..)

theorem dep_kern {pt} (F : Framed Y V pt) {M} (l : M ≤ lat (Y.frame D)) (ψ y) :
    dep c M (sub (kern F D ψ y)) = len M (twist c (lat (Y.frame D)) ⊔ sub (F.Z D (pt y) ψ)) := by
  rw [dep_eq (l.trans (lat_le_ball _))]
  refine len_congr_right (le_antisymm (le_inf inf_le_left ?_) (by grw [lat_le_ball, le_kern]; simp))
  grw [← Y.act_self (inf_le_left.trans (l.trans (lat_le_sub _))), inf_le_right, act_sup, act_sub, kern, Lin.Map.image_le_iff.2 le_rfl, ← img_self, ← act_twist]; simp

variable {x : V.Var} {π : Cover.Mapped 𝒯 x} {F : Framed Y V π.pt} (pure : Untrapped F (exprs V π.pt)) {k : SubField K} {φ : Y.Pt → SitedFieldEmbedding Ω K} {j : SitedFieldEmbedding Ω K}
  (hφ : ∀ X : Ω.Sub Unit, x.field (j X) ∧ ∀ y, π.emb y (j X) = φ y X)
include pure hφ

theorem separates (atom : ∀ m > 0, ∃ g > 0, F.kernels.Atom g m) (h : ∀ B ∈ [A, Aᶜ], Recognised 𝒯 B k φ ∧ ∃ e b c, IsLabel 𝒯 B e b c) :
    (exprs V π.pt).Separates Y.gauss.mean A := by
  obtain ⟨T, cT, side⟩ := exists_side F
  obtain ⟨⟨r, _, _, _, e⟩, r', _, _, _, f⟩ := And.intro (h A (by simp)) (h Aᶜ (by simp))
  obtain ⟨e, b, he, oe⟩ := exists_label e cT
  obtain ⟨f, b', hf, of⟩ := exists_label f cT
  obtain ⟨t, one, l, l'⟩ := ((eventually_gt_atTop 1).and ((eventually_all.2 fun k => eventually_ge_atTop ((1 + b) k)).and (eventually_all.2 fun k => eventually_ge_atTop ((1 + b') k)))).exists
  have t₀ := one_pos.trans one
  obtain ⟨σ⟩ := side (fun _ => t) fun _ => by simpa
  have X := vanish he pure oe hf le_rfl (w := fun _ => t) l' side fun _ p => caught he pure σ.apart (fun _ => t₀) r p (exists_peaks pure σ.apart cT hφ)
  have Z := vanish hf pure of ((compl_compl A).symm ▸ he) le_rfl (w := fun _ => t) l side fun _ p => caught hf pure σ.apart (fun _ => t₀) r' p (exists_peaks pure σ.apart cT hφ)
  have oe := label_op he (w := fun _ => t) l
  have of := label_op hf (w := fun _ => t) l'
  have op : ToricFrameIntegralForm Y _ _ (e + f) := ⟨oe.1.add of.1, oe.source, oe.target, (oe.ae.and of.ae).mono fun _ m => (Bop.lattice_add_le ..).trans (sup_le m.1 m.2)⟩
  have unit : Y.gauss.length 0 1 (e + f) = 1 := (Y.gauss.mean.congr_ae (g := fun _ => 1) <| by
    filter_upwards [label_values he, label_values hf, op.ae] with y u v i
    have key {a b : Bop K} (u : a.lattice = ball 0) (v : b.lattice ≤ ball 1) : ball 0 ≤ (a + b).lattice ⊔ ball 1 := by
      grw [← u, ← v]; simpa using Bop.lattice_add_le (a + b) (-b)
    rw [lenIn, inf_eq_left.2 i, ← len_sup, le_antisymm (sup_le i (ball_le_ball zero_le_one)) (by
      by_cases m : y ∈ A; exacts [key (u.1 m) (v.2 (not_not.2 m)), add_comm f e ▸ key (v.1 m) (u.2 m)])]; simp [len_ball_ball]).trans (mean_const ..)
  have wt (t) : std n (fun _ => t) = SteinbergForms.Tame.wt n t := by simpa [SteinbergForms.Tame.wt, Pi.smul_def] using map_smul (std n) t 1
  refine separates_of_ratio fun ε p => ?_
  obtain ⟨g, g₀, 𝓣, thin, _, atom⟩ := atom ε p
  obtain ⟨η, q, atom⟩ := atom one_pos one
  replace atom := atom (e + f) ⟨by convert op.integral; rw [← wt, ← map_sub]; rfl, by linarith⟩ op.off
  refine ⟨min g 1, ⟨by positivity, inf_le_right⟩, fun η q => ?_⟩
  obtain ⟨ψ, atom, X, Z, exc, fit, ne, le⟩ := (atom.and (thin ((X (η / 4) (by positivity)).and ((Z (η / 4) (by positivity)).and ((eventually_excess_top_kernel_eq F σ.ample).and ((F.thin_fits σ.ample).and
    (Cell.thin_ne_zero.and ((Cell.tendsto_area_thin.const_mul F.degree).eventually_le_const (u := 1) (by simp))))))))).exists
  have ν₀ : 0 < ν F ψ := mul_pos F.degree_pos (Cell.area_pos.2 ne)
  obtain ⟨B, mem, near⟩ := exists_near_kern F σ.ample fit (show 0 < η / 4 * ν F ψ by positivity)
  have := (Fam.mk (σ.reads ψ) (σ.on_Z ψ)).old
  obtain ⟨I, i, u, err⟩ := exists_ideal (w := Y.gauss.mean) cT (σ.on_Z ψ) (FunctionFieldWithConstants.perm _ σ.g mem) (move_le_ball (g := σ.g).2 oe.le_ball) (r := ν F ψ)
    (fun y => by simpa [Side.Z, excess_of_ge₂] using exc y) le (show 0 < η / 4 * ν F ψ by positivity) (by simpa [Side.Z] using near)
  simp only [Side.Z, ← move_sub, dep_move] at err
  let d (a y) := dep 1 (img Y (std n 1) _ a) (sub (kern F (std n fun _ => t) ψ y))
  have z (B : Set _) (a y) : 0 ≤ B.indicator (d a) y := Set.indicator_nonneg (fun _ _ => dep_nonneg ..) _
  refine ⟨_, ⟨ν₀, le⟩, I, i, u, _, fun y => |dep 1 (I y) ⊥ - d e y| + A.indicator (d f) y + Aᶜ.indicator (d e) y, atom,
    fun y => add_nonneg (add_nonneg (abs_nonneg _) (z ..)) (z ..), by fun_prop, by rw [Weight.map_add, Weight.map_add]; linarith, fun y m => ⟨fun a => ?_, fun a => ?_⟩⟩
  · have k : g * ν F ψ ≤ d e y + d f y := by
      refine (not_lt.1 m).trans (le_trans ?_ ((dep_mono (show img Y _ _ (e + f) ≤ _ by rw [img, oe.1.act_add of.1]; exact act_add_le ..) le_rfl).trans (dep_sup_le oe.le_ball of.le_ball _)))
      refine le_trans ?_ (dep_kern F op.le_lat ψ y).ge
      rw [img_eq op.1, show std n 1 = _ from wt 1, wt]; rfl
    beta_reduce; grw [inf_le_left, Set.indicator_of_mem a]; linarith [neg_abs_le (dep 1 (I y) ⊥ - d e y), z Aᶜ e y]
  beta_reduce; rw [Set.indicator_of_mem (s := Aᶜ) a]; linarith [le_abs_self (dep 1 (I y) ⊥ - d e y), z A f y]

end SteinbergForms.Canonical.Labels
