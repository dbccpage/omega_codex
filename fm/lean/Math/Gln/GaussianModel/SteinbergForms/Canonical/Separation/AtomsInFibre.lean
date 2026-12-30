import Gln.GaussianModel.SteinbergForms.Canonical.Separation.EquivariantTypeDichotomy
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.TwinSeparation
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.SingleFibre
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.LimitFrames
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Defs02

noncomputable section
namespace SteinbergForms.Canonical.Labels
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling PairedFactors FunctionFieldWithConstants
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)
open Cover (Framed)
open Cover.Lengths (Reads value)
open Cover.Points (toric above productValuationModule ray std_toric)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)
open SteinbergForms.Tame (wt)

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι]

theorem tendsto_of_constant {𝓐 : FunctionFieldWithConstants K P} {w : Weight P} [w.IsMean] (h : 𝓐.Constant w) {A : P → K.Sub ι} (a : (𝓐.closure w).Mem A) {M} (i : M ≤ ball 0) :
    Tendsto (fun y => dep 1 M (sub (A y))) w.ae (𝓝 (w fun y => dep 1 M (sub (A y)))) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 ((w.eq_zero_iff (f := fun y => |dep 1 M (sub (A y)) - w _|) fun _ => abs_nonneg _).1
    (le_antisymm (le_of_forall_pos_le_add fun ε p => ?_) (w.nonneg fun _ => abs_nonneg _)))
  obtain ⟨B, b, l⟩ := a.2 (ε / 4) (by positivity)
  obtain ⟨c, t⟩ := h _ ⟨ι, ‹_›, B, b, 1, one_pos, M, i, ⊥, bot_le, rfl⟩
  have k : (w fun y => |dep 1 M (sub (A y)) - c|) ≤ ε / 2 := by
    refine (w.mono_ae (g := fun y => dist (B y) (A y) + ε / 4) ((t.eventually (eventually_abs_sub_lt c (show 0 < ε / 4 by positivity))).mono fun y k => ?_)).trans (by simp; linarith)
    rw [bot_sup_eq, abs_lt] at k; rw [abs_le, dist_eq_excess_add_excess]
    constructor <;> linarith [dep_sub_le zero_le_one M (A y) (B y), dep_sub_le zero_le_one M (B y) (A y), exc_nonneg (A y) (B y), exc_nonneg (B y) (A y)]
  have := w.abs_sub_le (f := fun y => dep 1 M (sub (A y))) (g := fun _ => c)
  rw [mean_const, abs_sub_comm] at this
  exact (w.mono fun y => abs_sub_le (dep 1 M (sub (A y))) c (w _)).trans (by rw [Weight.map_add, mean_const]; linarith)

variable [SteinbergRankThree.Datum] {n N : ℕ} [n.AtLeastTwo] {G : DimGroup}

section
variable {Y : Fibre n K} [MulAction G P] {V : Variety K G P} {pt : Y.Pt → P} (F : Framed Y V pt) {b θ : ℝ} {e : Fin N → Y.Pt → Bop K}

structure Bumps (b θ : ℝ) (e : Fin N → Y.Pt → Bop K) : Prop where
  integral (k) : Y.gauss.Integral (wt n b) (e k)
  off (k) : Off Y.sites (e k)
  disjoint : Pairwise fun k l => ∀ᶠ y in Y.gauss.mean.ae, (e k y * e l y).lattice ≤ ball θ

theorem Bumps.op (h : Bumps b θ e) {s t} (k : s + b = t) (i) : ToricFrameIntegralForm Y (wt n s) (wt n t) (e i) :=
  ⟨.of_mem (h.1 i).1 (h.2 i) (by simp [← k]), Side.narrow_toric s, Side.narrow_toric t, by
    simpa only [show Y.gauss.height (wt n b) = 0 from height_toric (Side.narrow_toric b), sub_self] using (Y.gauss.vanishes_iff_ae (h.1 i).1).1 (h.1 i).vanishes⟩

theorem Bumps.square (h : Bumps b θ e) (i) : ToricFrameIntegralForm Y (wt n 1) (wt n (1 + 2 * b)) (e i * e i) :=
  have u := h.op (s := 1) rfl i; have v := h.op (show 1 + b + b = 1 + 2 * b by ring) i; ⟨v.1.mul u.1, u.source, v.target, u.ae.mono fun _ k => lattice_mul k k⟩

theorem Bumps.sum_le (h : Bumps b θ e) (p : 0 < b) (z : 0 ≤ θ) (ψ y) (s : Finset _) :
    ∑ k ∈ s, dep θ (img Y (wt n 1) _ (e k * e k)) (sub (kern F (wt n (1 + 2 * b)) ψ y)) ≤ θ * exc ⊤ (kern F (wt n (1 + b)) ψ y) := by
  have u := h.op (s := 1) rfl
  have v := h.op (show 1 + b + b = 1 + 2 * b by ring)
  grw [← dep_ball z, ← Finset.sup_le (s := s) fun i _ => (u i).le_ball]
  induction s using Finset.cons_induction with
  | empty => simp [dep_nonneg]
  | cons i s m k =>
    rw [Finset.sup_cons, dep_split le_sup_right (Finset.sup_le fun j _ => (u j).le_ball), Finset.sum_cons, ← act_img (v i).1 (u i).1]
    refine add_le_add (le_trans (dep_sup_ball.ge.trans (dep_mono le_rfl ?_)) ((dep_image_le (v i).le_ball (u i).le_ball).trans (dep_mono le_sup_left le_rfl))) k
    rw [act_sup, act_sub]
    refine sup_le_sup (act_le_iff.2 (Finset.sup_le fun j l => act_le_iff.1 ?_))
      (sub.mono (image_kern F (v i).1 (Filling.Divisor.ample_std.smul (t := 1 + b) (by positivity)) (Filling.Divisor.ample_std.smul (t := 1 + 2 * b) (by positivity)) ψ y))
    have a := (v i).1.mul (u j).1
    grw [act_img (v i).1 (u j).1, img_eq a, ← Y.gauss_lattice, Y.gauss.act_le (t := θ) ((Y.gauss.vanishes_iff_ae a.1).2 ?_) a.2, Y.gauss_lattice, lat_le_ball]
    · simp
    rw [height_toric (sub_mem (v i).target (u j).source), sub_zero]; exact h.3 (ne_of_mem_of_not_mem l m).symm

theorem exists_maps_dep_eq {D : Filling.Divisor n} (a : D.Ample) {M : Fin N → _} (i : ∀ k, M k ≤ lat (Y.frame D)) : ∃ (R : Frame K G P) (f : _ → K.Map Unit Unit),
    (R ∈ V.full.frames ∧ Cover.Algebraic Y pt R ∧ R.width = F.width (deg D) ∧ R.unit = F.degree / Y.dim D) ∧
      ∀ k, (f k).act (ball 0) ≤ ball 0 ∧ ∀ θ ψ y, Y.dim D * dep θ ((f k).act (ball 0)) (sub (R.K (pt y) ψ)) = dep θ (M k) (sub (kern F D ψ y)) := by
  choose S _ c o using fun k => Lies.exists_countable (show Lies .univ (M k) by simp)
  obtain ⟨p, R, φ, is, -, off, -, -, onto, -, back, rank, int, fix⟩ := exists_unpack F a Set.countable_empty (Set.countable_iUnion c) (by simp)
  have l (k) : M k ⊓ (sub p.Q).pow _ ≤ lat (Y.frame D ⊓ p.Q.pow _) := by grw [i, ← lat_inf_sub]; simp
  have j (k) := (act_mono _ ((l k).trans (lat_le_ball _))).trans int
  choose f _ _ _ _ _ e using fun k => Canonical.exists_basis Unit (j k).within (by simp [rk_le_one]) Set.countable_empty (by simp)
  refine ⟨R, f, ⟨is.mem, is.algebraic a, is.width, by rw [is.unit, eq_inv_of_mul_eq_one_right rank]; rfl⟩, fun k => ⟨e k ▸ j k, fun θ ψ y => ?_⟩⟩
  have := Lies.compl (o k) (Set.disjoint_iUnion_left.1 off k).symm; have := p.on_Q; have := p.disjoint; have := on_kern F D ψ y; have := F.on D (pt y) ψ
  rw [← one_mul (dep θ (M k) _), ← rank, mul_assoc, e]
  refine congrArg _ (le_antisymm ?_ ((dep_inf_pow p.on_Q).ge.trans (le_trans (dep_mono (fun x m => ?_) ?_) (dep_image_le (onto.trans_le (lat_le_ball _)) (j k)))))
  · grw [is.K, Cover.MultipliedEmbedding.app, ← act_sub, dep_image_le int ((l k).trans (lat_le_ball _)), dep_kern F (i k), dep_eq ((l k).trans (lat_le_ball _)),
      ← SteinbergRankThree.len_inf_pow (S := p.sitesᶜ) (Q := p.Q) ‹_› (by have := Y.on_frame D; sites) (by have := i k; within) (by simpa),
      ← len_inf_of_le (Z := twist θ _ ⊔ _) inf_le_right, ← lat_smul (Y := twist θ _ ⊔ _) (by have := Y.on_frame D; sites), smul_sup_eq (by have := Y.on_frame D; sites)]
    refine len_mono_right _ (sup_le_sup (by grw [smul_le_self (lat_le_ball _) (by have := Y.on_frame D; sites), lat_le_ball]; simp) (by simp)) ?_
    have := Y.on_frame D
    exact ((l k).trans_within (by rw [smul_twist, lat_smul_lat]; within)).trans_le le_sup_left
  · exact (mem_act _).2 ⟨_, (mem_act _).2 ⟨x, m, rfl⟩, fix x (l k m)⟩
  grw [act_sub, is.K, back _ (F.le ..), le_kern]

end

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V} {Φ : Width →L[ℝ] Width}
  (μ : 𝒴.Maps G Φ) (L : 𝒴.Limit)

def _root_.SteinbergForms.Canonical.Sequence.Atoms (F : ∀ i, Framed (𝒴.Y i) (μ.X i) (μ.pt i)) : Prop :=
  ∃ g > 0, ∀ N, ∃ b > 0, ∃ᶠ ψ : Cell G in G.thin, ∃ m > 0, ∀ᶠ i in 𝒰, letI Y := 𝒴.Y i; ∃ e : Fin N → _, Bumps b (M i) e ∧ ∀ k, m ≤ Y.gauss.mean.prob {y | g * ψ.area * M i ≤
    len ((Y.act (wt n 1) (wt n (1 + 2 * b)) (e k * e k)).act (lat (Y.frame _))) (twist (M i) (lat (Y.frame _)) ⊔ sub ((F i).Z _ (μ.pt i y) ψ))}

include 𝒴 in
theorem tendsto_dep {a : ∀ i, (K i).Map Unit Unit} {b} (t : Filling.Tends V a b) (h : ∀ i, (a i).act (ball 0) ≤ ball 0) (k : b.act (ball 0) ≤ ball 0) (X) :
    Tendsto (fun i => dep (M i) ((a i).act (ball 0)) (sub ((X : ∀ i, (K i).Sub Unit) i)) / M i) 𝒰 (𝓝 (dep 1 (b.act (ball 0)) (sub (V.lim X)))) := by
  have := 𝒴.countable
  choose c idem range e using fun i => exists_projector (X i)
  obtain ⟨d, u, int⟩ := Filling.Tame.exists_integral (V := V) (.of_forall 𝒴.scaled.pos) inferInstance (.of_forall fun i => (e i).trans_le (lat_le_ball _))
  obtain ⟨s, r⟩ := u.range_eq .one fun i x => congr($(idem i) x)
  have key {K : Lin} [Tensor K] [ValuedField K] {N : K.Mod Unit} {θ} (p : 0 < θ) (i : N ≤ ball 0) (X) : len N (lat X ⊔ ball θ) = dep θ N (sub X) := by
    rw [sup_comm, lat, ← sup_inf_assoc_of_le _ (ball_le_ball p.le), len_inf_of_le i, dep_eq i]
  simpa only [e, (Map.Splits.mk int (by simp) s).onto, ← r, range, one_mul, key one_pos k, key (𝒴.scaled.pos _) (h _)] using t.tendsto_len_sup 𝒴.scaled u 1

theorem frequently_of_prob {S : ∀ i, Set (𝒴.Y i).Pt} {m} (p : 0 < m) (h : ∀ᶠ i in 𝒰, m ≤ (𝒴.Y i).gauss.mean.prob (S i)) : ∃ᶠ x in L.gauss.mean.ae, ∀ᶠ i in 𝒰, L.pt x i ∈ S i := by
  have := ge_of_tendsto (Weight.tendsto_prob_ulim_eventually (𝒰 := 𝒰) (w := (𝒴.Y · |>.gauss.mean)) fun i y => y ∈ S i) h
  rw [← L.mean_eq, Weight.prob_map] at this
  exact L.gauss.mean.frequently_iff.2 (p.trans_le this)

theorem not_constant {𝓐 : FunctionFieldWithConstants V.K L.Pt} {F} (h : 𝒴.Atoms μ F) (inv : ∀ i w, (F i).width (Φ w) = w)
    (mem : ∀ {R ψ}, (μ.target L).V.Fits R ψ → (𝓐.closure L.gauss.mean).Mem (R.K · ψ)) : ¬𝓐.Constant L.gauss.mean := fun const => by
  have := 𝒴.countable
  obtain ⟨κ, degree⟩ : ∃ κ, ∀ i, (F i).degree = κ := ⟨𝒴.unit * (std n (Φ 1)).volume, fun i => by
    simpa [inv, DimGroup.vol, (𝒴.Y i).rk_frame, 𝒴.unit_eq] using ((F i).rk_frame (D := std n (Φ 1)) fun k => by simpa using! (F i).pull_pos (inv i) (fun _ => one_pos) k).symm⟩
  obtain ⟨g, p, h⟩ := h
  obtain ⟨N, big⟩ := exists_nat_gt (κ / g)
  obtain ⟨b, q, h⟩ := h N
  have onto := LinearMap.injective_iff_surjective (f := Φ.1).1 (Function.LeftInverse.injective (inv 𝒰.1.nonempty_of_neBot.some))
  obtain ⟨⟨v, mid⟩, w, top⟩ : (∃ v, Φ v = deg (wt n (1 + b))) ∧ ∃ w, Φ w = deg (wt n (1 + 2 * b)) := ⟨onto _, onto _⟩
  have amp {t : ℝ} (p : 0 < t := by positivity) : (wt n t).Ample := Filling.Divisor.ample_std.smul p
  obtain ⟨i₀⟩ := 𝒰.1.nonempty_of_neBot
  obtain ⟨ψ, ⟨m, z, h⟩, ne, fit, fit'⟩ := (h.and_eventually (Cell.thin_ne_zero.and (((F i₀).thin_fits (amp (t := 1 + b))).and ((F i₀).thin_fits (amp (t := 1 + 2 * b)))))).exists
  obtain ⟨e, h⟩ := (@Filter.skolem I (fun i => {e : Fin N → (𝒴.Y i).Pt → _ // Bumps b (M i) e}) (fun _ => ⟨0, fun _ => .zero, by simp, fun _ => by simp⟩) _ 𝒰).1
    (h.mono fun _ ⟨e, k, h⟩ => Subtype.exists'.1 ⟨e, k, h⟩)
  choose R f is tests using fun i => exists_maps_dep_eq (F i) amp fun k => ((e i).2.square k).le_lat
  obtain ⟨Z, lim, width, -⟩ := μ.exists_isLim L (T := R) (w := w) (r := κ / 𝒴.dim (wt n (1 + 2 * b))) (Set.countable_iUnion (R · |>.countable)) fun i =>
    ⟨(is i).1, (is i).2.1, by rw [(is i).2.2.1, ← top, inv], by rw [(is i).2.2.2, degree, 𝒴.dim_eq], Set.subset_iUnion (R · |>.sites) i⟩
  choose a t int using fun k => Filling.Tame.exists_integral (V := V) (.of_forall 𝒴.scaled.pos) inferInstance (.of_forall (tests · k |>.1))
  have T (k) := (tendsto_of_constant const (@mem Z ψ ⟨⟨_, lim⟩, by simpa only [μ.nhd_eq] using fit.small, by simpa only [width, ← top, inv, μ.bound_eq] using fit'.wide⟩) (int k)).const_mul (𝒴.dim (wt n (1 + 2 * b)) : ℝ)
  have U (k x) := ((tendsto_dep (𝒴 := 𝒴) (t k) (tests · k |>.1) (int k) fun i => (R i).K (μ.pt i (L.pt x i)) ψ).const_mul (𝒴.dim (wt n (1 + 2 * b)) : ℝ)).congr
    fun i => show _ = dep (M i) (img _ (wt n 1) _ ((e i).1 k * (e i).1 k)) (sub (kern (F i) (wt n (1 + 2 * b)) ψ (L.pt x i))) / M i by rw [← (tests i k).2, mul_div, ← 𝒴.dim_eq i]
  simp only [lim.K] at U
  have upper := le_of_tendsto' (tendsto_finsetSum .univ fun k _ => T k) fun x => le_of_tendsto' (b := κ * ψ.area) (tendsto_finsetSum .univ fun k _ => U k x) fun i => by
    rw [← Finset.sum_div, div_le_iff₀' (𝒴.scaled.pos i), ← degree i, ← (F i).excess_frame_Z_eq_degree_mul_area (D := wt n (1 + b))
      ⟨amp, by simpa only [μ.nhd_eq] using fit.small, by simpa only [← mid, inv, μ.bound_eq] using fit.wide⟩ (μ.pt i (L.pt x i)), excess_range₂]
    exact (e i).2.sum_le (F i) q (𝒴.scaled.pos i).le ..
  refine upper.not_gt (lt_of_lt_of_le (by simpa [← mul_assoc] using mul_lt_mul_of_pos_right ((div_lt_iff₀ p).1 big) (Cell.area_pos.2 ne))
    (Finset.card_nsmul_le_sum _ _ (g * ψ.area) fun k _ => isClosed_Ici.mem_of_frequently_of_tendsto ?_ (T k)))
  refine (frequently_of_prob L z (h.mono fun _ h => h k)).mono fun x l => ge_of_tendsto (U k x) (l.mono fun i l => ?_)
  rwa [le_div_iff₀ (𝒴.scaled.pos i), dep_kern _ ((e i).2.square k).le_lat, img_eq ((e i).2.square k).1]

end SteinbergForms.Canonical.Labels
