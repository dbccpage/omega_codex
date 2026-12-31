import Gln.GaussianModel.SteinbergForms.Variety.Generic.Filter
import Gln.GaussianModel.Foundations.Classes.NormalForm
noncomputable section
namespace SteinbergForms.Variety
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  (S : Variety Ω G P) {T : ι → Frame Ω G P} {ψ : ι → Cell G}

instance generic_neBot : S.generic.NeBot := forall_mem_nonempty_iff_neBot.1 fun s h => by
  have := S.nonempty
  obtain ⟨f, -, ε, p, h⟩ := S.exists_isMeet h
  exact (exists_lt_of_ciInf_lt (lt_add_of_pos_right _ p)).imp h

theorem tendsto_rk_inf (w : ∀ i, S.Wide (T i) (ψ i)) (X) :
    Tendsto (fun x => rk (Frame.block T ψ x ⊓ X)) S.generic (𝓝 (⨅ x, rk (Frame.block T ψ x ⊓ X))) := (S.isMeet_block w X).tendsto

theorem rk_diagonals_inf (w : ∀ i, S.Wide (T i) (ψ i)) : ∃ C, ∀ T₀ ∈ S.frames, (∀ i, Disjoint T₀.sites (T i).sites) → ∀ X, On T₀.sitesᶜ X →
    (⨅ x, rk (Frame.block T ψ x ⊓ X)) - rk (T₀.diagonals T ψ ⊓ X) / rk T₀.space ∈ Set.Icc 0 (C / T₀.width.least) := by
  obtain ⟨κ, _, L, φ, u, f, e, k⟩ := S.exists_fitting_block w
  obtain ⟨C, h⟩ := S.le_rk_diagonals_inf f
  refine ⟨C, fun T₀ m d X o => ⟨?_, ?_⟩⟩
  · rw [sub_nonneg, div_le_iff₀ T₀.rk_pos]
    exact S.rk_diagonals_inf_le_of_frequently m d o fun ε p => ((S.tendsto_rk_inf w X).eventually_le_const (lt_add_of_pos_right _ p)).frequently
  · rw [sub_le_comm, le_div_iff₀ T₀.rk_pos, (k T₀ d).2]
    exact h T₀ m (k T₀ d).1 _ ((On _).map o) _ fun x => (ciInf_le (S.isMeet_block w X).bddBelow x).trans_eq (e x X)

theorem tendsto_smul_generic (g : G) : Tendsto (g • ·) S.generic S.generic := fun s h => by
  obtain ⟨_, ⟨n, T, ψ, X, f, rfl⟩, ε, p, h⟩ := S.exists_isMeet h
  have t := S.tendsto_rk_inf (T := T) (ψ := fun i => (ψ i).about g) (fun i => ⟨(f i).mem, by simpa using (f i).wide⟩) X
  simp only [Frame.block, ← Frame.K_smul] at t h
  rw [(MulAction.surjective g).iInf_comp fun x => rk (Lin.Sub.pi (fun i => (T i).K x (ψ i)) ⊓ X)] at t
  exact (t.eventually_lt_const (lt_add_of_pos_right _ p)).mono fun x => h _

theorem tendsto_excess₂ (f : ∀ i, S.Fits (T i) (ψ i)) (X) :
    Tendsto (fun x => exc (Frame.block T ψ x) X) S.generic (𝓝 (⨆ x, exc (Frame.block T ψ x) X)) := by
  have n := S.nonempty
  have a := S.isMeet_block (fun i => (f i).toWide) X
  obtain ⟨c, e⟩ : ∃ c, ∀ x, rk (Frame.block T ψ x) = c := ⟨_, fun x => S.rk_block_eq f x n.some⟩
  simp only [excess_eq_rank_sub_rank_inf₂, e]
  rw [← Antitone.map_ciInf_of_continuousAt (f := (c - ·)) (by fun_prop) (fun _ _ l => sub_le_sub_left l c) a.bddBelow]
  exact a.tendsto.const_sub c

theorem abs_diagonals (f : ∀ i, S.Fits (T i) (ψ i)) : ∃ C, ∀ T₀ ∈ S.frames, (∀ i, Disjoint T₀.sites (T i).sites) → ∀ X, On T₀.sitesᶜ X →
    |exc (T₀.diagonals T ψ) X / rk T₀.space - ⨆ x, exc (Frame.block T ψ x) X| ≤ C / T₀.width.least := by
  have w i := (f i).toWide
  refine (S.rk_diagonals_inf w).imp fun C h T₀ m d X o => ?_
  have a := h T₀ m d X o
  have b := h T₀ m d ⊤ (On _).top
  rw [inf_top_eq (T₀.diagonals T ψ)] at b
  rw [tendsto_nhds_unique (S.tendsto_excess₂ f X) (((S.tendsto_rk_inf w ⊤).sub (S.tendsto_rk_inf w X)).congr fun x => by simp [excess_eq_rank_sub_rank_inf₂]),
    excess_eq_rank_sub_rank_inf₂, sub_div, abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem exists_generic_list {T} (m : T ∈ S.frames) {s : Set P} (h : s ∈ S.generic) {t : Set (Cell G)} (k : t ∈ G.thin) {ε : ℝ} (p : 0 < ε) :
    ∃ (n : ℕ) (x : Fin n → P) (α : Fin n → Cell G), (∀ j, x j ∈ s ∧ α j ∈ t) ∧ ∑ j, (α j).area ≤ G.vol T.width + ε ∧
      rk (T.space ⊓ univ.inf fun j => T.K (x j) (α j)) ≤ ε := S.exists_generic_tiles m (Eventually.frequently h) k p

theorem excess_special_le {s : Set P} (h : s ∈ S.generic) :
    ∃ C, ∀ᶠ α in G.thin, ∀ T ∈ S.frames, exc T.space (⨅ x ∉ s, T.K x α) ≤ C / T.width.least * rk T.space := by
  obtain ⟨_, ⟨n, L, ψ, X, f, rfl⟩, ε, p, h⟩ := S.exists_isMeet h
  have w i := (f i).toWide
  obtain ⟨C, lo⟩ := S.le_rk_diagonals_special f (half_pos p)
  obtain ⟨_, hi⟩ := S.rk_diagonals_inf w
  obtain ⟨A, c, o, l⟩ := Site.exists_large ((eventually_on X).and (eventually_all.2 fun i => Site.eventually_subset (L i).countable))
  refine ⟨C / (ε / 2), lo.mono fun α lo => ?_⟩
  suffices k : ∀ T ∈ S.frames, Disjoint T.sites A → exc T.space (⨅ x ∉ s, T.K x α) ≤ C / (ε / 2) / T.width.least * rk T.space by
    intro T m
    obtain ⟨u, d⟩ := Site.exists_disjoint T.countable c
    rw [← (perm u).excess_hom_eq]; simpa using k _ (S.move_mem m u) d.symm
  intro T m d
  have D i := d.mono_right (l i)
  replace lo := lo T m D X (On.compl o d) _ (ciInf_le (S.isMeet_block w X).bddBelow)
  replace hi := (div_le_iff₀ T.rk_pos).1 (sub_nonneg.1 (hi T m D X (On.compl o d)).1)
  have := excess_mono₃ (le_refl T.space) (biInf_mono (f := fun x => T.K x α) (p := (· ∉ s))
    (q := fun x => (⨅ y, rk (Frame.block L ψ y ⊓ X)) + 2 * (ε / 2) ≤ rk (Frame.block L ψ x ⊓ X)) fun x k => by linarith [not_lt.1 (mt (h x) k)])
  rw [div_right_comm, div_mul_eq_mul_div, le_div_iff₀' (half_pos p)]
  grw [this]; linarith

theorem ncard_special_le {s : Set P} (h : s ∈ S.generic) : ∀ᶠ α in G.thin, ∀ δ > 0, ∃ w, ∀ T ∈ S.frames, w ≤ T.width.least → ∀ (n : ℕ) (x : Fin n → P),
    T.unit * (n * α.area) ≤ exc T.space (univ.inf fun j => T.K (x j) α) → {j | x j ∉ s}.ncard ≤ δ * G.vol T.width := by
  classical
  obtain ⟨C, h⟩ := S.excess_special_le h
  filter_upwards [h, Cell.thin_ne_zero] with α h z δ p
  replace z := Cell.area_pos.2 z
  refine ⟨C / (δ * α.area), fun T m w n x l => ?_⟩
  have u := T.unit_pos
  have w₀ := T.width_pos.least
  have v := G.vol_pos T.width_pos
  specialize h T m
  rw [T.rk_space] at h
  grw [(div_le_iff₀ (by positivity)).1 w] at h
  rw [mul_div_cancel_left₀ _ w₀.ne'] at h
  set Q := ⨅ x ∉ s, T.K x α
  have a j : exc (T.space ⊓ Q) (T.K (x j) α) ≤ T.unit * α.area * (1 - if x j ∉ s then 1 else 0) := by
    by_cases k : x j ∈ s
    · simpa [k] using (excess_mono₃ (inf_le_left (b := Q)) le_rfl).trans (T.excess_space_le₂ (x j) α)
    · rw [excess_eq_zero₂.2 (inf_le_right.trans (iInf₂_le (x j) k))]; simp [k]
  replace a := excess_iInf_le_sum a (hasSum_fintype _)
  rw [← inf_univ_eq_iInf, ← mul_sum, sum_sub_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_one] at a
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← mul_le_mul_iff_right₀ (mul_pos u z)]
  linarith [excess_triangle₄ T.space (T.space ⊓ Q) (univ.inf fun j => T.K (x j) α), excess_inf_le₂ T.space T.space Q, excess_self₃ T.space]

private theorem excess_relImage_eq (R : Ω.Sub (ι ⊕ κ)) (A X) : exc (R.relImage A) X = rk (R.relImage A) - rk ((R ⊓ X.comap .snd).relImage A) := by
  rw [excess_eq_rank_sub_rank_inf₂, show R.relImage A ⊓ X = (R ⊓ X.comap .snd).relImage A by ext; simp; tauto]

omit [Complete Ω] in
private theorem rk_relImage_inf {R : Ω.Sub (ι ⊕ κ)} {A} {Q : Ω.Sub Unit} (l : A ≤ Q.pow ι) (i : Indep R Q) :
    rk (R.relImage A ⊓ Q.pow κ) = rk (A ⊓ R.map .fst) - rk (A ⊓ R.comap .inl) + rk (R.comap .inr) * rk Q := by
  have r x y : (Q.pow (ι ⊕ κ)).Rel x y ↔ x ∈ Q.pow ι ∧ y ∈ Q.pow κ := by simp [Lin.Sub.Rel]
  have a : R.relImage A ⊓ Q.pow κ = (R ⊓ Q.pow _).relImage A := by
    ext y; simp only [Lin.Sub.mem_inf, mem_relImage, rel_inf, r]
    exact ⟨fun ⟨⟨x, a, b⟩, c⟩ => ⟨x, a, b, l a, c⟩, fun ⟨x, a, b, _, c⟩ => ⟨⟨x, a, b⟩, c⟩⟩
  have b : (Q.pow (ι ⊕ κ)).comap .inl = Q.pow ι := by ext; simp
  have c : (Q.pow (ι ⊕ κ)).comap .inr = Q.pow κ := by ext; simp
  have d Y : A ⊓ (Y ⊓ Q.pow ι) = A ⊓ Y := by rw [← inf_assoc, inf_right_comm, inf_eq_left.2 l]
  rw [a, rk_relImage, map_inf_pow i, Lin.Sub.comap_inf, Lin.Sub.comap_inf, b, c, d, d, rk_inf_pow (.of_apart ((Apart Q).comap i.apart))]

private theorem tendsto_rk_relImage (w : ∀ i, S.Wide (T i) (ψ i)) (R : Ω.Sub (ι × Unit ⊕ κ)) :
    Tendsto (fun x => rk (R.relImage (Frame.block T ψ x))) S.generic
      (𝓝 ((⨅ x, rk (Frame.block T ψ x ⊓ R.map .fst)) - (⨅ x, rk (Frame.block T ψ x ⊓ R.comap .inl)) + rk (R.comap .inr))) := by
  simp only [rk_relImage]; exact ((S.tendsto_rk_inf w _).sub (S.tendsto_rk_inf w _)).add_const _

theorem exists_tendsto_relImage (w : ∀ i, S.Wide (T i) (ψ i)) (R : Ω.Sub (ι × Unit ⊕ κ)) (X) :
    ∃ r, Tendsto (fun x => exc (R.relImage (Frame.block T ψ x)) X) S.generic (𝓝 r) := by
  simp only [excess_relImage_eq]; exact ⟨_, (tendsto_rk_relImage S w _).sub (tendsto_rk_relImage S w _)⟩

theorem abs_relImage (w : ∀ i, S.Wide (T i) (ψ i)) : ∃ C, ∀ T₀ ∈ S.frames, (∀ i, Disjoint T₀.sites (T i).sites) →
    ∀ {κ : Type} [Finite κ] (R : Ω.Sub (ι × Unit ⊕ κ)) (X r), On T₀.sitesᶜ R → On T₀.sitesᶜ X →
      Tendsto (fun x => exc (R.relImage (Frame.block T ψ x)) X) S.generic (𝓝 r) →
        |exc (R.relImage (T₀.diagonals T ψ) ⊓ T₀.space.pow κ) X / rk T₀.space - r| ≤ C / T₀.width.least := by
  obtain ⟨C, h⟩ := S.rk_diagonals_inf w
  refine ⟨2 * C, fun T₀ m d κ _ R X r o x t => ?_⟩
  have key {R : Ω.Sub (ι × Unit ⊕ κ)} (o : On T₀.sitesᶜ R) : ∃ r, Tendsto (fun x => rk (R.relImage (Frame.block T ψ x))) S.generic (𝓝 r) ∧
      |rk (R.relImage (T₀.diagonals T ψ) ⊓ T₀.space.pow κ) / rk T₀.space - r| ≤ C / T₀.width.least := by
    refine ⟨_, tendsto_rk_relImage S w R, ?_⟩
    have a := h T₀ m d (R.map .fst) ((On _).map o)
    have b := h T₀ m d (R.comap .inl) ((On _).comap o)
    rw [rk_relImage_inf (T₀.diagonals_le_space T ψ) (On.indep_compl T₀.on_space o).symm, add_div, sub_div,
      mul_div_cancel_right₀ _ T₀.rk_pos.ne', abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  obtain ⟨a, ta, la⟩ := key o
  obtain ⟨b, tb, lb⟩ := key (R := R ⊓ X.comap .snd) ((On _).inf o ((On _).comap x))
  simp only [excess_relImage_eq] at t
  rw [tendsto_nhds_unique t (ta.sub tb), excess_eq_rank_sub_rank_inf₂, inf_right_comm, sub_div, mul_div_assoc,
    show R.relImage (T₀.diagonals T ψ) ⊓ X = (R ⊓ X.comap .snd).relImage (T₀.diagonals T ψ) by ext; simp; tauto]
  rw [abs_le] at *
  constructor <;> linarith [la.1, la.2, lb.1, lb.2]

section
variable {I : Type*} {T : I → Frame Ω G P} {ψ : I → Cell G} {k : Class Ω} (e : Expr k (fun _ : I => Unit) κ)

omit [Complete Ω] in
private theorem exists_relation : ∃ R : Ω.Sub (e.α × Unit ⊕ κ), (∀ {Z}, On Z e.K → On Z R) ∧
    ∀ A, e.eval (.id k) A = R.relImage (Lin.Sub.pi fun a => A (e.g a)) := by
  refine ⟨e.K.relComp (relOfMat (.pull (Equiv.sigmaEquivProd e.α Unit).symm.symm)), fun o => (On _).relComp o (On _).relOfMat, fun A => ?_⟩
  rw [relImage_relComp, relImage_relOfMat, ← reindex_eq_map]
  exact congrArg e.K.relImage (by ext; simp)

theorem exists_tendsto_eval (w : ∀ a, S.Wide (T (e.g a)) (ψ (e.g a))) (X) :
    ∃ r, Tendsto (fun x => exc (e.eval (.id k) fun i => (T i).K x (ψ i)) X) S.generic (𝓝 r) := by
  obtain ⟨R, -, h⟩ := exists_relation e
  simp only [h]; exact S.exists_tendsto_relImage w R X

theorem abs_eval (w : ∀ a, S.Wide (T (e.g a)) (ψ (e.g a))) : ∃ C, ∀ T₀ ∈ S.frames, (∀ a, Disjoint T₀.sites (T (e.g a)).sites) → On T₀.sitesᶜ e.K →
    ∀ X r, On T₀.sitesᶜ X → Tendsto (fun x => exc (e.eval (.id k) fun i => (T i).K x (ψ i)) X) S.generic (𝓝 r) →
      |exc ((e.eval (.id k) fun i => T₀.D (T i) (ψ i)) ⊓ T₀.space.pow κ) X / rk T₀.space - r| ≤ C / T₀.width.least := by
  obtain ⟨R, o, h⟩ := exists_relation e
  simp only [h]; exact (S.abs_relImage w).imp fun C h T₀ m d k X r => h T₀ m d R X r (o k)

variable (T ψ) in
theorem _root_.SteinbergForms.Frame.thin_eval_le {δ : ℝ} (p : 0 < δ) : ∀ᶠ α in G.thin, ∀ T₀ : Frame Ω G P, (∀ a, Disjoint T₀.sites (T (e.g a)).sites) →
    On T₀.sitesᶜ e.K → ∀ x, (e.eval (.id k) fun i => T₀.D (T i) (ψ i)) ≤ (e.eval (.id k) fun i => (T i).K x ((ψ i).lower δ)) ⊔ (T₀.K x α).pow κ := by
  obtain ⟨R, o, h⟩ := exists_relation e
  simp only [h]
  exact (eventually_all.2 fun a => thin_inGraphs (ψ (e.g a)) p).mono fun α i T₀ d k => T₀.relImage_diagonals_le d i (o k)

variable (T ψ) in
theorem _root_.SteinbergForms.Frame.eventually_dist_eval_lower {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x, dist (e.eval (.id k) fun i => (T i).K x ((ψ i).lower δ)) (e.eval (.id k) fun i => (T i).K x (ψ i)) ≤ ε := by
  obtain ⟨R, -, h⟩ := exists_relation e
  simp only [h]
  exact (Frame.eventually_dist_block_lower (fun a => T (e.g a)) (fun a => ψ (e.g a)) p).mono fun δ l x =>
    (dist_relImage ..).trans (by rw [dist_self, zero_add]; exact l x)

end
end SteinbergForms.Variety
