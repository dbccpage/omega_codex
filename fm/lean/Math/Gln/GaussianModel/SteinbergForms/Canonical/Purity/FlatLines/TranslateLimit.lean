import Gln.GaussianModel.SteinbergForms.Canonical.Purity.FlatLines.LongProduct
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.FlatLines.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.ChartsOnLimitFibres
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.CommonMarkedRing
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.BalancedLattice

namespace SteinbergForms.Canonical.Folding.Flats
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors Finset
open SteinbergRankThree (Bop)
open SteinbergForms.Sections (Covering onField_mem)
open SteinbergForms.Canonical.Map (point)
open scoped BigOperators

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P J J' : Type} [Fintype J] [Fintype J'] [Nonempty J] [Nonempty J']
  [MulAction G P] {S : Variety Ω G P} [S.Smooth] {v : S.Var} {B : Ω.Sub Unit} {g : J → G} {a w : Fin 2 → ℝ} {θ b γ δ ε : ℝ}
set_option linter.unusedSectionVars false

@[fun_prop] theorem bdd_expect {Q : Type} {f : J → Q → ℝ} (h : ∀ j, Bdd (f j)) : Bdd fun y => 𝔼 j, f j y := by simp only [expect_eq_sum_div_card]; fun_prop

theorem mean_expect_le {Q : Type} {μ : Weight Q} {f : J → Q → ℝ} (h : ∀ j, (μ fun y => |f j y|) ≤ ε) (bdd : ∀ j, Bdd (f j) := by fun_prop) : (μ fun y => |𝔼 j, f j y|) ≤ ε := by
  refine (μ.mono fun _ => abs_expect_le ..).trans (le_of_eq_of_le ?_ (expect_le univ_nonempty fun j _ => h j))
  simp only [expect_eq_sum_div_card, div_eq_inv_mul]; rw [Weight.const_mul, Weight.map_sum]

theorem abs_mean_le {Q : Type} {μ : Weight Q} {f : Q → ℝ} (_ : Bdd f) : |μ f| ≤ μ fun y => |f y| :=
  abs_le'.2 ⟨μ.mono fun _ => le_abs_self _, by rw [← neg_one_mul, ← Weight.const_mul]; exact μ.mono fun _ => by simpa using neg_le_abs _⟩

theorem mean_abs_le {Q : Type} {μ : Weight Q} {f g h : Q → ℝ} (a : (μ fun y => |f y - g y|) ≤ ε) (b : (μ fun y => |g y - h y|) ≤ δ)
    (_ : Bdd f := by fun_prop) (_ : Bdd g := by fun_prop) (_ : Bdd h := by fun_prop) : (μ fun y => |f y - h y|) ≤ ε + δ := by
  grw [← a, ← b, ← Weight.map_add]; exact μ.mono fun _ => abs_sub_le ..

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {C : Covering v Y} {c : (Fin 2 → Fin n) → Y.Pt → Bop K}

theorem loss_near {I : K.Mod Unit} {s : Bop K} (p : 0 < θ) (i : I ≤ ball 0) (j : s.lattice ≤ ball 0) (A) :
    |loss θ I A - (θ - len (I ⊔ s.lattice) (ball θ))| ≤ θ * slack θ s A := by
  have key (M N : K.Mod Unit) : dep θ (ball 0) (I ⊔ N) ≤ dep θ (ball 0) (I ⊔ M) + dep θ M N := by
    refine (dep_triangle p.le _ (I ⊔ M) _).trans (add_le_add le_rfl ((dep_inf_ball.ge.trans (dep_le_of_le (M' := M ⊓ ball 0) ?_ inf_le_right)).trans (dep_mono inf_le_left le_sup_right)))
    rw [sup_inf_assoc_of_le _ i]; order
  have l : s.lattice ≤ sub (Bop.val s).range := span_le_iff.1 (by simp [Bop.lattice])
  have a := loss_eq p.le (sup_le i j) ⊥
  have b := dep_split (θ := θ) l j ⊥
  have c := gap_le_dist (A := (Bop.val s).range) (B := A) p.le
  rw [show dep θ (sub (Bop.val s).range) ⊥ = θ * s.rank by rw [dep, sup_bot_eq]; exact len_lat_ball (Bop.val s).range p.le, show dep θ s.lattice ⊥ = lenIn 0 θ s by simp [dep, lenIn]] at b
  rw [dep_eq (sup_le i j), loss] at a
  simp only [show sub (⊥ : K.Sub Unit) = ⊥ by simp, sup_bot_eq, show exc (⊤ : K.Sub Unit) ⊥ = 1 by simp] at a b
  rw [slack, mul_add, mul_sub, mul_div_cancel₀ _ p.ne', abs_le, loss]; rw [gap] at c
  constructor <;> linarith [key (sub A) s.lattice, key s.lattice (sub A), dep_triangle p.le (sub A) (sub (Bop.val s).range) s.lattice,
    dep_mono (θ := θ) l (le_refl (sub A)), dep_nonneg θ (sub A) (sub (Bop.val s).range), dep_nonneg θ (sub (Bop.val s).range) (sub A), dep_nonneg θ (sub (Bop.val s).range) s.lattice]

theorem integral_move {Γ : Type} [Group Γ] (T : Y.Toric Γ) {D f} (h : Y.gauss.Integral D f) (x) : Y.gauss.Integral D fun y => f (T.move (x, 1) y) :=
  have m := (T.keeps x).mem h.1
  ⟨m, by simpa using Y.gauss.maximum (t := 0) m fun s => ((T.keeps x).length _ _ h.1).trans_le ((Y.gauss.vanishes_iff_length h.1).1 h.vanishes s).le⟩

@[simp] theorem height_corner (i) : Y.gauss.height (.corner a i) = 0 := by simp [Divisor.corner]

theorem ae_integral {D f} (h : Y.gauss.Integral D f) (z : Y.gauss.height D = 0 := by simp) : ∀ᶠ y in Y.gauss.mean.ae, (f y).lattice ≤ ball 0 := by
  simpa only [z, sub_zero] using! h.vanishes.ae

theorem Corners.move (h : Corners Y (point C · B) a w δ c) (m : v.field B) (x) :
    Corners Y (point C · (v.act (C.φ.act (x, 1))⁻¹ B)) a w δ fun i y => c i (C.T.move (x, 1) y) where
  integral i := integral_move C.T (h.1 i) x
  agree i := by
    have near := HodgeMetricFramesVote.Approx.val (𝓕 := C.φ.good) (sub_mem (Y.forms_mono le_sup_left (h.1 0).1) (Y.forms_mono le_sup_right (h.1 i).1))
    refine le_of_eq_of_le (.trans ?_ (near.mean_excess_move C.T (le := C.φ.ae_le rfl) (C.φ.approx (onField_mem C.hom m).1) (C.φ.tendsto (x, 1)))) (h.2 i)
    exact Weight.congr_ae _ ((C.φ.emb_move (x, 1) (onField_mem C.hom m).1).mono fun y k => by rw [k, ← (onField_mem C.hom m).2]; rfl)

variable (C) in
def Mixing (γ : ℝ) (g : J → G) : Prop := ∃ x : J → C.Γ, (∀ j, (C.φ.act (x j, 1))⁻¹ = g j) ∧ ∀ D, ∀ f ∈ Y.forms D, ∀ t ≥ 0,
  (Y.gauss.mean fun y => |𝔼 j, lenIn 0 t (f (C.T.move (x j, 1) y)) - Y.gauss.length 0 t f|) ≤ γ * t

theorem Mixing.mul (h : Mixing C γ g) {k : J' → G} (lift : ∀ j, ∃ x, (C.φ.act (x, 1))⁻¹ = k j) {α : Type} [Fintype α] (e : α ≃ J' × J) :
    Mixing C γ fun p => k (e p).1 * g (e p).2 := by
  obtain ⟨x, eq, mix⟩ := h
  choose z ez using lift
  have split (a b : C.Γ) : (a * b, 1) = (a, 1) * (b, (1 : Matrix.SpecialLinearGroup (Fin n) ℚ_[SteinbergRankThree.Datum.ℓ])) := by simp
  refine ⟨fun p => x (e p).2 * z (e p).1, fun _ => by rw [split, map_mul, mul_inv_rev, eq, ez], fun D f m t p => ?_⟩
  refine (Weight.congr _ fun y => ?_).trans_le (mean_expect_le fun j => mix D _ ((C.T.keeps (z j)).mem m) t p)
  rw [← Fintype.expect_equiv e.symm _ _ fun _ => rfl, ← univ_product_univ, expect_product]
  simp only [(C.T.keeps _).length _ _ m, expect_sub_distrib, Fintype.expect_const, e.apply_symm_apply, split, C.T.move_mul]; rfl

theorem Mixing.corners (h : Mixing C γ g) (m : v.field B) (k : Corners Y (point C · B) a w δ c) (p : 0 < θ) {u s} (int : Y.gauss.Integral (.std n u) s)
    (tight : (Y.gauss.mean fun y => slack θ (s y) (point C y B)) ≤ γ) : ∃ κ : J → _, (∀ j, Corners Y (point C · (v.act (g j) B)) a w δ (κ j)) ∧
      (Y.gauss.mean fun y => |𝔼 j, loss θ (κ j 0 y).lattice (point C y (v.act (g j) B)) - Y.gauss.mean fun y => loss θ (c 0 y).lattice (point C y B)|) ≤ 4 * γ * θ := by
  obtain ⟨x, eq, mix⟩ := h
  refine ⟨_, fun j => eq j ▸ k.move m (x j), ?_⟩
  obtain ⟨U, cU, oU⟩ := Y.exists_on (k.1 0).1
  obtain ⟨V, cV, oV⟩ := Y.exists_on int.1
  obtain ⟨e, f, -, -, ie, if', pair⟩ := Cover.Rational.exists_pair (K := K) (cU.union cV)
  obtain ⟨r, ⟨D, mem⟩, half⟩ : ∃ r ∈ Y.ring, ∀ y, (c 0 y).lattice ≤ ball 0 → (s y).lattice ≤ ball 0 → len ((c 0 y).lattice ⊔ (s y).lattice) (ball θ) = 2 * lenIn 0 θ (r y) := by
    refine ⟨_, add_mem (mul_mem ⟨_, (k.1 0).1⟩ ⟨_, Y.const_mem e⟩) (mul_mem ⟨_, int.1⟩ ⟨_, Y.const_mem f⟩), fun y i j => ?_⟩
    have {a b : Bop K} (i : a.lattice ≤ ball 0) (j : ‖b‖ ≤ 1) : (a * b).lattice ≤ ball 0 := (Generate.lattice_mul ..).trans_le ((act_mono _ (Generate.norm_le.1 j)).trans i)
    rw [lenIn, inf_eq_left.2 (by exact (act_add_le ..).trans (sup_le (this i ie) (this j if')))]
    exact (pair ((oU y).mono le_sup_left) ((oV y).mono le_sup_right)).1 θ
  have near (x) : (Y.gauss.mean fun y => |loss θ (c 0 (C.T.move (x, 1) y)).lattice (point C (C.T.move (x, 1) y) B) - (θ - 2 * lenIn 0 θ (r (C.T.move (x, 1) y)))|) ≤ θ * γ := by
    refine (Y.gauss.mean.mono_ae (g := fun y => θ * slack θ (s (C.T.move (x, 1) y)) (point C (C.T.move (x, 1) y) B)) ?_ (by fun_prop) (by unfold slack; fun_prop)).trans ?_
    · filter_upwards [ae_integral (integral_move C.T (k.1 0) x), ae_integral (integral_move C.T int x)] with y i j
      rw [← half _ i j]; exact loss_near p i j _
    have a := HodgeMetricFramesVote.Approx.val (𝓕 := C.φ.good) int.1; have b := C.φ.approx (onField_mem C.hom m).1
    grw [Weight.const_mul, ← tight]; refine le_of_eq (congrArg _ ?_)
    simp (disch := fun_prop) only [slack, dist_eq_excess_add_excess, Weight.map_add, Weight.map_sub, div_eq_inv_mul, Weight.const_mul]
    exact congr($(a.mean_excess_move C.T (C.φ.ae_le rfl) b (C.φ.tendsto (x, 1))) + $(b.mean_excess_move C.T (C.φ.ae_le rfl) a (C.φ.tendsto (x, 1))) +
      ($(a.mean_rk C.T (C.φ.ae_le rfl) (C.φ.tendsto (x, 1))) - θ⁻¹ * $((C.T.keeps x).length 0 θ int.1)))
  have first := mean_expect_le fun j => near (x j)
  simp only [expect_sub_distrib, Fintype.expect_const, ← mul_expect] at first
  have last := near 1
  simp only [Prod.mk_one_one, C.T.move_one, id] at last
  replace last := (abs_mean_le (by fun_prop)).trans last
  rw [Weight.map_sub, Weight.map_sub, Weight.const_mul, mean_const, abs_sub_comm] at last
  refine le_of_eq_of_le (Weight.congr_ae _ ?_) ((mean_abs_le first (mean_abs_le (ε := 2 * (γ * θ)) ?_ ((mean_const _ _).trans_le last))).trans_eq (by ring))
  · filter_upwards [eventually_all.2 fun j => C.φ.emb_move (x j, 1) (onField_mem C.hom m).1] with y e
    simp only [eq, ← (onField_mem C.hom m).2] at e
    congr! 4 with j; exact (e j).symm
  simp only [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_two]
  grw [Weight.const_mul, ← mix D r mem θ p.le]
  exact (congrArg _ (Weight.congr _ fun y => abs_sub_comm ..)).le

variable (Y) in
def Spread (B : J → Y.Pt → K.Sub Unit) (a w : Fin 2 → ℝ) (θ b ε γ : ℝ) : Prop := ∃ c : J → _, (∀ j, Corners Y (B j) a w 0 (c j)) ∧
  ∃ μ ≤ ε, (Y.gauss.mean fun y => |𝔼 j, loss θ (c j 0 y).lattice (B j y) - μ * θ * b|) ≤ γ * θ

end

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V}
  {Ψ : Width →L[ℝ] Width} (c : 𝒴.Coverings v Ψ) (L : 𝒴.Limit)

theorem tendsto_loss (𝒴 : Sequence n V) {a b} (t : Goes V a b) (h : ∀ᶠ i in 𝒰, (a i).lattice ≤ ball 0) (k : b.lattice ≤ ball 0) (p : 0 < θ) (X : ∀ i, (K i).Sub Unit) :
    Tendsto (fun i => loss (θ * M i) (a i).lattice (X i) / M i) 𝒰 (𝓝 (loss θ b.lattice (V.lim X))) := by
  have := 𝒴.countable
  choose c idem range e using fun i => exists_projector (X i)
  obtain ⟨d, u, int⟩ := Filling.Tame.exists_integral (V := V) (.of_forall 𝒴.scaled.pos) inferInstance (.of_forall fun i => (e i).trans_le (lat_le_ball _))
  obtain ⟨s, r⟩ := u.range_eq .one fun i x => congr($(idem i) x)
  have key {K : Lin} [Tensor K] [ValuedField K] {N : K.Mod Unit} {θ} (p : 0 < θ) (i : N ≤ ball 0) (X) : loss θ N X = θ * (1 - rk X) - len N (lat X ⊔ ball θ) := by
    rw [sup_comm, lat, ← sup_inf_assoc_of_le _ (ball_le_ball p.le), len_inf_of_le i, loss_eq p.le i, dep_eq i]; simp [excess_of_ge₂]
  have l := (((V.tendsto_rk X).const_sub 1).const_mul θ).sub (t.tendsto_len_sup 𝒴.scaled u θ)
  simp only [e, (Map.Splits.mk int (by simp) s).onto, ← r, range] at l
  rw [key p k]
  exact l.congr' (h.mono fun i h => by have := 𝒴.scaled.pos i; simp only [key (mul_pos p this) h]; unfold Bop.lattice; field_simp)

set_option maxHeartbeats 400000 in
theorem spread (m : v.field B) (rank : exc ⊤ B = b) (pb : 0 < b) (p : 0 < θ) (pγ : 0 < γ) (pε : 0 ≤ ε) (mix : ∀ i, Mixing (c.map i) γ g)
    (h : ∀ δ > 0, ∀ᶠ i in 𝒰, ∃ κ, Corners (𝒴.Y i) (point (c.map i) · B) a w δ κ ∧
      (1 - ε) * b * (θ * M i) ≤ (𝒴.Y i).gauss.mean fun y => dep (θ * M i) (κ 0 y).lattice (sub (point (c.map i) y B))) :
    Spread L.toFibre (fun j x => c.val L x (v.act (g j) B)) a w θ b ε (5 * γ) := by
  have := 𝒴.countable; have := 𝒴.unbounded
  let A (i) := {κ : J → _ → _ // ∀ j k, (𝒴.Y i).gauss.Integral (.corner a k - .std n w) (κ j k)} × Set.Icc 0 ε
  have some (i) : Nonempty (A i) := ⟨⟨0, fun _ _ => .zero⟩, 0, le_rfl, pε⟩
  obtain ⟨z, good⟩ := Canonical.Map.exists_slow (l := 𝒰) (A := A) (p := fun δ i z => (∀ j, Corners (𝒴.Y i) (point (c.map i) · (v.act (g j) B)) a w δ (z.1.1 j)) ∧
      ((𝒴.Y i).gauss.mean fun y => |𝔼 j, loss (θ * M i) (z.1.1 j 0 y).lattice (point (c.map i) y (v.act (g j) B)) - z.2 * (θ * M i * b)|) ≤ 4 * γ * (θ * M i)) fun δ pδ => by
    filter_upwards [h δ pδ] with i ⟨κ, k, long⟩
    have pt := mul_pos p (𝒴.scaled.pos i)
    obtain ⟨x, spans⟩ := spanning_emb c.pulls m (γ / 4) (by positivity)
    obtain ⟨s, int, tight⟩ := (exists_tight n x (div_pos pγ four_pos)).choose_spec (spans i)
    obtain ⟨f, k', near⟩ := (mix i).corners m k pt int ((tight _ pt).trans_eq (by ring))
    refine ⟨⟨⟨f, (k' · |>.1)⟩, ((𝒴.Y i).gauss.mean fun y => loss (θ * M i) (κ 0 y).lattice (point (c.map i) y B)) / (θ * M i * b),
      div_nonneg (Weight.nonneg _ fun _ => dep_nonneg ..) (by positivity), ?_⟩, fun _ l => ⟨fun j => ⟨(k' j).1, ((k' j).2 · |>.trans l)⟩, by simpa [(mul_pos pt pb).ne', -mul_eq_zero]⟩⟩
    rw [div_le_iff₀ (by positivity), Weight.congr_ae _ ((ae_integral (k.1 0)).mono fun y i => loss_eq pt.le i _), Weight.map_sub]
    have e (y) : exc ⊤ (point (c.map i) y B) = b := by simp [← rank, excess_of_ge₂, m]
    simp only [e, mean_const]; linarith
  obtain ⟨μ, -, tμ⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map (z · |>.2)) (by simp)
  have int (j k i) := ae_integral ((z i).1.2 j k)
  choose f form _ goes using fun j k => L.exists_form (S := ∅) (t := 0) (a := (z · |>.1.1 j k))
    ⟨⟨_, fun i => ⟨le_rfl, ((z i).1.2 j k).1⟩, tendsto_const_nhds⟩, fun i => by simpa [Bop.deep_iff] using int j k i⟩ fun _ _ => by rw [Set.compl_empty]; exact on_univ _
  have ae (j k) : ∀ᶠ x in L.gauss.mean.ae, Goes V (fun i => (z i).1.1 j k (L.pt x i)) (f j k x) ∧ (∀ᶠ i in 𝒰, ((z i).1.1 j k (L.pt x i)).lattice ≤ ball 0) ∧ (f j k x).lattice ≤ ball 0 := by
    filter_upwards [L.gauss.ae_le (goes j k), L.ae_of (int j k)] with x a b
    exact ⟨a, b, Bop.deep_iff.1 (Goes.deep 𝒴.scaled a (by simpa [Bop.deep_iff] using b))⟩
  refine ⟨f, fun j => ⟨fun k => ⟨form j k, ?_⟩, fun k => le_of_forall_gt_imp_ge_of_dense fun δ pδ => ?_⟩, μ, μ.2.2, ?_⟩
  · simpa using (L.gauss.vanishes_of_length (t := 0) (form j k) ((ae j k).mono fun _ => (·.2.2)) (by simp [Frames.List.length, lenIn, fun X : V.K.Mod Unit => len_of_le (inf_le_right (a := X) (b := ball 0))])).le
  · refine L.mean_le (C := 1) (fun _ _ => (abs_of_nonneg (exc_nonneg ..)).trans_le ((excess_le_rk₂ ..).trans (by simpa using rk_le_card (ι := Unit) _))) ?_
      ((good δ pδ).mono fun _ h => (h.1 j).2 k)
    filter_upwards [ae j 0, ae j k] with x a b r t
    exact (excess_mono₃ (by simpa using (Filling.Tends.sub a.1 b.1).image_le fun _ => ⊤) le_rfl).trans (le_of_forall_gt_imp_ge_of_dense fun _ l => V.excess_lim_le₂ (t.eventually_le_const l))
  refine le_trans (L.mean_le (C := θ + ε * θ * b) (ε := 4 * γ * θ)
    (f := fun i y => |𝔼 j, loss (θ * M i) ((z i).1.1 j 0 y).lattice (point (c.map i) y (v.act (g j) B)) / M i - (z i).2 * θ * b|) (fun i y => ?_) ?_ ?_) (by gcongr; norm_num)
  · have pos := 𝒴.scaled.pos i; have := (z i).2.2.1
    refine (abs_abs _).trans_le ((abs_sub ..).trans (add_le_add ((abs_expect_le ..).trans (expect_le univ_nonempty fun j _ => ?_)) ?_))
    · rw [loss, abs_of_nonneg (div_nonneg (dep_nonneg ..) pos.le), div_le_iff₀ pos]; simpa using! dep_le_card (ι := Unit) (mul_pos p pos).le _ _
    rw [abs_of_nonneg (by positivity)]; grw [(z i).2.2.2]
  · filter_upwards [eventually_all.2 (ae · 0)] with x a r t
    refine (tendsto_nhds_unique (.abs (.sub ?_ ((((continuous_subtype_val.tendsto μ).comp tμ).mul_const θ).mul_const b))) t).le
    simp only [expect_eq_sum_div_card]
    exact (tendsto_finsetSum _ fun j _ => tendsto_loss 𝒴 (a j).1 (a j).2.1 (a j).2.2 p _).div_const _
  filter_upwards [good 1 one_pos] with i h
  have pos := 𝒴.scaled.pos i
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h.2.trans_eq (by ring))) pos
  rw [← Weight.const_mul]; refine Weight.congr _ fun y => ?_
  nth_rw 1 [← abs_of_pos pos]; rw [← abs_mul, ← expect_div]; congr 1; field_simp

end SteinbergForms.Canonical.Folding.Flats
