import Gln.GaussianModel.SteinbergForms.Canonical.Separation.IndependentCopies
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.IdealPeaks
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.ConstantFieldExtension

noncomputable section
namespace SteinbergForms.Canonical.Labels
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling PairedFactors FunctionFieldWithConstants
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)
open Cover (Framed)
open Cover.Lengths (Reads value)
open Cover.Points (toric above productValuationModule ray std_toric)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)
open Cover (Frac)
open Cover.Frac (meanGaussValuationCount)
open Cover.Flags (share)

variable {K : Lin} [Tensor K] [ValuedField K] {P Γ : Type} [Group Γ] {θ τ ε : ℝ} [SteinbergRankThree.Datum]

theorem dep_le_count {a : Bop K} (i : a.lattice ≤ ball 0) (p : 0 ≤ τ) (l : τ ≤ θ) : dep θ (ball 0) a.lattice ≤ θ - (θ - τ) * a.count τ := by
  linarith [dep_add_dep i (p.trans l), show _ * a.count τ ≤ _ from (dep_sub_dep i l).1, dep_nonneg τ a.lattice ⊥]

theorem gap_column {a : Bool → Bop K} (t : Bop K) (A) (p : 0 ≤ θ) (i : ∀ b, (a b).lattice ≤ ball 0) :
    gap θ (sub (Lin.Sub.map (.pull (cond · (.inr ()) (.inl ()))) A)) ((column a).act (ball 0)) ≤
      3 * θ * dist (Bop.val t).graph A + 2 * θ * (t * a false - a true).count θ + dep θ (ball 0) (a false).lattice := by
  set f : GaussianFoundations.Mat (Unit ⊕ Unit) Bool := .pull _
  have j : (column a).act (ball 0) ≤ ball 0 := toMap_le fun b _ => i b
  have x : dep θ ((column a).act (ball 0)) (sub ((Bop.val t).graph.map f)) ≤ θ * (t * a false - a true).count θ := by
    set d := Bop.val (t * a false - a true)
    have e : column a = (Lin.Map.ofMat f).comp (((Lin.Map.pair 1 (Bop.val t)).comp (Bop.val (a false))) - (Lin.Map.ofMat .inr).comp d) := by ext _ (_ | _) <;> simp [f, d, Bop.toMap]
    have k : d.submodulePreimage (ball θ) ≤ (column a).submodulePreimage (ball θ ⊔ sub ((Bop.val t).graph.map f)) := fun v m => by
      have g : (Lin.Map.pair 1 (Bop.val t)).act ⊤ ≤ sub (Bop.val t).graph := by
        rw [show (⊤ : K.Mod Unit) = sub ⊤ by simp, act_sub]; exact sub.mono (Lin.Map.image_le_iff.2 fun x _ => by simp [Lin.Map.mem_graph])
      simp only [mem_preact, e, Hom.onMap_comp, Hom.onMap_sub, Hom.onMap_ofMat, Lin.Map.comp_apply, Lin.Map.sub_apply, map_sub, Lin.Map.ofMat_apply, Hom.map_map] at m ⊢
      exact sub_mem (mem_right_sup ⟨_, g ((mem_act _).2 ⟨_, trivial, rfl⟩), rfl⟩) (SetLike.le_def.1 le_sup_left (map_ball_le f θ ⟨_, map_ball_le _ θ ⟨_, m, rfl⟩, rfl⟩))
    have w := (act_le_iff.1 le_rfl).trans_within ((show d.act (ball 0) ≲ ball θ from (t * a false - a true).exists_deep.elim fun _ h => within_ball (Bop.norm_le_iff.1 h) _).submodulePreimage_mono d)
    have := len_sup_twist_eq_ker _ _ p w
    rw [← len_image _ (_ ⊓ _) _ (((inf_le_left.trans_within w).act d).trans_le (act_le_iff.2 le_rfl)), ← preact_twist, act_inf_preact, twist_ball, twist_ball, add_zero, neg_add_cancel] at this
    grw [dep_act j le_rfl, ← k, dep_eq le_rfl, sup_comm, this, le_mul_rk_lead _ p, sub_zero]; rfl
  have y := dep_swap (θ := θ) (lat_le_ball (A.map f)) j ⊥
  have z := dep_image_le (θ := θ) (f := .ofMat (.pull fun _ : Unit => false)) (N := ⊥) (by simp) j
  rw [← act_comp, show Lin.Map.comp _ (column a) = Bop.val (a false) by ext; simp [Bop.toMap], act_ofMat, Lin.Sub.map_bot] at z
  rw [dep_eq (lat_le_ball _) ⊥] at y
  simp only [sup_bot_eq, len_lat_ball _ p] at y
  rw [lat, dep_inf_ball, dep_eq j (_ ⊓ _), ← sup_inf_assoc_of_le _ (ball_le_ball p), len_inf_of_le j, ← dep_eq j] at y
  have u := dep_sub_le p ((column a).act (ball 0)) (A.map f) ((Bop.val t).graph.map f)
  have r : rk (A.map f) ≤ 1 + dist (Bop.val t).graph A := by grw [rk_map_le, rk_le_rk_add_excess A (Bop.val t).graph, excess_le_dist₂, dist_comm]; simp
  grw [excess_map_le₃, excess_le_dist₂] at u
  unfold gap; linarith [dep_add_dep (i false) p, mul_le_mul_of_nonneg_left r p, show dep θ (a false).lattice ⊥ ≤ _ from z]

variable {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {D E : Filling.Divisor n} {f : Y.Pt → Bop K}

theorem exists_clear (m : f ∈ Y.forms D) (d : D ∈ toric n) (e : E ∈ toric n) (p : 0 < τ) : ∃ k ∈ Y.forms E,
    (∀ᶠ y in Y.gauss.mean.ae, (k y).lattice ≤ ball 0 ∧ (f y * k y).lattice ≤ ball 0) ∧
      rk (Y.frame E) ≤ rk (Y.frame E) * share Y.gauss τ k + rk (Y.frame (D + E)) * share Y.gauss τ f := by
  wlog o : Off Y.sites f
  · obtain ⟨g, o⟩ := Y.exists_off Y.countable m
    obtain ⟨k, m, a, b⟩ := this (Y.perm_mem g m) d e p o
    obtain ⟨k, rfl⟩ := MulAction.surjective g k
    exact ⟨k, by simpa using Y.perm_mem g⁻¹ m, by simpa [← smul_mul'] using a, by simpa [share, Bop.count] using b⟩
  have acts : Y.Acts E (D + E) f := .of_mem m o
  have t := height_toric (Y := Y) (add_mem d e)
  obtain ⟨u, i, z, l⟩ := Cover.Levels.exists_row Y.gauss (D := (cond · E (D + E))) (r := (cond · 1 0)) (c := (cond · f 1)) (B := E) (Bool.rec .zero (.one le_rfl))
    (Bool.rec (.one le_rfl) acts) (inf_le_left (b := (Y.act E _ f).submodulePreimage (Y.gauss.lattice (D + E)))) fun z m =>
      ⟨Bool.rec (-Y.app E (D + E) f z) z, Bool.rec (neg_mem ((mem_preact _).1 m.2)) m.1, by
        rw [Fintype.sum_bool, Fintype.sum_bool]; dsimp only [cond]
        simp [Y.app_self (Y.gauss.lattice_le_sub _ m.1), Y.app_self (Y.gauss.lattice_le_sub _ ((mem_preact _).1 m.2)), Frames.app]⟩
  have ae (b) := (Y.gauss.vanishes_iff_ae (i b).1).1 (i b).vanishes
  simp only [Bool.forall_bool, Bool.cond_false, Bool.cond_true, t, height_toric e, sub_self] at ae
  refine ⟨_, (i true).1, ?_, le_of_mul_le_mul_left ?_ p⟩
  · filter_upwards [ae.1, ae.2, Y.gauss.ae_le z] with y a b z
    exact ⟨b, by simpa [show f y * u true y = -u false y by simpa [add_eq_zero_iff_eq_neg] using z]⟩
  have w := Y.gauss.act_within acts
  have g := Cover.Levels.gens_le_share Y.gauss (a := f) w p <| by
    simp only [Cover.Levels.level, t, add_zero, twist_zero]
    rw [Y.gauss.len_eq_jet _ (inf_le_left.trans_within w), t, sub_zero]
    refine (len_mono_left (le_inf ?_ ?_) _).trans_eq (((Frames.List.Reads.ball 0).act m o).len_eq (v := Y.gauss) (E := D + E) 0 τ)
    · grw [inf_le_left, Y.gauss.act_jet acts, Y.gauss.jet_le, height_toric e, neg_zero]
    grw [inf_le_right, Y.gauss.jet_le, t, lat_le_ball]; simp
  simp only [Cover.Levels.level, t, add_zero, twist_zero, Y.gauss_lattice] at g l
  set Z := (Y.act E (D + E) f).submodulePreimage (lat (Y.frame _))
  have x : dep τ (lat (Y.frame E)) (lat (Y.frame E) ⊓ Z ⊔ ⊥) ≤ τ * gens ((Y.act E _ f).act (lat (Y.frame E))) (lat (Y.frame (D + E))) := by
    simp only [Y.gauss_lattice] at w
    have v := (act_le_iff.1 le_rfl).trans_within (w.submodulePreimage_mono (Y.act E _ f))
    grw [← len_sup_twist_le _ _ p.le, len_sup_twist_eq_ker _ _ p.le w, ← act_inf_preact, len_image _ _ _ ((act_mono _ inf_le_left).trans_within w), preact_twist,
      ← len_sup_twist_eq_ker _ _ p.le v, ← len_inf_sup_twist _ _ p.le, dep_eq (lat_le_ball _), sup_bot_eq, sup_comm, inf_comm]
    exact len_mono_right _ (sup_le_sup_left (by grw [lat_le_ball]; simp) _)
  have s := dep_split (θ := τ) (inf_le_left (b := Z)) (inf_le_left.trans (lat_le_ball (Y.frame E))) ⊥
  rw [dep_eq (lat_le_ball _) ⊥, dep_eq (M := _ ⊓ Z) (inf_le_left.trans (lat_le_ball _)), sup_bot_eq (ball τ), len_lat_ball _ p.le] at s
  replace l := (len_mono_right _ (show _ ≤ ball τ by grw [lat_le_ball]; simp)).trans ((l τ).trans (mul_le_mul_of_nonneg_left (show _ ≤ τ * share Y.gauss τ (u true) by
    simp only [Frames.List.depth, height_toric e, share, ← Weight.const_mul]
    exact Y.gauss.mean.mono fun y => by simpa using! le_mul_rk_lead (u true y).lattice p.le) (rk_nonneg _)))
  nlinarith

variable {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {x z : Frac Y 𝒰}

def Whole (D : Filling.Divisor n) (x : Frac Y 𝒰) : Prop := ∃ a : ℕ → Y.ring, (∀ i, (a i).1 ∈ Y.forms D ∧ ∀ᶠ y in Y.gauss.mean.ae, ((a i).1 y).lattice ≤ ball 0) ∧ .of 𝒰 a = x

omit [n.AtLeastTwo] in
theorem Whole.mul {C} (h : Whole D x) (k : Whole E z) (e : D + E = C := by module) : Whole C (x * z) := by
  obtain ⟨a, h, rfl⟩ := h
  obtain ⟨b, k, rfl⟩ := k
  exact ⟨a * b, fun i => ⟨Y.mul_mem' (h i).1 (k i).1 e, ((h i).2.and (k i).2).mono fun y m => lattice_mul m.1 m.2⟩, by simp⟩

theorem clear (m : x ∈ Frac.exact Y 𝒰 D) (d : D ∈ toric n) (e : E ∈ toric n) (a : E.Ample) (p : 0 < τ) (h : meanGaussValuationCount τ x ≤ 0) :
    ∃ k, Whole E k ∧ Whole (D + E) (x * k) ∧ 1 ≤ meanGaussValuationCount τ k := by
  obtain ⟨f, m, rfl⟩ := m
  choose k u i l using fun i => exists_clear (m i) d e p
  obtain ⟨k, e⟩ := Frac.exists_coe u
  simp only [← e] at u i l
  refine ⟨.of 𝒰 k, ⟨k, fun j => ⟨u j, (i j).mono fun _ => And.left⟩, rfl⟩, ⟨f * k, fun j => ⟨Y.mul_mem (m j) (u j), (i j).mono fun _ => And.right⟩, by simp⟩, ?_⟩
  have := ge_of_tendsto' (((Frac.tendsto_count 𝒰 (fun _ => Y.gauss) (fun _ => τ) k).const_mul _).add ((Frac.tendsto_count 𝒰 (fun _ => Y.gauss) (fun _ => τ) f).const_mul _)) l
  unfold meanGaussValuationCount at *; nlinarith [Y.rk_frame_pos a, rk_nonneg (Y.frame (D + E))]

open Cover Cover.Frac GaussianFoundations.Laurent in
theorem exists_whole (m : z ∈ Frac.S Y 𝒰 D) (d : D ∈ toric n) (g : z.IsGauss) (p : 0 < τ) (q : 0 < ε) : ∃ c, ∀ b,
    Whole (cond b D 0 + ε • std n 1) (cond b (z * c) c) ∧ 1 - τ ≤ meanGaussValuationCount (9 * τ) (cond b (z * c) c) := by
  have amp := (Filling.Divisor.ample_std (n := n)).smul (show 0 < ε / 3 by positivity)
  have t := Side.narrow_toric (n := n) (ε / 3)
  have le (x y : Frac Y 𝒰) {s t u} (l : u ≤ s + t) : meanGaussValuationCount u (x * y) ≤ meanGaussValuationCount s x + meanGaussValuationCount t y := Frac.count_mul_le _ x y _ _ _ fun _ => l
  have ge (x y : Frac Y 𝒰) (s t u) (l : s + t ≤ u) : meanGaussValuationCount (s * τ) x + meanGaussValuationCount (t * τ) y ≤ 1 + meanGaussValuationCount (u * τ) (x * y) := Frac.le_count_mul _ x y _ _ _ fun _ => by nlinarith
  obtain ⟨c, u, v, deep, full⟩ := Frac.exists_narrow (Θ := fun _ => τ) (fun _ => Y.gauss) m amp p fun _ => p
  obtain ⟨ϖ, w, lo, hi⟩ : ∃ ϖ ∈ Frac.exact Y 𝒰 0, meanGaussValuationCount (3 * τ) ϖ ≤ 0 ∧ 1 ≤ meanGaussValuationCount (4 * τ) ϖ := ⟨_, Frac.const_exact fun _ => (Bop.power K (4 * τ)).1, by
    simp [meanGaussValuationCount, Frac.count, Frac.on_const, Cover.Rand.count_mk, Bop.count, Bop.lattice, show 3 * τ < 4 * τ by linarith]⟩
  have x : meanGaussValuationCount (2 * τ) (c * ϖ) ≤ 0 := (le _ _ (s := -τ) (by linarith)).trans (add_nonpos (deep.count_eq (by simpa)).le lo)
  obtain ⟨_, ⟨k, a, rfl⟩, b, r⟩ := clear (Frac.mul_exact u w (add_zero _)) t t amp (by positivity) x
  obtain ⟨l, a', b', r'⟩ := clear (Frac.mul_exact (Frac.mul_exact v w (add_zero _)) ⟨k, (a · |>.1), rfl⟩ rfl) (add_mem (add_mem d t) t) t amp (half_pos p) <|
    (le _ _ (s := τ) (t := -(τ / 2)) (by linarith)).trans (add_nonpos (mul_assoc z .. ▸ (le _ _ (by linarith)).trans (add_nonpos (g.above (-τ) (by simpa)) x))
      ((Frac.Deep.of_lattice (t := 0) (.of_forall (a · |>.2))).count_eq (by simpa)).le)
  have h : 1 - τ ≤ meanGaussValuationCount (8 * τ) (c * ϖ * .of 𝒰 k * l) := by
    have := ge c ϖ 1 4 5 (by norm_num); have := ge (c * ϖ) (.of 𝒰 k) 5 2 7 (by norm_num); have := ge (c * ϖ * .of 𝒰 k) l 7 2⁻¹ 8 (by norm_num)
    simp only [one_mul, inv_mul_eq_div] at *; linarith [show _ ≤ meanGaussValuationCount τ c from full]
  refine ⟨_, Bool.rec ⟨b.mul a' (by simp only [cond]; module), h.trans (Frac.count_mono _ _ (.of_forall fun _ => by linarith))⟩
    ⟨by convert b' using 1 <;> simp only [cond, mul_assoc]; module, ?_⟩⟩
  have := le z⁻¹ (z * (c * ϖ * .of 𝒰 k * l)) (s := -τ) (t := 9 * τ) (u := 8 * τ) (by linarith)
  rw [← mul_assoc, inv_mul g.unit, one_mul] at this
  exact h.trans (this.trans (add_le_of_nonpos_left (g.above_inv _ (by simpa))))

variable {𝒯 : Y.Toric Γ} {G : DimGroup} [MulAction G P] {V : Variety K G P} {v : V.Var} (π : Cover.Mapped 𝒯 v)

theorem exists_expr {k} {ι : Type} [Finite ι] {A : Y.Pt → K.Sub ι} (h : π.Formula k A) : ∀ ε > 0, ∃ B, (exprs V π.pt).Mem B ∧ ∀ y, dist (A y) (B y) ≤ ε := by
  induction h with intro ε p
  | @const _ _ X => exact ⟨_, FunctionFieldWithConstants.const _ X, by simp [p.le]⟩
  | @emb ι _ _ x => have := Fintype.ofFinite ι; have ⟨_, _, _, R, fit, _, _, close⟩ := π.exists_expr x Set.countable_empty (by simp) p; exact ⟨_, mem_exprs fit R, close⟩
  | inf _ _ a b =>
    obtain ⟨⟨_, a, u⟩, _, b, v⟩ := And.intro (a _ (half_pos p)) (b _ (half_pos p))
    exact ⟨_, FunctionFieldWithConstants.inf _ a b, fun y => (dist_inf_inf ..).trans ((add_le_add (u y) (v y)).trans_eq (add_halves ε))⟩
  | map f _ a => have ⟨_, a, u⟩ := a ε p; exact ⟨_, FunctionFieldWithConstants.map _ f a, fun y => (dist_map_le ..).trans (u y)⟩
  | comap f _ a => have ⟨_, a, u⟩ := a ε p; exact ⟨_, FunctionFieldWithConstants.comap _ f a, fun y => (dist_comap_le ..).trans (u y)⟩

theorem hasUnits {κ} (h : ∀ {e : Fin 2 → Fin n → ℝ}, (∀ k, ∑ i, e k i = 0) → ∃ z ∈ Frac.S Y 𝒰 (Cover.monomial e), z.IsGauss ∧ ∃ t ∈ π.rationalOver 𝒰 κ, (t - z).Tiny) :
    HasUnits Y (exprs V π.pt) := fun E tor d θ one ε p => by
  obtain ⟨e, rfl⟩ : E ∈ LinearMap.range Cover.monomial := by
    rw [toric, Finsupp.supported_eq_span_single] at tor
    exact Submodule.span_le.2 (by rintro _ ⟨_, ⟨k, i, rfl⟩, rfl⟩; exact ⟨Pi.single k (Pi.single i 1), by simp [Cover.monomial_apply, Pi.single_apply, ite_apply, apply_ite]⟩) tor
  obtain ⟨z, m, g, f, ⟨X, field, graph⟩, tiny⟩ := h (e := e) fun k => by simpa using congrFun d k
  obtain ⟨τ, q, small, le⟩ := ((((by fun_prop : Continuous fun τ => (2 * θ + 9 + 8 * θ) * τ).tendsto 0).eventually_lt_const (u := ε) (by simpa)).and
    (eventually_le_nhds (show 0 < θ / 9 by positivity))).exists_gt
  obtain ⟨c, k⟩ := exists_whole m tor g q p
  choose a whole eq using (k · |>.1)
  have near := graph.le
  obtain ⟨t, e⟩ : ∃ t, (Frac.val f).out = t := ⟨_, rfl⟩
  have few : meanGaussValuationCount θ (f * .of 𝒰 (a false) - .of 𝒰 (a true)) ≤ 0 := by
    rw [show Frac.of 𝒰 (a true) = z * .of 𝒰 (a false) by rw [eq, eq]; rfl, ← sub_mul]
    exact (Frac.count_mul_le _ _ _ (fun _ => θ + 1) (fun _ => -1) _).trans (add_nonpos (tiny _ _ (lt_add_one _)) ((Frac.Deep.of_lattice (t := 0) (.of_forall (whole _ · |>.2))).count_eq (by simp)).le)
  rw [meanGaussValuationCount, Frac.count, Frac.on_gauss, show Frac.val _ = Cover.Rand.mk _ _ (t * (a false · |>.1) - (a true · |>.1)) by simp [← e, Cover.Rand.of_apply], Cover.Rand.count_mk] at few
  rw [e] at near
  obtain ⟨i, near, few, full⟩ := (((Cover.tendsto_joint 𝒰 _ _).eventually_le_const (near.trans_lt q)).and (((Cover.tendsto_joint 𝒰 _ _).eventually_le_const (few.trans_lt q)).and
    (eventually_all.2 fun b => (Frac.tendsto_count 𝒰 (fun _ => Y.gauss) (fun _ => 9 * τ) (a b)).eventually_const_le (u := 1 - 2 * τ) (lt_of_lt_of_le (by linarith) (eq b ▸ (k b).2))))).exists
  obtain ⟨B, mem, close⟩ := exists_expr π (field i) τ q
  have loss (b) : (Y.gauss.mean fun y => dep θ (ball 0) ((a b i).1 y).lattice) ≤ (2 * θ + 9) * τ := by
    refine (Y.gauss.mean.mono_ae ((whole b i).2.mono fun y i => dep_le_count i (τ := 9 * τ) (by positivity) (by linarith))).trans ?_
    rw [Weight.map_sub, mean_const, Weight.const_mul]; nlinarith [show _ ≤ Y.gauss.mean _ from full b]
  refine ⟨_, (a · i), (exprs V π.pt).map (.pull (cond · (.inr ()) (.inl ()))) mem, ?_, fun b => ⟨(whole b i).1, (whole b i).2, by nlinarith [loss b]⟩⟩
  refine (Y.gauss.mean.mono_ae (g := fun y => 3 * θ * (dist (Bop.val (t i y)).graph (X i y) + τ) + 2 * θ * (t i y * (a false i).1 y - (a true i).1 y).count θ +
    dep θ (ball 0) ((a false i).1 y).lattice) ((eventually_all.2 (whole · i |>.2)).mono fun y k => ?_)).trans_lt ?_
  · grw [gap_column (t i y) _ (by positivity) k, dist_triangle _ (X i y), close]
  rw [Weight.map_add, Weight.map_add, Weight.const_mul, Weight.const_mul, Weight.map_add, mean_const]
  grw [loss, show (Y.gauss.mean fun y => dist _ (X i y)) ≤ τ from near, show (Y.gauss.mean fun y => (t i y * (a false i).1 y - (a true i).1 y).count θ) ≤ τ from few]; linarith

end SteinbergForms.Canonical.Labels
