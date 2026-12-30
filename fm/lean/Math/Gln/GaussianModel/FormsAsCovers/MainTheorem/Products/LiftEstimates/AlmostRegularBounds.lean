import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.RayToBall
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.CoordinateForms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.PolynomialPowerBound

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Tests.Filtration
open Order.Ideal (principal)
open Transport (Same IsAmple Dom)
open Rough (IsFlat HasLengths IsNear dm ex)

variable {P ι : Type} [Divisors P] {d k R N : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F} {g e h o p : Point} {Z V : E.Sub} {δ ε : ℝ}

theorem Frame.convex_le (l : g ≤ e) (n) : IsConvex (F.deg e n - F.deg g n).1 := by
  simpa only [one_smul] using F.convex_sub (s := 1) (t := 1) (g := g) (e := e) (fun i => by simpa using l i) n

theorem Frame.dom_le (u : p ≤ o + R • h) (v : o ≤ p + R • h) (Y : X.Over) (n) : Dom (Y.all.rich H) ((R : ℝ) • F.deg h n) (F.deg p n - F.deg o n) :=
  ⟨Rough.convex_of (F.convex_le v n) (by rw [F.deg_add, F.deg_times]; module : (R : ℝ) • F.deg h n + (F.deg p n - F.deg o n) = _),
    Rough.convex_of (F.convex_le u n) (by rw [F.deg_add, F.deg_times]; module : (R : ℝ) • F.deg h n - (F.deg p n - F.deg o n) = _)⟩

theorem Divides.mem_ideal {κ : Type} [Fintype κ] {Y : X.Over} {y : κ → _} {v u h : Deg H} (k : Divides Y y v u) (c : IsConvex (h - u - v).1) {x} (m : x ∈ Y.all.deg H h) {I : Ideal _}
    (i : ∀ j, Y.all.of v (y j) ∈ I) : x ∈ I := by
  obtain ⟨s, n, q⟩ := k.out c _ (sec_of (value_mem m) (by push_cast; module))
  replace n j : s j ∈ Y.all.sec ↑(h - v) := sec_of (n j) (by push_cast; module)
  have e := add_sub_cancel v h
  rw [← of_value m, ← q, of_sum fun j _ => e ▸ Y.all.mul (k.mem j) (n j)]
  refine sum_mem fun j _ => ?_
  rw [of_mul (k.mem j) (n j) e, ← show _ * Y.all.of v (y j) = Y.all.of v (y j) * _ from Subring.mem_center_iff.1 (Y.all.cen v (y j)).2 (Y.all.of (h - v) (s j))]
  exact I.mul_mem_left _ (i j)

namespace Stage

theorem mem_vertices (x : F.Axis) (t n) ⦃g : Deg H⦄ (c : IsConvex (g - d • F.deg (x.i.by t) n - F.deg (x.i.by t) n).1) (y) (m : y ∈ (E.Y n).all.deg H g) :
    y ∈ Ideal.span (.range (centralScalars (E.vertex x t) n · |>.1)) := by
  obtain ⟨T, hT, div⟩ := Spans.exists_coefs (E.Y n) (F.convex_deg (x.i.by t) n) (x.greatest t n)
  have um (j) := Lat.unit_mem (E.Y n) fun p => (x.greatest t n p).2 ⟨j, rfl⟩
  refine Divides.mem_ideal (u := d • F.deg (x.i.by t) n) div c m fun i => ?_
  simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul]
  rw [of_sum fun j _ => by simpa using (E.Y n).all.mul (um j) (hT i j)]
  refine sum_mem fun j _ => ?_
  rw [Subring.mem_center_iff.1 (T i j).2, of_mul (g := 0) (hT i j) (um j) (zero_add _)]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, by simp [centralScalars, cen, vertex, form, Poly.monomial, Lat.unit, Pi.single_apply, apply_ite NNRat.cast]⟩)

def Sub.Flat (Z : E.Sub) (h o : Point) (R : ℕ) (δ : ℝ) : Prop := ∀ᶠ n in F.𝒰, IsFlat (Z n) (F.deg h n) (F.deg o n) R (δ * E.unit n)

theorem Sub.Flat.mono (f : Z.Flat h o R δ) (l : δ ≤ ε) : Z.Flat h o R ε := Eventually.mono f fun n k => k.mono (mul_le_mul_of_nonneg_right l (E.pos n).le)

theorem Sub.Flat.move (f : Z.Flat h o R δ) (u : p ≤ o + k • h) (v : o ≤ p + k • h) (l : N + k ≤ R) : Z.Flat h p N δ :=
  Eventually.mono f fun n k => k.move (F.convex_deg h n) (F.dom_le u v _ n) l

theorem Sub.Flat.shrink (f : Z.Flat h o R δ) (l : N ≤ R) : Z.Flat h o N δ := f.move (k := 0) le_self_add le_self_add l

theorem tendsto_dim_div_unit (g) (Z : E.Sub) : Tendsto (fun n => dm ((Z n).1 (F.deg g n)) / E.unit n) F.𝒰 (𝓝 (Z.size g)) := Sub.tendsto_size ..

theorem tendsto_subspaceDist_gap (g) (Z V : E.Sub) : Tendsto (fun n => Rough.subspaceDist ((Z n).1 (F.deg g n)) ((V n).1 _) / E.unit n) F.𝒰 (𝓝 (gap g (principal Z) (principal V))) :=
  ((tendsto_excess₂ g Z V).add (tendsto_excess₂ g V Z)).congr fun _ => (add_div ..).symm

theorem eventually_koszulDefect_le_add (l : ∀ j ≤ k, gap (o + j • e) (principal Z) (principal V) < δ) :
    ∀ᶠ n in F.𝒰, ∀ z : Fin k → _, Rough.submoduleKoszulLength z (F.deg e n) (Z n) (F.deg o n) ≤ Rough.submoduleKoszulLength z (F.deg e n) (V n) (F.deg o n) + 2 ^ k * (δ * E.unit n) :=
  ((Set.finite_le_nat k).eventually_all.2 fun j m => le_unit (tendsto_subspaceDist_gap _ Z V) (l j m)).mono fun n h _ => Rough.koszulDefect_le_add_of_subspaceDist_le fun j m => by
    rw [← F.deg_times, ← F.deg_add]; exact h j m

variable (d) in
theorem exists_jump : ∃ R : ℕ, ∃ C : ℝ, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Frame ι X H} {E : Stage F} {V : E.Sub} {h o δ}, V.Flat h o R δ → h.Pos → h ≤ o → 0 < δ →
    ∀ᶠ c : ℚ≥0 in 𝓝[>] 0, V.size (o + fun _ => c) ≤ V.size o + C * δ := by
  obtain ⟨N, dims⟩ := (Rough.eventually_dim d).exists
  obtain ⟨C, dims⟩ := dims.exists
  refine ⟨N + 1, 2 * C + 1, fun {P ι _ X H F E V h o δ} flat pos first δ0 => ?_⟩
  obtain ⟨t, t0, low⟩ := pos.exists_le
  obtain ⟨t, rfl⟩ : ∃ u, (d + 1) * u = t := ⟨_, mul_div_cancel₀ t (by positivity)⟩
  replace t0 := pos_of_mul_pos_right t0 zero_le
  have poly (n) : ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ b : ℚ≥0, Rough.hilbert (F.deg h n) (F.deg o n) (V n) (F.deg (o + fun _ => b * t) n) = p.eval ↑b := by
    obtain ⟨O, e⟩ := Rough.exists_hilbert_eq (F.deg h n) (F.deg o n) (V n)
    have am := F.ample_of_rest (g := fun _ => t) t0 (E.Y n) n
    obtain ⟨p, l, k⟩ := am.rich.divisible.exists_poly ((Transport.switch am.axes).obj ((Shear.tw _ _ (F.deg o n)).obj O))
    replace k (b : ℚ) : O.obj.chi ((b : ℝ) • F.deg (fun _ => t) n + F.deg o n) = _ := (congrFun ((Rough.chi_switch am.axes _).trans (Rough.chi_twist O _)) _).symm.trans (k b)
    exact ⟨p, l, fun b => e ▸ Eq.trans (congrArg _ (by rw [F.deg_add, add_comm]; simp [Frame.deg, smul_sum, mul_smul])) (k b)⟩
  choose p deg eq using poly
  have near {b : ℚ≥0} (l : b ≤ d + 1) : ∀ᶠ n in F.𝒰, |(p n).eval ↑b - dm ((V n).1 (F.deg (o + fun _ => b * t) n))| ≤ C * (δ * E.unit n) := by
    have le : (o + fun _ => b * t) ≤ o + 1 • h := by rw [one_smul]; exact add_le_add le_rfl fun i => (mul_le_mul_of_nonneg_right l zero_le).trans (low i).le
    have ge : o ≤ (o + fun _ => b * t) + 1 • h := le_add_right le_self_add
    filter_upwards [flat, flat.move le ge le_rfl] with n f k
    exact eq n b ▸ dims (F.ample_of_rest (pos _) _ n) (E.isSheaf n) (F.convex_le first n) (f.isNear (F.convex_deg h n) (Rough.convex_self _) N.le_succ) _
      (.inr ⟨by simpa using F.dom_le le ge (E.Y n) n, k.isNear (F.convex_deg h n) (Rough.convex_self _) le_rfl⟩)
  obtain ⟨L, -, sum⟩ := First.exists_interpolation d
  let B (i : ℕ) := V.size (o + fun _ => (i + 1) * t) + 1 + C * δ
  have lim : Tendsto (fun c : ℚ≥0 => (c : ℝ)) (𝓝[>] 0) (𝓝 0) := ((show Continuous fun c : ℚ≥0 => (c : ℝ) from (Rat.continuous_coe_real.comp continuous_subtype_val).congr Rat.cast_nnratCast).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [lim.eventually ((Continuous.tendsto' (f := fun c : ℝ => ∑ i ∈ range (d + 1), B i * |(L i).eval (c / t) - (L i).eval 0|) (by fun_prop) 0 0 (by simp)).eventually_le_const δ0),
    Ioc_mem_nhdsGT t0] with c small m
  obtain ⟨b, rfl⟩ : ∃ b, b * t = c := ⟨_, div_mul_cancel₀ c t0.ne'⟩
  rw [NNRat.cast_mul, mul_div_cancel_right₀ _ (by positivity)] at small
  refine sub_le_iff_le_add'.1 (le_of_unit (E := E) (((tendsto_dim_div_unit _ V).sub (tendsto_dim_div_unit o V)).congr fun _ => (sub_div ..).symm) ?_)
  filter_upwards [near (b := b) (le_add_left ((mul_le_iff_le_one_left t0).1 m.2)), near (b := 0) zero_le, (eventually_all_finset (range (d + 1))).2 fun i l =>
    (near (b := i + 1) (by simpa using mem_range_succ_iff.1 l)).and (le_unit (tendsto_dim_div_unit (o + fun _ => (i + 1) * t) V) (lt_add_one _))] with n x y z
  rw [show (o + fun _ => 0 * t) = o by rw [zero_mul]; exact add_zero o, NNRat.cast_zero] at y
  have := E.pos n
  have : (p n).eval ↑b - (p n).eval 0 ≤ δ * E.unit n := by
    grw [← small, ← sum _ (deg n), Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, ← sum_sub_distrib, sum_mul]
    refine sum_le_sum fun i l => ?_
    obtain ⟨u, v⟩ := z i l; push_cast at u
    simp only [Polynomial.eval_mul, Polynomial.eval_C]; rw [← mul_sub, mul_right_comm]
    refine (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _))) <;>
      (unfold B; linarith only [abs_le.1 u, v, Rough.ex_nonneg ((V n).1 (F.deg (o + fun _ => (i + 1) * t) n)) ⊥])
  linarith only [this, abs_le.1 x, abs_le.1 y]

structure Sub.Close (Z V : E.Sub) (h g o : Point) (R : ℕ) (δ : ℝ) : Prop where
  flat : V.Flat h o R δ
  gap ⦃p : Point⦄ : g ≤ p → p ≤ o + R • h → o ≤ p + R • h → gap p (principal Z) (principal V) < δ
  le : g ≤ o
  step : h.Pos
  first : h ≤ o

namespace Sub.Close

variable (c : Z.Close V h g o R δ)
include c

theorem above (l : e ≤ R • h) : Stage.gap (o + e) (principal Z) (principal V) < δ := c.gap (le_add_right c.le) (add_le_add le_rfl l) (le_add_right le_self_add)

theorem pos : 0 < δ := (gap_nonneg ..).trans_lt (c.above zero_le)

theorem size_le (l : (exists_jump d).choose < R) : ∀ᶠ t : ℚ≥0 in 𝓝[>] 0, Z.size (o + fun _ => t) ≤ Z.size o + ((exists_jump d).choose_spec.choose + 2) * δ := by
  obtain ⟨u, p, low⟩ := c.step.exists_le
  filter_upwards [(exists_jump d).choose_spec.choose_spec (c.flat.shrink l.le) c.step c.first c.pos, Ioc_mem_nhdsGT p] with t k m
  have x := c.above (e := fun _ => t) (le_trans (fun i => m.2.trans (low i).le) (le_self_nsmul zero_le l.ne_bot)); have y := c.above zero_le
  have a := size_sub (o + fun _ => t) (principal Z) (principal V); have b := size_sub o (principal V) (principal Z)
  simp only [Stage.gap, add_zero, size_principal] at x y a b
  linarith only [k, x, y, a, b, excess_nonneg₃ o (principal Z) (principal V), excess_nonneg₃ (o + fun _ => t) (principal V) (principal Z)]

theorem fault_le (large : Rough.koszulPassCostBound 1 (d + 1) (d + 1) ≤ R) {x : F.Axis} {t} (l : (x.r + 3) • x.i.by t ≤ h) :
    fault (E.vertex x t) o ⊥ Z ≤ (2 ^ Rough.koszulPassCostBound (x.r + 1) (d + 1) (d + 1) + 2 ^ (x.r + 1)) * δ := by
  refine le_of_unit (tendsto_step ..) ?_
  filter_upwards [c.flat, eventually_koszulDefect_le_add (k := x.r + 1) (e := x.i.by t) fun j _ =>
    c.above (((nsmul_le_nsmul_left zero_le (by omega)).trans l).trans (le_self_nsmul zero_le (by unfold Rough.koszulPassCostBound at large; omega)))] with n f k
  have deg := scalarFamily_mem_deg (E.vertex x t) n
  have step := neg_le_of_abs_le (Rough.fault_step (fun a => (hasLengths n a).1) deg (bot_le (a := Z n)) (F.deg o n)).1
  rw [Rough.fault_mod deg, Rough.fault_mod deg, Rough.submoduleKoszulLength_bot, neg_zero, sub_nonneg] at step
  have := f.koszulLength_le_two_pow_mul (F.ample_of_rest (c.step _) _ n) large deg (F.convex_deg ..) (F.deg_times (x.r + 3) _ n ▸ F.convex_le l n) (mem_vertices x t n)
  exact step.trans (by linarith only [k (centralScalars (E.vertex x t) n), this])

theorem isNear (large : d + 1 ≤ R) (p : 0 < e .rest) (l : e ≤ h) : ∀ᶠ n in F.𝒰, IsNear (GradedSubmodules.quot (Z n)) (F.deg e n) {F.deg o n} ((1 + 2 ^ (d + 1)) * δ * E.unit n) := by
  filter_upwards [c.flat, eventually_koszulDefect_le_add (k := d + 1) (e := e) fun j m => c.above (nsmul_le_nsmul l zero_le (m.trans large))] with n f k
  refine ((E.isSheaf n).isNear_quot (Γ := {F.deg o n}) (F.ample_of_rest p _ n) (forall_eq.2 (F.convex_deg o n))).2 (Rough.isNear_iff.2 fun 𝔸 _ eq => forall_eq.2 ?_)
  linarith only [k 𝔸.cen, Rough.isNear_iff.1 (f.isNear (F.convex_deg e n) (F.convex_le l n) le_rfl) 𝔸 eq _ Rough.mem_ray]

end Sub.Close

theorem exists_socle (p : 0 < e .rest) (near : ∀ᶠ n in F.𝒰, IsNear (GradedSubmodules.quot (Z n)) (F.deg e n) {F.deg o n} (δ * E.unit n)) (S) :
    ∃ z : Fin (d + 1) → E.Scalar e, exc o (S ⊓ univ.inf fun i => (z i).endo.comap (principal Z)) (principal Z) ≤ δ := by
  choose y div using fun n => exists_divides (E.Y n) (F.convex_deg e n)
  let z (i) : E.Scalar e := ⟨(y · i), (div · |>.mem i)⟩
  refine ⟨z, (excess_mono₂ (I' := principal (univ.inf fun i => (z i).endo.pull Z)) (inf_le_right.trans fun A m => Order.Ideal.mem_principal.2 (Finset.le_inf fun i u =>
    Order.Ideal.mem_principal.1 ((Endo.comap_principal ..).le (Finset.inf_le (f := fun i => (z i).endo.comap (principal Z)) u m)))) le_rfl o).trans
      (le_of_unit (tendsto_excess₂ ..) (near.mono fun n near => ?_))⟩
  have am := F.ample_of_rest p (E.Y n) n
  let 𝔸 := am.axesOf (centralScalars z n ·) (scalarFamily_mem_deg z n) fun i y => (Subring.mem_center_iff.1 (centralScalars z n i).2 y).symm
  have : Same ((E.Y n).all.axes H) 𝔸 := IsAmple.same (𝔸' := 𝔸) am ((div n).noZero (δ := d • F.deg e n))
  refine le_trans ?_ ((Rough.socle_le (scalarFamily_mem_deg z n) ⊤ _).trans ((congrFun Rough.fault_eq _).ge.trans (near 𝔸 rfl _ rfl)))
  refine ((Rough.ex_map ((Z n).1 _).mkQ _ ⊥).trans (congrArg _ (Submodule.ker_mkQ _))).ge.trans (Rough.dim_submodule_mono ?_)
  rintro _ ⟨v, m, rfl⟩
  exact ⟨trivial, (Submodule.mem_iInf _).2 fun i => (Submodule.Quotient.mk_eq_zero _).2 (Finset.inf_le (f := fun i => (z i).endo.pull Z) (mem_univ i) n _ m)⟩

end Stage

end FormsAsCovers.Summit.Products.Lat
