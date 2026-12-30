import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.IntervalSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Statement

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Middle
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Set
open scoped ENNReal NNReal Grand.Volume
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P : Type} [Divisors P] {d N k ν : ℕ}
  {X : Summit.Model P d} [Variety.Consts (Legs c) X.self.Fn] {u : ℚ} {ε r C : ℝ} {cell : Set c.𝔾}

theorem le_div_mul_add_of_cell_bounds {I B : Formal c.R k} {σ : Bool → Formal c.R k → ℝ} {s : Bool → ℝ} (pN : 0 < N) (pν : 0 < ν) (pr : 0 ≤ r) (pu : 0 ≤ u) (one : 1 ∈ cell) (sum : s true + s false ≤ ε)
    (near : ∀ g ∈ cell, ∀ e ∈ Icc 0 u, ∀ i, |ν * σ i ((I.along (c.act g)).twist e) - s i| ≤ ε)
    (h : HasSmallDefect c (fun i P => ν * (σ i P / N)) cell u (3 * ε / N) I → ∀ i, ν * (σ i B / N) ≤ r * (ν * (σ i I / N) + C * (3 * ε / N))) (i) :
    σ i B ≤ r / ν * (s i + (1 + 3 * C) * ε) := by
  have self (i) := abs_le.1 (near 1 one 0 ⟨le_rfl, pu⟩ i)
  rw [show (I.along (c.act 1)).twist 0 = I by simp [Formal.twist, Row.along, c.act_one]] at self
  have pε : 0 ≤ ε := by linarith [(self i).1, (self i).2]
  simp only [← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right (Nat.cast_pos (α := ℝ) |>.2 pN)] at h
  replace h := h ⟨by rw [← add_div]; gcongr; linarith [(self true).2, (self false).2],
    fun i g m e l => by rw [← add_div]; gcongr; linarith [(self i).1, (abs_le.1 (near g m e l i)).2]⟩ i
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]; linear_combination h + r * (self i).2

theorem Input.IsLinked.mono {far : Bool} {E : Scene c X N far} {T m} {D : Input E T m} {a F 𝓣} (h : D.IsLinked a F 𝓣 ε) (l : ε ≤ r) : D.IsLinked a F 𝓣 r :=
  have l := ENNReal.ofReal_le_ofReal l; ⟨(h.total · · · |>.trans l), (h.single · · · |>.trans l), (h.defect · · |>.trans l)⟩

theorem exists_scale {v : ℚ} (pos : 0 < v) (pν : 0 < ν) {p : ScaledLengthModel c.M.X → Prop} (h : ∀ᶠ μ in scaledLengthModels c.M.X, p μ) :
    ∃ (μ : ScaledLengthModel c.M.X) (J j i : ℕ), p μ ∧ J * μ.ν = 1 ∧ (j + 1 : ℝ) * μ.ν = ν ∧ (i + 1 : ℝ) * μ.ν = v := by
  obtain ⟨μ, J, eq, h⟩ := Bridge.exists_comapScaledLengthModel (m := (v.den : ℝ)⁻¹) (by have := v.den_pos; positivity) h
  have ne : J ≠ 0 := Nat.cast_ne_zero.1 (left_ne_zero_of_mul (eq.trans_ne (by simp)))
  obtain ⟨j, a⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero (mul_ne_zero pν.ne' v.den_ne_zero) ne)
  obtain ⟨i, b⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 pos.ne')) ne)
  refine ⟨μ, v.den * J, j, i, h, ?_⟩
  simp only [← Nat.cast_add_one, ← a, ← b, Nat.cast_mul, mul_assoc, eq]
  simp [abs_of_pos (Rat.num_pos.2 pos), Nat.cast_natAbs, -Int.cast_abs, Rat.cast_def, div_eq_mul_inv]

section
variable {l l' j : ℕ} {far : Bool} {E : Scene c X N far} {p : Range c} {K : ℝ≥0} {η₀ η δ δ₁ : ℝ} {𝓐 : Finset (Op (Sht (matrices Ω) n))} {s : Scheme.Size k l l' p.𝓓} {Y : ShortPresentation p K η₀ 𝓐 s ν η}
  {D : Input E p.T p.m} (B : D.Built Y.slow s) (pν : 0 < ν) {a t w τ : ℚ} {Q Q' : Formal c.R (s.K + 1)} {o : Bool}
set_option maxHeartbeats 800000

theorem finite_total : E.T.G (⊤ : Submodule _ (Input.Built.total D Y.slow).W) ⊥ ≠ ∞ := by
  rw [← Submodule.pi_top univ, ← Submodule.pi_univ_bot, E.T.G.pi]; exact ENNReal.sum_ne_top.2 fun b _ => Input.Built.finite b.1

include pν

theorem exists_core (few : N ≤ p.N) (pos : 0 ≤ p.δ ∧ ∀ a ∈ p.𝓑, 0 ≤ a) (fits : Q.Fits (sections _) u) (ma : a ∈ p.𝓑) (mt : t ∈ p.𝓓) (lo : p.w ≤ t) (hi : t + a ≤ p.τ) (one : 1 ≤ τ)
    (top : τ ≤ p.τ) (small : 4 * p.δ ≤ δ) (pr : 0 ≤ r) {κ : ℝ≥0} (slim : letI M := ((Input.Built.total D Y.slow).present s).side o
      ∀ᶠ μ in scaledLengthModels c.M.X, Q.HasCore M (times E.T.G ν) μ.π τ fun A => r.toNNReal * κ * (interior c M a).rest M (times E.T.G ν) A μ.π t) :
    ∃ R, letI M := E.terms.lift ⟨0, Q.gen, R⟩; Q.IsCore R ∧ B.sheet.IsProduct M ∧ B.sheet.LengthBoundedModThick M o a t (r / ν * κ) δ := by
  obtain ⟨μ, -, i, -, ⟨charts, has, R, core, le⟩, -, copies, -⟩ := exists_scale one_pos pν (Y.charts.and ((Y.slow.eventually p.τ).and slim))
  obtain ⟨χ, -, works⟩ := charts i copies
  have rel : Rows R := ⟨fits.rel.1.subset core.le, fun x m => fits.rel.2 x (core.le m)⟩
  rw [core.e] at le
  have := ShortPresentation.Serves.rests (Y := Y) (i := o) (r := r.toNNReal * κ) D ⟨has, copies, pos, works⟩ few B pν fits.gen rel (core.const · <| .inl ·) (core.const · <| .inr ·)
    ma mt lo hi (one.trans top) small fun U h => (le U h 1 one).trans (by rw [ENNReal.coe_mul])
  rw [NNReal.coe_mul, Real.coe_toNNReal _ pr, mul_div_right_comm] at this
  exact ⟨R, core, B.isProduct fits.gen rel (core.const · <| .inl ·) (core.const · <| .inr ·), this⟩

theorem rank_le (pN : 0 < N) (pr : 0 ≤ r) (pu : 0 ≤ u) (one : 1 ∈ cell) (pT : 0 ≤ p.T) (pa : 0 ≤ a) (ma : a ∈ p.𝓑) (lo : p.w ≤ w) (hi : τ + a ≤ p.τ) (pδ : 0 ≤ p.δ) (small : 3 * p.δ < δ)
    (blur : letI M := ((Input.Built.total D Y.slow).present s).side o; ∀ σ, IsBracket M (times E.T.G ν) ((Finset.Icc 1 N).image (↑)) u σ →
      (∀ i, IsTaut M (times E.T.G ν) ((Finset.Icc 1 N).image (↑)) u (σ i)) → HasSmallDefect c σ cell u (3 * ε / N) (interior c M a) → ∀ i, σ i Q ≤ r * (σ i (interior c M a) + C * (3 * ε / N)))
    (σ : Bool → _) (x : Bool → ℝ) (rank : ∀ i, Ranks.IsRank E.T.𝒰 N (σ i)) (sum : x true + x false ≤ ε)
    (given : ∀ g ∈ cell, ∀ M, B.sheet.Alike M ν o g a w τ δ K η₀ 𝓐 → ∀ e ∈ Icc 0 u, ∀ i, letI M' : Formal _ B.sheet.k := ⟨e - a, M.gen, M.rel⟩
      |ν * σ i (Subs.sp (B.sheet.reading.top M') (B.sheet.reading.bot M')) - x i| ≤ ε) : ∀ i, σ i (B.sheet.reading.mod E.terms Q) ≤ r / ν * (x i + (1 + 3 * C) * ε) := by
  replace blur := blur _ (bracket_times ν ((B.hasFormalLengths_presentation o).isBracket finite_total B.sheet.reading rank pN.ne') (by positivity))
    fun i => taut_times ν ((B.hasFormalLengths_presentation o).isTaut finite_total B.sheet.reading (rank i) pN.ne')
  rw [NNReal.coe_natCast] at blur
  refine le_div_mul_add_of_cell_bounds (c := c) (σ := fun i P => σ i (B.sheet.reading.mod E.terms P)) (B := Q) pN pν pr pu one sum (fun g m e l i => ?_) blur
  have := given g m _ (B.alike pν pT pa ma lo hi pδ small o g) e l i
  rw [← neg_add_eq_sub a e] at this; exact this

theorem rank_near (pN : 0 < N) (linked : ∀ σ, IsTaut (((Input.Built.total D Y.slow).present s).side true) (times E.T.G ν) ((Finset.Icc 1 N).image (↑)) u σ → |σ Q - σ Q'| ≤ r * (δ₁ / N))
    (σ) (rank : Ranks.IsRank E.T.𝒰 N σ) : |σ (B.sheet.reading.mod E.terms Q) - σ (B.sheet.reading.mod E.terms Q')| ≤ r / ν * δ₁ := by
  have := linked _ (taut_times _ ((B.hasFormalLengths_presentation true).isTaut finite_total B.sheet.reading rank pN.ne'))
  generalize σ (B.sheet.reading.mod E.terms Q) = x, σ (B.sheet.reading.mod E.terms Q') = y at this
  rw [← mul_sub, ← sub_div, abs_mul, abs_div, NNReal.abs_eq, Nat.abs_cast, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]; exact this
end

variable (c X) in
set_option maxHeartbeats 1000000 in
theorem blurs : Blurs c X := by
  classical
  obtain ⟨A, C, h⟩ := thickens c
  refine ⟨A, 1 + 3 * C, fun N τ u ε cell K pN high pu pε near => ?_⟩
  obtain ⟨w, pw, h⟩ := h (𝓓 := (Finset.Icc 1 N).image (↑)) (τ := τ) (ε := 3 * ε / N) K ((Finset.nonempty_Icc.2 pN).image _)
    (Finset.forall_mem_image.2 fun t m => (Finset.mem_Icc.1 m).imp Nat.cast_pos.2 fun l => (Nat.cast_le.2 l).trans_lt high) pu (div_pos (mul_pos three_pos pε) (Nat.cast_pos.2 pN)) near
  refine ⟨w, pw, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul (A : ℚ)).tendsto 0).eventually_le_const ((mul_zero _).trans_lt (half_pos pw)))]
    with v ⟨κ, _, _, h⟩ (pv : 0 < v) (narrow : A * v ≤ w / 2)
  refine ⟨κ, fun a ma m T pT w₂ pw₂ τ₂ δ₂ pδ₂ => ?_⟩
  obtain ⟨_, -, -, -, 𝓤, window, _, -, _, -, r, pr, h⟩ := h _ one_pos
  obtain ⟨x, px, x₁, x₂⟩ := ((eventually_le_nhds (half_pos pw)).and (eventually_le_nhds pw₂)).exists_gt
  obtain ⟨y, py, y₂, y₃, y₄⟩ : ∃ y > (0 : ℝ), y ≤ δ₂ / 4 ∧ y ≤ 1 / 8 ∧ y ≤ w / 16 :=
    Filter.Eventually.exists_gt (by clear h; refine .and ?_ (.and ?_ ?_) <;> exact eventually_le_nhds (by positivity))
  obtain ⟨z, z₁, z₂, z₃⟩ : ∃ z, T ≤ z ∧ τ + a ≤ z ∧ τ₂ + a ≤ z := ⟨T ⊔ ((τ + a) ⊔ (τ₂ + a)), le_sup_left, le_sup_of_le_right le_sup_left, le_sup_of_le_right le_sup_right⟩
  have top : τ ≤ z := (le_add_of_nonneg_right ma.1).trans z₂
  let p : Range c := ⟨m, N, 𝓤, {a, A * v + a}, T, x, z, y, ∅⟩
  have inside : ↑p.𝓓 ⊆ Icc x z := fun t m => ⟨x₁.trans ((half_le_self pw.le).trans (window t m).1), (window t m).2.trans top⟩
  have pA : 0 ≤ A * v := mul_nonneg A.cast_nonneg pv.le
  have pB : ∀ b ∈ p.𝓑, 0 ≤ b := (Finset.forall_mem_insert ..).2 ⟨ma.1, fun _ m => (add_nonneg pA ma.1).trans (Finset.mem_singleton.1 m).ge⟩
  have first : a ∈ p.𝓑 := Finset.mem_insert_self ..
  obtain ⟨K₂, η₀, pη₀, plans⟩ := exists_plan p ⟨pT.1, z₁⟩ inside pB px py (empty_subset _) finite_empty nofun one_pos
  refine ⟨K₂, η₀, pη₀, fun 𝓐 => ?_⟩
  obtain ⟨_, _, _, s, ν, pν, -, plans⟩ := plans 𝓐
  obtain ⟨η, pη, h⟩ := h (ν * (p.M * (c.Y.G (c.Y.Γ p.w) ⊥).toNNReal)) s.K
  obtain ⟨Y⟩ := plans η pη
  obtain ⟨μ, -, j, -, ⟨charts, has⟩, -, copies, -⟩ := exists_scale one_pos pν (Y.charts.and (Y.slow.eventually z))
  obtain ⟨χ, -, works⟩ := charts j copies
  have serves : Y.Serves μ χ := ⟨has, copies, ⟨py.le, pB⟩, works⟩
  refine ⟨_, div_pos pr (Nat.cast_pos.2 pν), ν, pν,
    fun _ E D inner => ?_⟩
  change Input E p.T p.m at D
  obtain ⟨B⟩ : Nonempty (D.Built Y.slow s) := inferInstance
  have slow := serves.isSlow (w := w) D le_rfl pT.1 ((add_le_add pT.2 x₁).trans (add_halves w).le)
  replace inner (j) := serves.isInner D le_rfl (inner j) pA first (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ((add_le_add x₁ narrow).trans (add_halves w).le) z₂
    ⟨show 8 * y ≤ _ by linarith only [y₃], show 16 * y ≤ _ by linarith only [y₄]⟩
  replace h := h a ma (times E.T.G ν) ((Input.Built.total D Y.slow).present s) fun j => ⟨slow j, inner j⟩
  obtain ⟨t, mt, Q, blur, linked, slim⟩ := h
  refine ⟨B.sheet, Q, ⟨B⟩, B.isSound, ⟨t, window t mt, fun j => ⟨(blur j).1, ?_⟩⟩, fun j => ⟨?_, ?_⟩⟩
  · exact exists_core (Y := Y) B pν le_rfl ⟨py.le, pB⟩ (blur j).1 first mt (inside mt).1
      ((add_le_add (window t mt).2 le_rfl).trans z₂) ((Nat.one_le_cast.2 pN).trans high.le) top (show 4 * y ≤ _ by linarith only [y₂]) pr.le (slim.mono fun _ h => (h j).1)
  · exact ((B.hasFormalLengths_presentation j).subquotient_fit_lift B.sheet.reading (blur j).1).isFit
  · exact rank_le (Y := Y) B pν pN pr.le pu.le (mem_of_mem_nhds near) pT.1 ma.1 first x₂ z₃ py.le (show 3 * y < _ by linarith only [y₂, pδ₂]) fun σ b _ => (blur j).2 σ b

end FormsAsCovers.Summit.Robustness.Middle
