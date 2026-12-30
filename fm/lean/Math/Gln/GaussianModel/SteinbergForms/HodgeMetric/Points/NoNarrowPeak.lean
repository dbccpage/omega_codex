import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.LabelIdealRational

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Filling.FilledFibreForms
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Ω K : Lin} [Tensor Ω] [Tensor K] [ValuedField K] {Y : Filling.Fibre n K} {G : Type} [Group G] {T : Y.Toric G}
  {k : SubField K} {φ : Y.Pt → SitedFieldEmbedding Ω K} {j : Fin 2} {η : ℝ}

variable (T φ j) in
def Degenerate : Prop := ∀ (X : Ω.Sub Unit) (r r'), ∀ ε > 0, ∃ w : Fin 2 → ℝ, w j ≤ ε ∧ ∃ a ∈ Y.forms (std n w),
  ∀ v ∈ ({deep T r, deep T r'} : Set _), (v.mean fun y => dist (Bop.val (a y)).range (φ y X)) ≤ ε

theorem Degenerate.spanning (h : Degenerate T φ j) (p : 0 < η) (r r') :
    Spanning k φ .univ {deep T r, deep T r'} (atTop.map fun B i => if i = j then η else B) := by
  refine ⟨_, Y.countable, by simp, fun X o ε q => ?_⟩
  obtain ⟨w, l, a, m, d⟩ := h X r r' _ (lt_min q (mul_pos q p))
  obtain ⟨S, s, c, o⟩ := On.exists_countable o
  obtain ⟨S', c', o'⟩ := Y.exists_on m
  obtain ⟨g, f, e⟩ := exists_perm_disjoint c c' Y.countable (Set.subset_compl_iff_disjoint_left.1 s)
  refine eventually_map.2 (((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (w i / ε))).mono fun B b =>
    ⟨fun _ => ite_nonneg p.le b.1, g • a, trivial, ⟨Y.forms_mono ?_ (Y.perm_mem g m), fun y => ((o' y).perm g).mono e.subset_compl_left⟩,
      fun v m => le_trans (v.mean.congr fun y => ?_).le ((d v m).trans (min_le_left ..))⟩)
  · rw [← sub_nonneg, ← map_sub]
    refine Filling.Divisor.std_nonneg (sub_nonneg.2 fun i => ?_)
    dsimp; split_ifs with e; exacts [e ▸ l.trans (min_le_right ..), (div_le_iff₀' q).1 (b.2 i)]
  refine .trans ?_ ((perm g).isometry.dist_eq ..)
  rw [On.fixed ((φ y).on o) f]; simp

theorem Separates.not_degenerate {l m : Filter (SitedFieldEmbedding Ω K)} (h : Separates k (1 / 2) l m) : ∃ U ∈ l, ∃ U' ∈ m, ∀ {r : Fin 2 → ℝ} {ρ u γ : ℝ} {b a},
    0 < ρ → 0 ≤ u → 0 < γ → 0 ≤ b → a ∈ Y.forms (std n b) → let v (t : ℝ) := deep T (Function.update r j t)
    (∀ t ∈ ({0, ρ, 2 * ρ} : Set ℝ), ∀ᶠ y in (v t).mean.ae, (a y).lattice ≤ ball 0) → (∃ᶠ y in (v ρ).mean.ae, φ y ∈ U ∧ ball u ≤ (a y).lattice) →
      (∀ᶠ y in (v (2 * ρ)).mean.ae, φ y ∉ U' → (a y).lattice ≤ ball (2 * (u + γ))) → ¬Degenerate T φ j := by
  obtain ⟨U, m, U', m', peak⟩ := h.peaks (φ := φ)
  refine ⟨U, m, U', m', fun {r ρ u γ b a} ρ0 u0 γ0 b0 f => ?_⟩
  intro v int big small d
  wlog o : Off Y.sites a generalizing a
  · obtain ⟨g, o⟩ := Y.exists_off Y.countable f
    exact this (Y.perm_mem g f) (by simpa only [Pi.smul_apply, Bop.lattice_perm, move_le_ball]) (by simpa using big) (by simpa using small) o
  replace f := IsForm.mk f o
  have η0 := div_pos γ0 ρ0
  obtain ⟨C, C0, wide⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (b i / (γ / ρ)))).exists
  obtain ⟨ε, ε0, tiny⟩ := exists_pos_mul_lt (mul_pos ((v ρ).mean.frequently_iff.1 big) (half_pos γ0)) ((1 + C) ^ (2 * (n - 1)) + 1)
  obtain ⟨N, ⟨_, B, _, P, p⟩, N0⟩ := ((eventually_map.1 (peak (d.spanning η0 (Function.update r j ρ) (Function.update r j (2 * ρ)))
    (2 * (u + γ)) (by positivity) ε ε0)).and (eventually_ge_atTop (γ / ρ))).exists
  have w₁ (i) : γ / ρ ≤ (fun i => if i = j then γ / ρ else N) i := by dsimp; split <;> linarith
  have w₂ : (fun i => if i = j then γ / ρ else N) j = γ / ρ := by simp
  generalize (fun i => if i = j then γ / ρ else N) = w at *
  have w0 (i) := η0.trans_le (w₁ i)
  have lo := ((p (v ρ) (.inl rfl)).2 f (by simpa) (int ρ (by simp)) (u + γ / 2) ⟨by positivity, by linarith⟩).1
  have hi := ((p (v (2 * ρ)) (.inr rfl)).2 f (by simpa) (int _ (by simp)) _ ⟨by positivity, le_rfl⟩).2
  rw [Weight.congr_ae _ (f := (φ ⁻¹' U')ᶜ.indicator fun y => lenIn 0 (2 * (u + γ)) (a y)) (g := fun _ => 0)
    (small.mono fun y h => Set.indicator_apply_eq_zero.2 fun m => len_of_le (inf_le_left.trans (h m))),
    Weight.const, mul_zero, zero_add] at hi
  have mean := (v ρ).mean.mono (f := {y | φ y ∈ U ∧ ball u ≤ (a y).lattice}.indicator fun _ => γ / 2) (g := (φ ⁻¹' U).indicator fun y => lenIn 0 (u + γ / 2) (a y))
    fun y => Set.indicator_apply_le' (fun h => by
      rw [Set.indicator_of_mem (s := φ ⁻¹' U) h.1]
      exact le_trans (by rw [len_ball_ball (by linarith)]; simp) (len_mono_left (le_inf h.2 (ball_le_ball u0)) _)) fun _ => Set.indicator_nonneg (fun _ _ => len_nonneg ..) _
  have le : B (above (v ρ) _ 0) ≤ B (above (v (2 * ρ)) _ 0) := by
    simpa using P.twist_le (t := 0) ((twist_zero _).trans_le (above_le_above T (D := std n w) (r := Function.update r j ρ) (r' := Function.update r j (2 * ρ)) (s := 0) (t := 0)
      (fun i => by simpa using (w0 i).le) (by rw [Fintype.sum_eq_single j (by simp +contextual)]; simp [two_mul, ρ0.le])))
  have back : above (v ρ) (std n w) 0 ≤ above (v 0) _ (-γ) := above_le_above T (fun i => by simpa using (w0 i).le)
    (by rw [Fintype.sum_eq_single j (by simp +contextual)]; simp [ρ0.le, ρ0.ne', w₂])
  have conc := (inf_le_inf_right _ (((P.le_above (v ρ)).trans back).trans (above_le_vanishingModule _ f (int 0 (by simp))))).trans
    (vanishingModule_deep_inf_le T (τ := 1 / 2) (r' := Function.update r j (2 * ρ)) (ρ := Function.update r j ρ) (t := 2 * (u + γ)) (u := u + γ / 2) (by norm_num)
      (by ext i; by_cases e : i = j <;> simp [e] <;> ring) (by linarith) w b a)
  have wi := (above_within _ _ 0 (2 * (u + γ))).mono (P.le_above (v (2 * ρ))) (above_le_vanishingModule _ f (int _ (by simp)))
  have := (lo.trans ((len_mono_right _ conc (.inf .rfl (le.trans_within wi))).trans ((ValuedField.len_inf ..).trans_le (len_mono_left le _ wi)))).trans hi
  have pos := Y.rk_frame_pos (D := std n w) fun i => by simpa using w0 i
  grw [← mean, Weight.indicator_const, rk_frame_le (D := _ + _) (E := std n w) (t := 1 + C) (by positivity) fun i => by
    simp; nlinarith [(div_le_iff₀ η0).1 (wide i), w₁ i]] at this
  nlinarith

end SteinbergForms.Cover.Points
