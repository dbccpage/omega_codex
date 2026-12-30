import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.DegreeAdditivity
import Gln.GaussianModel.RankTwo.Descent.DirectImage.Defs

namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology
variable {Ω : Lin} [Tensor Ω] {S : GenericSurface Ω} {O W : Sys Ω} {T X : ℕ → Sys Ω} {κ : ℕ → ℝ} {t : ℕ → Finset (Sys Ω)} {a v y u γ ε δ Λ : ℝ}

theorem isBox_mono (h : IsBox S a ε W) (l : ε ≤ δ) : IsBox S a δ W := h.imp fun _ h => ⟨h.1.mono l l, h.2⟩

theorem isBox_over : IsBox S a ε W → W.Over S.const ⊤ := fun ⟨_, b, e⟩ => e ▸ .prod fun i _ => b.over i

theorem IsPadAt.weaken {t t'} (h : IsPadAt S t a ε O u) (s : t' ⊆ t) (l : ε ≤ δ) : IsPadAt S t' a δ O u :=
  ⟨h.pos, isBox_mono h.box l, fun i Λ p => (h.tilt i Λ p).trans (by gcongr), fun X m x Λ p => (h.hull X (s m) x Λ p).trans (by gcongr)⟩

variable (S) in
structure ArePads (t : ℕ → Finset (Sys Ω)) (a : ℝ) (T : ℕ → Sys Ω) (κ : ℕ → ℝ) : Prop where
  pos (n) : 0 < κ n
  pad : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, IsPadAt S (t n) a ε (T n) (κ n)

theorem ArePads.of_terms (h : ∀ n, IsPadAt S (t n) a (1 / (n + 1)) (T n) (κ n)) : ArePads S t a T κ :=
  ⟨fun n => (h n).pos, fun _ e => (small e).mono fun n => (h n).weaken subset_rfl⟩

theorem ArePads.box (h : ArePads S t a T κ) : S.variety.family.Box T fun _ => a := fun ε e =>
  (h.pad ε e).mono fun _ h => by simpa [IsBox] using! h.box

theorem ArePads.mono {t'} (h : ArePads S t a T κ) (s : ∀ n, t' n ⊆ t n) : ArePads S t' a T κ :=
  ⟨h.pos, fun ε e => (h.pad ε e).mono fun n h => h.weaken (s n) le_rfl⟩

variable [Complete Ω]

theorem ArePads.hullIn (h : ArePads S t a T κ) (x : S.variety.family.Over X) (m : ∀ᶠ n in hyperfilter ℕ, X n ∈ t n) (Λ) (l : 0 ≤ Λ) :
    S.variety.family.hullIn (T * X) κ Λ = S.variety.family.hullAt X (fun _ => a) Λ := by
  refine (S.variety.family.lim_eq ((tendsto_hullIn (h.box.even.over.mul x) h.pos l).congr_dist (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_))).symm
  filter_upwards [h.pad (ε / (1 + Λ)) (by positivity), x, m] with n h x m
  simpa [Real.dist_eq] using! (h.hull _ m x Λ l).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem exists_lists (x : S.variety.family.Over X) (a0 : 0 < a) : ∃ t, ∀ {T κ}, ArePads S t a T κ →
    S.variety.family.IsPad T κ (fun _ => a) ∧ S.variety.family.Absorbed (T * X) κ := by
  classical
  choose! B s s0 b le using fun (n : ℕ) (x : (X n).Over S.const ⊤) => S.absorbs (ε := 1 / (n + 1)) x (fun _ => a0) n.cast_nonneg (by positivity)
  refine ⟨fun n => {1, X n * ∏ i, B n i}, fun {T κ} h => ?_⟩
  have full := h.hullIn .one (by simp) (∏ _ : Fin 2, a) (by positivity)
  rw [mul_one, hullAt_one (fun _ => a0) (by positivity), min_self] at full
  have o := h.box.even.over
  suffices ab : S.variety.family.Absorbed (T * X) κ from ⟨⟨fun _ => a0, h.pos, h.box, full, ab.incl h.pos (o.mul x) o (incl_mul o x)⟩, ab⟩
  refine absorbed_of_mean h.box (fun _ => a0) h.pos full x fun Λ l ε e => ?_
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt (half_pos e) (2 / a ^ 2 + Λ)
  filter_upwards [h.pad δ d, x, small (half_pos e), small one_pos, Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop (Λ + 3))] with n h x e₁ e₂ big
  refine ⟨B n, s n, s0 n x, by simpa using! (b n x).mono (t' := ε) (η' := ε) (by linarith) (by linarith), ?_⟩
  have p := Finset.prod_pos (s := .univ) fun i _ => s0 n x i
  have o := Sys.Over.mul x (.prod (s := .univ) fun i _ => (b n x).over i)
  have le := le n x
  generalize ∏ i, s n i = u at p le
  have big : Λ + 3 ≤ n := big
  have := S.variety.pads_neBot a0
  have mono : S.hull (X n * ∏ i, B n i) (fun _ => a) (Λ * u) ≤ S.hull (X n * ∏ i, B n i) (fun _ => a) (n * u) :=
    le_of_tendsto_of_tendsto (S.variety.tendsto_pads a o (by positivity)) (S.variety.tendsto_pads a o (by positivity))
      ((S.variety.pads_over a).mono fun _ ⟨_, _⟩ => by dsimp only; gcongr; linarith)
  have lo : S.hull 1 _ _ ≤ S.hull _ _ _ + _ := hull_le_of_covers S.variety (Λ := n * u) (Sys.covers_mul S.variety.rich (F := ⊤) .one o) (Sys.Over.one.mul o) .one a0 (by positivity)
  rw [S.hull_one (fun _ => a0) (by positivity), one_mul, Fin.prod_const, min_le_iff] at lo
  have large : 1 ≤ 2 / a ^ 2 * u := by
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    obtain lo | lo := lo <;> nlinarith
  rw [mul_assoc, mul_comm (κ n), ← mul_assoc Λ, ← mul_assoc (1 + ε), ← div_le_iff₀ h.pos]
  refine (sub_le_iff_le_add.1 (le_of_abs_le (h.hull _ (by simp) o _ (by positivity)))).trans ?_
  linear_combination mono + le + u * e₁ + δ * large + u * lt

theorem exists_spanned (S : GenericSurface Ω) (v : ℝ) (a0 : 0 < a) (y0 : 0 < y) (g : 0 < γ) : ∃ η > 0, ∀ W, IsBox S v η W → ∃ t, ∀ O κ, IsPadAt S t a η O κ →
    ∃ t', ∀ O' κ', IsPadAt S t' y η O' κ' → Sys.Spanned S.const ((1 + y / (a + v)) ^ 2 * (κ' / κ)) γ (γ * κ') (O * W) O' := by
  classical
  by_contra! h
  choose W b h using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  have w := box_of_terms S.variety b
  obtain ⟨t, good⟩ := exists_lists w.even.over a0
  choose O κ o h using fun n => h n (insert (W n) (t n))
  replace o := ArePads.of_terms o
  obtain ⟨p, ab⟩ := good (o.mono (by simp))
  obtain ⟨Y, oy, span⟩ := (isPad_mul _ p w ab (o.hullIn w.even.over (by simp))).exists_spanned y0
  obtain ⟨t', good⟩ := exists_lists oy y0
  choose O' κ' o' h using fun n => h n (t' n)
  obtain ⟨p, ab⟩ := good (.of_terms o')
  exact (span _ _ p ab γ g).exists.elim h

end RankTwoForms.Descent.Image
