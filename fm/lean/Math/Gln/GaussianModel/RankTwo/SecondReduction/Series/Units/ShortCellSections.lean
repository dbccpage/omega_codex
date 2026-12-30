import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.LocalValuedField
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Saturated.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.JetRankBound

noncomputable section
namespace RankTwoForms.Integers.Cells
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology ValuedField Square Planes Taylor
open Real (exp log)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L} {Φ : HugePrime Q W}
  {ι : Type} [Finite ι] {p : RayPrime} {θ ε b : ℝ} {S : Set Site} {A : L.Sub ι}

theorem Local.excess_sub_excess_red_le_excess_val_sup (x : Local Φ p) (h : 0 < θ) (X Y : L.Sub ι) :
    exc X Y - exc (x.red θ X) (x.red θ Y) ≤ exc (val x.v (X ⊔ Y)) (val x.v X ⊔ val x.v Y) := by
  grw [← x.excess_val_le_excess_red h, excess_of_ge₂ ((val x.v).sup_le X Y)]; simp [exc]

theorem Local.red_sup_pow (x : Local Φ p) (h : 0 < θ) {E : L.Sub Unit} (a : On Sᶜ A) (e : On S E) :
    x.red θ (A ⊔ E.pow ι) = x.red θ A ⊔ (x.red θ E).pow ι := (x.red θ).eq_of_ge (by rw [← Lax.map_pow]; exact Lax.sup_le ..) <| by
  have c := corank_sup_redMod h (x.point.on e) ((x.red θ).on a)
  simp only [excess_of_ge₂ le_top, rk_top, Spec.rk_eq, ← x.red_apply] at c
  linarith [rk_sup_add_inf A (E.pow ι), rk_inf_pow (On.indep_compl e a).symm, rk_pow (ι := ι) E]

theorem Local.excess_layer_bound (x : Local Φ p) (h : 0 < θ) {M : (x.K.Red θ).Sub ι} {E E' : L.Sub Unit} (m : On Sᶜ M) (a : On Sᶜ A) (e : On S E) (e' : On S E')
    (l : E' ≤ E) (N : L.Sub ι) : exc M (x.red θ (N ⊔ E.pow ι)) + (rk E - rk E') * exc M (x.red θ A) ≤ exc M (x.red θ (N ⊔ E'.pow ι)) +
      exc (val x.v (N ⊔ E.pow ι)) (val x.v (N ⊔ E'.pow ι) ⊔ val x.v (E.pow ι)) + exc (N ⊓ E.pow ι ⊔ E'.pow ι) (A ⊔ E'.pow ι) := by
  have le : E'.pow ι ≤ E.pow ι := by gcongr
  have k := excess_inf_redMod_eq_sub_rank_mul (M := M) h (x.point.on e) ((x.red θ).on a) (x.point.on e') m (x.point.mono l)
  rw [← x.red_apply, ← x.red_apply, ← x.red_sup_pow h a e', x.point.rk_eq, x.point.rk_eq, ← Lax.map_pow] at k
  have s := x.excess_sub_excess_red_le_excess_val_sup h (N ⊔ E'.pow ι) (E.pow ι)
  rw [sup_assoc, sup_eq_right.2 le, ← (x.red θ).dist_inf, dist_comm] at s
  set y := x.red θ
  have t : exc (M ⊓ y (E.pow ι)) (y (N ⊔ E'.pow ι) ⊓ y (E.pow ι)) ≤ exc M (y (N ⊔ E'.pow ι)) - exc M (y (N ⊔ E.pow ι)) := calc
    _ ≤ exc (M ⊓ y (N ⊔ E.pow ι) ⊓ y (E.pow ι)) (y (N ⊔ E'.pow ι) ⊓ y (E.pow ι)) := by rw [inf_assoc, inf_eq_right.2 (y.mono (le_sup_right (a := N)))]
    _ ≤ _ := by grw [excess_inf_right_le, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (y.mono (sup_le_sup_left le N))]; simp [excess_eq_rank_sub_rank_inf₂]
  have r := y.excess_spec_le ((N ⊔ E'.pow ι) ⊓ E.pow ι) (A ⊔ E'.pow ι)
  nth_rw 2 [show (N ⊔ E'.pow ι) ⊓ E.pow ι = N ⊓ E.pow ι ⊔ E'.pow ι by rw [sup_comm, sup_inf_assoc_of_le _ le, sup_comm]] at r
  grw [← k, excess_triangle₄ (M ⊓ _) (y (N ⊔ E'.pow ι) ⊓ y (E.pow ι)), t, excess_triangle₄ (_ ⊓ y (E.pow ι)) (y ((N ⊔ E'.pow ι) ⊓ E.pow ι)), r, excess_le_dist₂ (_ ⊓ _), s]
  linarith

theorem eventually_factor {P : Q.Factor → Prop} (h : ∀ᶠ F in Q.wide, P F) : ∀ᶠ z in Q.sectionsOf A, P z.1 :=
  (tendsto_comap.eventually h).filter_mono inf_le_left

variable [Q.Saturated] (a : Θ.field A) (c : S.Countable)
include a c

theorem exists_wide {P : Q.Factor × L.Sub ι → Prop} (h : ∀ᶠ z in Q.sectionsOf A, P z) :
    ∀ᶠ F in wide Q S, ∃ g N, (∀ s ∈ S, g s = s) ∧ P (F.copy g, perm g N) := by
  obtain ⟨w, T, cT, h⟩ := Saturated.exist a h
  refine eventually_wide_iff.2 ⟨w, fun F l d => ?_⟩
  obtain ⟨g, fix, d⟩ := exists_copy c F.countable cT d.symm
  obtain ⟨N, h⟩ := h (F.copy g) (by simpa) (by simpa)
  exact ⟨g, perm g⁻¹ N, fix, by simpa⟩

variable (Φ p) (o : On S A) (e : 0 < ε)
include o e

theorem mul_mass_mul_le_width_mul_excess : ∀ᶠ α in Square.thin, ∀ u (k : ℕ), ∀ᶠ z in Q.sectionsOf A, ∀ (x : Local Φ p) θ (M : (x.K.Red θ).Sub ι), 0 < θ → On S M →
    k * mass α * (exc M (x.red θ (Θ.tr u A)) - ε) ≤ z.1.width * exc M (x.red θ (z.2 ⊔ (z.1.K ((k : ℝ) • shift u α)).pow ι)) := by
  filter_upwards [Saturated.layer (Q := Q) a (half_pos e), eventually_thin one_pos] with α h t u k
  induction k with
  | zero => exact .of_forall fun z _ _ _ _ _ => by simpa using mul_nonneg z.1.width_pos.le (exc_nonneg ..)
  | succ k ih => ?_
  have q := t.toProfile.shift u; have r := q.smul k.cast_nonneg
  have le : (k : ℝ) • shift u α ≤ (k : ℝ) • shift u α + shift u α := le_add_of_nonneg_right q.1
  filter_upwards [ih, h _ u r, Saturated.clean a r (r.add q) le (mul_pos (half_pos e) t.pos), eventually_factor (Q.wide_le ((k + 1) * mass α)),
    eventually_factor (P := fun F => Disjoint S F.sites) ⟨0, S, c, fun _ _ => id⟩] with ⟨F, N⟩ ih h cl w d x θ M pos m
  dsimp only at *
  have := Θ.on_tr u a o
  have s := x.excess_layer_bound (A := Θ.tr u A) pos (M := M) (by sites) (by sites) (F.on_K _) (F.on_K _) (F.K_anti r (r.add q) le) N
  grw [show exc (N ⊓ (F.K _).pow ι ⊔ _) (Θ.tr u A ⊔ _) ≤ dist (F.between _ _ N) (F.between ((k : ℝ) • shift u α) _ (Θ.tr u A)) from
    (excess_mono₃ le_rfl (sup_le_sup_right inf_le_left _)).trans (excess_le_dist₂ ..)] at s
  have r₁ := F.rk_K r (by simp; linarith [t.pos]); have r₂ := F.rk_K (r.add q) (by simp [mass_add r q]; linarith)
  simp only [mass_add r q, mass_smul, mass_shift] at r₁ r₂
  rw [Nat.cast_succ, add_smul, one_smul]
  linear_combination mul_le_mul_of_nonneg_left s F.width_pos.le + ih x θ M pos m + h + cl x.v + exc M (x.red θ (Θ.tr u A)) * (r₂ - r₁)

theorem le_excess_cell (pos : 0 < b) (u t : Posn) : ∀ᶠ ℓ in 𝓝[>] 0, ∀ χ, Square.Profile χ → ∀ᶠ z in Q.sectionsOf A,
    ∀ (x : Local Φ p) θ (M : (x.K.Red θ).Sub ι), 0 < θ → On S M → x.red θ (z.1.K χ) ≤ x.red θ (z.1.K (shift t (cell u ℓ b))) →
      b * mass (cell u ℓ 1) * (exc M (x.red θ (Θ.tr (u + t) A)) - ε) ≤
        z.1.width * exc M (x.red θ (z.2 ⊔ (z.1.K χ).pow ι) ⊔ (x.red θ (z.1.K (shift t (cell u ℓ b)))).pow ι) := by
  obtain ⟨δ, d, h⟩ := eventually_thin_iff.1 (mul_mass_mul_le_width_mul_excess Φ p a c o (half_pos e))
  obtain ⟨k, big⟩ := exists_nat_gt (exp (-u.1) * b / δ)
  have z : (0 : ℝ) < k := lt_trans (by positivity) big
  filter_upwards [eventually_mem_nhdsWithin.and (tendsto_sideOf.eventually (Ioo_mem_nhdsGT d))] with ℓ l χ q
  have m := mass_cell_pos (u := u) l.1
  have r := (profile_cell (u := u) (ℓ := ℓ) pos.le).shift t
  specialize h (shift (-u) (cell u ℓ (b / k))) ⟨(profile_cell (by positivity)).shift _, by rw [mass_shift, mass_cell]; positivity,
    fun σ => (cell_le_strip (by positivity) _).trans (by
      rw [strip_apply, ← mul_div_assoc]; split_ifs; exacts [((div_lt_comm₀ d z).1 big).le, d.le]),
    fun n => by simpa using ((norm_lt_of_mem_boxAt (mem_of_cell n)).trans l.2.2).le⟩ (u + t) k
  rw [shift_shift, neg_add_cancel_left, ← shift_smul, mass_shift, mass_cell, cell_eq_smul (a := b / k), smul_smul, ← mul_assoc, mul_div_cancel₀ _ z.ne', ← cell_eq_smul] at h
  filter_upwards [h, Saturated.clean a q (q.sup r) le_sup_left (ε := b * mass (cell u ℓ 1) * (ε / 2)) (by positivity)] with ⟨F, N⟩ h cl x θ M n oM le
  dsimp only at *
  have s := x.excess_sub_excess_red_le_excess_val_sup n (N ⊔ (F.K (χ ⊔ shift t (cell u ℓ b))).pow ι) ((F.K χ).pow ι)
  rw [← (x.red θ).dist_sup, sup_assoc, sup_eq_right.2 (show (F.K (χ ⊔ _)).pow ι ≤ (F.K χ).pow ι by rw [F.K_sup q r]; gcongr; exact inf_le_left)] at s
  have w := F.width_pos
  specialize h x θ M n oM; specialize cl x.v
  set y := x.red θ
  have k : (y (F.K (shift t (cell u ℓ b)))).pow ι ≤ y (N ⊔ (F.K (shift t (cell u ℓ b))).pow ι) := by rw [← Lax.map_pow]; exact y.mono le_sup_right
  replace s : exc (y (N ⊔ (F.K χ).pow ι)) (y (N ⊔ (F.K (shift t (cell u ℓ b))).pow ι)) ≤ _ := ((excess_mono₃ le_rfl (sup_le
    (y.mono (by rw [F.K_sup q r]; gcongr; exact inf_le_right)) (by grw [Lax.map_pow, le, k]))).trans (excess_le_dist₂ ..)).trans s
  grw [excess_triangle₄ M (y (N ⊔ (F.K χ).pow ι) ⊔ (y (F.K (shift t (cell u ℓ b)))).pow ι) (y (N ⊔ _)), GaussianFoundations.excess_sup_le₂, s, excess_eq_zero₂.2 k] at h
  linarith

end RankTwoForms.Integers.Cells
