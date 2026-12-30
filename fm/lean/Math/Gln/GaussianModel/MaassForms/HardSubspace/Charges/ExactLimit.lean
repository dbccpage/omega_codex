import Gln.GaussianModel.MaassForms.HardSubspace.Charges.Centre
import Gln.GaussianModel.MaassForms.HardSubspace.Charges.Cube
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Limits
import Gln.GaussianModel.Foundations.Cube.InfinitelyManySites.CubeAxes

noncomputable section
namespace Maass.HardSubspace₂.Charges
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Split Equiv MeasureTheory Filter Topology
open GaussianFoundations.Cube (corner corner_compl corner_induction)
open GaussianFoundations.Cube.Fibre (vec inner_vec)
open scoped symmDiff
variable {s : Type} [Fintype s] [DecidableEq s] {B B' : ℝ} {L' : Lin} [World L']

theorem Centred.nonempty_cube {τ} {z : Finset s → L'.SubspaceFlag} (h : Centred B B' 0 τ z) (n : ∀ I, (z I).In (Neutral ·)) : Nonempty (Cube L' s (16 + 1024 * B)) := by
  have pos : (0 : ℝ) < 4⁻¹ := by simp
  have span := GaussianFoundations.Cube.Fibre.span (s := s) pos
  have E : Euclid (fun I => vec 4⁻¹ (corner I)) z := by
    refine ⟨fun I => ⟨Iᶜ, by simp [corner_compl], eq_of_le_of_mean_le (add_nonpos_iff.2 fun a b p =>
      rk_eq_zero.1 ((nonpos_of_mul_nonpos_right (h.meet I a b) p).antisymm (rk_nonneg _))) (by rw [mean_zero, mean_add]; linarith [h.mean I])⟩, fun I J => ?_⟩
    have e x : corner I x * corner J x = 1 / 4 - if x ∈ I ∆ J then 1 / 2 else 0 := by simp only [corner, Finset.mem_symmDiff]; grind
    refine le_of_eq_of_le ?_ (sub_nonpos.1 (h.pair I J))
    simp [inner_vec pos, e]; ring
  let q (ξ : s → ℝ) := ofVector (fun I => vec 4⁻¹ (corner I)) z (vec 4⁻¹ ξ)
  have add : Flag.Additive q := fun ξ η => by simp only [q, _root_.map_add]; exact E.add span ..
  have smul {c : ℝ} (p : 0 ≤ c) ξ : q (c • ξ) = c • q ξ := by simp only [q, _root_.map_smul]; exact E.smul span p _
  have cor I : q (corner I) = z I := E.single span I
  have maps (I : Set s) g (σ : s → s) (k : ∀ Z : Finset s, (∀ a ∈ I, ∀ b ∈ I, (a ∈ Z ↔ b ∈ Z)) → Conjugates g Z {x | σ x ∈ Z}) :=
    corner_induction I (p := fun ξ => τ g • q ξ = q (ξ ∘ σ)) (by simp [add.zero, Aut.smul_flag]) fun ξ c p Z a b => by
      rw [show (ξ + c • corner Z) ∘ σ = ξ ∘ σ + c • corner {x | σ x ∈ Z} by ext; simp [corner]]
      simp only [add _ _, smul p.le, cor, ← b, ← d2_eq_zero.1 ((h.gate (k Z a)).antisymm (d2_nonneg ..)), Aut.smul_flag, (isEmb_aut _).map_add, Flag.map_smul]
  have fourth {I J : Finset s} {c : ℝ} (e : (I ∆ J).card = 1) (p : 0 ≤ c) {ξ : s → ℝ} (k : ξ = c • (corner I + -corner J)) :
      Integrable (· ^ 4) (q ξ).law ∧ ∫ t, t ^ 4 ∂(q ξ).law ≤ (16 + 1024 * B) * c ^ 4 := by
    have a := (h.edge e).add (q (-corner J)); have b := (h.edge (symmDiff_comm I J ▸ e)).add (q (-corner J))
    rw [← cor, ← cor, add.add_neg, ← add] at a b
    obtain ⟨i, l⟩ := a.fourth b
    rw [k, smul p, Flag.smul_eq _ p, Flag.integral_comp _ _ (· ^ 4), law_comp, integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, mul_pow, integral_const_mul]
    exact ⟨i.const_mul _, by grw [l]; simp [mul_comm]⟩
  refine ⟨τ, q, fun _ => E.isIn span (isLat_class _) (closed_neutral _) n _, add, fun ξ η => (E.pair_eq span ..).trans (by simp [inner_vec pos]),
    fun x c => ?_, fun {I g ξ} k => maps I g id (fun Z a x y => funext fun i => ?_) ξ,
    fun {g σ} ξ k => maps ∅ g σ (fun Z _ x y => by ext; simp [k, Finset.piecewise]) ξ (by simp)⟩
  · obtain p | p := le_total 0 c
    · exact fourth (I := {x}) (J := ⊥) (by rw [symmDiff_bot]; rfl) p (by ext; simp [corner, Pi.single_apply]; grind)
    rw [← Even.neg_pow (n := 4) (by decide) c]
    exact fourth (I := ⊥) (J := {x}) (by rw [bot_symmDiff]; rfl) (neg_nonneg.2 p) (by ext; simp [corner, Pi.single_apply]; grind)
  · by_cases m : i ∈ I; swap; simp [k.writes _ i m, Finset.piecewise]
    rw [Finset.piecewise]; split <;> exact k.reads _ _ (by simp only [Finset.piecewise]; grind) i m

variable {𝒰 : Ultrafilter ℕ} {L : ℕ → Lin} [∀ m, World (L m)] {c : ℕ → ℝ}

theorem Centred.exists_limit (Λ : ModelUltralimit 𝒰 L c L') {δ : ℕ → ℝ} {τ : ∀ m, _ →* Aut (L m)} {z : ∀ m, Finset s → (L m).SubspaceFlag} (d : Tendsto δ 𝒰 (𝓝 0))
    (h : ∀ᶠ m in 𝒰, Centred B B' (δ m) (τ m) (z m)) (n : ∀ m I, (z m I).In (Neutral ·)) :
    ∃ (σ : _) (w : Finset s → L'.SubspaceFlag), Centred B B' 0 σ w ∧ ∀ I, (w I).In (Neutral ·) := by
  have on {ι : Type} [Finite ι] (X : ∀ m, ℚ → (L m).Sub ι) : ∃ S : Set Site, S.Countable ∧ ∀ m t, On S (X m t) :=
    Site.exists_large (eventually_countable_forall.2 fun _ => eventually_countable_forall.2 fun _ => eventually_on _)
  have U I : UnifSq 𝒰 (z · I) := .of_fourth (h.mono fun _ h => h.fourth I)
  obtain ⟨σ, g⟩ := exists_hom Λ.toEquivariantLimit (τ ·) (by simp) fun γ => (on fun m _ => Aut.graph (τ m γ)).imp fun _ => .imp_right (· · 0)
  choose w t k _ using fun I => have S := (on fun m t => z m I t).choose_spec
    exists_tends Λ.toEquivariantLimit (U I) S.1 (fun m => in_of_dense _ (On.closed _ _) (Rat.denseRange_cast.mono (Set.range_subset_iff.2 (S.2 m)))) (n · I)
  refine ⟨σ, w, ⟨fun {I J} e a p => ?_, fun I => (t I).integral_le (U I) (by fun_prop) (B := 0) (by intro; positivity) tendsto_const_nhds (h.mono fun _ h => h.fourth I),
    fun I J => le_of_tendsto_of_tendsto (((t I).pair (t J) (U I) (U J)).const_sub _) d (h.mono fun _ h => h.pair I J),
    fun I => le_of_tendsto_of_tendsto (((t I).mean (U I)).add ((t _).mean (U _))).neg d (h.mono fun _ h => h.mean I), fun I a b => ?_,
    fun {γ I J} e => (d2_eq_zero.2 (smul_eq_of_tends (g γ) (t I) (t J) (U I) (U J) (squeeze_zero' (by simp) (h.mono fun _ h => h.gate e) d))).le⟩, k⟩
  · refine le_of_tendsto ((t I).integral_joint (t J) (U I) (U J) (by fun_prop) 1 fun x => ?_) (h.mono fun _ h => h.edge e a p)
    rw [abs_of_nonneg (le_max_right ..)]; exact max_le (by linarith [sq_nonneg (2 * x.1 - 1), sq_nonneg (2 * x.2 + 1)]) (by positivity)
  obtain p | p := le_or_gt (a + b) 0; exact mul_nonpos_of_nonpos_of_nonneg p (rk_nonneg _)
  obtain ⟨⟨X, x, u⟩, Y, y, v⟩ := And.intro (t I) (t Iᶜ)
  have := le_of_tendsto_of_tendsto ((Λ.tendsto_rk (Λ.to_inf (x _) (y _))).const_mul _) d (h.mono fun _ h => h.meet I (a - (a + b) / 4) (b - (a + b) / 4))
  grw [(u (sub_lt_self a (div_pos p four_pos))).1, (v (sub_lt_self b (div_pos p four_pos))).1]; linarith

theorem exists_cubes (Λ : ModelUltralimit 𝒰 L c L') (swaps : ∀ m, (Neutral : Class (L m)).HasSwaps) {C : ℝ}
    (h : ∀ m : ℕ, NearCube (Neutral : Class (L m)) m C (1 / (m + 1))) : ∃ C', ∀ (s : Type) [Fintype s] [DecidableEq s], Nonempty (Cube L' s C') := by
  refine ⟨16 + 1024 * (C + 1), fun s _ _ => ?_⟩
  obtain ⟨B', A, k⟩ : ∃ B' A, ∀ m ≥ Fintype.card s + 3, ∃ (τ : _) (z : Finset s → (L m).SubspaceFlag), (∀ I, (z I).In (Neutral ·)) ∧ Centred (C + 1) B' (A * √(1 / (m + 1))) τ z :=
    ⟨_, _, fun m l => Rough.exists_centred (swaps m)
      (by rw [Real.sq_sqrt (by positivity)]; exact (nonempty_rough (swaps m) (h m) (Function.Embedding.nonempty_of_card_le (by simp; omega)).some).some)
      (by positivity) (Real.sqrt_le_iff.2 ⟨by simp, by rw [one_div_pow]; gcongr; norm_cast; omega⟩)⟩
  have ex m : ∃ (τ : _) (z : Finset s → (L m).SubspaceFlag), (∀ I, (z I).In (Neutral ·)) ∧ (Fintype.card s + 3 ≤ m → Centred (C + 1) B' (A * √(1 / (m + 1))) τ z) :=
    if l : _ then let ⟨τ, z, a, b⟩ := k m l; ⟨τ, z, a, fun _ => b⟩ else ⟨1, 0, fun _ => (isLat_class _).zero, (absurd · l)⟩
  choose τ z n k using ex
  obtain ⟨σ, w, a, b⟩ := Centred.exists_limit Λ (.mono_left (by simpa only [Real.sqrt_zero, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.sqrt.const_mul A) Λ.le_atTop)
    (Λ.le_atTop ((eventually_ge_atTop _).mono k)) n
  exact a.nonempty_cube b

end Maass.HardSubspace₂.Charges
