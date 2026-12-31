import Gln.GaussianModel.Foundations.CurveSquare.Composition.UpperBound

noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter Topology Finset
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {X' X Q : L.Sub Unit} {q d v η ε : ℝ}

theorem h1_sup_quot (h : IsSubbundlePair X' X) (b : Bdl Q) (i : Indep (X'.prod X) Q) (v : ℝ) : h1 (X' ⊔ Q) (X ⊔ Q) v ≤ (1 - rk Q) * h1 X' X v := by
  have t := (adds_sup_pow h b).symm
  have h₁ := t.h0_le_add 0 v; have h₂ := t.ht_eq; have h₃ := t.rk_eq
  simp [h0_top b] at h₁ h₂ h₃
  linear_combination h₁ - h₂ - v * h₃ - h0_sub_h1 (X' ⊔ Q) (X ⊔ Q) v + (1 - rk Q) * h0_sub_h1 X' X v

theorem h0_sum_le {F : ℕ → L.Sub Unit} (b : ∀ j, Bdl (F j)) (i : Pairwise fun j k => Indep (F j) (F k)) (q₀ : 0 < q) (v₀ : 0 < v)
    (r : ∀ j, 1 - rk (F j) = q) (h : ∀ j, ht (F j) = d) (e : ∀ j, h1 ⊥ (F j) v ≤ η) (n : ℕ) :
    q ^ n * (v + n / q * d) - n / q * (q + d / v) ^ n * η ≤ v - h0 ⊥ ((range n).sup F) v := by
  let F' j := step ⊥ (F j) (-v)
  have s j : IsSubbundlePair (F' j) (F j) := subquotient_step_right (isSubbundlePair_bot (b j)) _
  have d₀ : 0 ≤ d := h 0 ▸ ht_nonneg (b 0); have η₀ := (h1_nonneg (isSubbundlePair_bot (b 0)) v).trans (e 0)
  have S n : IsSubbundlePair ((range n).sup F') ((range n).sup F) :=
    ⟨Class.finsetSup _ fun j _ => (s j).1, Class.finsetSup _ fun j _ => b j, sup_mono_fun fun j _ => (s j).3⟩
  suffices k : 1 - rk ((range n).sup F) = q ^ n ∧ ht ((range n).sup F) = q ^ n * (n / q * d) ∧ h1 ⊥ ((range n).sup F') v ≤ 0 ∧
      h1 ((range n).sup F') ((range n).sup F) v ≤ n / q * (q + d / v) ^ n * η by
    have := h0_sub_h1 ⊥ ((range n).sup F) v; simp only [ht_bot, rk_bot] at this
    linear_combination this - v * k.1 - k.2.1 + k.2.2.1 + k.2.2.2 + h1_subadd (isSubbundlePair_bot (S n).1) (S n) v
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k₁, k₂, k₃, k₄⟩ := ih
    have i₁ : Indep ((range n).sup F) (F n) := (Apart _).finsetSup fun j m => i (mem_range.1 m).ne
    have i₂ : Indep (((range n).sup F').prod ((range n).sup F)) (F n) :=
      (Apart _).prod ((Apart _).finsetSup fun j m => Indep.step .bot_left (i (mem_range.1 m).ne) (isSubbundlePair_bot (b j)) _) i₁
    simp only [range_add_one, sup_insert, Nat.cast_succ]
    refine ⟨by rw [i₁.symm.rk_sup, k₁, r]; ring, by rw [i₁.symm.ht_sup (b n) (S n).2, k₁, k₂, r, h]; field_simp; ring, ?_, ?_⟩
    · have := h1_sup_sup (isSubbundlePair_bot (s n).1) (isSubbundlePair_bot (S n).1) v
      rw [sup_idem, (slopesGe_step (isSubbundlePair_bot (b n)) (-v)).h1_eq (isSubbundlePair_bot (s n).1) (by simp)] at this; linarith
    · have h₁ := h1_sup_quot (S n) (s n).1 (Indep.step .bot_left i₂.symm (isSubbundlePair_bot (b n)) _).symm v
      have h₂ := h1_sup_quot (s n) (S n).2 ((Apart _).prod (Indep.step .bot_left i₁.symm (isSubbundlePair_bot (b n)) _) i₁.symm) v
      have m := Class.sup _ (s n).1 (S n).2
      have l : 1 - rk (F' n) ≤ q + d / v := by linarith [(le_div_iff₀' v₀).2 (h n ▸ mul_quot_step_le_ht (isSubbundlePair_bot (b n)) v), r n]
      have := h1_nonneg (S n) v
      simp only [sup_comm _ (F' n)] at h₁
      grw [h1_subadd ⟨Class.sup _ (s n).1 (S n).1, m, sup_le_sup_left (S n).3 _⟩ ⟨m, Class.sup _ (b n) (S n).2, sup_le_sup_right (s n).3 _⟩,
        h₁, h₂, k₁, l, k₄, h1_quot_le (isSubbundlePair_bot (s n).1) (s n), e]
      have k : q ^ (n + 1) * η / q ≤ (q + d / v) ^ (n + 1) * η / q := by gcongr; exact le_add_of_nonneg_right (by positivity)
      rw [show q ^ (n + 1) * η / q = q ^ n * η by field_simp; ring] at k
      linear_combination k

namespace Setting
variable (s : Setting C) [C.Wide] {F : ℕ → Factor C}

theorem good_all (d : Pairwise fun i j => Disjoint (F i).sites (F j).sites) (n : ℕ) : Good C ((range n).sup fun j => (F j).sites) (s.all F n) ∧
    ∀ᶠ z in C.generic, frozen z (s.all F n) = (range n).sup fun j => (F j).van (C.graph z (s.ψ s.r)) ⊓ (F j).K s.φ := by
  induction n with
  | zero => exact ⟨.left (Class.bot _), by simp [all]⟩
  | succ n ih =>
    have g := Good.two (core_K (F n) s.fin) (core_K (F n) (s.fin_ψ s.r))
    have d : Disjoint (F n).sites ((range n).sup fun j => (F j).sites) := Finset.disjoint_sup_right.2 fun j m => d (mem_range.1 m).ne'
    simp only [range_add_one, sup_insert, all]
    refine ⟨g.sups ih.1 d, ?_⟩
    filter_upwards [ih.2, g.frozen_sups ih.1 d, (F n).val_K] with z e e' k
    rw [e', e, frozen_two, (k _ (s.fin_ψ _).profile).2, inf_comm]

theorem lower [C.Flat] (e : mass s.φ + mass (s.ψ s.r) = q) (q₀ : 0 < q) (q₁ : q < 1) (v₀ : 0 < v) (p : 0 < ε) (one : ∀ j, (F j).width = 1)
    (dF : Pairwise fun i j => Disjoint (F i).sites (F j).sites) : ∀ᶠ n : ℕ in atTop, ∀ x y : Factor C, x.width = n / q * v →
    (∀ j, Disjoint (F j).sites x.sites) → (∀ j, Disjoint (F j).sites y.sites) → Disjoint x.sites y.sites →
      q ^ n * (n / q) * (v + ((1 - q) * comass s.φ + C.E s.φ) - ε) ≤ x.width * (1 - rk (meet x.Γ y.Γ (s.all F n))) := by
  have b := sub_pos.2 q₁; have o := s.fin.1; have o' := (s.fin_ψ s.r).profile
  have l j : mass s.φ + (1 - q) ≤ (F j).width := by linarith [one j, mass_nonneg o']
  have k j := ((F j).bundle_kernel_inf_truncation s.fin (l j)).1
  have h j : ht ((F j).K s.φ ⊓ (F j).T (mass s.φ + (1 - q))) = (1 - q) * comass s.φ + C.E s.φ := by
    rw [tendsto_nhds_unique (Square.Flat.out s.fin b) ((F j).tendsto_defect o b.le (l j) (k j)), one]; ring
  have d₀ := h 0 ▸ ht_nonneg (k 0)
  generalize (1 - q) * comass s.φ + C.E s.φ = d at *
  filter_upwards [eventually_gt_atTop 0, ((tendsto_h1 (isSubbundlePair_bot (k 0))).comp ((tendsto_natCast_atTop_atTop.atTop_div_const q₀).atTop_mul_const v₀)).eventually_le_const
    (div_pos p (Real.exp_pos (d / v)))] with n n₀ small x y wx dx dy dxy
  obtain ⟨g, fr⟩ := s.good_all dF n
  replace dx := Finset.disjoint_sup_left.2 fun j (_ : j ∈ range n) => dx j; replace dy := Finset.disjoint_sup_left.2 fun j (_ : j ∈ range n) => dy j
  obtain ⟨z, fr, c, dom, val⟩ := (fr.and (g.core_frozen.and (g.val_left dx))).exists
  have h₁ : rk (meet x.Γ y.Γ (s.all F n)) ≤ rk (x.Γ (frozen z (s.all F n))) := le_of_mul_le_mul_left (by
    rw [← g.Γ_left dx dy dxy, y.rk_Γ _ (Core.off (g.core_left x) (dy.union_left dxy)), ← val, (C.val z).rk_eq dom]
    exact h0_bot_le' _ y.width_pos.le) y.width_pos
  have deg j : (F j).width - C.degree (C.graph z (s.ψ s.r)) = mass s.φ + (1 - q) := by rw [C.degree_graph z o', one]; linarith
  generalize C.graph z (s.ψ s.r) = J at *
  have ht' j : Bdl ((F j).van J ⊓ (F j).K s.φ) ∧ ht ((F j).van J ⊓ (F j).K s.φ) = d := by
    simpa [deg, h] using (F j).ht_van_K J o le_rfl (deg j ▸ k j)
  have rk' j : rk ((F j).van J ⊓ (F j).K s.φ) = 1 - q := by
    have := (F j).rk_van_K J o.profile le_rfl; rw [deg, Factor.T_width] at this; simpa [one, q₁.le] using this
  have h₂ := h0_sum_le (fun j => (ht' j).1) (fun i j n => On.indep (by member) (by member) (dF n)) q₀ x.width_pos (fun j => by simp [rk'])
    (fun j => (ht' j).2) (η := ε / Real.exp (d / v)) (fun j => le_of_eq_of_le (by
      have a := (F j).h0_van_K J o le_rfl x.width; have r := (F 0).rk_excess o b.le (l 0)
      have u := h0_sub_h1 ⊥ ((F j).van J ⊓ (F j).K s.φ) x.width; have u' := h0_sub_h1 ⊥ ((F 0).K s.φ ⊓ (F 0).T (mass s.φ + (1 - q))) x.width
      rw [deg, Factor.T_width, inf_top_eq, ← (F 0).h0_K_T o (l 0)] at a; simp only [one, one_mul] at a r
      rw [rk', (ht' j).2] at u; rw [r, h] at u'; simp only [Function.comp, ← wx]; linarith) small) n
  have h₃ : (q + d / x.width) ^ n ≤ q ^ n * Real.exp (d / v) := calc
    _ = (q * (d / v / n + 1)) ^ n := by rw [wx]; congr 1; field_simp; ring
    _ ≤ (q * Real.exp (d / v / n)) ^ n := by gcongr; exact Real.add_one_le_exp _
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; field_simp
  have := x.width_pos
  grw [h₁, mul_sub x.width, x.rk_Γ _ (Core.off c dx), fr, mul_one, ← h₂, h₃, wx]
  exact le_of_eq (by field_simp)

end Setting
end GaussianFoundations.Rules.Compose
