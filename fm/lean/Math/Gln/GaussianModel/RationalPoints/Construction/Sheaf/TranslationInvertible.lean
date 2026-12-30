import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Grid

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z}
  [c.Spectral] [c.spectrum.Growth] {V : Vars c} {F G H : Axis c} {y : c.Point} {B X Y : L.Sub ι} {S : Set Site} {α φ : Z → ℝ} {w w' μ η : ℝ}

namespace Vars

theorem h0_jets (G : Axis c) (b : Bdl B) (o : On G.sitesᶜ B) (m : 0 ≤ μ) (l : μ < G.width) (w : ℝ) (p : 0 < η) : ∀ᶠ α in c.diagonals,
    GaussianFoundations.h0 ((G.K α ⊓ G.T (μ + mass α)).pow ι) ((G.K α ⊓ G.T (μ + mass α)).pow ι ⊔ B ⊓ (G.T (μ + mass α)).pow ι) w ≤
      (GaussianFoundations.h0 ⊥ B (w + μ) + η) * (mass α / G.width) := by
  obtain ⟨δ, ⟨small, room⟩, (pos : 0 < δ)⟩ := (Eventually.and (f := 𝓝[>] (0 : ℝ)) (nhdsWithin_le_nhds <| Eventually.and
    (ContinuousAt.eventually_lt (f := fun δ : ℝ => 2 * δ * rk B) (g := fun _ => η) (by fun_prop) (by fun_prop) (by simpa))
    (eventually_lt_nhds (sub_pos.2 l))) eventually_mem_nhdsWithin).exists
  filter_upwards [diagonals_le (G.factor.jets (w := μ + δ) (by positivity) (by simp; linarith) pos), diagonals_le (c.square.eventually_mass_le pos),
    Grid.eventually_small c, diagonals_le (c.square.eventually_diagonal one_pos)] with α ⟨_, _, j⟩ (e : mass α ≤ δ) ⟨s, _, _⟩ diag
  have l' : μ + δ ≤ G.width := by linarith
  have q (w) : GaussianFoundations.IsSubbundlePair (G.K α ⊓ G.T w) (G.T w) := ⟨G.bundle_kernel_inf_truncation s w, by in_class, inf_le_right⟩
  have T := G.T_mono (add_le_add le_rfl e : μ + mass α ≤ μ + δ)
  have r : rk (G.T (μ + mass α)) - rk (G.K α ⊓ G.T (μ + mass α)) = mass α / G.width := by
    rw [eq_div_iff G.width_pos.ne', mul_comm, mul_sub, G.rk_T (by linarith), G.rk_K_T s.profile (by linarith)]; grind
  have k := h0_le_of_inf (q (μ + mass α)) (q (μ + δ)) T (by order) (-(μ + δ))
  have a := (adds_layer (isSubbundlePair_bot b) (q (μ + mass α)) (On.indep_compl (S := G.sites) (by in_class) (by in_class)).symm).symm.h0_le_add (μ + δ) w
  rw [Axis.factor_T, Axis.factor_width, ← G.K_eq diag.1.1] at j
  rw [bot_inf_eq, sup_bot_eq, r, rk_bot, sub_zero] at a
  have := G.width_pos; have := rk_nonneg B
  grw [a, k, j, h0_le_add' B (show w + μ ≤ μ + δ + w by linarith), ← small]
  exact le_of_eq (by ring)

theorem eventually_excess_kernels (d : Disjoint F.sites G.sites) (s : Smooth φ) (l : w + mass φ ≤ F.width) (l' : mass φ < G.width) (pos : 0 < w) (p : 0 < η) :
    ∀ᶠ α in c.diagonals, let E := F.T (w + mass φ) ⊓ G.T (mass φ + mass α)
      F.width * exc (F.K φ ⊓ E ⊔ G.K φ ⊓ E) (F.Γ (G.K α ⊓ G.T (mass φ + mass α)) ⊓ F.T (w + mass φ)) ≤ (w + mass φ + η) * (mass α / G.width) := by
  obtain ⟨n, k⟩ := (s.profile.tendsto_mass.eventually_const_lt (sub_lt_self _ (half_pos p))).exists
  obtain ⟨ψ, within, large, -⟩ := (s.isOpen.2 n).exists_within (sub_pos.2 k)
  obtain ⟨χ, e, w₁, w₂⟩ := c.square.exists_elementary within (s.isOpen.2 n)
  replace large : mass φ - η / 2 < mass χ := by linarith [mass_mono within.1 w₂.1 (w₁.le e.isOpen)]
  obtain ⟨δ, δ0, lead⟩ := Axis.leading c (w₂.mono (s.profile.cut_le n)) s.isOpen
  filter_upwards [h0_jets (ι := Unit) G Bdl.top (Class.top _) s.profile.mass_nonneg l' (w + η / 2) (half_pos p), Grid.eventually_small c,
    diagonals_le (c.square.eventually_diagonal δ0)] with α jets ⟨a, _⟩ diag
  intro E
  have _ := F.bundle_kernel s; have _ := G.bundle_kernel s; have _ := G.bundle_kernel a; have wide := F.width_pos
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨H, dis, h⟩ := Grid.exists_third (c := c) (X := F.K φ ⊓ E) (Y := G.K φ ⊓ E) (N := F.Γ (G.K α ⊓ G.T (mass φ + mass α)) ⊓ F.T (w + mass φ))
    (F.countable.union G.countable) (by unfold E; constructor <;> in_class) (by unfold E; constructor <;> in_class) (by in_class) (div_pos ε0 wide)
  obtain ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 dis
  set T := G.T (mass φ + mass α) with hT
  let Y := G.K α ⊓ T ⊔ H.K (Z.adj χ) ⊓ T
  have ΓE : H.Γ E = F.T (w + mass φ) ⊓ T := H.Γ_const (X := F.T _ ⊓ G.T _) (by in_class) (by in_class)
  have le : H.Γ (F.K φ ⊓ E) ⊔ H.Γ (G.K φ ⊓ E) ⊔ F.Γ (G.K α ⊓ T) ⊓ F.T (w + mass φ) ≤ F.Γ Y ⊓ (F.T (w + mass φ)).pow Unit := by
    have h₁ : H.Γ (F.K φ) ⊓ T ≤ F.Γ Y := by
      rw [Axis.symm d₁ s.isOpen, ← F.Γ_const (X := T) (G.const_T _) (G.on_T d.subset_compl_left), ← F.Γ_inf]
      exact F.Γ.mono (le_sup_of_le_right (inf_le_inf_right _ (H.K_anti w₂.1.profile.adj s.adj.profile fun z =>
        mul_le_mul_of_nonneg_left ((w₂.le (s.isOpen.2 n)).trans (s.profile.cut_le n) _) (inv_pos.2 (Z.exp_pos z)).le)))
    have h₂ : H.Γ (G.K φ) ⊓ T ≤ F.Γ Y := by
      refine (F.Γ_const (X := H.Γ (G.K φ) ⊓ G.T _) (by in_class) (by in_class)).ge.trans (F.Γ.mono ?_)
      grw [show H.Γ (G.K φ) ≤ G.K α ⊔ H.K (Z.adj χ) by simpa using lead d₂ diag.1 .zero .zero]
      simpa only [pow_unit] using (sup_inf_pow_eq (A := H.K (Z.adj χ)) (D := G.K α) (Q := T) (On.indep (H.on_K subset_rfl) (G.on_K subset_rfl) d₂.symm)
        (On.indep (H.on_K subset_rfl) (G.on_T subset_rfl) d₂.symm)).le
    have h₃ : F.Γ (G.K α ⊓ T) ≤ F.Γ Y := F.Γ.mono le_sup_left
    rw [H.Γ_inf _ E, H.Γ_inf _ E, ΓE, pow_unit]; order
  have q : GaussianFoundations.IsSubbundlePair (G.K α ⊓ T) T := ⟨G.bundle_kernel_inf_truncation a _, c.finiteHeight_of_const (G.const_T _), inf_le_right⟩
  have r₁ := F.rk_Γ_T (A := Y) (by unfold Y T; in_class) l
  have r₂ := F.rk_Γ_T (A := G.K α ⊓ T) (by unfold T; in_class) l
  have r₃ := h0_subadd' (A := Y) (isSubbundlePair_bot q.1) bot_le (w + mass φ)
  have i {X : L.Sub Unit} (o : On G.sites X) : Indep X (H.K (Z.adj χ)) := On.indep o (H.on_K subset_rfl) d₂
  have r₄ := SmoothingHypothesisPrice.h0_le (L := L) (X := Y) c.prices q (i (by unfold T; in_class)) (i (G.on_T subset_rfl)) le_sup_left (sup_le inf_le_right inf_le_right)
    (sup_le_sup_left inf_le_left _) (w + mass φ - mass χ) (mass χ)
  have z : GaussianFoundations.h0 ⊥ (H.K (Z.adj χ)) (mass χ) = 0 := by simpa using H.h0_K_comass (ι := Unit) e.isOpen.isOpen.adj
  have r₅ := h0_mono q (show w + mass φ - mass χ ≤ w + η / 2 by linarith)
  rw [inf_eq_right.2 (le_sup_left : G.K α ⊓ T ≤ Y), sup_eq_left.2 (le_sup_left : G.K α ⊓ T ≤ Y)] at r₃
  rw [z, sub_add_cancel] at r₄
  have := s.profile.mass_nonneg
  simp only [pow_unit, top_inf_eq, h0_bot_top] at jets r₂
  rw [max_eq_left (by positivity), sup_eq_right.2 q.3] at jets
  rw [exc]
  linear_combination F.width * (h + rk_mono le) + mul_div_cancel₀ ε wide.ne' + r₁ - r₂ + r₃ + r₄ + r₅ + jets

theorem rk_values_le (d : Disjoint F.sites G.sites) (g : y.General) (s : Smooth φ) (l : w ≤ F.width) (l' : w' ≤ G.width) {N : L.Sub Unit} (n : c.C N) :
    rk (F.value y φ ⊓ (F.T w ⊓ G.T w') ⊔ G.value y φ ⊓ (F.T w ⊓ G.T w') ⊔ N) ≤ rk (F.K φ ⊓ (F.T w ⊓ G.T w') ⊔ G.K φ ⊓ (F.T w ⊓ G.T w') ⊔ N) := by
  refine le_of_forall_pos_le_add fun η p => ?_
  obtain ⟨W, h⟩ := F.value_near g s.isOpen (F.bundle_kernel s) (half_pos p)
  obtain ⟨W', h'⟩ := G.value_near g s.isOpen (G.bundle_kernel s) (half_pos p)
  obtain ⟨S, k, o⟩ := exists_on N
  obtain ⟨H, wide, dis⟩ := Axis.exists_wide c (k.union (F.countable.union G.countable)) (max W W')
  simp only [Set.disjoint_union_left, max_le_iff] at dis wide
  obtain ⟨d₀, d₁, d₂⟩ := dis
  obtain ⟨α, h, h', a, small⟩ := ((h H d₁ wide.1).and <| (h' H d₂ wide.2).and <|
    (c.square.eventually_diagonal one_pos).and (c.square.eventually_mass_le H.width_pos)).exists
  replace o := On.compl o d₀.symm
  have pos := H.width_pos
  set X := F.K φ ⊓ (F.T w ⊓ G.T w') ⊔ G.K φ ⊓ (F.T w ⊓ G.T w') ⊔ N with hX
  have key {F G : Axis c} {w w'} (d : Disjoint F.sites G.sites) (d₂ : Disjoint G.sites H.sites) (d₁ : Disjoint F.sites H.sites) (le : F.K φ ⊓ (F.T w ⊓ G.T w') ≤ X) :
      exc (F.value y φ ⊓ (F.T w ⊓ G.T w')) (H.Γ X ⊔ H.value y α) ≤
        dist (H.Γ (F.K φ) ⊓ (F.K 0 ⊓ F.T w) ⊔ H.value y α) (F.value y φ ⊓ (F.K 0 ⊓ F.T w) ⊔ H.value y α) := by
    replace le := H.Γ.mono le
    rw [H.Γ_inf, H.Γ_const (X := F.T w ⊓ G.T w') (by in_class) (by in_class)] at le
    rw [F.K_zero, top_inf_eq, dist_comm]
    refine le_trans (excess_mono₃ (by order) ?_) ((excess_inf_right_le _ _ (G.T w')).trans (excess_le_dist₂ ..))
    rw [Indep.sup_inf (On.indep_compl (G.on_T subset_rfl) (by in_class)).symm (On.indep_compl (G.on_T subset_rfl) (by in_class)).symm]
    order
  have e₁ := (mul_le_mul_of_nonneg_left (key (w' := w') d d₂ d₁ (by order)) pos.le).trans (h 0 .zero w l)
  have e₂ := (mul_le_mul_of_nonneg_left (key (w' := w) d.symm d₁ d₂ (by rw [inf_comm (G.T w')]; order)) pos.le).trans (h' 0 .zero w' l')
  have off : H.Off X := by rw [hX]; in_class
  have e₃ : H.width * exc (H.Γ X ⊔ H.value y α) (H.value y α) ≤ mass α * rk X := by
    have := rk_Γ_ideal (H.ideal_value g.fine a.1.1.profile) off le_rfl
    rw [H.T_width, inf_top_eq, pow_unit] at this
    grw [excess_sup_le₂, excess_self₃, add_zero, excess_eq_rank_sub_rank_inf₂, mul_sub, this, H.rk_Γ off, h0_le_add' X (sub_le_self _ a.mass_pos.le)]
    simp
  have e₄ := excess_triangle₄ (F.value y φ ⊓ (F.T w ⊓ G.T w') ⊔ G.value y φ ⊓ (F.T w ⊓ G.T w') ⊔ N) (H.Γ X ⊔ H.value y α) ((H.value y α).pow Unit)
  rw [exc_pow_eq_rk_mul_one_sub (On.indep_compl (H.on_value subset_rfl) (by in_class)).symm, pow_unit] at e₄
  grw [excess_sup_le₂ _ N, excess_sup_le₂ (F.value y φ ⊓ _), excess_eq_zero₂.2 ((H.Γ_const n o).ge.trans (le_sup_of_le_left (H.Γ.mono (le_sup_right : N ≤ X))))] at e₄
  rw [inf_comm (G.T w')] at e₂
  refine le_of_mul_le_mul_left ?_ a.mass_pos
  nth_rw 1 [← width_mul_corank_value H g.fine a.1.1.profile small]
  linear_combination H.width * e₄ + e₁ + e₂ + e₃

theorem dist_diagonal (d : Disjoint F.sites G.sites) (g : y.General) (s : Smooth φ) (l : w + mass φ ≤ F.width) (l' : mass φ < G.width) (pos : 0 < w)
    (b : Bdl B) (o : F.Off B) (o' : G.Off B) (p : 0 < η) : ∃ α,
    let T := G.T (mass φ + mass α); let J := G.value y φ ⊓ T; let D := F.Γ (G.K α ⊓ T) ⊓ F.T (w + mass φ)
    J ⊓ D = ⊥ ∧ dist (F.Γ ((G.K α ⊓ T).pow ι ⊔ B ⊓ T.pow ι) ⊓ (F.value y φ ⊓ F.T (w + mass φ)).pow ι ⊔ D.pow ι)
      (F.Γ B ⊓ (F.T (w + mass φ)).pow ι ⊓ J.pow ι ⊔ D.pow ι) < η * rk J := by
  have a0 := F.width_pos; have b0 := G.width_pos; have μ0 := s.profile.mass_nonneg
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (mul_pos a0 p) (2 * Nat.card ι + 1)
  obtain ⟨α, claim, jets, ⟨a, ε0, -⟩, diag, room, le⟩ := ((eventually_excess_kernels d s l l' pos δ0).and <| (h0_jets G b o'.2 μ0 l' w δ0).and <| (Grid.eventually_small c).and <|
    diagonals_le <| (c.square.eventually_diagonal one_pos).and <| (c.square.eventually_mass_le (sub_pos.2 l')).and (c.square.eventually_mass_le pos)).exists
  replace room : mass φ + mass α ≤ G.width := by linarith
  refine ⟨α, ?_⟩
  intro T J D
  have iF := F.ideal_value g.fine s.profile; have iG := G.ideal_value g.fine s.profile
  have zero (F : Axis c) : GaussianFoundations.h0 ⊥ (F.K α) (mass α) = 0 := by simpa [diag.comass] using F.h0_K_comass (ι := Unit) a.isOpen
  have ΓT : F.Γ T = T := F.Γ_const (G.const_T _) (G.on_T d.subset_compl_left)
  have oT : F.Off T := by unfold T; in_class
  have oK : F.Off (G.K α ⊓ T) := by in_class
  have oJ : On G.sites J := by unfold J T; in_class
  have rJ : rk J = mass α / G.width := by simpa [ε0.le, eq_div_iff b0.ne', mul_comm] using rk_Γ_ideal (ι := Unit) iG (Class.top _) room
  have apart : J ⊓ D = ⊥ := by
    have : G.Γ (F.K α) ⊓ J = ⊥ := by simpa [zero, b0.ne'] using rk_Γ_ideal (B := F.K α) iG (by in_class) room
    rw [Axis.symm d a.isOpen, diag.adj] at this
    simp only [D, F.Γ_inf]; order
  set U := F.value y φ ⊓ F.T (w + mass φ) with hU
  have count {ι : Type} [Finite ι] {X : L.Sub ι} (o : F.Off X) (k : (G.K α ⊓ T).pow ι ≤ X) :
      F.width * exc (F.Γ X ⊓ U.pow ι) (D.pow ι) = GaussianFoundations.h0 ⊥ X w - GaussianFoundations.h0 ⊥ ((G.K α ⊓ T).pow ι) w := by
    have : F.Γ X ⊓ U.pow ι ⊓ D.pow ι = F.Γ ((G.K α ⊓ T).pow ι) ⊓ U.pow ι := by
      have := F.Γ.mono k
      rw [Lax.map_pow] at this ⊢; simp only [U, D, pow_inf]; order
    rw [excess_eq_rank_sub_rank_inf₂, this, mul_sub, rk_Γ_ideal iF o l, rk_Γ_ideal iF (Class.pow _ oK) l, add_sub_cancel_right]
  have near : F.width * exc (J ⊓ F.T (w + mass φ)) (T ⊓ U ⊔ D) ≤ δ * (mass α / G.width) := by
    have r := count oT (by simp)
    have v := rk_values_le (N := D) d g s l room (by unfold D; in_class)
    have e : J ⊓ F.T (w + mass φ) ⊔ (T ⊓ U ⊔ D) = F.value y φ ⊓ (F.T (w + mass φ) ⊓ T) ⊔ G.value y φ ⊓ (F.T (w + mass φ) ⊓ T) ⊔ D := by simp only [J, U]; ac_rfl
    have k := h0_le_add' (G.K α ⊓ T) le
    have z := (h0_bot_mono (inf_le_left (b := T)) le_rfl).trans (zero G).le
    have r₁ : rk T = (mass φ + mass α) / G.width := by rw [eq_div_iff b0.ne', mul_comm, G.rk_T room]; grind
    have r₂ : rk (G.K α ⊓ T) = mass φ / G.width := by rw [eq_div_iff b0.ne', mul_comm, G.rk_K_T a.profile room]; grind
    simp only [pow_unit, ΓT, h0_neutral (Class.bot _) (c.C.neutral (G.const_T _) : Neutral T) bot_le, max_eq_left pos.le, rk_bot, r₁] at r
    rw [r₂] at k
    simp only [exc, e] at claim r ⊢
    linear_combination claim - r + F.width * v + k + z
  refine ⟨apart, lt_of_mul_lt_mul_left ?_ a0.le⟩
  set C := (G.K α ⊓ T).pow ι ⊔ B ⊓ T.pow ι with hC
  have e₁ : exc (F.Γ B ⊓ (F.T (w + mass φ)).pow ι ⊓ J.pow ι ⊔ D.pow ι) (F.Γ C ⊓ U.pow ι ⊔ D.pow ι) ≤ Nat.card ι * exc (J ⊓ F.T (w + mass φ)) (T ⊓ U ⊔ D) := by
    have h₁ : D.pow ι ≤ F.Γ C := (pow_mono inf_le_left).trans (F.Γ.map_pow (κ := ι) _ ▸ F.Γ.mono le_sup_left)
    have h₂ : F.Γ B ⊓ T.pow ι ≤ F.Γ C := by simpa only [F.Γ_inf, Lax.map_pow, ΓT] using F.Γ.mono (le_sup_right : B ⊓ T.pow ι ≤ C)
    have h₃ : J.pow ι ≤ T.pow ι := pow_mono inf_le_right
    grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_right (b := D.pow ι)), add_zero, ← excess_pow]
    refine le_trans (excess_mono₃ (by rw [pow_inf (Q := J)]; order) ?_) (excess_inf_right_le _ _ (F.Γ C))
    rw [pow_sup, sup_comm, sup_inf_assoc_of_le _ h₁, pow_inf (Q := T)]; order
  have e₂ : F.width * exc (F.Γ B ⊓ (F.T (w + mass φ)).pow ι ⊓ J.pow ι) (D.pow ι) = GaussianFoundations.h0 ⊥ B (w + mass φ) * (mass α / G.width) := by
    rw [excess_eq_rank_sub_rank_inf₂, inf_assoc _ (J.pow ι), ← pow_inf, apart, pow_bot, inf_bot_eq, rk_bot, sub_zero, rk_inf_pow (On.indep_compl oJ (by in_class)).symm,
      ← mul_assoc, F.rk_Γ_T o l, rJ]
  have e₃ := count (X := C) (by rw [hC]; in_class) le_sup_left
  have bK : Bdl ((G.K α ⊓ T).pow ι) := Bdl.pow (G.bundle_kernel_inf_truncation a _)
  have e₄ := h0_subadd (Y := C) (isSubbundlePair_bot bK) ⟨bK, Bdl.sup bK (Bdl.inf b (Bdl.pow (c.finiteHeight_of_const (G.const_T _)))), le_sup_left⟩ w
  have e₅ := mul_lt_mul_of_pos_right small (div_pos ε0 b0)
  rw [dist_comm, dist_eq_two_mul_excess, rJ]
  rw [exc] at e₂ e₃
  linear_combination 2 * F.width * e₁ + 2 * Nat.card ι * near - e₂ + e₃ + e₄ + jets + e₅

theorem inf_value_mem {R : Class L} {K : L.Sub (ι ⊕ κ)} (closed : R.Closed) (n : S.Countable) (sub : F.sites ⊆ S) (g : y.General) (s : Smooth φ) (pos : 0 < w)
    (l : w + mass φ ≤ F.width) (copy : ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → R ≤ R.preimage (perm g).toHom) (coef : c.C.toClass ⊓ On Sᶜ ≤ R)
    (Γ : ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, (c.Alg ⊓ On Sᶜ) B → R (F.Γ B ⊓ (F.value y φ ⊓ F.T (w + mass φ)).pow ι))
    (k : R K) (o : On F.sitesᶜ K) (b : (c.Alg ⊓ On Sᶜ) B) :
    R (K.relImage (F.Γ B ⊓ (F.T (w + mass φ)).pow ι) ⊓ (F.value y φ ⊓ F.T (w + mass φ)).pow κ) := by
  have off {B : L.Sub ι} (b : (c.Alg ⊓ On Sᶜ) B) : F.Off B := ⟨b.1, On.mono b.2 (Set.compl_subset_compl.2 sub)⟩
  obtain ⟨B, b, bdl, e⟩ : ∃ B', (c.Alg ⊓ On Sᶜ) B' ∧ Bdl B' ∧ F.Γ B' = F.Γ B := ⟨_, ⟨c.alg_peak b.1 _, on_peak b.2 _⟩, subbundle_peak .., F.Γ_peak (off b)⟩
  refine e ▸ closed.of_dist fun η p => ?_
  obtain ⟨S', n', sub', oK, oB⟩ := Site.exists_large ((Site.eventually_subset n).and <| (eventually_on K).and (eventually_on B))
  obtain ⟨G, wide, d⟩ := Axis.exists_wide c n' (mass φ + 1)
  replace oK := On.compl oK d.symm; replace oB := On.compl oB d.symm
  have dS := d.mono_left sub'; have dF := dS.mono_left sub; have _ := b.1; have _ := b.2
  obtain ⟨α, apart, near⟩ := dist_diagonal dF g s l (by linarith) pos bdl (off b) ⟨b.1, oB⟩ p
  have iF {Q : L.Sub Unit} (q : On F.sites Q) : Indep K Q := (On.indep_compl q o).symm
  have iG {Q : L.Sub Unit} (q : On G.sites Q) : Indep K Q := (On.indep_compl q oK).symm
  have iD : Indep K (F.Γ (G.K α ⊓ G.T (mass φ + mass α)) ⊓ F.T (w + mass φ)) :=
    .inf_right (On.indep_compl (F.on_Γ Set.subset_union_left (On.inr (T := G.sites) (by in_class))) (Set.compl_union .. ▸ On.inter o oK)).symm (iF (by in_class))
  have oJ : On G.sites (G.value y φ ⊓ G.T (mass φ + mass α)) := by in_class
  have mem := R.inf (R.inf (R.relImage k (Γ (B := (G.K α ⊓ G.T (mass φ + mass α)).pow ι ⊔ B ⊓ (G.T (mass φ + mass α)).pow ι) ⟨by in_class, by in_class⟩))
    (Γ (Class.top _))) (R.pow (coef ⟨by in_class, On.compl oJ dS⟩))
  rw [F.Γ.map_top, top_inf_eq] at mem
  simp only [dist_comm (_ ⊓ _)]
  refine exists_near (Q' := ⊥) n (fun g f => copy g f mem) (Class.bot _) (On.compl oJ dS)
    (Ne.bot_lt fun e => (dist_nonneg.trans_lt near).ne (by rw [e, rk_bot, mul_zero])) .bot_left
    (On.indep_compl oJ (Class.inf _ (Class.relImage _ oK (by in_class)) (by in_class))) ?_
  have e₁ := relImage_sup_pow (A := F.Γ B ⊓ (F.T (w + mass φ)).pow ι ⊓ (G.value y φ ⊓ G.T (mass φ + mass α)).pow ι) ((iG oJ).inf_right (iF (F.on_T (w := w + mass φ) subset_rfl))) iD
    (by simp only [pow_inf]; order) (by rw [inf_right_comm, apart]; simp)
  rw [pow_inf (Q := _ ⊓ _), ← inf_assoc, ← inf_assoc, relImage_inf_pow (iG oJ) (On.indep_compl oJ (by in_class)).symm] at e₁
  replace e₁ := congrArg (· ⊓ (F.value y φ).pow κ) e₁
  simp only [inf_assoc _ ((F.T _).pow κ), inf_comm ((F.T _).pow κ), ← pow_inf (Q := F.value y φ)] at e₁
  rw [pow_bot, sup_bot_eq, rk_bot, sub_zero, ← relImage_sup_pow (iF (Q := F.value y φ ⊓ F.T (w + mass φ)) (by in_class)) iD inf_le_right,
    inf_right_comm (K.relImage (F.Γ B ⊓ _)), ← e₁, inf_right_comm]
  · grw [dist_inf_inf, dist_inf_inf, dist_relImage]; simpa only [dist_self, add_zero, zero_add]
  · rw [pow_inf, inf_comm]
    exact inf_le_inf_right _ ((pow_mono inf_le_left).trans (F.Γ.map_pow (κ := ι) _ ▸ F.Γ.mono le_sup_left))

def formulas (V : Vars c) (U : Axis c → L.Sub Unit) : Class L := V.Coef.span fun a : V.axes × Member V.Rat => a.1.1.Γ a.2.B ⊓ (U a.1).pow a.2.ι

theorem formulas_Γ (U) (m : F ∈ V.axes) (r : V.Rat B) : V.formulas U (F.Γ B ⊓ (U F).pow ι) :=
  Class.span_self _ (fun a : V.axes × Member V.Rat => a.1.1.Γ a.2.B ⊓ (U a.1).pow a.2.ι) (⟨F, m⟩, ⟨ι, B, r⟩)

theorem Fits.exists_tr_eq {x} (f : V.Fits x) (g : y.General) (h : f.wide.SubsheafClass Y) (l : Y ≤ (V.tr y x V.amb).pow ι) : ∃ X, V.SubsheafClass X ∧ X ≤ V.amb.pow ι ∧ V.tr y x X = Y := by
  let J (F : Axis c) := F.value y (x F) ⊓ F.T (V.w F + mass (x F))
  let U (s : Finset (Axis c)) (F) := if F ∈ s then J F else F.T (V.w F + mass (x F))
  have on (s F) : On F.sites (U s F) := by unfold U J; split <;> in_class
  have : V.formulas (U V.axes) (Y ⊓ (V.axes.inf J).pow ι) := by
    refine V.axes.induction_on' (motive := fun s => V.formulas (U s) (Y ⊓ (s.inf J).pow ι)) ?_ fun F s m _ n ih => ?_
    · simpa using sh_le (V := f.wide) (P := V.formulas (U ∅)) (Class.closed_span _ _) (Class.le_span V.Coef _ ·)
        (fun m r => by simpa [U, f.wide_w m] using formulas_Γ (V := V) (U ∅) m r) h
    let R := V.formulas (U (insert F s))
    let A (a : Member V.Rat) := F.Γ a.B ⊓ (F.T (V.w F + mass (x F))).pow a.ι
    have le : V.formulas (U s) ≤ (R ⊓ On F.sitesᶜ).span A := by
      refine (Class.closed_span _ _).span_le.2 ⟨fun _ _ _ b => Class.le_span _ _ ⟨Class.le_span _ _ b, (off_of_rat m (rat_of_coef b)).2⟩, fun ⟨⟨G, k⟩, a⟩ => ?_⟩
      obtain rfl | e := eq_or_ne G F
      · simpa only [U, n, ↓reduceIte] using Class.span_self _ A a
      have d := V.disjoint k m e; have := off_of_rat m a.mem; have := On.compl (on s G) d.symm
      exact Class.le_span _ _ ⟨by simpa [U, R, e] using formulas_Γ (U (insert F s)) k a.mem, by in_class⟩
    rw [Finset.inf_insert, inf_comm (J F), pow_inf, ← inf_assoc]
    refine Class.closure_induction (p := fun X => R (X ⊓ (J F).pow ι)) (le ih) ((Class.closed_span _ _ ι).preimage (f := (· ⊓ (J F).pow ι)) (by fun_prop)) fun _ h => ?_
    obtain ⟨e, rfl⟩ := Class.adjoin_iff_expr.1 h
    rw [Expr.eval, sigma_Γ]
    refine inf_value_mem (R := R) (Class.closed_span _ _) V.countable (V.sites_subset m) g (f.smooth m) (V.pos m) (f.lt m).le (fun g fix => ?_) (Class.le_span V.Coef _)
      (fun r => by simpa [U, R] using formulas_Γ (U (insert F s)) m r) e.const.1 e.const.2 (V.Rat.sigma fun a => (e.g a).mem)
    refine ((Class.closed_span _ _).preimage (perm g)).span_le.2 ⟨fun _ _ _ b => Class.le_span _ _ ((copy_self fix).coef_iff.2 b), fun ⟨⟨G, k⟩, a⟩ => ?_⟩
    have fixed (s) (n : s ∈ G.sites) := fix s (V.sites_subset k n)
    rw [Class.preimage_apply, Hom.map_inf, Lax.map_pow, G.perm_Γ fixed, On.fixed (on _ G) fixed]
    exact formulas_Γ _ k ((copy_self fix).rat_iff.2 a.mem)
  rw [← f.translate_ambient g, inf_eq_left.2 l] at this
  obtain ⟨X, s, rfl⟩ := (((V.tr y x).restrict fun _ _ _ => moving_of_subsheaf).closed_range V.closed_sh).span_le.2
    ⟨fun _ _ _ b => ⟨_, sh_of_coef b, tr_rat (rat_of_coef b)⟩, fun a : V.axes × Member V.Rat => ⟨_, sh_Γ a.1.2 a.2.mem, (f.tr_Γ g a.1.2 a.2.mem).trans (by simp [U, J])⟩⟩ this
  exact ⟨X, s, ((V.tr y x).le_iff (moving_of_subsheaf s) (Class.pow _ V.moving_ambient)).1 (l.trans_eq (PHom.map_pow _ V.moving_ambient).symm), rfl⟩

end Vars
end GaussianFoundations.Points.Construction
