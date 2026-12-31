import Gln.GaussianModel.Varieties.Rounding.CoreAdditivity
import Gln.GaussianModel.Varieties.Rounding.Beilinson

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Lines RamanujanBound.Slicing Finset Filter FormsAsCovers.Hall.Angles GaussianVarieties.Round.Graded ZeroObject
variable {r : ℕ} [NeZero r] (s : Scale r)

def kappa (n : Fin (r + 1)) : ℝ := (s.coef n).re

theorem rank_U {R : Type} [Ring R] [BigLength R] {X Y : (toric r).Mod R} (f : X ⟶ Y) {a} (m : a ∈ box r 0) (j) :
    rank ((Γ _ R a j).map (U.map f)) = ∑ n : Fin (r + 1), (upDegs a).count (n : ℤ) * rank ((Γ _ R (n.1 : ℚ) j).map f) := by
  have e := hrank_up (((toric r).toSpace.push R).map f.hom) m 0 j
  simp only [add_zero, zero_add, Hom.hrank_push] at e
  rw [rank_Γ]; refine (congrArg _ e).trans ?_
  rw [sum_multiset_map_count, sum_subset (s₂ := univ.image fun n : Fin (r + 1) => (n.1 : ℤ))
    (fun n k => have := upDegs_bound m (Multiset.mem_toFinset.1 k); mem_image.2 ⟨⟨n.toNat, by omega⟩, by simp [this]⟩) (by simp +contextual), sum_image (by grind [Set.InjOn]),
    ENNReal.toReal_sum fun n _ => by
      rw [nsmul_eq_mul]; exact ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top (Large.cohomologyLength_ne_top₂ X.2 _ _) (Large.hrank_le_src ..))]
  simp [rank_Γ]

theorem exists_rk_le (l : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {R : Type} [Ring R] [BigLength R] (X : (toric r).Mod R), ∀ e ≥ 0,
    (∀ n ∈ Icc s.b₀ s.b₁, ∀ j ∈ Icc (-l : ℤ) (-1), (X.obj.hl n j).toReal ≤ e) → ∀ α, (r - l) * Real.pi ≤ α → α + Real.pi / 2 ≤ -0.1 → (s.lines R).rk α (U.obj X) ≤ C * e := by
  refine ⟨s.K * (s.K * (#(Icc s.b₀ s.b₁) * l)), by positivity, fun {R} _ _ X e e0 h α a b => rk_le_hsum s _ l a (by linarith [s.le]) fun A x y z => ?_⟩
  have le : X.obj.hsum s (.Icc (-l) (-1)) ≤ #(Icc s.b₀ s.b₁) • l • .ofReal e := sum_le_card_nsmul _ _ _ fun n m => by
    rw [← coe_Icc, Finset.tsum_subtype', toric_h, zsmul_one]
    exact (sum_le_card_nsmul _ _ _ fun j k => (ENNReal.le_ofReal_iff_toReal_le (Large.cohomologyLength_ne_top₂ X.2 _ _) e0).2 (h n m j k)).trans (by simp)
  grw [(s.mass_le_K A).1, FinPart.norm_def, ENNReal.toReal_mono (by simp only [nsmul_eq_mul]; finiteness) ((esize_le_hsum s (.inr rfl) x y z).trans (mul_le_mul_right le _))]
  simp [e0, mul_assoc]

theorem exists_error_le : ∃ C ≥ (0 : ℝ), ∀ {R : Type} [Ring R] [BigLength R] {σ : Stability ((toric r).Mod R)}, Standard s σ → ∀ X e,
    (∀ α, -4 * Real.pi ≤ α → α + Real.pi / 2 ≤ -0.1 → (s.lines R).rk α (U.obj X) ≤ e) → ∀ θ ∈ Set.Ioo (-0.4) (-0.3), error σ θ X ≤ C * e := by
  have := Real.pi_gt_three; have := s.le
  have c : 0 < Real.cos (Real.pi / 2 - 0.05) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨4 / Real.cos (Real.pi / 2 - 0.05), by positivity, fun {R} _ _ σ st X e h θ ⟨p, q⟩ => ?_⟩
  have key (b) (l : b ≤ θ ∧ θ - 2 * Real.pi ≤ b) : (σ.mass (σ.lo b X) - σ.mass (σ.lo (b - Real.pi / 2) X)) * Real.cos (Real.pi / 2 - 0.05) ≤ e := by
    have i : (s.lines R).Between _ _ (U.obj (σ.slice (b - Real.pi / 2) b X)) := ⟨st.turns_U.above (σ.between_slice ..).1, st.turns_U.below (σ.between_slice ..).2⟩
    grw [← σ.mass_slice (by linarith), st.mass_le_U, (s.lines R).mass_mul_cos_le (θ := b + 0.1 - Real.pi / 2) (w := Real.pi / 2 - 0.05) i.mono (by linarith),
      ← (s.lines R).rk_eq_proj i.mono, (s.lines R).rk_le₃ ((σ.isExt _ _).map U), (s.lines R).rk_le₁ ((σ.isExt b X).map U),
      (s.lines R).rk_of_below (st.turns_U.below (σ.below_lo ..)), (s.lines R).rk_of_above (st.turns_U.above (σ.above_hi b X)), zero_add, add_zero, h _ (by linarith) (by linarith)]
  rw [error, σ.mass_slice (by linarith), div_mul_eq_mul_div, le_div_iff₀ c, show θ - 2 * Real.pi = θ - Real.pi / 2 - Real.pi / 2 - Real.pi / 2 - Real.pi / 2 by ring]
  linarith only [key θ (by grind), key (θ - Real.pi / 2) (by grind), key (θ - Real.pi / 2 - Real.pi / 2) (by grind), key (θ - Real.pi / 2 - Real.pi / 2 - Real.pi / 2) (by grind)]

def reach (w : ℕ) : ℕ := s.b₁.toNat + r + (w + r + 2)

structure Small {R : Type} [Ring R] [BigLength R] {B : Graded r} (w : ℕ) (X : B.Space → (toric r).Mod R) (e z : ℝ) : Prop where
  nonneg : 0 ≤ e
  le : e ≤ z
  zero (V) (n : ℕ) : ∀ j > 0, (X V).obj.hl n j = 0
  small : ∀ n ≤ reach s w, ∀ j : ℤ, -(2 * r + 4 : ℕ) ≤ j → j < 0 → ((X B.unit).obj.hl n j).toReal ≤ e
  size : ∀ n ≤ reach s w, ((X B.unit).obj.hl n 0).toReal ≤ z

variable {s}

theorem Small.below {R : Type} [Ring R] [BigLength R] {B : Graded r} {w e z} {X : B.Space → (toric r).Mod R} (h : Small s w X e z) (b : s.b₀ = 1) {σ} (st : Standard s σ) (V) :
    σ.below 0.1 (X V) := by
  have : (X V).obj.hsum s (.Ioi 0) = 0 := sum_eq_zero fun n m => ENNReal.tsum_eq_zero.2 fun j => by lift n to ℕ using (by grind); simpa using h.zero V n j j.2
  exact (σ.mass_hi_eq_zero.1 (((st.mass_hi_le _).trans (by simp [this])).antisymm (σ.mass_nonneg _))).mono (by linarith [s.le])

theorem exists_error (b : s.b₀ = 1) (w) : ∃ C ≥ (0 : ℝ), ∀ {R : Type} [Ring R] [BigLength R] {σ}, Standard s σ → ∀ {B : Graded r} {X : B.Space → (toric r).Mod R} {e z},
    Small s w X e z → ∀ θ ∈ Set.Ioo (-0.4) (-0.3), error σ θ (X B.unit) ≤ C * e := by
  obtain ⟨⟨C, _, rk⟩, C', _, le⟩ := And.intro (exists_rk_le s (2 * r + 4)) (exists_error_le s)
  refine ⟨C' * C, by positivity, fun st B X e z h => mul_assoc C' C e ▸ le st _ _ fun α l => rk _ e h.nonneg (fun n m j k => ?_) α ?_⟩
  · lift n to ℕ using (by grind); exact h.small n (by grind [reach]) j (by grind) (by grind)
  · push_cast; linarith [mul_nonneg r.cast_nonneg Real.pi_pos.le]

theorem exists_uncut (b : s.b₀ = 1) (w) : ∃ C ≥ (0 : ℝ), ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {B : Graded r} {π} {X : B.Space → (toric r).Mod R} {e z}
    (E : Whole (wide (w + r + 2)) π X), Small s w X e z → B.defect w (E.ranks s 0) ≤ C * e ∧ len (E.module s 0) ≤ C * z ∧ ∀ χ, ∀ K ≥ 0, ∀ ε ≥ 0, Near π K ε χ →
      |χ (E.ranks s 0) - χ (∑ n, kappa s n • ranks ((widen ⋙ E.functor) ⋙ Γ _ R (n.1 : ℚ) 0))| ≤ C * (K * e + ε * z) := by
  obtain ⟨⟨C, _, rk⟩, C', _, main⟩ := And.intro (exists_rk_le s (2 * r + 4)) (exists_beilinson b w (r + 1))
  obtain ⟨c, c1, c2, c3⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop ((w + 1) * (2 ^ (r + 2) * (r + 3) ^ 2 : ℝ))).and (eventually_ge_atTop (w + r + 2 : ℝ)))).exists
  obtain ⟨D, l₁, l₂⟩ := ((eventually_ge_atTop C).and ((box r 0).eventually_all.2 fun a _ => eventually_ge_atTop (∑ n : Fin (r + 1), (upDegs a).count (n : ℤ) * c))).exists
  have D0 : 0 ≤ D := by linarith
  refine ⟨C' * D, by positivity, fun {R} _ _ _ B π X e z E h => ?_⟩
  have e0 := h.nonneg; have z0 := e0.trans h.le
  let ρ (n : Fin (r + 1)) := ranks ((widen ⋙ E.functor) ⋙ Γ _ R (n.1 : ℚ) 0)
  have sum {a} (m : a ∈ box r 0) {e} (e0 : 0 ≤ e) {f : Fin (r + 1) → ℝ} (h : ∀ n, 0 ≤ f n ∧ f n ≤ c * e) : |∑ n : Fin (r + 1), (upDegs a).count (n : ℤ) * f n| ≤ D * e := by
    grw [abs_sum_le_sum_abs, ← l₂ a m, sum_mul]; exact sum_le_sum fun n _ => by grw [abs_mul, abs_of_nonneg (h n).1, (h n).2, Nat.abs_cast, mul_assoc]
  have tw (V) (a n : ℕ) (j) : ((T a).obj (X V)).obj.hl n j = (X V).obj.hl (n + a : ℕ) j := by rw [Nat.cast_add]; exact cohomologyLength_twist₂ ..
  have up (V) (c : ℕ) {a} (m : a ∈ box r 0) (j) : ((U.obj ((T c).obj (X V))).obj.hl a j).toReal =
      ∑ n : Fin (r + 1), (upDegs a).count (n : ℤ) * ((X V).obj.hl (n + c : ℕ) j).toReal := by
    simpa only [CategoryTheory.Functor.map_id, rank_id, len_Γ, tw] using rank_U (𝟙 ((T c).obj (X V))) m j
  obtain ⟨x, y, k⟩ := main (π := π) (ρ := fun a => ∑ n : Fin (r + 1), ((upDegs a).count (n : ℤ) : ℝ) • ρ n) ((widen ⋙ E.functor) ⋙ U) le_rfl (by simp)
    (D * e) (by positivity) (D * z) (by grw [h.le])
    ⟨fun P f k => (U.congr_map (E.kills _ (widen.map f) k)).trans (U.map_zero ..),
      fun P a m n l => ((ENNReal.toReal_eq_zero_iff _).1 ((up P.V P.a m n).trans (by simp only [h.zero _ _ n (by grind [level_nonneg a])]; simp))).resolve_right
        (Large.cohomologyLength_ne_top₂ (U.obj _).2 _ _),
      fun a m _ => funext fun f => by
        rw [Finset.sum_apply]
        exact ((f.map (widen ⋙ E.functor)).rank_map (U ⋙ Γ _ R a 0)).symm.trans ((rank_U _ m 0).trans (sum_congr rfl fun n _ => by rw [Mat.rank_map]; rfl)),
      fun c a m j p q => (up B.unit c m _).trans_le (le_of_abs_le (sum m e0 fun n => ⟨by simp,
        (h.small _ (by grind [reach]) _ (by omega) (by omega)).trans (le_mul_of_one_le_left e0 c1)⟩)),
      fun c j p q => by
        obtain ⟨p, q⟩ : (0 - r - 1 : ℝ) ≤ j ∧ (j + 1 : ℝ) ≤ 0 := ⟨mod_cast p, mod_cast q⟩
        grw [Stability.rk_shift, ← l₁]
        refine rk ((T c.1).obj _) e e0 (fun n m j k => ?_) _ (by push_cast; nlinarith only [p, Real.pi_pos]) (by nlinarith only [q, Real.two_le_pi])
        lift n to ℕ using (by grind only [mem_Icc])
        rw [mem_Icc] at m k; rw [Int.cast_natCast, tw]; exact h.small _ (by unfold reach; omega) j k.1 (by omega)⟩
    (fun a m => by
      simp only [map_sum, map_smul]
      refine sum m e0 fun n => ⟨defect_nonneg _, (E.defect_le (exact_Γ _ 0) e0 fun a j k l => ?_).trans (by grw [← c2, ← mul_assoc])⟩
      rw [len_Γ, cohomologyLength_shift₃, tw, zero_add]; rw [abs_le] at l
      obtain k | k := k.lt_or_gt; exacts [h.small _ (by unfold reach; omega) j (by omega) k, by rwa [h.zero _ _ j k]])
    fun a m => by
      simp only [map_sum, map_smul, ρ, size_ranks]
      exact sum m z0 fun n => ⟨len_nonneg _, (len_def _).trans_le <| (sum_le_card_nsmul _ _ z fun (a : Fin _) _ => (len_Γ ..).trans_le ((congrArg _ (tw B.unit a n 0)).trans_le
        (h.size _ (by unfold reach; omega)))).trans (by grw [← c3]; simp)⟩
  refine ⟨mul_assoc C' D e ▸ x, mul_assoc C' D z ▸ y, fun χ K K0 ε ε0 n => le_of_eq_of_le (congrArg (|χ _ - χ ·|) ?_) ((k χ K K0 ε ε0 n).trans_eq (by ring))⟩
  simp only [level_nonneg, ite_true, smul_sum, smul_smul]
  exact .trans (sum_congr rfl fun n _ => by rw [← sum_smul]; simp [kappa, Scale.coef, share, ρ]) sum_comm

theorem exists_near_core (b : s.b₀ = 1) (w) : ∃ C ≥ (0 : ℝ), ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (σ : Angles (w + r + 2) R s) {B : Graded r} {π}
    {X : B.Space → (toric r).Mod R} {e z}, Small s w X e z → ∀ θ ∈ Set.Ioo (-0.4) (-0.3), ∀ (E : Whole (wide (w + r + 2)) π X) F, Commutes E F (fun V => σ.hiπ θ (X V)) →
      B.size w (F.ranks s 0) ≤ C * z ∧ ∀ χ, ∀ K ≥ 0, ∀ ε ≥ 0, Near π K ε χ →
        |χ (F.ranks s 0) - χ (∑ n, kappa s n • ranks ((widen ⋙ E.functor) ⋙ Γ _ R (n.1 : ℚ) 0))| ≤ C * (K * e + ε * z) := by
  obtain ⟨⟨C, C0, main⟩, C', _, err⟩ := And.intro (exists_uncut b w) (exists_error b w)
  choose c c0 tw using exists_mass_twist (n := w + r + 2) s
  obtain ⟨D, D0, hD⟩ : ∃ D ≥ 0, D = ∑ a : Fin (w + r + 2), 2 * (c a.1 * C') := ⟨_, sum_nonneg fun a _ => by have := c0 a.1; positivity, rfl⟩
  refine ⟨3 * C + D, by positivity, fun {R} _ _ _ σ B π X e z h θ m E F k => ?_⟩
  obtain ⟨d, sz, main⟩ := main E h
  have := Real.pi_gt_three; have := s.le; have e0 := h.nonneg; have z0 := e0.trans h.le
  obtain ⟨-, kF, dF⟩ := (σ.inside (α := 0) (fun V => (h.below b σ.standard V).between_hi θ) (by linarith [m.1])).regular F
  let g : E.module s 0 ⟶ F.module s 0 := Functor.whiskerRight k.hom _
  have gp : len (E.module s 0) + len (F.module s 0) - 2 * rank g ≤ D * e := by
    rw [len_def, len_def, rank_def, ← sum_add_distrib, mul_sum, ← sum_sub_distrib, hD, sum_mul]
    refine sum_le_sum fun a _ => ?_
    have t := ((σ.isTri θ (X B.unit)).map (T a.1)).map U; have := c0 a.1
    have low (θ X) := σ.standard.turns_U.below ((σ.turns (widen.obj ⟨B.unit, a⟩).a).below (σ.below_lo θ X))
    have x := (exact_Ψ s 0).right t; have y := exact_Ψ s 0 t
    rw [len_cohomology _ _ (_⟦_⟧), Stability.rk_shift, Stability.rk_of_below _ (low ..) (by push_cast; linarith [m.2])] at x
    have : rank ((Ψ s 0).map (U.map ((T a.1).map (σ.loι θ (X B.unit))))) ≤ 2 * (c a.1 * (C' * e)) := by
      grw [rank_le_src, len_cohomology, Stability.rk_le₂ _ (((σ.isExt (θ - 2 * Real.pi) _).map (T a.1)).map U), Stability.rk_of_below _ (low ..) (by linarith [m.2]),
        zero_add, Stability.rk_le_mass, σ.standard.mass_U_le, tw, ← err σ.standard h θ m, error]
    exact le_of_eq_of_le (b := len ((Ψ s 0).obj (U.obj ((T a.1).obj (X B.unit)))) + len ((Ψ s 0).obj (U.obj ((T a.1).obj (σ.hi θ (X B.unit))))) -
      2 * rank ((Ψ s 0).map (U.map ((T a.1).map (σ.hiπ θ (X B.unit)))))) rfl (by linarith only [x, y, this])
  have sF : len (F.module s 0) ≤ (C + D) * z := by linarith only [gp, sz, rank_le_src g, mul_le_mul_of_nonneg_left h.le D0]
  refine ⟨(size_ranks _).trans_le (by linarith only [sF, mul_nonneg C0 z0]), fun χ K K0 ε ε0 n => ?_⟩
  have x := n.le_map g (fun P f e => by rw [ranks_of, Functor.comp_map, show (widen ⋙ E.functor).map f = 0 from E.kills _ _ e, Functor.map_zero, RamanujanBound.rank_zero]) kF
  grw [gp, sz, sF, ← Whole.ranks, ← Whole.ranks, d, dF] at x
  grw [abs_sub_le _ (χ (E.ranks s 0)), x, main χ K K0 ε ε0 n]
  linarith only [mul_nonneg C0 (mul_nonneg K0 e0)]

end GaussianVarieties.Round
