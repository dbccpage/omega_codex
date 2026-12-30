import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.Taylor

noncomputable section
namespace RankTwoForms.Integers.Orbits.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Polys τ F} {𝔸 : Type} [Zero 𝔸] {Z : Cover 𝒜 𝔸} {ι : Type} [Finite ι]

theorem exists_greedy {β : Type} (P : β → Prop) (H : F.Sub ι) (C : β → F.Sub ι) {δ : ℝ} (p : 0 < δ) :
    ∃ s : Finset β, (∀ a ∈ s, P a) ∧ #s * δ ≤ Nat.card ι ∧ ∀ a, P a → exc (H ⊓ s.inf C) (C a) ≤ δ := by
  classical
  by_contra! h
  have top (X : F.Sub ι) : exc ⊤ X ≤ Nat.card ι := (excess_le_rk₂ ..).trans (rk_le_card _)
  have (n : ℕ) : ∃ s : Finset β, (∀ a ∈ s, P a) ∧ #s ≤ n ∧ n * δ ≤ exc ⊤ (H ⊓ s.inf C) := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n k =>
      obtain ⟨s, z, c, k⟩ := k
      obtain ⟨a, a0, l⟩ := h s z (le_trans (by gcongr) (k.trans (top _)))
      refine ⟨insert a s, by simpa [a0] using z, (card_insert_le ..).trans (by omega), ?_⟩
      rw [inf_insert, inf_comm (C a), ← inf_assoc]; rw [corank_eq] at k ⊢; rw [excess_eq_rank_sub_rank_inf₂] at l; push_cast; linarith
  obtain ⟨n, l⟩ := exists_nat_gt (Nat.card ι / δ)
  obtain ⟨s, -, -, k⟩ := this n
  exact ((div_lt_iff₀ p).1 l).not_ge (k.trans (top _))

omit [Tensor F] in
theorem pow_left_unit (X : F.Sub Unit) : (X.pow ι).left Unit = X.right ι := by ext; simp [Unique.forall_iff]

variable {A : Adele → 𝔸 → F.Sub Unit} {σ b η : ℝ}

theorem Bezout.fits {v : ℕ} {J : Adele → F.Sub (Fin v)} {M c ξ} (h : Z.Bezout A J M c) (z : 0 < ξ) (l : v ≤ M * ξ) (p : 0 < η) (j : FldInt := 0) : ∀ᶠ i in grid,
    ∃ Γ, Z.Fits i ξ Γ (fun θ a => A θ a ⊓ A (θ + j) a) ∧ v ≤ rk Γ + c + η ∧ Γ ≤ Z.glue v 0 i.1 v fun θ => (J θ).left Unit := by
  refine eventually_grid.2 ((h j η p).mono fun d h => ?_)
  filter_upwards [h, self_mem_nhdsWithin] with ε h (ε0 : 0 < ε)
  let H := (range d).inf fun r => Z.arc v 0 d r v ⊔ J (Angle.node d r)
  let C a := (range d).inf fun r => Z.arc v a d r ε ⊔ (A (Angle.node d r) a ⊓ A (Angle.node d r + j) a).pow (Fin v)
  obtain ⟨s, n, k, f⟩ := exists_greedy (· ≠ 0) H C (mul_pos z ε0)
  have h : exc ⊤ (H ⊓ s.inf C) ≤ c + η := by
    convert h s (n 0 · rfl) (le_of_mul_le_mul_right (by rw [Nat.card_fin] at k; linarith) z) using 2
    rw [Finset.inf_comm, ← Finset.inf_inf]; rfl
  refine ⟨(H ⊓ s.inf C).left Unit, (eventually_cofinite_ne 0).mono fun a n => le_trans (le_of_eq ?_) (f a n), ?_, (left_mono inf_le_left).trans_eq ?_⟩
  · have : (C a).left Unit = Z.cond v a d ε fun θ => A θ a ⊓ A (θ + j) a := by simp only [C, glue, left_finsetInf, left_sup, pow_left_unit]
    dsimp only; rw [← this]; simp
  · rw [corank_eq, Nat.card_fin] at h; rw [rk_left, Nat.card_unique]; push_cast; linarith
  · simp only [H, glue, left_finsetInf, left_sup]

theorem Fits.weaken {v i ξ} {Γ : F.Sub (Fin v × ι)} {X Y} (h : Z.Fits i ξ Γ X) (l : ∀ θ a, X θ a ≤ Y θ a) : Z.Fits i ξ Γ Y :=
  Eventually.mono h fun _ => (excess_mono₃ le_rfl (Z.glue_mono fun _ => right_mono (l ..))).trans

def lift (φ : Adele) (θ : Angle) : Adele := φ + Angle.lift (θ - φ)

@[simp] theorem coe_lift (φ θ) : (lift φ θ : Angle) = θ := by simp [lift]

theorem abs_lift_le (ψ θ) : ‖lift ψ θ‖ ≤ ‖ψ‖ + Adele.cellSize := norm_add_le_of_le le_rfl (Angle.norm_lift_le _)

open Classical in
def fnOf (φ : Adele) (A : Adele → 𝔸 → F.Sub Unit) (z : Angle × 𝔸) : F.Sub Unit := if z.2 = 0 then ⊥ else A (lift φ z.1) z.2

def jetOf (J : ∀ m : ℕ, Adele → F.Sub (Fin m)) : Jet F Unit := fun m θ => (J m (lift 0 θ)).left Unit

namespace IsSystem
variable {J : ∀ m : ℕ, Adele → F.Sub (Fin m)} (h : Z.IsSystem A J σ b)
include h

theorem off (θ a) : On 𝒜.sitesᶜ (A θ a) := h.sites.elim fun _ k => On.compl (k.2.2 θ a) k.2.1

theorem jetOf_coe (m) (θ : Adele) : jetOf J m θ = (J m θ).left Unit := by
  obtain ⟨n, e⟩ := Angle.coe_eq_coe_iff.1 (coe_lift 0 θ).symm
  rw [jetOf, ← e, h.periodic m n]

theorem eventually_turns (φ) (j : FldInt) (p : 0 < η) : ∀ᶠ a in cofinite, dist (A φ a) (A (φ + j) a) ≤ η := by
  obtain ⟨η, rfl⟩ : ∃ γ, 8 * γ = η := ⟨η / 8, by ring⟩
  have p : 0 < η := by linarith
  suffices ∀ᶠ a in cofinite, 1 - σ - 3 * η < rk (A φ a ⊓ A (φ + j) a) by
    filter_upwards [this, (h.tendsto_rk φ).eventually_le_const (lt_add_of_pos_right _ p), (h.tendsto_rk (φ + j)).eventually_le_const (lt_add_of_pos_right _ p)] with a _ _ _
    rw [dist_eq_rk]; linarith [rk_sup_add_inf (A φ a) (A (φ + j) a)]
  by_contra! f
  obtain ⟨δ, δ0, n⟩ := h.near η p
  obtain ⟨v, v0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_gt_atTop (b + 2))).exists
  obtain ⟨t, -, pos⟩ := MeasureTheory.exists_mem_forall_mem_nhdsWithin_pos_measure (μ := MeasureTheory.volume.restrict (Adele.cell 1)) (s := .univ) (by simp)
  have := Z.caps_of_arc (X := fun θ a => A (θ + (φ - t)) a ⊓ A (θ + j + (φ - t)) a) (l := 1 - σ - η) (fun _ _ => Class.inf _ (h.off ..) (h.off ..)) Metric.isOpen_ball
    (pos _ (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t δ0))) (f.mono fun a f θ m => by
      have l := (mem_ball_iff_norm.1 m).le
      linarith [n (θ + (φ - t)) φ (by convert l using 2; ring) a, n (θ + j + (φ - t)) (φ + j) (by convert l using 2; ring) a,
        le_of_abs_le ((abs_rk_sub_le ..).trans (dist_inf_inf (A (θ + (φ - t)) a) (A (θ + j + (φ - t)) a) (A φ a) (A (φ + j) a)))]) v0 one_pos
  obtain ⟨ξ, k, (ξ0 : 0 < ξ)⟩ := (this.and self_mem_nhdsWithin).exists
  obtain ⟨i, k, Γ, f, r, -⟩ := (k.and ((h.bezout v (v / ξ) (φ - t)).fits ξ0 (div_mul_cancel₀ _ ξ0.ne').ge one_pos j)).exists
  linarith [k.rk_le f]

theorem eventually_near (T : ℝ) (p : 0 < η) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ a in cofinite, ∀ s t : Adele, ‖s‖ ≤ T → ‖t‖ ≤ T → dist (s : Angle) t ≤ δ →
    dist (A s a) (A t a) ≤ η := by
  have : ∀ᶠ x : (ℝ × 𝔸) × Adele × Adele in (𝓝[>] 0 ×ˢ cofinite) ×ˢ 𝓝ˢ (Metric.closedBall 0 T),
      dist (x.2.1 : Angle) x.2.2 ≤ x.1.1 → dist (A x.2.1 x.1.2) (A x.2.2 x.1.2) ≤ η := by
    refine (isCompact_closedBall ..).mem_prod_nhdsSet_of_forall fun ⟨s, t⟩ _ => ?_
    by_cases e : (s : Angle) = t
    · obtain ⟨n, rfl⟩ := Angle.coe_eq_coe_iff.1 e
      obtain ⟨δ, δ0, k⟩ := h.near (η / 3) (by positivity)
      filter_upwards [((h.eventually_turns (η := η / 3) s n (by positivity)).prod_inr _).prod_mk (Metric.closedBall_mem_nhds _ δ0)] with ⟨⟨_, a⟩, x, y⟩ ⟨l, m⟩ _
      have m := max_le_iff.1 m
      linarith [k x s (mem_closedBall_iff_norm.1 m.1) a, k y (s + n) (mem_closedBall_iff_norm.1 m.2) a, dist_triangle4 (A x a) (A s a) (A (s + n) a) (A y a), dist_comm (A y a) (A (s + n) a)]
    · have c : Continuous fun x : Adele × Adele => dist (x.1 : Angle) x.2 := by fun_prop
      exact (((tendsto_fst.comp tendsto_fst).mono_right nhdsWithin_le_nhds).eventually_lt ((c.tendsto (s, t)).comp tendsto_snd) (dist_pos.2 e)).mono
        fun _ l k => (l.not_ge k).elim
  exact this.curry.curry.mono fun _ k => k.mono fun _ k s t a b => k.self_of_nhdsSet (s, t) (by simpa using ⟨a, b⟩)

theorem eventually_fnOf (ψ : Adele) (T : ℝ) (p : 0 < η) : ∀ᶠ a in cofinite, ∀ t : Adele, ‖t‖ ≤ T → dist (A t a) (fnOf ψ A (t, a)) ≤ η := by
  obtain ⟨δ, k, (δ0 : 0 < δ)⟩ := ((h.eventually_near (max T (‖ψ‖ + Adele.cellSize)) p).and self_mem_nhdsWithin).exists
  filter_upwards [k, eventually_cofinite_ne 0] with a k z t l
  rw [fnOf, ite_eq_right z]; exact k _ _ (le_max_of_le_left l) (le_max_of_le_right (abs_lift_le ..)) (by simpa using δ0.le)

theorem taylor [Infinite 𝔸] (ψ : Adele) : Z.Taylor b (fnOf ψ A) (jetOf J) ∧ rankOf (fnOf ψ A) = 1 - σ := by
  have bound := abs_lift_le ψ
  have o {S} (o : ∀ θ a, On S (A θ a)) z : On S (fnOf ψ A z) := by unfold fnOf; split; exacts [Class.bot _, o ..]
  have pure m θ : Pure (Z.ring m) (jetOf J m θ) := fun T t x n => mem_left.2 fun k => by simpa using h.pure m _ T t _ (mem_left.1 n k)
  have t : Tendsto (fun z => rk (fnOf ψ A z)) (most 𝔸) (𝓝 (1 - σ)) := Metric.tendsto_nhds.2 fun η p => by
    obtain ⟨δ, δ0, k⟩ := h.near _ (half_pos p)
    have : ∀ᶠ x : 𝔸 × Adele in cofinite ×ˢ 𝓝ˢ (Metric.closedBall 0 (‖ψ‖ + Adele.cellSize)), dist (rk (A x.2 x.1)) (1 - σ) < η :=
      (isCompact_closedBall ..).mem_prod_nhdsSet_of_forall fun s _ => by
      filter_upwards [(Metric.tendsto_nhds.1 (h.tendsto_rk s) _ (half_pos p)).prod_mk (Metric.closedBall_mem_nhds _ δ0)] with x ⟨l, m⟩
      exact (dist_triangle ..).trans_lt ((add_lt_add_of_le_of_lt ((abs_rk_sub_le ..).trans (k _ _ (mem_closedBall_iff_norm.1 m) x.1)) l).trans_eq (add_halves _))
    exact eventually_most.2 ((this.curry.and (eventually_cofinite_ne 0)).mono fun a k θ => by
      simpa [fnOf, k.2] using k.1.self_of_nhdsSet _ (mem_closedBall_zero_iff.2 (bound θ)))
  refine ⟨⟨fun φ => ?_, h.sites.elim fun _ k => .of_on k.1 (o k.2.2), pure, fun m => ?_, fun {m m' f} l p θ x n => mem_left.2 fun k => ?_⟩, t.limUnder_eq⟩
  · obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ φ
    refine .of_le (ρ := 1 - σ) h.nonneg (fun _ => o h.off _) (fun η p => (h.eventually_near (‖ψ‖ + Adele.cellSize) p).mono fun δ k => ?_) (fun η p => ?_) fun v v0 η p => ?_
    · filter_upwards [k, eventually_cofinite_ne 0] with a k z θ θ' l
      simpa [fnOf, z] using k _ _ (bound (θ + φ)) (bound (θ' + φ)) (by simpa)
    · exact eventually_most.2 ((eventually_most.1 (t.eventually_le_const (lt_add_of_pos_right _ p))).mono fun _ k _ => k _)
    filter_upwards [(h.bezout v _ φ).fits (half_pos p) (div_mul_cancel₀ _ (half_pos p).ne').ge p, eventually_fine v0] with i ⟨Γ, f, r, l⟩ z
    have l : Γ ≤ Z.glue v 0 i.1 v fun θ => jetOf J v (θ + φ) := by simpa only [← Angle.coe_add, h.jetOf_coe]
    refine ⟨Γ, add_halves η ▸ (f.weaken fun _ _ => inf_le_left).of_near z (fun _ _ => h.off ..) (fun _ _ => o h.off _) ?_, by linarith, l, ?_⟩
    · filter_upwards [h.eventually_fnOf ψ (Adele.cellSize + ‖φ‖) (half_pos p)] with a k θ m
      exact (excess_le_dist₂ ..).trans (k (θ + φ) (norm_add_le_of_le (norm_cell m) le_rfl))
    · have e θ : rk (jetOf J v θ) = v - v * σ := by
        have := h.free v (lift 0 θ) v (by simp)
        rw [kernel_self, sup_bot_eq, corank_eq] at this; simp [jetOf, ← this]
      rw [excess_of_ge₂ l, Z.rk_marked (fun _ => pure _ _) z.1]; simp only [e, avg_const z.1]; linarith
  · rw [Angle.isOpenQuotientMap_coe.isQuotientMap.continuous_iff]
    simpa only [Function.comp_def, h.jetOf_coe] using continuous_left.comp (h.continuous m)
  · have := h.ideal p m _ _ (h.cut _ l (Lin.Map.mem_image.2 ⟨_, mem_left.1 n k, rfl⟩))
    rw [Acts.mul, 𝒜.oper_oper_cut (.mul p) .id, 𝒜.oper_congr_cut (S := fun i p => f i * p) ((IsOper.mul p).comp (.cut _)) (.of_forall fun i q _ =>
      Polynomial.modByMonic_eq_of_dvd_sub (Polynomial.monic_X_pow _) (by rw [← mul_sub]; exact (Polynomial.dvd_modByMonic_sub ..).mul_left _))] at this
    simpa using this

end IsSystem
end RankTwoForms.Integers.Orbits.Cover
