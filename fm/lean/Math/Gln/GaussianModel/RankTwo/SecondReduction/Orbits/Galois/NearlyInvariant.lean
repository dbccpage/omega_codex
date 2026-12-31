import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.ValueFromSections
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.Taylor

noncomputable section
namespace RankTwoForms.Integers.Orbits.Galois
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset Cover
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} [Tensor F] {ι : Type} [Finite ι] {𝒜 : Polys τ F} {𝔸 : Type} {A : Angle × 𝔸 → F.Sub ι} {J : Jet F ι}
  {b δ η : ℝ} {v d : ℕ}

theorem exists_greedy (C : 𝔸 → F.Sub ι) (P : 𝔸 → Prop) (p : 0 < η) :
    ∃ s : Finset 𝔸, (∀ a ∈ s, P a) ∧ #s * η ≤ Nat.card ι ∧ ∀ a, P a → exc (s.inf C) (C a) ≤ η := by
  classical
  by_contra! h
  have (n : ℕ) : ∃ s : Finset 𝔸, (∀ a ∈ s, P a) ∧ #s ≤ n ∧ n * η + rk (s.inf C) ≤ Nat.card ι := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨s, m, c, l⟩ := ih
      obtain ⟨a, q, e⟩ := h s m (by grw [c]; linarith [rk_nonneg (s.inf C)])
      exact ⟨insert a s, by simpa [q], (card_insert_le ..).trans (by omega), by rw [inf_insert, inf_comm]; rw [excess_eq_rank_sub_rank_inf₂] at e; push_cast; linarith⟩
  obtain ⟨n, l⟩ := exists_nat_gt (Nat.card ι / η)
  obtain ⟨s, -, -, e⟩ := this n
  linarith [(div_lt_iff₀ p).1 l, rk_nonneg (s.inf C)]

theorem avg_rotate (f : Angle → ℝ) (z : 0 < d) (k : ℕ) : (avg d fun θ => f ((Angle.node d k : Angle) + θ)) = avg d fun θ => f θ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := sum_range_sub (fun r : ℕ => f (Angle.spot d k + Angle.spot d r)) d
    rw [Angle.spot_self, Nat.cast_zero, Angle.spot_zero, sub_self, sum_sub_distrib, sub_eq_zero] at this
    rw [← ih]; simp only [avg, Angle.coe_node]; rw [← this]; simp only [← Angle.spot_add]; congr! 4; push_cast; ring

variable [Zero 𝔸] [Infinite 𝔸] {Z : Cover 𝒜 𝔸}

theorem abs_avg_rk_le (h : Z.Taylor b A J) (p : 0 < v) : ∀ᶠ d in atTop, |(avg d fun θ => rk (J v θ)) - v * rankOf A| ≤ b + 2 := by
  have i := h.inside 0
  simp only [add_zero, Prod.mk.eta] at i
  obtain ⟨ξ, c, q, l⟩ := ((Z.caps i.off i.steady (l := rankOf A)
    (fun _ q => (i.tendsto.eventually_le_const (lt_add_of_pos_right _ q)).frequently) p one_pos).and (eventually_small 1 one_pos)).exists
  filter_upwards [eventually_grid.1 (c.and (i.out v p ξ q)), eventually_gt_atTop 0] with d e z
  obtain ⟨ε, c, Γ, f, r, s, e⟩ := e.exists
  rw [← Z.rk_marked (fun _ => h.pure v _) z, abs_le]; rw [excess_of_ge₂ s] at e
  constructor <;> linarith [c.rk_le f, rk_mono s]

theorem exists_jet_near (h : Z.Taylor b A J) (n : ∀ᶠ a in cofinite, ∀ θ θ', dist (A (θ, a)) (A (θ', a)) ≤ δ) (p : 0 < v) :
    ∀ᶠ d in atTop, ∃ θ, dist (J v θ) (Z.glue v 0 d v fun θ => J v θ) ≤ v * δ + 4 * b + 5 := by
  have near (φ : Angle) : ∀ᶠ x : ℕ × Angle in atTop ×ˢ 𝓝 φ, (avg x.1 fun θ => dist (J v θ) (J v (θ + x.2))) ≤ v * δ + 4 * b + 5 := by
    have s := h.sup (h.rotate φ); have i := h.inf (h.rotate φ)
    have l := le_of_tendsto (b := δ) (s.sections.tendsto.sub i.sections.tendsto) (eventually_most.2 (n.mono fun a n θ => dist_eq_rk (A (θ, a)) _ ▸ n ..))
    obtain ⟨ε, q, u⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (h.continuous v)) 1 one_pos
    filter_upwards [((abs_avg_rk_le s p).and ((abs_avg_rk_le i p).and (eventually_gt_atTop 0))).prod_mk (Metric.ball_mem_nhds φ q)] with x ⟨⟨s, i, z⟩, m⟩
    refine (avg_mono (g := fun θ => rk (J v θ ⊔ J v (θ + φ)) - rk (J v θ ⊓ J v (θ + φ)) + 1) fun θ _ => ?_).trans ?_
    · rw [← dist_eq_rk]; exact (dist_triangle_right _ _ (J v (θ + φ))).trans (add_le_add le_rfl (u (by rwa [dist_add_left])).le)
    · rw [avg_add, avg_sub, avg_const z]; linarith [(abs_le.1 s).2, (abs_le.1 i).1, mul_le_mul_of_nonneg_left l v.cast_nonneg]
  have := isCompact_univ.mem_prod_nhdsSet_of_forall fun φ _ => near φ
  rw [nhdsSet_univ, mem_prod_top] at this
  filter_upwards [this, eventually_gt_atTop 0] with d l z
  have z' : (0 : ℝ) < d := by positivity
  have : ∑ r ∈ range d, (avg d fun θ => dist (J v (Angle.node d r)) (J v θ)) ≤ ∑ r ∈ range d, (v * δ + 4 * b + 5) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun r _ => l ((Angle.node d r) : Angle))
    rw [← sum_congr rfl fun (r : ℕ) _ => avg_rotate (fun θ => dist (J v (Angle.node d r)) (J v θ)) z r]
    simp only [avg, ← sum_div]; rw [sum_comm]
  obtain ⟨r, -, l⟩ := exists_le_of_sum_le (nonempty_range_iff.2 z.ne') this
  refine ⟨(Angle.node d r), le_trans (le_of_eq ?_) l⟩
  have a (θ : Adele) := h.pure v θ
  rw [← Z.marked_const (a (Angle.node d r)) z, dist_eq_rk, ← Z.marked_sup (fun _ => a _) a z, ← Z.marked_inf (fun _ => a _) a,
    Z.rk_marked (fun θ => (a _).sup (a θ)) z, Z.rk_marked (fun θ => (a _).inf (a θ)) z, ← avg_sub, Z.marked_const (a (Angle.node d r)) z]
  simp only [dist_eq_rk]

variable (Z) in
structure Ground (a : 𝔸) where
  field : SubField F
  α : Qbar
  D (v : ℕ) : F.Map (Fin v) (Fin v)
  isAt (v : ℕ) : Z.IsAt a α (D v)
  packings : field.HasPackings
  kernel (v : ℕ) (w s : ℚ) : field (𝒜.kernel (Fin v) w α s)

def Ground.Has {a} (E : Ground Z a) (J : Jet F ι) : Prop := ∀ v θ, E.field (((E.D v).left ι).image (J v θ))

theorem exists_near_value (h : Z.Taylor b A J) (n : ∀ᶠ a in cofinite, ∀ θ θ', dist (A (θ, a)) (A (θ', a)) ≤ δ) (p : 0 < η) :
    ∀ᶠ a in cofinite, ∀ E : Ground Z a, E.Has J → ∃ U, E.field U ∧ dist (A (0, a)) U < 5 * δ + 4 * η := by
  have i := h.inside 0
  simp only [add_zero, Prod.mk.eta] at i
  obtain ⟨v, v0, large⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop ((15 * b + 20) / η))).exists
  obtain ⟨ξ, ⟨q, l⟩, -, l'⟩ := ((eventually_small 1 one_pos).and (eventually_small (Nat.card (Fin v × ι) / η) one_pos)).exists
  obtain ⟨d, d0, ⟨θ, near⟩, e⟩ := ((eventually_gt_atTop 0).and ((exists_jet_near h n v0).and (eventually_grid.1 (i.out v v0 ξ q)))).exists
  obtain ⟨k, k0, Γ, f, r, le, e⟩ := ((eventually_gt_atTop 0).and ((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually e)).exists
  let C (a) := Z.cond v a d (k : ℝ)⁻¹ fun θ => A (θ, a)
  obtain ⟨s, fit, c, all⟩ := exists_greedy C (fun a => exc Γ (C a) ≤ ξ * (k : ℝ)⁻¹) (η := η / k) (by positivity)
  have : exc Γ (s.inf C) ≤ 1 := (excess_finsetInf_right_le_sum ..).trans ((sum_le_card_nsmul _ _ _ fit).trans (le_trans (by grw [← c]; simp; field_simp; rfl) l'))
  filter_upwards [f, n, s.eventually_cofinite_notMem, eventually_most.1 (i.tendsto.eventually_le_const (lt_add_of_pos_right _ p))] with a f n m ρ E has
  refine exists_near_of_leading (Γ := ((E.D v).left ι).image (s.inf C)) (ξ := η + δ) E.packings (E.kernel v) (has v θ) (i.off _) k0 (fun t t0 l => ?_) ?_
  · refine (excess_leading_le (E.isAt v) d0 t0 (by positivity) l m (A := fun θ a => A (θ, a)) (fun _ _ => i.off _) (i.off _) rfl).trans ((excess_triangle₄ _ (C a) _).trans ?_)
    grw [all a f, Z.excess_cond_le_mul_avg (fun _ => i.off _) (fun _ => i.off _) d0 (by positivity) (by linarith), avg_le d0 fun _ _ => (excess_le_dist₂ ..).trans (n ..)]
    exact le_of_eq (by ring)
  rw [Lin.Map.rk_image_eq _ _ (injective_left (E.isAt v).bijective.1)]
  grw [Lin.Map.excess_image_le₄, ρ]
  set H := Z.glue v 0 d v fun θ => J v θ
  linarith [excess_triangle₄ (J v θ) H Γ, excess_triangle₄ (J v θ) Γ (s.inf C), excess_le_dist₂ (J v θ) H, (abs_le.1 (abs_rk_sub_le (J v θ) H)).1, rk_mono le, (div_lt_iff₀ p).1 large]

end RankTwoForms.Integers.Orbits.Galois
