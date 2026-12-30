import Gln.GaussianModel.MaassForms.Curve.Hom
import Gln.GaussianModel.MaassForms.Curve.Slopes.Tilt

noncomputable section

namespace Maass.Slopes

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Divisor

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P] [MulAction G P']
  [Points G P'] {ι κ : Type} [Finite ι] {C : Curve Ω G P} {C' : Curve Ω' G P'} {v : C.Var} {v' : C'.Var} {T : Frame Ω G P} {A : Ω.Sub ι}
  {S X : Ω'.Sub ι} {ε : ℝ} {y : P}

theorem exists_bundle_on {R : Set Site} (a : v.field A) (o : On R A) (p : 0 < ε) : ∃ B, v.Subbundle₃ B ∧ On R B ∧ dist A B < ε := by
  obtain ⟨U, s, c, o⟩ := On.exists_countable o
  obtain ⟨B, b, d⟩ := v.exists_subbundle_dist_lt₃ a p
  obtain ⟨t, q, small⟩ := exists_pos_mul_lt (sub_pos.2 d) (v.ht B)
  have k : IsTilt v [(t⁻¹, A), (t⁻¹, A)] := by simp [IsTilt, q, a]
  let S := tilted marking_empty k
  have e (X) : t * (S.d X + t⁻¹ * rk X) = rk A - dist X A - t * v.ht X := by simp [S, tilted_d, dist_eq_two_mul_excess X A]; field_simp; ring
  have x : v.Subbundle₃ (S.best t⁻¹) := S.best_mem _
  refine ⟨_, x, ⟨U, s, c, fun g f => eq_of_le_of_rk_le (S.le_best ((v.subbundle_perm g).2 x) ?_) (by simp)⟩, ?_⟩
  · rw [Super.gap, S.H_eq, sub_nonpos, ← mul_le_mul_iff_right₀ q, e, e, v.ht_perm, ← (perm g).dist_eq, On.fixed o f]
  · have := mul_le_mul_of_nonneg_left (S.le_H b t⁻¹) q.le
    rw [S.H_eq, e, e, dist_comm, dist_comm _ A] at this
    linarith [mul_nonneg q.le (v.ht_nonneg x)]

variable [IsRich Ω] [IsRich Ω'] (ρ : v.Hom v' (.refl G))

theorem exists_frames (w : ℝ) {R : Set Site} (c : R.Countable) : ∃ T ∈ v.frames, ∃ T' ∈ v'.frames, w ≤ T.width ∧ Disjoint T.sites R ∧
    Disjoint T'.sites R ∧ T'.unit = T.unit ∧ (HaarGroup.Level.refl G).Maps (ρ.emb ·) T v.pt T' v'.pt := by
  obtain ⟨T, m, T', m', l, h⟩ := ρ.wide (max w 1)
  obtain ⟨g, d⟩ := Site.exists_disjoint (T.countable.union T'.countable) c
  rw [Set.image_union, Set.disjoint_union_right] at d
  have p : 0 < T.width := by linarith [le_max_right w 1]
  refine ⟨_, v.move_mem m g, _, v'.move_mem m' g, le_of_max_le_left l, d.1.symm, d.2.symm, ?_, h.width,
    fun ψ => (ρ.emb.map_perm g (v.field_K m ψ)).trans (congrArg _ (h.K ψ))⟩
  simpa [Frame.rk_K, h.width, p.le, p.ne'] using (congrArg rk (h.K 0)).symm.trans (ρ.emb.rk_eq (v.field_K m 0))

theorem map_mark {E} (m : T ∈ v.frames) (k : v.field (T.K E)) (a : v.field A) :
    ρ.emb (T.mark E A) = (ρ.emb (T.K E)).pow ι ⊔ ρ.emb A ⊓ (ρ.emb (T.K 0)).pow ι := by
  have z := v.const_le (v.const_K_zero m)
  rw [Frame.mark, ρ.emb.map_sup (by in_class) (by in_class), ρ.emb.map_inf a (by in_class), ρ.emb.map_pow k, ρ.emb.map_pow z]

theorem layer_le (r : v.Rational y) (m : T ∈ v.frames) (a : v.const A) (o : On T.sitesᶜ A) (o' : On T.sitesᶜ S) {N : Ω.Sub ι} (n : v.const N)
    (l : N ≤ (T.K 0).pow ι) (α : Profile G) : rk (ρ.emb N ⊓ S) ≤
      rk (ρ.emb (N ⊓ (T.K (α.about y)).pow ι) ⊓ S) + T.unit * (T.jets (α.about y) N A + α.mass * rk (ρ.emb A ⊓ S)) := by
  have z := v.const_le (v.const_K_zero m)
  have k := v.const_le (v.const_K m (r.div α))
  replace a := v.const_le a
  replace n := v.const_le n
  have i {X : Ω'.Sub ι} (o : On T.sitesᶜ X) {E} (k : v.field (T.K E)) := (On.indep_compl (ρ.emb.toPPoint.on k (T.on_K E)) o).symm
  replace o : On T.sitesᶜ (ρ.emb A) := ρ.emb.toPPoint.on a o
  replace l := (ρ.emb.mono n (by in_class) l).trans (ρ.emb.map_pow z).le
  have le := ρ.emb.mono k z (T.K_le _)
  have d : rk (ρ.emb (T.K 0)) - rk (ρ.emb (T.K (α.about y))) ≤ T.unit * α.mass := by
    rw [ρ.emb.rk_eq z, ρ.emb.rk_eq k, ← excess_of_ge₂ (T.K_le _)]; simpa using T.excess_kernel_le 0 (α.about y)
  rw [mul_add, Frame.jets, mul_div_cancel₀ _ T.unit_pos.ne', ← ρ.emb.exc_apply_apply n (by unfold Frame.mark; in_class), map_mark ρ m k a,
    ρ.emb.map_inf n (by in_class), ρ.emb.map_pow k]
  have e := layer_pow_inf (i o z) (i o k) (i o' z) (i o' k) le
  have f := rk_layer_pow (i ((On _).inf o o') z) (i ((On _).inf o o') k) le
  simp only [PartialFieldEmb.toPPoint_apply] at e f
  generalize ρ.emb (T.K 0) = Q, ρ.emb (T.K (α.about y)) = Q', ρ.emb N = N', ρ.emb A = A' at *
  have t := excess_triangle₄ (N' ⊓ S) (Q'.pow ι ⊔ A' ⊓ S ⊓ Q.pow ι) (Q'.pow ι)
  rw [excess_of_ge₂ le_sup_left, f, rk_pow, e, excess_eq_rank_sub_rank_inf₂, inf_right_comm] at t
  linarith [excess_inf_inf N' (N' ⊓ S) (Q'.pow ι ⊔ A' ⊓ Q.pow ι) (Q'.pow ι ⊔ S ⊓ Q.pow ι) |>.trans' (excess_mono₃ (le_inf inf_le_left le_rfl) le_rfl),
    excess_eq_zero₂.2 (show N' ⊓ S ≤ Q'.pow ι ⊔ S ⊓ Q.pow ι from le_sup_of_le_right (le_inf inf_le_right (inf_le_left.trans l))),
    mul_le_mul_of_nonneg_left d (rk_nonneg (A' ⊓ S))]

theorem excess_val_le (r : v.Rational y) (a : v.field A) (s : v'.const S) : exc S (ρ.emb (v.val y A)) ≤ exc S (ρ.emb A) := by
  have c {A : Ω.Sub ι} (a : v.field A) := v.const_le (v.const_val r a)
  wlog b : v.Subbundle₃ A generalizing A
  · refine le_of_forall_pos_le_add fun ε e => ?_
    obtain ⟨B, b, d⟩ := v.exists_subbundle_dist_lt₃ a e
    have f := v.mem_field_of_bdl b
    linarith [this f b, excess_triangle₄ S (ρ.emb (v.val y B)) (ρ.emb (v.val y A)), excess_triangle₄ S (ρ.emb A) (ρ.emb B), ρ.emb.exc_apply_apply a f,
      ρ.emb.exc_apply_apply (c f) (c a), (v.val y).exc_value_le₂ f a, dist_eq_excess_add_excess A B]
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sub_le_sub_iff_left, inf_comm, inf_comm S]
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨α, p, j⟩ := (thin_mass_pos.and (v.jets_Γ_val a (half_pos e))).exists
  set q := rk (ρ.emb (v.val y A) ⊓ S) + ε / 2 with hq
  have q₀ : 0 ≤ q := add_nonneg (rk_nonneg _) (half_pos e).le
  have stack (n : ℕ) : ∀ T ∈ v.frames, On T.sitesᶜ A → On T.sitesᶜ S → T.width ≤ n * α.mass → rk (ρ.emb (v.Γ T A) ⊓ S) ≤ T.unit * (n * α.mass * q) := by
    induction n with
    | zero =>
      intro T m o _ l
      refine (rk_mono inf_le_left).trans ?_
      rw [ρ.emb.rk_eq (v.const_le (v.const_Γ T A)), v.rk_Γ m ⟨a, o⟩, v.h0_of_nonpos _ (by simpa using l)]; simp
    | succ n h =>
      intro T m o o' l
      push_cast at l ⊢
      specialize h _ (v.sub_mem m (r.div α)) o o' (by simp; linarith)
      rw [v.Γ_sub m ⟨a, o⟩ (r.div α), Frame.sub_unit] at h
      linear_combination h + layer_le ρ r m (v.const_val r a) ((v.val y).on a o) o' (v.const_Γ T A) (v.Γ_le T A) α +
        mul_le_mul_of_nonneg_left (j T m o y) T.unit_pos.le - T.unit * α.mass * hq
  obtain ⟨R, k, o, o'⟩ := Site.exists_large ((eventually_on A).and (eventually_on S))
  obtain ⟨T, m, T', m', l, d, d', u, h⟩ := exists_frames ρ (max 1 ((v'.ht (ρ.emb A ⊓ S) + α.mass * q) / (ε / 2))) k
  rw [max_le_iff, div_le_iff₀ (half_pos e)] at l
  have w : 0 < T.width := by linarith
  have x : v'.dom T' (ρ.emb A) := ⟨ρ.field a, ρ.emb.toPPoint.on a (On.compl o d')⟩
  have z : v'.dom T' S := ⟨v'.const_le s, On.compl o' d'⟩
  have le : v'.Γ T' (ρ.emb A ⊓ S) ≤ ρ.emb (v.Γ T A) ⊓ S := by
    rw [v'.Γ_inf m' x z, ρ.Γ_eq m m' h ⟨a, On.compl o d⟩ (On.compl o d'), v'.Γ_const m' s z.2]; exact inf_le_inf_left _ inf_le_left
  have := (rk_mono le).trans (stack ⌈T.width / α.mass⌉₊ T m (On.compl o d) (On.compl o' d) ((div_le_iff₀ p).1 (Nat.le_ceil _)))
  rw [v'.rk_Γ m' ((v'.dom T').inf x z), u, mul_le_mul_iff_right₀ T.unit_pos, h.width, HaarGroup.Level.scale_refl, one_mul] at this
  grw [(Nat.ceil_lt_add_one (div_pos w p).le).le, add_mul, div_mul_cancel₀ _ p.ne'] at this
  refine le_of_mul_le_mul_left ?_ w
  linear_combination this + l.2 + v'.le_ht (v'.Subbundle₃.inf ((ρ.subbundle_emb_iff a).2 b) (v'.const_iff.1 s).1) T.width + T.width * hq

theorem le_tilted {l : List (ℝ × Ω.Sub ι)} (t : IsTilt v l) {T' : Frame Ω' G P'} (m : T ∈ v.frames) (m' : T' ∈ v'.frames) (u : T'.unit = T.unit)
    (h : (HaarGroup.Level.refl G).Maps (ρ.emb ·) T v.pt T' v'.pt) (o : ∀ p ∈ l, On T.sitesᶜ p.2 ∧ On T'.sitesᶜ p.2) (x : v'.dom T' X) (e : 0 < ε) :
    ∀ᶠ N in fineCellFamilyFilter v l ∅, v'.h0 X T.width ≤ v.h0m N ⊤ T.width + total l (fun R => exc X (ρ.emb R)) + ε := by
  have K (ψ : Profile G) : ρ.emb (T.K (ψ.about v.pt)) = T'.K (ψ.about v'.pt) := by simpa using h.K ψ
  have K₀ : ρ.emb (T.K 0) = T'.K 0 := by simpa using K 0
  have z := v.const_le (v.const_K_zero m)
  have f {M : Marking Ω G P ι} (k : v.IsMarking M) := v.const_le (const_marks m k)
  have := fineCellFamilyFilter_le (f := fun M => exc (v'.Γ T' X) (ρ.emb (T.marks M)) / T'.unit) (g := fun R => exc X (ρ.emb R)) marking_empty t ?_ e
  · filter_upwards [this, fineCellFamilyFilter_marking marking_empty t, fineCellFamilyFilter_on (v := v) (M := ∅) nofun fun p i => ⟨(t p i).2, (o p i).1⟩] with N b n oN
    rw [show T.marks (∅ : Marking Ω G P ι) = (T.K 0).pow ι by simp [Frame.marks], ρ.emb.map_pow z, K₀, excess_eq_zero₂.2 (v'.Γ_le T' X), zero_div, zero_add,
      div_le_iff₀' T'.unit_pos] at b
    have r := v.rk_Γ_marks n m oN (Class.top _)
    rw [v.Γ_const m (Class.top _) (Class.top _), top_inf_eq, inf_eq_right.2 marks_le] at r
    have := (rk_le_rk_add_excess ..).trans (add_le_add le_rfl b)
    rwa [ρ.emb.rk_eq (f n), r, v'.rk_Γ m' x, u, ← mul_add, mul_le_mul_iff_right₀ T.unit_pos, h.width, HaarGroup.Level.scale_refl, one_mul, ← add_assoc] at this
  rintro ⟨a, R⟩ i M k ε e
  obtain ⟨p, r⟩ : 0 < a ∧ v.field R := t _ i
  filter_upwards [fine_mass, fine_far ((thin_mass_pos.and ((v'.tendsto_jets_Γ m' x).eventually_le_const (div_pos e p))).mono
    fun _ h => .of_forall fun _ => (div_le_iff₀ h.1).1 h.2)] with c mass j
  rw [marks_union, ρ.emb.map_inf (f k) (f (c.marking r)), ← sub_div, div_le_iff₀' T'.unit_pos, sub_le_iff_le_add']
  refine (excess_inf_le₂ ..).trans (add_le_add le_rfl ?_)
  have w (y) (i : y ∈ c.pts) : v.field (T.mark (c.cell.about y) (v.val y R)) :=
    val_mark m ⟨r, (o _ ‹_ ∈ l›).1⟩ _ y ▸ v.const_le (v.const_val (c.rational y i) (field_mark m r _))
  rw [c.marks_eq, ρ.emb.map_inf (v.field.pow z) (v.field.finsetInf w), ρ.emb.map_pow z, K₀, ρ.emb.map_finsetInf w]
  calc _ ≤ ∑ _ ∈ c.pts, T'.unit * (exc X (ρ.emb R) + ε / a) * c.cell.mass := (excess_inf_le_sum₃ (v'.Γ_le T' X) ..).trans (Finset.sum_le_sum fun y n => ?_)
    _ = _ := by rw [c.sum_mul, mass]; field_simp
  rw [← val_mark m ⟨r, (o _ i).1⟩]
  refine (excess_val_le ρ (c.rational y n) (field_mark m r _) (v'.const_Γ T' X)).trans ?_
  rw [map_mark ρ m (v.field_K m _) r, K, K₀, mul_assoc, ← div_le_iff₀' T'.unit_pos]
  exact (T'.jets_triangle (Y := ρ.emb R) x.2 (ρ.emb.toPPoint.on r (o _ i).2) ..).trans (by rw [mass_about]; linarith [j y n])

theorem tilt_le [Fintype κ] {R : κ → Ω.Sub ι} {a : κ → ℝ} {w b : ℝ} (r : ∀ k, v.field (R k)) (p : 0 ≤ a)
    (H : ∀ X, v.Subbundle₃ X → w * rk X - v.ht X - ∑ k, a k * exc X (R k) ≤ b) (x : v'.Subbundle₃ X) : w * rk X - v'.ht X - ∑ k, a k * exc X (ρ.emb (R k)) ≤ b := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨U, c, oX, oR⟩ := Site.exists_large ((eventually_on X).and (eventually_all.2 fun k : Option κ => eventually_on (k.elim ⊥ R)))
  obtain ⟨T, m, T', m', wide, d, d', u, h⟩ := exists_frames ρ w c
  obtain ⟨δ, q, near⟩ := tilts_are_marks ι v (half_pos e)
  obtain ⟨l, mem, small, sum⟩ := exists_parts .univ (Option.elim · ⊥ R) (a := (Option.elim · (T.width - w) a)) (Option.rec (sub_nonneg.2 wide) p) q
  have t : IsTilt v l := fun p i => (mem p i).imp_right fun ⟨k, e⟩ => e ▸ k.rec v.field.bot r
  have := fineCellFamilyFilter_neBot t ∅
  obtain ⟨N, up, low⟩ := ((near l t small {T.width} isCompact_singleton).and (le_tilted ρ t m m' u h
    (fun p i => (mem p i).2.elim fun k e => e ▸ ⟨On.compl (oR k) d, On.compl (oR k) d'⟩) ⟨v'.mem_field_of_bdl x, On.compl oX d'⟩ (half_pos e))).exists
  have : (tilted marking_empty t).H T.width ≤ b := Super.H_le _ fun Y y => by simp [tilted_d, sum]; linarith [H Y y]
  simp [sum] at low
  linarith [(abs_le.1 (up _ rfl)).2, v'.le_ht x T.width]

end Maass.Slopes
