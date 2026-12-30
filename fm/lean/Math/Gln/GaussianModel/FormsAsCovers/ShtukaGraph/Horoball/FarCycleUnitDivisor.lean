import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.StandardShortVectors

namespace FormsAsCovers.Graph.Horoball
open Grand Grand.𝔸 Grand.Chain Set Filter Topology Tube Blocks
open Matrix hiding vec diag
noncomputable section
variable {n k : ℕ} {B : Blocks n k} {i : Fin k} {c : Chain n} {r s s' δ : ℝ} {u : Fin n → ℝ} {g : GL (Fin n) ℝ} {w : B.field} {φ ψ : Test (Fin n) ℝ}

theorem level_join (l : φ.level ∣ 1) : ((join g 1)⁻¹ • φ).level ∣ 1 := (Test.level_act_dvd (by simp [join_eq]) φ).trans l

def slide (ψ : Test (Fin n) ℝ) (u : Fin n → ℝ) : Test (Fin n) ℝ := ψ - Test.translate (-vec (WithLp.toLp 2 u) 0) ψ

theorem slide_apply (x) : slide ψ u x = ψ x - ψ (x + vec (WithLp.toLp 2 u) 0) := by simp [slide]

theorem level_slide (l : ψ.level ∣ 1) : (slide ψ u).level ∣ 1 := Test.level_sub_dvd l (Test.level_translate_dvd l (by simp))

theorem join_slide : (join g 1)⁻¹ • slide ψ (g.1 *ᵥ u) = slide ((join g 1)⁻¹ • ψ) u := by
  ext x
  refine (slide_apply _).trans (.trans ?_ (slide_apply _).symm)
  change _ = _ - ψ ((join g 1).1 *ᵥ _)
  rw [mulVec_add, join_apply (x := vec _ 0)]; rfl

theorem G_move (z : φ 0 = 0) (z' : ∫ x, φ x = 0) : (move c g).G ((join g 1)⁻¹ • φ) = c.G φ := by simp [smul_G, act_zero, integral_act, z, z', -Test.act_apply]

theorem integral_slide : ∫ x, slide ψ u x = 0 := by
  rw [← Test.mirror_apply_zero, slide, map_sub, Test.sub_apply, mirror_translate_of_psi (by simp), sub_self]

variable (B i) in
structure Avoids (φ : Test (Fin n) ℝ) : Prop where
  zero : ∀ x, B.Off i (re x) → φ x = 0
  zero' : ∀ x, B.Off i (re x) → Test.mirror φ x = 0

theorem avoids_slide (h : ∀ x, ψ x ≠ 0 → ‖re x - B.gen i‖ < 2⁻¹) : Avoids B i (slide ψ ((2⁻¹ : ℝ) • B.gen i)) := by
  obtain ⟨a, z⟩ := Function.ne_iff.1 (B.gen_ne_zero i)
  obtain ⟨v, e⟩ := B.exists_int_gen i
  have one := not_lt.1 (mt (int_eq_zero_of_lt ⟨v a, congrFun e a⟩) z)
  have h (x) (z : ψ x ≠ 0) : |re x a - B.gen i a| < 2⁻¹ := (norm_le_pi_norm _ a).trans_lt (h x z)
  refine ⟨fun x o => ?_, fun x o => ?_⟩
  · have o := o a (not_not.1 (mt (B.on_gen i a) z))
    have q : re (x + vec (WithLp.toLp 2 ((2⁻¹ : ℝ) • B.gen i)) 0) a = re x a + 2⁻¹ * B.gen i a := rfl
    rw [slide_apply, not_not.1 (mt (h _) _), not_not.1 (mt (h _) _), sub_zero] <;> grind
  rw [slide, map_sub, Test.sub_apply, mirror_translate_of_psi, sub_self]
  convert psi.map_zero_eq_one
  refine Prod.ext (re_dot.trans (Finset.sum_eq_zero fun b _ => ?_)) (by simp [𝔸.dotProduct_eq])
  by_cases q : B.blk b = i
  · simp [o b q]
  · simp [re_apply, B.on_gen i b q]

theorem Avoids.G_eq (A : Avoids B i φ) (l : φ.level ∣ 1) (D : Deep B i c s s') (I : HoroballChainCondition c) (I' : HoroballChainCondition c.mirror) (m : ‖w‖ ∈ Icc 2⁻¹ 2) (t : Stays (move c (B.spin i w))) :
    c.G φ = duration (move c (B.spin i w)) * ∑' v, φ ((join (B.spin i w) 1).1 *ᵥ diag v) := by
  have z : w ≠ 0 := norm_pos_iff.1 (by linarith [m.1])
  have comm : Commute (B.spin i w).1 (B.mat ℝ) := val_spin z ▸ B.commute_twist i w
  have o := A.zero 0 fun _ _ => rfl
  have o' : ∫ x, φ x = 0 := by simpa using A.zero' 0 fun _ _ => rfl
  have diag (v : Fin n → ℤ) : re (diag v) = int v := by ext; simp [re_apply]
  rw [← G_move (g := B.spin i w) o o', t.G_eq (level_join l), act_zero, integral_act, o, o', add_assoc, mul_zero, mul_zero, mul_zero, zero_add, zero_add]
  refine add_eq_left.2 (.trans (congrArg₂ _ ((tsum_congr fun v => ?_).trans tsum_zero) ((tsum_congr fun v => ?_).trans tsum_zero)) (add_zero 0))
  all_goals refine mul_eq_zero.2 ((em' (B.Off i v)).imp ?_ fun f => ?_)
  · exact I.move.age_eq_zero t ((moved D.sharp).modular D.toModular comm) (D.corner m t).1
  · exact A.zero ((join _ 1).1 *ᵥ _) (by rw [join_apply, diag, val_spin z, f.int.twist]; exact f.int)
  · exact I'.move_mirror.age_eq_zero (B := B.dual) t.mirror ((moved_mirror D.right.sharp).modular D.right.toModular (commute_dual comm)) (D.corner m t).2
  rw [mirror_act_apply, A.zero', mul_zero]
  change B.Off i (re ((dualGL _).1 *ᵥ _))
  rw [join_dual, join_apply, diag, dual_spin z, val_spin (by simpa), Off.twist (B := B.dual) f.int]; exact f.int

variable (B i) in
theorem eventually_unit (p : 0 < δ) : ∀ᶠ η in 𝓝 0, ∀ {c s s'} {ψ : Test (Fin n) ℝ}, Deep B i c s s' → ψ.level ∣ 1 → (∀ x, ψ x ≠ 0 → ‖re x - B.gen i‖ < η) →
    (Overlaps c → HoroballChainCondition c ∧ HoroballChainCondition c.mirror ∧ ∀ w ≠ 0, Stays (move c (B.spin i w)) → ‖w‖ ∈ Icc (3 / 4) 2) →
    (c.G (slide ψ ((2⁻¹ : ℝ) • B.gen i)) = 0 ∧ ∀ g r, At c g r → ∀ u ∈ ball c r, η ≤ ‖u - B.gen i‖) ∨
    ∃ w, ‖w - 1‖ < δ ∧ ‖w‖ ∈ Icc 2⁻¹ 2 ∧ Stays (move c (B.spin i w)) ∧ ∃ y ∈ lattice (Fin n) 1,
      c.G (slide ψ ((2⁻¹ : ℝ) • B.gen i)) = duration (move c (B.spin i w)) * ψ (vec (WithLp.toLp 2 (B.pt i w)) y) := by
  obtain ⟨C, pos, le⟩ := B.exists_norm_le i
  filter_upwards [gt_mem_nhds (inv_pos.2 two_pos), ((continuous_const_mul C).tendsto' 0 0 (mul_zero C)).eventually (gt_mem_nhds (lt_min p (show 0 < (20 : ℝ)⁻¹ by simp)))]
    with η half small c s s' ψ D l supp H
  rw [lt_min_iff] at small
  have A := avoids_slide fun x z => (supp x z).trans half
  by_cases O : Overlaps c
  swap
  · exact .inl ⟨D.G_eq_zero O A.zero A.zero', fun g r a => (O (overlaps_of_stays a.stays)).elim⟩
  obtain ⟨I, I', size⟩ := H O
  obtain ⟨w, z, t⟩ := D.exists_stays O
  obtain ⟨lo, hi⟩ := size w z t
  obtain ⟨r, a⟩ := stays_move.1 t
  have sub {x} (z' : x ≠ 0) (m : B.pt i x ∈ ball c r) : lat (B.spin i x).1 ≤ lat (B.spin i w).1 :=
    val_spin z' ▸ a.eq ▸ D.lat_le a.atomic (D.long.lt z hi (a.pt_mem z)).le m
  have tiny {x} (m : B.pt i x ∈ ball c r) (l : ‖x‖ < 3 / 4) : x = 0 := by_contra fun z' => by
    have := det_le_of_lat (sub z' m)
    rw [det_spin z, det_spin z'] at this
    linarith [le_of_pow_le_pow_left₀ (B.degree_ne_zero i) (norm_nonneg _) this]
  have near {u} (x : ℝ) (m : u ∈ ball c r) (l : ‖u - x • B.gen i‖ < η) : ∃ w, B.pt i w = u ∧ ‖w - B.ofReal x‖ < C * η := by
    obtain ⟨y, rfl⟩ := (B.on_gen i).exists_rot (B.gen_ne_zero i) (v := u) fun b e => int_eq_zero_of_lt (exists_int_of_mem (val_spin z ▸ a.eq.le m) b e)
      (by simpa [B.on_gen i b e] using (norm_le_pi_norm _ b).trans_lt (l.trans (half.trans two_inv_lt_one)))
    exact ⟨y, rfl, (le _).trans_lt (mul_lt_mul_of_pos_left (by simpa [Blocks.pt, sub_mulVec, B.rot_mulVec (B.ofReal x)] using l) pos)⟩
  have mem {g} (a : At c g r) (v) : re ((join g 1).1 *ᵥ diag v) = g.1 *ᵥ int v ∧ g.1 *ᵥ int v ∈ ball c r :=
    ⟨by rw [join_apply]; exact congrArg (g.1 *ᵥ ·) (by ext; simp [re_apply]), a.eq.ge (mem_lat.2 ⟨v, rfl⟩)⟩
  have G {w} (a : At c (B.spin i w) r) (m : ‖w‖ ∈ Icc 2⁻¹ 2) :
      c.G (slide ψ ((2⁻¹ : ℝ) • B.gen i)) = duration (move c (B.spin i w)) * ∑' v, ψ ((join (B.spin i w) 1).1 *ᵥ diag v) := by
    refine (A.G_eq (level_slide l) D I I' m a.stays).trans (congrArg _ (tsum_congr fun v => (slide_apply _).trans (sub_eq_self.2 (by_contra fun z => ?_))))
    obtain ⟨x, e, k⟩ := near 2⁻¹ (mem a v).2 (lt_of_eq_of_lt (congrArg _ (by rw [map_add, (mem a v).1]; change _ = _ + (2⁻¹ : ℝ) • B.gen i - _; module)) (supp _ z))
    have k := abs_lt.1 ((abs_norm_sub_norm_le ..).trans_lt k)
    rw [norm_ofReal, abs_of_pos (by simp)] at k
    linarith [norm_eq_zero.2 (tiny (e ▸ (mem a v).2) (by linarith))]
  by_cases! h : ∀ u ∈ ball c r, η ≤ ‖u - B.gen i‖
  · refine .inl ⟨?_, fun g r' b => by rwa [b.eq, I.lat_eq b a, ← a.eq]⟩
    rw [G a ⟨by linarith, hi⟩, tsum_congr fun v => not_not.1 (mt (supp _) ((mem a v).1 ▸ (h _ (mem a v).2).not_gt)), tsum_zero, mul_zero]
  obtain ⟨u, m, k⟩ := h
  obtain ⟨x, rfl, q⟩ := near 1 m (by simpa)
  rw [map_one] at q
  have k := abs_lt.1 ((abs_norm_sub_norm_le ..).trans_lt q)
  rw [norm_one] at k
  have z' : x ≠ 0 := norm_pos_iff.1 (by linarith)
  have b : At c (B.spin i x) r := ⟨a.sharp, a.atomic, a.eq.trans (lat_eq_of_det (sub z' m) (by
    rw [det_spin z, det_spin z']; obtain e | e := B.degree_cases i <;> rw [e] <;> nlinarith)).1.symm⟩
  have mid : ‖x‖ ∈ Icc 2⁻¹ 2 := by constructor <;> linarith
  obtain ⟨v, e⟩ := B.exists_int_gen i
  have val : (B.spin i x).1 *ᵥ int v = B.pt i x := by rw [val_spin z', e, (B.on_gen i).twist]
  refine .inr ⟨x, q.trans small.1, mid, b.stays, _, finite_diag_mem v, ?_⟩
  rw [G b mid, tsum_eq_single v fun y ne => by_contra fun z => ne ?_, ← val, ← (mem b v).1, join_apply]
  · rfl
  obtain ⟨x', e, q'⟩ := near 1 (mem b y).2 (by simpa [(mem b y).1] using supp _ z)
  rw [map_one, norm_sub_rev] at q'
  obtain rfl := sub_eq_zero.1 (tiny (x := x - x') (by rw [Blocks.pt, map_sub, sub_mulVec]; exact sub_mem m (e.symm.subst (motive := (· ∈ ball c r)) (mem b y).2))
    (by linarith [norm_sub_le_norm_sub_add_norm_sub x 1 x']))
  exact int_injective (mulVec_injective_of_isUnit (Units.isUnit _) (val.trans e).symm)

end
end FormsAsCovers.Graph.Horoball
