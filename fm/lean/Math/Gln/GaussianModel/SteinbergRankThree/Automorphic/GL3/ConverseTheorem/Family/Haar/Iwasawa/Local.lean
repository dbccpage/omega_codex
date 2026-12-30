import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Iwasawa.Global

noncomputable section
namespace AutomorphicGLn.Family.IwasawaMeasure
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Function
open scoped ENNReal NNReal Pointwise

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {T : Set (Option (Place k))} {g : G k n}

theorem mem_atPlaces : g ∈ atPlaces n T ↔ ∀ i j, idem T * (g.1 - 1) i j = (g.1 - 1) i j := by
  refine mem_At_iff_part.trans ?_
  rw [Units.ext_iff, coe_part, ← eq_sub_iff_add_eq', ← Matrix.ext_iff]
  rfl

theorem isOver_atPlaces (T : Set (Option (Place k))) : IsOver (fixedBy (idem T)) (atPlaces n T) := by
  refine ⟨.of _ (isClosed_At T), fun u hu => mem_atPlaces.trans (forall₂_congr fun i j => ?_)⟩
  obtain l | l := lt_or_ge i j
  · simp only [l, Matrix.sub_apply, Matrix.one_apply_ne l.ne, sub_zero, forall_const]
    rfl
  · simp [l.not_gt, hu i j l]

def toCorner : G k n →* G k (n + 1) := .mk' (fun g => block rfl g 0 (1 : G k 1)) fun a b => by simp [block_mul]

theorem toCorner_eq (g : G k n) : toCorner g = block rfl g 0 (1 : G k 1) := rfl

theorem toCorner_injective : Injective (toCorner : G k n → _) := fun _ _ h => ((block_inj ..).1 h).1

theorem continuous_toCorner : Continuous (toCorner : G k n → _) :=
  continuous_block rfl continuous_id continuous_const continuous_const

@[simp] theorem toCorner_castSucc (i j : Fin n) : toCorner g i.castSucc j.castSucc = g i j :=
  block_apply rfl g 0 1 (.inl i) (.inl j)
@[simp] theorem toCorner_column (i : Fin n) : toCorner g i.castSucc (.last n) = 0 := block_apply rfl g 0 1 (.inl i) (.inr 0)
@[simp] theorem toCorner_row (j : Fin n) : toCorner g (.last n) j.castSucc = 0 := block_apply rfl g 0 1 (.inr 0) (.inl j)
@[simp] theorem toCorner_last : toCorner g (.last n) (.last n) = 1 := block_apply rfl g 0 1 (.inr 0) (.inr 0)

theorem toCorner_torus (t : Fin n → (Adele k)ˣ) : toCorner (torus t) = torus (Fin.snoc t 1) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [torus_apply, (Fin.castSucc_lt_last _).ne']

theorem image_toCorner {H : Set (G k n)} {H' : Set (G k (n + 1))} (h : ∀ g, toCorner g ∈ H' ↔ g ∈ H) :
    toCorner '' H = corner k (n + 1) ∩ H' := by
  refine Set.ext fun a => ⟨?_, fun ha => ?_⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun i j => ?_, (h g).2 hg⟩
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [(Fin.castSucc_lt_last _).ne', (Fin.is_lt _).ne]
  obtain ⟨g, x, g', e⟩ := exists_block (a := a) (rfl : n + 1 = n + 1) fun i j =>
    (ha.1 _ _ (.inr (by simp))).trans (Matrix.one_apply_ne (by simp))
  have : toCorner g = a := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    cases i using Fin.lastCases with
    | last => rw [ha.1 _ _ (.inl rfl)]; cases j using Fin.lastCases <;> simp [(Fin.castSucc_lt_last _).ne']
    | cast i => cases j using Fin.lastCases with
      | last => rw [ha.1 _ _ (.inr rfl)]; simp
      | cast j => rw [toCorner_castSucc, e]; exact (block_apply rfl g x g' (.inl i) (.inl j)).symm
  exact ⟨g, (h g).1 (this ▸ ha.2), this⟩

theorem toCorner_mem_atPlaces (g : G k n) : toCorner g ∈ atPlaces (n + 1) T ↔ g ∈ atPlaces n T := by
  change _ ∈ SubgroupAtPlaces k _ T ↔ _ ∈ SubgroupAtPlaces k _ T
  simp [mem_At_iff_part, toCorner_eq, part_block, block_inj]

theorem toCorner_mem_unipotent (g : G k n) : toCorner g ∈ unipotent k (n + 1) ↔ g ∈ unipotent k n :=
  (block_mem_Uni ..).trans (and_iff_left ⟨rfl, one_mem _⟩)

theorem isQuot_corner {H : Set (G k n)} {H' : Set (G k (n + 1))} (e : ∀ g, toCorner g ∈ H' ↔ g ∈ H) (closed : IsClosed H') {μ}
    (h : IsQuot (unipotent k n ∩ H) H μ) :
    IsQuot (unipotent k (n + 1) ∩ (corner k (n + 1) ∩ H')) (corner k (n + 1) ∩ H') (μ.map toCorner) := by
  refine h.map toCorner continuous_toCorner (isClosed_Uni.inter (isClosed_Corner.inter closed)) (isClosed_Corner.inter closed)
    ?_ (image_toCorner e ▸ toCorner_injective.injOn.bijOn_image)
  rw [Set.inter_left_comm]
  exact image_toCorner fun g => and_congr (toCorner_mem_unipotent g) (e g)

theorem isQuot_of_over {A : NonUnitalSubring (Adele k)} (closed : IsClosed (A : Set (Adele k))) (H : ∀ n, Set (G k n))
    (ov : ∀ n, IsOver A (H n)) (e : ∀ n g, toCorner g ∈ H (n + 1) ↔ g ∈ H n) (n) :
    IsQuot (unipotent k n ∩ (corner k n ∩ H n)) (corner k n ∩ H n) (kirillov (H n)) := by
  have sub := (IsClosedSub.of _ isClosed_Corner).inter (ov n).sub
  refine Unimodular.isQuot ?_ sub Set.inter_subset_right
  cases n with
  | zero =>
    exact ((IsClosedSub.of _ isClosed_Uni).inter sub).unimodular_of_comm fun _ _ _ _ => Units.ext (Matrix.ext fun i => i.elim0)
  | succ n =>
    exact (isQuot_corner (e n) (ov _).sub.closed (((ov n).unimodular closed).isQuot (ov n).sub Set.inter_subset_right)).small

variable [IsImaginaryQuadratic k]

theorem toCorner_mem_real (g : G k n) :
    toCorner g ∈ ↑(real k (n + 1)) ∩ atPlaces (n + 1) T ↔ g ∈ ↑(real k n) ∩ atPlaces n T :=
  and_congr ((block_mem_real ..).trans (by simp)) (toCorner_mem_atPlaces g)

variable {p : ℕ} (hp : p.Prime) {ϖ : (Adele k)ˣ} (hϖ : ϖ.1 = 1 + idem {v | under v = p} * ((p : Adele k) - 1))
include hp hϖ

theorem exists_coordinates_local : ∃ m, IsAddHaar ((realAdeles k).toNonUnitalSubring ⊓ fixedBy (idem {v | under v = p})) m ∧
    IsCoordinates (real k n ∩ atPlaces n {v | under v = p}) m (.count : Measure (Fin n → ℤ)) (fun l i => ϖ ^ l i)
      fun l i => (p : ℝ)⁻¹ ^ l i := by
  classical
  set S := {v : Option (Place k) | under v = p} with hS
  have mem : idem S ∈ realAdeles k := idem_mem_realAdeles {p}
  have sq : idem S * idem S = idem S := adele_ext (by simp +contextual) fun v => by simp +contextual
  have p₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have snd (v : Place k) : ϖ.1.2 v = if below v = p then (p : Adele k).2 v else 1 := by
    by_cases e : below v = p <;> simp [hϖ, hS, under, e]
  have val (v : Place k) : Valued.v (ϖ.1.2 v) = Valued.v ((p : Adele k).2 v) := by
    rw [snd]
    split_ifs with e
    · rfl
    · rw [map_one, val_natCast_eq_one_iff.2 fun h => e ((Nat.prime_dvd_prime_iff_eq (Converse.prime_below v) hp).1 h)]
  have re : ϖ.1 ∈ realAdeles k := hϖ ▸ add_mem (one_mem _) (mul_mem mem (sub_mem (natCast_mem _ _) (one_mem _)))
  have fix : (1 - idem S) * ϖ.1 = 1 - idem S := by rw [hϖ]; linear_combination (1 - (p : Adele k)) * sq
  have norm : √(ideleNorm ϖ.1) = (p : ℝ)⁻¹ := by
    have : ideleOrd ϖ = ideleOrd (realUnit k 0 ⟨p, by exact_mod_cast hp.pos⟩) :=
      Finsupp.ext fun v => ord_eq_iff.2 (by simp [val, coe_unit])
    have : ideleNorm ϖ.1 = ideleNorm (realUnit k 0 ⟨p, by exact_mod_cast hp.pos⟩).1 := by
      rw [ideleNorm, ideleNorm, finNorm_eq_prod, finNorm_eq_prod, this]
      congr 3
      simp [hϖ, hS, under, hp.ne_zero.symm, coe_unit]
    rw [this, ideleNorm_realUnit]
    simp
  obtain ⟨m, hm, sc⟩ := isAddHaar_real.exists_factor sq mem
  have pow (l : ℤ) : (ϖ ^ l).1 ∈ realAdeles k ∧ (1 - idem S) * (ϖ ^ l).1 = 1 - idem S := by
    induction l with
    | zero => simp
    | succ l ih => rw [zpow_add_one]; exact ⟨mul_mem ih.1 re, by rw [Units.val_mul, ← mul_assoc, ih.2, fix]⟩
    | pred l ih =>
      rw [zpow_sub_one]
      exact ⟨mul_mem ih.1 (inv_mem_realAdeles re), by rw [Units.val_mul, ← mul_assoc, ih.2, Units.mul_inv_eq_iff_eq_mul, fix]⟩
  have tor (l : Fin n → ℤ) : torus (fun i => ϖ ^ l i) ∈ ↑(real k n) ∩ atPlaces n S := by
    refine ⟨torus_mem_real.2 fun i => (pow _).1, mem_atPlaces.2 fun i j => ?_⟩
    rw [Matrix.sub_apply, torus_apply, Matrix.one_apply]
    split_ifs
    · linear_combination -(pow (l i)).2
    · simp
  refine ⟨m, hm, .of_discrete, .of_discrete, tor, fun l i => (sc _ _ fix (norm ▸ scales_real re)).zpow _,
    fun a => ⟨_, measurePreserving_add_left _ a, fun l => ⟨funext fun i => zpow_add .., funext fun i => zpow_add₀ (inv_pos.2 p₀).ne' ..⟩⟩,
    NeZero.ne _, fun C hC => ?_, fun g hg => ?_⟩
  · obtain ⟨D, R, hD, h⟩ := exists_bounds hC
    obtain ⟨v, hv⟩ := exists_below k hp
    have ne : ideleOrd ϖ ≠ 0 := fun z => (val_natCast_lt_one_iff.2 hv.dvd).ne (by rw [← val, val_eq_ideleOrd, z]; simp)
    have fin := Set.Finite.pi fun _ : Fin n => hD.preimage (smul_left_injective ℤ ne).injOn
    refine (lintegral_mono_set (t := ↑fin.toFinset) fun l hl => fin.mem_toFinset.2 fun i _ => ?_).trans_lt ?_
    · simpa [ord_zpow] using (h _ hl i).1
    rw [lintegral_finset, ENNReal.sum_lt_top]
    simp
  obtain ⟨u, hu, x, d, κ, hκ, e⟩ := iwasawa_real hg.1
  obtain ⟨v, hv⟩ := exists_below k hp
  choose l hl using fun i => exists_real_ord (v := v) (realUnit_mem_realAdeles (k := k) (x i) (d i))
    ((adele_isUnit_iff.1 (Units.isUnit _)).2.1 v)
  have loc {a : G k n} (h : a ∈ real k n) : part S a ∈ ↑(real k n) ∩ atPlaces n S :=
    ⟨part_mem_real (fun v hv w e => e.trans hv) h, part_mem_At S a⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (fun i => ϖ ^ l i)⁻¹ * fun i => realUnit k (x i) (d i) := ⟨_, rfl⟩
  refine ⟨part S u, ⟨part_mem_Uni S hu.2, loc hu.1⟩, l, part S (torus t * κ), ⟨?_, loc (mul_mem ?_ hκ.1)⟩, ?_⟩
  · rw [map_mul]
    refine (Kmax k n).mul_mem ⟨?_, fun w => ?_⟩ (part_mem_maximalCompact S hκ.2)
    · rw [agree_none_iff.1 (agree_part_one (S := S) (w := none) hp.ne_zero.symm (torus t))]
      simp
    by_cases hw : below w = p
    swap
    · exact (hasOrder_one w).of_agree (agree_part_one (S := S) (w := some w) hw _)
    have z (i) : ideleOrd (t i) w = 0 := by
      have := hl i w (hw.trans hv.symm)
      rw [hv, ← val, val_eq_ideleOrd, val_eq_ideleOrd, ← WithZero.exp_zsmul, WithZero.exp_inj] at this
      simp only [ht, Pi.mul_apply, Pi.inv_apply, ideleOrd_mul, ord_inv, ord_zpow, Finsupp.add_apply, Finsupp.neg_apply,
        Finsupp.smul_apply, smul_eq_mul] at this ⊢
      linarith
    refine HasOrder.of_agree (hasOrder_zero_iff.2 ⟨fun i j => ?_, fun i j => ?_⟩) (agree_part (S := S) (w := some w) hw _)
    on_goal 2 => rw [← map_inv]
    all_goals
      rw [torus_apply, Divides]
      split_ifs
      · rw [val_eq_ideleOrd]; simp [ord_inv, z]
      · simp
  · rw [ht, map_mul, map_inv]
    exact mul_mem ((real k n).inv_mem (tor l).1) (torus_realUnit_mem_real x d)
  · rw [← mem_At_iff_part.1 (tor l).2, ← map_mul, ← map_mul, ← mem_At_iff_part.1 hg.2, e, ht, map_mul torus, map_inv]
    simp only [mul_assoc, mul_inv_cancel_left]

theorem unimodular_local : Unimodular (real k n ∩ atPlaces n {v | under v = p} : Set (G k n)) := by
  obtain ⟨m, -, h⟩ := exists_coordinates_local (n := n) hp hϖ
  refine (isOver_real.inter (isOver_atPlaces _)).unimodular_self (fun g hg => ⟨transp_mem_real hg.1, transp_mem_At hg.2⟩)
    (fun a ha g hg => ⟨(real k n).mul_mem (mul_mem ha hg.1) (inv_mem ha), fun v hv => ?_⟩) fun g hg => ?_
  · simpa using ((Agree.rfl (g := a)).mul (hg.2 v hv)).mul (Agree.rfl (g := a⁻¹))
  · obtain ⟨u, hu, l, e⟩ := h.dec g hg
    exact ⟨u, hu, _, e⟩

end AutomorphicGLn.Family.IwasawaMeasure
