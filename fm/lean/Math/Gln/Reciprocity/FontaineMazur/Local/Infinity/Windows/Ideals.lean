import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.Multiples

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

open FontaineMazurTheory.Fine.Scale

theorem wide_sparse (n N R : ℕ) : Wide X (n * log 2) (spaced n N R) :=
  (wide_value (by positivity) le_rfl).add_right fun x => R * value N x

theorem noise_sparse_inner_lowInfoSubWhole_ideal_spaced_nonpos (a : ℝ) (n N R : ℕ) : ⟪negFirstVariableNoise G _ _, ideal W a (n * log 2) (spaced n N R)⟫ ≤ 0 := by
  have key (Q : Points) {y : Q.Point (Ball n × Ball N)} (eq : y ∔ Q.sum 0 (Q.whole _) = Q.sum (Q.whole _) (Q.whole _)) :
      ⟪Q.sum (Q.neg _) 0, y ∔ Q.neg _⟫ ≤ 0 := by
    have := inner_add_inner_le (Q.sum (Q.neg _) 0) y (Q.sum 0 (Q.whole _))
    rw [eq, Q.sum_whole, Q.inner_whole] at this
    rw [Q.inner_coneAdd_neg, sub_nonpos]
    simpa using this
  exact key G.points (((wide_value (by positivity) le_rfl).drop W a fun x => R * value N x).trans (by rw [legs_value]))

theorem abs_value_le_exp {n : ℕ} (x : Ball n) : |(value n x : ℝ)| ≤ exp n := by
  rw [value, Int.cast_natCast, Nat.abs_cast, ← Real.exp_one_pow]
  grw [x.val_le, ← Real.add_one_le_exp 1]
  norm_num

variable {I : Type} {S : Scale I} {n : I → ℕ}

theorem isLow_coneAdd_neg {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] {Z : ∀ i, G.points.Point (A i)} {u : I → ℝ}
    (h : Poles.IsLow S Z u) : Poles.IsLow S (fun i => Z i ∔ G.points.neg _) u := fun small => by
  obtain ⟨Z', near, height⟩ := h small
  exact ⟨fun i => Z' i ∔ G.points.neg _, near.of_dist_le fun i => (G.points.dist_coneAdd_neg ..).le,
    fun i => ((height i).coneAdd (htLE_point _)).mono (add_zero _).le⟩

variable (bounded : S.Bounded fun i => n i)
include bounded

theorem isLow_sparse {R : I → ℕ} (small : S.Small fun i => log (log (R i))) (w : ℕ) (a : I → ℝ) :
    Poles.IsLow S (fun i => ideal W (a i) (n i * log 2) (spaced (n i) (w * n i) (R i))) fun i => a i + n i * log 2 := by
  obtain ⟨e, small, nonneg, le⟩ := small.exists_nonneg
  refine isLow_coneAdd_neg (isLow_legs W (s := fun i => 1 + (n i + (log (R i) + (w * n i : ℕ)))) a (fun _ => wide_sparse ..)
    ((bounded.const_mul (log 2)).mono fun _ => (mul_comm ..).le) (fun _ => by positivity) (fun i x => ?_)
    ((small.add (((bounded.const_mul (w + 1)).add (S.small_const 3).bounded).small_log fun _ => by positivity)).mono fun i => ?_))
  · rw [spaced, Int.cast_add, Int.cast_mul, Int.cast_natCast, Real.exp_add]
    grw [abs_add_le, abs_mul, abs_value_le_exp, abs_value_le_exp, ← Real.add_one_le_exp 1, add_mul, one_mul, Nat.abs_cast]
    refine add_le_add (Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity)))
      (le_trans ?_ (Real.exp_le_exp.2 (le_add_of_nonneg_left (Nat.cast_nonneg _))))
    grw [Real.exp_add, ← Real.le_exp_log]
  · rw [add_sub_cancel_left, Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by positivity), Nat.cast_mul]
    linear_combination Real.le_exp_of_log_le (le i) + ((w + 1) * n i + 2 : ℝ) * Real.one_le_exp (nonneg i)

theorem mul_mem_group_ideal {N p : I → ℕ} {d : I → Λ} {a l l' : I → ℝ} (large : S.Bounded fun i => N i) (twice : ∀ i, n i + n i ≤ N i)
    (nonneg : ∀ i, 0 ≤ l i) (nonneg' : ∀ i, 0 ≤ l' i) (le : ∀ i, l i + l' i ≤ n i * log 2)
    (above : Poles.IsOver P S p d (fun i => a i + l i) l')
    (good : S.Small fun i => (G.pairingAt (d i)).pair (ideal W (a i) (l i) (value (N i))) (ideal W (a i + l i) (l' i) (value (N i))) -
      ⟪ideal W (a i) (l i) (value (N i)), ideal W (a i + l i) (l' i) (value (N i))⟫) (E : Elements S fun i => G.pairingAt (d i)) {x}
    (mem : x ∈ E.group fun i => ideal W (a i) (l i) (value (n i))) :
    E.inducedElementHom (fun i (k : Ball (n i)) => ((p i * k.val : ℕ) : Ball (N i))) x ∈ E.group fun i => ideal W (a i) (l i + l' i) (value (N i)) := by
  have : ∀ i, NeZero (p i) := fun i => ⟨(above.prime i).ne_zero⟩
  have le₁ (i) : l i ≤ n i * log 2 := by linarith [le i, nonneg' i]
  have le₂ (i) : l' i ≤ n i * log 2 := by linarith [le i, nonneg i]
  have more (i) : n i * log 2 ≤ N i * log 2 := by gcongr; exact (Nat.le_add_left ..).trans (twice i)
  have := moderate_of_digits bounded
  have := moderate_of_digits large
  have := moderate_of_isOver above ((bounded.const_mul (log 2)).mono fun i => (le₂ i).trans_eq (mul_comm ..))
  have hom (n : I → ℕ) : S.IsAlmostHom fun i => value (n i) := isAlmostHom_remainder S _
  have w₀ (i) : Wide X (l i) (value (n i)) := wide_value (nonneg i) (le₁ i)
  have w₁ (i) : Wide X (l i) (value (N i)) := wide_value (nonneg i) ((le₁ i).trans (more i))
  have w₂ (i) : Wide X (l' i) (value (N i)) := wide_value (nonneg' i) ((le₂ i).trans (more i))
  have w (i) : Wide X (l i + l' i) (value (N i)) := wide_value (add_nonneg (nonneg i) (nonneg' i)) ((le i).trans (more i))
  have := isCrudeSubgroup_ideal W w₀ (hom n) a
  have := isCrudeSubgroup_ideal W w₁ (hom N) a
  have := isCrudeSubgroup_ideal W w₂ (hom N) fun i => a i + l i
  have := isCrudeSubgroup_ideal W w (hom N) a
  have close : S.Close (fun i (k : Ball (n i)) => value (N i) (p i * k.val : ℕ)) fun i k => p i * value (n i) k := by
    refine close_remainder (p := fun i => 2 ^ N i) (k := fun i (k : Ball (n i)) => p i * k.val) above.near fun i k => ?_
    grw [k.val_le, ← Nat.pow_le_pow_right two_pos (twice i)]
    push_cast
    linear_combination (2 : ℝ) ^ n i * le_of_isOver (p := p i) (le₂ i)
  have times : S.IsAlmostHom fun i (k : Ball (n i)) => ((p i * k.val : ℕ) : Ball (N i)) :=
    ((isAlmostHom_of_add (θ := fun i (z : ℤ) => (p i * z : Ball (N i))) (by simp [mul_add])).comp (hom n)).congr
      (close_of_eq fun _ _ => by simp only [value, Int.cast_natCast, Nat.cast_mul])
  have meet := isMeet_ideal W (S := S) w (fun _ => carries_value _) nonneg nonneg' a
  rw [E.eq_of_le_of_dim_le (le_inf (E.group_mono meet.left) (E.group_mono meet.right))]
  · refine ⟨(arrow_ideal_of_close W w₀ w₁ (hom N) (fun _ => le_rfl) (fun _ => le_rfl) (fun i => NeZero.ne _) close).inducedElementHom_mem_group times mem, ?_⟩
    refine (group_ideal_eq_ker W E large (fun i => ⟨nonneg' i, (le₂ i).trans (more i)⟩) above).ge ?_
    rw [AddMonoidHom.mem_ker, E.inducedElementHom_comp ((isAlmostHom_residue S p).comp (hom N)) times,
      E.almostHomMap_eq_zero_of_fewValues (((isAlmostHom_residue S p).close close).fewValues_of_close (fewValues_of_eq_zero (by simp))), AddMonoidHom.zero_apply]
  rw [(isSharp_ideal W w₁ (fun _ => carries_value _) a).dim_inf E, E.dim_group, ← E.value_neg]
  refine E.value_le (good.mono fun i => ?_)
  have norm := (w i).norm_sq W (a i)
  rw [legs_add W (w i) (nonneg i) (nonneg' i), norm_coneAdd_sq] at norm
  linarith [(w₁ i).inner_ideal W (w₂ i) (a i) (a i + l i), (w i).mass_ideal W (a i), (w₁ i).norm_sq W (a i), (w₂ i).norm_sq W (a i + l i)]

omit bounded

def ideals : Poles.Ideals G P where
  ideal n a l := Legs.ideal W a l (value n)
  width := 17
  sparse n R a := Legs.ideal W a (n * log 2) (spaced n (17 * n) R)
  ideal_box {I S n} a l bounded mem := by
    have wide (i) : Wide X (l i) (value (n i)) := wide_value (mem i).1 (mem i).2
    exact ⟨isSharp_ideal W wide (fun _ => carries_value _) a, small_of_nonpos fun i => by rw [(wide i).mass_ideal W]; simp,
      isLow_coneAdd_neg (isLow_legs W a wide ((bounded.const_mul (log 2)).mono fun i => (mem i).2.trans_eq (mul_comm ..))
        (fun i => (n i).cast_nonneg) (fun _ => abs_value_le_exp)
        (((bounded.add S.small_one.bounded).small_log fun _ => by positivity).mono fun _ => (add_sub_cancel_left ..).le))⟩
  ideal_dvd bounded mem above E x hx := by
    simpa only [value, Int.cast_natCast, AddMonoidHom.mem_ker] using (group_ideal_eq_ker W E bounded mem above).le hx
  ideal_mul {_ _ n} _ _ _ _ _ bounded nonneg nonneg' le above good E _ := mul_mem_group_ideal W bounded (N := fun i => 3 * n i)
    ((bounded.const_mul 3).mono (by simp)) (fun _ => by omega) nonneg nonneg' le above good E
  sparse_box _ a _ := ⟨isSharp_ideal W (fun _ => wide_sparse ..) (fun _ => carries_spaced ..) a,
    small_of_nonpos fun _ => noise_sparse_inner_lowInfoSubWhole_ideal_spaced_nonpos W ..⟩
  sparse_low a bounded small := isLow_sparse W bounded small 17 a
  sparse_dvd {I S n p} _ R d a bounded above E x hx := by
    have := moderate_of_digits bounded
    have := moderate_of_digits (n := fun i => 17 * n i) ((bounded.const_mul 17).mono (by simp))
    simpa only [spaced, value, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, AddMonoidHom.mem_ker] using
      group_ideal_le_ker W E (fun i => wide_sparse (n i) (17 * n i) (R i)) (isAlmostHom_of_carries fun _ => carries_spaced ..)
        ((bounded.const_mul (log 2)).mono fun _ => (mul_comm ..).le) above hx

end FontaineMazurTheory.Local.Infinity.Legs
