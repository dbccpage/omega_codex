import Gln.Reciprocity.FontaineMazur.Traces.Subgroups

noncomputable section

open Function Finset Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Fine.FibrePointBoxesNoise

variable {M : Model} {Ω V : Type} [Finite Ω] [Nonempty Ω] [AddCommGroup V] [Finite V] {s : Finset ℕ}
  {B : ℝ} {a : ∀ p, M.Place p → ℝ≥0} {z : ∀ p, M.Place p → M.Point Ω} {η η' u : M.Point Ω} {t : ℝ≥0}

theorem isBarycentre_coneAdd_smul (h : M.IsBarycentre s B z η) (hu : M.HeightLE u 0)
    (le : ⟪u, η⟫ ≤ M.integral s fun p v => ⟪u, z p v⟫) (a : ∀ p, M.Place p → ℝ≥0)
    (total : (M.integral s fun p v => a p v) = t) :
    M.IsBarycentre s B (fun p v => z p v ∔ a p v • u) (η ∔ t • u) := by
  obtain ⟨ξ, hξ⟩ := M.exists_isBarycentre h.prime h.pos fun p v => z p v ∔ a p v • u
  have near := h.dist_le hξ
  simp only [dist_self_coneAdd, EuclideanCone.norm_smul, M.integral_mul_const, total] at near
  have test := (M.integral_mono fun p _ v => inner_add_inner_le u (z p v) (a p v • u)).trans (hξ.test hu)
  simp only [M.integral_add, EuclideanCone.inner_smul_right, M.integral_mul_const, total,
    EuclideanCone.inner_self] at test
  have key := dist_coneAdd_sq_le ξ η (t • u)
  have sq := pow_le_pow_left₀ dist_nonneg near 2
  simp only [EuclideanCone.inner_comm (t • u), EuclideanCone.inner_smul_right, EuclideanCone.norm_smul,
    EuclideanCone.inner_comm _ u, dist_comm ξ η] at key
  have : dist ξ (η ∔ t • u) ^ 2 ≤ 0 := by nlinarith [t.coe_nonneg]
  rwa [← dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (this.antisymm (sq_nonneg _)))]

theorem norm_sq_add_le_inner (h : M.IsBarycentre s B z η) (hz : ∀ p ∈ s, ∀ v, M.HeightLE (z p v) 0)
    (hu : M.HeightLE u 0) (h' : M.IsBarycentre s B (fun p v => z p v ∔ a p v • u) η') :
    ‖η‖ ^ 2 + (M.integral s fun p v => a p v) * ⟪η, u⟫ ≤ ⟪η, η'⟫ := by
  have := M.integral_mono fun p hp v => M.le_pair_coneAdd v (B / p) (hz p hp v)
    (by simpa using M.height_smul hu (a p v)) η
  simp only [M.integral_add, EuclideanCone.inner_smul_right, M.integral_mul_const] at this
  have le := h.le_inner h'
  unfold Model.gain at le
  linarith

variable {C : ∀ p, M.Place p → AddSubgroup V} {A A' : AddSubgroup V}

theorem inner_infoMod_of_le (le : A' ≤ A) : ⟪M.infoMod A', M.infoMod A⟫ = logIndex A := by
  rw [(M.infoMod_coneAdd _ _).2, sup_of_le_right le]

theorem isBarycentre_infoMod_of_piece (total : (M.integral s fun p v => a p v) = t + 1) (le : A' ≤ A)
    (J : ∀ p, M.Place p → Prop) [∀ p v, Decidable (J p v)]
    (one : (M.integral s fun p v => if J p v then a p v else 0) = 1)
    (covers : ∀ p ∈ s, ∀ v, a p v ≠ 0 → J p v → ∀ x ∈ A, ∃ y ∈ C p v, x - y ∈ A')
    (avoids : ∀ p ∈ s, ∀ v, a p v ≠ 0 → ¬J p v → ∀ x ∈ C p v, x ∈ A → x ∈ A')
    (h : M.IsBarycentre s B (fun p v => a p v • M.infoMod (C p v ⊔ A)) (t • M.infoMod A)) :
    M.IsBarycentre s B (fun p v => a p v • M.infoMod (C p v ⊔ A')) (t • M.infoMod A') := by
  have const (D : AddSubgroup V) : M.HeightLE (M.infoMod D) 0 := M.height_info _
  have mass := h.mass_eq
  simp only [Points.mass_smul, Points.mass_infoMod] at mass
  have h₁ := isBarycentre_coneAdd_smul (t := 1) h (const A) (by
    simp only [EuclideanCone.inner_smul_right, inner_infoMod_of_le le_sup_right, inner_infoMod_of_le le_rfl]
    exact mass.le) (fun p v => if J p v then a p v else 0) (by simpa [apply_ite NNReal.toReal] using one)
  rw [smul_coneAdd_smul] at h₁
  have h₂ := isBarycentre_coneAdd_smul (t := t) h₁ (const A') (by
    refine le_trans ?_ (M.integral_mono fun p _ v => inner_add_inner_le _ _ _)
    simp only [EuclideanCone.inner_smul_right, inner_infoMod_of_le (le.trans le_sup_right),
      inner_infoMod_of_le le, M.integral_add, M.integral_mul_const, ← mass, apply_ite NNReal.toReal,
      NNReal.coe_zero, one]
    push_cast; linarith) (fun p v => if J p v then 0 else a p v) (by
    rw [show (t : ℝ) = t + 1 - 1 by ring, ← total, ← one, ← M.integral_sub]
    exact M.integral_congr fun p _ v => by split_ifs <;> simp)
  have h₃ := h₂.congr (z' := fun p v => a p v • M.infoMod (C p v ⊔ A') ∔ a p v • M.infoMod A) fun p hp v => by
    by_cases zero : a p v = 0
    · simp [zero, EuclideanCone.zero_smul]
    rw [← smul_coneAdd, (M.infoMod_coneAdd _ _).1, sup_assoc, sup_of_le_right le, smul_coneAdd,
      coneAdd_comm (a p v • M.infoMod (_ ⊓ _))]
    split_ifs with j
    · have : A ≤ C p v ⊔ A' := fun x hx => by
        obtain ⟨y, hy, mem⟩ := covers p hp v zero j x hx
        simpa using AddSubgroup.add_mem_sup hy mem
      simp [inf_of_le_right this, EuclideanCone.zero_smul]
    · rw [sup_comm _ A', sup_inf_assoc_of_le _ le,
        sup_of_le_left (a := A') (b := C p v ⊓ A) fun x hx => avoids p hp v zero j x hx.1 hx.2]
      simp [EuclideanCone.zero_smul]
  obtain ⟨ξ, hξ⟩ := M.exists_isBarycentre h.prime h.pos fun p v => a p v • M.infoMod (C p v ⊔ A')
  have upper := norm_sq_add_le_inner hξ (fun p _ v => by simpa using M.height_smul (const _) (a p v))
    (const A) h₃
  have lip := inner_sub_inner_le ξ ((t + 1) • M.infoMod A ∔ t • M.infoMod A') ((t + 1) • M.infoMod A)
  rw [dist_comm, dist_self_coneAdd, EuclideanCone.inner_smul_right] at lip
  have mass' := h₃.mass_eq
  have test := hξ.test (const A')
  simp only [Points.mass_coneAdd, Points.mass_smul, Points.mass_infoMod, M.integral_add,
    M.integral_mul_const, total, EuclideanCone.inner_smul_right, inner_infoMod_of_le le_sup_right,
    NNReal.coe_add, NNReal.coe_one] at mass' test upper lip
  have lower : ‖t • M.infoMod A'‖ ^ 2 ≤ ⟪ξ, t • M.infoMod A'⟫ := by
    rw [EuclideanCone.inner_smul_right, EuclideanCone.norm_smul, mul_pow, M.norm_infoMod_sq,
      EuclideanCone.inner_comm, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg
  rwa [← eq_of_norm_sq_add_norm_sq_le_two_mul_inner (x := ξ) (y := t • M.infoMod A')
    (by nlinarith [sq_nonneg (‖ξ‖ - ‖t • M.infoMod A'‖)])]

variable (M) in
def IsSemistable (s : Finset ℕ) (a : ∀ p, M.Place p → ℝ≥0) (C : ∀ p, M.Place p → AddSubgroup V) : Prop :=
  ∀ B > 0, M.IsBarycentre s B (fun p v => a p v • M.noise (QuotientAddGroup.mk : V → V ⧸ C p v)) (M.neg V)

theorem isSemistable_of_axes {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Nonempty ι] {ϖ : R}
    (nil : IsNilpotent ϖ) (prime : ∀ p ∈ s, p.Prime) (e : V ≃+ (ι → R)) (axis : ∀ p, M.Place p → ι)
    (one : ∀ i, (M.integral s fun p v => if axis p v = i then a p v else 0) = 1)
    (line : ∀ p ∈ s, ∀ v, a p v ≠ 0 → ∃ ψ : ι → R, IsUnit (ψ (axis p v)) ∧ (∀ i ≠ axis p v, ϖ ∣ ψ i) ∧
      ∀ x, x ∈ C p v ↔ ∃ c : R, e x = c • ψ) : IsSemistable M s a C := by
  intro B pos
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  have total : (M.integral s fun p v => a p v) = (t : ℝ≥0) + 1 := by
    simpa [one, ht] using M.integral_sum s univ fun i p v => if axis p v = i then a p v else 0
  let A (j : ℕ) (S : Finset ι) : AddSubgroup V :=
    { carrier := {x | (∀ i, ϖ ^ j ∣ e x i) ∧ ∀ i ∈ S, ϖ ^ (j + 1) ∣ e x i}
      zero_mem' := by simp
      add_mem' := fun h h' => ⟨fun i => by simpa using (h.1 i).add (h'.1 i),
        fun i hi => by simpa using (h.2 i hi).add (h'.2 i hi)⟩
      neg_mem' := by simp }
  have mem (j S x) : x ∈ A j S ↔ (∀ i, ϖ ^ j ∣ e x i) ∧ ∀ i ∈ S, ϖ ^ (j + 1) ∣ e x i := Iff.rfl
  let Q (D : AddSubgroup V) :=
    M.IsBarycentre s B (fun p v => a p v • M.infoMod (C p v ⊔ D)) ((t : ℝ≥0) • M.infoMod D)
  have level (j) (h : Q (A j ∅)) (S) : Q (A j S) := by
    induction S using Finset.induction with
    | empty => exact h
    | insert i S hi ih =>
      refine isBarycentre_infoMod_of_piece total (A := A j S)
        (fun x hx => ⟨hx.1, fun k hk => hx.2 k (mem_insert_of_mem hk)⟩) _ (one i) ?_ ?_ ih
      · rintro p hp v ne rfl x hx
        obtain ⟨ψ, unit, dvd, hC⟩ := line p hp v ne
        obtain ⟨c, hc⟩ := unit.dvd (a := e x (axis p v))
        have hj : ϖ ^ j ∣ c := unit.dvd_mul_left.1 (hc ▸ hx.1 _)
        refine ⟨e.symm (c • ψ), (hC _).2 ⟨c, by simp⟩, fun k => ?_, (forall_mem_insert ..).2 ⟨?_, fun k hk => ?_⟩⟩
        · simpa using (hx.1 k).sub (hj.mul_right (ψ k))
        · simp [hc, mul_comm]
        · simpa using (hx.2 k hk).sub (pow_succ ϖ j ▸ mul_dvd_mul hj (dvd k (ne_of_mem_of_not_mem hk hi)))
      · intro p hp v ne other x hx hA
        obtain ⟨ψ, unit, dvd, hC⟩ := line p hp v ne
        obtain ⟨c, hc⟩ := (hC x).1 hx
        refine ⟨hA.1, (forall_mem_insert ..).2 ⟨?_, hA.2⟩⟩
        rw [hc, pow_succ]
        exact mul_dvd_mul (unit.dvd_mul_right.1 (by simpa [hc] using hA.1 (axis p v))) (dvd i (Ne.symm other))
  have all (j) : Q (A j ∅) := by
    induction j with
    | zero =>
      have top : M.infoMod (⊤ : AddSubgroup V) = 0 := M.info_of_forall_eq fun _ _ => QuotientAddGroup.eq.2 trivial
      simpa [Q, show A 0 ∅ = ⊤ by ext; simp [mem], top] using M.isBarycentre_zero (Ω := V) prime pos
    | succ j ih =>
      convert level j ih univ using 1
      ext x
      simpa [mem] using fun h i => (pow_dvd_pow ϖ j.le_succ).trans (h i)
  obtain ⟨n, hn⟩ := nil
  have bot : A n ∅ = ⊥ := by 
    ext x; rw [AddSubgroup.mem_bot, ← e.map_eq_zero_iff, funext_iff]; simp [mem, hn]
  have whole : M.infoMod (⊥ : AddSubgroup V) = M.whole V :=
    M.info_of_injective fun x y h => neg_add_eq_zero.1 (QuotientAddGroup.eq.1 h)
  have h := all n
  simp only [Q, bot, sup_bot_eq, whole] at h
  convert isBarycentre_coneAdd_smul (t := t + 1) h (M.height_neg V)
    (by simp only [Points.neg_inner, M.integral_neg, h.mass_eq, le_rfl]) a total using 1
  · simp only [← smul_coneAdd]; rfl
  · rw [← coneAdd_smul_coneAdd_smul, ← smul_coneAdd]; simp

end FontaineMazurTheory.Fine.FibrePointBoxesNoise
