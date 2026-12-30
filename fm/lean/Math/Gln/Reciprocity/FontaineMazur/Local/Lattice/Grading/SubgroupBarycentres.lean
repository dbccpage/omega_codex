import Gln.Reciprocity.FontaineMazur.Local.Lattice.NormalisedBarycentre
import Gln.Reciprocity.FontaineMazur.Traces.Subgroups

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces Finset
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice.Grading

variable {P : Points} {V Ω A α : Type} [Fintype V] [Finite Ω] [Nonempty Ω]
  [AddCommGroup A] [Finite A] {s : ℝ≥0}

inductive Const : P.Point Ω → Prop
  | info {α : Type} (Z : Ω → α) : Const (P.info Z)
  | noise {α : Type} (Z : Ω → α) : Const (P.noise Z)

theorem const_info (Z : Ω → α) : Const (P.info Z) := .info Z

theorem const_whole : Const (P.whole Ω) := P.info_id (Ω := Ω) ▸ .info _

theorem const_neg : Const (P.neg Ω) := by simpa [Points.noise] using Const.noise (P := P) fun _ : Ω => ()

theorem Const.relabel {Ω' : Type} [Finite Ω'] [Nonempty Ω'] {x : P.Point Ω} (h : Const x) (e : Ω ≃ Ω') : Const (P.relabel e x) := by
  cases h
  · rw [P.relabel_info]; exact .info _
  · rw [P.noise_relabel_infoSubWhole]; exact .noise _

theorem dist_sq' {P : Points} (x y : P.Point Ω) : dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ := by
  simpa using P.innerPairing.dis_sq_eq_norm_sq_add_sub_pair x y

variable (P V Ω s) in
structure BarycentreData where
  w : V → ℝ≥0
  total : ∑ k, (w k : ℝ) = s
  bar : (V → P.Point Ω) → P.Point Ω
  norm_le : ∀ z, ‖bar z‖ ≤ ∑ k, w k * ‖z k‖
  dist_le : ∀ z z', dist (bar z) (bar z') ≤ ∑ k, w k * dist (z k) (z' k)
  test : ∀ {u}, Const u → ∀ z, ∑ k, w k * ⟪u, z k⟫ ≤ ⟪u, bar z⟫
  add : ∀ {z u}, (∀ k, Const (z k)) → Const u → ‖bar z‖ ^ 2 + s * ⟪bar z, u⟫ ≤ ⟪bar z, bar fun k => z k ∔ u⟫

namespace BarycentreData

section

variable (m : BarycentreData P V Ω s) {z : V → P.Point Ω} {u : P.Point Ω}

theorem mass_bar (z) : P.mass (m.bar z) = ∑ k, m.w k * P.mass (z k) := by
  have a := m.test const_whole z
  have b := m.test const_neg z
  simp only [Points.whole_inner, Points.neg_inner, mul_neg, sum_neg_distrib] at a b
  linarith

theorem le_inner (hu : Const u) {f : V → ℝ} (h : ∀ k, f k ≤ ⟪u, z k⟫) : ∑ k, m.w k * f k ≤ ⟪u, m.bar z⟫ :=
  le_trans (by gcongr; exact h _) (m.test hu z)

theorem norm_le_of_le {c : ℝ} (h : ∀ k, ‖z k‖ ≤ c) : ‖m.bar z‖ ≤ s * c := by
  grw [m.norm_le, ← m.total, sum_mul]; gcongr; exact h _

theorem bar_coneAdd (hu : Const u) (le : ⟪u, m.bar z⟫ ≤ ∑ k, m.w k * ⟪u, z k⟫) (a : V → ℝ≥0) {t : ℝ≥0}
    (total : ∑ k, (m.w k : ℝ) * a k = t) : (m.bar fun k => z k ∔ a k • u) = m.bar z ∔ t • u := by
  have near := m.dist_le z fun k => z k ∔ a k • u
  simp only [dist_self_coneAdd, EuclideanCone.norm_smul, ← mul_assoc, ← sum_mul, total] at near
  have test := m.le_inner hu fun k => inner_add_inner_le u (z k) (a k • u)
  simp only [mul_add, sum_add_distrib, EuclideanCone.inner_smul_right, ← mul_assoc, ← sum_mul, total, EuclideanCone.inner_self] at test
  generalize m.bar z = η, (m.bar fun k => z k ∔ a k • u) = ξ at *
  have key := dist_coneAdd_sq_le ξ η (t • u)
  have sq := pow_le_pow_left₀ dist_nonneg near 2
  simp only [EuclideanCone.inner_comm (t • u), EuclideanCone.inner_smul_right, EuclideanCone.norm_smul,
    EuclideanCone.inner_comm _ u, dist_comm ξ η] at key
  have : dist ξ (η ∔ t • u) ^ 2 ≤ 0 := by nlinarith [t.coe_nonneg]
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (this.antisymm (sq_nonneg _)))

theorem norm_coneAdd_le {Z : Ω → α} (hZ : IsUniform Z) (acute : ∀ (W : Ω → ℕ) k, 0 ≤ ⟪P.info W, z k⟫)
    (below : ∀ k, P.mass (z k) ≤ ⟪P.info Z, z k⟫) (a : V → ℝ≥0) {t : ℝ} (total : ∑ k, (m.w k : ℝ) * a k = t) :
    ‖m.bar fun k => z k ∔ a k • P.info Z‖ ^ 2 ≤
      ‖m.bar z‖ ^ 2 + 2 * t * P.mass (m.bar z) + t ^ 2 * ‖P.info Z‖ ^ 2 := by
  lift t to ℝ≥0 using total ▸ by positivity
  obtain ⟨W, hW⟩ := hZ.exists_isFrame
  have a₁ := m.le_inner (const_info W) (acute W)
  have a₂ := inner_add_inner_le (m.bar z) (P.info Z) (P.info W)
  rw [P.info_coneAdd_info_of_isFrame hW, Points.inner_whole] at a₂
  simp only [mul_zero, sum_const_zero, EuclideanCone.inner_comm (m.bar z)] at a₁ a₂
  have le : ⟪P.info Z, m.bar z⟫ ≤ P.mass (m.bar z) := by linarith
  rw [m.bar_coneAdd (const_info Z) (le.trans (by rw [mass_bar]; gcongr; exact below _)) a total, norm_coneAdd_sq,
    EuclideanCone.inner_smul_right, EuclideanCone.norm_smul, EuclideanCone.inner_comm]
  nlinarith [t.coe_nonneg]

end

variable (m : BarycentreData P V A s) (C : V → AddSubgroup A) {B B' : AddSubgroup A} {t ε : ℝ}

theorem inner_infoMod {P : Points} (le : B' ≤ B) : ⟪P.infoMod B', P.infoMod B⟫ = logIndex B := by
  rw [(P.infoMod_coneAdd _ _).2, sup_of_le_right le]

theorem logIndex_anti (le : B' ≤ B) : logIndex B ≤ logIndex B' := by
  simpa only [logRange_mk] using logRange_mono (mk_factorsThrough le)

def energy (t ε : ℝ) (B : AddSubgroup A) : ℝ :=
  ‖m.bar fun k => P.infoMod (C k ⊔ B)‖ ^ 2 - 2 * t * (∑ k, m.w k * logIndex (C k ⊔ B)) + (t ^ 2 - ε ^ 2) * logIndex B

theorem energy_le (le : B' ≤ B) (J : V → Prop) [DecidablePred J] (weight : |∑ k with J k, (m.w k : ℝ) - t| ≤ ε)
    (avoids : ∀ k, J k → ∀ x ∈ C k, x ∈ B → x ∈ B') (covers : ∀ k, ¬J k → ∀ x ∈ B, ∃ y ∈ C k, x - y ∈ B') :
    m.energy C t ε B' ≤ m.energy C t ε B := by
  obtain ⟨a, ha⟩ : ∃ a : V → ℝ≥0, a = fun k => if J k then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : V → ℝ≥0, b = fun k => if J k then 1 else 0 := ⟨_, rfl⟩
  have sb : ∑ k, (m.w k : ℝ) * b k = ∑ k with J k, (m.w k : ℝ) := by simp [hb, sum_filter, apply_ite NNReal.toReal]
  generalize ∑ k with J k, (m.w k : ℝ) = τ at weight sb
  have sa : ∑ k, (m.w k : ℝ) * a k = s - τ := by
    rw [← m.total, ← sb, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by by_cases j : J k <;> simp [ha, hb, j]
  have eq k : P.infoMod (C k ⊔ B) ∔ a k • P.infoMod B ∔ b k • P.infoMod B' =
      P.infoMod (C k ⊔ B') ∔ P.infoMod B := by
    rw [(P.infoMod_coneAdd _ _).1, sup_assoc, sup_of_le_right le, coneAdd_comm (P.infoMod (_ ⊓ _))]
    by_cases j : J k
    · rw [sup_comm _ B', sup_inf_assoc_of_le _ le, sup_of_le_left (a := B') (b := C k ⊓ B) fun x hx => avoids k j x hx.1 hx.2]
      simp [ha, hb, j, EuclideanCone.zero_smul]
    · have : B ≤ C k ⊔ B' := fun x hx => by
        obtain ⟨y, hy, mem⟩ := covers k j x hx
        simpa using AddSubgroup.add_mem_sup hy mem
      simp [ha, hb, j, inf_of_le_right this, EuclideanCone.zero_smul]
  have acute (W : A → ℕ) (D : AddSubgroup A) : 0 ≤ ⟪P.info W, P.infoMod D⟫ := P.inner_info_nonneg _ _
  have fold (D : AddSubgroup A) : P.info (QuotientAddGroup.mk : A → A ⧸ D) = P.infoMod D := rfl
  have h₁ := m.norm_coneAdd_le (z := fun k => P.infoMod (C k ⊔ B)) (isUniform_mk B) (fun _ _ => acute _ _)
    (fun k => by rw [fold, inner_infoMod le_sup_right, Points.mass_infoMod]) a sa
  have h₂ := m.norm_coneAdd_le (z := fun k => P.infoMod (C k ⊔ B) ∔ a k • P.infoMod B) (isUniform_mk B')
    (fun W k => by grw [← inner_add_inner_le, EuclideanCone.inner_smul_right, ← acute, ← acute]; simp)
    (fun k => by
      grw [fold, ← inner_add_inner_le, EuclideanCone.inner_smul_right, inner_infoMod le, inner_infoMod (le.trans le_sup_right)]
      simp only [Points.mass_coneAdd, Points.mass_smul, Points.mass_infoMod, le_rfl]) b sb
  have mass := congrArg (fun z => P.mass (m.bar z)) (funext eq)
  have test := m.le_inner (u := P.infoMod B) (const_info _) fun k => inner_add_inner_le _ (P.infoMod (C k ⊔ B')) (P.infoMod B)
  have upper := m.add (z := fun k => P.infoMod (C k ⊔ B')) (u := P.infoMod B) (fun _ => const_info _) (const_info _)
  simp only [fold, eq] at h₁ h₂
  simp only [(P.infoMod_coneAdd _ _).2, sup_comm B, sup_assoc, sup_of_le_right le, sup_idem] at test
  simp only [mass_bar, Points.mass_coneAdd, Points.mass_smul, Points.mass_infoMod, Points.norm_infoMod_sq, mul_add,
    sum_add_distrib, ← mul_assoc, ← sum_mul, sa, sb, m.total] at h₁ h₂ mass test
  unfold energy
  generalize (m.bar fun k => P.infoMod (C k ⊔ B') ∔ P.infoMod B) = ζ, (m.bar fun k => P.infoMod (C k ⊔ B')) = ξ at *
  have lip := inner_sub_inner_le ξ ζ (s • P.infoMod B)
  have d := dist_sq' ζ (s • P.infoMod B)
  simp only [EuclideanCone.inner_smul_right, EuclideanCone.norm_smul, mul_pow, Points.norm_infoMod_sq, EuclideanCone.inner_comm ζ, EuclideanCone.inner_smul_left] at lip d
  have k₁ : ‖ξ‖ ^ 2 ≤ dist ζ (s • P.infoMod B) ^ 2 := by linarith [sq_nonneg (‖ξ‖ - dist ζ (s • P.infoMod B))]
  have k₂ := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 weight).1 (abs_le.1 weight).2) (sub_nonneg.2 (logIndex_anti le))
  linarith [mul_le_mul_of_nonneg_left test s.coe_nonneg, congrArg (t * ·) mass]

theorem logIndex_le (B : AddSubgroup A) : logIndex B ≤ log (Nat.card A) := logRange_mk B ▸ logRange_le_log_card _

theorem norm_sq_le {t t' : ℝ≥0} (sum : (t : ℝ) + t' = s) (hε : 0 ≤ ε) (le : B' ≤ B) (low : ∀ k, B' ≤ C k) (high : ∀ k, C k ≤ B)
    (h : m.energy C t ε B' ≤ m.energy C t ε B) {z : V → P.Point A} {u} (hz : ∀ k, Const (z k)) (hu : Const u)
    (eq : ∀ k, z k ∔ u = P.infoMod (C k)) (norm : ∀ k, ‖z k‖ ^ 2 ≤ log (Nat.card A)) :
    ‖m.bar z‖ ^ 2 + s * ⟪m.bar z, u⟫ ≤ ⟪m.bar z, t' • P.infoMod B ∔ t • P.infoMod B'⟫ + s * ε * log (Nat.card A) := by
  have upper := m.add hz hu
  have top := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (m.norm_le_of_le (z := fun _ => P.infoMod B) fun _ => le_rfl) 2
  have t₁ := m.test (u := P.infoMod B) (const_info _) fun k => P.infoMod (C k)
  have t₂ := m.test (u := P.infoMod B') (const_info _) fun k => P.infoMod (C k)
  simp only [energy, eq, (P.infoMod_coneAdd _ _).2, sup_of_le_left (low _), sup_of_le_right (low _), sup_of_le_left (high _),
    sup_of_le_right (high _), ← sum_mul, m.total, mul_pow, Points.norm_infoMod_sq] at h upper t₁ t₂ top
  generalize (m.bar fun k => P.infoMod (C k)) = ξ at *
  have near : dist ξ (t' • P.infoMod B ∔ t • P.infoMod B') ≤ ε * √(log (Nat.card A)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    grw [mul_pow, sq_sqrt (by positivity), dist_sq', norm_coneAdd_sq, ← inner_add_inner_le, ← logIndex_le B']
    simp only [EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_left, EuclideanCone.norm_smul, mul_pow, Points.norm_infoMod_sq,
      (P.infoMod_coneAdd _ _).2, sup_of_le_left le, EuclideanCone.inner_comm ξ]
    rw [← sum] at h t₁ top
    have : 0 ≤ ε ^ 2 * logIndex B := by unfold logIndex; positivity
    linarith [mul_le_mul_of_nonneg_left t₁ t'.coe_nonneg, mul_le_mul_of_nonneg_left t₂ t.coe_nonneg]
  have lip := (inner_sub_inner_le (m.bar z) _ _).trans
    (mul_le_mul (m.norm_le_of_le fun k => le_sqrt_of_sq_le (norm k)) near dist_nonneg (by positivity))
  rw [mul_mul_mul_comm, mul_self_sqrt (by positivity)] at lip
  linarith

end BarycentreData

end FontaineMazurTheory.Local.Lattice.Grading
