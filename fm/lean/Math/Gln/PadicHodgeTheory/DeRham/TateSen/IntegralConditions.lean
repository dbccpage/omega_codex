import Gln.PadicHodgeTheory.DeRham.TateSen.IntegralLevels

noncomputable section

namespace DeRhamLocal.DaggerAux

open TraceIAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem isTrace_zero {n : ℕ} {R : ExtendedRobbaField p → ExtendedRobbaField p} (h : IsTrace n R) : R 0 = 0 := h.id 0 (zero_mem _)

theorem exists_proj {n : ℕ} {R₁ R₂ : ExtendedRobbaField p → ExtendedRobbaField p} (h₁ : IsTrace (n + 1) R₁) (h₂ : IsTrace n R₂)
    (c₁ : ContinuousOn R₁ (CyclotomicLimitField p)) (c₂ : ContinuousOn R₂ (CyclotomicLimitField p)) : ∃ R : ExtendedRobbaInterval p → ExtendedRobbaInterval p,
    ∀ b ∈ LamInf p, res p (R b) = R₁ (res p b) ∧ frob p (R b) = R₂ (frob p b) := by
  let S : AddSubmonoid (ExtendedRobbaInterval p) :=
    { carrier := (LamInf p : Set (ExtendedRobbaInterval p)) ∩ (fun b => (R₁ (res p b), R₂ (frob p b))) ⁻¹' (IntervalRobbaAlgebra p)
      zero_mem' := ⟨zero_mem _, by
        simp only [Set.mem_preimage, map_zero, isTrace_zero h₁, isTrace_zero h₂]
        exact zero_mem (IntervalRobbaAlgebra p)⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by
        simp only [Set.mem_preimage, map_add, h₁.add _ (res_and_frob_mem_cyclotomicLimit ha.1).1 _ (res_and_frob_mem_cyclotomicLimit hb.1).1,
          h₂.add _ (res_and_frob_mem_cyclotomicLimit ha.1).2 _ (res_and_frob_mem_cyclotomicLimit hb.1).2]
        exact (IntervalRobbaAlgebra p).add_mem ha.2 hb.2⟩ }
  have key := LamInf_induction n S
    (((c₁.comp continuous_res.continuousOn fun _ h => (res_and_frob_mem_cyclotomicLimit h).1).prodMk
      (c₂.comp continuous_frob.continuousOn fun _ h => (res_and_frob_mem_cyclotomicLimit h).2)).preimage_isClosed_of_isClosed
      (Subalgebra.isClosed_topologicalClosure _) (Subalgebra.isClosed_topologicalClosure _))
    (fun a ha => ⟨Lam_le_LamInf n ha, by
      simp only [Set.mem_preimage, h₁.id _ (mem_Lam.1 ha).1, h₂.id _ (mem_Lam.1 ha).2]
      exact a.2⟩)
    (fun N i le cop a ha => ⟨mul_mem (pow_mem (EI_mem_intervalLevelLimit _) _) (Lam_le_LamInf N ha), by
      have e₁ : R₁ (res p (CyclotomicTeichmullerInterval p (N + 3)) ^ i * res p a) = 0 := h₁.zero (N + 1) i (by omega) cop _ ha.1
      simp only [Set.mem_preimage, map_mul, map_pow, e₁, frob_cyclotomicTeichmullerInterval (N + 2),
        h₂.zero N i le cop _ (mem_Lam.1 ha).2]
      exact zero_mem (IntervalRobbaAlgebra p)⟩)
  have : ∀ b ∈ LamInf p, ∃ c : ExtendedRobbaInterval p, res p c = R₁ (res p b) ∧ frob p c = R₂ (frob p b) :=
    fun b hb => ⟨⟨_, (key b hb).2⟩, rfl, rfl⟩
  choose! R hR using this
  exact ⟨R, hR⟩

theorem continuousOn_trace {n : ℕ} {R : ExtendedRobbaField p → ExtendedRobbaField p} (h : IsTrace n R) : ContinuousOn R (CyclotomicLimitField p) :=
  (LipschitzOnWith.of_dist_le_mul (K := ⟨p, Nat.cast_nonneg p⟩) fun x hx y hy => by
    have e : R x - R y = R (x - y) := by
      rw [sub_eq_iff_eq_add, ← h.add _ (sub_mem hx hy) _ hy, sub_add_cancel]
    rw [dist_eq_norm, dist_eq_norm, e]
    exact h.norm_le _ (sub_mem hx hy)).continuousOn

section
variable {n : ℕ} {R₁ R₂ : ExtendedRobbaField p → ExtendedRobbaField p} (h₁ : IsTrace (n + 1) R₁) (h₂ : IsTrace n R₂) {R : ExtendedRobbaInterval p → ExtendedRobbaInterval p}
  (hR : ∀ b ∈ LamInf p, res p (R b) = R₁ (res p b) ∧ frob p (R b) = R₂ (frob p b))
include h₁ h₂ hR

theorem proj_id {a : ExtendedRobbaInterval p} (ha : a ∈ Lam p (n + 1)) : R a = a :=
  robbaInterval_ext ((hR a (Lam_le_LamInf n ha)).1.trans (h₁.id _ ha.1)) ((hR a (Lam_le_LamInf n ha)).2.trans (h₂.id _ ha.2))

theorem proj_add {x y : ExtendedRobbaInterval p} (hx : x ∈ LamInf p) (hy : y ∈ LamInf p) : R (x + y) = R x + R y := by
  have m := hR _ ((LamInf p).add_mem hx hy)
  refine robbaInterval_ext ?_ ?_
  · rw [m.1, map_add, map_add, (hR x hx).1, (hR y hy).1,
      h₁.add _ (res_and_frob_mem_cyclotomicLimit hx).1 _ (res_and_frob_mem_cyclotomicLimit hy).1]
  · rw [m.2, map_add, map_add, (hR x hx).2, (hR y hy).2,
      h₂.add _ (res_and_frob_mem_cyclotomicLimit hx).2 _ (res_and_frob_mem_cyclotomicLimit hy).2]

theorem proj_piece {N i : ℕ} (hN : n ≤ N) (cop : ¬ p ∣ i) {a : ExtendedRobbaInterval p} (ha : a ∈ Lam p (N + 1)) :
    R (CyclotomicTeichmullerInterval p (N + 3) ^ i * a) = 0 := by
  have m : CyclotomicTeichmullerInterval p (N + 3) ^ i * a ∈ LamInf p := mul_mem (pow_mem (EI_mem_intervalLevelLimit _) _) (Lam_le_LamInf N ha)
  refine robbaInterval_ext ?_ ?_
  · rw [(hR _ m).1, map_mul, map_pow, map_zero]
    exact h₁.zero (N + 1) i (by omega) cop _ ha.1
  · rw [(hR _ m).2, map_mul, map_pow, map_zero, frob_cyclotomicTeichmullerInterval]
    exact h₂.zero N i hN cop _ ha.2

theorem proj_continuousOn : ContinuousOn R (LamInf p) :=
  (LipschitzOnWith.of_dist_le_mul (K := ⟨p, Nat.cast_nonneg p⟩) fun x hx y hy => by
    have m : x - y ∈ LamInf p := sub_mem hx hy
    have e : R x - R y = R (x - y) := by
      rw [sub_eq_iff_eq_add, ← proj_add h₁ h₂ hR m hy, sub_add_cancel]
    rw [dist_eq_norm, dist_eq_norm, e, norm_robbaInterval_eq_max, norm_robbaInterval_eq_max, (hR _ m).1, (hR _ m).2]
    change _ ≤ (p : ℝ) * _
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg p)]
    exact max_le_max (h₁.norm_le _ (res_and_frob_mem_cyclotomicLimit m).1) (h₂.norm_le _ (res_and_frob_mem_cyclotomicLimit m).2)).continuousOn

theorem proj_mem_integralIntervalSubring {b : ExtendedRobbaInterval p} (hb : b ∈ LamInfA p) : R b ∈ IntegralIntervalSubring p := by
  let S : AddSubmonoid (ExtendedRobbaInterval p) :=
    { carrier := (LamInf p : Set (ExtendedRobbaInterval p)) ∩ R ⁻¹' (IntegralIntervalSubring p)
      zero_mem' := ⟨zero_mem _, by
        rw [Set.mem_preimage, proj_id h₁ h₂ hR (zero_mem _)]
        exact zero_mem (IntegralIntervalSubring p)⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by
        rw [Set.mem_preimage, proj_add h₁ h₂ hR ha.1 hb.1]
        exact (IntegralIntervalSubring p).add_mem ha.2 hb.2⟩ }
  exact (LamInfA_induction n S
    ((proj_continuousOn h₁ h₂ hR).preimage_isClosed_of_isClosed (Subalgebra.isClosed_topologicalClosure _) isClosed_integralIntervalSubring)
    (fun a ha => ⟨Lam_le_LamInf n ha.2, by
      rw [Set.mem_preimage, proj_id h₁ h₂ hR ha.2]
      exact ha.1⟩)
    (fun N i le cop a ha => ⟨mul_mem (pow_mem (EI_mem_intervalLevelLimit _) _) (Lam_le_LamInf N ha.2), by
      rw [Set.mem_preimage, proj_piece h₁ h₂ hR le cop ha.2]
      exact zero_mem (IntegralIntervalSubring p)⟩) b hb).2
end

theorem mem_Lam_of_frob {n : ℕ} {b : ExtendedRobbaInterval p} (hb : b ∈ LamInfA p) (h : frob p b ∈ CyclotomicLayerField₂ p (n + 1)) :
    b ∈ Lam p (n + 1) := by
  obtain ⟨R₁, h₁⟩ := exists_isTrace (p := p) (n + 1)
  obtain ⟨R₂, h₂⟩ := exists_isTrace (p := p) n
  obtain ⟨R, hR⟩ := exists_proj h₁ h₂ (continuousOn_trace h₁) (continuousOn_trace h₂)
  have e : R b = b := eq_of_frob_eq (proj_mem_integralIntervalSubring h₁ h₂ hR hb) hb.1 ((hR b hb.2).2.trans (h₂.id _ h))
  refine mem_Lam.2 ⟨?_, h⟩
  rw [← e, (hR b hb.2).1]
  exact h₁.mem _ (res_and_frob_mem_cyclotomicLimit hb.2).1

theorem tateSen_inf {A : Type} [NormedRing A] {T T₀ S : Subring A} {γ : A →+* A} {R : A → A} {c : ℝ}
    (h : TateSen T T₀ γ R c) (closed : IsClosed (S : Set A)) (map : ∀ x ∈ S, γ x ∈ S)
    (proj : ∀ x ∈ S ⊓ T, R x ∈ S) : TateSen (S ⊓ T) (S ⊓ T₀) γ R c where
  one_le := h.one_le
  closed := closed.inter h.closed
  le := inf_le_inf_left _ h.le
  norm_map := h.norm_map
  map_mem x hx := ⟨map x hx.1, h.map_mem x hx.2⟩
  proj_mem x hx := ⟨proj x hx, h.proj_mem x hx.2⟩
  proj_id a ha := h.proj_id a ha.2
  proj_add x hx y hy := h.proj_add x hx.2 y hy.2
  proj_mul a ha x hx := h.proj_mul a ha.2 x hx.2
  proj_map x hx := h.proj_map x hx.2
  norm_proj x hx := h.norm_proj x hx.2
  lower x hx := h.lower x hx.2

theorem exists_tateSen_integralIntervalSubring {n k : ℕ} {γ : PadicAbsoluteGaloisGroup₃ p} (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (two : 2 ≤ k) (le : k + 2 ≤ n) :
    ∃ R : ExtendedRobbaInterval p → ExtendedRobbaInterval p, TateSen (LamInfA p) (IntegralLevelSubring p (n + 1))
      (MulSemiringAction.toRingHom _ _ γ) R ((p : ℝ) ^ 3) ∧
      Solvable (LamInfA p) (MulSemiringAction.toRingHom _ _ γ) R := by
  obtain ⟨R₁, h₁⟩ := exists_isTrace (p := p) (n + 1)
  obtain ⟨R₂, h₂⟩ := exists_isTrace (p := p) n
  have t₁ := h₁.tateSen hγ two (by omega)
  have t₂ := h₂.tateSen hγ two le
  obtain ⟨R, hR⟩ := exists_proj h₁ h₂ (continuousOn_proj t₁) (continuousOn_proj t₂)
  have c0 : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
  have smem : ∀ x ∈ LamInf p, γ • x ∈ LamInf p := fun x hx => mem_LamInf.2
    ⟨by rw [res_smul]; exact smul_mem_cyclotomicLimit γ (res_and_frob_mem_cyclotomicLimit hx).1,
      by rw [frob_smul]; exact smul_mem_cyclotomicLimit γ (res_and_frob_mem_cyclotomicLimit hx).2⟩
  have mul : ∀ a ∈ Lam p (n + 1), ∀ x ∈ LamInf p, R (a * x) = a * R x := fun a ha x hx => by
    have m := hR _ (mul_mem (Lam_le_LamInf n ha) hx)
    refine robbaInterval_ext ?_ ?_
    · rw [m.1, map_mul, map_mul, (hR x hx).1, h₁.mul _ (mem_Lam.1 ha).1 _ (res_and_frob_mem_cyclotomicLimit hx).1]
    · rw [m.2, map_mul, map_mul, (hR x hx).2, h₂.mul _ (mem_Lam.1 ha).2 _ (res_and_frob_mem_cyclotomicLimit hx).2]
  have ts₀ : TateSen (LamInf p).toSubring (Lam p (n + 1)).toSubring
      (MulSemiringAction.toRingHom _ _ γ) R ((p : ℝ) ^ 3) :=
    { one_le := t₁.one_le
      closed := Subalgebra.isClosed_topologicalClosure _
      le := fun _ h => Lam_le_LamInf n h
      norm_map := norm_robbaIntervalMap _
      map_mem := smem
      proj_mem := fun x hx => mem_Lam.2 ⟨by rw [(hR x hx).1]; exact h₁.mem _ (res_and_frob_mem_cyclotomicLimit hx).1,
        by rw [(hR x hx).2]; exact h₂.mem _ (res_and_frob_mem_cyclotomicLimit hx).2⟩
      proj_id := fun a ha => proj_id h₁ h₂ hR ha
      proj_add := fun x hx y hy => proj_add h₁ h₂ hR hx hy
      proj_mul := fun a ha x hx => ⟨mul a ha x hx, by rw [mul_comm, mul a ha x hx, mul_comm]⟩
      proj_map := fun x hx => by
        have m := hR _ (smem x hx)
        change R (γ • x) = γ • R x
        refine robbaInterval_ext ?_ ?_
        · rw [m.1, res_smul, res_smul, (hR x hx).1]
          exact t₁.proj_map _ (res_and_frob_mem_cyclotomicLimit hx).1
        · rw [m.2, frob_smul, frob_smul, (hR x hx).2]
          exact t₂.proj_map _ (res_and_frob_mem_cyclotomicLimit hx).2
      norm_proj := fun x hx => by
        rw [norm_robbaInterval_eq_max, norm_robbaInterval_eq_max, (hR x hx).1, (hR x hx).2, mul_max_of_nonneg _ _ c0]
        exact max_le_max (t₁.norm_proj _ (res_and_frob_mem_cyclotomicLimit hx).1) (t₂.norm_proj _ (res_and_frob_mem_cyclotomicLimit hx).2)
      lower := fun x hx z => by
        change _ ≤ _ * ‖γ • x - x‖
        rw [norm_robbaInterval_eq_max, norm_robbaInterval_eq_max, map_sub, map_sub, res_smul, frob_smul, mul_max_of_nonneg _ _ c0]
        exact max_le_max (t₁.lower _ (res_and_frob_mem_cyclotomicLimit hx).1 (by rw [← (hR x hx).1, z, map_zero]))
          (t₂.lower _ (res_and_frob_mem_cyclotomicLimit hx).2 (by rw [← (hR x hx).2, z, map_zero])) }
  have ts : TateSen (LamInfA p) (IntegralLevelSubring p (n + 1)) (MulSemiringAction.toRingHom _ _ γ) R ((p : ℝ) ^ 3) :=
    tateSen_inf ts₀ isClosed_integralIntervalSubring (fun _ h => smul_mem_integralIntervalSubring γ h) fun _ h => proj_mem_integralIntervalSubring h₁ h₂ hR h
  refine ⟨R, ts, ?_⟩
  have zero : R 0 = 0 := ts.proj_id 0 (zero_mem _)
  have piece : ∀ N i, n ≤ N → ¬ p ∣ i → ∀ a ∈ IntegralLevelSubring p (N + 1),
      CyclotomicTeichmullerInterval p (N + 3) ^ i * a ∈ LamInfA p ∧ R (CyclotomicTeichmullerInterval p (N + 3) ^ i * a) = 0 := fun N i hN cop a ha =>
    ⟨mul_mem (pow_mem (integralLevelSubring_le _ (EI_succ_mem_integralLevel _)) _) (integralLevelSubring_le N ha), proj_piece h₁ h₂ hR hN cop ha.2⟩
  let S : AddSubmonoid (ExtendedRobbaInterval p) :=
    { carrier := (LamInfA p : Set (ExtendedRobbaInterval p)) ∩ (fun b => b - R b) ⁻¹' {x | ∃ y ∈ LamInfA p, R y = 0 ∧ γ • y - y = x}
      zero_mem' := ⟨zero_mem _, 0, zero_mem _, zero, by simp [zero]⟩
      add_mem' := fun {a b} ⟨ha, x, hx, zx, ex⟩ ⟨hb, y, hy, zy, ey⟩ => ⟨add_mem ha hb, x + y, add_mem hx hy,
        by rw [ts.proj_add x hx y hy, zx, zy, add_zero], by
        simp only at ex ey ⊢
        rw [ts.proj_add a ha b hb, smul_add]
        linear_combination ex + ey⟩ }
  have key := LamInfA_induction n S
    ((continuousOn_id.sub (continuousOn_proj ts)).preimage_isClosed_of_isClosed ts.closed (isClosed_image ts))
    (fun a ha => ⟨integralLevelSubring_le n ha, 0, zero_mem _, zero, by simp [ts.proj_id a ha]⟩)
    (fun N i hN cop a ha => by
      obtain ⟨b, mb, eb⟩ := exists_solveA hγ two (by omega : k + 1 ≤ N) cop ha
      refine ⟨(piece N i hN cop a ha).1, _, (piece N i hN cop b mb).1, (piece N i hN cop b mb).2, ?_⟩
      simp only [(piece N i hN cop a ha).2, sub_zero]
      exact eb)
  intro x hx z
  obtain ⟨-, y, hy, zy, ey⟩ := key x hx
  simp only [z, sub_zero] at ey
  exact ⟨y, hy, zy, ey⟩

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} {Y Q : Matrix d d (ExtendedRobbaInterval p)}

theorem star_eq (inv : Q * Y = 1) (g : PadicAbsoluteGaloisGroup₃ p) : star ρ g Y = star ρ g Y * Q * Y := by
  rw [Matrix.mul_assoc, inv, Matrix.mul_one]

theorem cocycle (inv : Q * Y = 1) (g g' : PadicAbsoluteGaloisGroup₃ p) :
    star ρ (g * g') Y * Q = (star ρ g' Y * Q).map (g • ·) * (star ρ g Y * Q) := by
  rw [star_mul', ← Matrix.mul_assoc, ← star_mul_left, ← star_eq inv]

theorem star_comm (fix : ∀ h ∈ (chi p).ker, star ρ h Y = Y) (g g' : PadicAbsoluteGaloisGroup₃ p) :
    star ρ (g * g') Y = star ρ (g' * g) Y := by
  have m : (g' * g)⁻¹ * (g * g') ∈ (chi p).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (chi p g), inv_mul_cancel]
  conv_rhs => rw [← fix _ m, ← star_mul', mul_inv_cancel_left]

theorem cocycle_mem (inv : Q * Y = 1) (fix : ∀ h ∈ (chi p).ker, star ρ h Y = Y) (g : PadicAbsoluteGaloisGroup₃ p) (i j : d) :
    (star ρ g Y * Q) i j ∈ LamInf p := mem_LamInf_iff.2 fun h hh => by
  have e := cocycle (ρ := ρ) inv h g
  rw [star_comm fix, star_mul', fix h hh, mul_eq_one_comm.1 inv, Matrix.mul_one] at e
  exact (congrFun (congrFun e i) j).symm

theorem map_star (f : ExtendedRobbaInterval p →ₐ[ℚ_[p]] ExtendedRobbaField p) (hf : ∀ (g : PadicAbsoluteGaloisGroup₃ p) b, f (g • b) = g • f b) (g : PadicAbsoluteGaloisGroup₃ p) :
    f.mapMatrix (star ρ g Y) =
      (MulSemiringAction.toRingHom _ _ g).mapMatrix (f.mapMatrix Y) * repIn (ExtendedRobbaField p) ρ g⁻¹ := by
  unfold star
  rw [map_mul]
  congr 1
  · ext i j; exact hf g _
  · ext i j; exact f.commutes _

theorem frob_comm (inv : Q * Y = 1) (g : PadicAbsoluteGaloisGroup₃ p) :
    (MulSemiringAction.toRingHom _ _ g).mapMatrix ((frob p).mapMatrix Y * (res p).mapMatrix Q) *
      (res p).mapMatrix (star ρ g Y * Q) =
    (frob p).mapMatrix (star ρ g Y * Q) * ((frob p).mapMatrix Y * (res p).mapMatrix Q) := by
  rw [← mul_assoc, ← map_mul (frob p).mapMatrix, ← star_eq inv, map_mul (res p).mapMatrix,
    map_star _ res_smul, map_star _ frob_smul, ← mul_assoc, ← mul_assoc, ← map_mul,
    mul_assoc _ _ (_ : Matrix d d (ExtendedRobbaField p)), mul_assoc ((frob p).mapMatrix Y), ← map_mul, inv, map_one, mul_one, mul_assoc]

theorem norm_map_sub_one {A : Type} [NormedCommRing A] [IsUltrametricDist A] (f : ExtendedRobbaInterval p →+* A)
    (hf : ∀ b, ‖f b‖ ≤ ‖b‖) (U : Matrix d d (ExtendedRobbaInterval p)) : ‖f.mapMatrix U - 1‖ ≤ ‖U - 1‖ := by
  rw [← map_one f.mapMatrix, ← map_sub]
  exact (mat_norm_le_iff (norm_nonneg _)).2 fun i j => (hf _).trans (mat_norm_entry_le _ i j)

end DeRhamLocal.DaggerAux
