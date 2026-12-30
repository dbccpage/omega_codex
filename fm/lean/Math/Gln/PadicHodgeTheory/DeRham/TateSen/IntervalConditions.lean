import Gln.PadicHodgeTheory.DeRham.TateSen.NormalizedTraces
import Gln.PadicHodgeTheory.DeRham.Invariants.AxSenTate
import Gln.PadicHodgeTheory.DeRham.TateSen.IntervalLevels

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

namespace TraceIAux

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

end TraceIAux

open TraceIAux

theorem exists_tateSen_robbaInterval {n k : ℕ} {γ : PadicAbsoluteGaloisGroup₃ p} (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (two : 2 ≤ k) (le : k + 2 ≤ n) :
    ∃ R : ExtendedRobbaInterval p → ExtendedRobbaInterval p, TateSen (LamInf p).toSubring (Lam p (n + 1)).toSubring
      (MulSemiringAction.toRingHom _ _ γ) R ((p : ℝ) ^ 3) ∧
      Solvable (LamInf p).toSubring (MulSemiringAction.toRingHom _ _ γ) R := by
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
  have ts : TateSen (LamInf p).toSubring (Lam p (n + 1)).toSubring
      (MulSemiringAction.toRingHom _ _ γ) R ((p : ℝ) ^ 3) :=
    { one_le := t₁.one_le
      closed := Subalgebra.isClosed_topologicalClosure _
      le := fun _ h => Lam_le_LamInf n h
      norm_map := norm_robbaIntervalMap _
      map_mem := smem
      proj_mem := fun x hx => mem_Lam.2 ⟨by rw [(hR x hx).1]; exact h₁.mem _ (res_and_frob_mem_cyclotomicLimit hx).1,
        by rw [(hR x hx).2]; exact h₂.mem _ (res_and_frob_mem_cyclotomicLimit hx).2⟩
      proj_id := fun a ha => robbaInterval_ext ((hR a (Lam_le_LamInf n ha)).1.trans (h₁.id _ ha.1))
        ((hR a (Lam_le_LamInf n ha)).2.trans (h₂.id _ ha.2))
      proj_add := fun x hx y hy => by
        have m := hR _ ((LamInf p).add_mem hx hy)
        refine robbaInterval_ext ?_ ?_
        · rw [m.1, map_add, map_add, (hR x hx).1, (hR y hy).1,
            h₁.add _ (res_and_frob_mem_cyclotomicLimit hx).1 _ (res_and_frob_mem_cyclotomicLimit hy).1]
        · rw [m.2, map_add, map_add, (hR x hx).2, (hR y hy).2,
            h₂.add _ (res_and_frob_mem_cyclotomicLimit hx).2 _ (res_and_frob_mem_cyclotomicLimit hy).2]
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
  refine ⟨R, ts, ?_⟩
  have zero : R 0 = 0 := ts.proj_id 0 (zero_mem _)
  have piece : ∀ N i, n ≤ N → ¬ p ∣ i → ∀ a ∈ Lam p (N + 1),
      CyclotomicTeichmullerInterval p (N + 3) ^ i * a ∈ LamInf p ∧ R (CyclotomicTeichmullerInterval p (N + 3) ^ i * a) = 0 := fun N i hN cop a ha => by
    have m : CyclotomicTeichmullerInterval p (N + 3) ^ i * a ∈ LamInf p := mul_mem (pow_mem (EI_mem_intervalLevelLimit _) _) (Lam_le_LamInf N ha)
    refine ⟨m, robbaInterval_ext ?_ ?_⟩
    · rw [(hR _ m).1, map_mul, map_pow, map_zero]
      exact h₁.zero (N + 1) i (by omega) cop _ ha.1
    · rw [(hR _ m).2, map_mul, map_pow, map_zero, frob_cyclotomicTeichmullerInterval]
      exact h₂.zero N i hN cop _ ha.2
  let S : AddSubmonoid (ExtendedRobbaInterval p) :=
    { carrier := (LamInf p : Set (ExtendedRobbaInterval p)) ∩ (fun b => b - R b) ⁻¹' {x | ∃ y ∈ LamInf p, R y = 0 ∧ γ • y - y = x}
      zero_mem' := ⟨zero_mem _, 0, zero_mem _, zero, by simp [zero]⟩
      add_mem' := fun {a b} ⟨ha, x, hx, zx, ex⟩ ⟨hb, y, hy, zy, ey⟩ => ⟨add_mem ha hb, x + y, add_mem hx hy,
        by rw [ts.proj_add x hx y hy, zx, zy, add_zero], by
        simp only at ex ey ⊢
        rw [ts.proj_add a ha b hb, smul_add]
        linear_combination ex + ey⟩ }
  have key := LamInf_induction n S
    ((continuousOn_id.sub (continuousOn_proj ts)).preimage_isClosed_of_isClosed ts.closed (isClosed_image ts))
    (fun a ha => ⟨Lam_le_LamInf n ha, 0, zero_mem _, zero, by simp [ts.proj_id a ha]⟩)
    (fun N i hN cop a ha => by
      obtain ⟨b, mb, eb⟩ := exists_solve hγ two (by omega : k + 1 ≤ N) cop ha
      refine ⟨(piece N i hN cop a ha).1, _, (piece N i hN cop b mb).1, (piece N i hN cop b mb).2, ?_⟩
      simp only [(piece N i hN cop a ha).2, sub_zero]
      exact eb)
  intro x hx z
  obtain ⟨-, y, hy, zy, ey⟩ := key x hx
  simp only [z, sub_zero] at ey
  exact ⟨y, hy, zy, ey⟩

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}

theorem exists_overconvergent (cont : Continuous ρ) : ∃ (n : ℕ) (Y Q : Matrix d d (ExtendedRobbaInterval p)), Q * Y = 1 ∧
    (∀ h ∈ (chi p).ker, star ρ h Y = Y) ∧ (∀ g i j, (star ρ g Y * Q) i j ∈ Lam p (n + 1)) ∧
    ∀ i j, (Y.map (frob p) * Q.map (res p)) i j ∈ CyclotomicLayerField₂ p (n + 2) := by
  obtain ⟨Y₀, Q₀, inv₀, fix₀⟩ := exists_invariant_basis cont
  have c₀ : Continuous fun g => ((p : ℝ) ^ 3) ^ 4 * ‖star ρ g Y₀ * Q₀ - 1‖ :=
    continuous_const.mul (((continuous_star cont Y₀).mul continuous_const).sub continuous_const).norm
  have nb : {g | ((p : ℝ) ^ 3) ^ 4 * ‖star ρ g Y₀ * Q₀ - 1‖ < 1 / 2} ∈ nhds (1 : PadicAbsoluteGaloisGroup₃ p) :=
    (isOpen_lt c₀ continuous_const).mem_nhds (by
      simp [star_one', mul_eq_one_comm.1 inv₀])
  obtain ⟨γ, near, k, two, hγ⟩ := exists_norm_cyclotomicCharSubOne_eq_pow nb 2
  obtain ⟨R, ts, solve⟩ := exists_tateSen_robbaInterval hγ two le_rfl
  have tm := ts.matrix (d := d)
  obtain ⟨M, mM, M', -, -, e, mV, nV⟩ := @TateSen.exists_descent _ _ _ _ _ _ _ _ matComplete tm solve.matrix
    mat_norm_one_le (star ρ γ Y₀ * Q₀) (cocycle_mem inv₀ fix₀ γ) (le_of_lt near)
  have inv : Q₀ * M' * (M * Y₀) = 1 := by rw [mul_assoc, ← mul_assoc M', e, one_mul, inv₀]
  have fix : ∀ h ∈ (chi p).ker, star ρ h (M * Y₀) = M * Y₀ := fun h hh => by
    rw [star_mul_left, fix₀ h hh]
    congr 1
    ext i j
    exact mem_LamInf_iff.1 (mM i j) h hh
  have eV : (MulSemiringAction.toRingHom _ _ γ).mapMatrix M * (star ρ γ Y₀ * Q₀) * M' =
      star ρ γ (M * Y₀) * (Q₀ * M') := by
    rw [star_mul_left]
    simp only [mul_assoc]
    rfl
  rw [eV] at mV nV
  generalize M * Y₀ = Y at inv fix mV nV
  generalize Q₀ * M' = Q at inv mV nV
  have c0 : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
  refine ⟨k + 2, Y, Q, inv, fix, fun g => ?_, ?_⟩
  · refine tm.mem_of_eq (cocycle_mem inv fix g) mV
      (V₂ := (MulSemiringAction.toRingHom _ _ g).mapMatrix (star ρ γ Y * Q))
      (fun i j => smul_mem_Lam g (mV i j)) nV
      ((mul_le_mul_of_nonneg_left (norm_map_sub_one _ (fun b => (norm_robbaIntervalMap _ b).le) _) c0).trans_lt nV) ?_
    exact (cocycle inv γ g).symm.trans (by rw [star_comm fix]; exact cocycle inv g γ)
  · obtain ⟨R₁, h₁⟩ := exists_isTrace (p := p) (k + 3)
    refine ((h₁.tateSen hγ two (by omega)).matrix (d := d)).mem_of_eq ?_ ?_ ?_ ?_ ?_ (frob_comm (ρ := ρ) inv γ)
    · refine fun i j => mem_cyclotomicLimit_iff_fixed.2 fun h hh => ?_
      have e := frob_comm (ρ := ρ) inv h
      rw [fix h hh, mul_eq_one_comm.1 inv, map_one, map_one, mul_one, one_mul] at e
      exact congrFun (congrFun e i) j
    · exact fun i j => (mV i j).1
    · exact fun i j => cyclotomicLevel_le_succ _ (mV i j).2
    · exact (mul_le_mul_of_nonneg_left
        (norm_map_sub_one (res p).toRingHom (fun b => le_max_left _ _) _) c0).trans_lt nV
    · exact (mul_le_mul_of_nonneg_left
        (norm_map_sub_one (frob p).toRingHom (fun b => le_max_right _ _) _) c0).trans_lt nV

end DeRhamLocal
