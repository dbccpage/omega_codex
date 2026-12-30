import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.CosetCount
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.LeviReduction
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.Lattices.Flags.FlagAdaptedLatticeBasis
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.TransversalCommutation
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace SimpleReflectionElementaryMatrix
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open ResidueFieldSmallEntries ConjugateLatticeStabilizer UpperLowerUnipotentMembership
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem adjacentTransposition_symm (i : ℕ) : (adjacentTransposition i).symm = adjacentTransposition i := by
  unfold adjacentTransposition; split_ifs
  · exact Equiv.symm_swap _ _
  · rfl

theorem adjacentTransposition_mul_self₂ (i : ℕ) : adjacentTransposition i * adjacentTransposition i = 1 := by
  unfold adjacentTransposition; split_ifs
  · exact Equiv.swap_mul_self _ _
  · rfl

theorem localPermutationMatrix_val_apply (σ : Equiv.Perm Ixh) (a b : Ixh) :
    (localPermutationMatrix₂ u σ).val a b = if a = σ b then 1 else 0 := by
  simp [localPermutationMatrix₂, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.Perm.inv_def]
  have e : (σ.symm a = b) ↔ (a = σ b) := Equiv.symm_apply_eq _
  simp only [e]

theorem localPermutationMatrix_mul_val_apply (σ : Equiv.Perm Ixh) (X : LocalGL₃ u) (a b : Ixh) :
    (localPermutationMatrix₂ u σ * X).val a b = X.val (σ.symm a) b := by
  simp [localPermutationMatrix₂, Units.val_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, Equiv.Perm.inv_def]

theorem s_sq (i : ℕ) : localPermutationMatrix₂ u (adjacentTransposition i) * localPermutationMatrix₂ u (adjacentTransposition i) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [localPermutationMatrix_mul_val_apply, localPermutationMatrix_val_apply, adjacentTransposition_symm, Units.val_one, Matrix.one_apply]
  simp only [(adjacentTransposition i).injective.eq_iff]

theorem s_inv (i : ℕ) : (localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ = localPermutationMatrix₂ u (adjacentTransposition i) := inv_eq_of_mul_eq_one_right (s_sq i)

theorem permMatrix_mul_mul_permMatrix_apply (σ : Equiv.Perm Ixh) (X : LocalGL₃ u) (a b : Ixh) :
    (localPermutationMatrix₂ u σ * X * localPermutationMatrix₂ u σ).val a b = X.val (σ.symm a) (σ b) := LeviRepresentativeEntries.permMatrix_mul_mul_permMatrix_val σ X a b

section cell
variable {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r)
include h1 h2

theorem adjacentTransposition_val₄ (x : Ixh) : (adjacentTransposition i x).val = if x.val + 1 = i then i else if x.val = i then i - 1 else x.val := by
  unfold adjacentTransposition; rw [dif_pos ⟨h1, h2⟩]
  split_ifs with ha hb
  · have : x = ⟨i - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [this, Equiv.swap_apply_left]
  · have : x = ⟨i, h2⟩ := Fin.ext hb
    rw [this, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne (fun e => ha (by rw [e]; simp; omega)) (fun e => hb (by rw [e]))]

omit h1 h2 in
theorem memI (hd : DegOne u l) (k : LocalGL₃ u) : k ∈ IwH u l hl ↔
    k ∈ KLf u ∧ ∀ x y : Ixh, y.val < x.val → Valued.v (k.val x y) < 1 := by
  rw [IwH, mem_parahoricSubgroup₃ hd]
  refine and_congr_right fun _ => ⟨fun h x y hxy => h x.val ⟨by omega, x.2⟩ x y hxy le_rfl,
    fun h b _ x y hy hx => h x y (by omega)⟩

theorem mem_parahoricSubgroup_indicesExcept_iff (hd : DegOne u l) (k : LocalGL₃ u) : k ∈ ParahoricSubgroup u l hl (indicesExcept i) ↔
    k ∈ KLf u ∧ ∀ x y : Ixh, y.val < x.val → ¬ (x.val = i ∧ y.val + 1 = i) → Valued.v (k.val x y) < 1 := by
  rw [mem_parahoricSubgroup₃ hd]
  refine and_congr_right fun _ => ⟨fun h x y hxy hn => ?_, fun h b hb x y hy hx => ?_⟩
  · by_cases hx : x.val = i
    · exact h (y.val + 1) ⟨by omega, by omega, by omega⟩ x y (by omega) (by omega)
    · exact h x.val ⟨by omega, x.2, hx⟩ x y hxy le_rfl
  · obtain ⟨hb1, hb2, hb3⟩ := hb
    exact h x y (by omega) (by omega)

omit h1 h2 in
theorem I_le_P (hd : DegOne u l) : IwH u l hl ≤ ParahoricSubgroup u l hl (indicesExcept i) := fun k hk => by
  rw [mem_parahoricSubgroup₃ hd]; rw [IwH, mem_parahoricSubgroup₃ hd] at hk
  exact ⟨hk.1, fun b hb => hk.2 b ⟨hb.1, hb.2.1⟩⟩

omit h1 h2 in
theorem le_K (hd : DegOne u l) (S : Set ℕ) : ParahoricSubgroup u l hl S ≤ MxH u l hl := fun k hk => by
  rw [MxH, mem_parahoricSubgroup₃ hd]; exact ⟨((mem_parahoricSubgroup₃ hd S k).1 hk).1, fun b hb => absurd hb (Set.notMem_empty b)⟩

omit h1 h2 in
theorem inK (hd : DegOne u l) {S : Set ℕ} {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl S) : k ∈ KLf u :=
  ((mem_parahoricSubgroup₃ hd S k).1 hk).1

theorem s_mem (hd : DegOne u l) : localPermutationMatrix₂ u (adjacentTransposition i) ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  have hint : ∀ x y : Ixh, Valued.v ((localPermutationMatrix₂ u (adjacentTransposition i)).val x y) ≤ 1 := fun x y => by
    rw [localPermutationMatrix_val_apply]; split_ifs <;> simp
  refine (mem_parahoricSubgroup_indicesExcept_iff h1 h2 hd _).2 ⟨UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨hint, fun x y => ?_⟩, fun x y hxy hn => ?_⟩
  · have := hint x y; rwa [← s_inv] at this
  · rw [localPermutationMatrix_val_apply, if_neg]
    · simp
    · intro e; have := adjacentTransposition_val₄ h1 h2 y; rw [← e] at this; split_ifs at this <;> omega

theorem s_not (hd : DegOne u l) : localPermutationMatrix₂ u (adjacentTransposition i) ∉ IwH u l hl := by
  intro h
  have := ((memI hd _).1 h).2 ⟨i, h2⟩ ⟨i - 1, by omega⟩ (by simp; omega)
  rw [localPermutationMatrix_val_apply, if_pos] at this
  · simp at this
  · apply Fin.ext; rw [adjacentTransposition_val₄ h1 h2]; simp; omega

omit h1 h2 in
open Classical in
def ue (i : ℕ) (c : DefiniteUnitaryGroup.Ew E u) : LocalGL₃ u := upU i (fun x => if Mid x then c else 0)

theorem ue_val_apply (c : DefiniteUnitaryGroup.Ew E u) (a b : Ixh) :
    (ue i c).val a b = (if a = b then 1 else 0) + (if a.val + 1 = i ∧ b.val = i then c else 0) := by
  rw [ue, UpperLowerUnipotentMembership.upperBlockUnipotent_val, Matrix.add_apply, Matrix.one_apply]
  congr 1
  unfold cutMatrix; rw [Matrix.of_apply]
  by_cases h : a.val + 1 = i ∧ b.val = i
  · rw [dif_pos ⟨by omega, by omega⟩, if_pos h]; exact if_pos (by exact h)
  · rw [if_neg h]; split_ifs
    · exact if_neg (fun hm => h hm)
    · rfl

omit h1 h2 in
theorem elementary_mem_parahoric (hd : DegOne u l) {c : DefiniteUnitaryGroup.Ew E u} (hc : Valued.v c ≤ 1) (S : Set ℕ) : ue i c ∈ ParahoricSubgroup u l hl S :=
  upperBlockUnipotent_mem_parahoric hd S (fun p => by split_ifs; exacts [hc, by simp])

theorem elementary_mul_val_apply (c : DefiniteUnitaryGroup.Ew E u) (X : LocalGL₃ u) (a b : Ixh) :
    (ue i c * X).val a b = X.val a b + (if a.val + 1 = i then c * X.val ⟨i, h2⟩ b else 0) := by
  rw [Units.val_mul, Matrix.mul_apply]
  simp only [ue_val_apply h1 h2, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  congr 1
  rw [Finset.sum_eq_single ⟨i, h2⟩]
  · by_cases h : a.val + 1 = i
    · rw [if_pos ⟨h, rfl⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.1), if_neg h]
  · intro z _ hz; rw [if_neg]; intro h; exact hz (Fin.ext h.2)
  · simp

theorem elementary_inv_eq_neg (c : DefiniteUnitaryGroup.Ew E u) : (ue i c)⁻¹ = ue i (-c) := by
  refine inv_eq_of_mul_eq_one_right (Units.ext (Matrix.ext fun a b => ?_))
  rw [elementary_mul_val_apply h1 h2, ue_val_apply h1 h2, ue_val_apply h1 h2, Units.val_one, Matrix.one_apply]
  have hi : ¬ ((⟨i, h2⟩ : Ixh).val + 1 = i ∧ b.val = i) := fun h => by simp at h
  rw [if_neg hi, add_zero]
  split_ifs <;> simp_all [Fin.ext_iff]

omit h1 h2 in
theorem diag_unit (hd : DegOne u l) {k : LocalGL₃ u} (hk : k ∈ IwH u l hl) (x : Ixh) : Valued.v (k.val x x) = 1 := by
  have hk' : k⁻¹ ∈ IwH u l hl := inv_mem hk
  have hK := inK hd hk; have hK' := inK hd hk'
  have e : ∑ z, k.val x z * (k⁻¹).val z x = 1 := by
    have := congrArg (fun M => M x x) (Units.mul_inv k)
    simpa [Matrix.mul_apply] using this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at e
  have hs : Valued.v (∑ z ∈ Finset.univ.erase x, k.val x z * (k⁻¹).val z x) < 1 := by
    refine valued_sum_lt_one fun z hz => ?_
    have hzx : z ≠ x := Finset.ne_of_mem_erase hz
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hzx) with h | h
    · exact valued_mul_lt_one_of_lt_of_le (((memI hd k).1 hk).2 x z h) (valued_entry_le_one_of_mem_maximalCompact hK' z x)
    · exact valued_mul_lt_one_of_le_of_lt (valued_entry_le_one_of_mem_maximalCompact hK x z) (((memI hd _).1 hk').2 z x h)
  refine le_antisymm (valued_entry_le_one_of_mem_maximalCompact hK x x) (not_lt.1 fun hlt => ?_)
  have h3 : Valued.v (k.val x x * (k⁻¹).val x x) < 1 := valued_mul_lt_one_of_lt_of_le hlt (valued_entry_le_one_of_mem_maximalCompact hK' x x)
  have := valued_add_lt_one₃ h3 hs
  rw [e] at this; simp at this

end cell

end SimpleReflectionElementaryMatrix
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace SimpleReflectionBruhat
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open ResidueFieldSmallEntries ConjugateLatticeStabilizer UpperLowerUnipotentMembership SimpleReflectionElementaryMatrix
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

section cell
variable {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r)
include h1 h2

theorem conj_s (X : LocalGL₃ u) (a b : Ixh) :
    (localPermutationMatrix₂ u (adjacentTransposition i) * X * localPermutationMatrix₂ u (adjacentTransposition i)).val a b = X.val (adjacentTransposition i a) (adjacentTransposition i b) := by
  rw [permMatrix_mul_mul_permMatrix_apply, adjacentTransposition_symm]

omit h1 h2 in
theorem valued_natCast_le_one₂ (n : ℕ) : Valued.v ((n : ℕ) : DefiniteUnitaryGroup.Ew E u) ≤ 1 := IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat n

theorem reflection_conj_ue_inv_mul_mem_iwahori (hd : DegOne u l) (k : LocalGL₃ u) (hk : k ∈ IwH u l hl) :
    ∃ N : Fin l, (localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * ((ue i ((N.val : ℕ) : DefiniteUnitaryGroup.Ew E u))⁻¹ * k) * localPermutationMatrix₂ u (adjacentTransposition i) ∈ IwH u l hl := by
  have hK := inK hd hk
  have hw := diag_unit hd hk ⟨i, h2⟩
  have hw0 : k.val ⟨i, h2⟩ ⟨i, h2⟩ ≠ 0 := fun e => by rw [e] at hw; simp at hw
  obtain ⟨N, hN⟩ := rep hd (k.val ⟨i - 1, by omega⟩ ⟨i, h2⟩ / k.val ⟨i, h2⟩ ⟨i, h2⟩)
    (by rw [map_div₀, hw, div_one]; exact valued_entry_le_one_of_mem_maximalCompact hK _ _)
  refine ⟨N, ?_⟩
  have hsK := inK hd (s_mem (hl := hl) h1 h2 hd)
  rw [s_inv]
  refine (memI hd _).2 ⟨?_, fun x y hxy => ?_⟩
  · exact (KLf u).mul_mem ((KLf u).mul_mem hsK ((KLf u).mul_mem
      ((KLf u).inv_mem (inK hd (elementary_mem_parahoric (hl := hl) hd (valued_natCast_le_one₂ _) ∅))) hK)) hsK
  · rw [conj_s h1 h2, elementary_inv_eq_neg h1 h2, elementary_mul_val_apply h1 h2]
    have hkl := ((memI hd k).1 hk).2
    have hx := adjacentTransposition_val₄ h1 h2 x; have hy := adjacentTransposition_val₄ h1 h2 y
    by_cases hp : x.val = i ∧ y.val + 1 = i
    · have ex : adjacentTransposition i x = ⟨i - 1, by omega⟩ := Fin.ext (by rw [hx]; split_ifs <;> simp <;> omega)
      have ey : adjacentTransposition i y = ⟨i, h2⟩ := Fin.ext (by rw [hy]; split_ifs <;> simp <;> omega)
      rw [ex, ey, if_pos (show i - 1 + 1 = i by omega)]
      have e : k.val ⟨i - 1, by omega⟩ ⟨i, h2⟩ + -((N.val : ℕ) : DefiniteUnitaryGroup.Ew E u) * k.val ⟨i, h2⟩ ⟨i, h2⟩ =
          k.val ⟨i, h2⟩ ⟨i, h2⟩ * (k.val ⟨i - 1, by omega⟩ ⟨i, h2⟩ / k.val ⟨i, h2⟩ ⟨i, h2⟩ - ((N.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) := by
        field_simp; ring
      rw [e, map_mul, hw, one_mul]; exact hN
    · have hlt : (adjacentTransposition i y).val < (adjacentTransposition i x).val := by rw [hx, hy]; split_ifs <;> omega
      refine valued_add_lt_one₃ (hkl _ _ hlt) ?_
      split_ifs with hc
      · refine valued_mul_lt_one_of_le_of_lt (by rw [Valuation.map_neg]; exact valued_natCast_le_one₂ _) (hkl _ _ ?_)
        show (adjacentTransposition i y).val < i; omega
      · simp

theorem bruhat (hd : DegOne u l) (p : LocalGL₃ u) (hp : p ∈ ParahoricSubgroup u l hl (indicesExcept i)) (hpI : p ∉ IwH u l hl) :
    ∃ k ∈ IwH u l hl, ∃ q ∈ IwH u l hl, p = k * localPermutationMatrix₂ u (adjacentTransposition i) * q := by
  have hK := inK hd hp
  have hpl := ((mem_parahoricSubgroup_indicesExcept_iff h1 h2 hd p).1 hp).2
  have hw : Valued.v (p.val ⟨i, h2⟩ ⟨i - 1, by omega⟩) = 1 := by
    refine le_antisymm (valued_entry_le_one_of_mem_maximalCompact hK _ _) (not_lt.1 fun hlt => hpI ((memI hd p).2 ⟨hK, fun x y hxy => ?_⟩))
    by_cases hxy' : x.val = i ∧ y.val + 1 = i
    · have ex : x = ⟨i, h2⟩ := Fin.ext hxy'.1
      have ey : y = ⟨i - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [ex, ey]; exact hlt
    · exact hpl x y hxy hxy'
  have hw0 : p.val ⟨i, h2⟩ ⟨i - 1, by omega⟩ ≠ 0 := fun e => by rw [e] at hw; simp at hw
  set c := p.val ⟨i - 1, by omega⟩ ⟨i - 1, by omega⟩ / p.val ⟨i, h2⟩ ⟨i - 1, by omega⟩ with hc
  have hcv : Valued.v c ≤ 1 := by rw [hc, map_div₀, hw, div_one]; exact valued_entry_le_one_of_mem_maximalCompact hK _ _
  have hk1 : ue i (-c) ∈ IwH u l hl := elementary_mem_parahoric hd (by rwa [Valuation.map_neg]) _
  refine ⟨(ue i (-c))⁻¹, inv_mem hk1, localPermutationMatrix₂ u (adjacentTransposition i) * (ue i (-c) * p), ?_, ?_⟩
  · refine (memI hd _).2 ⟨(KLf u).mul_mem (inK hd (s_mem (hl := hl) h1 h2 hd)) ((KLf u).mul_mem (inK hd hk1) hK),
      fun x y hxy => ?_⟩
    rw [localPermutationMatrix_mul_val_apply, adjacentTransposition_symm, elementary_mul_val_apply h1 h2]
    have hx := adjacentTransposition_val₄ h1 h2 x
    by_cases hxi : x.val = i
    · have ex : adjacentTransposition i x = ⟨i - 1, by omega⟩ := Fin.ext (by rw [hx]; split_ifs <;> simp <;> omega)
      rw [ex, if_pos (show i - 1 + 1 = i by omega)]
      by_cases hy : y.val + 1 = i
      · have ey : y = ⟨i - 1, by omega⟩ := Fin.ext (by simp; omega)
        have e0 : p.val ⟨i - 1, by omega⟩ ⟨i - 1, by omega⟩ + -c * p.val ⟨i, h2⟩ ⟨i - 1, by omega⟩ = 0 := by
          rw [hc]; field_simp; ring
        rw [ey, e0]; simp
      · exact valued_add_lt_one₃ (hpl _ _ (by simp; omega) (by simp; omega))
          (valued_mul_lt_one_of_le_of_lt (by rw [Valuation.map_neg]; exact hcv) (hpl _ _ (by simp; omega) (by simp; omega)))
    · have hlt : y.val < (adjacentTransposition i x).val := by rw [hx]; split_ifs <;> omega
      have hn : ¬ ((adjacentTransposition i x).val = i ∧ y.val + 1 = i) := by rw [hx]; split_ifs <;> omega
      refine valued_add_lt_one₃ (hpl _ _ hlt hn) ?_
      split_ifs with hc'
      · exfalso; rw [hx] at hc'; split_ifs at hc' <;> omega
      · simp
  · rw [mul_assoc, ← mul_assoc (localPermutationMatrix₂ u (adjacentTransposition i)) (localPermutationMatrix₂ u (adjacentTransposition i)), s_sq, one_mul, inv_mul_cancel_left]

theorem injT (hd : DegOne u l) (c c' : Fin l)
    (h : (localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * ((ue i ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u))⁻¹ * ue i ((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) * localPermutationMatrix₂ u (adjacentTransposition i)
      ∈ IwH u l hl) : c = c' := by
  have := ((memI hd _).1 h).2 ⟨i, h2⟩ ⟨i - 1, by omega⟩ (by simp; omega)
  have ex : adjacentTransposition i ⟨i, h2⟩ = ⟨i - 1, by omega⟩ := Fin.ext (by rw [adjacentTransposition_val₄ h1 h2]; simp only [Fin.val_mk]; split_ifs <;> omega)
  have ey : adjacentTransposition i ⟨i - 1, by omega⟩ = ⟨i, h2⟩ := Fin.ext (by rw [adjacentTransposition_val₄ h1 h2]; simp only [Fin.val_mk]; split_ifs <;> omega)
  rw [s_inv, conj_s h1 h2, ex, ey, elementary_inv_eq_neg h1 h2, elementary_mul_val_apply h1 h2, if_pos (show i - 1 + 1 = i by omega),
    ue_val_apply h1 h2, ue_val_apply h1 h2, if_neg (fun e => by simp [Fin.ext_iff] at e; omega), if_pos ⟨by simp; omega, rfl⟩,
    if_pos rfl, if_neg (fun e => by simp at e)] at this
  have e2 : Valued.v (((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u) - ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) < 1 := by
    convert this using 2; ring
  exact Fin.ext (nat_eq hd c.2 c'.2 (by rw [Valuation.map_sub_swap]; exact e2))

end cell

end SimpleReflectionBruhat
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace DoubleCosetAveraging
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open ResidueFieldSmallEntries ConjugateLatticeStabilizer UpperLowerUnipotentMembership DoubleCosetRepresentatives₃ SimpleReflectionElementaryMatrix SimpleReflectionBruhat

theorem doubleCosetOperator_sub {G A : Type} [Group G] [AddCommGroup A] (H₁ H₂ : Subgroup G) (g : G)
    (hfin : (MulAction.orbit H₁ (g : G ⧸ H₂)).Finite) (f₁ f₂ : G → A) (x : G) :
    doubleCosetOperator₄ H₁ H₂ g (f₁ - f₂) x = doubleCosetOperator₄ H₁ H₂ g f₁ x - doubleCosetOperator₄ H₁ H₂ g f₂ x := by
  unfold doubleCosetOperator₄
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_sub_distrib]
  rfl

variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

variable (u) in
def parahoricCosetRep (l i : ℕ) : Option (Fin l) → LocalGL₃ u
  | none => 1
  | some c => ue i ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) * localPermutationMatrix₂ u (adjacentTransposition i)

section cell
variable {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r)
include h1 h2

theorem reps (hd : DegOne u l) : Reps (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) (parahoricCosetRep u l i) where
  mem o := by
    cases o with
    | none => exact one_mem _
    | some c => exact mul_mem (I_le_P hd (elementary_mem_parahoric hd (valued_natCast_le_one₂ _) _)) (s_mem h1 h2 hd)
  inj o o' h := by
    have hsI := s_not (hl := hl) h1 h2 hd
    have hu : ∀ c : Fin l, ue i ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) ∈ IwH u l hl := fun c => elementary_mem_parahoric hd (valued_natCast_le_one₂ _) _
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some c' =>
        exfalso; apply hsI
        have := mul_mem (inv_mem (hu c')) h
        simpa [parahoricCosetRep] using this
    | some c =>
      cases o' with
      | none =>
        exfalso; apply hsI
        have := mul_mem (inv_mem (hu c)) (inv_mem h)
        simpa [parahoricCosetRep] using this
      | some c' =>
        have e : (parahoricCosetRep u l i (some c))⁻¹ * parahoricCosetRep u l i (some c') = (localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ *
            ((ue i ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u))⁻¹ * ue i ((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) * localPermutationMatrix₂ u (adjacentTransposition i) := by
          simp only [parahoricCosetRep]; group
        rw [e] at h
        rw [injT h1 h2 hd c c' h]
  surj p hp := by
    by_cases hpI : p ∈ IwH u l hl
    · exact ⟨none, by simpa [parahoricCosetRep] using hpI⟩
    · obtain ⟨k, hk, q, hq, rfl⟩ := bruhat h1 h2 hd p hp hpI
      obtain ⟨N, hN⟩ := reflection_conj_ue_inv_mul_mem_iwahori h1 h2 hd k hk
      refine ⟨some N, ?_⟩
      have e : (parahoricCosetRep u l i (some N))⁻¹ * (k * localPermutationMatrix₂ u (adjacentTransposition i) * q) = ((localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ *
          ((ue i ((N.val : ℕ) : DefiniteUnitaryGroup.Ew E u))⁻¹ * k) * localPermutationMatrix₂ u (adjacentTransposition i)) * q := by
        simp only [parahoricCosetRep]; group
      rw [e]; exact mul_mem hN hq

theorem opS_eq_sum (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f)
    (x : LocalGL₃ u) : opS u l hl i f x = ∑ c : Fin l, f (x * (ue i ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) * localPermutationMatrix₂ u (adjacentTransposition i))) :=
  ConjugateLatticeStabilizer.doubleCosetOperator_eq_sum_representatives (IwH u l hl) (localPermutationMatrix₂ u (adjacentTransposition i)) (fun c : Fin l => ue i ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u))
    (fun c => elementary_mem_parahoric hd (valued_natCast_le_one₂ _) _) (fun N N' h => injT h1 h2 hd N N' h) (fun k hk => reflection_conj_ue_inv_mul_mem_iwahori h1 h2 hd k hk) f hf x

theorem avR (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f)
    (x : LocalGL₃ u) : doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) 1 f x = ∑ o, f (x * parahoricCosetRep u l i o) :=
  doubleCosetOperator_eq_sum_representatives₂ _ _ 1 (parahoricCosetRep u l i) (fun o => ⟨parahoricCosetRep u l i o, (reps h1 h2 hd).mem o, by rw [mul_one]⟩) (reps h1 h2 hd).inj
    (fun k hk => by rw [mul_one]; exact (reps h1 h2 hd).surj k hk) f hf x

theorem doubleCosetOperator_parahoric_one_eq_add_opS (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f)
    (x : LocalGL₃ u) : doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) 1 f x = f x + opS u l hl i f x := by
  rw [avR h1 h2 hd f hf, Fintype.sum_option, opS_eq_sum h1 h2 hd f hf]
  simp [parahoricCosetRep]

theorem doubleCosetOperator_parahoric_one_eq_succ_smul (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (ParahoricSubgroup u l hl (indicesExcept i)) f)
    (x : LocalGL₃ u) : doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) 1 f x = (l + 1) • f x := by
  rw [avR h1 h2 hd f (fun y k hk => hf y k (I_le_P hd hk))]
  rw [Finset.sum_congr rfl fun o _ => hf x _ ((reps h1 h2 hd).mem o), Finset.sum_const, Finset.card_univ,
    Fintype.card_option, Fintype.card_fin]

end cell

end DoubleCosetAveraging
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace CocharacterEmbeddingCommute
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

def emb (i : ℕ) (M : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)) : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u) :=
  Matrix.of fun a b =>
    if a.val + 1 = i then (if b.val + 1 = i then M 0 0 else if b.val = i then M 0 1 else 0)
    else if a.val = i then (if b.val + 1 = i then M 1 0 else if b.val = i then M 1 1 else 0)
    else if a = b then 1 else 0

def pp {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) : Ixh := ⟨i - 1, by omega⟩
def qq {i : ℕ} (h2 : i < 2 * Rank.r) : Ixh := ⟨i, h2⟩

variable {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r)

include h1 h2 in
theorem emb_left (M : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)) (W : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (a b : Ixh) :
    (emb i M * W) a b = if a.val + 1 = i then M 0 0 * W (pp h1 h2) b + M 0 1 * W (qq h2) b
      else if a.val = i then M 1 0 * W (pp h1 h2) b + M 1 1 * W (qq h2) b else W a b := by
  have hpq : pp h1 h2 ≠ qq h2 := fun e => by have := congrArg Fin.val e; simp [pp, qq] at this; omega
  rw [Matrix.mul_apply]
  split_ifs with ha hb
  · rw [Fintype.sum_eq_add (pp h1 h2) (qq h2) hpq]
    · simp [emb, pp, qq, ha]; omega
    · intro c hc
      have h3 : ¬ c.val + 1 = i := fun e => hc.1 (Fin.ext (by simp [pp]; omega))
      have h4 : ¬ c.val = i := fun e => hc.2 (Fin.ext (by simp [qq]; omega))
      simp [emb, ha, h3, h4]
  · rw [Fintype.sum_eq_add (pp h1 h2) (qq h2) hpq]
    · simp [emb, pp, qq, hb]; omega
    · intro c hc
      have h3 : ¬ c.val + 1 = i := fun e => hc.1 (Fin.ext (by simp [pp]; omega))
      have h4 : ¬ c.val = i := fun e => hc.2 (Fin.ext (by simp [qq]; omega))
      simp [emb, ha, hb, h3, h4]
  · rw [Fintype.sum_eq_single a]
    · simp [emb, ha, hb]
    · intro c hc
      simp [emb, ha, hb, Ne.symm hc]

include h1 h2 in
theorem emb_right (M : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)) (W : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (a b : Ixh) :
    (W * emb i M) a b = if b.val + 1 = i then W a (pp h1 h2) * M 0 0 + W a (qq h2) * M 1 0
      else if b.val = i then W a (pp h1 h2) * M 0 1 + W a (qq h2) * M 1 1 else W a b := by
  have hpq : pp h1 h2 ≠ qq h2 := fun e => by have := congrArg Fin.val e; simp [pp, qq] at this; omega
  rw [Matrix.mul_apply]
  split_ifs with ha hb
  · rw [Fintype.sum_eq_add (pp h1 h2) (qq h2) hpq]
    · simp [emb, pp, qq, ha]; omega
    · intro c hc
      have h3 : ¬ c.val + 1 = i := fun e => hc.1 (Fin.ext (by simp [pp]; omega))
      have h4 : ¬ c.val = i := fun e => hc.2 (Fin.ext (by simp [qq]; omega))
      simp [emb, ha, h3, h4]; intro e; subst e; omega
  · rw [Fintype.sum_eq_add (pp h1 h2) (qq h2) hpq]
    · simp [emb, pp, qq, hb]; omega
    · intro c hc
      have h3 : ¬ c.val + 1 = i := fun e => hc.1 (Fin.ext (by simp [pp]; omega))
      have h4 : ¬ c.val = i := fun e => hc.2 (Fin.ext (by simp [qq]; omega))
      simp [emb, ha, hb, h3, h4]; intro e; subst e; omega
  · rw [Fintype.sum_eq_single b]
    · simp [emb, ha, hb]
    · intro c hc
      simp [emb, ha, hb, hc]


include h1 h2 in
theorem emb_mul (M N : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)) : emb i M * emb i N = emb i (M * N) := by
  have e1 : i - 1 + 1 = i := by omega
  have e2 : i - 1 ≠ i := by omega
  have e3 : i + 1 ≠ i := by omega
  refine Matrix.ext fun a b => ?_; rw [emb_left h1 h2]
  by_cases ha : a.val + 1 = i <;> by_cases ha' : a.val = i <;> by_cases hb : b.val + 1 = i <;>
    by_cases hb' : b.val = i <;> simp [emb, pp, qq, ha, ha', hb, hb', Matrix.mul_apply, Fin.sum_univ_two, e1, e2, e3] <;> omega

include h1 h2 in
theorem emb_one : emb i (1 : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)) = 1 := by
  refine Matrix.ext fun a b => ?_
  by_cases hab : a = b
  · subst hab; simp [emb]; split_ifs <;> simp_all <;> omega
  · have : a.val ≠ b.val := fun e => hab (Fin.ext e)
    rw [Matrix.one_apply_ne hab]; simp only [emb, Matrix.of_apply]
    split_ifs <;> simp_all <;> omega

variable (u) in
def mkB (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (M M' : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)) (h : M * M' = 1) : LocalGL₃ u :=
  ⟨emb i M, emb i M', by rw [emb_mul h1 h2, h, emb_one h1 h2], by rw [emb_mul h1 h2, mul_eq_one_comm.1 h, emb_one h1 h2]⟩

theorem mkB_val (M M' : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)) (h : M * M' = 1) : (mkB u h1 h2 M M' h).val = emb i M := rfl
theorem mkB_inv (M M' : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)) (h : M * M' = 1) :
    (mkB u h1 h2 M M' h)⁻¹ = mkB u h1 h2 M' M (mul_eq_one_comm.1 h) := rfl

include h1 h2 in
theorem elementary_val_eq_emb (c : DefiniteUnitaryGroup.Ew E u) : (SimpleReflectionElementaryMatrix.ue i c : LocalGL₃ u).val = emb i !![1, c; 0, 1] := by
  refine Matrix.ext fun a b => ?_; rw [SimpleReflectionElementaryMatrix.ue_val_apply (h1 := h1) (h2 := h2)]
  by_cases hab : a = b
  · subst hab; simp [emb]; split_ifs <;> simp_all <;> omega
  · have : a.val ≠ b.val := fun e => hab (Fin.ext e)
    simp only [emb, Matrix.of_apply, if_neg hab]
    split_ifs <;> simp_all <;> omega

include h1 h2 in
theorem s_emb : (localPermutationMatrix₂ u (adjacentTransposition i)).val = emb i !![0, 1; 1, 0] := by
  refine Matrix.ext fun a b => ?_
  rw [SimpleReflectionElementaryMatrix.localPermutationMatrix_val_apply]
  have hs := SimpleReflectionElementaryMatrix.adjacentTransposition_val₄ (h1 := h1) (h2 := h2) b
  have key : (a = adjacentTransposition i b) ↔ a.val = (if b.val + 1 = i then i else if b.val = i then i - 1 else b.val) := by
    rw [Fin.ext_iff, hs]
  simp only [emb, Matrix.of_apply]
  by_cases hk : a = adjacentTransposition i b
  · rw [if_pos hk]; have := key.1 hk
    split_ifs at this ⊢ <;> (try simp only [Fin.ext_iff] at *) <;> first | rfl | (exfalso; omega) | simp | omega
  · rw [if_neg hk]; have := fun h => hk (key.2 h)
    split_ifs at this ⊢ <;> (try simp only [Fin.ext_iff] at *) <;> first | rfl | (exact this (by omega)) | (exfalso; exact this (by omega)) | (exfalso; omega) | simp

theorem lam_apply (l : ℕ) (hl : l ≠ 0) (j : ℕ) (a b : Ixh) :
    (lam u l hl j).val a b = if a = b then (l : DefiniteUnitaryGroup.Ew E u) ^ (if a.val < j then (1 : ℤ) else 0) else 0 := by
  show Matrix.diagonal _ a b = _
  rw [Matrix.diagonal_apply]

include h1 h2 in
theorem lam_emb (l : ℕ) (hl : l ≠ 0) :
    (lam u l hl i).val = (lam u l hl (i - 1)).val * emb i !![(l : DefiniteUnitaryGroup.Ew E u), 0; 0, 1] := by
  show Matrix.diagonal _ = Matrix.diagonal _ * _
  refine Matrix.ext fun a b => ?_
  rw [Matrix.diagonal_mul]
  simp only [Matrix.diagonal_apply, emb, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

include h1 h2 in
theorem lam_emb' (l : ℕ) (hl : l ≠ 0) :
    (lam u l hl (i + 1)).val = (lam u l hl (i - 1)).val * emb i !![(l : DefiniteUnitaryGroup.Ew E u), 0; 0, (l : DefiniteUnitaryGroup.Ew E u)] := by
  show Matrix.diagonal _ = Matrix.diagonal _ * _
  refine Matrix.ext fun a b => ?_
  rw [Matrix.diagonal_mul]
  simp only [Matrix.diagonal_apply, emb, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

include h1 h2 in
theorem lam_comm (l : ℕ) (hl : l ≠ 0) (M : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)) :
    (lam u l hl (i - 1)).val * emb i M = emb i M * (lam u l hl (i - 1)).val := by
  show Matrix.diagonal _ * _ = _ * Matrix.diagonal _
  refine Matrix.ext fun a b => ?_; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [emb, Matrix.of_apply]
  split_ifs <;> simp_all <;> omega

end CocharacterEmbeddingCommute
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace UnitriangularBlockNormalizer
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open CocharacterEmbeddingCommute UnitaryCusps.TransversalOperatorCommutation
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

variable (u l hl) in
abbrev UnitriangularZeroAtEntry (i : ℕ) : Subgroup (LocalGL₃ u) := IwH u l hl ⊓ CutUnitriangular u (indicesExcept i)

variable {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r)

theorem emb_int {M : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)} (hM : ∀ x y, Valued.v (M x y) ≤ 1) (a b : Ixh) :
    Valued.v (emb i M a b) ≤ 1 := by
  simp only [emb, Matrix.of_apply]; split_ifs <;> simp [hM]

include h1 h2 in
theorem mkB_mem_KLf {M M' : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)} (h : M * M' = 1) (hM : ∀ x y, Valued.v (M x y) ≤ 1)
    (hM' : ∀ x y, Valued.v (M' x y) ≤ 1) : mkB u h1 h2 M M' h ∈ KLf u :=
  UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨fun a b => emb_int hM a b, fun a b => emb_int hM' a b⟩

include h1 h2 in
theorem mkB_mem_iwahori (hd : DegOne u l) {M M' : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)} (h : M * M' = 1)
    (hM : ∀ x y, Valued.v (M x y) ≤ 1) (hM' : ∀ x y, Valued.v (M' x y) ≤ 1) (h10 : Valued.v (M 1 0) < 1) :
    mkB u h1 h2 M M' h ∈ IwH u l hl := by
  refine (SimpleReflectionElementaryMatrix.memI hd _).2 ⟨mkB_mem_KLf h1 h2 h hM hM', fun a b hab => ?_⟩
  rw [mkB_val]; simp only [emb, Matrix.of_apply]
  split_ifs <;> first | (subst_vars; exact (lt_irrefl _ hab).elim) | exact h10 | simp | (exfalso; omega)

include h1 h2 in
theorem nrm (hd : DegOne u l) {M M' : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)} (h : M * M' = 1)
    (hM : ∀ x y, Valued.v (M x y) ≤ 1) (hM' : ∀ x y, Valued.v (M' x y) ≤ 1) (w : LocalGL₃ u) (hw : w ∈ UnitriangularZeroAtEntry u l hl i) :
    mkB u h1 h2 M M' h * w * (mkB u h1 h2 M M' h)⁻¹ ∈ UnitriangularZeroAtEntry u l hl i := by
  obtain ⟨hwI, hup, hdg, hz⟩ := hw
  have hK := mkB_mem_KLf h1 h2 h hM hM'
  have hXK : mkB u h1 h2 M M' h * w * (mkB u h1 h2 M M' h)⁻¹ ∈ KLf u :=
    (KLf u).mul_mem ((KLf u).mul_mem hK ((SimpleReflectionElementaryMatrix.memI hd w).1 hwI).1) ((KLf u).inv_mem hK)
  have hpv : (pp h1 h2).val = i - 1 := rfl
  have hqv : (qq h2).val = i := rfl
  have hlow : ∀ x y : Ixh, y.val < x.val → w.val x y = 0 := fun x y hxy => hup x y hxy
  have hpq : w.val (pp h1 h2) (qq h2) = 0 := hz _ _ (by rw [hpv, hqv]; omega) (by rw [hqv]; simp [indicesExcept])
  have hqp : w.val (qq h2) (pp h1 h2) = 0 := hlow _ _ (by rw [hpv, hqv]; omega)
  have hpp := hdg (pp h1 h2)
  have hqq := hdg (qq h2)
  have hMM : ∀ x y, M x 0 * M' 0 y + M x 1 * M' 1 y = (1 : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)) x y := fun x y => by
    rw [← h, Matrix.mul_apply, Fin.sum_univ_two]
  have ent : ∀ a b : Ixh, (mkB u h1 h2 M M' h * w * (mkB u h1 h2 M M' h)⁻¹).val a b =
      ((emb i M * w.val) * emb i M') a b := fun a b => rfl
  have key : ∀ a b : Ixh, (b.val < a.val → (mkB u h1 h2 M M' h * w * (mkB u h1 h2 M M' h)⁻¹).val a b = 0) ∧
      (a = b → (mkB u h1 h2 M M' h * w * (mkB u h1 h2 M M' h)⁻¹).val a b = 1) ∧
      (a.val + 1 = i → b.val = i → (mkB u h1 h2 M M' h * w * (mkB u h1 h2 M M' h)⁻¹).val a b = 0) := by
    intro a b
    rw [ent, emb_right h1 h2, emb_left h1 h2, emb_left h1 h2, emb_left h1 h2]
    refine ⟨fun hab => ?_, fun hab => ?_, fun ha hb => ?_⟩
    all_goals (try subst hab)
    all_goals split_ifs <;> try simp (disch := (simp only [hpv, hqv, Fin.ext_iff] at *; omega)) only [hlow, hdg, hpp, hqq, hpq, hqp,
      mul_one, mul_zero, add_zero, zero_add, zero_mul, one_mul, hMM, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, Fin.reduceEq, not_false_eq_true]
  refine ⟨(SimpleReflectionElementaryMatrix.memI hd _).2 ⟨hXK, fun a b hab => by rw [(key a b).1 hab]; simp⟩,
    fun a b hab => (key a b).1 hab, fun a => (key a a).2.1 rfl, fun a b hab hb => (key a b).2.2 ?_ ?_⟩
  · have : b.val = i := by by_contra hne; exact hb ⟨by omega, b.2, hne⟩
    omega
  · by_contra hne; exact hb ⟨by omega, b.2, hne⟩

end UnitriangularBlockNormalizer
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace TransversalRestriction
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open CocharacterEmbeddingCommute UnitriangularBlockNormalizer UnitaryCusps.TransversalOperatorCommutation
section abs
variable {G : Type} [Group G]

theorem trv_comp_of_restrict {U U₀ : Subgroup G} (hUU : U ≤ U₀) {g : G} {I J : Type} (t : I → G) (ht : IsConjTransversal U₀ g t)
    (e : J → I) (he : Function.Injective e) (hmem : ∀ j, t (e j) ∈ U)
    (hp : ∀ w ∈ U, ∀ k, g⁻¹ * ((t k)⁻¹ * w) * g ∈ U₀ → ∃ j, e j = k ∧ g⁻¹ * ((t k)⁻¹ * w) * g ∈ U) :
    IsConjTransversal U g (t ∘ e) := by
  refine ⟨hmem, fun w hw => ?_⟩
  obtain ⟨k, hk, hu⟩ := ht.2 w (hUU hw)
  obtain ⟨j, rfl, hj⟩ := hp w hw k hk
  exact ⟨j, hj, fun j' hj' => he (hu _ (hUU hj'))⟩

theorem trv_one_of_conj_mem {U : Subgroup G} {g : G} (hg : ∀ w ∈ U, g⁻¹ * w * g ∈ U) : IsConjTransversal U g (fun _ : Unit => (1 : G)) :=
  ⟨fun _ => U.one_mem, fun w hw => ⟨(), by simpa using hg w hw, fun _ _ => rfl⟩⟩
end abs

variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}
def mid {i : ℕ} (k1 : 1 ≤ i) (k2 : i < 2 * Rank.r) : PairAcrossCut i := ⟨(pp k1 k2, qq k2), by simp only [pp, qq]; omega⟩

variable {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r)

theorem U_le (hd : DegOne u l) : UnitriangularZeroAtEntry u l hl i ≤ IwH u l hl ⊓ CutUnitriangular u sAll := fun w hw =>
  ⟨hw.1, hw.2.1, hw.2.2.1, fun a b hab hb => absurd (show b.val ∈ sAll from ⟨by omega, b.2⟩) hb⟩

variable (u l) in
def tU (j : ℕ) (N : PairAcrossCut j → Fin l) : LocalGL₃ u := upU j (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u))

theorem transversal_unitriangular (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (j : ℕ) (hj : j ≤ 2 * Rank.r) :
    IsConjTransversal (IwH u l hl ⊓ CutUnitriangular u sAll) (lam u l hl j) (tU u l j) := by
  have hP := (h E u l hl hd sAll).1
  refine trv_inf_of_dcOp_eq_sum _ (fun N => cutUnipotent_mem_parahoric_inf_cutUnitriangular hP j (fun b hb1 hb2 hb => absurd ⟨hb1, hb2⟩ hb) N) (fun z hz => ?_) (fun f hf => ?_)
  · have := (diagonal_conj_mem_cutUnitriangular (hl := hl) sAll (fundamentalCocharExponent j) z hz).2
    rwa [← lam_eq] at this
  · have hv : IsLevelVertex sAll j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · exact Or.inl h0
      rcases lt_or_eq_of_le hj with h3 | h3
      · exact Or.inr (Or.inr ⟨⟨h0, h3⟩, h3⟩)
      · exact Or.inr (Or.inl h3)
    rw [((h E u l hl hd sAll).2.2 ℤ f j hv hf 1).1]; rfl

theorem transversal_cocharacter_of_ne (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (j : ℕ) (hj : j ≤ 2 * Rank.r) (hji : j ≠ i) :
    IsConjTransversal (UnitriangularZeroAtEntry u l hl i) (lam u l hl j) (tU u l j) := by
  have hZ : ∀ N, tU u l j N ∈ CutUnitriangular u (indicesExcept i) := fun N =>
    (cutUnipotent_mem_parahoric_inf_cutUnitriangular (h E u l hl hd (indicesExcept i)).1 j (fun b hb1 hb2 hb e => hb ⟨hb1, hb2, by omega⟩) N).2
  refine trv_comp_of_restrict (U_le hd) _ (transversal_unitriangular h hd j hj) id (fun _ _ e => e)
    (fun N => ⟨(cutUnipotent_mem_parahoric_inf_cutUnitriangular (h E u l hl hd sAll).1 j (fun b hb1 hb2 hb => absurd ⟨hb1, hb2⟩ hb) N).1, hZ N⟩)
    (fun w hw N hN => ⟨N, rfl, hN.1, ?_⟩)
  have := (diagonal_conj_mem_cutUnitriangular (hl := hl) (indicesExcept i) (fundamentalCocharExponent j) _ ((CutUnitriangular u (indicesExcept i)).mul_mem ((CutUnitriangular u (indicesExcept i)).inv_mem (hZ N)) hw.2)).2
  rwa [← lam_eq] at this



include h1 h2 in
theorem mid_eq (x : PairAcrossCut i) (hx : Mid x) : x = mid h1 h2 := by
  obtain ⟨⟨a, b⟩, hab⟩ := x
  obtain ⟨ha, hb⟩ := hx
  simp only at ha hb
  exact Subtype.ext (Prod.ext (Fin.ext (by simp only [mid, pp]; omega)) (Fin.ext (by simp only [mid, qq]; omega)))

include h1 h2 in
theorem tU_apply_pp_qq (N : PairAcrossCut i → Fin l) : (tU u l i N).val (pp h1 h2) (qq h2) = ((N (mid h1 h2)).val : DefiniteUnitaryGroup.Ew E u) := by
  rw [tU, UpperLowerUnipotentMembership.upperBlockUnipotent_val, Matrix.add_apply, Matrix.one_apply_ne (fun e => by
    have := congrArg Fin.val e; simp only [pp, qq] at this; omega), zero_add]
  simp only [cutMatrix, Matrix.of_apply]
  rw [dif_pos (by simp only [pp, qq]; omega)]; rfl

include h1 h2 in
theorem transversal_unitriangularZeroAtEntry (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) :
    IsConjTransversal (UnitriangularZeroAtEntry u l hl i) (lam u l hl i) (tU u l i ∘ Subtype.val : {N : PairAcrossCut i → Fin l // NoMid N} → LocalGL₃ u) := by
  have hpv : (pp h1 h2).val = i - 1 := rfl
  have hqv : (qq h2).val = i := rfl
  have hS : ∀ b : Ixh, b.val ∉ indicesExcept i → 1 ≤ b.val → b.val = i := fun b hb h0 => by
    by_contra hne; exact hb ⟨h0, b.2, hne⟩
  refine trv_comp_of_restrict (U_le hd) _ (transversal_unitriangular h hd i (by omega)) Subtype.val Subtype.val_injective (fun N => ?_) (fun w hw N hN => ?_)
  · have hm := cutUnipotent_mem_parahoric_inf_cutUnitriangular (h E u l hl hd sAll).1 i (fun b hb1 hb2 hb => absurd ⟨hb1, hb2⟩ hb) N.1
    refine ⟨hm.1, hm.2.1, hm.2.2.1, fun a b hab hb => ?_⟩
    have hbi := hS b hb (by omega)
    have ea : a = pp h1 h2 := Fin.ext (by rw [hpv]; omega)
    have eb : b = qq h2 := Fin.ext (by rw [hqv]; omega)
    subst ea; subst eb
    show (tU u l i N.1).val (pp h1 h2) (qq h2) = 0
    rw [tU_apply_pp_qq h1 h2, N.2 _ ⟨by show (pp h1 h2).val + 1 = i; rw [hpv]; omega, hqv⟩]; simp
  have hY : ((tU u l i N)⁻¹ * w).val (pp h1 h2) (qq h2) = -((N (mid h1 h2)).val : DefiniteUnitaryGroup.Ew E u) := by
    show ((1 - cutMatrix i (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u))) * w.val) (pp h1 h2) (qq h2) = _
    rw [Matrix.mul_apply, Fintype.sum_eq_single (qq h2)]
    · rw [hw.2.2.1 (qq h2), mul_one, Matrix.sub_apply, Matrix.one_apply_ne (fun e => by
        have := congrArg Fin.val e; rw [hpv, hqv] at this; omega), zero_sub]
      congr 1
      simp only [cutMatrix, Matrix.of_apply]
      rw [dif_pos (by rw [hpv, hqv]; omega)]; rfl
    · intro c hc
      have hcq : c.val ≠ i := fun e => hc (Fin.ext (by rw [hqv]; exact e))
      rcases lt_or_gt_of_ne hcq with hlt | hgt
      · rw [Matrix.sub_apply]
        have hcut : cutMatrix i (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)) (pp h1 h2) c = 0 := by
          simp only [cutMatrix, Matrix.of_apply]; rw [dif_neg (fun h' => by omega)]
        rw [hcut, sub_zero]
        by_cases hcp : pp h1 h2 = c
        · subst hcp; rw [hw.2.2.2 _ _ (by rw [hpv, hqv]; omega) (by rw [hqv]; simp [indicesExcept]), mul_zero]
        · rw [Matrix.one_apply_ne hcp, zero_mul]
      · rw [hw.2.1 c (qq h2) (show (qq h2).val < c.val by rw [hqv]; omega), mul_zero]
  have hX : ((lam u l hl i)⁻¹ * ((tU u l i N)⁻¹ * w) * lam u l hl i).val (pp h1 h2) (qq h2) =
      (l : DefiniteUnitaryGroup.Ew E u) ^ (-(1 : ℤ)) * -((N (mid h1 h2)).val : DefiniteUnitaryGroup.Ew E u) := by
    rw [UpperLowerUnipotentMembership.lam_val, hY, hpv, hqv]; simp; omega
  have hv := UpperLowerUnipotentMembership.valued_entry_le_one_of_mem_maximalCompact ((SimpleReflectionElementaryMatrix.memI hd _).1 hN.1).1 (pp h1 h2) (qq h2)
  rw [hX, zpow_neg_one, Valuation.map_mul, Valuation.map_neg, ← Valuation.map_mul,
    ResidueFieldSmallEntries.inv_int_iff hd] at hv
  have h0 : (N (mid h1 h2)).val = 0 := ResidueFieldSmallEntries.nat_small hd (N (mid h1 h2)).isLt hv
  have hnm : NoMid N := fun x hx => by rw [mid_eq h1 h2 x hx]; exact h0
  refine ⟨⟨N, hnm⟩, rfl, hN.1, hN.2.1, hN.2.2.1, fun a b hab hb => ?_⟩
  have hbi := hS b hb (by omega)
  have ea : a = pp h1 h2 := Fin.ext (by rw [hpv]; omega)
  have eb : b = qq h2 := Fin.ext (by rw [hqv]; omega)
  subst ea; subst eb
  rw [hX, h0]; simp

end TransversalRestriction
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace TransversalGluing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open CocharacterEmbeddingCommute UnitriangularBlockNormalizer TransversalRestriction UnitaryCusps.TransversalOperatorCommutation
variable {A : Type} [AddCommGroup A]
section abs
variable {G : Type} [Group G]

theorem trv_mul_right {U : Subgroup G} {μ k : G} {I : Type} {t : I → G} (ht : IsConjTransversal U μ t)
    (hk : ∀ w, w ∈ U ↔ k⁻¹ * w * k ∈ U) : IsConjTransversal U (μ * k) t := by
  refine ⟨ht.1, fun w hw => ?_⟩
  have e : ∀ a, (μ * k)⁻¹ * ((t a)⁻¹ * w) * (μ * k) = k⁻¹ * (μ⁻¹ * ((t a)⁻¹ * w) * μ) * k := fun a => by group
  obtain ⟨a, ha, hu⟩ := ht.2 w hw
  exact ⟨a, by beta_reduce; rw [e]; exact (hk _).1 ha, fun b hb => hu b (by beta_reduce at hb ⊢; rw [e] at hb; exact (hk _).2 hb)⟩

theorem trv_mul_left {U : Subgroup G} {μ g : G} {I : Type} {t : I → G} (ht : IsConjTransversal U μ t)
    (hg : ∀ w ∈ U, g⁻¹ * w * g ∈ U) (hc : ∀ a, g * t a = t a * g) : IsConjTransversal U (g * μ) t := by
  refine ⟨ht.1, fun w hw => ?_⟩
  have e : ∀ a, (g * μ)⁻¹ * ((t a)⁻¹ * w) * (g * μ) = μ⁻¹ * ((t a)⁻¹ * (g⁻¹ * w * g)) * μ := fun a => by
    have h' : g⁻¹ * (t a)⁻¹ = (t a)⁻¹ * g⁻¹ := by rw [← mul_inv_rev, ← mul_inv_rev, hc]
    calc (g * μ)⁻¹ * ((t a)⁻¹ * w) * (g * μ) = μ⁻¹ * ((g⁻¹ * (t a)⁻¹) * w * g) * μ := by group
      _ = _ := by rw [h']; group
  obtain ⟨a, ha, hu⟩ := ht.2 _ (hg w hw)
  exact ⟨a, by beta_reduce; rw [e]; exact ha, fun b hb => hu b (by beta_reduce at hb ⊢; rw [e] at hb; exact hb)⟩

theorem sum_eq_sum_of_trv_mul {H U : Subgroup G} (hUH : U ≤ H) {f : G → A} (hf : IsRightInvariantUnder H f) {ν k : G} {I J : Type}
    [Fintype I] [Fintype J] {t : I → G} {t' : J → G} (ht : IsConjTransversal U ν t) (ht' : IsConjTransversal U (ν * k) t') (hkH : k ∈ H)
    (hk : ∀ w, w ∈ U ↔ k * w * k⁻¹ ∈ U) (x : G) :
    ∑ a, f (x * (t a * ν)) = ∑ b, f (x * (t' b * (ν * k))) := by
  have hk' : ∀ w, w ∈ U ↔ (k⁻¹)⁻¹ * w * k⁻¹ ∈ U := fun w => by rw [inv_inv]; exact hk w
  have h2 : IsConjTransversal U ν t' := by
    have := trv_mul_right ht' hk'
    rwa [mul_assoc, mul_inv_cancel, mul_one] at this
  rw [sum_eq_sum_of_isConjTransversal hUH hf ht h2 x]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show x * (t' b * (ν * k)) = x * (t' b * ν) * k by group, hf _ _ hkH]

theorem sum_comp {f : G → A} {μ μ' : G} {I J : Type} [Fintype I] [Fintype J] (t : I → G) (t' : J → G) (x : G) :
    ∑ a, ∑ b, f (x * (t a * μ) * (t' b * μ')) = ∑ p : I × J, f (x * ((t p.1 * (μ * t' p.2 * μ⁻¹)) * (μ * μ'))) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1; group
end abs

variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem upU_mul_upU (j : ℕ) (M M' : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : upU j M * upU j M' = upU j (M + M') := by
  apply Units.ext
  rw [Units.val_mul, UpperLowerUnipotentMembership.upperBlockUnipotent_val, UpperLowerUnipotentMembership.upperBlockUnipotent_val, UpperLowerUnipotentMembership.upperBlockUnipotent_val]
  have hc : cutMatrix j (M + M') = cutMatrix j M + cutMatrix j M' := by
    refine Matrix.ext fun a b => ?_
    simp only [cutMatrix, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp
  rw [hc, add_mul, mul_add, mul_add, one_mul, mul_one, cutMatrix_mul_cutMatrix, add_zero, one_mul]; abel

variable {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r)

open Classical in
def glue (c : Fin l) (N : {N : PairAcrossCut i → Fin l // NoMid N}) : PairAcrossCut i → Fin l :=
  fun x => if Mid x then c else N.1 x

open Classical in
include h1 h2 in
theorem sum_split (hl : l ≠ 0) (F : (PairAcrossCut i → Fin l) → A) :
    ∑ N, F N = ∑ c : Fin l, ∑ N : {N : PairAcrossCut i → Fin l // NoMid N}, F (glue c N) := by
  have hm : ∀ x : PairAcrossCut i, Mid x ↔ x = mid h1 h2 := fun x =>
    ⟨mid_eq h1 h2 x, fun e => by subst e; exact ⟨by simp only [mid, pp]; omega, rfl⟩⟩
  let z : Fin l := ⟨0, Nat.pos_of_ne_zero hl⟩
  let e : (PairAcrossCut i → Fin l) ≃ Fin l × {N : PairAcrossCut i → Fin l // NoMid N} :=
    { toFun := fun N => (N (mid h1 h2), ⟨fun x => if Mid x then z else N x, fun x hx => by simp [hx, z]⟩)
      invFun := fun p => glue p.1 p.2
      left_inv := fun N => by
        funext x; simp only [glue]; split_ifs with hx
        · rw [(hm x).1 hx]
        · rfl
      right_inv := fun p => by
        obtain ⟨c, N, hN⟩ := p
        refine Prod.ext (by simp [glue, hm]) (Subtype.ext (funext fun x => ?_))
        simp only [glue]; split_ifs with hx
        · exact Fin.ext (by rw [hN x hx])
        · rfl }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e F _ (fun N => ?_)
  show F N = F (glue (N (mid h1 h2)) _)
  congr 1; funext x; simp only [glue]
  by_cases hx : Mid x
  · simp only [hx, if_true]; rw [(hm x).1 hx]
  · rw [if_neg hx]; show N x = (if Mid x then z else N x); rw [if_neg hx]

open Classical in
include h1 h2 in
theorem tU_glue_eq_mul_elementary (c : Fin l) (N : {N : PairAcrossCut i → Fin l // NoMid N}) :
    tU u l i (glue c N) = tU u l i N.1 * SimpleReflectionElementaryMatrix.ue i ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) := by
  rw [tU, tU, SimpleReflectionElementaryMatrix.ue, upU_mul_upU]
  congr 1; funext x
  simp only [glue, Pi.add_apply]
  split_ifs with hx
  · rw [N.2 x hx]; simp
  · simp

end TransversalGluing
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace RankTwoMatrixIdentities₂
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open CocharacterEmbeddingCommute UnitriangularBlockNormalizer TransversalRestriction UnitaryCusps.TransversalOperatorCommutation
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}
variable {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r)

include h1 h2 in
theorem cm1 (M : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)) (X : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) :
    emb i M * ((lam u l hl (i - 1)).val * X) = (lam u l hl (i - 1)).val * (emb i M * X) := by
  rw [← Matrix.mul_assoc, ← lam_comm h1 h2, Matrix.mul_assoc]

include h1 h2 in
theorem cm0 (M : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)) :
    emb i M * (lam u l hl (i - 1)).val = (lam u l hl (i - 1)).val * emb i M := (lam_comm h1 h2 l hl M).symm

include h1 h2 in
theorem em1 (M N : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)) (X : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) :
    emb i M * (emb i N * X) = emb i (M * N) * X := by
  rw [← Matrix.mul_assoc, emb_mul h1 h2]

include h1 h2 in
theorem idK1 (c c' c'' : DefiniteUnitaryGroup.Ew E u) (hc : c'' = 0) :
    SimpleReflectionElementaryMatrix.ue i c * lam u l hl i * (SimpleReflectionElementaryMatrix.ue i c' * localPermutationMatrix₂ u (adjacentTransposition i)) * (SimpleReflectionElementaryMatrix.ue i c'' * lam u l hl i) =
      lam u l hl (i - 1) * (lam u l hl (i + 1) * (SimpleReflectionElementaryMatrix.ue i c * localPermutationMatrix₂ u (adjacentTransposition i))) *
        mkB u h1 h2 !![1, 0; (l : DefiniteUnitaryGroup.Ew E u) * c', 1] !![1, 0; -((l : DefiniteUnitaryGroup.Ew E u) * c'), 1]
          (by refine Matrix.ext fun a b => ?_; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]) := by
  subst hc
  apply Units.ext
  simp only [Units.val_mul, elementary_val_eq_emb h1 h2, s_emb h1 h2, lam_emb h1 h2, lam_emb' h1 h2, mkB_val]
  simp only [Matrix.mul_assoc, cm1 h1 h2, cm0 h1 h2, em1 h1 h2, emb_mul h1 h2]
  congr 3
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring


theorem kap_mul (hl0 : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0) (d c'' : DefiniteUnitaryGroup.Ew E u) :
    !![d, (1 + d * c'') / l; (l : DefiniteUnitaryGroup.Ew E u), c''] * !![-c'', (1 + d * c'') / l; (l : DefiniteUnitaryGroup.Ew E u), -d] = 1 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

include h1 h2 in
theorem idK2 (hl0 : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0) (c c' c'' w : DefiniteUnitaryGroup.Ew E u) :
    SimpleReflectionElementaryMatrix.ue i c * lam u l hl i * (SimpleReflectionElementaryMatrix.ue i c' * localPermutationMatrix₂ u (adjacentTransposition i)) * (SimpleReflectionElementaryMatrix.ue i c'' * lam u l hl i) =
      SimpleReflectionElementaryMatrix.ue i c * lam u l hl i * (SimpleReflectionElementaryMatrix.ue i w * lam u l hl i) *
        mkB u h1 h2 _ _ (kap_mul hl0 (c' - w) c'') := by
  apply Units.ext
  simp only [Units.val_mul, elementary_val_eq_emb h1 h2, s_emb h1 h2, lam_emb h1 h2, mkB_val]
  simp only [Matrix.mul_assoc, cm1 h1 h2, cm0 h1 h2, em1 h1 h2, emb_mul h1 h2]
  congr 3
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> (try field_simp) <;> (try ring_nf) <;> (try simp)

end RankTwoMatrixIdentities₂
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace MiddleCosetTransversal
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open CocharacterEmbeddingCommute UnitriangularBlockNormalizer TransversalRestriction TransversalGluing RankTwoMatrixIdentities₂ UnitaryCusps.TransversalOperatorCommutation
section abs
variable {G : Type} [Group G]
def NormalisesSubgroup₃ (U : Subgroup G) (g : G) : Prop := ∀ w, w ∈ U ↔ g * w * g⁻¹ ∈ U

theorem nz_inv {U : Subgroup G} {g : G} (h : NormalisesSubgroup₃ U g) : NormalisesSubgroup₃ U g⁻¹ := fun w => by
  rw [h (g⁻¹ * w * g⁻¹⁻¹)]; simp [mul_assoc]

theorem nz_mul {U : Subgroup G} {g g' : G} (h : NormalisesSubgroup₃ U g) (h' : NormalisesSubgroup₃ U g') : NormalisesSubgroup₃ U (g * g') := fun w => by
  rw [h' w, h (g' * w * g'⁻¹)]; simp [mul_assoc, mul_inv_rev]

theorem nz_stab {U : Subgroup G} {g : G} (h : NormalisesSubgroup₃ U g) : Stab U g := fun w hw => (h w).1 hw

theorem nz_conj {U : Subgroup G} {g : G} (h : NormalisesSubgroup₃ U g) (w : G) (hw : w ∈ U) : g⁻¹ * w * g ∈ U := by
  have := (nz_inv h w).1 hw; rwa [inv_inv] at this

theorem nz_iff {U : Subgroup G} {g : G} (h : NormalisesSubgroup₃ U g) (w : G) : w ∈ U ↔ g⁻¹ * w * g ∈ U := by
  have := nz_inv h w; rwa [inv_inv] at this
end abs

variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}
variable {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r)

include h1 h2 in
theorem normalisesSubgroup_mkB (hd : DegOne u l) {M M' : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E u)} (h : M * M' = 1)
    (hM : ∀ x y, Valued.v (M x y) ≤ 1) (hM' : ∀ x y, Valued.v (M' x y) ≤ 1) :
    NormalisesSubgroup₃ (UnitriangularZeroAtEntry u l hl i) (mkB u h1 h2 M M' h) := fun w =>
  ⟨fun hw => nrm h1 h2 hd h hM hM' w hw, fun hw => by
    have := nrm h1 h2 hd (mul_eq_one_comm.1 h) hM' hM _ hw
    rw [show mkB u h1 h2 M' M (mul_eq_one_comm.1 h) = (mkB u h1 h2 M M' h)⁻¹ from rfl, inv_inv] at this
    simpa [mul_assoc] using this⟩

include h1 h2 in
theorem elementary_eq_twoByTwo_block (c : DefiniteUnitaryGroup.Ew E u) : SimpleReflectionElementaryMatrix.ue i c = mkB u h1 h2 !![1, c; 0, 1] !![1, -c; 0, 1]
    (by refine Matrix.ext fun a b => ?_; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]) :=
  Units.ext (elementary_val_eq_emb h1 h2 c)

include h1 h2 in
theorem s_eq : localPermutationMatrix₂ u (adjacentTransposition i) = mkB u h1 h2 !![0, 1; 1, 0] !![0, 1; 1, 0]
    (by refine Matrix.ext fun a b => ?_; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]) :=
  Units.ext (s_emb h1 h2)

theorem v2 {a b c d : DefiniteUnitaryGroup.Ew E u} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) (hc : Valued.v c ≤ 1)
    (hd : Valued.v d ≤ 1) : ∀ x y, Valued.v (!![a, b; c, d] x y) ≤ 1 := fun x y => by
  fin_cases x <;> fin_cases y <;> simpa

include h1 h2 in
theorem normalisesSubgroup_ue (hd : DegOne u l) {c : DefiniteUnitaryGroup.Ew E u} (hc : Valued.v c ≤ 1) : NormalisesSubgroup₃ (UnitriangularZeroAtEntry u l hl i) (SimpleReflectionElementaryMatrix.ue i c) := by
  rw [elementary_eq_twoByTwo_block h1 h2]
  exact normalisesSubgroup_mkB h1 h2 hd _ (v2 (by simp) hc (by simp) (by simp)) (v2 (by simp) (by rwa [Valuation.map_neg]) (by simp) (by simp))

include h1 h2 in
theorem nz_s (hd : DegOne u l) : NormalisesSubgroup₃ (UnitriangularZeroAtEntry u l hl i) (localPermutationMatrix₂ u (adjacentTransposition i)) := by
  rw [s_eq h1 h2]
  exact normalisesSubgroup_mkB h1 h2 hd _ (v2 (by simp) (by simp) (by simp) (by simp)) (v2 (by simp) (by simp) (by simp) (by simp))

include h1 h2 in
theorem stab_UZ_lam (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (j : ℕ) : Stab (UnitriangularZeroAtEntry u l hl i) (lam u l hl j) := fun w hw => by
  have h3 := stab_lam (h E u l hl hd sAll).1 j w (U_le hd hw)
  have h4 := (diagonal_conj_mem_cutUnitriangular (hl := hl) (indicesExcept i) (fundamentalCocharExponent j) w hw.2).1
  rw [← lam_eq] at h4
  exact ⟨h3.1, h4⟩

include h1 h2 in
theorem ue_mul_tU_comm (c : DefiniteUnitaryGroup.Ew E u) (N : PairAcrossCut i → Fin l) : SimpleReflectionElementaryMatrix.ue i c * tU u l i N = tU u l i N * SimpleReflectionElementaryMatrix.ue i c := by
  rw [tU, SimpleReflectionElementaryMatrix.ue, upU_mul_upU, upU_mul_upU, add_comm]

include h1 h2 in
theorem transversal_unipotent_mul_cocharacter (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (c : Fin l) :
    IsConjTransversal (UnitriangularZeroAtEntry u l hl i) (SimpleReflectionElementaryMatrix.ue i ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) * lam u l hl i)
      (tU u l i ∘ Subtype.val : {N : PairAcrossCut i → Fin l // NoMid N} → LocalGL₃ u) :=
  trv_mul_left (transversal_unitriangularZeroAtEntry h1 h2 h hd) (nz_conj (normalisesSubgroup_ue h1 h2 hd (SimpleReflectionBruhat.valued_natCast_le_one₂ _))) (fun N => ue_mul_tU_comm h1 h2 _ N.1)

include h1 h2 in
theorem stab_UZ_ue_mul_lam (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (c : Fin l) :
    Stab (UnitriangularZeroAtEntry u l hl i) (SimpleReflectionElementaryMatrix.ue i ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) * lam u l hl i) :=
  stab_mul (nz_stab (normalisesSubgroup_ue h1 h2 hd (SimpleReflectionBruhat.valued_natCast_le_one₂ _))) (stab_UZ_lam h1 h2 h hd i)

end MiddleCosetTransversal
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace ProductCosetTransversal
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open CocharacterEmbeddingCommute UnitriangularBlockNormalizer TransversalRestriction TransversalGluing RankTwoMatrixIdentities₂ MiddleCosetTransversal UnitaryCusps.TransversalOperatorCommutation
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}
variable {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r)
variable {A : Type} [AddCommGroup A]

variable (u l hl) in
abbrev mU (i : ℕ) (c : Fin l) : LocalGL₃ u := SimpleReflectionElementaryMatrix.ue i ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) * lam u l hl i
variable (u l) in
abbrev mS (i : ℕ) (c : Fin l) : LocalGL₃ u := SimpleReflectionElementaryMatrix.ue i ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) * localPermutationMatrix₂ u (adjacentTransposition i)
variable (u l) in
abbrev tt (i : ℕ) : {N : PairAcrossCut i → Fin l // NoMid N} → LocalGL₃ u := tU u l i ∘ Subtype.val

theorem opU_eq_sum_tU_mul_lam (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (j : ℕ) (hj : j ≤ 2 * Rank.r) (g : LocalGL₃ u → A) (hg : IsRightInvariantUnder (IwH u l hl) g)
    (x : LocalGL₃ u) : opU u l hl j g x = ∑ N, g (x * (tU u l j N * lam u l hl j)) := by
  have hv : IsLevelVertex sAll j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact Or.inl h0
    rcases lt_or_eq_of_le hj with h3 | h3
    · exact Or.inr (Or.inr ⟨⟨h0, h3⟩, h3⟩)
    · exact Or.inr (Or.inl h3)
  show doubleCosetOperator₄ (ParahoricSubgroup u l hl sAll) (ParahoricSubgroup u l hl sAll) (lam u l hl j) g x = _
  rw [((h E u l hl hd sAll).2.2 A g j hv hg x).1]; rfl

include h1 h2 in
theorem opU_eq_sum_sum_tt_mul_mU (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (g : LocalGL₃ u → A) (hg : IsRightInvariantUnder (IwH u l hl) g) (x : LocalGL₃ u) :
    opU u l hl i g x = ∑ c : Fin l, ∑ N, g (x * (tt u l i N * mU u l hl i c)) := by
  rw [opU_eq_sum_tU_mul_lam h hd i (by omega) g hg x, sum_split h1 h2 hl]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun N _ => ?_
  rw [tU_glue_eq_mul_elementary h1 h2, mul_assoc]; rfl

include h1 h2 in
theorem transversal_mU_mul_mS (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (c c' : Fin l) :
    IsConjTransversal (UnitriangularZeroAtEntry u l hl i) (mU u l hl i c * mS u l i c') (tt u l i) :=
  trv_mul_right (transversal_unipotent_mul_cocharacter h1 h2 h hd c) (nz_iff (nz_mul (normalisesSubgroup_ue h1 h2 hd (SimpleReflectionBruhat.valued_natCast_le_one₂ _)) (nz_s h1 h2 hd)))

include h1 h2 in
theorem stabilizes_mU_mul_mS (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (c c' : Fin l) :
    Stab (UnitriangularZeroAtEntry u l hl i) (mU u l hl i c * mS u l i c') :=
  stab_mul (stab_UZ_ue_mul_lam h1 h2 h hd c) (nz_stab (nz_mul (normalisesSubgroup_ue h1 h2 hd (SimpleReflectionBruhat.valued_natCast_le_one₂ _)) (nz_s h1 h2 hd)))

def Q3 (f : LocalGL₃ u → A) (x : LocalGL₃ u) (c c' c'' : Fin l) : A :=
  ∑ N, ∑ N', f (x * (tt u l i N * mU u l hl i c) * mS u l i c' * (tt u l i N' * mU u l hl i c''))
def Q2 (f : LocalGL₃ u → A) (x : LocalGL₃ u) (c c' : Fin l) : A :=
  ∑ N, ∑ N', f (x * (tt u l i N * mU u l hl i c) * (tt u l i N' * mU u l hl i c'))
def R (f : LocalGL₃ u → A) (x : LocalGL₃ u) (c : Fin l) : A :=
  ∑ N, ∑ N', f (x * (tU u l (i - 1) N * lam u l hl (i - 1)) * (tU u l (i + 1) N' * lam u l hl (i + 1)) * mS u l i c)

include h1 h2 in
theorem Q3_eq (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (f : LocalGL₃ u → A) (x : LocalGL₃ u) (c c' c'' : Fin l) :
    ∃ (T : {N : PairAcrossCut i → Fin l // NoMid N} × {N : PairAcrossCut i → Fin l // NoMid N} → LocalGL₃ u), IsConjTransversal (UnitriangularZeroAtEntry u l hl i) (mU u l hl i c * mS u l i c' * mU u l hl i c'') T ∧
      Q3 (hl := hl) (i := i) f x c c' c'' = ∑ p, f (x * (T p * (mU u l hl i c * mS u l i c' * mU u l hl i c''))) := by
  refine ⟨_, isConjTransversal_mul (stabilizes_mU_mul_mS h1 h2 h hd c c') (stab_UZ_ue_mul_lam h1 h2 h hd c'') (transversal_mU_mul_mS h1 h2 h hd c c') (transversal_unipotent_mul_cocharacter h1 h2 h hd c''), ?_⟩
  rw [Q3, ← sum_comp]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1; group

include h1 h2 in
theorem Q2_eq (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (f : LocalGL₃ u → A) (x : LocalGL₃ u) (c c' : Fin l) :
    ∃ (T : {N : PairAcrossCut i → Fin l // NoMid N} × {N : PairAcrossCut i → Fin l // NoMid N} → LocalGL₃ u), IsConjTransversal (UnitriangularZeroAtEntry u l hl i) (mU u l hl i c * mU u l hl i c') T ∧
      Q2 (hl := hl) (i := i) f x c c' = ∑ p, f (x * (T p * (mU u l hl i c * mU u l hl i c'))) := by
  refine ⟨_, isConjTransversal_mul (stab_UZ_ue_mul_lam h1 h2 h hd c) (stab_UZ_ue_mul_lam h1 h2 h hd c') (transversal_unipotent_mul_cocharacter h1 h2 h hd c) (transversal_unipotent_mul_cocharacter h1 h2 h hd c'), ?_⟩
  rw [Q2, ← sum_comp]

include h1 h2 in
theorem R_eq (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (f : LocalGL₃ u → A) (x : LocalGL₃ u) (c : Fin l) :
    ∃ (T : (PairAcrossCut (i - 1) → Fin l) × (PairAcrossCut (i + 1) → Fin l) → LocalGL₃ u), IsConjTransversal (UnitriangularZeroAtEntry u l hl i) (lam u l hl (i - 1) * (lam u l hl (i + 1) * mS u l i c)) T ∧
      R (hl := hl) (i := i) f x c = ∑ p, f (x * (T p * (lam u l hl (i - 1) * (lam u l hl (i + 1) * mS u l i c)))) := by
  have hz : NormalisesSubgroup₃ (UnitriangularZeroAtEntry u l hl i) (mS u l i c) := nz_mul (normalisesSubgroup_ue h1 h2 hd (SimpleReflectionBruhat.valued_natCast_le_one₂ ((c.val : ℕ)))) (nz_s h1 h2 hd)
  refine ⟨_, isConjTransversal_mul (stab_UZ_lam h1 h2 h hd _) (stab_mul (stab_UZ_lam h1 h2 h hd _) (nz_stab hz))
    (transversal_cocharacter_of_ne h hd (i - 1) (by omega) (by omega)) (trv_mul_right (transversal_cocharacter_of_ne h hd (i + 1) (by omega) (by omega)) (nz_iff hz)), ?_⟩
  rw [R, ← sum_comp]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1; group

end ProductCosetTransversal
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace BraidRelationCosetMembership
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open CocharacterEmbeddingCommute UnitriangularBlockNormalizer TransversalRestriction TransversalGluing RankTwoMatrixIdentities₂ MiddleCosetTransversal ProductCosetTransversal UnitaryCusps.TransversalOperatorCommutation
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}
variable {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r)
variable {A : Type} [AddCommGroup A]

theorem v_l (hd : DegOne u l) : Valued.v (l : DefiniteUnitaryGroup.Ew E u) < 1 := by
  rw [hd.2, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

include h1 h2 in
theorem K1 (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f) (x : LocalGL₃ u) (c c' z : Fin l)
    (hz : z.val = 0) : Q3 (hl := hl) (i := i) f x c c' z = R (hl := hl) (i := i) f x c := by
  obtain ⟨T3, ht3, e3⟩ := Q3_eq (hl := hl) h1 h2 h hd f x c c' z
  obtain ⟨TR, htR, eR⟩ := R_eq (hl := hl) h1 h2 h hd f x c
  have hlc : Valued.v ((l : DefiniteUnitaryGroup.Ew E u) * ((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) < 1 := ResidueFieldSmallEntries.valued_prime_mul_lt_one₂ hd (SimpleReflectionBruhat.valued_natCast_le_one₂ _)
  have hM := v2 (a := 1) (b := 0) (c := (l : DefiniteUnitaryGroup.Ew E u) * ((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) (d := 1) (by simp) (by simp)
    hlc.le (by simp)
  have hM' := v2 (a := 1) (b := 0) (c := -((l : DefiniteUnitaryGroup.Ew E u) * ((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u))) (d := 1) (by simp) (by simp)
    (by rw [Valuation.map_neg]; exact hlc.le) (by simp)
  have hz' : ((z.val : ℕ) : DefiniteUnitaryGroup.Ew E u) = 0 := by rw [hz]; simp
  have hν := idK1 (hl := hl) h1 h2 ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) ((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u) _ hz'
  simp only [mU, mS] at ht3 e3
  rw [hν] at ht3 e3
  rw [e3, eR]
  exact (sum_eq_sum_of_trv_mul inf_le_left hf htR ht3 (mkB_mem_iwahori h1 h2 hd _ hM hM' (by simpa using hlc))
    (normalisesSubgroup_mkB h1 h2 hd _ hM hM') x).symm

include h1 h2 in
theorem K2 (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f) (x : LocalGL₃ u) (c c' c'' w : Fin l)
    (hw : Valued.v (1 + (((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u) - ((w.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) * ((c''.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) < 1) :
    Q3 (hl := hl) (i := i) f x c c' c'' = Q2 (hl := hl) (i := i) f x c w := by
  obtain ⟨T3, ht3, e3⟩ := Q3_eq (hl := hl) h1 h2 h hd f x c c' c''
  obtain ⟨T2, ht2, e2⟩ := Q2_eq (hl := hl) h1 h2 h hd f x c w
  have hl0 : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := by exact_mod_cast hl
  have hq : Valued.v ((1 + (((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u) - ((w.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) * ((c''.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) / l) ≤ 1 := by
    rw [div_eq_inv_mul]; exact (ResidueFieldSmallEntries.inv_int_iff hd _).2 hw
  have hd' : Valued.v (((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u) - ((w.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) ≤ 1 :=
    ResidueFieldSmallEntries.int_sub (SimpleReflectionBruhat.valued_natCast_le_one₂ _) (SimpleReflectionBruhat.valued_natCast_le_one₂ _)
  have hM := v2 hd' hq (v_l hd).le (SimpleReflectionBruhat.valued_natCast_le_one₂ (u := u) c''.val)
  have hM' := v2 (by rw [Valuation.map_neg]; exact SimpleReflectionBruhat.valued_natCast_le_one₂ (u := u) c''.val) hq (v_l hd).le
    (by rw [Valuation.map_neg]; exact hd')
  have e := idK2 (hl := hl) h1 h2 hl0 ((c.val : ℕ) : DefiniteUnitaryGroup.Ew E u) ((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u) ((c''.val : ℕ) : DefiniteUnitaryGroup.Ew E u) ((w.val : ℕ) : DefiniteUnitaryGroup.Ew E u)
  simp only [mU, mS] at ht3 e3 ht2 e2
  rw [e] at ht3 e3
  rw [e3, e2]
  have hk1 := mkB_mem_iwahori (hl := hl) h1 h2 hd (kap_mul hl0 _ _) hM hM' (by simpa using v_l hd)
  have hk2 := normalisesSubgroup_mkB (hl := hl) h1 h2 hd (kap_mul hl0 _ _) hM hM'
  exact (sum_eq_sum_of_trv_mul inf_le_left hf ht2 ht3 hk1 hk2 x).symm

end BraidRelationCosetMembership
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace HeckeBraidRelation
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open CocharacterEmbeddingCommute UnitriangularBlockNormalizer TransversalRestriction TransversalGluing RankTwoMatrixIdentities₂ MiddleCosetTransversal ProductCosetTransversal BraidRelationCosetMembership UnitaryCusps.TransversalOperatorCommutation
variable [Rank]

theorem shift {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} (hd : DegOne u l) (c'' : Fin l) (hc : c''.val ≠ 0) : ∃ φ : Fin l → Fin l, Function.Bijective φ ∧
    ∀ c', Valued.v (1 + (((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u) - (((φ c').val : ℕ) : DefiniteUnitaryGroup.Ew E u)) * ((c''.val : ℕ) : DefiniteUnitaryGroup.Ew E u)) < 1 := by
  have hv1 : Valued.v ((c''.val : ℕ) : DefiniteUnitaryGroup.Ew E u) = 1 :=
    le_antisymm (SimpleReflectionBruhat.valued_natCast_le_one₂ _) (not_lt.1 fun hlt => hc (ResidueFieldSmallEntries.nat_small hd c''.isLt hlt))
  have hne : ((c''.val : ℕ) : DefiniteUnitaryGroup.Ew E u) ≠ 0 := fun e => by rw [e] at hv1; simp at hv1
  have hinv : Valued.v (((c''.val : ℕ) : DefiniteUnitaryGroup.Ew E u)⁻¹) ≤ 1 := by rw [map_inv₀, hv1, inv_one]
  choose φ hφ using fun c' : Fin l => ResidueFieldSmallEntries.rep hd (((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u) + ((c''.val : ℕ) : DefiniteUnitaryGroup.Ew E u)⁻¹)
    ((Valuation.map_add _ _ _).trans (max_le (SimpleReflectionBruhat.valued_natCast_le_one₂ _) hinv))
  have inj : Function.Injective φ := fun a b hab => by
    have := ResidueFieldSmallEntries.valued_sub_lt_one₂ (hφ a) (hφ b)
    rw [hab, show ((a.val : ℕ) : DefiniteUnitaryGroup.Ew E u) + ((c''.val : ℕ) : DefiniteUnitaryGroup.Ew E u)⁻¹ - (((φ b).val : ℕ) : DefiniteUnitaryGroup.Ew E u) -
      (((b.val : ℕ) : DefiniteUnitaryGroup.Ew E u) + ((c''.val : ℕ) : DefiniteUnitaryGroup.Ew E u)⁻¹ - (((φ b).val : ℕ) : DefiniteUnitaryGroup.Ew E u)) =
      ((a.val : ℕ) : DefiniteUnitaryGroup.Ew E u) - ((b.val : ℕ) : DefiniteUnitaryGroup.Ew E u) by ring] at this
    exact Fin.ext (ResidueFieldSmallEntries.nat_eq hd a.isLt b.isLt this)
  refine ⟨φ, Finite.injective_iff_bijective.1 inj, fun c' => ?_⟩
  have e : 1 + (((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u) - (((φ c').val : ℕ) : DefiniteUnitaryGroup.Ew E u)) * ((c''.val : ℕ) : DefiniteUnitaryGroup.Ew E u) =
      ((c''.val : ℕ) : DefiniteUnitaryGroup.Ew E u) * (((c'.val : ℕ) : DefiniteUnitaryGroup.Ew E u) + ((c''.val : ℕ) : DefiniteUnitaryGroup.Ew E u)⁻¹ - (((φ c').val : ℕ) : DefiniteUnitaryGroup.Ew E u)) := by
    rw [mul_sub, mul_add, mul_inv_cancel₀ hne]; ring
  rw [e]; exact ResidueFieldSmallEntries.valued_mul_lt_one_of_le_of_lt (SimpleReflectionBruhat.valued_natCast_le_one₂ _) (hφ c')

section exp
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0} {A : Type} [AddCommGroup A]
variable {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r)

include h1 h2 in
theorem exp1 (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f) (x : LocalGL₃ u) :
    opU u l hl i (opS u l hl i (opU u l hl i f)) x = ∑ c, ∑ c', ∑ c'', Q3 (hl := hl) (i := i) f x c c' c'' := by
  rw [opU_eq_sum_sum_tt_mul_mU h1 h2 h hd _ (rInv_dcOp_of_rInv (rInv_dcOp_of_rInv hf _) _) x]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Q3]
  rw [Finset.sum_congr rfl fun N _ => DoubleCosetAveraging.opS_eq_sum h1 h2 hd _ (rInv_dcOp_of_rInv hf _) _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_congr rfl fun N _ => opU_eq_sum_sum_tt_mul_mU h1 h2 h hd f hf _]
  exact Finset.sum_comm

include h1 h2 in
theorem exp2 (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f) (x : LocalGL₃ u) :
    opU u l hl i (opU u l hl i f) x = ∑ c, ∑ c', Q2 (hl := hl) (i := i) f x c c' := by
  rw [opU_eq_sum_sum_tt_mul_mU h1 h2 h hd _ (rInv_dcOp_of_rInv hf _) x]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Q2]
  rw [Finset.sum_congr rfl fun N _ => opU_eq_sum_sum_tt_mul_mU h1 h2 h hd f hf _]
  exact Finset.sum_comm

include h1 h2 in
theorem opU_pred_opU_succ_opS_eq_sum (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f) (x : LocalGL₃ u) :
    opU u l hl (i - 1) (opU u l hl (i + 1) (opS u l hl i f)) x = ∑ c, R (hl := hl) (i := i) f x c := by
  rw [opU_eq_sum_tU_mul_lam h hd (i - 1) (by omega) _ (rInv_dcOp_of_rInv (rInv_dcOp_of_rInv hf _) _) x]
  rw [Finset.sum_congr rfl fun N _ => opU_eq_sum_tU_mul_lam h hd (i + 1) (by omega) _ (rInv_dcOp_of_rInv hf _) _]
  simp only [R]
  rw [Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun N' _ => DoubleCosetAveraging.opS_eq_sum h1 h2 hd f hf _]
  rw [Finset.sum_congr rfl fun N _ => Finset.sum_comm, Finset.sum_comm]

include h1 h2 in
theorem per (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f) (x : LocalGL₃ u) (c : Fin l) :
    ∑ c', ∑ c'', Q3 (hl := hl) (i := i) f x c c' c'' =
      l • R (hl := hl) (i := i) f x c + (l - 1) • ∑ c2, Q2 (hl := hl) (i := i) f x c c2 := by
  rw [Finset.sum_comm]
  let z : Fin l := ⟨0, Nat.pos_of_ne_zero hl⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  congr 1
  · rw [Finset.sum_congr rfl fun c' _ => K1 h1 h2 h hd f hf x c c' z rfl, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
  · rw [Finset.sum_congr rfl fun c'' hc'' => ?_, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_univ, Fintype.card_fin]
    have hne : c''.val ≠ 0 := fun e => (Finset.ne_of_mem_erase hc'') (Fin.ext e)
    obtain ⟨φ, hb, hφ⟩ := shift hd c'' hne
    rw [Finset.sum_congr rfl fun c' _ => K2 h1 h2 h hd f hf x c c' c'' (φ c') (hφ c')]
    exact Fintype.sum_bijective φ hb _ _ (fun _ => rfl)
end exp

theorem braid (h : LevelDoubleCosetDecomposition) {E : Type} [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) (hd : DegOne u l)
    {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f) (i : ℕ) (h1 : 1 ≤ i)
    (h2 : i < 2 * Rank.r) :
    opU u l hl i (opS u l hl i (opU u l hl i f)) + opU u l hl i (opU u l hl i f) =
      l • opU u l hl i (opU u l hl i f) + l • opU u l hl (i - 1) (opU u l hl (i + 1) (opS u l hl i f)) := by
  funext x
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [exp1 h1 h2 h hd f hf x, exp2 h1 h2 h hd f hf x, opU_pred_opU_succ_opS_eq_sum h1 h2 h hd f hf x,
    Finset.sum_congr rfl fun c _ => per h1 h2 h hd f hf x c, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.smul_sum]
  have key : ∀ S : A, (l - 1) • S + S = l • S := fun S => by
    rw [← succ_nsmul]; congr 1; omega
  rw [add_assoc, key]; abel

end HeckeBraidRelation
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace ReflectionUOperatorCommute
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
open ResidueFieldSmallEntries ConjugateLatticeStabilizer UpperLowerUnipotentMembership LambdaCosetDecomposition DoubleCosetRepresentatives₃ SimpleReflectionElementaryMatrix SimpleReflectionBruhat DoubleCosetAveraging
variable [Rank]
section lem
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

theorem eq_of_upR_inv_mul_upR_mem (hd : DegOne u l) {j : ℕ} (N N' : PairAcrossCut j → Fin l)
    (h : (upR u l hl j N)⁻¹ * upR u l hl j N' ∈ KLf u) : N = N' := by
  funext p; apply Fin.ext
  refine nat_eq hd (N p).2 (N' p).2 ?_
  have h1 := (UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 h).1 p.1.1 p.1.2
  have e : (upR u l hl j N)⁻¹ * upR u l hl j N' = (lam u l hl j)⁻¹ *
      ((upU j (fun x => (((N x).val : ℕ) : DefiniteUnitaryGroup.Ew E u)))⁻¹ * upU j (fun x => (((N' x).val : ℕ) : DefiniteUnitaryGroup.Ew E u))) *
      lam u l hl j := by
    simp only [upR]; group
  rw [e, lam_val, valued_zpow_mul_mul_zpow hd, if_pos p.2.1, if_neg (by have := p.2.2; omega)] at h1
  rw [show -(-(1:ℤ) + 0) = 1 by norm_num] at h1
  have h2 := (e1_iff _).1 h1
  rw [Units.val_mul, upperBlockUnipotent_inv_val, upperBlockUnipotent_val, sub_mul, one_mul, mul_add, mul_one, cutMatrix_mul_cutMatrix, add_zero,
    Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_ne (fun e => by have := p.2; rw [e] at this; omega),
    zero_add, cutMatrix_at_pair, cutMatrix_at_pair] at h2
  rwa [Valuation.map_sub_swap]

theorem exists_upR_inv_mul_mem_parahoricSubgroup (hd : DegOne u l) {S : Set ℕ} {j : ℕ} (hj : IsLevelVertex S j) (h : LocalGL₃ u) (hh : h ∈ ParahoricSubgroup u l hl S) :
    ∃ N : PairAcrossCut j → Fin l, (upR u l hl j N)⁻¹ * (h * lam u l hl j) ∈ ParahoricSubgroup u l hl S := by
  have ht : ∀ N : PairAcrossCut j → Fin l, upU j (fun p => (((N p).val : ℕ) : DefiniteUnitaryGroup.Ew E u)) ∈ ParahoricSubgroup u l hl S :=
    fun N => upperBlockUnipotent_mem_parahoric hd S (fun p => IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _)
  have hhK := ((mem_parahoricSubgroup₃ hd S _).1 hh).1
  have hh' : h⁻¹ ∈ ParahoricSubgroup u l hl S := inv_mem hh
  have hMi : ∀ a b, Valued.v (h.val a b) ≤ 1 := valued_entry_le_one_of_mem_maximalCompact hhK
  have hM'i : ∀ a b, Valued.v ((h⁻¹).val a b) ≤ 1 := valued_entry_le_one_of_mem_maximalCompact ((mem_parahoricSubgroup₃ hd S _).1 hh').1
  choose N hN using fun p : PairAcrossCut j => rep hd _ (valued_mul_coordProjectionGe_mul_le_one hMi hM'i j p.1.1 p.1.2)
  refine ⟨N, ?_⟩
  have e : (upR u l hl j N)⁻¹ * (h * lam u l hl j) = (lam u l hl j)⁻¹ *
      ((upU j (fun p => (((N p).val : ℕ) : DefiniteUnitaryGroup.Ew E u)))⁻¹ * h) * lam u l hl j := by
    simp only [upR]; group
  rw [e]
  have hk := mul_mem (inv_mem (ht N)) hh
  obtain ⟨hkK, hkS⟩ := (mem_parahoricSubgroup₃ hd S _).1 hk
  have key : ∀ a b : Ixh, a.val < j → j ≤ b.val →
      Valued.v (((upU j (fun p => (((N p).val : ℕ) : DefiniteUnitaryGroup.Ew E u)))⁻¹ * h).val a b) < 1 := by
    intro a b ha hb
    rw [Units.val_mul, upperBlockUnipotent_inv_val, key_id _ h.val (h⁻¹).val (coordProjectionGe j) (coordProjectionLt j) (Units.inv_mul h) (prj_add j),
      Matrix.sub_apply, Matrix.add_apply, mul_coordProjectionLt_apply, if_pos hb, mul_zero, zero_add]
    refine valued_sub_lt_one₂ ?_ ?_
    · rw [Matrix.mul_apply]; exact valued_sum_lt_one fun c _ => valued_mul_lt_one_of_lt_of_le (mix_small hd hj hMi hh' a c) (hMi c b)
    · rw [Matrix.mul_apply]; refine valued_sum_lt_one fun c _ => valued_mul_lt_one_of_lt_of_le ?_ (hMi c b)
      rw [Matrix.sub_apply, mul_coordProjectionGe_apply]
      by_cases hc : j ≤ c.val
      · rw [if_pos hc, mul_one, cutMatrix_of_across _ ⟨ha, hc⟩, Valuation.map_sub_swap]
        exact hN ⟨(a, c), ha, hc⟩
      · rw [if_neg hc, mul_zero, cutMatrix_of_not_across _ (fun h => hc h.2), sub_zero, map_zero]; exact zero_lt_one
  refine (mem_parahoricSubgroup₃ hd S _).2 ⟨(inv_conj_mem_maximalCompact_iff hkK _).2 fun a b => ?_, fun b' hb' a b hb ha => ?_⟩
  · rw [lam_val, valued_zpow_mul_mul_zpow hd]
    by_cases hab : a.val < j ∧ j ≤ b.val
    · rw [if_pos hab.1, if_neg (by omega)]
      exact ((e1_iff _).2 (key a b hab.1 hab.2)).trans_eq' (by simp)
    · exact e2 (by split_ifs <;> omega) (valued_entry_le_one_of_mem_maximalCompact hkK a b)
  · rw [lam_val, valued_zpow_mul_mul_zpow hd]
    exact e3 (by split_ifs <;> omega) (hkS b' hb' a b hb ha)

theorem lam_fix (j : ℕ) (X : LocalGL₃ u)
    (hX : ∀ a b : Ixh, (a.val < j ∧ j ≤ b.val) ∨ (b.val < j ∧ j ≤ a.val) → X.val a b = 0) :
    (lam u l hl j)⁻¹ * X * lam u l hl j = X := by
  have hl0 : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := by exact_mod_cast hl
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [lam_val]
  by_cases h : (a.val < j ∧ j ≤ b.val) ∨ (b.val < j ∧ j ≤ a.val)
  · rw [hX a b h]; simp
  · have e : (if b.val < j then 1 else 0 : ℤ) = (if a.val < j then 1 else 0 : ℤ) := by
      split_ifs <;> omega
    rw [e, mul_comm (_ ^ _) (X.val a b), mul_assoc, ← zpow_add₀ hl0, neg_add_cancel, zpow_zero, mul_one]

omit [NumberField E] in
theorem isVertex_all {j : ℕ} (hj : j ≤ 2 * Rank.r) : IsLevelVertex sAll j := by
  rcases Nat.lt_or_ge j 1 with h | h
  · left; omega
  rcases eq_or_lt_of_le hj with h' | h'
  · right; left; exact h'
  · right; right; exact ⟨⟨h, h'⟩, h'⟩

theorem isVertex_allBut_of_ne {i j : ℕ} (hj : j ≤ 2 * Rank.r) (hji : j ≠ i) : IsLevelVertex (indicesExcept i) j := by
  rcases Nat.lt_or_ge j 1 with h | h
  · left; omega
  rcases eq_or_lt_of_le hj with h' | h'
  · right; left; exact h'
  · right; right; exact ⟨⟨h, h', hji⟩, h'⟩

section cell
variable {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r)
include h1 h2

theorem rP_eq_zero_across_cut {j : ℕ} (hj : j ≠ i) (o : Option (Fin l)) (a b : Ixh)
    (hab : (a.val < j ∧ j ≤ b.val) ∨ (b.val < j ∧ j ≤ a.val)) : (parahoricCosetRep u l i o).val a b = 0 := by
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  cases o with
  | none => simp only [parahoricCosetRep]; rw [Units.val_one, Matrix.one_apply_ne hne]
  | some c =>
    simp only [parahoricCosetRep]
    rw [elementary_mul_val_apply h1 h2, localPermutationMatrix_val_apply, localPermutationMatrix_val_apply]
    have hb := adjacentTransposition_val₄ h1 h2 b
    rw [if_neg (show ¬ (a = adjacentTransposition i b) from fun e => by
      have := congrArg Fin.val e; rw [hb] at this; split_ifs at this <;> omega)]
    split_ifs with ha hc
    · exfalso; have := congrArg Fin.val hc; rw [hb] at this; simp only at this
      split_ifs at this <;> omega
    · simp
    · simp

theorem lam_comm {j : ℕ} (hj : j ≠ i) (o : Option (Fin l)) :
    lam u l hl j * parahoricCosetRep u l i o = parahoricCosetRep u l i o * lam u l hl j := by
  have e := lam_fix (hl := hl) j (parahoricCosetRep u l i o) (rP_eq_zero_across_cut h1 h2 hj o)
  calc lam u l hl j * parahoricCosetRep u l i o = lam u l hl j * ((lam u l hl j)⁻¹ * parahoricCosetRep u l i o * lam u l hl j) := by rw [e]
    _ = parahoricCosetRep u l i o * lam u l hl j := by group

theorem P_cap (hd : DegOne u l) {j : ℕ} (hj : j ≠ i) {q : LocalGL₃ u} (hq : q ∈ ParahoricSubgroup u l hl (indicesExcept i))
    (hI : (lam u l hl j)⁻¹ * q * lam u l hl j ∈ IwH u l hl) : q ∈ IwH u l hl := by
  refine (memI hd q).2 ⟨inK hd hq, fun x y hxy => ?_⟩
  by_cases hn : x.val = i ∧ y.val + 1 = i
  · have := ((memI hd _).1 hI).2 x y hxy
    rw [lam_val, valued_zpow_mul_mul_zpow hd] at this
    have e : -(-(if x.val < j then 1 else 0 : ℤ) + (if y.val < j then 1 else 0)) = 0 := by
      split_ifs <;> omega
    rwa [e, WithZero.exp_zero, one_mul] at this
  · exact ((mem_parahoricSubgroup_indicesExcept_iff h1 h2 hd q).1 hq).2 x y hxy hn

theorem dbl1 (hd : DegOne u l) {j : ℕ} (hj : j ≤ 2 * Rank.r) (hji : j ≠ i) {A : Type} [AddCommGroup A]
    (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f) (x : LocalGL₃ u) :
    doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) (lam u l hl j) f x =
      ∑ p : Option (Fin l) × (PairAcrossCut j → Fin l), f (x * (parahoricCosetRep u l i p.1 * upR u l hl j p.2)) := by
  have hR := reps (hl := hl) h1 h2 hd
  have hu : ∀ N : PairAcrossCut j → Fin l, upU j (fun p => (((N p).val : ℕ) : DefiniteUnitaryGroup.Ew E u)) ∈ IwH u l hl :=
    fun N => upperBlockUnipotent_mem_parahoric hd _ (fun p => IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _)
  refine doubleCosetOperator_eq_sum_representatives₂ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) (lam u l hl j)
    (fun p : Option (Fin l) × (PairAcrossCut j → Fin l) => parahoricCosetRep u l i p.1 * upR u l hl j p.2) ?_ ?_ ?_ f hf x
  · intro p
    exact ⟨parahoricCosetRep u l i p.1 * upU j (fun q => (((p.2 q).val : ℕ) : DefiniteUnitaryGroup.Ew E u)),
      mul_mem (hR.mem p.1) (I_le_P hd (hu p.2)), by simp only [upR, mul_assoc]⟩
  · rintro ⟨o, N⟩ ⟨o', N'⟩ h
    try dsimp only at h
    have hq : (parahoricCosetRep u l i o * upU j (fun q => (((N q).val : ℕ) : DefiniteUnitaryGroup.Ew E u)))⁻¹ *
        (parahoricCosetRep u l i o' * upU j (fun q => (((N' q).val : ℕ) : DefiniteUnitaryGroup.Ew E u))) ∈ IwH u l hl := by
      refine P_cap h1 h2 hd hji (mul_mem (inv_mem (mul_mem (hR.mem o) (I_le_P hd (hu N))))
        (mul_mem (hR.mem o') (I_le_P hd (hu N')))) ?_
      convert h using 1; simp only [upR]; group
    have ho : o = o' := hR.inj o o' (by
      have := mul_mem (mul_mem (hu N) hq) (inv_mem (hu N'))
      convert this using 1; group)
    subst ho
    have hN := eq_of_upR_inv_mul_upR_mem (hl := hl) hd N N' (inK hd (show _ ∈ IwH u l hl by convert h using 1; group))
    rw [hN]
  · intro k hk
    obtain ⟨o, ho⟩ := hR.surj k hk
    obtain ⟨N, hN⟩ := exists_upR_inv_mul_mem_parahoricSubgroup (hl := hl) hd (isVertex_all hj) _ ho
    exact ⟨(o, N), by convert hN using 1; group⟩

theorem doubleCosetOperator_parahoric_lam_eq_sum (hd : DegOne u l) {j : ℕ} (hj : j ≤ 2 * Rank.r) (hji : j ≠ i) {A : Type} [AddCommGroup A]
    (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f) (x : LocalGL₃ u) :
    doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) (lam u l hl j) f x =
      ∑ p : Option (Fin l) × (PairAcrossCut j → Fin l), f (x * (upR u l hl j p.2 * parahoricCosetRep u l i p.1)) := by
  have hR := reps (hl := hl) h1 h2 hd
  have hu : ∀ N : PairAcrossCut j → Fin l, upU j (fun p => (((N p).val : ℕ) : DefiniteUnitaryGroup.Ew E u)) ∈ IwH u l hl :=
    fun N => upperBlockUnipotent_mem_parahoric hd _ (fun p => IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _)
  have hc : ∀ o, lam u l hl j * parahoricCosetRep u l i o = parahoricCosetRep u l i o * lam u l hl j := fun o => lam_comm h1 h2 hji o
  refine doubleCosetOperator_eq_sum_representatives₂ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) (lam u l hl j)
    (fun p : Option (Fin l) × (PairAcrossCut j → Fin l) => upR u l hl j p.2 * parahoricCosetRep u l i p.1) ?_ ?_ ?_ f hf x
  · intro p
    exact ⟨upU j (fun q => (((p.2 q).val : ℕ) : DefiniteUnitaryGroup.Ew E u)) * parahoricCosetRep u l i p.1,
      mul_mem (I_le_P hd (hu p.2)) (hR.mem p.1), by simp only [upR, mul_assoc, hc]⟩
  · rintro ⟨o, N⟩ ⟨o', N'⟩ h
    try dsimp only at h
    have hN : N = N' := eq_of_upR_inv_mul_upR_mem (hl := hl) hd N N' (inK hd (show _ ∈ ParahoricSubgroup u l hl (indicesExcept i) by
      have := mul_mem (mul_mem (hR.mem o) (I_le_P hd h)) (inv_mem (hR.mem o'))
      convert this using 1; group))
    subst hN
    exact Prod.ext (hR.inj o o' (by convert h using 1; group)) rfl
  · intro k hk
    obtain ⟨N, hN⟩ := exists_upR_inv_mul_mem_parahoricSubgroup (hl := hl) hd (isVertex_allBut_of_ne hj hji) k hk
    obtain ⟨o, ho⟩ := hR.surj _ hN
    exact ⟨(o, N), by convert ho using 1; group⟩

end cell
end lem

theorem opS_opU_comm (h : LevelDoubleCosetDecomposition) {E : Type} [Field E] [NumberField E] (u : AutomorphyLiftingStatement.Pl E) (l : ℕ) (hl : l ≠ 0) (hd : DegOne u l)
    {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A) (hf : IsRightInvariantUnder (IwH u l hl) f) (i : ℕ) (h1 : 1 ≤ i)
    (h2 : i < 2 * Rank.r) : ∀ j, j ≤ 2 * Rank.r → j ≠ i →
    opS u l hl i (opU u l hl j f) = opU u l hl j (opS u l hl i f) := by
  intro j hj hji
  funext x
  have hU : ∀ g : LocalGL₃ u → A, IsRightInvariantUnder (IwH u l hl) g → ∀ y, opU u l hl j g y = ∑ N, g (y * upR u l hl j N) :=
    fun g hg y => cos_lam hd (isVertex_all hj) g hg y
  have hS : ∀ g : LocalGL₃ u → A, IsRightInvariantUnder (IwH u l hl) g → ∀ y, opS u l hl i g y = ∑ o, g (y * parahoricCosetRep u l i o) - g y :=
    fun g hg y => by rw [← avR h1 h2 hd g hg y, doubleCosetOperator_parahoric_one_eq_add_opS h1 h2 hd g hg y]; abel
  have hUf : IsRightInvariantUnder (IwH u l hl) (opU u l hl j f) := rInv_doubleCosetOperator₂ _ _ _ f hf
  have hSf : IsRightInvariantUnder (IwH u l hl) (opS u l hl i f) := rInv_doubleCosetOperator₂ _ _ _ f hf
  rw [hS _ hUf, hU _ hSf]
  simp only [hS f hf, hU f hf, Finset.sum_sub_distrib]
  congr 1
  have e := (dbl1 h1 h2 hd hj hji f hf x).symm.trans (doubleCosetOperator_parahoric_lam_eq_sum h1 h2 hd hj hji f hf x)
  simp only [Fintype.sum_prod_type] at e
  calc _ = ∑ o, ∑ N, f (x * (parahoricCosetRep u l i o * upR u l hl j N)) := by simp only [mul_assoc]
    _ = ∑ o, ∑ N, f (x * (upR u l hl j N * parahoricCosetRep u l i o)) := e
    _ = ∑ N, ∑ o, f (x * (upR u l hl j N * parahoricCosetRep u l i o)) := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

end ReflectionUOperatorCommute
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃)
variable [Rank]

theorem iwahoriHeckeRelations_of_cosU (h : LevelDoubleCosetDecomposition) : IwahoriHeckeRelations := by
  intro E _ _ u l hl hd A _ f hf i h1 h2
  have hFP : IsRightInvariantUnder (ParahoricSubgroup u l hl (indicesExcept i)) (doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) 1 f) :=
    DoubleCosetRepresentatives₃.rInv_doubleCosetOperator₂ _ _ 1 f hf
  have hPI : ∀ g : LocalGL₃ u → A, IsRightInvariantUnder (ParahoricSubgroup u l hl (indicesExcept i)) g → IsRightInvariantUnder (IwH u l hl) g :=
    fun g hg x k hk => hg x k (SimpleReflectionElementaryMatrix.I_le_P hd hk)
  have hFs : ∀ x, doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) 1 f x = f x + opS u l hl i f x :=
    DoubleCosetAveraging.doubleCosetOperator_parahoric_one_eq_add_opS h1 h2 hd f hf
  have hT : ∀ x, opS u l hl i f x = doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) 1 f x - f x :=
    fun x => by rw [hFs]; abel
  have ha : IsRightInvariantUnder (IwH u l hl) (opS u l hl i f) := fun x k hk => by
    rw [hT, hT, hPI _ hFP x k hk, hf x k hk]
  refine ⟨ha, ?_, ReflectionUOperatorCommute.opS_opU_comm h u l hl hd f hf i h1 h2, HeckeBraidRelation.braid h u l hl hd f hf i h1 h2, ?_, ?_,
    fun hfP => ?_⟩
  · funext x
    have e1 := DoubleCosetAveraging.doubleCosetOperator_parahoric_one_eq_add_opS h1 h2 hd _ ha x
    rw [DoubleCosetAveraging.avR h1 h2 hd _ ha x] at e1
    have e2 : ∑ o, opS u l hl i f (x * DoubleCosetAveraging.parahoricCosetRep u l i o) =
        ∑ o, doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) 1 f (x * DoubleCosetAveraging.parahoricCosetRep u l i o) - ∑ o, f (x * DoubleCosetAveraging.parahoricCosetRep u l i o) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun o _ => hT _
    have e3 : ∑ o, doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) 1 f (x * DoubleCosetAveraging.parahoricCosetRep u l i o) =
        (l + 1) • doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) 1 f x := by
      rw [← DoubleCosetAveraging.avR h1 h2 hd _ (hPI _ hFP) x, DoubleCosetAveraging.doubleCosetOperator_parahoric_one_eq_succ_smul h1 h2 hd _ hFP x]
    have e4 : ∑ o, f (x * DoubleCosetAveraging.parahoricCosetRep u l i o) = doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) 1 f x :=
      (DoubleCosetAveraging.avR h1 h2 hd f hf x).symm
    rw [e2, e3, e4, hFs x] at e1
    have e5 : opS u l hl i (opS u l hl i f) x = (l + 1) • (f x + opS u l hl i f x) - (f x + opS u l hl i f x)
        - opS u l hl i f x := by rw [e1]; abel
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [e5, succ_nsmul, smul_add]; abel
  · funext x
    have hfin : (MulAction.orbit (MxH u l hl) ((1 : LocalGL₃ u) : LocalGL₃ u ⧸ IwH u l hl)).Finite :=
      (h E u l hl hd ∅).2.1 sAll 1
    have hTf : opS u l hl i f = (fun y => ∑ o, f (y * DoubleCosetAveraging.parahoricCosetRep u l i o)) - f := funext fun y => by
      rw [Pi.sub_apply, ← DoubleCosetAveraging.avR h1 h2 hd f hf y, hFs]; abel
    show doubleCosetOperator₄ (MxH u l hl) (IwH u l hl) 1 (opS u l hl i f) x = l • doubleCosetOperator₄ (MxH u l hl) (IwH u l hl) 1 f x
    rw [hTf, DoubleCosetAveraging.doubleCosetOperator_sub _ _ _ hfin, DoubleCosetRepresentatives₃.dbl (SimpleReflectionElementaryMatrix.I_le_P hd) (SimpleReflectionElementaryMatrix.le_K hd _) (DoubleCosetAveraging.reps h1 h2 hd) hfin f hf x,
      Fintype.card_option, Fintype.card_fin, succ_nsmul]
    abel
  · have e : f + opS u l hl i f = doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (IwH u l hl) 1 f := funext fun x => (hFs x).symm
    rw [e]; exact hFP
  · funext x
    rw [Pi.smul_apply, hT x, DoubleCosetAveraging.doubleCosetOperator_parahoric_one_eq_succ_smul h1 h2 hd f hfP x, succ_nsmul]; abel

end UnitaryVanishing
end
end
