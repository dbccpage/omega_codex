import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.Parabolic
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.UnipotentDomain

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open Matrix
variable {n a b : ℕ} {E : Type} [Field E] {g g' : GL (Fin n) E}

variable (n E) in
abbrev Coset := GL (Fin n) E ⧸ unipotents n E

theorem mk_inv_eq : ((g⁻¹ : GL (Fin n) E) : Coset n E) = (g'⁻¹ : GL (Fin n) E) ↔ ∃ y, g = upper y * g' := by
  simp only [QuotientGroup.eq, mem_unipotents, inv_inv, eq_mul_inv_iff_mul_eq, @eq_comm _ g]

theorem out_mk_inv (g : GL (Fin n) E) : ∃ y, ((g⁻¹ : GL (Fin n) E) : Coset n E).out⁻¹ = upper y * g := mk_inv_eq.1 (by simp)

def regular (c : (Coset a E × Coset b E) × (Fin a × Fin b → E)) : Coset (a + b) E :=
  ((weyl a b E * levi (c.1.1.out⁻¹, c.1.2.out⁻¹) * radical c.2)⁻¹ : GL _ E)

theorem regular_injective : Function.Injective (regular (a := a) (b := b) (E := E)) := by
  rintro ⟨⟨c, d⟩, x⟩ ⟨⟨c', d'⟩, x'⟩ e
  obtain ⟨y, e⟩ := mk_inv_eq.1 e
  obtain ⟨y₁, y₂, z, h⟩ := upper_weyl y
  replace e : levi (c.out⁻¹, d.out⁻¹) * radical x = (weyl a b E)⁻¹ * upper y * weyl a b E * (levi (c'.out⁻¹, d'.out⁻¹) * radical x') := by
    simpa only [mul_assoc, eq_inv_mul_iff_mul_eq] using e
  replace e := congr($(e).1)
  rw [Units.val_mul (_ * _), h] at e
  simp only [Units.val_mul, coe_levi, coe_radical, blocks_mul, blocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add] at e
  obtain ⟨p, q, r, s⟩ := e
  obtain rfl : 0 = z := by simpa [Matrix.mul_assoc, -coe_units_inv] using congr($r * c'.out.1)
  obtain rfl : c = c' := by simpa using mk_inv_eq.2 ⟨y₁, Units.ext p⟩
  obtain rfl : d = d' := by simpa using mk_inv_eq (g' := d'.out⁻¹).2 ⟨y₂, Units.ext (s.trans (by simp))⟩
  rw [← Matrix.mul_assoc, ← p] at q
  simpa [← Matrix.mul_assoc, -coe_units_inv, Function.curry_injective.eq_iff] using congr(c.out.1 * $q)

theorem mem_regular {c : Coset (a + b) E} : c ∈ Set.range regular ↔ minor c.out⁻¹ ≠ 0 := by
  refine ⟨?_, fun ne => ?_⟩
  · rintro ⟨c, rfl⟩
    rw [regular, (out_mk_inv _).choose_spec]
    simp [GeneralLinearGroup.det_ne_zero]
  obtain ⟨A, B, C, D, e⟩ := exists_blocks ((weyl a b E)⁻¹ * c.out⁻¹).1
  rw [minor_eq e] at ne
  obtain ⟨y, h⟩ := weyl_upper 0 0 (-C * A⁻¹)
  obtain ⟨m, x, k⟩ := exists_parabolic (g := (weyl a b E)⁻¹ * upper y * weyl a b E * ((weyl a b E)⁻¹ * c.out⁻¹))
    (by rw [Units.val_mul, h, e, blocks_mul, blocks_inj]; exact ⟨rfl, rfl, by simp [ne], rfl⟩)
  obtain ⟨y₁, p⟩ := out_mk_inv m.1
  obtain ⟨y₂, q⟩ := out_mk_inv m.2
  obtain ⟨z, r, -⟩ := weyl_levi y₁ y₂
  refine ⟨(((m.1⁻¹ : GL _ E), (m.2⁻¹ : GL _ E)), x), (mk_inv_eq (g' := c.out⁻¹).2 ⟨umul z y, ?_⟩).trans (by simp)⟩
  rw [p, q, ← Prod.mk_mul_mk, map_mul, ← mul_assoc, r, mul_assoc, ← k, upper_unipotentMul]; group

theorem jump_or (W : Submodule E (Fin n → E)) (i) :
    (∃ x ∈ W, x i ≠ 0 ∧ ∀ j > i, x j = 0) ∨ ∃ ξ : Fin n → E, (∀ x ∈ W, ξ ⬝ᵥ x = 0) ∧ ξ i ≠ 0 ∧ ∀ j < i, ξ j = 0 := by
  by_cases h : Pi.single i 1 ∈ W ⊔ .pi (.Ici i) fun _ => ⊥
  · obtain ⟨x, m, y, z, e⟩ := Submodule.mem_sup.1 h
    have (j) (l : i ≤ j) : x j = (Pi.single i 1 : _ → E) j := by simpa [← e] using z j l
    exact .inl ⟨x, m, by simp [this], fun j l => by simp [this j l.le, l.ne']⟩
  obtain ⟨f, ne, z⟩ := Submodule.exists_le_ker_of_notMem h
  refine .inr ⟨fun j => f (Pi.single j 1), fun x m => .trans ?_ (z (Submodule.mem_sup_left m)), ne,
    fun j l => z (Submodule.mem_sup_right fun k (m : i ≤ k) => by simp [(l.trans_le m).ne'])⟩
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp [dotProduct, mul_comm]

theorem exists_jump (W : Submodule E (Fin n → E)) {x ξ : Fin n → E} (m : x ∈ W) (k : ∀ x ∈ W, ξ ⬝ᵥ x = 0) (p : x ≠ 0) (q : ξ ≠ 0)
    (lt : ∀ i j, x i ≠ 0 → ξ j ≠ 0 → i < j) : ∃ x ∈ W, ∃ ξ : Fin n → E, (∀ x ∈ W, ξ ⬝ᵥ x = 0) ∧
      ∃ i j : Fin n, i.1 + 1 = j ∧ x i ≠ 0 ∧ ξ j ≠ 0 ∧ (∀ l > i, x l = 0) ∧ ∀ l < j, ξ l = 0 := by
  obtain ⟨i, p, p'⟩ := wellFounded_gt.has_min {i | x i ≠ 0} (Function.ne_iff.1 p)
  obtain ⟨j, q, q'⟩ := wellFounded_lt.has_min {i | ξ i ≠ 0} (Function.ne_iff.1 q)
  obtain ⟨l, ⟨o, y, m, r, r'⟩, max⟩ := wellFounded_gt.has_min {i | i < j ∧ ∃ x ∈ W, x i ≠ 0 ∧ ∀ j > i, x j = 0}
    ⟨i, lt _ _ p q, x, m, p, fun l h => by_contra (p' l · h)⟩
  by_cases e : l.1 + 1 = j
  · exact ⟨y, m, ξ, k, l, j, e, r, q, r', fun l h => by_contra (q' l · h)⟩
  obtain h | ⟨η, k, s, s'⟩ := jump_or W ⟨l + 1, by omega⟩
  · exact (max _ ⟨by grind, h⟩ (by grind)).elim
  · exact ⟨y, m, η, k, l, _, rfl, r, s, r', s'⟩

theorem exists_stabiliser {g : GL (Fin (a + b)) E} (z : minor g = 0) : ∃ (x : Fin a × Fin b → E) (y : Above (a + b) → E),
    simple y ≠ 0 ∧ g.1 * ((radical x).1 - 1) = ((upper y).1 - 1) * g := by
  rw [minor_def] at z
  obtain ⟨c, p, p'⟩ := exists_mulVec_eq_zero_iff.2 z
  obtain ⟨d, q, q'⟩ := exists_vecMul_eq_zero_iff.2 z
  let G := g.1.submatrix id (.castAdd b)
  have col (c) : G *ᵥ c = g.1 *ᵥ Fin.append c 0 := by ext; simp [G, mulVec, dotProduct, Fin.sum_univ_add]
  obtain ⟨_, ⟨c, rfl⟩, ξ, k, i, j, e, r, s, r', s'⟩ := exists_jump (LinearMap.range G.mulVecLin) (x := G *ᵥ c) (ξ := Fin.append d 0 ∘ (turn a b).symm) ⟨c, rfl⟩
    (by
      rintro _ ⟨x, rfl⟩
      rw [comp_equiv_symm_dotProduct, ← zero_dotProduct x, ← q', ← dotProduct_mulVec]
      simp [dotProduct, Fin.sum_univ_add, mulVec, G])
    (fun h => p (funext fun i => by simpa [col, -coe_units_inv] using congr((g⁻¹.1 *ᵥ $h) (.castAdd b i))))
    (fun h => q (funext fun i => by simpa using congr($h (turn a b (.castAdd b i))))) (by
      refine (turn a b).surjective.forall₂.2 fun i j => ?_
      induction i using Fin.addCases with
      | left i => exact fun h => (h congr($p' i)).elim
      | right i => induction j using Fin.addCases <;> simp [Fin.lt_def, -Fin.val_fin_lt]; omega)
  rw [mulVecLin_apply] at r r'
  refine ⟨flat (vecMulVec c fun l => (ξ ᵥ* g.1) (.natAdd a l)), entries (vecMulVec (G *ᵥ c) ξ), ?_, ?_⟩
  · rw [simple, Finset.sum_eq_single_of_mem ⟨(i, j), by grind⟩ (by simpa)]
    · exact mul_ne_zero r s
    rintro ⟨⟨i', j'⟩, l⟩ m ne
    simp only [entries, vecMulVec_apply]
    grind
  have : (upper (entries (vecMulVec (G *ᵥ c) ξ))).1 - 1 = vecMulVec (G *ᵥ c) ξ := by
    ext i' j'
    simp only [Matrix.sub_apply, upper_apply, one_apply, entries, vecMulVec_apply]
    grind
  rw [this, vecMulVec_mul, col, ← mul_vecMulVec, coe_radical, ← blocks_one]
  have (l : Fin a) : (ξ ᵥ* g.1) (.castAdd b l) = 0 := by simpa [G] using! k _ ⟨Pi.single l 1, rfl⟩
  congr 1
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [vecMulVec_apply, this]

end RamanujanBound.Change.Constant
