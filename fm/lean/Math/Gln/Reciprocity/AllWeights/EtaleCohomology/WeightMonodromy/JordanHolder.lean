import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Defs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.BlockTriangularMatrices

noncomputable section

open Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace JordanHolder

variable {k ι : Type} [Field k] {r : ℕ}

def Stable (T : ι → Matrix (Fin r) (Fin r) k) (U : Submodule k (Fin r → k)) : Prop := ∀ g, ∀ v ∈ U, T g *ᵥ v ∈ U

variable {T : ι → Matrix (Fin r) (Fin r) k}

theorem Stable.inf {U V} (h : Stable T U) (h' : Stable T V) : Stable T (U ⊓ V) :=
  fun g v hv => ⟨h g v hv.1, h' g v hv.2⟩

theorem Stable.sup {U V} (h : Stable T U) (h' : Stable T V) : Stable T (U ⊔ V) := by
  intro g v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [mulVec_add]
  exact Submodule.add_mem_sup (h g a ha) (h' g b hb)

theorem stable_bot : Stable T ⊥ := by
  intro g v hv
  rw [Submodule.mem_bot] at hv ⊢
  rw [hv, mulVec_zero]

theorem exists_step (U : Submodule k (Fin r → k)) : ∃ U', Stable T U' ∧ U ≤ U' ∧ (U = U' → U = ⊤) ∧
    ∀ X, Stable T X → U ≤ X → X ≤ U' → X = U ∨ X = U' := by
  by_cases top : U = ⊤
  · exact ⟨⊤, fun _ _ _ => trivial, le_top, id, fun X _ h _ => .inr (top_le_iff.1 (top ▸ h))⟩
  obtain ⟨U', ⟨st, lt⟩, min⟩ := (wellFounded_lt (α := Submodule k (Fin r → k))).has_min {X | Stable T X ∧ U < X}
    ⟨⊤, fun _ _ _ => trivial, lt_top_iff_ne_top.2 top⟩
  refine ⟨U', st, lt.le, fun h => absurd h lt.ne, fun X hX h h' => ?_⟩
  rcases h.eq_or_lt with h | h
  · exact .inl h.symm
  · exact .inr (h'.eq_or_lt.resolve_right (min X ⟨hX, h⟩))

variable (T) in
theorem exists_flag : ∃ (W : ℕ → Submodule k (Fin r → k)) (N : ℕ), Monotone W ∧ W 0 = ⊥ ∧ W N = ⊤ ∧ (∀ i, Stable T (W i)) ∧
    ∀ i X, Stable T X → W i ≤ X → X ≤ W (i + 1) → X = W i ∨ X = W (i + 1) := by
  choose next st le top cov using exists_step (T := T)
  let W : ℕ → Submodule k (Fin r → k) := fun n => Nat.rec ⊥ (fun _ U => next U) n
  have mono : Monotone W := monotone_nat_of_le_succ fun n => le (W n)
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition (α := Submodule k (Fin r → k)) ⟨W, mono⟩
  refine ⟨W, N, mono, rfl, top _ (hN (N + 1) N.le_succ), fun i => ?_, fun i => cov (W i)⟩
  cases i with
  | zero => exact stable_bot
  | succ i => exact st (W i)

variable (k) in
def level (μ : Fin r → ℕ) (i : ℕ) : Submodule k (Fin r → k) where
  carrier := {y | ∀ b, μ b ≠ i → y b = 0}
  add_mem' h h' b hb := by simp [h b hb, h' b hb]
  zero_mem' _ _ := rfl
  smul_mem' c _ h b hb := by simp [h b hb]

def part (μ : Fin r → ℕ) (i : ℕ) : (Fin r → k) →ₗ[k] (Fin r → k) where
  toFun y b := if μ b = i then y b else 0
  map_add' x y := by ext b; by_cases h : μ b = i <;> simp [h]
  map_smul' c y := by ext b; by_cases h : μ b = i <;> simp [h]

variable {μ : Fin r → ℕ}

theorem part_apply (i) (y : Fin r → k) (b) : part μ i y b = if μ b = i then y b else 0 := rfl

theorem part_eq {i} {y : Fin r → k} (h : y ∈ level k μ i) : part μ i y = y := by
  ext b
  rw [part_apply]
  split_ifs with hb
  · rfl
  · exact (h b hb).symm

theorem part_mulVec {M : Matrix (Fin r) (Fin r) k} (h : IsTri μ μ M) {i} {y : Fin r → k} (hy : ∀ b, i < μ b → y b = 0) :
    part μ i (M *ᵥ y) = grade μ μ M *ᵥ part μ i y := by
  ext a
  simp only [part_apply, mulVec, dotProduct, grade_apply]
  split_ifs with ha
  · refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy (μ b) i with hb | hb | hb
    · simp [h a b (ha ▸ hb)]
    · simp [ha, hb]
    · simp [hy b hb]
  · refine (Finset.sum_eq_zero fun b _ => ?_).symm
    by_cases hb : μ b = i
    · simp [ha, hb]
    · simp [hb]

theorem stable_level (i) : Stable (fun g => grade μ μ (T g)) (level k μ i) := by
  intro g y hy a ha
  simp only [mulVec, dotProduct, grade_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : μ b = i
  · simp [ha, hb]
  · simp [hy b hb]

theorem exists_isCompl (st : ∀ i, Stable T (level k μ i))
    (simple : ∀ i S, Stable T S → S ≤ level k μ i → S = ⊥ ∨ S = level k μ i) {X} (hX : Stable T X) :
    ∃ X', Stable T X' ∧ IsCompl X X' := by
  obtain ⟨X', ⟨hX', dis⟩, max⟩ := (wellFounded_gt (α := Submodule k (Fin r → k))).has_min {Y | Stable T Y ∧ Disjoint X Y}
    ⟨⊥, stable_bot, disjoint_bot_right⟩
  have le (i) : level k μ i ≤ X ⊔ X' := by
    rcases simple i _ ((hX.sup hX').inf (st i)) inf_le_right with h | h
    · have : X' = X' ⊔ level k μ i := le_sup_left.eq_or_lt.resolve_right
        (max _ ⟨hX'.sup (st i), dis.disjoint_sup_right_of_disjoint_sup_left (disjoint_iff.2 h)⟩)
      exact (le_sup_right.trans this.ge).trans le_sup_right
    · exact inf_eq_right.1 h
  refine ⟨X', hX', dis, codisjoint_iff_le_sup.2 fun y _ => ?_⟩
  rw [← Finset.univ_sum_single y]
  refine Submodule.sum_mem _ fun b _ => le (μ b) fun c hc => ?_
  exact Pi.single_eq_of_ne (fun h => hc (congrArg μ h)) _

theorem simple_level {W : ℕ → Submodule k (Fin r → k)} {Q : GL (Fin r) k} (ad : IsAdapted W Q μ) (mono : Monotone W) (bot : W 0 = ⊥)
    (st : ∀ i, Stable T (W i)) (cov : ∀ i X, Stable T X → W i ≤ X → X ≤ W (i + 1) → X = W i ∨ X = W (i + 1))
    (i S) (hS : Stable (fun g => grade μ μ ((Q⁻¹).val * T g * Q.val)) S) (le : S ≤ level k μ i) : S = ⊥ ∨ S = level k μ i := by
  cases i with
  | zero => exact .inl ((Submodule.eq_bot_iff _).2 fun y hy => funext fun b => le hy b (ad.pos bot b).ne')
  | succ j =>
  have left (y : Fin r → k) : (Q⁻¹).val *ᵥ Q.val *ᵥ y = y := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have onto (x : Fin r → k) : ∃ y, x = Q.val *ᵥ y := ⟨(Q⁻¹).val *ᵥ x, by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  let U : Submodule k (Fin r → k) := W (j + 1) ⊓ S.comap (part μ (j + 1) ∘ₗ (Q⁻¹).val.mulVecLin)
  have mem (x) : x ∈ U ↔ x ∈ W (j + 1) ∧ part μ (j + 1) ((Q⁻¹).val *ᵥ x) ∈ S := Iff.rfl
  have up {y} (hy : y ∈ level k μ (j + 1)) : Q.val *ᵥ y ∈ W (j + 1) := (ad _ _).2 fun b hb => hy b hb.ne'
  have hU : Stable T U := by
    intro g x hx
    obtain ⟨y, rfl⟩ := onto x
    rw [mem] at hx ⊢
    refine ⟨st _ g _ hx.1, ?_⟩
    rw [mulVec_mulVec, mulVec_mulVec, part_mulVec (ad.isTri fun i => st i g) ((ad _ _).1 hx.1)]
    exact hS g _ (left y ▸ hx.2)
  have low : W j ≤ U := by
    intro x hx
    obtain ⟨y, rfl⟩ := onto x
    refine (mem _).2 ⟨mono j.le_succ hx, ?_⟩
    have : part μ (j + 1) y = 0 := by
      ext b
      rw [part_apply]
      split_ifs with hb
      · exact (ad _ _).1 hx b (by omega)
      · rfl
    rw [left, this]
    exact S.zero_mem
  rcases cov j U hU low inf_le_left with h | h
  · refine .inl ((Submodule.eq_bot_iff _).2 fun y hy => funext fun b => ?_)
    have : Q.val *ᵥ y ∈ U := (mem _).2 ⟨up (le hy), by rwa [left, part_eq (le hy)]⟩
    by_cases hb : μ b = j + 1
    · exact (ad _ _).1 (h ▸ this) b (by omega)
    · exact le hy b hb
  · refine .inr (le.antisymm fun y hy => ?_)
    have := ((mem _).1 (h.ge (up hy))).2
    rwa [left, part_eq hy] at this

theorem continuous_grade [TopologicalSpace k] : Continuous (grade μ μ : Matrix (Fin r) (Fin r) k → Matrix (Fin r) (Fin r) k) := by
  refine continuous_matrix fun a b => ?_
  simp only [grade_apply]
  split_ifs
  · exact continuous_id.matrix_elem a b
  · exact continuous_const

end JordanHolder

variable {ℓ r : ℕ} [Fact ℓ.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ : Γ →* GL (Fin r) (PadicAlgCl ℓ)}

theorem exists_graded (cont : Continuous ρ) : ∃ (P : GL (Fin r) (PadicAlgCl ℓ)) (lam : Fin r → ℕ) (ρ' : Γ →* GL (Fin r) (PadicAlgCl ℓ)),
    (∀ a, 0 < lam a) ∧ (∀ g, IsTri lam lam (P.val * (ρ g).val * (P⁻¹).val)) ∧
    (∀ g, (ρ' g).val = grade lam lam (P.val * (ρ g).val * (P⁻¹).val)) ∧ IsSemisimplification ρ ρ' := by
  obtain ⟨W, N, mono, bot, top, st, cov⟩ := JordanHolder.exists_flag fun g => (ρ g).val
  obtain ⟨Q, μ, ad⟩ := exists_isAdapted mono top
  have tri (g) : IsTri μ μ ((Q⁻¹).val * (ρ g).val * Q.val) := ad.isTri fun i => st i g
  let φ : Γ →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ) :=
    { toFun g := grade μ μ ((Q⁻¹).val * (ρ g).val * Q.val)
      map_one' := by rw [map_one, Units.val_one, mul_one, Units.inv_mul, grade_one]
      map_mul' g h := by
        rw [← (tri g).grade_mul (tri h), ρ.map_mul, Units.val_mul]
        simp only [mul_assoc, Units.mul_inv_cancel_left] }
  obtain ⟨c, c'⟩ := Units.continuous_iff.1 cont
  refine ⟨Q⁻¹, μ, φ.toHomUnits, ad.pos bot, tri, fun _ => rfl, Units.continuous_iff.2 ⟨?_, ?_⟩, fun g => ?_, fun X hX => ?_⟩
  · exact JordanHolder.continuous_grade.comp ((continuous_const.mul c).mul continuous_const)
  · refine ((JordanHolder.continuous_grade (μ := μ)).comp
      (((continuous_const (y := (Q⁻¹).val)).mul c').mul (continuous_const (y := Q.val)))).congr fun g => ?_
    change grade μ μ ((Q⁻¹).val * ((ρ g)⁻¹).val * Q.val) = _
    rw [← map_inv, ← map_inv]
    rfl
  · refine (tri g).charpoly_grade.trans ?_
    rw [charpoly_mul_comm, Units.mul_inv_cancel_left]
  · exact JordanHolder.exists_isCompl (T := fun g => grade μ μ ((Q⁻¹).val * (ρ g).val * Q.val))
      JordanHolder.stable_level (JordanHolder.simple_level ad mono bot st cov) hX

theorem exists_isSemisimplification (cont : Continuous ρ) : ∃ ρ', IsSemisimplification ρ ρ' :=
  let ⟨_, _, ρ', _, _, _, h⟩ := exists_graded cont
  ⟨ρ', h⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
