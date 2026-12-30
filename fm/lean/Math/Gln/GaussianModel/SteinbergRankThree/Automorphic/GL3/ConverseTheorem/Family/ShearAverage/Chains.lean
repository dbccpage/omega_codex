import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.BlockMatrices

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Matrix
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n r m p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F W W' : G k n → ℂ} {y : ℝ}

namespace Sharp
variable {s : ℕ} {S : Submodule k (Fin n → k)}

def IsInner (S : Submodule k (Fin n → k)) (i : Fin n) : Prop := ∃ s ∈ S, s i = 1 ∧ ∀ l < i, s l = 0

theorem exists_form {i : Fin n} (h : ¬IsInner S i) : ∃ w : Fin n → k, w i = 1 ∧ (∀ l > i, w l = 0) ∧ ∀ x ∈ S, x ⬝ᵥ w = 0 := by
  have : Pi.single i 1 ∉ S ⊔ Submodule.pi {l | l ≤ i} fun _ => ⊥ := fun mem => by
    obtain ⟨x, hx, y, hy, eq⟩ := Submodule.mem_sup.1 mem
    have key (l) (hl : l ≤ i) : x l = (Pi.single i 1 : Fin n → k) l := by rw [← eq, Pi.add_apply, show y l = 0 from hy l hl, add_zero]
    exact h ⟨x, hx, by simp [key], fun l hl => by simp [key l hl.le, hl.ne]⟩
  obtain ⟨f, ne, ker⟩ := Submodule.exists_le_ker_of_notMem this
  refine ⟨fun l => f (Pi.single l 1) / f (Pi.single i 1), div_self ne, fun l hl => div_eq_zero_iff.2 (.inl
    (ker (Submodule.mem_sup_right fun j (hj : j ≤ i) => by simp [(hj.trans_lt hl).ne]))), fun x hx => ?_⟩
  have : f x = 0 := ker (Submodule.mem_sup_left hx)
  rw [pi_eq_sum_univ' x] at this
  simp only [map_sum, map_smul, smul_eq_mul] at this
  simp only [dotProduct, ← mul_div_assoc, ← Finset.sum_div, this, zero_div]

theorem le_finrank (hr : r ≤ n) (h : ∀ i : Fin r, IsInner S (i.castLE hr)) : r ≤ Module.finrank k S := by
  choose x mem one zero using h
  have tri : (Matrix.of fun i j : Fin r => x i (j.castLE hr)).BlockTriangular id := fun i j h => zero i _ h
  have ind := linearIndependent_rows_of_det_ne_zero (A := .of fun i j : Fin r => x i (j.castLE hr))
    (by simp [det_of_isUpperTriangular tri, one])
  simpa using (LinearIndependent.of_comp (v := fun i => (⟨x i, mem i⟩ : S))
    (LinearMap.funLeft k k (Fin.castLE hr) ∘ₗ S.subtype) ind).fintype_card_le_finrank

theorem eq_zero_of_inner (h : ∀ i j : Fin n, i.1 + 1 = j.1 → IsInner S j → IsInner S i) {x : Fin n → k} (hx : x ∈ S)
    (zero : ∀ l : Fin n, l < Module.finrank k S → x l = 0) : x = 0 := by
  have down (d) : ∀ i j : Fin n, i.1 + d = j.1 → IsInner S j → IsInner S i := by
    induction d with
    | zero => exact fun i j e hj => Fin.ext e ▸ hj
    | succ d ih => exact fun i j e hj => h i ⟨i + 1, by omega⟩ rfl (ih _ j (by simp only; omega) hj)
  funext j
  induction j using WellFoundedLT.induction with | _ j ih
  by_contra ne
  exact ne (zero j (le_finrank (r := j + 1) j.2 fun i => down (j - i) _ j (by simp only [Fin.val_castLE]; omega)
    ⟨(x j)⁻¹ • x, S.smul_mem _ hx, inv_mul_cancel₀ ne, fun l hl => by simp [ih l hl]⟩))

theorem exists_transvection {w x : Fin n → k} {i j : Fin n} (e : i.1 + 1 = j.1) (w1 : w i = 1) (w0 : ∀ l > i, w l = 0)
    (x1 : x j = 1) (x0 : ∀ l < j, x l = 0) (a : Adele k) :
    ∃ u ∈ Uni k n, generic ψ u = ψ a ∧ u.1 = 1 + a • (vecMulVec w x).map (principal k) := by
  set M := 1 + a • (vecMulVec w x).map (principal k)
  have off (p q) (h : i < p ∨ q < j) : M p q = (1 : Matrix _ _ (Adele k)) p q := by
    rcases h with h | h
    · simp [M, vecMulVec_apply, w0 p h]
    · simp [M, vecMulVec_apply, x0 q h]
  have tri : M.BlockTriangular id := fun p q (h : q < p) => (off p q (by omega)).trans (one_apply_ne h.ne')
  refine ⟨GeneralLinearGroup.mk'' M (by simp [det_of_isUpperTriangular tri, fun p => off p p (by omega)]),
    fun p q h => off p q (by omega), congrArg (fun a => (ψ a : ℂ)) ?_, rfl⟩
  change ∑ p : Fin n, ∑ q : Fin n with p.1 + 1 = q.1, M p q = a
  rw [Fintype.sum_eq_single i, Finset.sum_eq_single_of_mem j (by simpa)]
  · simp [M, vecMulVec_apply, w1, x1, one_apply_ne (show i ≠ j by omega)]
  · exact fun q hq ne => (ne (by have := (Finset.mem_filter.1 hq).2; omega)).elim
  · refine fun p ne => Finset.sum_eq_zero fun q hq => ?_
    have := (Finset.mem_filter.1 hq).2
    exact (off p q (by omega)).trans (one_apply_ne (by omega))

def ShearsInto (f : Fin r → Fin n) (g : G k n) : Prop :=
  ∀ i j, i ∈ Set.range f ∨ j ∉ Set.range f → g i j = (1 : Matrix _ _ (Adele k)) i j

theorem eq_zero_of_good (hψ : IsChar p₀ ψ) (γ : GL (Fin n) k) {f : Fin r → Fin n} (hf : f.Injective)
    (good : ∀ u ∈ Uni k n, ShearsInto f ((ofGlobal γ)⁻¹ * u * ofGlobal γ) → generic ψ u = 1) {c : Fin r → k}
    (zero : ∀ l : Fin n, l < r → ∑ i, c i * (γ⁻¹).1 (f i) l = 0) : c = 0 := by
  set A := (γ⁻¹).1.submatrix f id
  have hA : A * γ.1 = (1 : Matrix _ _ k).submatrix f id := by rw [← Units.inv_mul γ]; rfl
  have : c ᵥ* A = 0 := by
    refine eq_zero_of_inner (S := LinearMap.range A.vecMulLinear) ?_ ⟨c, rfl⟩ fun l hl =>
      zero l (hl.trans_le (by simpa using A.vecMulLinear.finrank_range_le))
    rintro i j e ⟨_, ⟨b, rfl⟩, x1, x0⟩
    by_contra h
    obtain ⟨w, w1, w0, perp⟩ := exists_form h
    obtain ⟨a, ha⟩ := hψ.exists_ne_one (one_ne_zero (α := k))
    obtain ⟨u, hu, gen, eq⟩ := exists_transvection (ψ := ψ) e w1 w0 x1 x0 (principal k 1 * (a, 0))
    refine ha (Circle.coe_eq_one.1 (gen.symm.trans (good u hu fun p q h => ?_)))
    have co (γ : GL (Fin n) k) : (ofGlobal γ).1 = γ.1.map (principal k) := rfl
    rw [Units.val_mul, Units.val_mul, eq, mul_add, add_mul, mul_one, Units.inv_mul, Matrix.mul_smul, Matrix.smul_mul, ← map_inv,
      co, co, ← Matrix.map_mul, ← Matrix.map_mul, mul_vecMulVec, vecMulVec_mul, Matrix.add_apply, Matrix.smul_apply, map_apply,
      vecMulVec_apply, add_eq_left, (mul_eq_zero (M₀ := k)).2, map_zero, smul_zero]
    refine h.imp (by rintro ⟨p, rfl⟩; exact perp (A p) ⟨Pi.single p 1, single_one_vecMul p A⟩) fun h => ?_
    rw [vecMulLinear_apply, vecMul_vecMul, hA]
    change ∑ l, b l * (1 : Matrix _ _ k) (f l) q = 0
    exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (one_apply_ne fun e => h ⟨l, e⟩)
  funext i
  replace this := congrArg (fun x => (x ᵥ* γ.1) (f i)) this
  simp only [vecMul_vecMul, hA, zero_vecMul] at this
  simpa [vecMul, dotProduct, one_apply, hf.eq_iff] using this

theorem exists_eq_block (e : r + s = n) {g : G k n} (h : ShearsInto (fun i => split e (.inl i)) g) : ∃ x, g = block e 1 x 1 := by
  refine ⟨.of fun i j => g (split e (.inr i)) (split e (.inl j)), Units.ext (Matrix.ext fun i j => ?_)⟩
  obtain ⟨i | i, rfl⟩ := (split e).surjective i <;> obtain ⟨j | j, rfl⟩ := (split e).surjective j
  case inr.inl => simp
  all_goals rw [h _ _ (by simp)]; simp [one_apply]

def upper (e : r + s = n) (x : Fin s → Fin r → Adele k) : G k n := transp (block e 1 (.of x) 1)

theorem upper_mem (e : r + s = n) (x) : upper e x ∈ Rad k n r := fun i j h => by
  obtain ⟨i | i, rfl⟩ := (split e).surjective i <;> obtain ⟨j | j, rfl⟩ := (split e).surjective j
  case inl.inr => simp at h
  all_goals simp [upper, one_apply, eq_comm]

def Good {X : Type} (ψ : AddChar (Adele k) Circle) (Y : X → G k n) (γ : G k n) : Prop :=
  ∀ x, ∀ u ∈ Uni k n, γ * Y x = u * γ → generic ψ u = 1

theorem not_good_upper (hψ : IsChar p₀ ψ) (e : r + (m + 1) = n) (hr : 0 < r) {γ : G k n} (hγ : γ ∈ global k n ⊓ MirabolicSubgroup₄ k n) :
    ¬Good ψ (upper e) γ := fun good => by
  obtain ⟨⟨γ, rfl⟩, mir⟩ := hγ
  have := eq_zero_of_good hψ γ (f := fun i => split e (.inr i)) ((split e).injective.comp Sum.inr_injective)
    (c := Pi.single (Fin.last m) 1) (fun u hu h => ?_) fun l hl => ?_
  · simpa using congrFun this (Fin.last m)
  · obtain ⟨x, hx⟩ := exists_eq_block e (g := transp ((ofGlobal γ)⁻¹ * u * ofGlobal γ)) fun i j hij => by
      rw [transp_apply, h j i]
      · simp [one_apply, eq_comm]
      · obtain ⟨i | i, rfl⟩ := (split e).surjective i <;> obtain ⟨j | j, rfl⟩ := (split e).surjective j <;> simp at hij ⊢
    refine good x u hu ?_
    change ofGlobal γ * transp (block e 1 x 1) = u * ofGlobal γ
    rw [← hx, transp_transp]
    group
  · have : (ofGlobal γ⁻¹ : G k n) ∈ MirabolicSubgroup₄ k n := map_inv ofGlobal γ ▸ inv_mem mir
    generalize γ⁻¹ = δ at this
    simpa [Pi.single_apply] using (this (split e (.inr (Fin.last m))) l (by simp; omega)).trans
      (one_apply_ne (by simp only [ne_eq, Fin.ext_iff, val_split_inr, Fin.val_last]; omega))

theorem good_block (e : r + (m + 1) = n) (h : G k r) (x g) : Good ψ (shear e) (block e h x g) := fun y u _ eq => by
  rw [← mul_inv_eq_of_eq_mul eq, shear, block_inv, block_mul, block_mul, generic_block]
  simp

theorem exists_block_of_good (hψ : IsChar p₀ ψ) (e : r + (m + 1) = n) {γ : G k n} (hγ : γ ∈ global k n ⊓ MirabolicSubgroup₄ k n)
    (good : Good ψ (shear e) γ) : ∃ u ∈ global k n ⊓ Uni k n, ∃ h x g, u * γ = block e h x g := by
  obtain ⟨⟨γ, rfl⟩, mir⟩ := hγ
  let A := (γ⁻¹).1.submatrix (fun i => split e (.inl i)) fun i => split e (.inl i)
  have unit : IsUnit A := vecMul_injective_iff_isUnit.1 <| (injective_iff_map_eq_zero A.vecMulLinear).2 fun c hc => by
    refine eq_zero_of_good hψ γ (f := fun i => split e (.inl i)) ((split e).injective.comp Sum.inl_injective)
      (fun u hu h => ?_) fun l hl => ?_
    · obtain ⟨x, hx⟩ := exists_eq_block e h
      have last := ((block_mem_Mir e 1 x 1 m.succ_pos).1 (hx ▸ mul_mem (mul_mem (inv_mem mir) (Uni_le_Mir hu)) mir)).1
      have : block e 1 x 1 = shear e fun i => x i.castSucc := congrArg (block e 1 · 1) (Matrix.ext fun i j => by
        induction i using Fin.lastCases <;> simp [last (Fin.last m) j rfl])
      refine good (fun i => x i.castSucc) u hu ?_
      rw [← this, ← hx, ofGlobal]
      group
    · rw [show l = split e (.inl ⟨l, hl⟩) from Fin.ext (by simp)]
      exact congrFun hc ⟨l, hl⟩
  choose x hx using fun j => mulVec_surjective_iff_isUnit.2 unit fun i => -(γ⁻¹).1 (split e (.inl i)) (split e (.inr j))
  obtain ⟨h, z, g, eq⟩ := exists_block e (a := ofGlobal γ⁻¹ * upper e fun i j => principal k (x i j)) fun i j => by
    have := congrArg (principal k) (add_eq_zero_iff_eq_neg.2 (congrFun (hx j) i))
    simp only [A] at this
    generalize γ⁻¹ = δ at this
    simpa [mul_apply, sum_split e, upper, one_apply, mulVec, dotProduct, -map_eq_zero] using this
  refine ⟨(upper e fun i j => principal k (x i j))⁻¹, inv_mem ⟨transp_mem_global ((block_mem_global e _ _ _).2
    ⟨one_mem _, fun i j => ⟨_, rfl⟩, one_mem _⟩), Rad_le_Uni (upper_mem e _)⟩, _, _, _, Eq.trans ?_ (block_inv e h z g)⟩
  rw [← eq, map_inv, ofGlobal]
  group

end Sharp

end AutomorphicGLn.Family
