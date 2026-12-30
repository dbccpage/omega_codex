import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.FlickerUnfolding
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
open Matrix

def adelicTransvection₂ (x y : Fin n → Adele k) (h : y ⬝ᵥ x = 0) : G k n :=
  ⟨1 + vecMulVec x y, 1 - vecMulVec x y, by simp [add_mul, mul_sub, vecMulVec_mul_vecMulVec, h],
    by simp [sub_mul, mul_add, vecMulVec_mul_vecMulVec, h]⟩

theorem exists_adelicTransvection₂ {x y : Fin n → Adele k} (i : Fin n) (hx : ∀ j, i < j → x j = 0) (hy : ∀ j ≤ i, y j = 0) :
    ∃ u ∈ Uni k n, u.1 = 1 + vecMulVec x y := by
  have z (a b) (h : b ≤ a) : x a * y b = 0 := by
    rcases lt_or_ge i a with l | l
    · simp [hx a l]
    · simp [hy b (h.trans l)]
  exact ⟨adelicTransvection₂ x y (Finset.sum_eq_zero fun j _ => by rw [mul_comm, z j j le_rfl]),
    fun a b h => by simp [adelicTransvection₂, vecMulVec_apply, z a b h], rfl⟩

variable [IsImaginaryQuadratic k]

theorem exists_parts {δ : k} (hδ : ∀ x : ℚ, δ ≠ x) : ∃ re im : k →ₗ[ℚ] ℚ, (∀ x, re x + δ * im x = x) ∧
    ∀ a b : ℚ, re (a + δ * b) = a ∧ im (a + δ * b) = b := by
  let f : ℚ × ℚ →ₗ[ℚ] k := (LinearMap.toSpanSingleton ℚ k 1).coprod (LinearMap.toSpanSingleton ℚ k δ)
  have ap (p) : f p = p.1 + δ * p.2 := by simp [f, Rat.smul_def, mul_comm]
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun ⟨a, b⟩ h => by
    rw [ap] at h
    obtain rfl : b = 0 := by_contra fun ne => hδ (-a / b) (by
      have : (b : k) ≠ 0 := by simpa
      push_cast; field_simp; linear_combination h)
    simpa using h
  let e := f.linearEquivOfInjective inj (by simp [IsImaginaryQuadratic.degree])
  refine ⟨LinearMap.fst ℚ ℚ ℚ ∘ₗ e.symm.toLinearMap, LinearMap.snd ℚ ℚ ℚ ∘ₗ e.symm.toLinearMap,
    fun x => (ap _).symm.trans (e.apply_symm_apply x), fun a b => ?_⟩
  simp [e.symm_apply_eq.2 (ap (a, b)).symm]

variable (ψ) in
def IsRelevant (a : G k n) : Prop := ∀ u ∈ Uni k n, a⁻¹ * u * a ∈ real k n → generic ψ u = 1

omit [IsImaginaryQuadratic k] in
theorem IsRelevant.mul {a u : G k n} (h : IsRelevant ψ a) (hu : u ∈ Uni k n) : IsRelevant ψ (u * a) := fun w hw r => by
  have := h (u⁻¹ * w * u) (mul_mem (mul_mem (inv_mem hu) hw) hu) (by simpa [mul_assoc] using r)
  rwa [generic_mul (mul_mem (inv_mem hu) hw) hu, generic_mul (inv_mem hu) hw, mul_right_comm,
    ← generic_mul (inv_mem hu) hu, inv_mul_cancel, generic_one, one_mul] at this

theorem IsRelevant.step (hψ : IsChar p₀ ψ) {a : G k n} (h : IsRelevant ψ a) (ha : a ∈ global k n) {i i' : Fin n}
    (hi : i.1 + 1 = i') (rows : ∀ j, i < j → ∀ l, a j l ∈ realAdeles k) :
    ∃ u ∈ global k n ⊓ Uni k n, ∀ j, i ≤ j → ∀ l, (u * a) j l ∈ realAdeles k := by
  choose A hA using mem_global_iff.1 ha
  obtain ⟨δ, hδ⟩ : ∃ δ : k, ∀ x : ℚ, δ ≠ x := ⟨intGen k, fun x h => (im_intGen_pos k).ne' (emb_im_eq_zero_iff.2 ⟨x, h⟩)⟩
  obtain ⟨re, im, sum, parts⟩ := exists_parts hδ
  have rat (j : Set.Ioi i) (l) : ∃ x : ℚ, A j l = x := principal_mem_realAdeles_iff.1 (hA j l ▸ rows j j.2 l)
  choose R hR using rat
  have mem : (fun l => im (A i l)) ∈ Submodule.span ℚ (Set.range R) := by
    by_contra no
    obtain ⟨f, ne, bot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem no inferInstance
    obtain ⟨c, hc⟩ : ∃ c : Fin n → ℚ, ∀ x, f x = ∑ l, x l * c l := ⟨_, f.pi_apply_eq_sum_univ⟩
    have zero (j) : f (R j) = 0 := LinearMap.le_ker_iff_map.2 bot (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨z, hz⟩ := hψ.exists_real_ne_one (a := ∑ l, A i l * c l) fun m e => ne (by
      have := (parts m 0).2
      simp only [mul_comm (A i _), ← Rat.smul_def] at e
      simpa [← e, hc, mul_comm] using this)
    have rz : (((z : ℂ), 0) : Adele k) ∈ realAdeles k := ofReal_mem_realAdeles z (zero_mem _)
    generalize (((z : ℂ), 0) : Adele k) = z at hz rz
    let x (l : Fin n) := principal k (c l) * z
    have ax (j) : (a.1 *ᵥ x) j = principal k (∑ l, A j l * c l) * z := by
      simp [mulVec, dotProduct, x, ← hA, Finset.sum_mul, mul_assoc]
    obtain ⟨u, hu, eq⟩ := exists_adelicTransvection₂ (x := a.1 *ᵥ x) (y := Pi.single i' 1) i (fun j hj => by
      have := congrArg (Rat.cast : ℚ → k) (zero ⟨j, hj⟩)
      simp only [hc, Rat.cast_sum, Rat.cast_mul, ← hR, Rat.cast_zero] at this
      rw [ax, this, map_zero, zero_mul]) fun j hj => Pi.single_eq_of_ne (by omega) _
    refine hz (Circle.coe_eq_one.1 (Eq.trans ?_ (h u hu (mem_real_iff.2 fun j l => ?_))))
    · symm
      rw [generic, Finset.sum_eq_single i, Finset.sum_eq_single_of_mem i' (by simpa using hi)]
      · simp [eq, vecMulVec_apply, one_apply_ne (show i ≠ i' by omega), ax]
      · exact fun l hl ne => absurd (Finset.mem_filter.1 hl).2 (by omega)
      · refine fun j _ ne => Finset.sum_eq_zero fun l hl => ?_
        have := (Finset.mem_filter.1 hl).2
        simp [eq, vecMulVec_apply, one_apply_ne (show j ≠ l by omega), show l ≠ i' by omega]
      · simp
    · have : (a⁻¹ * u * a).1 = 1 + vecMulVec x (a.1 i') := by
        rw [Units.val_mul, Units.val_mul, eq, mul_add, add_mul, mul_one, mul_vecMulVec, vecMulVec_mul, mulVec_mulVec,
          Units.inv_mul, one_mulVec, single_one_vecMul]
        rfl
      rw [this]
      exact add_mem (mem_real_iff.1 (one_mem _) j l) (mul_mem (mul_mem (ratCast_mem_realAdeles _) rz) (rows i' (by omega) l))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 mem
  let y (j : Fin n) : k := if h : i < j then -δ * c ⟨j, h⟩ else 0
  obtain ⟨u, hu, eq⟩ := exists_adelicTransvection₂ (x := Pi.single i 1) (y := fun j => principal k (y j)) i
    (fun j hj => Pi.single_eq_of_ne hj.ne' _) fun j hj => by simp [y, hj.not_gt]
  refine ⟨u, ⟨mem_global_iff.2 fun j l => ⟨(if j = l then 1 else 0) + if j = i then y l else 0, ?_⟩, hu⟩, fun j hj l => ?_⟩
  · simp [eq, vecMulVec_apply, one_apply, Pi.single_apply, apply_ite (principal k)]
  rw [Units.val_mul, eq, add_mul, one_mul, vecMulVec_mul, Matrix.add_apply, vecMulVec_apply]
  obtain rfl | lt := hj.eq_or_lt
  · have : ∑ j, y j * A j l = -δ * im (A i l) := by
      rw [← congrFun hc l, Finset.sum_apply, Rat.cast_sum, Finset.mul_sum]
      refine (Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun j hj => ?_) fun j => ?_).symm
      · simp [y, show ¬i < j from fun h => hj ⟨⟨j, h⟩, rfl⟩]
      · simp [y, show i < j from j.2, ← hR, mul_assoc]
    convert ratCast_mem_realAdeles (k := k) (re (A i l)) using 1
    rw [show (re (A i l) : k) = A i l + ∑ j, y j * A j l by linear_combination sum (A i l) - this]
    simp [vecMul, dotProduct, hA]
  · simpa [lt.ne'] using rows j lt l

theorem IsRelevant.exists_real (hψ : IsChar p₀ ψ) {a : G k n} (h : IsRelevant ψ a) (ha : a ∈ global k n ⊓ MirabolicSubgroup₄ k n) :
    ∃ u ∈ global k n ⊓ Uni k n, u * a ∈ real k n := by
  have key (m : ℕ) : ∃ u ∈ global k n ⊓ Uni k n, ∀ j : Fin n, n ≤ j + 1 + m → ∀ l, (u * a) j l ∈ realAdeles k := by
    induction m with
    | zero =>
      refine ⟨1, one_mem _, fun j hj l => ?_⟩
      rw [one_mul, ha.2 j l (by omega)]
      exact mem_real_iff.1 (one_mem _) j l
    | succ m ih =>
      obtain ⟨u, hu, rows⟩ := ih
      by_cases l : n ≤ m + 1
      · exact ⟨u, hu, fun j _ => rows j (by omega)⟩
      obtain ⟨w, hw, r⟩ := (h.mul hu.2).step hψ (mul_mem hu.1 ha.1) (i := ⟨n - m - 2, by omega⟩) (i' := ⟨n - m - 1, by omega⟩)
        (by simp; omega) fun j hj => rows j (by rw [Fin.lt_def] at hj; simp at hj; omega)
      exact ⟨w * u, mul_mem hw hu, fun j hj => mul_assoc w u a ▸ r j (by rw [Fin.le_def]; simp; omega)⟩
  obtain ⟨u, hu, r⟩ := key n
  exact ⟨u, hu, mem_real_iff.2 fun j => r j (by omega)⟩

end AutomorphicGLn.Family.FlickerUnfolding
