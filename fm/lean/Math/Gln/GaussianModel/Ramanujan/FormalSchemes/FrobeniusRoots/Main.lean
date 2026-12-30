import Gln.GaussianModel.Ramanujan.FormalSchemes.FrobeniusRoots.FrobeniusSpan
import Gln.GaussianModel.Ramanujan.FormalSchemes.FrobeniusRoots.TensorCoordinates
import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Main
import Gln.GaussianModel.Ramanujan.FormalSchemes.Periodic.Main

namespace RamanujanBound.Formal
open Filter Finset TopologicalSpace TensorProduct
open MvPowerSeries (C)
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] [IsLocallyFinite k p] {R : Type} [Ring R]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (k R p) in
noncomputable def twist : Twist k (R ⊗[ℤ] k) p := ⟨.ofBijective (frob p R k) frob_bijective, fun _ => rfl, exists_iterate_frob⟩

theorem exists_tensor_hom {O T : Type} [CommRing O] [Ring T] (a : R →+* T) (b : O →+* T) (h : ∀ r f, Commute (a r) (b f)) :
    ∃ ι : R ⊗[ℤ] O →+* T, ∀ r f, ι (r ⊗ₜ f) = a r * b f := ⟨Algebra.TensorProduct.lift a.toIntAlgHom b.toIntAlgHom h, fun _ _ => rfl⟩

theorem twist_tmul (r : R) : (twist k p R).toRingEquiv (r ⊗ₜ 1) = r ⊗ₜ 1 := (frob_tmul p r (1 : k)).trans (by rw [one_pow])

namespace Space
variable {𝔛 : Space k p} {x : 𝔛.Z} {u : 𝔛.Series}

section
variable [Algebra k R] {F : 𝔛.Z → 𝔛.SeriesOver R}

theorem eq_zero_of_isGermOver {n : ℤ} (h : ∀ x, 𝔛.IsGermOver n x F) (e : F x = 0) (y : 𝔛.Z) : F y = 0 := by
  obtain ⟨m, c, f, hf, s⟩ := Space.exists_sum h
  ext α
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun L => ?_
  have t z β : L ((F z).coeff β) = (𝔛.taylor z (∑ i, L (c i) • f i)).coeff β := by
    simp only [s, map_sum, map_smul, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, ← Algebra.commutes, ← Algebra.smul_def, smul_eq_mul, mul_comm]
  rw [t, 𝔛.eq_zero_of_taylor x (sum_mem fun i _ => Submodule.smul_mem _ (L (c i)) (hf i)) (by ext β; rw [← t]; simp [e])]; simp

theorem Frame.mem_over (E : 𝔛.Frame) (hu : 𝔛.taylor x E.s * u = 1) {t : 𝔛.SeriesOver R} :
    t ∈ E.affineOver R x ↔ ∀ᶠ n : ℕ in atTop, ∃ F : 𝔛.Z → 𝔛.SeriesOver R, (∀ y, 𝔛.IsGermOver (n * E.e) y F) ∧ 𝔛.scalar R (u ^ n) * F x = t := by
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | zero => exact .of_forall fun _ => ⟨_, fun _ => .zero, mul_zero _⟩
    | add _ _ _ _ a b => filter_upwards [a, b] with n ⟨_, f, a⟩ ⟨_, g, b⟩ using ⟨_, fun y => (f y).add (g y), by rw [mul_add, a, b]⟩
    | mem _ h =>
      obtain ⟨r, φ, ⟨n, f, h, e⟩, rfl⟩ := h
      filter_upwards [eventually_ge_atTop n] with j l
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
      refine ⟨_, fun y => (IsGerm.taylor (a := E.s ^ j * f) (by simpa [add_mul] using SetLike.mul_mem_graded (E.pow_mem j) h)).tmul r, ?_⟩
      rw [scalar_left_comm _ (C r), ← map_mul, map_mul (𝔛.taylor x), e, map_pow _ E.s, ← mul_assoc _ _ φ, ← pow_add, ← mul_assoc, ← mul_pow,
        mul_comm u, hu]; simp
  · intro h
    obtain ⟨n, F, g, rfl⟩ := h.exists
    obtain ⟨m, c, f, hf, s⟩ := Space.exists_sum g
    rw [s, mul_sum]
    exact sum_mem fun i _ => AddSubmonoid.subset_closure ⟨c i, u ^ n * 𝔛.taylor x (f i), ⟨n, _, hf i, by simp [← mul_assoc, ← mul_pow, hu]⟩,
      by rw [map_mul, scalar_left_comm _ (C _)]⟩

theorem Frame.mul_mem_over (E : 𝔛.Frame) (hu : 𝔛.taylor x E.s * u = 1) {n : ℕ} (h : ∀ y, 𝔛.IsGermOver (n * E.e) y F) :
    𝔛.scalar R (u ^ n) * F x ∈ E.affineOver R x := by
  refine (E.mem_over hu).2 ((eventually_ge_atTop n).mono fun j l => ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨_, fun y => (IsGerm.taylor (E.pow_mem j)).scalar.mul (h y), by rw [← mul_assoc, ← map_mul, map_pow _ E.s, Frame.cancel hu]⟩

end

theorem exists_embedding (hp : (p : R) = 0) {O : Type} [CommRing O] [CharP O p] (j : O →+* 𝔛.Series) (i : Function.Injective j) :
    ∃ ι : R ⊗[ℤ] O →+* 𝔛.SeriesOver (R ⊗[ℤ] k), Function.Injective ι ∧ ∀ r f, ι (r ⊗ₜ f) = C (r ⊗ₜ 1) * 𝔛.scalar _ (j f) := by
  obtain ⟨ι, h⟩ := exists_tensor_hom (C.comp Algebra.TensorProduct.includeLeftRingHom) ((𝔛.scalar (R ⊗[ℤ] k)).comp j) fun _ _ => (scalar_comm ..).symm
  refine ⟨ι, (injective_iff_map_eq_zero _).2 fun t e => eq_zero_of_slice hp fun l => i ?_, h⟩
  have (t : R ⊗[ℤ] O) (α) : (j (slice l t)).coeff α = slice l ((ι t).coeff α) := by
    induction t with
    | add _ _ a b => simp only [map_add, a, b]
    | tmul r f =>
      obtain ⟨n, e⟩ := ZMod.intCast_surjective (l r)
      simp only [h, slice_tmul, ← e, map_intCast, ← zsmul_eq_mul, map_zsmul]
      simp [Algebra.TensorProduct.right_algebraMap_apply, ← e]
  ext α; simp [this, e]

variable [IsRankRing R]

theorem Frame.exists_inner_inverse (E : 𝔛.Frame) (hp : (p : R) = 0) (h : 𝔛.ev (Opens.mem_top x) E.s ≠ 0) {m n : ℕ}
    {w : Matrix (Fin m) (Fin n) (𝔛.SeriesOver (R ⊗[ℤ] k))} {b : Matrix (Fin m) (Fin m) (𝔛.SeriesOver (R ⊗[ℤ] k))}
    {a : Matrix (Fin n) (Fin n) (𝔛.SeriesOver (R ⊗[ℤ] k))}
    (hw : ∀ i j, w i j ∈ E.affineOver _ x) (hb : ∀ i j, b i j ∈ E.affineOver (R ⊗[ℤ] k) x) (ha : ∀ i j, a i j ∈ E.affineOver (R ⊗[ℤ] k) x)
    (e : w = b * w.map (twist k p R).series * a) : 
    ∃ X : Matrix (Fin n) (Fin m) (𝔛.SeriesOver (R ⊗[ℤ] k)), (∀ i j, X i j ∈ E.affineOver (R ⊗[ℤ] k) x) ∧ w * X * w = w := by
  obtain ⟨O, _, _, j, i, range, _, y, hy⟩ : ∃ (O : Type) (_ : CommRing O) (_ : Algebra k O) (j : O →ₐ[k] 𝔛.Series), Function.Injective j ∧
      j.range = E.affine x ∧ Algebra.FiniteType k O ∧ ∃ y : Fin 𝔛.d → O, IsPBasis p y :=
    ⟨E.affine x, _, _, (E.affine x).val, Subtype.val_injective, Subalgebra.range_val _, (Subalgebra.fg_iff_finiteType _).1 (E.affine_fg h), E.exists_isPBasis h⟩
  have : IsDomain 𝔛.Series := NoZeroDivisors.to_isDomain _
  have : IsDomain O := i.isDomain j
  have : CharP O p := charP_of_injective_algebraMap (algebraMap k O).injective p
  obtain ⟨ι, inj, t⟩ := exists_embedding hp j.toRingHom i
  have all : E.affineOver _ x = AddMonoidHom.mrange ι := by
    refine le_antisymm (AddSubmonoid.closure_le.2 ?_) ?_
    · rintro _ ⟨r, _, m, rfl⟩
      obtain ⟨f, rfl⟩ := range.ge m
      induction r with
      | add _ _ a b => rw [map_add, add_mul]; exact add_mem a b
      | tmul r c => exact ⟨r ⊗ₜ (c • f), by ext; simp [t, Algebra.TensorProduct.right_algebraMap_apply]⟩
    · rintro _ ⟨s, rfl⟩
      induction s with
      | add _ _ a b => rw [map_add]; exact add_mem a b
      | tmul r f => exact AddSubmonoid.subset_closure ⟨_, _, range.le ⟨f, rfl⟩, (t r f).symm⟩
  have lift {m n} {w : Matrix (Fin m) (Fin n) _} (h : ∀ i j, w i j ∈ E.affineOver _ x) : ∃ v : Matrix _ _ _, v.map ι = w := by
    rw [all] at h; choose v e using h; exact ⟨v, Matrix.ext e⟩
  obtain ⟨⟨w, rfl⟩, ⟨b, rfl⟩, a, rfl⟩ := And.intro (lift hw) (And.intro (lift hb) (lift ha))
  have F : ι ∘ frob p R O = (twist k p R).series ∘ ι := funext fun s => by
    induction s with
    | add _ _ a b => simp only [Function.comp_apply, map_add] at a b ⊢; rw [a, b]
    | tmul r f => rw [Function.comp_apply, Function.comp_apply, frob_tmul, t, t, map_mul, Twist.series_C, Twist.series_map, twist_tmul, map_pow, map_pow]
  obtain ⟨X, e⟩ := Formal.exists_inner_inverse k hy hp (w := w) (b := b) (a := a)
    (Matrix.map_injective inj (by simpa only [Matrix.map_mul, Matrix.map_map, F] using e))
  exact ⟨X.map ι, fun _ _ => all.ge ⟨_, rfl⟩, by rw [← Matrix.map_mul, ← Matrix.map_mul, e]⟩

variable {Λ Λ' : Type} [Ring Λ] [Algebra k Λ] [Ring Λ'] [Algebra k Λ'] {K : ℕ}

def LocalSystem.Factors (𝒱 : 𝔛.LocalSystem Λ) (a b : ℤ) (c : 𝔛.O ⊤) : Prop :=
  ∃ (m : ℕ) (ψ φ : Fin m → 𝔛.Z → 𝔛.SeriesOver Λ), (∀ i, 𝒱.IsColumn a (ψ i)) ∧ (∀ i, 𝒱.IsRow b (φ i)) ∧
    ∀ y, ∑ i, ψ i y * φ i y = 𝔛.scalar Λ (𝔛.taylor y c)

theorem LocalSystem.Factors.map {𝒱 : 𝔛.LocalSystem Λ} {a b c} (h : 𝒱.Factors a b c) (F : Λ →ₐ[k] Λ') : (𝒱.map F.toRingHom).Factors a b c :=
  let ⟨m, _, _, col, row, e⟩ := h
  ⟨m, _, _, fun i => (col i).map F, fun i => (row i).map F, fun y => by simp only [← map_mul, ← map_sum, e]; ext α; exact F.commutes _⟩

theorem Full.factors_of_inner [IsRankRing Λ] (full : 𝔛.Full) (σ : Twist k Λ p) (𝒲 : 𝔛.LocalSystem Λ)
    (fixed : ∀ x y, σ.symm (𝒲.move x y)⁻¹.val = (𝒲.move x y)⁻¹.val) (fixed' : ∀ x y, σ.symm (𝒲.move x y).val = (𝒲.move x y).val)
    {E : 𝔛.Frame} (hE : 𝔛.ev (Opens.mem_top x) E.s ≠ 0) (hK : 0 < K)
    (inner : ∀ {m n : ℕ} {w : Matrix (Fin m) (Fin n) (𝔛.SeriesOver Λ)} {b : Matrix (Fin m) (Fin m) (𝔛.SeriesOver Λ)}
      {a : Matrix (Fin n) (Fin n) (𝔛.SeriesOver Λ)}, (∀ i j, w i j ∈ E.affineOver Λ x) → (∀ i j, b i j ∈ E.affineOver Λ x) →
      (∀ i j, a i j ∈ E.affineOver Λ x) → w = b * w.map σ.series * a →
        ∃ X : Matrix (Fin n) (Fin m) (𝔛.SeriesOver Λ), (∀ i j, X i j ∈ E.affineOver Λ x) ∧ w * X * w = w) :
    ∃ a b : ℕ, ∃ c ∈ 𝔛.deg ⊤ (a * K + b * K), 𝔛.ev (Opens.mem_top x) c ≠ 0 ∧ 𝒲.Factors (a * K) (b * K) c := by
  have dual x y : σ.op.symm (𝒲.dual.move x y)⁻¹.val = (𝒲.dual.move x y)⁻¹.val := congrArg MulOpposite.op (fixed' x y)
  have unit {y} {E : 𝔛.Frame} (h : 𝔛.ev (Opens.mem_top y) E.s ≠ 0) : ∃ u, 𝔛.taylor y E.s * u = 1 :=
    (MvPowerSeries.isUnit_iff_constantCoeff.2 (by simpa)).exists_right_inv
  have flip {m} {H : Fin m → 𝔛.SeriesOver Λᵐᵒᵖ} (h : ∀ t, (∀ i, H i * t = 0) → t = 0) (t : 𝔛.SeriesOver Λ)
      (e : ∀ i, t * 𝔛.reverse (H i) = 0) : t = 0 := by
    obtain ⟨t, rfl⟩ := reverse_surjective t
    rw [h t fun i => MvPowerSeries.ext fun α => MulOpposite.unop_injective (congrArg (·.coeff α) ((reverse_mul ..).trans (e i))), map_zero]
  obtain ⟨u, hu⟩ := unit hE
  obtain ⟨n, hn, b, hb⟩ : ∃ n, 2 * E.m < n ∧ K ∣ n := ⟨K * (2 * E.m + 1), by nlinarith, _, rfl⟩
  obtain ⟨m, G, row, left, root⟩ := E.exists_root σ 𝒲 fixed hu hn
  obtain ⟨m', H, col, right, root'⟩ := E.exists_root σ.op 𝒲.dual dual hu hn
  choose B hB eB using root
  choose A hA eA using root'
  let v := 𝔛.scalar Λ (u ^ n)
  let g := Matrix.replicateCol Unit fun i => v * G i x
  let h := Matrix.replicateRow Unit fun j => 𝔛.reverse (H j x) * v
  have eg : g = Matrix.of B * g.map σ.series := Matrix.ext fun i _ => eB i
  have eh : h = h.map σ.series * Matrix.of fun i j => 𝔛.reverse (A j i) := Matrix.ext fun _ j => by
    simpa only [map_sum, reverse_mul, reverse_series, reverse_scalar] using! congrArg 𝔛.reverse (eA j)
  obtain ⟨X, hX, eX⟩ := inner (w := g * h) (b := .of B) (a := .of fun i j => 𝔛.reverse (A j i)) (fun i j => by
    convert E.mul_mem_over hu (n := n + n) (by simpa [add_mul] using (row i).mul (col j).reverse) using 1
    simp only [Matrix.mul_apply, Fintype.sum_unique, g, h, v, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
    rw [← mul_assoc, ← (scalar_comm _ _).eq, pow_add, map_mul, mul_assoc, mul_assoc]) hB (fun i j => E.reverse_mem (hA j i))
    (by rw [Matrix.map_mul, ← Matrix.mul_assoc, ← eg, Matrix.mul_assoc, ← eh])
  obtain ⟨l, hl⟩ := ((tendsto_id.atTop_mul_const' hK).eventually
    (eventually_all.2 fun j => eventually_all.2 fun i => (E.mem_over hu).1 (hX j i))).exists
  choose Y hY eY using hl
  let ψ i y := ∑ j, 𝔛.reverse (H j y) * Y j i y
  have hψ i : 𝒲.IsColumn ((n + l * K) * E.e) (ψ i) := .sum fun j _ => (col j).reverse.mul_right (hY j i) (by simp; ring)
  let D y := ∑ i, ψ i y * G i y - 𝔛.scalar Λ (𝔛.taylor y (E.s ^ (n + l * K + n)))
  have unit' (i : ℕ) : IsUnit (𝔛.scalar Λ (u ^ i)) := ((IsUnit.of_mul_eq_one_right _ hu).pow i).map _
  have here : D x = 0 := by
    obtain ⟨e, he⟩ : ∃ e : Matrix Unit Unit (𝔛.SeriesOver Λ), e = h * X * g - 1 := ⟨_, rfl⟩
    have : e () () = 0 := left _ fun i => flip right _ fun j => by
      have : g * e * h = 0 := by simpa only [he, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, sub_eq_zero, Matrix.mul_assoc] using eX
      rw [← (unit' n).mul_right_eq_zero, ← (unit' n).mul_left_eq_zero]
      simpa only [Matrix.mul_apply, Fintype.sum_unique, g, h, v, Matrix.replicateCol_apply, Matrix.replicateRow_apply, mul_assoc,
        Matrix.zero_apply] using congrFun₂ this i j
    rw [← (unit' (0 + (n + l * K + n))).mul_right_eq_zero, ← this, he, mul_sub, ← map_mul, map_pow _ E.s, Frame.cancel hu]
    simp only [pow_zero, map_one, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, ψ, sum_mul, mul_sum, ← eY, g, h, v,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, zero_add, pow_add, map_mul, mul_assoc, id,
      scalar_left_comm _ (𝔛.reverse _), scalar_left_comm _ (Y _ _ _)]
  refine ⟨(b + l) * E.e, b * E.e, E.s ^ (n + l * K + n), by convert E.pow_mem _ using 2; rw [hb]; push_cast; ring, by simp [hE],
    m, ψ, G, fun i => ?_, fun i => ?_, fun y => sub_eq_zero.1 ?_⟩
  · convert hψ i using 1; rw [hb]; push_cast; ring
  · convert row i using 1; rw [hb]; push_cast; ring
  obtain ⟨E', hE⟩ := full.exists_frame y
  obtain ⟨u, hu⟩ := unit hE
  obtain ⟨_, G', row', left, -⟩ := E'.exists_root σ 𝒲 fixed hu (lt_add_one _)
  obtain ⟨_, H', col', right, -⟩ := E'.exists_root σ.op 𝒲.dual dual hu (lt_add_one _)
  refine left (D y) fun i => flip right _ fun j => eq_zero_of_isGermOver (x := x) (n := 2 * ((2 * E'.m + 1) * E'.e) + (n + l * K + n) * E.e)
    (F := fun z => G' i z * D z * 𝔛.reverse (H' j z)) (fun z => ?_) (by simp only [here, mul_zero, zero_mul]) y
  simp only [D, mul_sub, sub_mul, mul_sum, sum_mul]
  refine .sub (.sum fun a _ => ?_) ?_
  · exact (((row' i).mul (hψ a) z).mul ((row a).mul (col' j).reverse z) (by push_cast; ring)).congr (.of_forall (by simp [mul_assoc]))
  · exact ((IsGerm.taylor (E.pow_mem (n + l * K + n))).scalar.mul ((row' i).mul (col' j).reverse z) (by push_cast; ring)).congr
      (.of_forall fun z => by beta_reduce; rw [scalar_left_comm, mul_assoc])

theorem Full.exists_factors (full : 𝔛.Full) (hp : (p : R) = 0) (f : R →+* Λ) (𝒱 : 𝔛.LocalSystem R) (x : 𝔛.Z) (hK : 0 < K) :
    ∃ a b : ℕ, ∃ c ∈ 𝔛.deg ⊤ (a * K + b * K), 𝔛.ev (Opens.mem_top x) c ≠ 0 ∧ (𝒱.map f).Factors (a * K) (b * K) c := by
  have fixed (r : R) : (twist k p R).symm (r ⊗ₜ 1) = r ⊗ₜ 1 := (twist k p R).symm_apply_eq.2 (twist_tmul r).symm
  obtain ⟨E, hE⟩ := full.exists_frame x
  obtain ⟨a, b, c, m, n, h⟩ := full.factors_of_inner (twist k p R) (𝒱.map Algebra.TensorProduct.includeLeftRingHom)
    (fun _ _ => fixed _) (fun _ _ => fixed _) hE hK (E.exists_inner_inverse hp hE)
  obtain ⟨ι, e⟩ := exists_tensor_hom f (algebraMap k Λ) fun _ c => (Algebra.commutes c _).symm
  let F : R ⊗[ℤ] k →ₐ[k] Λ := ⟨ι, by simp [Algebra.TensorProduct.right_algebraMap_apply, e]⟩
  refine ⟨a, b, c, m, n, ?_⟩
  convert h.map F using 1
  simp only [LocalSystem.map]; congr; ext; simp [F, e]

end Space
end RamanujanBound.Formal
