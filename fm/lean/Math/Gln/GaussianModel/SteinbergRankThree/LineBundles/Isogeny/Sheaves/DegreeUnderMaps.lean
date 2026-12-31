import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.DegreeSemicontinuity
import Mathlib.LinearAlgebra.Matrix.Adjugate
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub Filter Topology Matrix
open scoped UpperHalfPlane
variable {K : Lin} [Scalars K] {ν ν' ι κ : Type} [Fintype ν] [Fintype ν'] [Fintype ι] [Fintype κ]

theorem exists_left_inverse [DecidableEq ι] {A : Matrix κ ι ℂ} (i : A.mulVec.Injective) : ∃ B : Matrix ι κ ℂ, B * A = 1 := by
  classical
  obtain ⟨B, e⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  exact ⟨B.toMatrix', by simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' e⟩

theorem matAct_injective {A : Matrix κ ι ℂ} (i : A.mulVec.Injective) : Function.Injective (matAct (V := K.M) A) := by
  classical
  obtain ⟨B, e⟩ := exists_left_inverse i
  exact Function.LeftInverse.injective (g := matAct B) fun v => by rw [← matAct_mul, e, matAct_one]

theorem exists_of_mem_range {τ : ℍ} {d : ι → ℤ} {c : ι → ℂ} {d' : κ → ℤ} {c' : κ → ℂ} {A : ℂ → Matrix κ ι ℂ} {φ}
    (a : ∀ k i, (A · k i) ∈ Sec τ (d' k - d i) (c' k - c i)) (inj : ∀ y, (A y).mulVec.Injective) (h : φ ∈ allSections K τ d' c')
    (m : ∀ᶠ y in generic ℂ, ∃ v, matAct (A y) v = φ y) : ∃ ψ ∈ allSections K τ d c, mulMat A ψ = φ := by
  classical
  choose B b using fun y => exists_left_inverse (inj y)
  have det {M : ℂ → Matrix ι ι ℂ} (h : ∀ i j, Differentiable ℂ fun y => M y i j) : Differentiable ℂ fun y => (M y).det := by simp only [det_apply']; fun_prop
  have lin {α β : Type} [Fintype α] (l : K.M →ₗ[ℂ] ℂ) (M : Matrix β α ℂ) (v i) : l (matAct M v i) = (M *ᵥ fun j => l (v j)) i := by simp [mulVec, dotProduct]
  have key (l : K.M →ₗ[ℂ] ℂ) (z) : ∃ g : ℂ → ι → ℂ, DifferentiableAt ℂ g z ∧ ∀ᶠ y in 𝓝 z, A y *ᵥ g y = fun k => l (φ y k) := by
    have dA (k i) : Differentiable ℂ fun y => A y k i := (a k i).1
    have dφ (k) : Differentiable ℂ fun y => l (φ y k) := (mem_allSections.1 h k l).1
    have dB (i j) : Differentiable ℂ fun y => (B z * A y) i j := by simp only [mul_apply]; fun_prop
    let g (y) := ((B z * A y).adjugate * B z) *ᵥ fun k => l (φ y k)
    have dg (i) : Differentiable ℂ fun y => g y i := .fun_sum fun k _ => .fun_mul (.fun_sum fun j _ => .mul_const (by
      simp only [adjugate_apply]; exact det fun u v => by by_cases e : u = j <;> simp [e, dB]) _) (dφ k)
    have e (k) : (fun y => (A y *ᵥ g y) k - (B z * A y).det * l (φ y k)) = 0 := by_contra fun n => by
      obtain ⟨y, ⟨v, e⟩, n⟩ := (m.and (generic_ne_zero (.fun_sub (.fun_sum fun i _ => (dA k i).fun_mul (dg i)) ((det dB).fun_mul (dφ k))) n)).exists
      refine n (show (A y *ᵥ g y) k - _ = 0 from ?_)
      simp only [g, ← e, lin, mulVec_mulVec, Matrix.mul_assoc, adjugate_mul]; simp [smul_mulVec]
    have n : (B z * A z).det ≠ 0 := by simp [b]
    refine ⟨_, ((det dB z).fun_inv n).fun_smul (differentiable_pi.2 dg z), ((det dB z).continuousAt.eventually_ne n).mono fun y n => funext fun k => ?_⟩
    rw [mulVec_smul, Pi.smul_apply, sub_eq_zero.1 (congrFun (e k) y)]; exact inv_mul_cancel_left₀ n _
  have e (l : K.M →ₗ[ℂ] ℂ) (y) : A y *ᵥ (B y *ᵥ fun k => l (φ y k)) = fun k => l (φ y k) := by
    obtain ⟨g, -, e⟩ := key l y; simp [← e.self_of_nhds, b]
  refine ⟨mulMat B φ, mem_allSections.2 fun i l => ?_, funext₂ fun y k => Module.eval_apply_injective ℂ (LinearMap.ext fun l => ?_)⟩ <;>
    simp only [mulMat_apply, Module.Dual.eval_apply, lin, e]
  refine ⟨fun z => ?_, fun p y => ?_⟩
  · obtain ⟨g, h, e⟩ := key l z
    exact (differentiableAt_pi.1 h i).congr_of_eventuallyEq (e.mono fun y e => by simp [← e, b])
  · refine congrFun (inj (y + period τ p) (a₂ := fun i => multiplier τ (d i) (c i) p y • (B y *ᵥ fun k => l (φ y k)) i) (funext fun k => ?_)) i
    rw [e]; refine ((mem_allSections.1 h k l).2 p y).trans ?_
    simp only [← congrFun (e l y) k]; simp only [e]
    refine (congrArg _ (congrFun (e l y) k).symm).trans ((Finset.smul_sum ..).trans (Finset.sum_congr rfl fun j _ => ?_))
    have := multiplier_add (τ := τ) (d := d' k - d j) (d' := d j) (c := c' k - c j) (c' := c j) p y
    simp only [sub_add_cancel] at this
    simp only [show A (y + period τ p) k j = _ from (a k j).2 p y, this, smul_eq_mul]; ring

variable [Ranked K] [Complete K] {τ : Bool → ℍ} {V : ι → Twist τ ν} {V' : κ → Twist τ ν} {U : Subsheaf K ν ι} {U' : Subsheaf K ν κ}
  {A : Point ν → Matrix κ ι ℂ} {f : Bool} {s : ν → ℤ} {δ δ' : ℝ}

omit [Fintype ι] [Fintype κ] in
theorem IsMap.on_line (a : IsMap V V' A) (f s x n c k i) : (fun y => A (x + ray f s y) k i) ∈
    Sec (τ f) ((V' k).deg f s + n - ((V i).deg f s + n)) ((V' k).par f s x + c - ((V i).par f s x + c)) := by simpa using (a k i).line f s x

omit [Complete K] in
theorem IsMap.rk_add (a : IsMap V V' A) (U : Subsheaf K ν ι) (U') : rk (U ⊓ preimage A U') + rk (image A U ⊔ U') = rk U + rk U' := by
  refine (eventually_const (f := generic (Point ν))).1 ?_
  filter_upwards [rk_at (U ⊓ preimage A U'), rk_at (image A U ⊔ U'), rk_at U, rk_at U', at_inf U (preimage A U'), at_sup (image A U) U',
    at_image U a.entire, at_preimage U' a.entire] with x a b c d e f g h
  rw [← a, ← b, ← c, ← d, e, f, g, h]
  have := excess_mapC_eq_excess_comapC (A x) (X := U.at x) (Y := U'.at x); simp only [exc] at this
  linarith [rk_sup_add_inf (U.at x) (comapC (A x) (U'.at x))]

theorem IsMap.dim_add (a : IsMap V V' A) (U : Subsheaf K ν ι) (U') (f s) : ∀ᶠ x in generic (Point ν), ∀ n c,
    dim (sections V U f s x n c) + dim (sections V' U' f s x n c) ≤
      dim (sections V (U ⊓ preimage A U') f s x n c) + dim (sections V' (image A U ⊔ U') f s x n c) := by
  filter_upwards [sections_inf V U (preimage A U'), generic_ray ((at_sup (image A U) U').and ((at_image U a.entire).and (at_preimage U' a.entire)))]
    with x e h n c
  have u : IsSpace (sections V U f s x n c) := isSpace_sections
  have v : IsSpace (sections V' U' f s x n c) := isSpace_sections
  have t := IsLocal.mulMat (K := K) fun y => A (x + ray f s y)
  rw [← u.dim_inf_comap t v]
  refine add_le_add ((u.inf_comap t v).dim_mono isSpace_sections fun φ m => ?_) (((u.map t).sup v).dim_mono isSpace_sections (sup_le ?_ ?_))
  · rw [e]; exact ⟨m.1, lineSections.mem_of_mulMat ((h f s).mono fun y h => h.2.2.ge) (lineSections.le_all m.1) m.2⟩
  · rintro _ ⟨φ, m, rfl⟩
    exact lineSections.mulMat_mem (a.on_line f s x n c) ((h f s).mono fun y h => by simp [← mapC_le_iff, h]) m
  · exact lineSections.mono ((h f s).mono fun y h => by simp [h])

theorem DegreeGe.map (h : DegreeGe V U f s δ) (k : DegreeGe V' U' f s δ') (a : IsMap V V' A) {C : ℝ} :
    ((∀ᶠ x in generic (Point ν), ∀ᶠ n : ℤ in atTop, dim (sections V' (image A U ⊔ U') f s x n 0) ≤ n * rk (image A U ⊔ U') + C) →
      DegreeGe V (U ⊓ preimage A U') f s (δ + δ' - C)) ∧
    ((∀ᶠ x in generic (Point ν), ∀ᶠ n : ℤ in atTop, dim (sections V (U ⊓ preimage A U') f s x n 0) ≤ n * rk (U ⊓ preimage A U') + C) →
      DegreeGe V' (image A U ⊔ U') f s (δ + δ' - C)) := by
  constructor <;> refine fun l => .of_large ?_ <;> filter_upwards [h, k, l, a.dim_add U U' f s] with x h k l e <;>
    exact l.mono fun n l => ⟨0, by linarith [h n 0, k n 0, e n 0, congrArg ((n : ℝ) * ·) (a.rk_add U U')]⟩

theorem DegreeGe.of_image (h : DegreeGe V' (image A U) f s δ) (a : IsMap V V' A) (i : ∀ x, (A x).mulVec.Injective) : DegreeGe V U f s δ := by
  have inj (x) := matAct_injective (K := K) (i x)
  filter_upwards [h, generic_ray (at_image U a.entire), at_image U a.entire, rk_at U, rk_at (image A U)] with x h e e' r r' n c
  rw [← r, ← rk_mapC_eq (A := A x) fun v _ z => inj x (by simpa using z), ← e', r']
  have t := IsLocal.mulMat (K := K) fun y => A (x + ray f s y)
  refine (h n c).trans ((isSpace_sections.dim_mono (isSpace_sections.map t) fun φ m => ?_).trans (isSpace_sections.dim_map_le t))
  obtain ⟨ψ, k, rfl⟩ := exists_of_mem_range (a.on_line f s x n c) (fun _ => i _) (lineSections.le_all m) <|
    ((e f s).and (lineSections.le_through ..)).mono fun y h => ((mem_mapC _).1 (h.1 ▸ mem_through.1 (h.2 m))).imp fun _ => And.right
  exact ⟨ψ, lineSections.mem_of_mulMat ((e f s).mono fun y e v m => by simpa [e, (inj _).eq_iff] using m) k m, rfl⟩

theorem degreeGe_twist (T : Twist τ ν) : DegreeGe (V · + T) U f s (δ + rk U * T.deg f s) ↔ DegreeGe V U f s δ := by
  refine eventually_congr (.of_forall fun x => ?_)
  simp only [sections_twist]
  refine ⟨fun h n c => ?_, fun h n c => le_trans (by push_cast; linarith) (h ..)⟩
  have := h (n - T.deg f s) (c - T.par f s x); simp at this; linarith

theorem sections_pull (φ : Affine ν' ν) (d o) : ∀ᶠ x in generic (Point ν'), ∀ f s n c,
    sections (fun i => (V i).comp φ) (pull φ d o U) f s x n c = sections V U f (φ.R f *ᵥ s) (φ x) n c :=
  (generic_ray (at_pull U d o)).mono fun x h f s n c => by
    simp only [sections, Twist.deg_comp, Twist.par_comp, ← Affine.add_ray]; exact lineSections.congr (h f s)

theorem degreeGe_top : DegreeGe V (⊤ : Subsheaf K ν ι) f s (∑ i, ((V i).deg f s : ℝ)) :=
  (sections_top (K := K) V).mono fun x h n c => by rw [h]; exact le_trans (by simp [Finset.sum_add_distrib]; linarith) allSections.le_dim

theorem degreeGe_const (T : Twist τ ν) (X : K.Sub ι) : DegreeGe (fun _ => T) (const K _ X) f s (rk X * T.deg f s) :=
  .of_large <| (generic_ray (at_const X)).mono fun x h => (eventually_gt_atTop (-T.deg f s)).mono fun n l => ⟨0, by
    rw [sections, lineSections.congr (h f s), lineSections.dim_const, ← Int.cast_natCast, finrank_sec (by omega)]; simp; linarith⟩

theorem DegreeGe.le_of_const {T : Twist τ ν} (h : DegreeGe (fun _ => T) U f s δ) : δ ≤ rk U * T.deg f s := by
  obtain ⟨x, h⟩ := h.exists
  obtain ⟨c, n⟩ := exists_notMem_of_countable (countable_periods (τ f))
  have := (h (-T.deg f s) (c - T.par f s x)).trans (isSpace_sections.dim_mono isSpace_allSections lineSections.le_all)
  simp only [allSections.dim_eq, finrank_sec_eq] at this; simp [show c ∉ periods (τ f) from n] at this; linarith
