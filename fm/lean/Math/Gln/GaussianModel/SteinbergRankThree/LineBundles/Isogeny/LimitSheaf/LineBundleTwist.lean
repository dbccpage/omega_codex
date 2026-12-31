import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.MixtureChain
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Lemmas
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.TwistMixture
open Function Matrix
open scoped UpperHalfPlane ComplexConjugate
variable {R V : Type} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module R V] [Module ℂ V] [IsScalarTower ℂ R V] {τ : Bool → ℍ} {ι : Type}
  {P : Submodule ℚ ℂ} {x x' : Bool → ι → ℂ} {f : Bool} {s : ι → ℤ} {y : ℂ}

theorem along_apply (f') (i) : along f s y f' i = if f' = f then s i * y else 0 := by rw [along, Pi.single_apply]; split <;> rfl

@[simp] theorem along_zero : along f s 0 = 0 := by ext; simp [along_apply]

theorem along_shift (x : Bool → ι → ℂ) (a) : x + along f s a + along f s y = x + along f s (y + a) := by
  ext; simp only [Pi.add_apply, along_apply]; split <;> ring

theorem along_smul (n : ℤ) : along f (n • s) y = along f s (n * y) := by ext; simp [along_apply, mul_assoc, mul_left_comm]

@[fun_prop] theorem differentiable_along [Fintype ι] : Differentiable ℂ (along f s) :=
  differentiable_pi.2 fun f' => differentiable_pi.2 fun i => by by_cases h : f' = f <;> simp only [along_apply, h, ↓reduceIte] <;> fun_prop

theorem same_add (h : Same τ x x') (z) : Same τ (x + z) (x' + z) := fun f i => by simpa using h f i

theorem same_equivalence : Equivalence (Same τ (ι := ι)) :=
  ⟨fun _ _ _ => by simp, fun h f i => by simpa using neg_mem (h f i), fun h k f i => by simpa using add_mem (k f i) (h f i)⟩

theorem same_along {z} (x : Bool → ι → ℂ) (h : z - y ∈ periods (τ f)) : Same τ (x + along f s y) (x + along f s z) := fun f' i => by
  by_cases e : f' = f
  · simpa [along_apply, e, mul_sub] using int_mul_mem_periods (s i) h
  · simp [along_apply, e]

theorem over_same (p : ∀ f p, period (τ f) p ∈ P) (h : Same τ x x') : Over P x' ↔ Over P x := forall₂_congr fun f i => by
  obtain ⟨q, e⟩ := h f i
  rw [← sub_add_cancel (x' f i) (x f i), ← e, P.add_mem_iff_right (p f q)]

theorem over_along (h : Over P x) (m : y ∈ P) : Over P (x + along f s y) := fun f' i => P.add_mem (h f' i) <| by
  rw [along_apply]; split; exacts [by simpa using zsmul_mem m (s i), P.zero_mem]

theorem mem_of_over (h : Over P x) (z : s ≠ 0) (k : Over P (x + along f s y)) : y ∈ P := by
  obtain ⟨i, n⟩ := ne_iff.1 z
  have := (P.add_mem_iff_right (h f i)).1 (k f i)
  exact (P.smul_mem_iff (s := (s i : ℚ)) (mod_cast n)).1 (by simpa [along_apply, Rat.smul_def] using this)

variable (R) in
def times {α : Type} (g : α → ℂ) : (α → V) →ₗ[R] α → V := .pi fun y => g y • .proj y

@[simp] theorem times_apply {α : Type} (g : α → ℂ) (φ : α → V) : times R g φ = fun y => g y • φ y := rfl

variable [Fintype ι]

theorem same_induction {p : (Bool → ι → ℂ) → Prop} (h : Same τ x x') (add : ∀ a b, p a → p b → p (a + b))
    (line : ∀ f s q, p (along f s (period (τ f) q))) : p (x' - x) := by
  classical
  choose q e using h
  have : x' - x = ∑ z : Bool × ι, along z.1 (Pi.single z.2 1) (period (τ z.1) (q z.1 z.2)) := by
    ext f i; cases f <;> simp [along_apply, Fintype.sum_prod_type, Pi.single_apply, e]
  exact this ▸ Finset.sum_induction _ p add (by simpa using line true 0 0) fun _ _ => line ..

theorem exists_basis (τ : ℍ) : ∃ θ : ℂ → ℂ, (∀ y, θ y ≠ 0) ∧ Automorphic τ 1 0 θ := by
  classical
  have (y : ℂ ⧸ periods τ) : ∃ θ : ℂ → ℂ, θ y.out ≠ 0 ∧ Automorphic τ 1 0 θ := by
    obtain ⟨a, h⟩ := exists_notMem_of_countable (((countable_periods τ).image (· - y.out)).union ((countable_periods τ).image fun z => (z - y.out) / 2))
    have k : sigma τ (y.out + a) ≠ 0 := sigma_ne_zero fun m => h (.inl ⟨_, m, by simp⟩)
    exact ⟨fun z => sigma τ (z + a) * sigma τ (z + a) / sigma τ (z + (a + a)), div_ne_zero (mul_ne_zero k k) (sigma_ne_zero fun m => h (.inr ⟨_, m, by simp⟩)),
      (((sigma_add_mem τ a).2.mul (sigma_add_mem τ a).2).div (sigma_add_mem τ _).2).cast rfl (sub_self _)⟩
  choose θ n a using this
  refine ⟨fun y => θ y y, fun y e => n y ((a y).eq_zero_of_sub_mem e (QuotientAddGroup.eq_iff_sub_mem.1 (by simp))), fun p y => ?_⟩
  simpa only [QuotientAddGroup.mk_add_of_mem y (period_mem p)] using a y p y

def based (τ : ℍ) : AddSubgroup (Matrix ι ι ℤ) where
  carrier := {M | ∃ θ : (ι → ℂ) → ℂ, (∀ x, θ x ≠ 0) ∧ ∀ x s, Automorphic τ (s ⬝ᵥ M *ᵥ s) (lineTwist M 0 x s) fun y => θ (x + fun i => s i * y)}
  zero_mem' := ⟨1, by simp, fun _ _ => (Automorphic.const _).cast (by simp) (by simp [lineTwist])⟩
  add_mem' := fun ⟨θ, n, a⟩ ⟨θ', m, b⟩ => ⟨θ * θ', by simp [n, m], fun x s => ((a x s).mul (b x s)).cast (by simp [add_mulVec])
    (by simp [lineTwist, add_mul, mul_add, Finset.sum_add_distrib])⟩
  neg_mem' := fun ⟨θ, n, a⟩ => ⟨θ⁻¹, by simp [n], fun x s => (a x s).inv.cast (by simp [neg_mulVec]) (by simp [lineTwist])⟩

theorem square_mem (τ : ℍ) (v : ι → ℤ) : vecMulVec v v ∈ based τ := by
  obtain ⟨θ, n, a⟩ := exists_basis τ
  refine ⟨fun x => θ (∑ i, v i * x i), fun _ => n _, fun x s => ?_⟩
  convert (a.shift (∑ i, v i * x i)).scale (v ⬝ᵥ s) using 1
  · simp only [dotProduct, mulVec, vecMulVec_apply, sq, mul_one, Finset.mul_sum, Finset.sum_mul]; congr! 2; ring
  · simp only [lineTwist, dotProduct, vecMulVec_apply, Pi.zero_apply, zero_add, add_zero, Int.cast_sum, Int.cast_mul, Int.cast_one, one_mul]
    rw [Finset.sum_mul_sum]; simp only [Finset.mul_sum]; congr! 2; ring
  · ext y; simp [dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, add_comm]

theorem symm_mem (τ : ℍ) {M : Matrix ι ι ℤ} (h : M.IsSymm) : M ∈ based τ := by
  let _ := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have a (i : ι) : single i i 1 ∈ based τ := single_eq_single_vecMulVec_single (α := ℤ) i i ▸ square_mem τ _
  have b (i j : ι) : single i j 1 + single j i 1 ∈ based τ := by
    convert sub_mem (square_mem τ (Pi.single i 1 + Pi.single j 1)) (add_mem (a i) (a j)) using 1
    simp only [add_vecMulVec, vecMulVec_add, ← single_eq_single_vecMulVec_single]; abel
  convert add_mem (sum_mem (t := .univ) fun i _ => zsmul_mem (a i) (M i i))
    (sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ => zsmul_mem (b i j) (if i < j then M i j else 0)) using 1
  simp only [smul_add, smul_single, smul_eq_mul, mul_one, Finset.sum_add_distrib]
  ext i j; simp [Matrix.sum_apply, single_apply, ite_and]; grind [h.apply i j]

theorem exists_bundle (τ) (M : Bool → Matrix ι ι ℤ) (c) (h : ∀ f, (M f).IsSymm) : ∃ L : Bundle τ ι, L.M = M ∧ L.c = c := by
  choose θ n a using fun f => symm_mem (τ f) (h f)
  let e f (x : ι → ℂ) := θ f x * Complex.exp (Real.pi / (τ f).im * ∑ i, conj (x i) * c f i)
  have k (f x s) : Automorphic (τ f) (s ⬝ᵥ M f *ᵥ s) (lineTwist (M f) (c f) x s) fun y => e f (x + fun i => s i * y) := by
    refine ((a f x s).mul (d' := 0) (c' := ∑ i, s i * c f i) fun p y => ?_).cast (add_zero _) (by simp [lineTwist, mul_add, Finset.sum_add_distrib])
    simp only [multiplier, zero_mul, zpow_zero, Int.cast_zero, zero_add, one_mul, smul_eq_mul, ← Complex.exp_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr! 2; simp; ring
  refine ⟨⟨M, c, h, fun x => ∏ f, e f (x f), by simp [e, n], fun f x s => ?_⟩, rfl, rfl⟩
  convert (k f (x f) s).const_smul (e (!f) (x !f)) using 2
  cases f <;> simp [along, mul_comm (e true _)]

variable (L : Bundle τ ι)

abbrev deg (f : Bool) (s : ι → ℤ) : ℤ := s ⬝ᵥ L.M f *ᵥ s

abbrev par (f : Bool) (x : Bool → ι → ℂ) (s : ι → ℤ) : ℂ := lineTwist (L.M f) (L.c f) (x f) s

theorem deg_smul (n : ℤ) : deg L f (n • s) = n ^ 2 * deg L f s := by simp only [deg, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

theorem par_smul (n : ℤ) : par L f x (n • s) = n * par L f x s := by simp [lineTwist, Finset.mul_sum, mul_assoc]

theorem par_along : par L f (x + along f s y) s = par L f x s + deg L f s * y := by simp only [par, along, Pi.add_apply, Pi.single_eq_same, lineTwist_shift]

theorem θ_period (x f s p) : L.θ (x + along f s (period (τ f) p)) = multiplier (τ f) (deg L f s) (par L f x s) p 0 * L.θ x := by
  simpa using L.automorphic f x s p 0

theorem ratio_mem (h : Same τ x x') (f s) : (fun y => L.θ (x' + along f s y) / L.θ (x + along f s y)) ∈ Sec (τ f) 0 (par L f x' s - par L f x s) := by
  have : Differentiable ℂ fun z => L.θ (z + (x' - x)) / L.θ z := by
    refine same_induction (p := fun a => Differentiable ℂ fun z => L.θ (z + a) / L.θ z) h (fun a b p q => ?_) fun f s p => ?_
    · convert p.mul (q.comp (differentiable_id.add_const a)) using 1
      ext z; simp [add_assoc, div_mul_div_cancel₀' (L.ne_zero _)]
    · simp only [θ_period, mul_div_cancel_right₀ _ (L.ne_zero _), par, lineTwist]; fun_prop
  refine ⟨?_, ((L.automorphic f x' s).div (L.automorphic f x s)).cast (sub_self _) rfl⟩
  convert this.comp (differentiable_along (f := f) (s := s) |>.const_add x) using 1
  ext y; simp only [Function.comp_apply]; congr 2; abel

theorem periodic_of_le {α : Type*} [PartialOrder α] {Γ : (Bool → ι → ℂ) → α} (h : Same τ x x') (k : ∀ x x', Same τ x x' → Γ x ≤ Γ x') : Γ x' = Γ x :=
  (k _ _ (same_equivalence.symm h)).antisymm (k _ _ h)

def twist (W : Presheaf R V τ ι) : Presheaf R V τ ι where
  fibre := W.fibre
  Γ f x s d c := (W.Γ f x s (d - deg L f s) (c - par L f x s)).map (times R fun y => L.θ (x + along f s y))
  fibre_eq := W.fibre_eq
  periodic f s d c h := periodic_of_le (Γ := fun x => (W.Γ f x s (d - deg L f s) (c - par L f x s)).map (times R fun y => L.θ (x + along f s y))) h <| by
    rintro x x' h _ ⟨φ, m, rfl⟩
    refine ⟨fun y => (L.θ (x + along f s y) / L.θ (x' + along f s y)) • φ y, ?_, by simp [smul_smul, mul_div_cancel₀ _ (L.ne_zero _)]⟩
    simpa [W.periodic _ _ _ _ h] using W.mul (ratio_mem L (same_equivalence.symm h) f s) m
  mem_fibre y := by rintro ⟨φ, m, rfl⟩; exact Submodule.smul_of_tower_mem _ _ (W.mem_fibre y m)
  automorphic := by rintro f x s d c _ ⟨φ, m, rfl⟩; exact ((L.automorphic f x s).smul (W.automorphic m)).cast (by simp) (by simp)
  shift a := by
    rintro ⟨φ, m, rfl⟩
    refine ⟨fun y => φ (y + a), ?_, by simp [along_shift]⟩
    rw [SetLike.mem_coe, par_along]; convert W.shift a m using 2; push_cast; ring
  scale {f x s d c _ n} z := by
    rintro ⟨φ, m, rfl⟩
    refine ⟨fun y => φ (n * y), ?_, by simp only [times_apply, along_smul]⟩
    simpa only [SetLike.mem_coe, deg_smul, par_smul, mul_sub] using W.scale z m
  mul {f x s d c d' c' _ g} h := by
    rintro ⟨φ, m, rfl⟩
    exact ⟨fun y => g y • φ y, by simpa [sub_add_eq_add_sub] using W.mul h m, by simp [smul_comm (g _)]⟩
