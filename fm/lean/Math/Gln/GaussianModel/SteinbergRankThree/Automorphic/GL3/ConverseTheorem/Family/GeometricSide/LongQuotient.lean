import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.LatticeShortVectors
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Cores
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {ℓ : ℕ → ℝ} {ρ ρ' : ℝ} {g : G k n} {S S' : Submodule ℚ (Fin n → ℚ)} {x : Fin n → ℚ}

def vecMap (g : G k n) : (Fin n → k) →ₛₗ[principal k] Fin n → Adele k where
  toFun x := vec x g
  map_add' x y := by ext1 j; simp [vec, vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext1 j; simp [vec, vecMul, dotProduct, mul_assoc, Finset.mul_sum]

variable (k n) in
def castMap : (Fin n → ℚ) →ₛₗ[Rat.castHom k] Fin n → k where
  toFun x i := x i
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

def ratVec (g : G k n) : (Fin n → ℚ) →ₛₗ[(principal k).comp (Rat.castHom k)] Fin n → Adele k where
  toFun x := vecMap g (castMap k n x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by rw [map_smulₛₗ, map_smulₛₗ]; rfl

theorem ratVec_apply (g : G k n) (x) : ratVec g x = vec (fun i => (x i : k)) g := rfl

theorem span_image_span {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M'] [Module R M]
    [Module R' M'] {σ : R →+* R'} (f : M →ₛₗ[σ] M') (s : Set M) :
    Submodule.span R' (f '' Submodule.span R s) = Submodule.span R' (f '' s) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨x, hx, rfl⟩
  exact (Submodule.span_le (p := (Submodule.span R' (f '' s)).comap f)).2 (fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩) hx

def adelic (g : G k n) (S : Submodule ℚ (Fin n → ℚ)) := Submodule.span (Adele k) (ratVec g '' S)

theorem near_iff : Near ρ S g x ↔ ∃ y ∈ adelic g S, Within ρ (ratVec g x + y) := .rfl

theorem near_mono (h : Near ρ S g x) (le : ρ ≤ ρ') (sub : S ≤ S') : Near ρ' S' g x :=
  let ⟨y, hy, w⟩ := h
  ⟨y, Submodule.span_mono (Set.image_mono sub) hy, w.1, w.2.trans le⟩

def Closed (ℓ : ℕ → ℝ) (g : G k n) (S : Submodule ℚ (Fin n → ℚ)) : Prop := ∀ x, Near (ℓ (finrank ℚ S)) S g x → x ∈ S

theorem Closed.mem (hℓ : Monotone ℓ) (h : Closed ℓ g S') (sub : S ≤ S') (hx : Near (ℓ (finrank ℚ S)) S g x) : x ∈ S' :=
  h x (near_mono hx (hℓ (Submodule.finrank_mono sub)) sub)

theorem mem_core : x ∈ core ℓ g ↔ ∀ S, Closed ℓ g S → x ∈ S := Submodule.mem_sInf

theorem Closed.core_le (h : Closed ℓ g S) : core ℓ g ≤ S := sInf_le h

theorem closed_core (hℓ : Monotone ℓ) (g : G k n) : Closed ℓ g (core ℓ g) := by
  obtain ⟨S, hS, min⟩ := wellFounded_lt.has_min {S | Closed ℓ g S} ⟨⊤, fun _ _ => trivial⟩
  have hS : Closed ℓ g S := hS
  rwa [show core ℓ g = S from le_antisymm hS.core_le (le_sInf fun S' (hS' : Closed ℓ g S') => ?_)]
  by_contra h
  exact min (S ⊓ S') (fun x hx => ⟨hS.mem hℓ inf_le_left hx, hS'.mem hℓ inf_le_right hx⟩) (inf_lt_left.2 h)

def rowEquiv (γ : GL (Fin n) ℚ) : (Fin n → ℚ) ≃ₗ[ℚ] Fin n → ℚ where
  __ := γ.1.vecMulLinear
  invFun x := x ᵥ* γ⁻¹.1
  left_inv x := show x ᵥ* γ.1 ᵥ* γ⁻¹.1 = x by rw [vecMul_vecMul, Units.mul_inv, vecMul_one]
  right_inv x := show x ᵥ* γ⁻¹.1 ᵥ* γ.1 = x by rw [vecMul_vecMul, Units.inv_mul, vecMul_one]

theorem finrank_comap (γ : GL (Fin n) ℚ) : finrank ℚ (S.comap γ.1.vecMulLinear) = finrank ℚ S :=
  ((rowEquiv γ).ofSubmodule' S).finrank_eq

theorem ratVec_rationalGL_mul (γ : GL (Fin n) ℚ) (x) : ratVec (rationalGL₂ k γ * g) x = ratVec g (x ᵥ* γ.1) := by
  simp only [ratVec_apply, vec, Units.val_mul, ← vecMul_vecMul]
  congr 1
  ext1 j
  simp [vecMul, dotProduct, rationalGL₂]

theorem closed_rationalGL_mul (γ : GL (Fin n) ℚ) : Closed ℓ (rationalGL₂ k γ * g) (S.comap γ.1.vecMulLinear) ↔ Closed ℓ g S := by
  have : adelic (rationalGL₂ k γ * g) (S.comap γ.1.vecMulLinear) = adelic g S := by
    unfold adelic
    conv_rhs => rw [← Set.image_preimage_eq (S : Set _) (rowEquiv γ).surjective, Set.image_image]
    exact congrArg _ (Set.image_congr fun x _ => ratVec_rationalGL_mul γ x)
  refine (rowEquiv γ).toEquiv.forall_congr fun x => ?_
  rw [near_iff, this, ratVec_rationalGL_mul, finrank_comap]
  rfl

theorem within_vecMul_maximalCompact {w : Fin n → Adele k} {κ : G k n} (hκ : κ ∈ Kmax k n) (h : Within ρ w) : Within ρ (w ᵥ* κ.1) := by
  refine ⟨fun j => IsInt.sum fun i _ => (h.1 i).mul (isInt_of_mem_maximalCompact hκ i j), le_of_eq_of_le ?_ h.2⟩
  have sq (z : Fin n → ℂ) : ((∑ j, ‖z j‖ ^ 2 : ℝ) : ℂ) = z ⬝ᵥ star z := by simp [dotProduct, Complex.mul_conj']
  have e (j) : ((w ᵥ* κ.1) j).1 = ((fun i => (w i).1) ᵥ* (infPart κ).1) j := by simp [vecMul, dotProduct, Prod.fst_sum]
  have u : (infPart κ).1 * (infPart κ).1ᴴ = 1 := hκ.1.2
  congr 1
  apply Complex.ofReal_injective
  simp only [e]
  rw [sq, sq, star_vecMul, dotProduct_mulVec, vecMul_vecMul, u, vecMul_one]

theorem near_mul_maximalCompact {κ : G k n} (hκ : κ ∈ Kmax k n) (h : Near ρ S g x) : Near ρ S (g * κ) x := by
  obtain ⟨y, hy, w⟩ := near_iff.1 h
  have e (x) : ratVec (g * κ) x = ratVec g x ᵥ* κ.1 := by simp only [ratVec_apply, vec, Units.val_mul, vecMul_vecMul]
  refine near_iff.2 ⟨y ᵥ* κ.1, ?_, by rw [e, ← add_vecMul]; exact within_vecMul_maximalCompact hκ w⟩
  refine (Submodule.span_le (p := (adelic (g * κ) S).comap κ.1.vecMulLinear)).2 ?_ hy
  rintro _ ⟨z, hz, rfl⟩
  exact Submodule.subset_span ⟨z, hz, e z⟩

theorem isClosed_within (ρ : ℝ) : IsClosed {w : Fin n → Adele k | Within ρ w} := by
  refine IsClosed.and ?_ (isClosed_le (by fun_prop) continuous_const)
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun j => (isClopen_isInt (k := k)).1.preimage (f := fun w : Fin n → Adele k => w j) (continuous_apply j)

@[fun_prop] theorem continuous_vec (x : Fin n → k) : Continuous fun g : G k n => vec x g :=
  continuous_const.matrix_vecMul Units.continuous_val

theorem measurable_near (ρ : ℝ) (S x) : Measurable fun g : G k n => Near ρ S g x := by
  obtain ⟨t, b, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian S)
  have cl : IsClosed {p : G k n × (Fin t → Adele k) | Within ρ (ratVec p.1 x + ∑ i, p.2 i • ratVec p.1 (b i))} :=
    (isClosed_within ρ).preimage (by simp only [ratVec_apply]; fun_prop)
  obtain ⟨K, hK, e⟩ := (isSigmaCompact_univ.of_isClosed_subset cl (Set.subset_univ _)).image continuous_fst
  refine measurableSet_setOfPred.1 ?_
  convert MeasurableSet.iUnion fun i => (hK i).measurableSet
  rw [e]
  ext g
  simp only [Set.mem_ofPred_eq, near_iff, adelic, span_image_span, ← Set.range_comp, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨by rintro ⟨_, ⟨c, rfl⟩, h⟩; exact ⟨(g, c), h, rfl⟩, by rintro ⟨p, h, rfl⟩; exact ⟨_, ⟨p.2, rfl⟩, h⟩⟩

section
variable (e : r + s = n) {R : Type} [Semiring R]

variable (R) in
def pad : (Fin r → R) →ₗ[R] Fin n → R where
  toFun x i := Sum.elim x 0 ((split e).symm i)
  map_add' x y := by ext i; simp only [Pi.add_apply]; cases (split e).symm i <;> simp
  map_smul' c x := by ext i; simp only [Pi.smul_apply]; cases (split e).symm i <;> simp

@[simp] theorem pad_inl (x : Fin r → R) (i) : pad e R x (split e (.inl i)) = x i := by simp [pad]
@[simp] theorem pad_inr (x : Fin r → R) (i) : pad e R x (split e (.inr i)) = 0 := by simp [pad]

theorem pad_injective : Function.Injective (pad e R) := fun x y h => funext fun i => by
  simpa using congrFun h (split e (.inl i))

theorem mem_firstSpan : x ∈ firstSpan n r ↔ ∀ i, x (split e (.inr i)) = 0 := by
  simp [firstSpan, forall_split e, (Fin.is_lt _).not_ge]

theorem firstSpan_eq : firstSpan n r = Submodule.map (pad e ℚ) ⊤ := by
  ext x
  rw [mem_firstSpan e]
  exact ⟨fun h => ⟨fun i => x (split e (.inl i)), trivial, funext (by simp [forall_split e, h])⟩, by rintro ⟨y, -, rfl⟩; simp⟩

theorem finrank_map_pad (T : Submodule ℚ (Fin r → ℚ)) : finrank ℚ (T.map (pad e ℚ)) = finrank ℚ T :=
  (T.equivMapOfInjective _ (pad_injective e)).finrank_eq.symm

include e in
theorem finrank_firstSpan : finrank ℚ (firstSpan n r) = r := by
  rw [firstSpan_eq e, finrank_map_pad]; simp

variable (h : G k r) (X : Matrix (Fin s) (Fin r) (Adele k)) (g : G k s)

theorem ratVec_pad (x) : ratVec (block e h X g) (pad e ℚ x) = pad e _ (ratVec h x) := by
  refine funext ((forall_split e).2 ⟨fun j => ?_, fun j => ?_⟩)
  · rw [ratVec_apply, vec_block_inl]; simp [ratVec_apply, vecMul, dotProduct]
  · rw [ratVec_apply, vec_block_inr]; simp [vec, vecMul, dotProduct]

theorem adelic_pad (T) : adelic (block e h X g) (Submodule.map (pad e ℚ) T) = (adelic h T).map (pad e _) := by
  simp only [adelic, Submodule.map_span, Submodule.map_coe, Set.image_image, ratVec_pad]

theorem adelic_top : adelic h ⊤ = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  rw [show y = y ᵥ* h⁻¹.1 ᵥ* h.1 by rw [vecMul_vecMul, Units.inv_mul, vecMul_one], vecMul_eq_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, ?_⟩)
  ext1 j
  simp only [ratVec_apply, vec, vecMul, dotProduct]
  rw [Finset.sum_eq_single i] <;> simp +contextual

theorem near_pad (T x) : Near ρ (Submodule.map (pad e ℚ) T) (block e h X g) (pad e ℚ x) ↔ Near ρ T h x := by
  have (w : Fin r → Adele k) : Within ρ (pad e _ w) ↔ Within ρ w := by simp [Within, forall_split e, sum_split e]
  simp only [near_iff, adelic_pad, ratVec_pad, Submodule.mem_map, exists_exists_and_eq_and, ← map_add, this]

theorem near_firstSpan : Near ρ (firstSpan n r) (block e h X g) x ↔ Within ρ (ratVec g fun i => x (split e (.inr i))) := by
  have inr (j) : ratVec (block e h X g) x (split e (.inr j)) = ratVec g (fun i => x (split e (.inr i))) j :=
    vec_block_inr ..
  simp only [near_iff, firstSpan_eq e, adelic_pad, adelic_top, Submodule.mem_map, exists_exists_and_eq_and]
  simp only [Within, forall_split e, sum_split e, Pi.add_apply, pad_inl, pad_inr, add_zero, inr]
  constructor
  · rintro ⟨y, -, int, le⟩
    exact ⟨int.2, (Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))).trans le⟩
  · exact fun H => ⟨fun j => -ratVec (block e h X g) x (split e (.inl j)), by simpa using H⟩

theorem closed_firstSpan : Closed ℓ (block e h X g) (firstSpan n r) ↔ g ∈ long k s (ℓ r) := by
  simp only [Closed, near_firstSpan, finrank_firstSpan e, mem_firstSpan e]
  refine ⟨fun H x hx => funext ?_, fun H x hx => congrFun (H _ hx)⟩
  simpa using H (fun i => Sum.elim 0 x ((split e).symm i)) (by simpa [ratVec_apply] using hx)

theorem closed_pad (hℓ : Monotone ℓ) (H : Closed ℓ (block e h X g) (firstSpan n r)) (T) :
    Closed ℓ (block e h X g) (Submodule.map (pad e ℚ) T) ↔ Closed ℓ h T := by
  rw [firstSpan_eq e] at H
  refine ⟨fun c x hx => ?_, fun c x hx => ?_⟩
  · obtain ⟨y, hy, eq⟩ := c (pad e ℚ x) (by rwa [near_pad, finrank_map_pad])
    rwa [← pad_injective e eq]
  · obtain ⟨y, -, rfl⟩ := H.mem hℓ (Submodule.map_mono le_top) hx
    exact ⟨y, c y (by rwa [near_pad, finrank_map_pad] at hx), rfl⟩

end

theorem small_of_within {w : Fin n → Adele k} (h : Within ρ w) (j) : Small ρ (w j) :=
  ⟨h.1 j, (Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖(w j).1‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ j))).trans h.2⟩

theorem within_of_small {w : Fin n → Adele k} (h : ∀ j, Small ρ (w j)) : Within (n * ρ) w := by
  refine ⟨fun j => (h j).1, (Real.sqrt_le_iff.2 ⟨by positivity,
    Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg (w j).1⟩).trans ?_⟩
  simpa using Finset.sum_le_sum (s := .univ) fun j _ => (h j).2

variable (k n) in
theorem exists_near_short [IsImaginaryQuadratic k] : ∃ C : ℝ, 1 ≤ C ∧ ∀ ρ ≥ 0, ∀ (g : G k n) S x, Near ρ S g x →
    S ≤ (shortSpan ρ g).comap (castMap k n) → castMap k n x ∈ shortSpan (C * ρ) g := by
  obtain ⟨C, hC, round⟩ := exists_round k
  have one : 1 ≤ 1 + n * C := le_add_of_nonneg_right (by positivity)
  refine ⟨1 + n * C, one, fun ρ hρ g S x ⟨y, hy, w⟩ sub => ?_⟩
  obtain ⟨b, hb, span, -⟩ := Submodule.exists_fun_fin_finrank_span_eq k (shortVecs ρ g)
  have card : finrank k (Submodule.span k (shortVecs ρ g)) ≤ n := by simpa using (Submodule.span k (shortVecs ρ g)).finrank_le
  have : y ∈ Submodule.span (Adele k) (vecMap g '' Submodule.span k (Set.range b)) := by
    refine Submodule.span_mono ?_ hy
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨castMap k n z, span.ge (sub hz), rfl⟩
  rw [span_image_span, ← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at this
  obtain ⟨c, hc⟩ := this
  choose a ha using fun i => round (c i)
  have mem : ∑ i, a i • b i ∈ shortSpan ((1 + n * C) * ρ) g := shortSpan_mono (le_mul_of_one_le_left hρ one) g
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hb i)))
  refine (Submodule.add_mem_iff_left _ mem).1 (Submodule.subset_span fun j => ?_)
  have e : vec (castMap k n x + ∑ i, a i • b i) g j =
      (vecMap g (castMap k n x) + y) j - ∑ i, (c i - principal k (a i)) * vecMap g (b i) j := by
    change vecMap g _ j = _
    rw [← hc]
    simp only [map_add, map_sum, map_smulₛₗ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, Function.comp_apply]
    abel
  have w : Small ρ ((vecMap g (castMap k n x) + y) j) := small_of_within w j
  rw [e]
  refine ⟨w.1.sub (IsInt.sum fun i _ => (ha i).1.mul (hb i j).1), ?_⟩
  rw [Prod.fst_sub, Prod.fst_sum, add_mul, one_mul]
  refine norm_sub_le_of_le w.2 ((norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (ha i).2 (hb i j).2).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  gcongr

end AutomorphicGLn.Family.GeometricSide₂.Cores
