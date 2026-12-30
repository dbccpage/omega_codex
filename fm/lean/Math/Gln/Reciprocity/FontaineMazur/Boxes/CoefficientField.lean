import Mathlib

noncomputable section

open NumberField
open scoped Pointwise

namespace FontaineMazurTheory.Boxes

structure Base where
  E : Type
  [field : Field E]
  [numberField : NumberField E]
  [isTotallyComplex : IsTotallyComplex E]
  embedding : InfinitePlace E → E →+* ℂ
  mk_embedding : ∀ w, InfinitePlace.mk (embedding w) = w
  ϖ : 𝓞 E
  two_le : ∀ w : InfinitePlace E, 2 ≤ w ϖ
  Adic : Type
  [commRing : CommRing Adic]
  [isDomain : IsDomain Adic]
  [isDiscreteValuationRing : IsDiscreteValuationRing Adic]
  [algebra : Algebra (𝓞 E) Adic]
  dvd_of_dvd' : ∀ (n : ℕ) (a : 𝓞 E), algebraMap _ Adic ϖ ^ n ∣ algebraMap _ Adic a → ϖ ^ n ∣ a
  exists_dvd_sub' : ∀ (n : ℕ) (x : Adic), ∃ a : 𝓞 E, algebraMap _ Adic ϖ ^ n ∣ x - algebraMap _ Adic a

namespace Base

attribute [instance] field numberField isTotallyComplex commRing isDomain isDiscreteValuationRing algebra

variable (B : Base) {n : ℕ}

instance decidableEqPlace : DecidableEq (InfinitePlace B.E) := Classical.decEq _

abbrev Space := InfinitePlace B.E → ℂ

def emb : 𝓞 B.E →+* B.Space := RingHom.pi fun w => (B.embedding w).comp (algebraMap _ _)

theorem emb_apply (a : 𝓞 B.E) (w) : B.emb a w = B.embedding w a := rfl

theorem norm_emb_apply (a : 𝓞 B.E) (w) : ‖B.emb a w‖ = w a := by
  rw [emb_apply, ← InfinitePlace.apply, B.mk_embedding]

theorem emb_injective : Function.Injective B.emb := fun _ _ h =>
  RingOfIntegers.ext ((B.embedding (Classical.arbitrary _)).injective (congrFun h _))

def radix : B.Space := B.emb B.ϖ

def gen : B.Adic := algebraMap _ _ B.ϖ

@[simp] theorem emb_ϖ : B.emb B.ϖ = B.radix := rfl

@[simp] theorem algebraMap_ϖ : algebraMap _ B.Adic B.ϖ = B.gen := rfl

theorem two_le_norm_radix (w) : 2 ≤ ‖B.radix w‖ := (B.two_le w).trans (B.norm_emb_apply _ w).ge

@[simp] theorem radix_ne_zero (w) : B.radix w ≠ 0 :=
  norm_pos_iff.1 (two_pos.trans_le (B.two_le_norm_radix w))

theorem ϖ_ne_zero : B.ϖ ≠ 0 := fun h => B.radix_ne_zero (Classical.arbitrary _) (by rw [radix, h]; simp)

theorem gen_pow_dvd_iff {a : 𝓞 B.E} : B.gen ^ n ∣ algebraMap _ B.Adic a ↔ B.ϖ ^ n ∣ a :=
  ⟨B.dvd_of_dvd' n a, fun h => by simpa using map_dvd (algebraMap _ B.Adic) h⟩

theorem exists_dvd_sub (n : ℕ) (x : B.Adic) : ∃ a : 𝓞 B.E, B.gen ^ n ∣ x - algebraMap _ B.Adic a :=
  B.exists_dvd_sub' n x

def unit : ℝ := Real.log (Nat.card (𝓞 B.E ⧸ Ideal.span {B.ϖ}))

section

local instance spaceAlgebra : Algebra (𝓞 B.E) B.Space := B.emb.toAlgebra

def Torus : Type :=
  B.Space ⧸ (1 : Submodule (𝓞 B.E) B.Space)

instance : AddCommGroup B.Torus :=
  inferInstanceAs (AddCommGroup (B.Space ⧸ (1 : Submodule (𝓞 B.E) B.Space)))

instance : Module (𝓞 B.E) B.Torus :=
  inferInstanceAs (Module (𝓞 B.E) (B.Space ⧸ (1 : Submodule (𝓞 B.E) B.Space)))

def toTorus : B.Space →+ B.Torus :=
  (1 : Submodule (𝓞 B.E) B.Space).mkQ.toAddMonoidHom

theorem toTorus_surjective : Function.Surjective B.toTorus := Quot.mk_surjective

theorem smul_toTorus (a : 𝓞 B.E) (z : B.Space) : a • B.toTorus z = B.toTorus (B.emb a * z) := rfl

theorem toTorus_eq_zero {z : B.Space} : B.toTorus z = 0 ↔ ∃ a, B.emb a = z :=
  (Submodule.Quotient.mk_eq_zero (1 : Submodule (𝓞 B.E) B.Space)).trans Submodule.mem_one

end

@[simp] theorem toTorus_emb (a : 𝓞 B.E) : B.toTorus (B.emb a) = 0 := B.toTorus_eq_zero.2 ⟨a, rfl⟩

def len (t : ℕ) (x : B.Torus) : ℝ := ⨅ z : {z // B.toTorus z = x}, ‖B.radix ^ t * z.1‖

theorem exists_basis : ∃ b : Module.Basis (Fin (Module.finrank ℚ B.E)) ℝ B.Space,
    (Submodule.span ℤ (Set.range b) : Set B.Space) = Set.range B.emb := by
  classical
  have each (w : InfinitePlace B.E) : ∃ f : ℂ →ₗ[ℝ] ℂ, ∀ x, f (B.embedding w x) = w.embedding x := by
    rcases InfinitePlace.mk_eq_iff.1 ((B.mk_embedding w).trans w.mk_embedding.symm) with h | h
    · exact ⟨.id, fun x => by rw [h]; rfl⟩
    · exact ⟨Complex.conjAe.toLinearMap, fun x => by rw [← h]; rfl⟩
  choose f hf using each
  let F : B.Space →ₗ[ℝ] mixedEmbedding.mixedSpace B.E := .prod 0 (.pi fun w => f w.1 ∘ₗ .proj w.1)
  have hF (a : 𝓞 B.E) : F (B.emb a) = mixedEmbedding B.E a := by
    ext w
    · exact absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
    · simp [F, emb_apply, hf]
  have indep : LinearIndependent ℝ (B.emb ∘ RingOfIntegers.basis B.E) := .of_comp F (by
    convert (mixedEmbedding.latticeBasis B.E).linearIndependent
    funext i
    simp [hF])
  have card : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 B.E)) = Module.finrank ℚ B.E := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  have rank : Module.finrank ℚ B.E = Module.finrank ℝ B.Space := by
    rw [Module.finrank_pi_fintype, ← InfinitePlace.sum_mult_eq]
    simp
  refine ⟨(basisOfLinearIndependentOfCardEqFinrank indep (card.trans rank)).reindex
    (Fintype.equivFinOfCardEq card), ?_⟩
  rw [Module.Basis.range_reindex, coe_basisOfLinearIndependentOfCardEqFinrank, Set.range_comp]
  have := Submodule.span_image (s := Set.range (RingOfIntegers.basis B.E)) B.emb.toAddMonoidHom.toIntLinearMap
  rw [Module.Basis.span_eq, Submodule.map_top] at this
  exact congrArg SetLike.coe this

def basis : Module.Basis (Fin (Module.finrank ℚ B.E)) ℝ B.Space := B.exists_basis.choose

def floor (z : B.Space) : 𝓞 B.E := Function.invFun B.emb (ZSpan.floor B.basis z)

def lift (x : B.Torus) : B.Space := ZSpan.fract B.basis (B.toTorus_surjective x).choose

def round (t : ℕ) (x : B.Torus) : B.Torus := x - B.toTorus (B.lift (B.ϖ ^ t • x) / B.radix ^ t)

theorem toTorus_div_eq_zero {a : 𝓞 B.E} : B.toTorus (B.emb a / B.radix ^ n) = 0 ↔ B.ϖ ^ n ∣ a := by
  rw [toTorus_eq_zero]
  refine exists_congr fun c => ?_
  rw [← B.emb_injective.eq_iff, map_mul, map_pow, emb_ϖ, funext_iff, funext_iff]
  refine forall_congr' fun w => ?_
  simp only [Pi.div_apply, Pi.pow_apply, Pi.mul_apply]
  rw [eq_div_iff (by simp), mul_comm, eq_comm]

theorem toTorus_div_congr {x : B.Adic} {a b : 𝓞 B.E} (ha : B.gen ^ n ∣ x - algebraMap _ _ a)
    (hb : B.gen ^ n ∣ x - algebraMap _ _ b) :
    B.toTorus (B.emb a / B.radix ^ n) = B.toTorus (B.emb b / B.radix ^ n) := by
  have := B.toTorus_div_eq_zero.2 (B.gen_pow_dvd_iff (a := a - b).1 (by simpa using dvd_sub hb ha))
  rwa [map_sub, div_eq_mul_inv, sub_mul, map_sub, sub_eq_zero, ← div_eq_mul_inv, ← div_eq_mul_inv] at this

def frac (n : ℕ) : B.Adic →+ B.Torus :=
  .mk' (fun x => B.toTorus (B.emb (B.exists_dvd_sub n x).choose / B.radix ^ n)) fun x y => by
    have h := dvd_add (B.exists_dvd_sub n x).choose_spec (B.exists_dvd_sub n y).choose_spec
    rw [sub_add_sub_comm, ← map_add] at h
    rw [B.toTorus_div_congr (B.exists_dvd_sub n (x + y)).choose_spec h]
    simp only [map_add, div_eq_mul_inv, add_mul]

theorem frac_eq {x : B.Adic} {a : 𝓞 B.E} (h : B.gen ^ n ∣ x - algebraMap _ _ a) :
    B.frac n x = B.toTorus (B.emb a / B.radix ^ n) :=
  B.toTorus_div_congr (B.exists_dvd_sub n x).choose_spec h

theorem frac_algebraMap (n : ℕ) (a : 𝓞 B.E) :
    B.frac n (algebraMap _ _ a) = B.toTorus (B.emb a / B.radix ^ n) := B.frac_eq (by simp)

theorem frac_eq_zero {x : B.Adic} : B.frac n x = 0 ↔ B.gen ^ n ∣ x := by
  obtain ⟨a, h⟩ := B.exists_dvd_sub n x
  rw [B.frac_eq h, toTorus_div_eq_zero, ← gen_pow_dvd_iff, dvd_iff_dvd_of_dvd_sub h]

theorem frac_mul (n : ℕ) (c : 𝓞 B.E) (x : B.Adic) : B.frac n (algebraMap _ _ c * x) = c • B.frac n x := by
  obtain ⟨a, h⟩ := B.exists_dvd_sub n x
  rw [B.frac_eq h, B.frac_eq (a := c * a) (by rw [map_mul, ← mul_sub]; exact h.mul_left _), smul_toTorus,
    map_mul, mul_div_assoc]

theorem frac_pow_mul (k n : ℕ) (x : B.Adic) : B.frac (k + n) (B.gen ^ k * x) = B.frac n x := by
  obtain ⟨a, h⟩ := B.exists_dvd_sub n x
  rw [B.frac_eq h, B.frac_eq (a := B.ϖ ^ k * a) (by simpa [pow_add, mul_sub] using mul_dvd_mul_left (B.gen ^ k) h)]
  congr 1
  ext w
  simp [pow_add, mul_div_mul_left]

variable {M : Type} [AddCommGroup M] [Module B.Adic M]

variable (M) in
abbrev Level (n : ℕ) := QuotSMulTop (B.gen ^ n) M

theorem mk_eq_zero {f : M} : (Submodule.Quotient.mk f : B.Level M n) = 0 ↔ ∃ f', B.gen ^ n • f' = f := by
  simp [Submodule.mem_smul_pointwise_iff_exists]

instance [Module.Finite B.Adic M] : Finite (B.Level M n) := by
  obtain ⟨k, f, onto⟩ := Module.Finite.exists_fin' B.Adic M
  have : Finite (𝓞 B.E ⧸ Ideal.span {B.ϖ ^ n}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [B.ϖ_ne_zero])
  refine .of_surjective (fun a : Fin k → 𝓞 B.E ⧸ Ideal.span {B.ϖ ^ n} =>
    Submodule.Quotient.mk (f fun i => algebraMap _ _ (a i).out)) fun y => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, rfl⟩ := onto y
  have key (i) : ∃ a : 𝓞 B.E ⧸ Ideal.span {B.ϖ ^ n}, B.gen ^ n ∣ algebraMap _ _ a.out - x i := by
    obtain ⟨a, h⟩ := B.exists_dvd_sub n (x i)
    have h' := B.gen_pow_dvd_iff.2 (Ideal.mem_span_singleton.1
      (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk (Ideal.span {B.ϖ ^ n}) a))))
    exact ⟨Ideal.Quotient.mk _ a, by simpa using dvd_sub h' h⟩
  choose a c h using key
  refine ⟨a, sub_eq_zero.1 ?_⟩
  rw [← Submodule.Quotient.mk_sub, ← map_sub, mk_eq_zero]
  exact ⟨f c, by rw [← map_smul]; exact congrArg f (funext fun i => (h i).symm)⟩

def read (n : ℕ) (l : M →ₗ[B.Adic] B.Adic) : B.Level M n →+ B.Torus :=
  QuotientAddGroup.lift (B.gen ^ n • ⊤ : Submodule B.Adic M).toAddSubgroup
    ((B.frac n).comp l.toAddMonoidHom) (by
      rintro _ ⟨f, -, rfl⟩
      exact B.frac_eq_zero.2 ⟨l f, map_smul l _ _⟩)

@[simp] theorem read_mk (n : ℕ) (l : M →ₗ[B.Adic] B.Adic) (f : M) :
    B.read n l (Submodule.Quotient.mk f) = B.frac n (l f) := rfl

abbrev Digits (n : ℕ) := B.Level B.Adic n

def seed (z : B.Digits n) : B.Space := B.lift (B.read n .id z)

end Base

end FontaineMazurTheory.Boxes
