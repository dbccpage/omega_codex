import Gln.GaussianModel.Varieties.Contraction.Kernel
noncomputable section
namespace GaussianVarieties.Transfer
open Matrix Filter Contract MulOpposite
open scoped Kronecker

class Rational (A : Type) [CommRing A] [Algebra A Qbar] : Prop where
  injective : Function.Injective (algebraMap A Qbar)
  out (a : A) : ∃ r : ℚ, algebraMap A Qbar a = r

variable {A J : Type} [CommRing A] [Algebra A Qbar] [Fintype J] {G : Local A} (𝔣 𝔤 : G.Frame) [G.Has 𝔣] [G.Has 𝔤]

def plain : 𝔣.Mat (fun _ => A) →+* 𝔣.Mat (fun _ => Qbar) × G.Oᵐᵒᵖ := .prod (.pi fun i => (algebraMap A Qbar).mapMatrix.comp (Pi.evalRingHom _ i))
  { toFun m := op (G.mat 𝔣 fun i => (m i)ᵀ)
    map_one' := congrArg op ((congrArg _ (funext fun _ => transpose_one)).trans (map_one _))
    map_mul' _ _ := congrArg op ((congrArg _ (funext fun _ => transpose_mul ..)).trans (map_mul (G.mat 𝔣) _ _))
    map_zero' := congrArg op (map_zero (G.mat 𝔣))
    map_add' _ _ := congrArg op (map_add (G.mat 𝔣) _ _) }

def pairs : Subalgebra Qbar (𝔣.Mat (fun _ => Qbar) × G.Oᵐᵒᵖ) := Algebra.adjoin Qbar (.range (plain 𝔣))

theorem plain_mem (m) : plain 𝔣 m ∈ pairs 𝔣 := Algebra.subset_adjoin ⟨m, rfl⟩

theorem sum_mem_pairs (ω : J → Qbar) (m : J → 𝔣.Mat fun _ => A) :
    (fun i => of fun p q => ∑ j, ω j * algebraMap A Qbar (m j i q p), op (∑ j, ω j • G.mat 𝔣 (m j))) ∈ pairs 𝔣 := by
  convert sum_mem (t := .univ) fun j _ => (pairs 𝔣).smul_mem (plain_mem 𝔣 fun i => (m j i)ᵀ) (ω j)
  · ext; simp [Prod.fst_sum, plain, Matrix.sum_apply]
  · simp [Prod.snd_sum, plain]

variable {𝔣 𝔤} {x : 𝔣.Mat (fun _ => Qbar) × G.Oᵐᵒᵖ}

theorem exists_sum (h : x ∈ pairs 𝔣) : ∃ (n : ℕ) (ω : Fin n → Qbar) (m : Fin n → _), x = ∑ j, ω j • plain 𝔣 (m j) := by
  obtain ⟨n, ω, m, e⟩ := Submodule.mem_span_set'.1 ((Algebra.adjoin_eq_span_of_subset Qbar (s := .range (plain 𝔣))
    fun _ m => Submodule.subset_span ((MonoidHom.mrange (plain 𝔣)).closure_eq.le m)).le h)
  choose m' k using fun j => (m j).2
  exact ⟨n, ω, m', by simp only [k, e]⟩

theorem kronecker_mem {y} (h : x ∈ pairs 𝔣) (k : y ∈ pairs 𝔤) : (fun i => x.1 i ⊗ₖ y.1 i, x.2 * op (𝔣.shift y.2.unop)) ∈ pairs (𝔣.mul 𝔤) := by
  obtain ⟨_, ω, m, rfl⟩ := exists_sum h
  obtain ⟨_, ω', m', rfl⟩ := exists_sum k
  convert sum_mem_pairs (𝔣.mul 𝔤) (fun j : _ × _ => ω j.1 * ω' j.2) fun j i => (m j.1 i)ᵀ ⊗ₖ (m' j.2 i)ᵀ using 2
  · ext; simp [Prod.fst_sum, plain, Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_mul_sum, mul_mul_mul_comm]
  · simp [Prod.snd_sum, plain, Local.mat_kronecker, Fintype.sum_prod_type, Finset.sum_mul_sum, smul_smul, mul_comm]

theorem commute_pairs (h : x ∈ pairs 𝔣) {z : G.O} (c : ∀ m, Commute (G.mat 𝔣 m) z) : Commute x.2 (op z) := by
  obtain ⟨_, ω, m, rfl⟩ := exists_sum h
  rw [Prod.snd_sum]; exact .sum_left _ _ _ fun j _ => (c _).op.smul_left (ω j)

variable [Rational A]

theorem eq_zero_of_pairs (h : x ∈ pairs 𝔣) (z : ∀ᶠ i in G.filter, x.1 i = 0) : x.2 = 0 := by
  obtain ⟨n, ω, m, rfl⟩ := exists_sum h
  have := Module.Finite.span_of_finite ℤ (Set.finite_range ω)
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Submodule.span ℤ (.range ω))
  choose c e using fun j => b.mem_submodule_iff'.1 (Submodule.subset_span ⟨j, rfl⟩)
  have : ∑ j, ω j • plain 𝔣 (m j) = ∑ k, (b k).1 • plain 𝔣 (∑ j, c j k • m j) := by
    simp only [map_sum, map_zsmul, Finset.smul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (congrArg (· • _) (e j)).trans (by simp only [Finset.sum_smul, smul_assoc, smul_comm (c _ _)])
  rw [this] at z ⊢
  obtain ⟨m', e⟩ : ∃ m' : Fin r → _, ∀ k, ∑ j, c j k • m j = m' k := ⟨_, fun _ => rfl⟩
  simp only [e] at z ⊢
  have li := Fintype.linearIndependent_iff.1 ((LinearIndependent.iff_fractionRing ℤ ℚ).1 (b.linearIndependent.map' _ (Submodule.ker_subtype _)))
  choose q hq using Rational.out (A := A)
  have (k : Fin r) : G.mat 𝔣 (fun i => (m' k i)ᵀ) = G.mat 𝔣 0 := G.mat_congr 𝔣 <| z.mono fun i z => ext fun u v => Rational.injective <| by
    rw [transpose_apply, hq, li (fun k => q (m' k i v u)) (by simpa [Prod.fst_sum, plain, Matrix.sum_apply, hq, Rat.smul_def, mul_comm] using congr($z v u)) k]; simp
  simp [Prod.snd_sum, plain, this]

theorem eq_of_pairs {y} (h : x ∈ pairs 𝔣) (k : y ∈ pairs 𝔣) (e : ∀ᶠ i in G.filter, x.1 i = y.1 i) : x.2 = y.2 :=
  sub_eq_zero.1 (eq_zero_of_pairs (sub_mem h k) (e.mono fun _ => sub_eq_zero.2))

variable (𝔣) in
def wide (m : 𝔣.Mat fun _ => Qbar) : G.Oᵐᵒᵖ := Classical.epsilon fun y => (m, y) ∈ pairs 𝔣

theorem wide_eq (h : x ∈ pairs 𝔣) : wide 𝔣 x.1 = x.2 := eq_of_pairs (Classical.epsilon_spec (p := fun y => (x.1, y) ∈ pairs 𝔣) ⟨_, h⟩) h (.of_forall fun _ => rfl)

variable (𝔣) (B : Subalgebra A Qbar) [Module.Finite A B]

omit [Rational A] in
theorem exists_parts : ∃ (n : ℕ) (ω : Fin n → Qbar) (c : B → Fin n → A), ∀ x : B, ∑ j, ω j * algebraMap A Qbar (c x j) = x := by
  obtain ⟨n, ω, e⟩ := Module.Finite.exists_fin (R := A) (M := B)
  choose c h using fun x => (Submodule.mem_span_range_iff_exists_fun A).1 (Submodule.eq_top_iff'.1 e x)
  exact ⟨n, (ω ·), c, fun x => by simpa [Algebra.smul_def, mul_comm] using congr(($(h x)).1)⟩

variable {B} in
theorem wide_mem (m : 𝔣.Mat fun _ => B) : (fun i => (m i).map B.val, wide 𝔣 fun i => (m i).map B.val) ∈ pairs 𝔣 := by
  obtain ⟨n, ω, c, e⟩ := exists_parts B
  have := sum_mem_pairs 𝔣 ω fun j i => of fun p q => c (m i q p) j
  simp only [of_apply, e] at this
  exact (wide_eq this).symm ▸ this

def wideHom : 𝔣.Mat (fun _ => B) →+* G.Oᵐᵒᵖ := .mk' ⟨⟨fun m => wide 𝔣 fun i => (m i).map B.val, eq_of_pairs (wide_mem 𝔣 1) (one_mem _) (by simp)⟩,
  fun m n => eq_of_pairs (wide_mem 𝔣 _) (mul_mem (wide_mem 𝔣 m) (wide_mem 𝔣 n)) (.of_forall fun _ => Matrix.map_mul (f := B.val.toRingHom))⟩
  fun m n => eq_of_pairs (wide_mem 𝔣 _) (add_mem (wide_mem 𝔣 m) (wide_mem 𝔣 n)) (.of_forall fun _ => rfl)

variable {𝔣 B}

theorem wideHom_congr {m n} (e : ∀ᶠ i in G.filter, m i = n i) : wideHom 𝔣 B m = wideHom 𝔣 B n := eq_of_pairs (wide_mem 𝔣 m) (wide_mem 𝔣 n) (e.mono fun _ e => by simp [e])

theorem wideHom_kronecker (m n) : (wideHom (𝔣.mul 𝔤) B fun i => m i ⊗ₖ n i) = wideHom 𝔣 B m * op (𝔣.shift (wideHom 𝔤 B n).unop) :=
  wide_eq (kronecker_mem (wide_mem 𝔣 m) (wide_mem 𝔤 n))

theorem wideHom_scalar (c : B) : (wideHom 𝔣 B fun _ => c • 1) = algebraMap Qbar _ c := eq_of_pairs (wide_mem 𝔣 _) ((pairs 𝔣).algebraMap_mem c) <|
  .of_forall fun _ => ext fun p q => by by_cases e : p = q <;> simp [e, algebraMap_matrix_apply]

theorem wideHom_shift (m z) : Commute (wideHom 𝔣 B m) (op (𝔣.shift z)) := commute_pairs (wide_mem 𝔣 m) fun _ => G.mat_shift ..

end GaussianVarieties.Transfer
