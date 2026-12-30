import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.ExistenceUniqueness
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriLocalRing
import Mathlib.LinearAlgebra.FreeModule.PID
section

noncomputable section
open Matrix ChangeOfWeight.LowerUpperIntegrality

namespace ChangeOfWeight.LowerUpperIntegrality
open ChangeOfWeight.IwahoriLUDecomposition
variable {F : Type*} [Field F] {m : ℕ} {O : Type*} [CommRing O]

theorem leadingPrincipalMinor_map (f : O →+* F) (g : Matrix (Fin m) (Fin m) O) (k : ℕ) (hk : k ≤ m) :
    leadingPrincipalMinor (g.map f) k hk = f (leadingPrincipalMinor g k hk) := by
  rw [leadingPrincipalMinor, leadingPrincipalMinor, RingHom.map_det]; rfl

theorem low_map (f : O →+* F) {L : Matrix (Fin m) (Fin m) O} (hL : L.IsLowerTriangular) :
    (L.map f).IsLowerTriangular := fun _ _ h => by simp [hL h]

theorem uni_map (f : O →+* F) {U : Matrix (Fin m) (Fin m) O} (hU : IsUni U) :
    IsUni (U.map f) := ⟨fun _ _ h => by simp [hU.1 h], fun i => by simp [hU.2]⟩

end ChangeOfWeight.LowerUpperIntegrality

namespace ChangeOfWeight.IwahoriLUDecomposition
variable {F : Type*} [Field F] {m : ℕ}

theorem iwahori_up_low (O : Subring F) [IsLocalRing O] {ϖ : O} (hϖ : ¬ IsUnit ϖ)
    {n k : Matrix (Fin m) (Fin m) O} (hn : IsUni n) (hk : IsUnit k.det) (hkb : BelowIn k ϖ) :
    LeadingMinorsNeZero ((n * k).map O.subtype) ∧
    (∀ (j : ℕ) (hj : j ≤ m), IsUnit (leadingPrincipalMinor (n * k) j hj) ∧
      leadingPrincipalMinor ((n * k).map O.subtype) j hj = leadingPrincipalMinor (n * k) j hj) ∧
    (∃ U : Matrix (Fin m) (Fin m) O, IsUni U ∧ up ((n * k).map O.subtype) = U.map O.subtype) ∧
    (∃ L : Matrix (Fin m) (Fin m) O, L.IsLowerTriangular ∧ (∀ i, IsUnit (L i i)) ∧
      BelowIn L ϖ ∧ low ((n * k).map O.subtype) = L.map O.subtype) := by
  obtain ⟨L, U, hL, hL0, hLb, hU, he⟩ := iwahori_LU hϖ hn hk hkb
  have hg : (n * k).map O.subtype = L.map O.subtype * U.map O.subtype := by
    rw [he, Matrix.map_mul]
  have h0 : ∀ i, L.map O.subtype i i ≠ 0 := fun i => by
    simp only [map_apply, Subring.coe_subtype]
    exact_mod_cast (hL0 i).ne_zero
  refine ⟨leadingMinorsNeZero_of_eq_lower_mul_upper (low_map _ hL) h0 (uni_map _ hU) hg, fun j hj =>
    ⟨iwahori_leadingPrincipalMinor hϖ hn hk hkb j hj, leadingPrincipalMinor_map _ _ j hj⟩,
    ⟨U, hU, up_eq (low_map _ hL) h0 (uni_map _ hU) hg⟩,
    ⟨L, hL, hL0, hLb, low_eq (low_map _ hL) h0 (uni_map _ hU) hg⟩⟩

theorem torus_up_low (O : Subring F) {ϖ : O} (hϖ : ϖ ≠ 0) {n : Matrix (Fin m) (Fin m) O}
    (hn : IsUni n) (a : Fin m → ℕ) :
    LeadingMinorsNeZero ((n * diagonal fun i => ϖ ^ a i).map O.subtype) ∧
    up ((n * diagonal fun i => ϖ ^ a i).map O.subtype) =
      diagonal (fun i => ((ϖ : F) ^ a i)⁻¹) * n.map O.subtype *
        diagonal (fun i => (ϖ : F) ^ a i) ∧
    low ((n * diagonal fun i => ϖ ^ a i).map O.subtype) =
      (diagonal fun i => ϖ ^ a i).map O.subtype := by
  have hϖ' : (ϖ : F) ≠ 0 := by exact_mod_cast hϖ
  have ht : (diagonal fun i => ϖ ^ a i).map O.subtype = diagonal fun i => (ϖ : F) ^ a i := by
    rw [diagonal_map (map_zero _)]; simp
  rw [Matrix.map_mul, ht]
  exact up_low_torus (uni_map _ hn) hϖ' a

theorem torus_up_mem (O : Subring F) {ϖ : O} (hϖ : ϖ ≠ 0) {n : Matrix (Fin m) (Fin m) O}
    (hn : IsUni n) {a : Fin m → ℕ} (ha : Monotone a) (i j : Fin m) :
    up ((n * diagonal fun i => ϖ ^ a i).map O.subtype) i j ∈ O := by
  have hϖ' : (ϖ : F) ≠ 0 := by exact_mod_cast hϖ
  rw [(torus_up_low O hϖ hn a).2.1]
  simp only [mul_diagonal, diagonal_mul, map_apply, Subring.coe_subtype]
  rcases lt_or_ge j i with hij | hij
  · rw [hn.1 (show id j < id i from hij)]; simp
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (ha hij)
    have : ((ϖ : F) ^ a i)⁻¹ * (n i j : F) * (ϖ : F) ^ a j = ((n i j * ϖ ^ d : O) : F) := by
      rw [hd, pow_add]
      push_cast
      field_simp
    rw [this]
    exact (n i j * ϖ ^ d).2

end ChangeOfWeight.IwahoriLUDecomposition
end
end
section

open Matrix Finset

namespace ChangeOfWeight.MinorMonomialLattice

variable {R : Type*} [CommRing R] {m k : ℕ}

abbrev CardSubset (m k : ℕ) : Type := {s : Finset (Fin m) // s.card = k}

def sortedEnum (s : CardSubset m k) : Fin k → Fin m := fun a => s.1.orderEmbOfFin s.2 a

def rowOrderedMinor (r : Fin k → Fin m) (u : CardSubset m k) (M : Matrix (Fin m) (Fin m) R) : R :=
  (M.submatrix r (sortedEnum u)).det

def sortedMinor₂ (t u : CardSubset m k) (M : Matrix (Fin m) (Fin m) R) : R :=
  (M.submatrix (sortedEnum t) (sortedEnum u)).det

theorem sortedEnum_injective (s : CardSubset m k) : Function.Injective (sortedEnum s) :=
  (s.1.orderEmbOfFin s.2).injective

theorem image_sortedEnum (s : CardSubset m k) : univ.image (sortedEnum s) = s.1 :=
  image_orderEmbOfFin_univ s.1 s.2

theorem det_mul_expand (X : Matrix (Fin k) (Fin m) R) (B : Matrix (Fin m) (Fin k) R) :
    (X * B).det = ∑ f : Fin k → Fin m, (∏ j, B (f j) j) * (X.submatrix id f).det := by
  classical
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ,
    submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem det_sub_noninj (X : Matrix (Fin k) (Fin m) R) (f : Fin k → Fin m)
    (hf : ¬ Function.Injective f) : (X.submatrix id f).det = 0 := by
  obtain ⟨a, b, e, ab⟩ := Function.not_injective_iff.1 hf
  exact det_zero_of_column_eq ab (fun j => by simp [e])

theorem image_comp_perm (t : CardSubset m k) (σ : Equiv.Perm (Fin k)) :
    univ.image (sortedEnum t ∘ σ) = t.1 := by
  rw [← image_image, image_univ_equiv, image_sortedEnum]

theorem sum_regroup {M : Type*} [AddCommMonoid M] (T : (Fin k → Fin m) → M)
    (hT : ∀ f, ¬ Function.Injective f → T f = 0) :
    ∑ f, T f = ∑ t : CardSubset m k, ∑ σ : Equiv.Perm (Fin k), T (sortedEnum t ∘ σ) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => sortedEnum x.1 ∘ x.2) (fun _ _ _ => mem_univ _) ?_ ?_
    (fun _ _ _ => rfl)
  · rintro ⟨t, σ⟩ _ _ ⟨t', σ'⟩ _ _ h
    have ht : t = t' := Subtype.ext (by
      rw [← image_comp_perm t σ, ← image_comp_perm t' σ']
      exact congrArg (fun g => univ.image g) h)
    subst ht
    exact Prod.ext rfl (Equiv.ext fun j => sortedEnum_injective t (congrFun h j))
  · intro f _ hf
    have hinj : Function.Injective f := by
      by_contra h; exact hf (hT f h)
    let t : CardSubset m k := ⟨univ.image f, by rw [card_image_of_injective _ hinj]; simp⟩
    have hm : ∀ j, ∃ a, sortedEnum t a = f j := fun j => by
      have : f j ∈ (t.1 : Set (Fin m)) := by simp [t]
      rw [← range_orderEmbOfFin t.1 t.2] at this
      exact this
    choose g hg using hm
    have gi : Function.Injective g := fun a b h => hinj (by rw [← hg a, ← hg b, h])
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 gi)
    have e : sortedEnum t ∘ σ = f := funext fun j => hg j
    exact ⟨(t, σ), mem_univ _, by show T (sortedEnum t ∘ σ) ≠ 0; rw [e]; exact hf, e⟩

theorem rowOrderedMinor_mul (r : Fin k → Fin m) (u : CardSubset m k) (M N : Matrix (Fin m) (Fin m) R) :
    rowOrderedMinor r u (M * N) = ∑ t : CardSubset m k, rowOrderedMinor r t M * sortedMinor₂ t u N := by
  rw [rowOrderedMinor, submatrix_mul M N r id (sortedEnum u) Function.bijective_id, det_mul_expand]
  rw [sum_regroup _ (fun f hf => by rw [det_sub_noninj _ f hf, mul_zero])]
  refine sum_congr rfl fun t _ => ?_
  have e1 : ∀ σ : Equiv.Perm (Fin k),
      ((M.submatrix r id).submatrix id (sortedEnum t ∘ σ)).det = Equiv.Perm.sign σ * rowOrderedMinor r t M :=
    fun σ => by rw [rowOrderedMinor, ← det_permute']; rfl
  simp only [e1]
  rw [sortedMinor₂, det_apply', Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, Function.comp_apply, id]
  ring

end ChangeOfWeight.MinorMonomialLattice
end
section

open Matrix Finset

namespace ChangeOfWeight.MinorMonomialLattice

variable {R : Type*} [CommRing R] {m k : ℕ}

def lastColumns (hk : k ≤ m) : Fin k → Fin m := fun a => ⟨m - k + a, by omega⟩

def lastColumnsMinor (hk : k ≤ m) (I : CardSubset m k) (g : Matrix (Fin m) (Fin m) R) : R :=
  (g.submatrix (sortedEnum I) (lastColumns hk)).det

theorem lastColumns_injective (hk : k ≤ m) : Function.Injective (lastColumns hk) := fun a b h => by
  have := congrArg Fin.val h
  simp only [lastColumns] at this
  exact Fin.ext (by omega)

theorem lastColumns_lt_iff (hk : k ≤ m) (a b : Fin k) : lastColumns hk a < lastColumns hk b ↔ a < b := by
  simp only [lastColumns, Fin.lt_def]; omega

theorem lastColumnsMinor_mul_cauchyBinet (hk : k ≤ m) (I : CardSubset m k) (γ g : Matrix (Fin m) (Fin m) R) :
    lastColumnsMinor hk I (γ * g) = ∑ J : CardSubset m k, sortedMinor₂ I J γ * lastColumnsMinor hk J g := by
  have e1 : lastColumnsMinor hk I (γ * g) = rowOrderedMinor (lastColumns hk) I (gᵀ * γᵀ) := by
    rw [lastColumnsMinor, rowOrderedMinor, ← transpose_mul, ← transpose_submatrix, det_transpose]
  rw [e1, rowOrderedMinor_mul]
  refine sum_congr rfl fun J _ => ?_
  rw [rowOrderedMinor, sortedMinor₂, sortedMinor₂, lastColumnsMinor, ← transpose_submatrix, det_transpose, ← transpose_submatrix,
    det_transpose, mul_comm]

theorem sum_eq_sum_lastColumns (hk : k ≤ m) {M : Type*} [AddCommMonoid M] (f : Fin m → M)
    (hf : ∀ x : Fin m, (x : ℕ) < m - k → f x = 0) :
    ∑ x, f x = ∑ a : Fin k, f (lastColumns hk a) := by
  classical
  rw [← sum_image (fun a _ b _ h => lastColumns_injective hk h)]
  symm
  refine sum_subset (subset_univ _) fun x _ hx => hf x ?_
  by_contra h
  exact hx (mem_image.2 ⟨⟨x - (m - k), by omega⟩, mem_univ _,
    Fin.ext (by simp only [lastColumns]; omega)⟩)

theorem submatrix_mul_lowerTriangular_lastColumns (hk : k ≤ m) {ι : Type*} (r : ι → Fin m)
    {g b : Matrix (Fin m) (Fin m) R} (hb : b.IsLowerTriangular) :
    (g * b).submatrix r (lastColumns hk) =
      g.submatrix r (lastColumns hk) * b.submatrix (lastColumns hk) (lastColumns hk) := by
  ext a c
  simp only [submatrix_apply, mul_apply]
  apply sum_eq_sum_lastColumns hk (fun x => g (r a) x * b x (lastColumns hk c))
  intro x hx
  have hlt : x < lastColumns hk c := by
    rw [Fin.lt_def]; simp only [lastColumns]; omega
  rw [hb (OrderDual.toDual_lt_toDual.2 hlt), mul_zero]

theorem lastColumnsMinor_mul_lowerTriangular (hk : k ≤ m) (I : CardSubset m k) (g : Matrix (Fin m) (Fin m) R)
    {b : Matrix (Fin m) (Fin m) R} (hb : b.IsLowerTriangular) :
    lastColumnsMinor hk I (g * b) = (∏ a : Fin k, b (lastColumns hk a) (lastColumns hk a)) * lastColumnsMinor hk I g := by
  have hl : (b.submatrix (lastColumns hk) (lastColumns hk)).IsLowerTriangular := fun a c h => by
    have h' : a < c := OrderDual.toDual_lt_toDual.1 h
    exact hb (OrderDual.toDual_lt_toDual.2 ((lastColumns_lt_iff hk a c).2 h'))
  rw [lastColumnsMinor, lastColumnsMinor, submatrix_mul_lowerTriangular_lastColumns hk _ hb, det_mul, det_of_isLowerTriangular _ hl, mul_comm]
  rfl

theorem prod_sortedEnum (I : CardSubset m k) (f : Fin m → R) : ∏ a : Fin k, f (sortedEnum I a) = ∏ i ∈ I.1, f i := by
  classical
  rw [← image_sortedEnum I, prod_image (fun a _ b _ h => sortedEnum_injective I h)]

theorem lastColumnsMinor_diagonal_mul_diagonal (hk : k ≤ m) (I : CardSubset m k) (g : Matrix (Fin m) (Fin m) R) (d₁ d₂ : Fin m → R) :
    lastColumnsMinor hk I (diagonal d₁ * g * diagonal d₂) =
      (∏ i ∈ I.1, d₁ i) * (∏ a : Fin k, d₂ (lastColumns hk a)) * lastColumnsMinor hk I g := by
  have e : (diagonal d₁ * g * diagonal d₂).submatrix (sortedEnum I) (lastColumns hk) =
      diagonal (fun a => d₁ (sortedEnum I a)) * g.submatrix (sortedEnum I) (lastColumns hk) *
        diagonal (fun a => d₂ (lastColumns hk a)) := by
    ext a c; simp [mul_diagonal, diagonal_mul]
  rw [lastColumnsMinor, e, det_mul, det_mul, det_diagonal, det_diagonal, prod_sortedEnum, lastColumnsMinor]
  ring

end ChangeOfWeight.MinorMonomialLattice
end
section

open Matrix Finset

namespace ChangeOfWeight.MinorMonomialLattice

variable {m : ℕ}

abbrev Mono (a : Fin m → ℕ) : Type := (k : Fin m) → Fin (a k) → CardSubset m ((k : ℕ) + 1)

section ring
variable {R : Type*} [CommRing R]

def minorMonomial (a : Fin m → ℕ) (c : Mono a) (g : Matrix (Fin m) (Fin m) R) : R :=
  ∏ k : Fin m, ∏ r : Fin (a k), lastColumnsMinor k.isLt (c k r) g

def minorMonomialLowerChar (a : Fin m → ℕ) (b : Matrix (Fin m) (Fin m) R) : R :=
  ∏ k : Fin m, (∏ x : Fin ((k : ℕ) + 1), b (lastColumns k.isLt x) (lastColumns k.isLt x)) ^ a k

theorem minorMonomial_mul_lowerTriangular (a : Fin m → ℕ) (c : Mono a) (g : Matrix (Fin m) (Fin m) R)
    {b : Matrix (Fin m) (Fin m) R} (hb : b.IsLowerTriangular) :
    minorMonomial a c (g * b) = minorMonomialLowerChar a b * minorMonomial a c g := by
  simp only [minorMonomial, minorMonomialLowerChar, lastColumnsMinor_mul_lowerTriangular _ _ g hb, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin]

theorem minorMonomial_mul_cauchyBinet (a : Fin m → ℕ) (c : Mono a) (γ g : Matrix (Fin m) (Fin m) R) :
    minorMonomial a c (γ * g) = ∑ c' : Mono a,
      (∏ k : Fin m, ∏ r : Fin (a k), sortedMinor₂ (c k r) (c' k r) γ) * minorMonomial a c' g := by
  simp only [minorMonomial, lastColumnsMinor_mul_cauchyBinet]
  simp_rw [Fintype.prod_sum]
  refine sum_congr rfl fun c' _ => ?_
  simp only [prod_mul_distrib]

def torC (a : Fin m → ℕ) (c : Mono a) (d₁ d₂ : Fin m → R) : R :=
  ∏ k : Fin m, ∏ r : Fin (a k),
    (∏ i ∈ (c k r).1, d₁ i) * ∏ x : Fin ((k : ℕ) + 1), d₂ (lastColumns k.isLt x)

theorem minorMonomial_diagonal_mul_diagonal (a : Fin m → ℕ) (c : Mono a) (g : Matrix (Fin m) (Fin m) R)
    (d₁ d₂ : Fin m → R) :
    minorMonomial a c (diagonal d₁ * g * diagonal d₂) = torC a c d₁ d₂ * minorMonomial a c g := by
  simp only [minorMonomial, torC, lastColumnsMinor_diagonal_mul_diagonal, prod_mul_distrib]

end ring

section field
variable {F : Type*} [Field F]

def detTwistedMonomial (a : Fin m → ℕ) (d : ℤ) (c : Mono a) (g : Matrix (Fin m) (Fin m) F) : F :=
  g.det ^ d * minorMonomial a c g

def lowerBorelChar (a : Fin m → ℕ) (d : ℤ) (b : Matrix (Fin m) (Fin m) F) : F :=
  minorMonomialLowerChar a b * (∏ i, b i i) ^ d

theorem detTwistedMonomial_mul_lowerTriangular (a : Fin m → ℕ) (d : ℤ) (c : Mono a) (g : Matrix (Fin m) (Fin m) F)
    {b : Matrix (Fin m) (Fin m) F} (hb : b.IsLowerTriangular) :
    detTwistedMonomial a d c (g * b) = lowerBorelChar a d b * detTwistedMonomial a d c g := by
  rw [detTwistedMonomial, detTwistedMonomial, lowerBorelChar, det_mul, det_of_isLowerTriangular _ hb, mul_zpow, minorMonomial_mul_lowerTriangular a c g hb]
  ring

theorem detTwistedMonomial_of_unitriangular (a : Fin m → ℕ) (d : ℤ) (c : Mono a) {n : Matrix (Fin m) (Fin m) F}
    (hn : ChangeOfWeight.IwahoriLUDecomposition.IsUni n) : detTwistedMonomial a d c n = minorMonomial a c n := by
  rw [detTwistedMonomial, ChangeOfWeight.LowerUpperIntegrality.det_uni hn, _root_.one_zpow, one_mul]

theorem detTwistedMonomial_mul_of_factorization (a : Fin m → ℕ) (d : ℤ) (c : Mono a) {γ n n' b : Matrix (Fin m) (Fin m) F}
    (hn' : ChangeOfWeight.IwahoriLUDecomposition.IsUni n') (hb : b.IsLowerTriangular) (he : γ * n = n' * b) :
    detTwistedMonomial a d c (γ * n) = lowerBorelChar a d b * minorMonomial a c n' := by
  rw [he, detTwistedMonomial_mul_lowerTriangular a d c n' hb, detTwistedMonomial_of_unitriangular a d c hn']

def monomialTorusCharacter (a : Fin m → ℕ) (c : Mono a) (t : Fin m → F) : F := torC a c (fun i => (t i)⁻¹) t

theorem minorMonomial_torus_conj (a : Fin m → ℕ) (c : Mono a) (g : Matrix (Fin m) (Fin m) F)
    (t : Fin m → F) :
    minorMonomial a c (diagonal (fun i => (t i)⁻¹) * g * diagonal t) = monomialTorusCharacter a c t * minorMonomial a c g :=
  minorMonomial_diagonal_mul_diagonal a c g _ t

theorem monomialTorusCharacter_mul (a : Fin m → ℕ) (c : Mono a) (s t : Fin m → F) :
    monomialTorusCharacter a c (s * t) = monomialTorusCharacter a c s * monomialTorusCharacter a c t := by
  simp only [monomialTorusCharacter, torC, Pi.mul_apply, mul_inv, prod_mul_distrib]
  ring

theorem monomialTorusCharacter_one (a : Fin m → ℕ) (c : Mono a) : monomialTorusCharacter a c (1 : Fin m → F) = 1 := by
  simp [monomialTorusCharacter, torC]

end field

end ChangeOfWeight.MinorMonomialLattice
end
section

open Matrix Finset

namespace ChangeOfWeight.MinorMonomialLattice

variable {m k : ℕ} {F : Type*} [Field F] (O : Type*) [CommRing O] [Algebra O F]

abbrev UpperUnitriangularMatrix (m : ℕ) (F : Type*) [Field F] : Type _ :=
  {n : Matrix (Fin m) (Fin m) F // ChangeOfWeight.IwahoriLUDecomposition.IsUni n}

def genV (a : Fin m → ℕ) (c : Mono a) : UpperUnitriangularMatrix m F → F := fun n => minorMonomial a c n.1

def MinorMonomialSpan (a : Fin m → ℕ) : Submodule O (UpperUnitriangularMatrix m F → F) :=
  Submodule.span O (Set.range (genV (F := F) a))

variable {O}

theorem sortedMinor_map_algebraMap (t u : CardSubset m k) (g : Matrix (Fin m) (Fin m) O) :
    sortedMinor₂ t u (g.map (algebraMap O F)) = algebraMap O F (sortedMinor₂ t u g) := by
  rw [sortedMinor₂, sortedMinor₂, RingHom.map_det]; rfl

theorem detTwistedMonomial_translate_cauchyBinet (a : Fin m → ℕ) (d : ℤ) (c : Mono a) (γ : Matrix (Fin m) (Fin m) O)
    (e : O) (he : algebraMap O F e = (γ.map (algebraMap O F)).det ^ d) :
    (fun n : UpperUnitriangularMatrix m F => detTwistedMonomial a d c (γ.map (algebraMap O F) * n.1)) =
      ∑ c' : Mono a, (e * ∏ k : Fin m, ∏ r : Fin (a k), sortedMinor₂ (c k r) (c' k r) γ) • genV a c' := by
  funext n
  rw [Finset.sum_apply, detTwistedMonomial, det_mul, ChangeOfWeight.LowerUpperIntegrality.det_uni n.2, mul_one, minorMonomial_mul_cauchyBinet, ← he,
    Finset.mul_sum]
  refine sum_congr rfl fun c' _ => ?_
  simp only [Pi.smul_apply, Algebra.smul_def, genV, map_mul, map_prod, sortedMinor_map_algebraMap]
  ring

theorem detTwistedMonomial_translate_mem_span (a : Fin m → ℕ) (d : ℤ) (c : Mono a) (γ : Matrix (Fin m) (Fin m) O)
    (e : O) (he : algebraMap O F e = (γ.map (algebraMap O F)).det ^ d) :
    (fun n : UpperUnitriangularMatrix m F => detTwistedMonomial a d c (γ.map (algebraMap O F) * n.1)) ∈ MinorMonomialSpan O a := by
  rw [detTwistedMonomial_translate_cauchyBinet a d c γ e he]
  exact Submodule.sum_mem _ fun c' _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨c', rfl⟩)

theorem minorMonomialSpan_exists_translate (a : Fin m → ℕ) (d : ℤ) (γ : Matrix (Fin m) (Fin m) O) (e : O)
    (he : algebraMap O F e = (γ.map (algebraMap O F)).det ^ d) :
    ∀ f ∈ MinorMonomialSpan O a, ∃ f' ∈ MinorMonomialSpan O a, ∀ (n n' : UpperUnitriangularMatrix m F) (b : Matrix (Fin m) (Fin m) F),
      b.IsLowerTriangular → γ.map (algebraMap O F) * n.1 = n'.1 * b →
        f' n = lowerBorelChar a d b * f n' := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨_, detTwistedMonomial_translate_mem_span a d c γ e he, fun n n' b hb h => detTwistedMonomial_mul_of_factorization a d c n'.2 hb h⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun _ _ _ _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨fx, hfx, hx⟩ := hx
    obtain ⟨fy, hfy, hy⟩ := hy
    refine ⟨fx + fy, Submodule.add_mem _ hfx hfy, fun n n' b hb h => ?_⟩
    simp only [Pi.add_apply, hx n n' b hb h, hy n n' b hb h]
    ring
  | smul r x _ hx =>
    obtain ⟨fx, hfx, hx⟩ := hx
    refine ⟨r • fx, Submodule.smul_mem _ r hfx, fun n n' b hb h => ?_⟩
    simp only [Pi.smul_apply, Algebra.smul_def, hx n n' b hb h]
    ring

theorem exists_det_zpow (γ : Matrix (Fin m) (Fin m) O) (hγ : IsUnit γ.det) (d : ℤ) :
    ∃ e : O, algebraMap O F e = (γ.map (algebraMap O F)).det ^ d := by
  have hm : (γ.map (algebraMap O F)).det = algebraMap O F γ.det := by
    rw [RingHom.map_det]; rfl
  rw [hm]
  obtain ⟨u, hu⟩ := hγ
  rcases d with n | n
  · exact ⟨γ.det ^ n, by simp [map_pow]⟩
  · refine ⟨((u⁻¹ : Oˣ) : O) ^ (n + 1), ?_⟩
    rw [zpow_negSucc, map_pow, ← hu, ← inv_pow]
    congr 1
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, Units.mul_inv, map_one]

theorem minorMonomialSpan_fg (a : Fin m → ℕ) : (MinorMonomialSpan (F := F) O a).FG :=
  Submodule.fg_span (Set.finite_range _)

theorem minorMonomialSpan_free [IsDomain O] [IsPrincipalIdealRing O] [Module.IsTorsionFree O F]
    (a : Fin m → ℕ) : Module.Free O (MinorMonomialSpan (F := F) O a) := by
  have : Module.Finite O (MinorMonomialSpan (F := F) O a) := Module.Finite.iff_fg.2 (minorMonomialSpan_fg a)
  exact Module.free_of_finite_type_torsion_free'

end ChangeOfWeight.MinorMonomialLattice
end
section

open Matrix Finset

namespace ChangeOfWeight.MinorMonomialLattice

variable {m : ℕ} {F : Type*} [Field F]

def wMult (lam : Fin m → ℤ) (k : Fin m) : ℕ :=
  if h : (k : ℕ) + 1 < m then (lam k - lam ⟨(k : ℕ) + 1, h⟩).toNat else 0

def wDet (lam : Fin m → ℤ) : ℤ := if h : 0 < m then lam ⟨m - 1, by omega⟩ else 0

theorem sum_wMult_eq_sub_wDet (lam : Fin m → ℤ) (hlam : Antitone lam) :
    ∀ t : ℕ, ∀ j : Fin m, (j : ℕ) + t + 1 = m →
      (∑ k : Fin m, if j ≤ k then (wMult lam k : ℤ) else 0) = lam j - wDet lam := by
  intro t
  induction t with
  | zero =>
    intro j hj
    have hd : wDet lam = lam j := by
      rw [wDet, dif_pos (by omega)]; congr 1; ext; simp; omega
    rw [hd, sub_self]
    refine sum_eq_zero fun k _ => ?_
    split_ifs with h
    · have : ¬ ((k : ℕ) + 1 < m) := by rw [Fin.le_def] at h; omega
      simp [wMult, this]
    · rfl
  | succ t ih =>
    intro j hj
    let j1 : Fin m := ⟨(j : ℕ) + 1, by omega⟩
    have hj1 := ih j1 (by simp only [j1]; omega)
    have hpt : ∀ k : Fin m, (if j ≤ k then (wMult lam k : ℤ) else 0) =
        (if k = j then (wMult lam k : ℤ) else 0) + (if j1 ≤ k then (wMult lam k : ℤ) else 0) := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp [j1, Fin.le_def]
      · have hne := Fin.val_ne_of_ne hkj
        have : (j ≤ k ↔ j1 ≤ k) := by simp only [Fin.le_def, j1]; omega
        simp only [hkj, if_false, zero_add, this]
    rw [sum_congr rfl fun k _ => hpt k, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), hj1]
    have hw : (wMult lam j : ℤ) = lam j - lam j1 := by
      rw [wMult, dif_pos (show (j : ℕ) + 1 < m by omega)]
      exact Int.toNat_of_nonneg (sub_nonneg.2 (hlam (show j ≤ j1 by simp [Fin.le_def, j1])))
    rw [hw]; ring

theorem sum_weightMultiplicity_telescope (lam : Fin m → ℤ) (hlam : Antitone lam) (j : Fin m) :
    (∑ k : Fin m, if j ≤ k then (wMult lam k : ℤ) else 0) = lam j - wDet lam :=
  sum_wMult_eq_sub_wDet lam hlam (m - 1 - j) j (by omega)

theorem prod_eq_prod_lastColumns {k : ℕ} (hk : k ≤ m) {M : Type*} [CommMonoid M] (f : Fin m → M)
    (hf : ∀ x : Fin m, (x : ℕ) < m - k → f x = 1) :
    ∏ x, f x = ∏ a : Fin k, f (lastColumns hk a) := by
  classical
  rw [← prod_image (fun a _ b _ h => lastColumns_injective hk h)]
  symm
  refine prod_subset (subset_univ _) fun x _ hx => hf x ?_
  by_contra h
  exact hx (mem_image.2 ⟨⟨x - (m - k), by omega⟩, mem_univ _,
    Fin.ext (by simp only [lastColumns]; omega)⟩)

theorem prod_zpow_sum {ι : Type*} (s : Finset ι) {x : F} (hx : x ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [prod_insert hj, sum_insert hj, ih, zpow_add₀ hx]

theorem lowerBorelChar_weight (lam : Fin m → ℤ) (hlam : Antitone lam) (b : Matrix (Fin m) (Fin m) F)
    (h0 : ∀ i, b i i ≠ 0) : lowerBorelChar (wMult lam) (wDet lam) b = ∏ i, b i i ^ lam i.rev := by
  have e1 : ∀ k : Fin m, ∏ x : Fin ((k : ℕ) + 1), b (lastColumns k.isLt x) (lastColumns k.isLt x) =
      ∏ i : Fin m, if i.rev ≤ k then b i i else 1 := fun k => by
    rw [prod_eq_prod_lastColumns k.isLt (fun i => if i.rev ≤ k then b i i else 1) (fun x hx => if_neg (by
      rw [Fin.le_def, Fin.val_rev]; omega))]
    refine prod_congr rfl fun x _ => (if_pos ?_).symm
    rw [Fin.le_def, Fin.val_rev]; simp only [lastColumns]; omega
  have e2 : ∀ (k i : Fin m), (if i.rev ≤ k then b i i else 1) ^ wMult lam k =
      b i i ^ (if i.rev ≤ k then (wMult lam k : ℤ) else 0) := fun k i => by
    split_ifs <;> simp
  rw [lowerBorelChar, minorMonomialLowerChar]
  simp_rw [e1, ← Finset.prod_pow, e2]
  rw [prod_comm, ← prod_zpow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_zpow_sum _ (h0 i), ← zpow_add₀ (h0 i), sum_weightMultiplicity_telescope lam hlam i.rev, sub_add_cancel]

end ChangeOfWeight.MinorMonomialLattice
end
section

open Matrix Finset

namespace ChangeOfWeight.MinorMonomialLattice

variable {m : ℕ} {F : Type*} [Field F] {O : Type*} [CommRing O] [Algebra O F]

theorem inv_lower {L : Matrix (Fin m) (Fin m) F} (hL : L.IsLowerTriangular)
    (h0 : ∀ i, L i i ≠ 0) : L⁻¹.IsLowerTriangular ∧ ∀ i, L⁻¹ i i ≠ 0 := by
  have hd : IsUnit L.det := by
    rw [det_of_isLowerTriangular _ hL]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => h0 i)
  let _i := invertibleOfIsUnitDet L hd
  have hl : L⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hL
  refine ⟨hl, fun i h => ?_⟩
  have e := congrFun (congrFun (mul_nonsing_inv L hd) i) i
  rw [ChangeOfWeight.LowerUpperIntegrality.diag_mul_low hL hl, h, mul_zero, one_apply_eq] at e
  exact zero_ne_one e

theorem eq_inv_up_inv_mul_inv_low_inv {g : Matrix (Fin m) (Fin m) F} (hg : IsUnit g.det)
    (hD : ChangeOfWeight.IwahoriLUDecomposition.LeadingMinorsNeZero g⁻¹) :
    ChangeOfWeight.IwahoriLUDecomposition.IsUni (ChangeOfWeight.IwahoriLUDecomposition.up g⁻¹)⁻¹ ∧ ((ChangeOfWeight.IwahoriLUDecomposition.low g⁻¹)⁻¹).IsLowerTriangular ∧
      (∀ i, (ChangeOfWeight.IwahoriLUDecomposition.low g⁻¹)⁻¹ i i ≠ 0) ∧ g = (ChangeOfWeight.IwahoriLUDecomposition.up g⁻¹)⁻¹ * (ChangeOfWeight.IwahoriLUDecomposition.low g⁻¹)⁻¹ := by
  obtain ⟨hl, h0⟩ := inv_lower (ChangeOfWeight.IwahoriLUDecomposition.low_lower hD) (ChangeOfWeight.IwahoriLUDecomposition.low_diag_ne hD)
  refine ⟨ChangeOfWeight.LowerUpperIntegrality.uni_inv (ChangeOfWeight.IwahoriLUDecomposition.up_uni hD), hl, h0, ?_⟩
  rw [← Matrix.mul_inv_rev, ChangeOfWeight.IwahoriLUDecomposition.low_mul_up hD, nonsing_inv_nonsing_inv g hg]

theorem act_weight (lam : Fin m → ℤ) (hlam : Antitone lam) (γ : Matrix (Fin m) (Fin m) O)
    (hγ : IsUnit γ.det) :
    ∀ f ∈ MinorMonomialSpan O (wMult lam), ∃ f' ∈ MinorMonomialSpan O (wMult lam), ∀ (n n' : UpperUnitriangularMatrix m F)
      (b : Matrix (Fin m) (Fin m) F), b.IsLowerTriangular → (∀ i, b i i ≠ 0) →
        γ.map (algebraMap O F) * n.1 = n'.1 * b → f' n = (∏ i, b i i ^ lam i.rev) * f n' := by
  obtain ⟨e, he⟩ := exists_det_zpow (F := F) γ hγ (wDet lam)
  intro f hf
  obtain ⟨f', hf', h⟩ := minorMonomialSpan_exists_translate (wMult lam) (wDet lam) γ e he f hf
  exact ⟨f', hf', fun n n' b hb h0 hh => by rw [h n n' b hb hh, lowerBorelChar_weight lam hlam b h0]⟩

theorem action_lu_of_leading_minors_ne_zero (lam : Fin m → ℤ) (hlam : Antitone lam) (γ : Matrix (Fin m) (Fin m) O)
    (hγ : IsUnit γ.det) :
    ∀ f ∈ MinorMonomialSpan O (wMult lam), ∃ f' ∈ MinorMonomialSpan O (wMult lam), ∀ (n : UpperUnitriangularMatrix m F)
      (hD : ChangeOfWeight.IwahoriLUDecomposition.LeadingMinorsNeZero (γ.map (algebraMap O F) * n.1)⁻¹),
        f' n = (∏ i, (ChangeOfWeight.IwahoriLUDecomposition.low (γ.map (algebraMap O F) * n.1)⁻¹)⁻¹ i i ^ lam i.rev) *
          f ⟨(ChangeOfWeight.IwahoriLUDecomposition.up (γ.map (algebraMap O F) * n.1)⁻¹)⁻¹, ChangeOfWeight.LowerUpperIntegrality.uni_inv (ChangeOfWeight.IwahoriLUDecomposition.up_uni hD)⟩ := by
  intro f hf
  obtain ⟨f', hf', h⟩ := act_weight lam hlam γ hγ f hf
  refine ⟨f', hf', fun n hD => ?_⟩
  have hm : (γ.map (algebraMap O F)).det = algebraMap O F γ.det := by
    rw [RingHom.map_det]; rfl
  have hg : IsUnit (γ.map (algebraMap O F) * n.1).det := by
    rw [det_mul, ChangeOfWeight.LowerUpperIntegrality.det_uni n.2, mul_one, hm]; exact hγ.map _
  obtain ⟨hu, hl, h0, he⟩ := eq_inv_up_inv_mul_inv_low_inv hg hD
  exact h n ⟨_, hu⟩ _ hl h0 he

end ChangeOfWeight.MinorMonomialLattice
end
section

noncomputable section
open Matrix ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition

namespace ChangeOfWeight.LoCm

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

def algebraicWeightChar (lam : L.Emb → Fin L.m → ℤ) (S : Finset L.Emb) : (S × Fin L.m → Oˣ) →* Oˣ where
  toFun u := ∏ q, u q ^ lam q.1 q.2.rev
  map_one' := by simp
  map_mul' u v := by simp [mul_zpow, Finset.prod_mul_distrib]

def algebraicWeightCharTop (lam : L.Emb → Fin L.m → ℤ) (S : Finset L.Emb) :
    (⊤ : Subgroup (S × Fin L.m → Oˣ)) →* Oˣ :=
  (algebraicWeightChar lam S).comp (⊤ : Subgroup (S × Fin L.m → Oˣ)).subtype

def pointMatrixIntegral {s : ℕ} {S : Finset L.Emb} (p : Pt L s S) (e : S) : Matrix (Fin L.m) (Fin L.m) O :=
  (L.τ e).mapMatrix p.1.rep * ScaledUnipotentMatrix (L.τ e L.ϖp) s (p.2 e)

theorem pointMatrix_eq_omap_pointMatrixIntegral {s : ℕ} {S : Finset L.Emb} (p : Pt L s S) (e : S) : PointMatrix p e = omap O L.m (pointMatrixIntegral p e) := rfl

theorem pointMatrixIntegral_uni {s : ℕ} {S : Finset L.Emb} (p : Pt L s S) (e : S) : ChangeOfWeight.IwahoriLUDecomposition.IsUni (pointMatrixIntegral p e) :=
  uni_mul (uni_map' _ p.1.rep_uni) (isUni_umat _ _ _)

theorem minorMonomial_mapMatrix₂ {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {m : ℕ} (a : Fin m → ℕ)
    (c : Mono a) (M : Matrix (Fin m) (Fin m) R) : minorMonomial a c (f.mapMatrix M) = f (minorMonomial a c M) := by
  simp only [minorMonomial, lastColumnsMinor, map_prod, RingHom.map_det]
  rfl

def clFn (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) (S : Finset L.Emb) (c : ∀ e : S, Mono (wMult (lam e))) :
    PointFunctionSpace L s S O :=
  fun p => ∏ e : S, minorMonomial (wMult (lam e)) (c e) (pointMatrixIntegral p e)

def classicalSpace (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) (S : Finset L.Emb) : Submodule O (PointFunctionSpace L s S O) :=
  Submodule.span O (Set.range (clFn lam s S))

theorem classicalSpace_fg (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) (S : Finset L.Emb) : (classicalSpace lam s S).FG :=
  Submodule.fg_span (Set.finite_range _)

end ChangeOfWeight.LoCm
end
end
section

noncomputable section
open Matrix Finset ChangeOfWeight.MinorMonomialLattice

namespace ChangeOfWeight.LoCm

theorem strictMono_fin_add_le {m k : ℕ} {f : Fin k → Fin m} (hf : StrictMono f) :
    ∀ d : ℕ, ∀ x : Fin k, ∀ h : (x : ℕ) + d < k, (f x : ℕ) + d ≤ f ⟨x + d, h⟩ := by
  intro d
  induction d with
  | zero => intro x h; simp
  | succ d ih =>
    intro x h
    have h1 := ih x (by omega)
    have h2 : f ⟨x + d, by omega⟩ < f ⟨x + (d + 1), h⟩ := hf (by rw [Fin.lt_def]; simp only; omega)
    rw [Fin.lt_def] at h2
    omega

theorem strictMono_fin_le_sub_add {m k : ℕ} {f : Fin k → Fin m} (hf : StrictMono f) (x : Fin k) :
    (f x : ℕ) ≤ m - k + x := by
  have h1 := strictMono_fin_add_le hf (k - 1 - x) x (by omega)
  have h2 := (f ⟨x + (k - 1 - x), by omega⟩).isLt
  omega

theorem enum_le {m k : ℕ} (hk : k ≤ m) (I : CardSubset m k) (x : Fin k) : sortedEnum I x ≤ lastColumns hk x := by
  rw [Fin.le_def]
  exact strictMono_fin_le_sub_add (I.1.orderEmbOfFin I.2).strictMono x

variable {R : Type*} [CommRing R] {m : ℕ}

theorem sub_diag_left {k : ℕ} (d : Fin m → R) (n : Matrix (Fin m) (Fin m) R) (r c : Fin k → Fin m) :
    (diagonal d * n).submatrix r c = diagonal (d ∘ r) * n.submatrix r c := by
  ext x y; simp [diagonal_mul]

theorem dltI_diagonal_mul {k : ℕ} (hk : k ≤ m) (I : CardSubset m k) (d : Fin m → R) (n : Matrix (Fin m) (Fin m) R) :
    lastColumnsMinor hk I (diagonal d * n) = (∏ x, d (sortedEnum I x)) * lastColumnsMinor hk I n := by
  rw [lastColumnsMinor, sub_diag_left, det_mul, det_diagonal]; rfl

theorem dltI_of_diagonal_conj {k : ℕ} (hk : k ≤ m) (I : CardSubset m k) {d : Fin m → R} {n n' : Matrix (Fin m) (Fin m) R}
    (h : diagonal d * n = n' * diagonal d) :
    (∏ x, d (lastColumns hk x)) * lastColumnsMinor hk I n' = (∏ x, d (sortedEnum I x)) * lastColumnsMinor hk I n := by
  have hl : (diagonal d).IsLowerTriangular := blockTriangular_diagonal d
  have e1 := lastColumnsMinor_mul_lowerTriangular hk I n' hl
  rw [← dltI_diagonal_mul, h, e1]
  simp [diagonal_apply_eq]

theorem exists_dltI_eq_mul_of_diagonal_conj [IsDomain R] {k : ℕ} (hk : k ≤ m) (I : CardSubset m k) {d : Fin m → R}
    (hd : ∀ i j, i ≤ j → d j ∣ d i) (h0 : ∀ i, d i ≠ 0) : ∃ q : R, ∀ n n' : Matrix (Fin m) (Fin m) R,
      diagonal d * n = n' * diagonal d → lastColumnsMinor hk I n' = q * lastColumnsMinor hk I n := by
  have hq : ∀ x : Fin k, ∃ q : R, d (sortedEnum I x) = d (lastColumns hk x) * q :=
    fun x => hd _ _ (enum_le hk I x)
  choose q hq using hq
  refine ⟨∏ x, q x, fun n n' h => ?_⟩
  have e := dltI_of_diagonal_conj hk I h
  simp only [hq, prod_mul_distrib] at e
  have hne : (∏ x, d (lastColumns hk x)) ≠ 0 := prod_ne_zero_iff.2 fun x _ => h0 _
  apply mul_left_cancel₀ hne
  rw [e]; ring

theorem exists_minorMonomial_eq_mul_of_diagonal_conj [IsDomain R] (a : Fin m → ℕ) (c : Mono a) {d : Fin m → R}
    (hd : ∀ i j, i ≤ j → d j ∣ d i) (h0 : ∀ i, d i ≠ 0) : ∃ q : R, ∀ n n' : Matrix (Fin m) (Fin m) R,
      diagonal d * n = n' * diagonal d → minorMonomial a c n' = q * minorMonomial a c n := by
  have hq := fun (k : Fin m) (r : Fin (a k)) => exists_dltI_eq_mul_of_diagonal_conj k.isLt (c k r) hd h0
  choose q hq using hq
  exact ⟨∏ k, ∏ r, q k r, fun n n' h => by simp only [minorMonomial, hq _ _ n n' h, prod_mul_distrib]⟩

end ChangeOfWeight.LoCm
end
end
section

noncomputable section
open Matrix ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition

namespace ChangeOfWeight.LoCm

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

theorem unit_zpow_coe (u : Oˣ) (n : ℤ) : (((u ^ n : Oˣ) : O) : F) = (((u : O) : F)) ^ n := by
  change ((Units.map O.subtype.toMonoidHom (u ^ n) : Fˣ) : F) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl

theorem coe_algebraicWeightChar (lam : L.Emb → Fin L.m → ℤ) (S : Finset L.Emb) (u : S × Fin L.m → Oˣ) :
    (((algebraicWeightChar lam S u : Oˣ) : O) : F) = ∏ q, (((u q : Oˣ) : O) : F) ^ lam q.1 q.2.rev := by
  change ((Units.map O.subtype.toMonoidHom (∏ q, u q ^ lam q.1 q.2.rev) : Fˣ) : F) = _
  rw [map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl

theorem wtFac_top (lam : L.Emb → Fin L.m → ℤ) {s : ℕ} {S : Finset L.Emb} (γ : L.IntegralMatrix₂) (p : Pt L s S) :
    wtFac ⊤ (algebraicWeightCharTop lam S) γ p = algebraicWeightChar lam S (lowerDiagonalUnits γ p) := by
  rw [wtFac, dif_pos (Subgroup.mem_top _)]; rfl

def algebraicWeightAction (lam : L.Emb → Fin L.m → ℤ) (s : ℕ) (S : Finset L.Emb) (γ : L.IntegralMatrix₂) :
    PointFunctionSpace L s S O →ₗ[O] PointFunctionSpace L s S O where
  toFun := actF ⊤ (algebraicWeightCharTop lam S) γ
  map_add' f g := funext fun p => by simp only [actF, Pi.add_apply, mul_add]
  map_smul' c f := funext fun p => by
    simp only [actF, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem embeddedMatrix_diagonal (d : Fin L.m → L.Op) (e : L.Emb) :
    embeddedMatrix (diagonal d) e = omap O L.m (diagonal fun i => L.τ e (d i)) := by
  rw [embeddedMatrix, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]

section
variable (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
include hJ hϖ hτ hτu

theorem tor_mem (lam : L.Emb → Fin L.m → ℤ) {s : ℕ} {S : Finset L.Emb} {d : Fin L.m → L.Op} {k : ℕ}
    (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i) (hk : ∀ i, d i ∣ L.ϖp ^ k)
    (c : ∀ e : S, Mono (wMult (lam e))) :
    algebraicWeightAction lam s S (diagonal d) (clFn lam s S c) ∈ classicalSpace lam s S := by
  have hmem : diagonal d ∈ L.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inr ⟨d, k, hd, hk, rfl⟩)
  have key : ∀ (p : Pt L s S) (e : S), (diagonal fun i => L.τ e (d i)) * pointMatrixIntegral p e =
      pointMatrixIntegral (ptAct (diagonal d) p) e * diagonal fun i => L.τ e (d i) := by
    intro p e
    have h1 := ((monoid_action_lower_cocycle hJ hϖ hτ hτu (S := S)).2.2 (diagonal d) hmem p e).1
    rw [(ptAct_tor hJ hϖ hτ hτu hd hk p e).2.1, embeddedMatrix_diagonal, pointMatrix_eq_omap_pointMatrixIntegral, pointMatrix_eq_omap_pointMatrixIntegral, ← map_mul, ← map_mul] at h1
    exact mapIntegers_inj h1
  have hq : ∀ e : S, ∃ q : O, ∀ n n' : Matrix (Fin L.m) (Fin L.m) O,
      (diagonal fun i => L.τ e (d i)) * n = n' * (diagonal fun i => L.τ e (d i)) →
        minorMonomial (wMult (lam e)) (c e) n' = q * minorMonomial (wMult (lam e)) (c e) n := by
    intro e
    refine exists_minorMonomial_eq_mul_of_diagonal_conj _ _ (fun i j h => map_dvd _ (hd i j h)) fun i h0 => hτ e ?_
    obtain ⟨y, hy⟩ := map_dvd (L.τ e) (hk i)
    rw [h0, zero_mul, map_pow] at hy
    exact pow_eq_zero_iff'.1 hy |>.1
  choose q hq using hq
  have hW : ∀ p : Pt L s S, lowerDiagonalUnits (diagonal d) p =
      fun r => upart (L.τ r.1 L.ϖp) ((L.τ r.1 (d r.2) : O) : F) := by
    intro p; funext r
    simp only [lowerDiagonalUnits]
    rw [(ptAct_tor hJ hϖ hτ hτu hd hk p r.1).2.1, embeddedMatrix_diagonal]
    simp [omap, RingHom.mapMatrix_apply]
  have he : algebraicWeightAction lam s S (diagonal d) (clFn lam s S c) =
      ((algebraicWeightChar lam S (fun r => upart (L.τ r.1 L.ϖp) ((L.τ r.1 (d r.2) : O) : F)) : O) * ∏ e, q e) •
        clFn lam s S c := by
    funext p
    simp only [algebraicWeightAction, LinearMap.coe_mk, AddHom.coe_mk, actF, wtFac_top, hW, clFn, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.prod_congr rfl (fun e _ => hq e _ _ (key p e)), Finset.prod_mul_distrib]
    ring
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

end
end ChangeOfWeight.LoCm
end
end
section

noncomputable section
open Matrix ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition

namespace ChangeOfWeight.LoCm

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

theorem det_omap (M : Matrix (Fin L.m) (Fin L.m) O) : (omap O L.m M).det = ((M.det : O) : F) :=
  (RingHom.map_det O.subtype M).symm

theorem cmin_mapMatrix {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {m k : ℕ} (t u : CardSubset m k)
    (M : Matrix (Fin m) (Fin m) R) : sortedMinor₂ t u (f.mapMatrix M) = f (sortedMinor₂ t u M) := by
  simp only [sortedMinor₂, RingHom.map_det]; rfl

section
variable (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
include hJ hϖ hτ hτu

theorem det_lowB {s : ℕ} {S : Finset L.Emb} {γ : L.IntegralMatrix₂} (hmem : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (e : S) :
    (lowB γ p e).det = ((L.τ e γ.det : O) : F) := by
  have h1 := congrArg Matrix.det ((monoid_action_lower_cocycle hJ hϖ hτ hτu (S := S)).2.2 γ hmem p e).1
  rw [det_mul, det_mul, pointMatrix_eq_omap_pointMatrixIntegral, pointMatrix_eq_omap_pointMatrixIntegral, det_omap, det_omap, det_uni (pointMatrixIntegral_uni p e),
    det_uni (pointMatrixIntegral_uni _ e), embeddedMatrix, det_omap, ← RingHom.map_det] at h1
  simpa using h1.symm

theorem lowB_diag_unit_of_mem_iwahori {s : ℕ} {S : Finset L.Emb} {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (p : Pt L s S) (e : S)
    (i : Fin L.m) : ∃ u : Oˣ, lowB γ p e i i = ((u : O) : F) := by
  have hmem : γ ∈ L.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inl hγ)
  have hb := ((monoid_action_lower_cocycle hJ hϖ hτ hτu (S := S)).2.2 γ hmem p e).2
  have hdet := det_lowB hJ hϖ hτ hτu hmem p e
  rw [det_of_isLowerTriangular _ hb.1] at hdet
  choose u k hu hk using fun j => lowB_diag_dvd_pow hJ hϖ hτ hτu hmem p e j
  have hO : ∏ j, u j = L.τ e γ.det := by
    apply Subtype.val_injective
    rw [← hdet, Finset.prod_congr rfl fun j _ => hk j]
    push_cast; rfl
  have hui : IsUnit (u i) :=
    isUnit_of_dvd_unit (hO ▸ Finset.dvd_prod_of_mem u (Finset.mem_univ i)) (hγ.1.map _)
  exact ⟨hui.unit, by rw [hk i]; rfl⟩

end
end ChangeOfWeight.LoCm
end
end
section

noncomputable section
open Matrix ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition

namespace ChangeOfWeight.LoCm

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

theorem units_prod_coe {ι : Type} [Fintype ι] (w : ι → Oˣ) (n : ι → ℤ) :
    (((∏ i, w i ^ n i : Oˣ) : O) : F) = ∏ i, (((w i : O)) : F) ^ n i := by
  change ((Units.map O.subtype.toMonoidHom (∏ i, w i ^ n i) : Fˣ) : F) = _
  rw [map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl

theorem coe_mul' (x y : O) : ((x * y : O) : F) = (x : F) * (y : F) := rfl

theorem coe_sum' {ι : Type} (s : Finset ι) (f : ι → O) : ((∑ i ∈ s, f i : O) : F) = ∑ i ∈ s, (f i : F) :=
  map_sum O.subtype f s

theorem coe_prod' {ι : Type} (s : Finset ι) (f : ι → O) : ((∏ i ∈ s, f i : O) : F) = ∏ i ∈ s, (f i : F) :=
  map_prod O.subtype f s

theorem coe_minorMonomial {m : ℕ} (a : Fin m → ℕ) (c : Mono a) (M : Matrix (Fin m) (Fin m) O) :
    ((minorMonomial a c M : O) : F) = minorMonomial a c (omap O m M) := (minorMonomial_mapMatrix₂ O.subtype a c M).symm

theorem coe_cmin_eq_cmin_omap {m k : ℕ} (t u : CardSubset m k) (M : Matrix (Fin m) (Fin m) O) :
    ((sortedMinor₂ t u M : O) : F) = sortedMinor₂ t u (omap O m M) := (cmin_mapMatrix O.subtype t u M).symm

section
variable (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
include hJ hϖ hτ hτu

theorem weight_mul_minorMonomial_ptAct_eq_sum (lam : L.Emb → Fin L.m → ℤ) {s : ℕ} {S : Finset L.Emb} {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂)
    (e : S) (hlam : Antitone (lam e)) (v : Oˣ) (hv : (v : O) = L.τ e γ.det) (p : Pt L s S)
    (c : Mono (wMult (lam e))) :
    ((∏ i, (lowerDiagonalUnits γ p (e, i)) ^ lam e i.rev : Oˣ) : O) * minorMonomial (wMult (lam e)) c (pointMatrixIntegral (ptAct γ p) e) =
      ((v ^ wDet (lam e) : Oˣ) : O) * ∑ c' : Mono (wMult (lam e)),
        (∏ k, ∏ r, sortedMinor₂ (c k r) (c' k r) ((L.τ e).mapMatrix γ)) *
          minorMonomial (wMult (lam e)) c' (pointMatrixIntegral p e) := by
  have hmem : γ ∈ L.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inl hγ)
  obtain ⟨h1, hb⟩ := (monoid_action_lower_cocycle hJ hϖ hτ hτu (S := S)).2.2 γ hmem p e
  obtain ⟨b, hbdef⟩ : ∃ b, b = lowB γ p e := ⟨_, rfl⟩
  rw [← hbdef] at h1 hb
  have hϖF : ((L.τ e L.ϖp : O) : F) ≠ 0 := fun h0 => hτ e (Subtype.ext h0)
  have hw : ∀ i, (((lowerDiagonalUnits γ p (e, i) : Oˣ) : O) : F) = b i i := by
    intro i
    obtain ⟨u, hu⟩ := lowB_diag_unit_of_mem_iwahori hJ hϖ hτ hτu hγ p e i
    have := upart_eq hϖF (hτu e) u 0
    rw [pow_zero, mul_one] at this
    simp only [lowerDiagonalUnits]
    rw [hbdef, hu, this]
  have h0 : ∀ i, b i i ≠ 0 := fun i => nonZeroDivisors.ne_zero (hb.2 i)
  have A1 : (((∏ i, (lowerDiagonalUnits γ p (e, i)) ^ lam e i.rev : Oˣ) : O) : F) = ∏ i, b i i ^ lam e i.rev := by
    rw [units_prod_coe]; simp only [hw]
  have A5 : (((v ^ wDet (lam e) : Oˣ) : O) : F) = (∏ i, b i i) ^ wDet (lam e) := by
    rw [unit_zpow_coe, hv, ← det_lowB hJ hϖ hτ hτu hmem p e, ← hbdef, det_of_isLowerTriangular _ hb.1]
  have key : (∏ i, b i i ^ lam e i.rev) * minorMonomial (wMult (lam e)) c (PointMatrix (ptAct γ p) e) =
      (∏ i, b i i) ^ wDet (lam e) * minorMonomial (wMult (lam e)) c (embeddedMatrix γ e * PointMatrix p e) := by
    rw [← lowerBorelChar_weight (lam e) hlam b h0, h1, minorMonomial_mul_lowerTriangular _ _ _ hb.1, lowerBorelChar]; ring
  apply Subtype.val_injective
  rw [coe_mul', coe_mul', coe_sum', A1, A5, coe_minorMonomial, ← pointMatrix_eq_omap_pointMatrixIntegral, key, minorMonomial_mul_cauchyBinet]
  congr 1
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [coe_mul', coe_minorMonomial, ← pointMatrix_eq_omap_pointMatrixIntegral, coe_prod']
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [coe_prod']
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [coe_cmin_eq_cmin_omap]; rfl

end
end ChangeOfWeight.LoCm
end
end
section

noncomputable section
open Matrix ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.IwahoriLUDecomposition

namespace ChangeOfWeight.LoCm

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O}

theorem top_lowerDiagonalUnitsMem (s : ℕ) (S : Finset L.Emb) : LowerDiagonalUnitsMem L s S (⊤ : Subgroup (S × Fin L.m → Oˣ)) :=
  fun _ _ _ => Subgroup.mem_top _

section
variable (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
include hJ hϖ hτ hτu

theorem algebraicWeightAction_clFn_mem_of_iwahori (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) {s : ℕ} {S : Finset L.Emb}
    {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (c : ∀ e : S, Mono (wMult (lam e))) :
    algebraicWeightAction lam s S γ (clFn lam s S c) ∈ classicalSpace lam s S := by
  have hv : ∀ e : S, IsUnit (L.τ e γ.det) := fun e => hγ.1.map _
  have he : algebraicWeightAction lam s S γ (clFn lam s S c) = ∑ C : (∀ e : S, Mono (wMult (lam e))),
      ((∏ e, (((hv e).unit ^ wDet (lam e) : Oˣ) : O)) *
        ∏ e, ∏ k, ∏ r, sortedMinor₂ (c e k r) (C e k r) ((L.τ e).mapMatrix γ)) • clFn lam s S C := by
    funext p
    rw [Finset.sum_apply]
    simp only [algebraicWeightAction, LinearMap.coe_mk, AddHom.coe_mk, actF, wtFac_top, clFn, Pi.smul_apply, smul_eq_mul]
    have hk : ((algebraicWeightChar lam S (lowerDiagonalUnits γ p) : Oˣ) : O) =
        ∏ e : S, ((∏ i, (lowerDiagonalUnits γ p (e, i)) ^ lam e i.rev : Oˣ) : O) := by
      show ((∏ q, lowerDiagonalUnits γ p q ^ lam q.1 q.2.rev : Oˣ) : O) = _
      rw [Fintype.prod_prod_type, Units.coe_prod]
    rw [hk, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun e _ => weight_mul_minorMonomial_ptAct_eq_sum hJ hϖ hτ hτu lam hγ e (hlam e) (hv e).unit
        (hv e).unit_spec p (c e),
      Finset.prod_mul_distrib, Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  rw [he]
  exact Submodule.sum_mem _ fun C _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)

theorem algebraicWeightAction_mem_classicalSpace (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) {s : ℕ} {S : Finset L.Emb}
    (hU : LowUp L s S) : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ f ∈ classicalSpace lam s S, algebraicWeightAction lam s S γ f ∈ classicalSpace lam s S := by
  have hA := actF_one_and_actF_mul hJ hϖ hτ hτu (A := O) ⊤ (algebraicWeightCharTop lam S) hU (top_lowerDiagonalUnitsMem s S)
  intro γ hγ
  induction hγ using Submonoid.closure_induction with
  | mem x hx =>
    have hgen : ∀ c, algebraicWeightAction lam s S x (clFn lam s S c) ∈ classicalSpace lam s S := by
      intro c
      rcases hx with hx | ⟨d, k, hd, hk, rfl⟩
      · exact algebraicWeightAction_clFn_mem_of_iwahori hJ hϖ hτ hτu lam hlam hx c
      · exact tor_mem hJ hϖ hτ hτu lam hd hk c
    have hle : classicalSpace lam s S ≤ (classicalSpace lam s S).comap (algebraicWeightAction lam s S x) :=
      Submodule.span_le.2 (by rintro _ ⟨c, rfl⟩; exact hgen c)
    exact fun f hf => hle hf
  | one =>
    intro f hf
    change actF ⊤ (algebraicWeightCharTop lam S) 1 f ∈ _
    rw [hA.1 f]; exact hf
  | mul x y hx hy ihx ihy =>
    intro f hf
    change actF ⊤ (algebraicWeightCharTop lam S) (x * y) f ∈ _
    rw [← hA.2 x hx y hy f]
    exact ihy _ (ihx f hf)

def clAct (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (s : ℕ) (S : Finset L.Emb)
    (hU : LowUp L s S) (γ : L.IwahoriTorusMonoid) : classicalSpace lam s S →ₗ[O] classicalSpace lam s S :=
  (algebraicWeightAction lam s S γ).restrict (algebraicWeightAction_mem_classicalSpace hJ hϖ hτ hτu lam hlam hU γ γ.2)

theorem clAct_one (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (s : ℕ) (S : Finset L.Emb)
    (hU : LowUp L s S) (f : classicalSpace lam s S) : clAct hJ hϖ hτ hτu lam hlam s S hU 1 f = f := by
  have hA := actF_one_and_actF_mul hJ hϖ hτ hτu (A := O) ⊤ (algebraicWeightCharTop lam S) hU (top_lowerDiagonalUnitsMem s S)
  exact Subtype.ext (hA.1 f.1)

theorem clAct_mul (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (s : ℕ) (S : Finset L.Emb)
    (hU : LowUp L s S) (γ γ' : L.IwahoriTorusMonoid) (f : classicalSpace lam s S) :
    clAct hJ hϖ hτ hτu lam hlam s S hU (γ * γ') f =
      clAct hJ hϖ hτ hτu lam hlam s S hU γ' (clAct hJ hϖ hτ hτu lam hlam s S hU γ f) := by
  have hA := actF_one_and_actF_mul hJ hϖ hτ hτu (A := O) ⊤ (algebraicWeightCharTop lam S) hU (top_lowerDiagonalUnitsMem s S)
  exact Subtype.ext (hA.2 γ γ.2 γ' γ'.2 f.1).symm

end
end ChangeOfWeight.LoCm
end
end
