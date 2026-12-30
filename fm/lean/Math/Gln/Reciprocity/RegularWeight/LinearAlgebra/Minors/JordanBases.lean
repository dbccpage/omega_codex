import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.TangentInjectivity
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.Discriminants
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Defs
section

open Module

noncomputable section
namespace FramedDeformation.JordanBasisExistence
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem exists_jordan_basis_of_nilpotent (x : Module.End K V) (hx : IsNilpotent x) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → V) (l : ι → ℕ) (b : Basis (Σ i, Fin (l i)) K V),
      (∀ i, (x ^ l i) (w i) = 0) ∧ ∀ p, b p = (x ^ (p.2 : ℕ)) (w p.1) := by
  obtain ⟨ι, hι, w, l, h0, hs, hc⟩ := CMBaseChange.ck.exists_jordan_chains x hx
  have hli := CMBaseChange.ck.chain_indep x w l ⊤ hs (by rw [finrank_top]; exact hc)
  have hr : Set.range (fun p : (Σ i, Fin (l i)) => (x ^ (p.2 : ℕ)) (w p.1)) = CMBaseChange.ck.chain x w l := by
    ext u
    constructor
    · rintro ⟨⟨i, k⟩, rfl⟩
      exact ⟨i, k, k.2, rfl⟩
    · rintro ⟨i, k, hk, rfl⟩
      exact ⟨⟨i, ⟨k, hk⟩⟩, rfl⟩
  refine ⟨ι, hι, w, l, Basis.mk hli (by rw [hr, hs]), h0, fun p => ?_⟩
  rw [Basis.mk_apply]

omit [FiniteDimensional K V] in
theorem pow_cases (x : Module.End K V) {ι : Type} {w : ι → V} {l : ι → ℕ}
    (b : Basis (Σ i, Fin (l i)) K V) (hw : ∀ i, (x ^ l i) (w i) = 0)
    (hb : ∀ p, b p = (x ^ (p.2 : ℕ)) (w p.1)) (i : ι) (t : ℕ) :
    (x ^ t) (w i) = 0 ∨ ∃ h : t < l i, (x ^ t) (w i) = b ⟨i, ⟨t, h⟩⟩ := by
  by_cases h : t < l i
  · exact Or.inr ⟨h, (hb ⟨i, ⟨t, h⟩⟩).symm⟩
  · left
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [add_comm, pow_add, Module.End.mul_apply, hw, map_zero]

end FramedDeformation.JordanBasisExistence
end
end
section

open Module

noncomputable section
namespace FramedDeformation.NilpotentJordanForm

theorem exists_integral_jordan_form_of_nilpotent {n : ℕ} {F : Type} [Field F] [CharZero F] (N : Matrix (Fin n) (Fin n) F) (hN : N ^ n = 0) :
    ∃ (N₀ : Matrix (Fin n) (Fin n) ℤ) (g : Matrix (Fin n) (Fin n) F), N₀ ^ n = 0 ∧ g.det ≠ 0 ∧
      N * g = g * N₀.map (Int.cast : ℤ → F) := by
  classical
  set x : Module.End F (Fin n → F) := Matrix.toLin' N with hxdef
  have hx : IsNilpotent x := ⟨n, by rw [hxdef, ← Matrix.toLin'_pow, hN, map_zero]⟩
  obtain ⟨ι, _, w, l, b, hw, hb⟩ := JordanBasisExistence.exists_jordan_basis_of_nilpotent x hx
  set std := Pi.basisFun F (Fin n)
  set e := b.indexEquiv std
  set c := b.reindex e with hcdef
  have hc : ∀ j, c j = b (e.symm j) := fun j => by rw [hcdef, Basis.reindex_apply]
  have key : ∀ j, x (c j) = 0 ∨ ∃ a, x (c j) = c a := by
    intro j
    obtain ⟨⟨i, k⟩, hj⟩ : ∃ p, e.symm j = p := ⟨_, rfl⟩
    have h1 : x (c j) = (x ^ ((k : ℕ) + 1)) (w i) := by
      rw [hc, hj, hb, pow_succ', Module.End.mul_apply]
    rcases JordanBasisExistence.pow_cases x b hw hb i ((k : ℕ) + 1) with h | ⟨hl, h⟩
    · exact Or.inl (h1.trans h)
    · refine Or.inr ⟨e ⟨i, ⟨(k : ℕ) + 1, hl⟩⟩, ?_⟩
      rw [h1, h, hc, Equiv.symm_apply_apply]
  let N₀ : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a j => if x (c j) = c a then 1 else 0
  have hM : LinearMap.toMatrix c c x = N₀.map (Int.cast : ℤ → F) := by
    ext a j
    rw [LinearMap.toMatrix_apply]
    simp only [N₀, Matrix.map_apply, Matrix.of_apply]
    rcases key j with h | ⟨d, h⟩
    · have hn : ¬ x (c j) = c a := by rw [h]; exact fun e => c.ne_zero a e.symm
      rw [if_neg hn, h, map_zero, Finsupp.zero_apply, Int.cast_zero]
    · rw [h, c.repr_self, Finsupp.single_apply]
      by_cases hda : d = a
      · subst hda; simp
      · rw [if_neg hda, if_neg (fun e => hda (c.injective e)), Int.cast_zero]
  set g : Matrix (Fin n) (Fin n) F := std.toMatrix c
  have e1 : LinearMap.toMatrix std std x = N := by
    rw [LinearMap.toMatrix_eq_toMatrix', hxdef, LinearMap.toMatrix'_toLin']
  have hNg : N * g = g * N₀.map (Int.cast : ℤ → F) := by
    rw [← hM, ← e1, basis_toMatrix_mul_linearMap_toMatrix, linearMap_toMatrix_mul_basis_toMatrix]
  have hdet : g.det ≠ 0 := by
    have := congrArg Matrix.det (std.toMatrix_mul_toMatrix_flip c)
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  refine ⟨N₀, g, ?_, hdet, hNg⟩
  have hs : SemiconjBy g (N₀.map (Int.cast : ℤ → F)) N := hNg.symm
  have h2 : g * (N₀.map (Int.cast : ℤ → F)) ^ n = 0 := by
    rw [(hs.pow_right n).eq, hN, zero_mul]
  have h3 : (N₀.map (Int.cast : ℤ → F)) ^ n = 0 := by
    have hu : IsUnit g.det := isUnit_iff_ne_zero.2 hdet
    rw [← one_mul ((N₀.map (Int.cast : ℤ → F)) ^ n), ← Matrix.nonsing_inv_mul g hu, mul_assoc, h2,
      mul_zero]
  have h4 : (N₀ ^ n).map (Int.cast : ℤ → F) = 0 := by
    rw [← h3]
    exact map_pow (Int.castRingHom F).mapMatrix N₀ n
  ext a j
  have := congrFun (congrFun h4 a) j
  simpa using this

theorem jordanForm_holds : FramedDeformation.IwahoriSelfPatching.T.NilpotentRationalJordanForm := fun _ _ _ _ N hN => exists_integral_jordan_form_of_nilpotent N hN

end FramedDeformation.NilpotentJordanForm
end
end
section

open Module Polynomial
open scoped Classical

noncomputable section
namespace FramedDeformation.JordanBasisCoordinates
variable {V : Type} [AddCommGroup V] [Module ℚ V] (x : Module.End ℚ V) {ι : Type} {w : ι → V}
  {l : ι → ℕ} (b : Basis (Σ i, Fin (l i)) ℚ V) (hw : ∀ i, (x ^ l i) (w i) = 0)
  (hb : ∀ p, b p = (x ^ (p.2 : ℕ)) (w p.1))
include hw hb

omit hw hb in
theorem sig_eq {i : ι} {u v : Fin (l i)} : (⟨i, u⟩ : Σ i, Fin (l i)) = ⟨i, v⟩ ↔ (u : ℕ) = v := by
  simp [Fin.ext_iff]

theorem coord_mono (r : ℚ) (t : ℕ) (i : ι) (s : Σ i, Fin (l i)) :
    b.repr (r • (x ^ t) (w i)) s = if s.1 = i ∧ (s.2 : ℕ) = t then r else 0 := by
  obtain ⟨i', k'⟩ := s
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rcases JordanBasisExistence.pow_cases x b hw hb i t with h | ⟨hl, h⟩
  · rw [h, map_zero, Finsupp.zero_apply, mul_zero]
    by_cases hc : i' = i ∧ (k' : ℕ) = t
    · obtain ⟨rfl, hk⟩ := hc
      exfalso
      have := hb ⟨i', k'⟩
      rw [hk, h] at this
      exact b.ne_zero _ this
    · rw [if_neg hc]
  · rw [h, b.repr_self, Finsupp.single_apply]
    by_cases hi : i' = i
    · subst hi
      by_cases hk : (k' : ℕ) = t
      · rw [if_pos (sig_eq.2 hk.symm), if_pos ⟨rfl, hk⟩, mul_one]
      · rw [if_neg (fun e => hk (sig_eq.1 e).symm), if_neg (fun e => hk e.2), mul_zero]
    · rw [if_neg (fun e => hi (congrArg Sigma.fst e).symm), if_neg (fun e => hi e.1), mul_zero]

theorem coord (p : ℚ[X]) (m : ℕ) (i : ι) (s : Σ i, Fin (l i)) :
    b.repr (aeval x (p * X ^ m) (w i)) s =
      if s.1 = i ∧ m ≤ (s.2 : ℕ) then p.coeff ((s.2 : ℕ) - m) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [add_mul, map_add, LinearMap.add_apply, map_add, Finsupp.add_apply, hp, hr]
    split_ifs <;> simp
  | monomial t r =>
    have e1 : aeval x (monomial t r * X ^ m) (w i) = r • (x ^ (t + m)) (w i) := by
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add, map_mul, aeval_C, aeval_X_pow,
        Module.End.mul_apply, Module.algebraMap_end_apply]
    rw [e1, coord_mono x b hw hb, coeff_monomial]
    obtain ⟨i', k'⟩ := s
    by_cases hi : i' = i
    · subst hi
      simp only [true_and]
      split_ifs <;> first | rfl | (exfalso; omega)
    · simp [hi]

end FramedDeformation.JordanBasisCoordinates
end
end
section

open Module Polynomial
open scoped Classical

noncomputable section
namespace FramedDeformation.UnipotentPowerConjugator

def gU (q : ℕ) : ℚ[X] := ∑ j ∈ Finset.range q, (1 + X) ^ j

theorem gU_mul_X_eq_one_add_X_pow_sub_one (q : ℕ) : gU q * X = (1 + X) ^ q - 1 := by
  have := geom_sum_mul (1 + X : ℚ[X]) q
  rwa [add_sub_cancel_left] at this

theorem coeff_zero_gU_pow (q t : ℕ) : (gU q ^ t).coeff 0 = (q : ℚ) ^ t := by
  rw [coeff_zero_eq_eval_zero, eval_pow]
  simp [gU, eval_finsetSum]

def phi {V : Type} [AddCommGroup V] [Module ℚ V] (x : Module.End ℚ V) {ι : Type} (w : ι → V)
    {l : ι → ℕ} (b : Basis (Σ i, Fin (l i)) ℚ V) (q : ℕ) (β : ι → ℚ) : Module.End ℚ V :=
  b.constr ℚ fun s => β s.1 • aeval x (gU q ^ (s.2 : ℕ) * X ^ (s.2 : ℕ)) (w s.1)

variable {V : Type} [AddCommGroup V] [Module ℚ V] (x : Module.End ℚ V) {ι : Type} {w : ι → V}
  {l : ι → ℕ} (b : Basis (Σ i, Fin (l i)) ℚ V) (hw : ∀ i, (x ^ l i) (w i) = 0)
  (hb : ∀ p, b p = (x ^ (p.2 : ℕ)) (w p.1)) (q : ℕ) (β : ι → ℚ)
include hw hb

theorem phi_pow (i : ι) (t : ℕ) :
    phi x w b q β ((x ^ t) (w i)) = β i • aeval x (gU q ^ t * X ^ t) (w i) := by
  rcases JordanBasisExistence.pow_cases x b hw hb i t with h | ⟨hl, h⟩
  · rw [h, map_zero, map_mul, Module.End.mul_apply, aeval_X_pow, h, map_zero, smul_zero]
  · rw [h, phi, Basis.constr_basis]

theorem phi_rel : phi x w b q β * x = aeval x ((1 + X) ^ q - 1 : ℚ[X]) * phi x w b q β := by
  refine b.ext fun s => ?_
  have e : x ((x ^ (s.2 : ℕ)) (w s.1)) = (x ^ ((s.2 : ℕ) + 1)) (w s.1) := by
    rw [pow_succ', Module.End.mul_apply]
  rw [Module.End.mul_apply, Module.End.mul_apply, hb, e, phi_pow x b hw hb, phi_pow x b hw hb,
    map_smul, ← Module.End.mul_apply, ← map_mul]
  congr 3
  rw [← gU_mul_X_eq_one_add_X_pow_sub_one]
  ring

end FramedDeformation.UnipotentPowerConjugator
end
end
section

open Module Polynomial
open scoped Classical

noncomputable section
namespace FramedDeformation.JordanBlockOrdering

theorem sig_ext {ι : Type} {l : ι → ℕ} (s t : Σ i, Fin (l i)) (h1 : s.1 = t.1)
    (h2 : (s.2 : ℕ) = t.2) : s = t := by
  obtain ⟨i, u⟩ := s
  obtain ⟨j, v⟩ := t
  simp only at h1
  subst h1
  simp only at h2
  simp [Fin.ext_iff, h2]

theorem exists_order {n : ℕ} {ι : Type} {l : ι → ℕ} (π₀ : Fin n ≃ (Σ i, Fin (l i))) :
    ∃ π : Fin n ≃ (Σ i, Fin (l i)), ∀ a c, ((π c).2 : ℕ) < (π a).2 → a < c := by
  set f : Fin n → ℕᵒᵈ := fun j => OrderDual.toDual ((π₀ j).2 : ℕ)
  refine ⟨(Tuple.sort f).trans π₀, fun a c h => ?_⟩
  by_contra h'
  have hm : f (Tuple.sort f c) ≤ f (Tuple.sort f a) := Tuple.monotone_sort f (not_lt.1 h')
  have hm' : ((π₀ (Tuple.sort f a)).2 : ℕ) ≤ (π₀ (Tuple.sort f c)).2 := hm
  have h'' : ((π₀ (Tuple.sort f c)).2 : ℕ) < (π₀ (Tuple.sort f a)).2 := h
  omega

end FramedDeformation.JordanBlockOrdering
end
end
section

open Module Polynomial
open scoped Classical

noncomputable section
namespace FramedDeformation.RegularConjugatorExistence

theorem exists_separable_conj_unipotent_pow {n q : ℕ} (N₀ : Matrix (Fin n) (Fin n) ℚ) (hq : 2 ≤ q) (hN : N₀ ^ n = 0) :
    ∃ Φ : Matrix (Fin n) (Fin n) ℚ, Φ.det ≠ 0 ∧ Φ * (1 + N₀) = (1 + N₀) ^ q * Φ ∧
      Φ.charpoly.discr ≠ 0 := by
  set x : Module.End ℚ (Fin n → ℚ) := Matrix.toLinAlgEquiv' N₀ with hxdef
  have hx : IsNilpotent x := ⟨n, by rw [hxdef, ← map_pow, hN, map_zero]⟩
  obtain ⟨ι, _, w, l, b, hw, hb⟩ := JordanBasisExistence.exists_jordan_basis_of_nilpotent x hx
  set S := ∑ i, l i with hS
  set r := Fintype.equivFin ι
  set β : ι → ℚ := fun i => (q : ℚ) ^ (S * (r i : ℕ)) with hβ
  set φ := UnipotentPowerConjugator.phi x w b q β
  obtain ⟨π, hord⟩ := JordanBlockOrdering.exists_order (b.indexEquiv (Pi.basisFun ℚ (Fin n))).symm
  set d := b.reindex π.symm with hddef
  have hd : ∀ j, d j = b (π j) := fun j => by rw [hddef, Basis.reindex_apply, Equiv.symm_symm]
  have hdr : ∀ v j, d.repr v j = b.repr v (π j) := fun v j => by
    rw [hddef, Basis.repr_reindex_apply, Equiv.symm_symm]
  set M := LinearMap.toMatrix d d φ with hMdef
  have hM : ∀ a c, M a c = β (π c).1 * (if (π a).1 = (π c).1 ∧ ((π c).2 : ℕ) ≤ (π a).2 then
      (UnipotentPowerConjugator.gU q ^ ((π c).2 : ℕ)).coeff (((π a).2 : ℕ) - (π c).2) else 0) := by
    intro a c
    rw [hMdef, LinearMap.toMatrix_apply, hd, hb, UnipotentPowerConjugator.phi_pow x b hw hb, map_smul,
      Finsupp.smul_apply, hdr, JordanBasisCoordinates.coord x b hw hb, smul_eq_mul]
  have hut : M.IsUpperTriangular := by
    intro a c hca
    rw [hM, if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    rcases lt_or_eq_of_le h2 with h3 | h3
    · exact absurd (hord a c h3) (not_lt.2 (le_of_lt hca))
    · have := π.injective (JordanBlockOrdering.sig_ext (π a) (π c) h1 h3.symm)
      subst this
      exact lt_irrefl _ hca
  have hlt : ∀ s : Σ i, Fin (l i), (s.2 : ℕ) < S := fun s =>
    lt_of_lt_of_le s.2.2 (Finset.single_le_sum (fun i _ => Nat.zero_le (l i)) (Finset.mem_univ s.1))
  have hdiag : ∀ a, M a a = (q : ℚ) ^ (S * (r (π a).1 : ℕ) + (π a).2) := by
    intro a
    rw [hM, if_pos ⟨rfl, le_rfl⟩, Nat.sub_self, UnipotentPowerConjugator.coeff_zero_gU_pow, hβ, pow_add]
  have hinj : Function.Injective fun a => M a a := by
    intro a c h
    simp only [hdiag] at h
    have h1 : q ^ (S * (r (π a).1 : ℕ) + (π a).2) = q ^ (S * (r (π c).1 : ℕ) + (π c).2) := by
      exact_mod_cast h
    have h2 := Nat.pow_right_injective hq h1
    have hSpos : 0 < S := lt_of_le_of_lt (Nat.zero_le _) (hlt (π a))
    have h3 : ((π a).2 : ℕ) = (π c).2 := by
      have := congrArg (· % S) h2
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (hlt _)] at this
      exact this
    have h4 : (r (π a).1 : ℕ) = r (π c).1 := by
      rw [h3] at h2
      exact Nat.eq_of_mul_eq_mul_left hSpos (Nat.add_right_cancel h2)
    exact π.injective (JordanBlockOrdering.sig_ext _ _ (r.injective (Fin.ext h4)) h3)
  set Φ : Matrix (Fin n) (Fin n) ℚ := LinearMap.toMatrixAlgEquiv' φ with hΦdef
  have hΦ : Φ = LinearMap.toMatrix (Pi.basisFun ℚ (Fin n)) (Pi.basisFun ℚ (Fin n)) φ := by
    rw [LinearMap.toMatrix_eq_toMatrix']
    rfl
  have hrel : φ * (1 + x) = (1 + x) ^ q * φ := by
    have h := UnipotentPowerConjugator.phi_rel x b hw hb q β
    simp only [map_sub, map_pow, map_add, map_one, aeval_X] at h
    rw [mul_add, mul_one, h, sub_mul, one_mul]
    abel
  refine ⟨Φ, ?_, ?_, ?_⟩
  · rw [hΦ, LinearMap.det_toMatrix, ← LinearMap.det_toMatrix d, ← hMdef,
      Matrix.det_of_isUpperTriangular hut, Finset.prod_ne_zero_iff]
    intro a _
    rw [hdiag]
    exact pow_ne_zero _ (by exact_mod_cast (show q ≠ 0 by omega))
  · have e1 : N₀ = LinearMap.toMatrixAlgEquiv' x := by
      rw [hxdef, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']
    rw [e1, hΦdef, ← map_one (LinearMap.toMatrixAlgEquiv' (R := ℚ) (n := Fin n)), ← map_add,
      ← map_mul, ← map_pow, ← map_mul, hrel]
  · rw [hΦ, LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix φ d, ← hMdef,
      Matrix.charpoly_of_isUpperTriangular M hut]
    exact DiscriminantSeparability₂.discr_ne_zero (fun a => M a a) hinj

theorem regularConjugator_exists : FramedDeformation.IwahoriSelfPatching.T.RegEx := fun _ _ N₀ hq hN => exists_separable_conj_unipotent_pow N₀ hq hN

end FramedDeformation.RegularConjugatorExistence
end
end
section

namespace FramedDeformation.IwahoriSelfPatching

theorem jordanForm_valid : FramedDeformation.IwahoriSelfPatching.T.NilpotentRationalJordanForm := FramedDeformation.NilpotentJordanForm.jordanForm_holds

theorem regEx_holds : FramedDeformation.IwahoriSelfPatching.T.RegEx := FramedDeformation.RegularConjugatorExistence.regularConjugator_exists

end FramedDeformation.IwahoriSelfPatching

end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open FramedDeformation.EndomorphismDenseSet FramedDeformation.HeckeGeneratorFamilies FramedDeformation.GramOperatorAnnihilation

noncomputable section
namespace FramedDeformation.ZRwC
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} {q : ℕ} {C : LocalRepCondition l m}

theorem act_X {Q : TaylorWilesPrimes q} {J : Type} {φ : J → G} (H : FramedDeformation.DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C J φ)
    (act : NormFunctor.TTa E q m (J ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M)
    (hx : ∀ p, act (rename (Sum.map Sum.inl id) p) = H.act p) (i : J) :
    act (X (Sum.inl (Sum.inl i))) = H.t (φ i)⁻¹ := by
  have h := hx (X (Sum.inl i))
  rw [rename_X] at h
  simp only [Sum.map_inl] at h
  rw [h, (H.frob i).2]

variable {I : ℕ → Type} {I₀ : Type}

theorem aeval_vX_X (n : ℕ) (i : ∀ n, I n) :
    aeval (levelVariables (E := E) (q := q) (m := m) n) (X (Sum.inl i) : MvPolynomial ((∀ n, I n) ⊕ Fin (m + 1)) (OE E)) =
      X (Sum.inl (Sum.inl (i n))) := by
  simp [levelVariables]

theorem aeval_vX_pX (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G) (γ : ℕ → G) (h : ∀ n, γ n ∈ InverseElementsAtLevel inj φ₀ n) (n : ℕ) :
    aeval (levelVariables (E := E) (q := q) (m := m) n) (pX (E := E) (m := m) inj φ₀ γ) =
      X (Sum.inl (Sum.inl (ich h n))) := by
  unfold pX
  rw [dif_pos h]
  simp [levelVariables]

theorem inv_apply_chosenIndex_eq (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G) (γ : ℕ → G) (h : ∀ n, γ n ∈ InverseElementsAtLevel inj φ₀ n) (n : ℕ) :
    (φ₀ (inj n (ich h n)))⁻¹ = γ n :=
  (h n).choose_spec

theorem aeval_vX_prU (n : ℕ) :
    aeval (levelVariables (E := E) (q := q) (m := m) (I := I) n) (prU (E := E) (I := I) (m := m)) =
      ∏ k : Fin (m + 1), (FramedDeformation.IwahoriSelfPatching.uV (E := E) (I := I n) (q := q) (m := m) (k : ℕ)) := by
  rw [prU, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [levelVariables, FramedDeformation.IwahoriSelfPatching.uV, k.isLt]

theorem aeval_vX_rES (inj : ∀ n, I n → I₀) (φ₀ : I₀ → G) (q₀ : ℕ) (γ : ℕ → ℕ → G) (j n : ℕ) :
    aeval (levelVariables (E := E) (q := q) (m := m) n) (rES (E := E) inj φ₀ q₀ γ j) =
      (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (FramedDeformation.IwahoriSelfPatching.uV (E := E) (I := I n) (q := q) (m := m)) ^ j).sum
        fun k c => c * aeval (levelVariables (E := E) (q := q) (m := m) n) (pX (E := E) (m := m) inj φ₀ (γ k)) := by
  unfold rES
  have h := FramedDeformation.PolynomialSumRingMap.map_polynomial_sum_mul (aeval (R := OE E) (levelVariables (E := E) (q := q) (m := m) (I := I) n)).toRingHom
    (FramedDeformation.IwahoriSelfPatching.iwahoriLinearFactorProduct m q₀ (generatorOrOne fun i : Fin (m + 1) =>
      (X (Sum.inr i) : MvPolynomial ((∀ n, I n) ⊕ Fin (m + 1)) (OE E))) ^ j)
    fun k => pX (E := E) inj φ₀ (γ k)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [h, Polynomial.map_pow, FramedDeformation.PolynomialSumRingMap.iwahoriLinearFactorProduct_map]
  congr 3
  funext i
  rw [FramedDeformation.PolynomialSumRingMap.map_generatorOrOne]
  unfold generatorOrOne FramedDeformation.IwahoriSelfPatching.uV
  split_ifs <;> simp [levelVariables]

theorem act_sum {A B : Type} [CommRing A] [Ring B] [Algebra (OE E) A] [Algebra (OE E) B] (f : A →ₐ[OE E] B)
    (P : Polynomial A) (y : ℕ → A) :
    f (P.sum fun k c => c * y k) = P.sum fun k c => f c * f (y k) := by
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  simp only [map_mul]

end FramedDeformation.ZRwC
end
end
