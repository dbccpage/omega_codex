import Gln.Results.Clauses.AbelianVarieties.Modularity.Steps
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.AdicRepresentations
import Gln.Results.Clauses.EtaleCohomology.Automorphy.HasseWeil
import Gln.Results.Clauses.EtaleCohomology.Automorphy.CommonIsobaricSum
import Gln.Results.Clauses.AbelianVarieties.Representations.DirectSums
import Gln.Results.Clauses.AbelianVarieties.TateModules.InducedMatrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField Filter Matrix Polynomial CategoryTheory

namespace MainClauses.ArithmeticGeometry.AbelianModularity

open MainClauses.AbelianCuspForms (AbelianVariety Pair Rep Tate Constituent GaloisGroup)
open CharactersWithLocalConditions (Fld Qb)

namespace ProductAux

theorem charpoly_parts {G F I : Type} [Group G] [TopologicalSpace G] [Field F] [TopologicalSpace F] [IsTopologicalRing F] [Fintype I] {N d : ℕ} {n : I → ℕ}
    (r : G → GL (Fin N) F) (s : ∀ i, G → GL (Fin (n i)) F) (j : ∀ i, (Fin d → Fin (n i) → F) →ₗ[F] Fin N → F) (u : Matrix (Fin N) (Fin N) F) (μ : I → F)
    (inj : ∀ i, Function.Injective (j i)) (eqv : ∀ i g x, j i (fun a => (s i g).val *ᵥ x a) = (r g).val *ᵥ j i x) (sep : Function.Injective μ)
    (eig : ∀ i x, u *ᵥ j i x = μ i • j i x) (dim : ∑ i, n i * d = N) (g : G) : (r g).val.charpoly = ∏ i, (s i g).val.charpoly ^ d := by
  let J : (∀ p : I × Fin d, Fin (n p.1) → F) →ₗ[F] Fin N → F := ∑ i, j i ∘ₗ LinearMap.pi fun a => LinearMap.proj (i, a)
  have val (x) : J x = ∑ i, j i fun a => x (i, a) := LinearMap.sum_apply ..
  have one : Function.Injective J := (injective_iff_map_eq_zero J).2 fun x h => funext fun p => by
    have := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 ((Module.End.eigenspaces_iSupIndep (Matrix.toLin' u)).comp sep) Finset.univ
      (fun i => j i fun a => x (i, a)) (fun i _ => Module.End.mem_eigenspace_iff.2 (eig i _)) ((val x).symm.trans h) p.1 (Finset.mem_univ _)
    exact congrFun (inj _ (this.trans (map_zero _).symm)) p.2
  let e := J.linearEquivOfInjective one (by
    rw [Module.finrank_pi_fintype, Fintype.sum_prod_type]
    simp [← dim, mul_comm])
  have block : MainClauses.AbelianCuspForms.IsBlockSum (d := fun p : I × Fin d => n p.1) r fun p => s p.1 := ⟨e.symm, fun g y p => by
    obtain ⟨x, rfl⟩ := e.surjective y
    have : (r g).val *ᵥ e x = e fun p => (s p.1 g).val *ᵥ x p := by
      show _ *ᵥ J x = J _
      rw [val, val, mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => (eqv i g _).symm
    rw [this, e.symm_apply_apply, e.symm_apply_apply]⟩
  rw [(((MainClauses.AbelianCuspForms.block_sum G F (I × Fin d) _).2 N r _ block).2.2.2 g).1, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => Fin.prod_const d (s i g).val.charpoly

section
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {A : AbelianVariety K}

omit [NumberField K] in
theorem induces_comp {S T U : Tate ℓ A} {φ ψ : A.X ⟶ A.X} {M M'} (h : S.Induces T φ M) (h' : T.Induces U ψ M') : S.Induces U (φ ≫ ψ) (M' * M) := fun x => by
  rw [← mulVec_mulVec, h', h, Category.assoc]

theorem exists_part {lam : A.Centre → PadicAlgCl ℓ} {d n : ℕ} {t : Rep K ℓ n} (h : Constituent A lam d t) (T : Tate ℓ A) (e : A.Centre) {u} (hu : T.Induces T e.1 u) :
    ∃ j : (Fin d → Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] Fin T.N → PadicAlgCl ℓ, Function.Injective j ∧
      (∀ g x, j (fun a => (t g).val *ᵥ x a) = (T.ρ g).val.map (algebraMap _ _) *ᵥ j x) ∧ ∀ x, u.map (algebraMap _ _) *ᵥ j x = lam e • j x := by
  obtain ⟨-, -, S, j, inj, eqv, range⟩ := h
  have ind := MainClauses.AbelianCuspForms.induced K ℓ A A
  obtain ⟨⟨M, m, -⟩, comm, -⟩ := ind S T (𝟙 _) inferInstance
  obtain ⟨M', m', -⟩ := (ind T S (𝟙 _) inferInstance).1
  obtain ⟨w, hw, -⟩ := (ind S S e.1 e.2.1).1
  have inv : M' * M = 1 := (ind S S (𝟙 _) inferInstance).1.unique (by simpa only [Category.comp_id] using induces_comp m m') fun x => by
    rw [one_mulVec, Category.comp_id]
  have swap : u * M = M * w := (ind S T e.1 e.2.1).1.unique (by simpa only [Category.id_comp] using induces_comp m hu)
    (by simpa only [Category.comp_id] using induces_comp hw m)
  refine ⟨(M.map (algebraMap _ _)).mulVecLin ∘ₗ j, Function.Injective.comp (g := (M.map (algebraMap _ (PadicAlgCl ℓ)) *ᵥ ·))
    (Function.LeftInverse.injective (g := (M'.map (algebraMap _ _) *ᵥ ·)) fun x => ?_) inj, fun g x => ?_, fun x => ?_⟩
  · simp only [mulVec_mulVec]
    rw [← Matrix.map_mul, inv, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  · simp only [LinearMap.comp_apply, mulVecLin_apply]
    rw [eqv, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, comm M m]
  · simp only [LinearMap.comp_apply, mulVecLin_apply]
    rw [mulVec_mulVec, ← Matrix.map_mul, swap, Matrix.map_mul, ← mulVec_mulVec, (range _).1 ⟨x, rfl⟩ e w hw, mulVec_smul]

theorem charpoly_tate {I : Type} [Fintype I] {N d : ℕ} {n : I → ℕ} {lam : I → A.Centre → PadicAlgCl ℓ} {t : ∀ i, Rep K ℓ (n i)}
    {ρ : GaloisGroup K →* GL (Fin N) (PadicAlgCl ℓ)} (h : ∀ i, Constituent A (lam i) d (t i)) (tate : IsTate A ρ) (e : A.Centre)
    (sep : Function.Injective fun i => lam i e) (dim : ∑ i, n i * d = N) (g) : (ρ g).val.charpoly = ∏ i, (t i g).val.charpoly ^ d := by
  obtain ⟨T, rfl, eq⟩ := tate
  obtain ⟨u, hu, -⟩ := (MainClauses.AbelianCuspForms.induced K ℓ A A T T e.1 e.2.1).1
  choose j inj eqv eig using fun i => exists_part (h i) T e hu
  exact charpoly_parts ρ (fun i => t i) j _ _ inj (fun i g x => (eqv i g x).trans (by rw [eq]; rfl)) sep eig dim g
end

theorem map_sum_replicate {α I M : Type} [Fintype I] [AddCommMonoid M] (F : Multiset α →+ M) (a : I → α) (d : ℕ) :
    F (∑ i, Multiset.replicate d (a i)) = ∑ i, d • F {a i} := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Multiset.nsmul_singleton, map_nsmul]

theorem bind_sum {α β I : Type} [Fintype I] (f : α → Multiset β) (a : I → α) (d : ℕ) :
    (∑ i, Multiset.replicate d (a i)).bind f = ∑ i, d • ({a i} : Multiset α).bind f :=
  map_sum_replicate ⟨⟨(·.bind f), Multiset.zero_bind f⟩, fun x y => Multiset.add_bind x y f⟩ a d

theorem prod_bind_sum {α β I : Type} [Fintype I] (f : α → Multiset β) (p : β → ℂ) (a : I → α) (d : ℕ) :
    (((∑ i, Multiset.replicate d (a i)).bind f).map p).prod = ∏ i, ((({a i} : Multiset α).bind f).map p).prod ^ d :=
  map_sum_replicate (M := Additive ℂ) ⟨⟨fun x => .ofMul ((x.bind f).map p).prod, by simp⟩, fun x y => by simp⟩ a d

theorem exists_separating (E : Type) [Field E] [NumberField E] : ∃ a : E, ∀ m : ℕ, 0 < m → Function.Injective fun ψ : E →+* ℂ => ψ (m • a) := by
  refine ⟨(Field.powerBasisOfFiniteOfSeparable ℚ E).gen, fun m pos ψ φ h => ?_⟩
  simp only [nsmul_eq_mul, map_mul, map_natCast] at h
  have := (Field.powerBasisOfFiniteOfSeparable ℚ E).algHom_ext (f := ψ.toRatAlgHom) (g := φ.toRatAlgHom) (mul_left_cancel₀ (Nat.cast_ne_zero.2 pos.ne') h)
  exact RingHom.ext fun x => congrArg (· x) this

variable {k : Fld} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ}

theorem matches_sum {I : Type} [Fintype I] {N d : ℕ} {n : I → ℕ} {t : ∀ i, GaloisGroup k →* GL (Fin (n i)) (PadicAlgCl ℓ)}
    {ρ : GaloisGroup k →* GL (Fin N) (PadicAlgCl ℓ)} {π : I → AutomorphicTensorProduct.CF k} (h : ∀ i, Matches σ (t i) {π i})
    (eq : ∀ g, (ρ g).val.charpoly = ∏ i, (t i g).val.charpoly ^ d) : Matches σ ρ (∑ i, Multiset.replicate d (π i)) := by
  filter_upwards [eventually_all.2 h] with v h
  refine ⟨fun p mem => ?_, fun 𝔓 max lies g acts => ?_⟩
  · obtain ⟨i, -, mem⟩ := (Multiset.mem_sum).1 mem
    exact (h i).1 p (Multiset.mem_singleton.2 (Multiset.eq_of_mem_replicate mem))
  · rw [eq, Polynomial.map_prod, roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => (((charpoly_monic _).pow d).map _).ne_zero), AutomorphicTensorProduct.satI, bind_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.map_pow, roots_pow, (h i).2 𝔓 max lies g acts, AutomorphicTensorProduct.satI]

theorem equivalent (c : Qb ≃ₐ[k] AlgebraicClosure k) {π π' : AutomorphicTensorProduct.CF k} (eq : π = π') {t : Rep k ℓ π.rk} {t' : Rep k ℓ π'.rk} (i : MainClauses.AbelianCuspForms.Irreducible t) (i' : MainClauses.AbelianCuspForms.Irreducible t')
    (a : Continuous (dual t.toMonoidHom)) (a' : Continuous (dual t'.toMonoidHom))
    (m : Matches σ (dual t.toMonoidHom) {motivic π}) (m' : Matches σ (dual t'.toMonoidHom) {motivic π'}) : MainClauses.AbelianCuspForms.Equivalent t t' := by
  subst eq
  have ss {t : Rep k ℓ π.rk} (i : MainClauses.AbelianCuspForms.Irreducible t) : IsSemisimple (dual t.toMonoidHom) := Dict.isSemisimple_dual fun W h => by
    rcases i.2 W h with rfl | rfl
    · exact ⟨⊤, fun _ _ _ => trivial, isCompl_bot_top⟩
    · exact ⟨⊥, fun _ v h => by rw [(Submodule.mem_bot _).1 h, mulVec_zero]; exact zero_mem _, isCompl_top_bot⟩
  obtain ⟨T, h⟩ := ((isobaricReciprocity.2 k c ℓ σ).representation_unique _ _ _ _ a (ss i) a' (ss i') m).1 m'
  have e (g) : t' g * inverseTranspose _ _ T = inverseTranspose _ _ T * t g := by
    have := congrArg (inverseTranspose _ _) (h g)
    rw [map_mul, map_mul, map_inv] at this
    exact mul_eq_of_eq_mul_inv ((DFunLike.congr_fun (Dict.dual_dual t'.toMonoidHom) g).symm.trans
      (this.trans (congrArg (_ * · * _) (DFunLike.congr_fun (Dict.dual_dual t.toMonoidHom) g))))
  refine ⟨Matrix.toLinearEquiv' (inverseTranspose _ _ T).val (Units.invertible _), fun g x => ?_⟩
  show (inverseTranspose _ _ T).val *ᵥ _ = _ *ᵥ (inverseTranspose _ _ T).val *ᵥ x
  rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, e]

theorem motivic_eq (π : AutomorphicTensorProduct.CF k) : ({motivic π} : AutomorphicTensorProduct.Isob k) = Factor.twist {π} (-1) := by
  rw [Factor.twist, Multiset.map_singleton, Int.cast_neg, Int.cast_one]
  rfl

end ProductAux

open ProductAux in
theorem st_product : St_product := fun pairs lattice centre constituent distinct k _ P d π g B U D index belongs modular => by
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨Λ⟩ := lattice k P.A
  obtain ⟨_, -, -, multiple, -⟩ := (centre k).1 P Λ
  obtain ⟨a, sep⟩ := exists_separating P.E
  obtain ⟨m, e, pos, he⟩ := multiple a
  replace sep : Function.Injective fun ψ : P.E →+* ℂ => σ.symm (ψ (P.toImageField e)) := σ.symm.injective.comp (he ▸ sep m pos)
  have part (ψ : P.E →+* ℂ) : ∃ t : Rep k 2 (π ψ).rk, Constituent P.A (fun e => σ.symm (ψ (P.toImageField e))) d t ∧ Continuous (dual t.toMonoidHom) ∧
      Matches σ (dual t.toMonoidHom) {motivic (π ψ)} ∧ 2 * g = (π ψ).rk * d * Module.finrank ℚ P.E := by
    obtain ⟨n, t, h, dim⟩ := constituent k 2 P (σ.symm.toRingHom.comp ψ) d index
    obtain ⟨U, D, -, -, all⟩ := (pairs k _ _ (belongs ψ)).2.1
    obtain ⟨d', -, rank, side⟩ := all 2 σ
    obtain ⟨rfl, rfl⟩ := rank n d t h
    have main := (side c t h).1.main
    have eq : (cohomology c t.toMonoidHom).comp c.autCongr.symm.toMonoidHom = dual t.toMonoidHom :=
      MonoidHom.ext fun s => congrArg (dual t.toMonoidHom) (c.autCongr.apply_symm_apply s)
    exact ⟨t, h, eq ▸ main.geometric.continuous, eq ▸ main.satake, dim g modular.dimension⟩
  choose t h cont mat dim using part
  obtain ⟨ρ, tate⟩ := (modular.tate 2).1
  have total : ∑ ψ, (π ψ).rk * d = 2 * g := by
    refine Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℚ) (M := P.E)) ?_
    rw [Finset.sum_mul, Finset.sum_congr rfl fun ψ _ => (dim ψ).symm, Finset.sum_const, Finset.card_univ, Embeddings.card, smul_eq_mul, mul_comm]
  have poly := charpoly_tate h tate e sep total
  obtain rfl := ((modular.galois 2 c σ ρ tate).1 _).1 (matches_sum (d := d) mat fun s => by
    simp only [DualFunctionalEquation.dual_val_eq, charpoly_transpose]
    exact poly s⁻¹)
  refine ⟨(finsum_eq_sum_of_fintype _).symm, fun ψ φ eq => sep (congrFun (distinct k 2 P.A _ _ _ _ d d _ _ (h ψ) (h φ)
    (equivalent c eq (h ψ).2.1 (h φ).2.1 (cont ψ) (cont φ) (mat ψ) (mat φ))) e), fun v s => ?_⟩
  have shift : s - 1 / 2 = s + ((-1 : ℤ) : ℂ) / 2 := by push_cast; ring
  rw [modular.main.main.automorphic.1, modular.main.main.automorphic.2, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, shift]
  simp only [← Factor.linv_twist_eq_shift LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal, ← Factor.epsF_twist LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal, ← motivic_eq]
  exact ⟨prod_bind_sum _ _ _ d, prod_bind_sum _ _ _ d⟩

end MainClauses.ArithmeticGeometry.AbelianModularity
