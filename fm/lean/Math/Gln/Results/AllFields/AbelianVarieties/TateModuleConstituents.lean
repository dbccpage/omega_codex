import Gln.Results.AllFields.AbelianVarieties.Steps
import Gln.Results.Clauses.AbelianVarieties.Modularity.LFunctionProduct
import Gln.Results.Clauses.AbelianVarieties.Modularity.HomologyLattice
import Gln.Results.Clauses.Motives.Projectors.PureFrobeniusSystem
import Gln.Results.Clauses.AbelianVarieties.Assembly.HypothesesFromFaltings
import Gln.Results.Clauses.AbelianVarieties.Assembly.GeometricTheorems

set_option autoImplicit false

open NumberField Matrix

namespace MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.ArithmeticGeometry.AbelianModularity.ProductAux (exists_part exists_separating)

namespace Red

theorem dual_of_embeds {G k : Type} [Group G] [Field k] {m n : ℕ} {t : G →* GL (Fin m) k} {ρ : G →* GL (Fin n) k} (h : MainClauses.AbelianCuspForms.Embeds t ρ) :
    IsSubquotient (dual t) (dual ρ) ∧ ∀ g, ρ g = 1 → t g = 1 := by
  obtain ⟨j, inj, eqv⟩ := h
  obtain ⟨l, hl⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  obtain ⟨M, rfl⟩ := toLin'.surjective j
  obtain ⟨N, rfl⟩ := toLin'.surjective l
  have inv : N * M = 1 := toLin'.injective (by rw [toLin'_mul, toLin'_one, hl])
  have comm (g) : M * (t g).val = (ρ g).val * M := toLin'.injective (LinearMap.ext fun x => by
    simpa only [toLin'_apply, mulVec_mulVec] using eqv g x)
  refine ⟨⟨⊤, toLin' Mᵀ, eq_top_iff.2 fun y _ => ⟨Nᵀ *ᵥ y, trivial, ?_⟩, fun g x _ => ⟨trivial, ?_⟩⟩, fun g e => Units.ext ?_⟩
  · rw [toLin'_apply, mulVec_mulVec, ← transpose_mul, inv, transpose_one, one_mulVec]
  · simp only [DualFunctionalEquation.dual_val_eq, toLin'_apply, mulVec_mulVec, ← transpose_mul, comm]
  · rw [← Matrix.one_mul (t g).val, ← inv, Matrix.mul_assoc, comm, e, Units.val_one, Matrix.one_mul, inv, Units.val_one]

theorem eq_one_of_parts {k I : Type} [Field k] [Fintype I] {N d : ℕ} {n : I → ℕ} (j : ∀ i, (Fin d → Fin (n i) → k) →ₗ[k] Fin N → k) (u : Matrix (Fin N) (Fin N) k) (μ : I → k)
    (inj : ∀ i, Function.Injective (j i)) (sep : Function.Injective μ) (eig : ∀ i x, u *ᵥ j i x = μ i • j i x) (dim : ∑ i, n i * d = N)
    (R : Matrix (Fin N) (Fin N) k) (fix : ∀ i x, R *ᵥ j i x = j i x) : R = 1 := by
  let J : (∀ p : I × Fin d, Fin (n p.1) → k) →ₗ[k] Fin N → k := ∑ i, j i ∘ₗ LinearMap.pi fun a => LinearMap.proj (i, a)
  have val (x) : J x = ∑ i, j i fun a => x (i, a) := LinearMap.sum_apply ..
  have one : Function.Injective J := (injective_iff_map_eq_zero J).2 fun x h => funext fun p => by
    have := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 ((Module.End.eigenspaces_iSupIndep (Matrix.toLin' u)).comp sep) Finset.univ
      (fun i => j i fun a => x (i, a)) (fun i _ => Module.End.mem_eigenspace_iff.2 (eig i _)) ((val x).symm.trans h) p.1 (Finset.mem_univ _)
    exact congrFun (inj _ (this.trans (map_zero _).symm)) p.2
  let e := J.linearEquivOfInjective one (by
    rw [Module.finrank_pi_fintype, Fintype.sum_prod_type]
    simp [← dim, mul_comm])
  refine toLin'.injective (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := e.surjective y
  show R *ᵥ J x = 1 *ᵥ J x
  rw [one_mulVec, val, mulVec_sum]
  exact Finset.sum_congr rfl fun i _ => fix i _

open MainClauses.AbelianCuspForms in
theorem parts (lat : St_lattice) (cen : St_centre_field) (ind : St_index) (con : St_constituent) : St_parts := by
  refine fun F _ _ ℓ r _ ρ => ⟨?_, ?_⟩
  · rintro A lam d n t ⟨T, rfl, eq⟩ h
    have e : (ρ : _ → _) = T.bar := funext fun g => Units.ext (eq g)
    exact dual_of_embeds (t := t.toMonoidHom) (by rw [e]; exact (constituent_unique induced schur F ℓ A lam n n d t t h).2.2 T)
  rintro P ⟨T, rfl, eq⟩
  obtain ⟨c⟩ := Etale.nonempty_ringEquiv ℓ
  obtain ⟨Λ⟩ := lat F P.A
  obtain ⟨_, -, -, multiple, -⟩ := (cen F).1 P Λ
  obtain ⟨d, index⟩ := (ind F P).2.1.exists
  obtain ⟨a, sep⟩ := exists_separating P.E
  obtain ⟨m, e, pos, he⟩ := multiple a
  replace sep : Function.Injective fun ψ : P.E →+* ℂ => c.symm (ψ (P.toImageField e)) := c.symm.injective.comp (he ▸ sep m pos)
  choose n t h dim using fun ψ : P.E →+* ℂ => con F ℓ P (c.symm.toRingHom.comp ψ) d index
  choose ι hι using fun ψ : P.E →+* ℂ => Projector.exists_ringEquiv (c.symm.toRingHom.comp ψ) P.E.subtype
  obtain ⟨b, -⟩ := ((Λ.tate ℓ).2 T).2
  have total : ∑ ψ, n ψ * d = T.N := by
    rw [show T.N = 2 * Λ.g by simpa using b.finrank_eq.symm]
    refine Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℚ) (M := P.E)) ?_
    rw [Finset.sum_mul, Finset.sum_congr rfl fun ψ _ => (dim ψ _ Λ.dim).symm, Finset.sum_const, Finset.card_univ, Embeddings.card, smul_eq_mul, mul_comm]
  obtain ⟨u, hu, -⟩ := (induced F ℓ P.A P.A T T e.1 e.2.1).1
  choose j inj eqv eig using fun ψ => exists_part (h ψ) T e hu
  let s := (Fintype.equivFin (P.E →+* ℂ)).symm
  refine ⟨_, fun i => ι (s i), fun _ => d, fun i => n (s i), fun i => t (s i), fun i => ?_, fun σ all => Units.ext ((eq σ).trans
    (eq_one_of_parts j _ _ inj sep eig total _ fun ψ x => (eqv ψ σ x).symm.trans ?_))⟩
  · rw [show (fun e => (ι (s i)).symm (P.φ e)) = P.lam (c.symm.toRingHom.comp (s i)) from funext fun e => (ι _).symm_apply_eq.2 (hι _ (P.toImageField e)).symm]
    exact h _
  · obtain ⟨i, rfl⟩ := s.surjective ψ
    simp only [all i, Units.val_one, one_mulVec]

end Red

open MainClauses.AbelianCuspForms in
theorem st_parts (hP : CitedAbelianVarietyFacts) : St_parts :=
  have p := premisesFromTree (tree_of fromFermatFiles)
  have hC := p.2.2.1
  have lat := AbelianModularity.lattice p.1 hC
  have cen := centre_field (division hC) lat end_free
  Red.parts lat cen (index lat (division hC) cen end_free (square tensor_simple)) (constituent lat (division hC) cen end_free
    (faltings hP coordinates extend_semisimple commutant_extend) (isotypic eigenspaces (matrix_units eigenspaces tensor_simple)) induced)

end MainClauses.ArithmeticGeometry.AbelGeometry
