import Gln.Results.AllFields.Transfers.ConjugateSelfDual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts LiftsAlongModels Law Sign
open CharactersWithLocalConditions (Qb Gal)
open AutomorphicTensorProduct (cf)

theorem a_signs (M : A_models) : A_signs := fun x ε rec L F _ _ => by
  obtain ⟨-, -, -, -, -, -, Mu, Si, -⟩ := lGroupsMore
  refine ⟨fun n π ψ m Y c rc y => ?_, fun K _ _ _ n m π ψ e Y two c rc y => ?_⟩
  · obtain ⟨k, _, ⟨σ⟩⟩ := LiftsAlongModels.exists_model F
    obtain ⟨π₀, h, un⟩ := cusp L σ c rc
    choose r sq y using y
    have alg (e) := (LGroupGaloisRepresentations.SymmetricExteriorSquares.square (sq e)).1
    choose B b z using fun e => (((FunctorialLifts.result x ε rec L F).2.2.2.2.2.1 k σ n ψ _ h).lift _ (r e) _ (alg e)).1 (y e)
    refine ⟨fun η i => ?_, fun e T τ l u t o re odd => Si.1 k (cf π₀ c.1) m r B (fun e => ⟨sq e, z e⟩) (un u) e _ l ?_ (ComplexEmbedding.isReal_comp_iff.2 re) (finrank_wt h τ l 0 ▸ odd)⟩
    · obtain ⟨ξ, p⟩ := hecke L σ i
      obtain ⟨ct, ad⟩ := Mu.1 k (cf π₀ c.1) m r B (fun e => ⟨sq e, z e⟩) ξ
      have pos (e) := (part_mem L p (b e)).trans Multiset.count_pos.symm
      refine ⟨fun all => ?_, fun ψ' d => ?_, fun ℓ _ ι ρ μ e co co' => ?_⟩
      · have := (pos 1).1 (all 1)
        have := (pos (-1)).1 (all (-1))
        split_ifs at ct <;> omega
      · rw [twisted_iff (M x ε rec L F) ((dual_iff L h ψ').1 d) p]
        refine ⟨fun ⟨e, q⟩ => by_contra fun j => ?_, fun q => by_contra fun j => ?_⟩
        · rw [ite_eq_right fun w => j ((congrArg (Has σ ψ) w).mp h)] at ct
          rw [pos] at q
          obtain rfl | rfl := Int.units_eq_one_or e <;> omega
        · rw [ite_eq_left (has_unique h q)] at ct
          have := mt (pos 1).2 fun w => j ⟨_, w⟩
          have := mt (pos (-1)).2 fun w => j ⟨_, w⟩
          omega
      · obtain ⟨θ, t, ⟨i⟩⟩ := InducedRepresentationBlocks.choices σ
        exact (part_mem L p (b e)).trans ((ad i ℓ ι _ _ e ((corresponds_iff L h ι ρ i t).1 co) ((corresponds_iff L p ι μ i t).1 co')).trans
          (exists_congr fun J => and_congr_right' (and_congr_right' (θ.surjective.forall (p := fun g => (ρ g).valᵀ * J * (ρ g).val = (μ g).val.det • J)).symm)))
    · exact (poles_iff L (b e) ((((SquareLifts.lifts k n _ _ _ (alg e) (has_rank L h)).2.2.2.2 _).2 (z e)).2 (Pairs.unit (un u))).1 T).1 t ▸ o
  have down (C : Chart F (fun _ : Fin 1 => K) fun _ => n) : ∃ π₀ B, Has (C.τ 0) ψ {cf π₀ c.1} ∧ (π.Unitary → π₀.Unitary) ∧ Has C.σ Y B ∧ Rest.TensorInduction₂.IsTensorInduction C.k e {cf π₀ c.1} B :=
    (cusp L (C.τ 0) c rc).imp fun π₀ h => (((M x ε rec L K _ _ _ _ _ h.1).2.2 F C.k (C.le 0) C.σ e m Y (C.comm 0) (.inr two)).1 y).imp fun _ b => ⟨h.1, h.2, b⟩
  have Li := LawsOfLifts.result.1.2.2.1.2.2.2.1
  refine ⟨fun ℓ _ ι ρ μ η res s ⟨j, hj⟩ out co co' => ?_, fun T τ l u t o re im odd => ?_⟩
  · obtain ⟨C, fit⟩ := exists_chart (E := fun _ : Fin 1 => K) (fun _ => n) fun _ => j.toAlgHom.comp (IsScalarTower.toAlgHom F K _)
    obtain ⟨π₀, B, h, -, b, z⟩ := down C
    obtain ⟨π₀, w, u, rfl⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary c.1 π₀
    obtain ⟨ξ, p⟩ := hecke L C.σ co'.2.2.1
    obtain ⟨s, rfl⟩ := (galOf C.lies).surjective s
    obtain ⟨i⟩ := nonempty_closure C.k
    obtain ⟨i'⟩ := nonempty_closure (C.K 0)
    let J : Qb ≃+* AlgebraicClosure K := C.J.trans j.symm.toRingEquiv
    have hJ (a) : j (J a) = C.J a := j.apply_symm_apply _
    have lies (a : C.K 0) : J a = algebraMap K _ (C.τ 0 a) := j.injective ((hJ a).trans (fit 0 a).symm)
    have key (g) : res (galOf lies g) = galOf C.lies ⟨g, CharactersWithLocalConditions.Gal_anti (C.le 0) g.2⟩ := (C.eq_gal_iff _ _).1 fun a => by rw [← hJ, hj, galOf_apply, hJ]
    have ns : s.1 ∉ Gal (C.K 0) := fun q => out ⟨galOf lies ⟨s, q⟩, key ⟨s, q⟩⟩
    have d := (C.rank 0).trans two
    obtain ⟨θ, ω, cy⟩ := Quadratic.cyclic (C.le 0) d s.2 ns
    exact (part_mem L p b).trans ((Mu.2 _ _ _ θ ω cy (cf π₀ c.1) w e B ξ i i' ℓ ι _ _ u (((Li _ _ (C.le 0) e _).2.1 w B (Pairs.unit u)).1 z)
      ((corresponds_iff L h ι ρ i' (isTransport_galOf lies i')).1 co) ((corresponds_iff L p ι μ i (isTransport_galOf C.lies i)).1 co')).trans
      (exists_congr fun X => and_congr_right' (forms_iff C.lies lies (C.le 0) d key ns (matrixAt_eq lies i' ρ) (matrixAt_eq C.lies i μ) e X)))
  · obtain ⟨C⟩ := (st_chart x ε rec L F 1 (fun _ => K) fun _ => n).1
    obtain ⟨π₀, B, h, un, b, z⟩ := down C
    have d := (C.rank 0).trans two
    obtain ⟨s, q, ns⟩ := Quadratic.exists_generator (C.le 0) d
    obtain ⟨θ, ω, cy⟩ := Quadratic.cyclic (C.le 0) d q ns
    obtain ⟨-, one, all⟩ := Li _ _ (C.le 0) e {cf π₀ c.1}
    refine Si.2 _ _ s θ ω cy (cf π₀ c.1) e B (τ.comp (C.τ 0).toRingHom) l (un u) ((one 0 B (Pairs.unit (un u))).1 ?_) ((poles_iff L b ((all B z).2.1 (Pairs.unit (un u))) T).1 t ▸ o) ?_
      (mt ComplexEmbedding.isReal_comp_iff.1 im) (finrank_wt h τ l 0 ▸ odd)
    · rwa [Multiset.map_singleton, Complex.ofReal_zero, LFunctionPoles.twist_zero]
    · convert (ComplexEmbedding.isReal_comp_iff (f := C.σ)).2 re using 1
      exact RingHom.ext fun a => congrArg τ (C.comm 0 a)

end SectionsAndComplements.Close.Gq
