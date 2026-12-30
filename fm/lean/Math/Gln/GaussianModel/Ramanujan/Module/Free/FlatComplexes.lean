import Gln.GaussianModel.Ramanujan.Module.Free.AlgebraProduct
import Gln.GaussianModel.Ramanujan.Module.Free.FiniteResolution
import Gln.GaussianModel.Ramanujan.Module.Free.DerivedLeftAdjoint
import Gln.GaussianModel.Ramanujan.Stability.Sums

noncomputable section
namespace RamanujanBound.Free
open CategoryTheory Limits Axes CochainComplex RegularLocal HomologicalComplex

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  {S : D → Prop} {A B : D}

theorem generated_retract [HasCoproducts.{0} D] (e : Retract A B) (h : Generated S B) : Generated S A := by
  let ι := Sigma.ι fun _ : ℕ => B
  have g : Generated S (∐ fun _ : ℕ => B) := .sigma fun _ => h
  refine .cone ((IsExt.biprod _ A).iso₂ ⟨biprod.desc (Sigma.desc fun n => ι n + e.r ≫ e.i ≫ (ι (n + 1) - ι n)) (e.i ≫ ι 0),
    Sigma.desc fun n => (𝟙 B - e.r ≫ e.i) ≫ ι n ≫ biprod.inl + e.r ≫ n.casesOn biprod.inr fun n => e.i ≫ ι n ≫ biprod.inl, ?_, ?_⟩) g g
  · refine biprod.hom_ext' _ _ (Sigma.hom_ext _ _ fun n => ?_) ?_ <;> simp [ι]
  · refine Sigma.hom_ext _ _ fun n => ?_
    cases n <;> simp [ι] <;> abel

theorem generated_isZero (h : Generated S A) (z : ∀ A, S A → IsZero A) : IsZero A := by
  induction h with
  | of h => exact z _ h
  | ext t _ _ a b => exact t.isZero a b
  | shift _ a => exact Functor.map_isZero _ a
  | sum i c _ a => exact (IsZero.iff_id_eq_zero _).2 (c.hom_ext fun j => (a j.1).eq_of_src ..)

end

variable {p r : ℕ} {R : Type} [Ring R] [Algebra (ZMod p) R] {K L : GradedComplex (spaceDeg r) R}

variable (p) in
def Flat (K : GradedComplex (spaceDeg r) R) : Prop := ∀ j, Module.Projective (Poly p r) (Tot p (K.X j))

open mappingCone in
theorem Flat.cone (hK : Flat p K) (hL : Flat p L) (f : K ⟶ L) : Flat p (mappingCone f) := fun j => by
  have := hK (j + 1)
  have := hL j
  refine .of_split ((Tot.map p ((fst f).1.v j (j + 1) rfl)).prod (Tot.map p ((snd f).v j j (add_zero j))))
    ((Tot.map p ((inl f).v (j + 1) j (by omega))).coprod (Tot.map p ((inr f).f j)))
    (LinearMap.ext <| Tot.induction (fun n m => ?_) fun x y a b => by simp only [map_add, a, b])
  simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod, LinearMap.coprod_apply, Tot.map_of, ← map_add]
  exact congr(Tot.of p _ n (($(id_X f j (j + 1) rfl)).app n m))

variable [Fact p.Prime] [BigLength R]

variable (p K) in
theorem exists_flat : ∃ (P : GradedHomotopyCategory (spaceDeg r) R) (s : P ⟶ (HomotopyCategory.quotient _ _).obj K), Flat p P.as ∧ IsIso (((space r).LargeLocalisation R).map s) := by
  obtain ⟨n, h⟩ : ∃ n, ∀ j, ProjectiveDimensionAtMost (Poly p r) (Tot p (K.X j)) n := ⟨_, fun j => hasProjectiveDimensionLE_mvPolynomial (ZMod p) (Fin (r + 1)) _⟩
  induction n generalizing K with
  | zero => exact ⟨_, 𝟙 _, fun j => projectiveDimensionAtMost_zero_iff.1 (h j), inferInstance⟩
  | succ n ih =>
    obtain ⟨F, g, hF, _⟩ : ∃ (F : GradedComplex (spaceDeg r) R) (g : F ⟶ K), Flat p F ∧ Epi g := by
      obtain ⟨ε, e⟩ := exists_indCounit p r R
      exact ⟨(((ind p r).tensorFunctor₂ R).mapHomologicalComplex _).obj K, ⟨fun j => ε.app _, fun _ _ _ => (ε.naturality _).symm⟩,
        fun j => inferInstanceAs (Module.Projective _ (Tot p (((ind p r).tensorFunctor₂ R).obj (K.X j)))), epi_of_epi_f _ fun _ => e _⟩
    have e : (ShortComplex.mk _ _ (kernel.condition g)).ShortExact := ⟨ShortComplex.exact_kernel g⟩
    obtain ⟨⟨P⟩, s, hP, hs⟩ := ih (kernel g) fun j => by
      obtain ⟨a, b, c⟩ := Tot.shortExact (p := p) (e.map_of_exact (eval _ _ j))
      exact (@projectiveDimensionAtMost_succ_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hF j) a b c).1 (h j)
    obtain ⟨s, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective (X := P) s
    have t {K L : GradedComplex (spaceDeg r) R} (f : K ⟶ L) :
      IsTri ((HomotopyCategory.quotient _ _).map f) ((HomotopyCategory.quotient _ _).map (mappingCone.inr f)) :=
      isTri_of_mem (HomotopyCategory.mappingCone_triangleh_distinguished f)
    obtain ⟨_, v, k, -⟩ := (t s).exists_octahedron (t (kernel.ι g)) (t (s ≫ kernel.ι g))
    have := (k.map ((space r).LargeLocalisation R)).isIso_right.2 (((t s).map ((space r).LargeLocalisation R)).isIso_left.1 hs)
    have := mappingCone.quasiIso_descShortComplex e
    refine ⟨_, v ≫ (HomotopyCategory.quotient _ _).map (mappingCone.descShortComplex (.mk _ _ (kernel.condition g))), hP.cone hF _, ?_⟩
    rw [Functor.map_comp]
    exact IsIso.comp_isIso' ‹_› (inferInstanceAs (IsIso (((space r).Q R).map (mappingCone.descShortComplex (.mk _ _ (kernel.condition g))))))

abbrev tensorModuleComplex (V : (Sp p r).Mod) (K : GradedComplex (spaceDeg r) R) := (((ord V).tensorFunctor₂ R).mapHomologicalComplex _).obj K

theorem Flat.generated (h : Flat p K) {D : Set ℤ} {V : (Sp p r).Mod} (v : Reach (X := Sp p r) D V) {S : (space r).Large R → Prop}
    (s : ∀ n ∈ D, Generated S (((space r).twist R n).obj (((space r).Q R).obj K))) : Generated S (((space r).Q R).obj (tensorModuleComplex V K)) := by
  have tri {U V W : (Sp p r).Mod} {f : U ⟶ V} {g : V ⟶ W} (e : Free.Short f g) := (space r).isTri_Q
    (S := .mk (((ordMap R f).mapHomologicalComplex _).app K) (((ordMap R g).mapHomologicalComplex _).app K)
      (hom_ext _ _ fun j => NatTrans.congr_app (ordMap_comp e.exact) (K.X j)))
    (shortExact_of_degreewise_shortExact _ fun j => have := h j; ord_shortExact (K.X j) e.inj e.exact e.surj)
  have null {V : (Sp p r).Mod} (n : (Sp p r).Null V) : IsZero (((space r).Q R).obj (tensorModuleComplex V K)) :=
    isZero_Q fun j => negligible_of_torsion fun i _ z => ord_torsion (M := K.X j) n z i (irr_eq.ge (Ideal.subset_span ⟨i, rfl⟩))
  refine v (fun V => Generated S (((space r).Q R).obj (tensorModuleComplex V K))) ⟨fun e => generated_retract (.map ?_ _), fun e => .cone (tri e).isExt,
    fun e n => ?_, fun e n => ?_⟩ fun ι d hd => ?_
  · exact ⟨((ordRetract R e).i.mapHomologicalComplex _).app K, ((ordRetract R e).r.mapHomologicalComplex _).app K,
      hom_ext _ _ fun j => NatTrans.congr_app (ordRetract R e).retract (K.X j)⟩
  · have i := @asIso _ _ _ _ _ ((tri e).isIso_right.2 (null n))
    exact ⟨(·.iso i), (·.iso i.symm)⟩
  · have i := @asIso _ _ _ _ _ ((tri e).isIso_left.2 (null n))
    exact ⟨(·.iso i), (·.iso i.symm)⟩
  · exact .sum _ (isColimitCofanMkObjOfIsColimit ((space r).Q R) _ (fun i => ((freeIncl p r R d i).mapHomologicalComplex _).app K)
      (isColimitOfEval _ _ fun j => (isColimitMapCoconeCofanMkEquiv ..).symm (freeIsColimit p (K.X j) d)))
      fun i => (s _ (hd i)).iso (((space r).twistQ R (d i)).app K)

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  (𝔸 : Axes 𝒜 r) [Algebra (Poly p r) B] [Under p 𝔸]

variable (p K) in
abbrev freeComplex₃ : GradedComplex 𝒜 R := (((alg p 𝔸).tensorFunctor₂ R).mapHomologicalComplex _).obj K

variable {𝔸} (K) in
def pushFree {g : G} (ρ : Ray p 𝔸 g) :
    (𝔸.toSpace.push R).obj ((𝔸.twist R g).obj ((𝔸.Q R).obj (freeComplex₃ p K 𝔸))) ≅ ((space r).Q R).obj (tensorModuleComplex ρ.V K) :=
  (𝔸.toSpace.push R).mapIso ((𝔸.twistQ R g).app _) ≪≫ (𝔸.toSpace.localisationCompPushIso R).app _ ≪≫
    ((space r).Q R).mapIso ((NatIso.mapHomologicalComplex (rayIso R ρ).symm _).app K)

theorem Flat.isZero (h : Flat p K) (hp : (p : B) = 0) (z : IsZero (((space r).Q R).obj K)) : IsZero ((𝔸.Q R).obj (freeComplex₃ p K 𝔸)) :=
  Large.isZero_iff.2 fun g j => by
    have := Large.isZero_iff.1 ((generated_isZero (h.generated (S := IsZero) (reach_univ _) fun n _ => .of (Functor.map_isZero _ z))
      fun _ => id).of_iso (pushFree K (ray 𝔸 hp g))) 0 j
    rwa [Hom.cohomologyLength_push₂, cohomologyLength_twist₂, map_zero, zero_add] at this

variable (R) in
theorem exists_free (hp : (p : B) = 0) : (𝔸.toSpace.push R).IsRightAdjoint ∧ ∀ F, (F ⊣ 𝔸.toSpace.push R) → ∀ P : GradedHomotopyCategory (spaceDeg r) R,
    Flat p P.as → Nonempty (F.obj (((space r).LargeLocalisation R).obj P) ≅ (𝔸.Q R).obj (freeComplex₃ p P.as 𝔸)) := by
  refine exists_derived (homotopyAdj (algAdj p 𝔸 R) (.up ℤ)) (L := (space r).LargeLocalisation R) (L' := 𝔸.LargeLocalisation R) ((space r).null R).trW (𝔸.null R).trW
    (Functor.isoWhiskerLeft _ (𝔸.toSpace.pushIso R) ≪≫ descendIso ..) (fun P => Flat p P.as) (fun K => exists_flat p K.as) ?_
  rintro ⟨K⟩ ⟨L⟩ ⟨f : K ⟶ L⟩ hK hL i
  exact (𝔸.isTri_cone ((((alg p 𝔸).tensorFunctor₂ R).mapHomologicalComplex _).map f)).isIso_left.2
    (((Flat.cone hK hL f).isZero 𝔸 hp (((space r).isTri_cone f).isIso_left.1 i)).of_iso
      ((𝔸.Q R).mapIso (mappingCone.mapHomologicalComplexIso f _).symm))

end RamanujanBound.Free
