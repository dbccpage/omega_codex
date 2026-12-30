import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Defs
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.GaloisIsomorphismOfPairs

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Topology Polynomial
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Field.Galois
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (plE RP)
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F} {θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)}
  {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem comp_surjective {A B E : Type} [Field A] [Field B] [Field E] (J : A ≃+* B) : Function.Surjective fun e : B →+* E => e.comp J.toRingHom :=
  fun e => ⟨e.comp J.symm.toRingHom, RingHom.ext fun x => congrArg e (J.symm_apply_apply x)⟩

theorem eq_comap_symm {A B : Type} [Field A] [Field B] (J : A ≃+* B) (a : InfinitePlace A) (b : InfinitePlace B) :
    b = a.comap J.symm.toRingHom ↔ b.comap J.toRingHom = a := by
  constructor <;> rintro rfl
  · exact DFunLike.ext _ _ fun x => congrArg a (J.symm_apply_apply x)
  · exact DFunLike.ext _ _ fun x => congrArg b (J.apply_symm_apply x).symm

variable (σ) in
def realPlace (v : RP k) : RP F := ⟨v.1.comap σ.symm.toRingHom, v.2.comap _⟩

theorem realPlace_surjective : Function.Surjective (realPlace σ) := fun v =>
  ⟨⟨v.1.comap σ.toRingHom, v.2.comap _⟩, Subtype.ext ((eq_comap_symm σ _ _).2 rfl).symm⟩

theorem hodge_realPlace (D : Factors F) (v : RP k) : D.hodge (realPlace σ v).1.embedding = (D.along σ).hodge v.1.embedding :=
  congrArg D.hodge (InfinitePlace.comap_embedding_of_isReal _ (realPlace σ v).2)

theorem hasWeights_comp {J : Qb ≃+* AlgebraicClosure F} (c : ∀ g z, θ g (J z) = J (g z)) (e h) :
    HasWeights ρ e h ↔ ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights (ρ.comp θ.toMonoidHom) (e.comp J.toRingHom) h :=
  exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (eventually_congr (.of_forall fun _ =>
    θ.surjective.exists.trans (exists_congr fun s => and_congr (J.surjective.forall.trans (forall_congr' fun y => by rw [c]; rfl)) Iff.rfl)))

theorem _root_.MainClauses.ArithmeticGeometry.Field.hasWeights_iff (t : IsChart σ θ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (p : Multiset ℤ → Prop) :
    (∀ e h, HasWeights ρ e h → p h) ↔ ∀ e h, ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights (ρ.comp θ.toMonoidHom) e h → p h := by
  obtain ⟨J, -, c⟩ := t
  exact ((comp_surjective J).forall.trans (forall₂_congr fun e h => imp_congr (hasWeights_comp c e h).symm Iff.rfl)).symm

theorem serre_iff (t : Along σ θ) (ι) (D : Factors F) (w) :
    MainClauses.ArithmeticGeometry.IsSerreFactors ι (ρ.comp θ.toMonoidHom) (D.along σ) w ↔ IsIntrinsic ι ρ D w ∧ IsFiniteAlong ι D σ (ρ.comp θ.toMonoidHom) := by
  have l (v) : (D.along σ).linv (plE σ v) = D.linv v := congrArg D.linv ((plE σ).symm_apply_apply v)
  have ε (v) : (D.along σ).eps (plE σ v) = D.eps v := congrArg D.eps ((plE σ).symm_apply_apply v)
  have away (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (Q : (PadicAlgCl ℓ)[X]) := t.forall_primes v
    (A := fun 𝔓 => ∀ g : Gal(AlgebraicClosure F/F), (∀ x, g • x - x ^ n ∈ 𝔓) → FontaineMazurTheory.HasCharpolyOn (ρ g⁻¹).val (FontaineMazurTheory.fixedVectors ρ (𝔓.inertia _)) Q)
    (B := fun 𝔔 => ∀ g : Gal(Qb/k), (∀ x, g • x - x ^ n ∈ 𝔔) →
      FontaineMazurTheory.HasCharpolyOn (ρ.comp θ.toMonoidHom g⁻¹).val (FontaineMazurTheory.fixedVectors (ρ.comp θ.toMonoidHom) (𝔔.inertia _)) Q)
    fun 𝔓 _ p => by rw [← p.fixedVectors]; exact p.forall_frobenius n fun M => FontaineMazurTheory.HasCharpolyOn M.val (FontaineMazurTheory.fixedVectors ρ (𝔓.inertia _)) Q
  obtain ⟨J, h, c⟩ := t
  have weights (e : AlgebraicClosure F →+* PadicAlgCl ℓ) : (D.along σ).hodge (ι.toRingHom.comp ((e.comp J.toRingHom).comp (algebraMap k Qb))) =
      D.hodge (ι.toRingHom.comp (e.comp (algebraMap F _))) :=
    congrArg D.hodge (RingHom.ext fun x => congrArg (fun y => ι (e y)) ((h _).trans (congrArg _ (σ.apply_symm_apply x))))
  have lower (v) : D.lower w (realPlace σ v) = (D.along σ).lower w v := congrArg (Multiset.filter (2 * · < w)) (hodge_realPlace D v)
  have place (v) (e : AlgebraicClosure F →+* ℂ) : InfinitePlace.mk (e.comp (algebraMap F _)) = (realPlace σ v).1 ↔
      InfinitePlace.mk ((e.comp J.toRingHom).comp (algebraMap k Qb)) = v.1 := by
    rw [show (e.comp J.toRingHom).comp (algebraMap k Qb) = (e.comp (algebraMap F _)).comp σ.toRingHom from RingHom.ext fun x => congrArg e (h x)]
    exact eq_comap_symm σ _ _
  have conj (e : AlgebraicClosure F →+* ℂ) (g) : ComplexEmbedding.IsConj e (θ g) ↔ ComplexEmbedding.IsConj (e.comp J.toRingHom) g :=
    ⟨fun a => RingHom.ext fun x => (RingHom.congr_fun a (J x)).trans (congrArg e (c g x)),
      fun a => RingHom.ext (J.surjective.forall.2 fun x => (RingHom.congr_fun a x).trans (congrArg e (c g x).symm))⟩
  refine ⟨fun S => ⟨⟨fun v n => ?_, fun e => ?_, (comp_surjective σ.symm).forall.2 S.symm, realPlace_surjective (σ := σ).forall.2 fun v => ?_,
      realPlace_surjective (σ := σ).forall.2 fun v e => θ.surjective.forall.2 fun g a b => ?_⟩, fun v => ?_⟩,
    fun ⟨S, f⟩ => ⟨(plE σ).surjective.forall.2 fun v => ?_, (plE σ).surjective.forall.2 fun v n => ?_, (comp_surjective J).forall.2 fun e => ?_,
      fun τ => S.symm (τ.comp σ.symm.toRingHom), fun v => ?_, fun v => (comp_surjective J).forall.2 fun e g a b => ?_⟩⟩
  · obtain ⟨Q, a, b⟩ := S.away (plE σ v) (mt (natCast_mem_plE σ v ℓ).1 n)
    rw [absNorm_plE] at a b
    exact ⟨Q, (away v _ Q).2 a, l v ▸ b⟩
  · exact (hasWeights_comp c e _).2 (weights e ▸ S.weights _)
  · rw [hodge_realPlace]
    exact S.middle v
  · rw [lower]
    exact S.sign v _ g ((place v e).1 a) ((conj e g).1 b)
  · have a := S.finite (plE σ v)
    rwa [l, ε] at a
  · rw [l, ε]
    exact f v
  · obtain ⟨Q, a, b⟩ := S.away v (mt (natCast_mem_plE σ v ℓ).2 n)
    rw [absNorm_plE, l]
    exact ⟨Q, (away v _ Q).1 a, b⟩
  · rw [weights]
    exact (hasWeights_comp c e _).1 (S.weights e)
  · rw [← hodge_realPlace]
    exact S.middle (realPlace σ v)
  · rw [← lower]
    exact S.sign (realPlace σ v) e (θ g) ((place v e).2 a) ((conj e g).2 b)

end MainClauses.ArithmeticGeometry.Field.Galois
