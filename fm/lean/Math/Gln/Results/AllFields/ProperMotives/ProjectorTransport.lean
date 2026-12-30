import Gln.Results.AllFields.ProperMotives.ProjectorDefs
import Gln.Results.Clauses.Motives.Projectors.LefschetzTraceFormula
import Gln.Results.Clauses.Motives.Projectors.EquivariantImage
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Schemes

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Matrix TensorProduct UnitarySimilitudeShimura ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Rest.Proj
open CharactersWithLocalConditions (Fld Qb)

section

variable {K W W' G G' : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] [Group G] [Group G'] {b : W' ≃ₗ[K] W}
  {u : Module.End K W} {u' : Module.End K W'}

variable (b u u') in
def Carries : Prop := ∀ x, u (b x) = b (u' x)

theorem Carries.symm (h : Carries b u u') : Carries b.symm u' u := fun x => by
  rw [b.eq_symm_apply, ← h, b.apply_symm_apply]

theorem Carries.idempotent (h : Carries b u u') (i : IsIdempotentElem u') : IsIdempotentElem u := LinearMap.ext fun x => by
  obtain ⟨x, rfl⟩ := b.surjective x
  rw [Module.End.mul_apply, h, h, ← Module.End.mul_apply, i.eq]

theorem Carries.commute {a : Module.End K W} {a' : Module.End K W'} (h : Carries b u u') (h' : Carries b a a') (c : Commute u' a') : Commute u a :=
  LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := b.surjective x
    rw [Module.End.mul_apply, Module.End.mul_apply, h, h', h, h', ← Module.End.mul_apply, c.eq, Module.End.mul_apply]

theorem Carries.conj (h : Carries b u u') : u = b.conj u' := LinearMap.ext fun x => by
  rw [LinearEquiv.conj_apply_apply, ← h, b.apply_symm_apply]

theorem Carries.image (h : Carries b u u') {γ : G → Module.End K W} {γ' : G' → Module.End K W'} {θ : G → G'} (c : ∀ g, Carries b (γ g) (γ' (θ g))) {n : ℕ}
    {T : G →* GL (Fin n) K} {T' : G' →* GL (Fin n) K} (same : ∀ g, T g = T' (θ g))
    (i : ∃ ι : (Fin n → K) →ₗ[K] W', Function.Injective ι ∧ ι.range = LinearMap.range u' ∧ ∀ g x, ι ((T' g).val *ᵥ x) = γ' g (ι x)) :
    ∃ ι : (Fin n → K) →ₗ[K] W, Function.Injective ι ∧ ι.range = LinearMap.range u ∧ ∀ g x, ι ((T g).val *ᵥ x) = γ g (ι x) := by
  obtain ⟨ι, inj, range, equiv⟩ := i
  refine ⟨b.toLinearMap ∘ₗ ι, b.injective.comp inj, ?_, fun g x => ?_⟩
  · rw [LinearMap.range_comp, range, ← LinearMap.range_comp, show b.toLinearMap ∘ₗ u' = u ∘ₗ b.toLinearMap from LinearMap.ext fun x => (h x).symm,
      LinearMap.range_comp_of_range_eq_top _ b.range]
  · rw [same]
    exact (congrArg b (equiv _ x)).trans (c g _).symm

variable (L : Type) [Field L] [Algebra K L]

theorem Carries.baseChange (h : Carries b u u') : Carries (b.baseChange K L W' W) (u.baseChange L) (u'.baseChange L) :=
  have e : u ∘ₗ b.toLinearMap = b.toLinearMap ∘ₗ u' := LinearMap.ext h
  LinearMap.congr_fun ((LinearMap.baseChange_comp _ _).symm.trans ((congrArg (LinearMap.baseChange L) e).trans (LinearMap.baseChange_comp _ _)))

theorem carries_sum {I I' : Type*} {E : Type} [Field E] {a : I → Module.End K W} {a' : I' → Module.End K W'} {φ : I → I'} (h : ∀ c, Carries b (a c) (a' (φ c)))
    (p : I →₀ E) (j : E →+* L) :
    Carries (b.baseChange K L W' W) (p.sum fun c x => j x • (a c).baseChange L) ((p.mapDomain φ).sum fun c x => j x • (a' c).baseChange L) := fun x => by
  rw [Finsupp.sum_mapDomain_index (fun _ => by rw [map_zero, zero_smul]) fun _ _ _ => by rw [map_add, add_smul], LinearMap.finsupp_sum_apply,
    LinearMap.finsupp_sum_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun c _ => by rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, (h c).baseChange L]

end

variable {F : Type} [Field F] {k : Fld} {σ : k ≃+* F} {J : Qb ≃+* AlgebraicClosure F} (hJ : ∀ a, J (algebraMap k _ a) = algebraMap F _ (σ a))
  {X Y : Scheme.{0}} {d : ℕ}

def fibre (f : X ⟶ Spec (.of F)) : bc f (algebraMap F (AlgebraicClosure F)) ≅ bc (f ≫ spectrumMap₂ σ.toRingHom) (algebraMap k Qb) :=
  (Field.Geometry.square σ J hJ (IsPullback.of_hasPullback f (spectrumMap₂ (algebraMap F _)))).isoPullback

variable {f : X ⟶ Spec (.of F)}

theorem fibre_fst : (fibre hJ f).hom ≫ pullback.fst _ _ = pullback.fst _ _ := IsPullback.isoPullback_hom_fst _

theorem fibre_snd : (fibre hJ f).hom ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spectrumMap₂ J.toRingHom := IsPullback.isoPullback_hom_snd _

theorem fibre_gal {g : Gal(Qb/k)} {g' : Gal(AlgebraicClosure F/F)} (h : ∀ z, g' (J z) = J (g z)) :
    galMap f _ (g' : AlgebraicClosure F →+* AlgebraicClosure F) ≫ (fibre hJ f).hom = (fibre hJ f).hom ≫ galMap _ _ (g : Qb →+* Qb) := by
  rw [galMap_eq_along (RingHom.ext g'.commutes), galMap_eq_along (RingHom.ext g.commutes)]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, Functor.along_fst, fibre_fst, Functor.along_fst]
  · rw [Category.assoc, Category.assoc, Functor.along_snd, fibre_snd, Functor.along_snd_assoc, ← Category.assoc (fibre hJ f).hom, fibre_snd, Category.assoc,
      Functor.specMap_comp_of_comp_eq rfl, Functor.specMap_comp_of_comp_eq rfl]
    exact congrArg (fun x => _ ≫ spectrumMap₂ x) (RingHom.ext h)

theorem fibre_map {g : Y ⟶ Spec (.of F)} {c : Y ⟶ X} (h : c ≫ f = g) (h' : c ≫ f ≫ spectrumMap₂ σ.toRingHom = g ≫ spectrumMap₂ σ.toRingHom) :
    (fibre hJ g).hom ≫ bcMap _ c h' = bcMap _ c h ≫ (fibre hJ f).hom := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, ShimuraTowerCohomology.bcMap_fst, fibre_fst, ShimuraTowerCohomology.bcMap_fst, ← Category.assoc, fibre_fst]
  · rw [Category.assoc, Category.assoc, ShimuraTowerCohomology.bcMap_snd, fibre_snd, fibre_snd, ← Category.assoc, ShimuraTowerCohomology.bcMap_snd]

variable (σ) in
def Correspondence.model (c : Correspondence d f) : Projector.Correspondence d (f ≫ spectrumMap₂ σ.toRingHom) :=
  ⟨c.C, c.g ≫ spectrumMap₂ σ.toRingHom, c.c₁, c.c₂, by rw [← c.h₁, Category.assoc], by rw [← c.h₂, Category.assoc], Field.Geometry.variety σ c.variety, c.finite, c.etale⟩

variable (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

include hJ in
theorem exists_equiv' {W : Coh ℓ} (hW : WeilCoh W) (hf : IsVariety d f) :
    ∃ e : W.H (bc (f ≫ spectrumMap₂ σ.toRingHom) (algebraMap k Qb)) i ≃ₗ[ℚ_[ℓ]] W.H (bc f (algebraMap F (AlgebraicClosure F))) i,
    (∀ (g : Gal(Qb/k)) (g' : Gal(AlgebraicClosure F/F)), (∀ z, g' (J z) = J (g z)) →
      Carries e (W.pull (galMap f _ (g' : AlgebraicClosure F →+* AlgebraicClosure F)) i) (W.pull (galMap _ _ (g : Qb →+* Qb)) i)) ∧
    ∀ c : Correspondence d f, Carries e (W.tr (bcMap _ c.c₂ c.h₂) i ∘ₗ W.pull (bcMap _ c.c₁ c.h₁) i) (Projector.Count.action W (c.model σ) i) := by
  refine ⟨LinearEquiv.ofLinearMap (W.pull (fibre hJ f).hom i) (W.pull (fibre hJ f).inv i) (by rw [← hW.pull_comp, Iso.hom_inv_id, hW.pull_id])
    (by rw [← hW.pull_comp, Iso.inv_hom_id, hW.pull_id]), fun g g' h => ?_, fun c => ?_⟩
  · exact LinearMap.congr_fun ((hW.pull_comp _ _ i).symm.trans ((congrArg (W.pull · i) (fibre_gal hJ h)).trans (hW.pull_comp _ _ i)))
  · have h₁ : c.c₁ ≫ f ≫ spectrumMap₂ σ.toRingHom = c.g ≫ spectrumMap₂ σ.toRingHom := (c.model σ).h₁
    have h₂ : c.c₂ ≫ f ≫ spectrumMap₂ σ.toRingHom = c.g ≫ spectrumMap₂ σ.toRingHom := (c.model σ).h₂
    have key := Projector.Count.intertwine hW (ShimuraTowerCohomology.smoothProjective_baseChange _ (Field.Geometry.variety σ hf).sp) (ShimuraTowerCohomology.finiteEtale_baseChangeMap c.c₂ c.h₂ ⟨c.finite, c.etale⟩)
      (ShimuraTowerCohomology.finiteEtale_baseChangeMap c.c₂ h₂ ⟨c.finite, c.etale⟩) (fibre hJ c.g).hom (fibre hJ f).hom (fibre_map hJ c.h₁ h₁) (fibre_map hJ c.h₂ h₂) i
    exact key

include hJ in
theorem exists_equiv (hf : IsVariety d f) : ∃ e : Projector.Cohomology (f ≫ spectrumMap₂ σ.toRingHom) ℓ i ≃ₗ[ℚ_[ℓ]] Cohomology f ℓ i,
    (∀ g g', (∀ z, g' (J z) = J (g z)) → Carries e (galois f ℓ i g') (Projector.galois _ ℓ i g)) ∧
    ∀ c : Correspondence d f, Carries e (c.act ℓ i) ((c.model σ).act ℓ i) := by
  obtain ⟨e, gal, act⟩ := exists_equiv' hJ ℓ i (EtaleCohomologyTheory.weilCoh ℓ) hf
  refine ⟨e, fun g g' h => ?_, fun c => ?_⟩
  · rw [galois, Projector.galois]
    exact gal g g' h
  · rw [Correspondence.act, Projector.Count.act_eq]
    exact act c

def graph (hf : IsVariety d f) (e : End (Over.mk f)) : Correspondence d f :=
  ⟨X, f, e.left, 𝟙 X, Over.w e, Category.id_comp f, hf, inferInstance, inferInstance⟩

include hJ in
theorem act_graph (hf : IsVariety d f) (e : End (Over.mk f)) : (graph hf e).act ℓ i = pullBack ℓ i e := by
  refine LinearMap.ext fun x => ?_
  change (EtaleCohomologyTheory.W ℓ).tr (bcMap _ (𝟙 X) (Category.id_comp f)) i (pullBack ℓ i e x) = _
  have key := Projector.Count.tr_pull (EtaleCohomologyTheory.weilCoh ℓ) (Projector.Count.sp_comp (ShimuraTowerCohomology.smoothProjective_baseChange _ (Field.Geometry.variety σ hf).sp)
    (Projector.Count.finiteEtale_of_isIso (fibre hJ f).hom)) (𝟙 _) i (pullBack ℓ i e x)
  rw [(EtaleCohomologyTheory.weilCoh ℓ).pull_id, LinearMap.id_apply] at key
  rw [ShimuraTowerCohomology.bcMap_id]
  exact key

theorem pullBack_mul (e e' : End (Over.mk f)) : pullBack ℓ i (e * e') = pullBack ℓ i e' * pullBack ℓ i e :=
  (congrArg ((EtaleCohomologyTheory.W ℓ).pull · i) (ShimuraTowerCohomology.bcMap_comp (f := f) (f' := f) (f'' := f) e'.left e.left (Over.w e') (Over.w e) (Over.w (e * e'))).symm).trans
    ((EtaleCohomologyTheory.weilCoh ℓ).pull_comp _ _ i)

variable {E : Type} [Field E]

theorem idempotent (p : MonoidAlgebra E (End (Over.mk f))) (j : E →+* PadicAlgCl ℓ) (h : IsIdempotentElem p) :
    IsIdempotentElem (combination (pullBack ℓ i) p.coeff j) :=
  Projector.Image.isIdempotentElem (pullBack ℓ i) (pullBack_mul ℓ i) p j h

theorem combination_mapDomain {I I' : Type*} {u : I → Module.End ℚ_[ℓ] (Cohomology f ℓ i)} {u' : I' → Module.End ℚ_[ℓ] (Cohomology f ℓ i)} {c : I' → I}
    (h : ∀ e, u (c e) = u' e) (p : I' →₀ E) : combination u (p.mapDomain c) = combination u' p := by
  obtain rfl : (fun e => u (c e)) = u' := funext h
  exact funext fun j => Finsupp.sum_mapDomain_index (fun _ => by rw [map_zero, zero_smul]) fun _ _ _ => by rw [map_add, add_smul]

include hJ in
theorem move (hf : IsVariety d f) {θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)} (hθ : ∀ g z, θ g (J z) = J (g z)) (p : Correspondence d f →₀ E)
    (j : E →+* PadicAlgCl ℓ) :
    (IsIdempotentElem (combination (Correspondence.act ℓ i) p j) ↔
      IsIdempotentElem (Projector.combination (Projector.Correspondence.act ℓ i) (p.mapDomain (Correspondence.model σ)) j)) ∧
    ∀ (n : ℕ) (T : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsImage (combination (Correspondence.act ℓ i) p j) T ↔
      Projector.IsImage (Projector.combination (Projector.Correspondence.act ℓ i) (p.mapDomain (Correspondence.model σ)) j) (T.comp θ.toMonoidHom) := by
  obtain ⟨e, gal, act⟩ := exists_equiv hJ ℓ i hf
  have h := carries_sum (PadicAlgCl ℓ) act p j
  exact ⟨⟨h.symm.idempotent, h.idempotent⟩, fun n T => ⟨h.symm.image (θ := θ) (fun g => ((gal g _ (hθ g)).baseChange _).symm) fun _ => rfl,
    h.image (θ := θ.symm) (fun g => (gal _ g fun z => by rw [← hθ, θ.apply_symm_apply]).baseChange _) fun g => congrArg T (θ.apply_symm_apply g).symm⟩⟩

end MainClauses.ArithmeticGeometry.Rest.Proj
