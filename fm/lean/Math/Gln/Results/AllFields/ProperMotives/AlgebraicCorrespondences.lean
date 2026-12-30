import Gln.Results.AllFields.ProperMotives.Statement
import Gln.Results.AllFields.ProperMotives.ProjectorMain
import Gln.Results.Clauses.Motives.Correspondences.ChowMain
import Gln.Results.Clauses.Motives.ChowCohomology.FiniteEtaleGysin
import Gln.Results.Clauses.Schemes.ProjectiveSpace.GenericSmoothness

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂ bc bcMap)
open CharactersWithLocalConditions (Fld Qb)

namespace MainClauses.ArithmeticGeometry.Complete

open Chow (H pull adicCupProduct IsPrime HasDegree IsTrace primeTrace IsGysin gysin st_cup st_sheets)
open Chow.Natural (pull_pull pull_id pull_inv inv_pull components isPure map_snd)
open Rest.Proj (Carries)

namespace Cycles

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {X X' Z Z' : Scheme.{0}} {κ κ' : Type} [Field κ] [Field κ'] {d : ℕ}

theorem degree (s : Sp κ' ⟶ Sp κ) [IsIso s] (m : Space κ' d ⟶ Space κ d) [IsIso m] (hm : m ≫ Space.π κ d = Space.π κ' d ≫ s)
    (δ : Z ⟶ Z') [IsIso δ] {φ : Z' ⟶ Space κ' d} {n : ℕ} (h : HasDegree φ n) : HasDegree (δ ≫ φ ≫ m) n := by
  obtain ⟨V', ⟨⟨x, hx⟩⟩, fin, et, card⟩ := h
  obtain ⟨V, rfl⟩ : ∃ V, V' = m ⁻¹ᵁ V := ⟨inv m ⁻¹ᵁ V', by rw [← Scheme.Hom.comp_preimage, IsIso.hom_inv_id, Scheme.Hom.id_preimage]⟩
  refine ⟨V, ⟨⟨m x, hx⟩⟩, ?_, ?_, fun p hp sub => ?_⟩
  · rw [morphismRestrict_comp, morphismRestrict_comp]
    exact MorphismProperty.comp_mem @IsFinite _ _ (inferInstanceAs (IsFinite (δ ∣_ _))) (inferInstanceAs (IsFinite (φ ∣_ m ⁻¹ᵁ V ≫ m ∣_ V)))
  · rw [morphismRestrict_comp, morphismRestrict_comp]
    exact (inferInstance : Etale (δ ∣_ (φ ⁻¹ᵁ (m ⁻¹ᵁ V)) ≫ φ ∣_ (m ⁻¹ᵁ V) ≫ m ∣_ V))
  have hm' : inv m ≫ Space.π κ' d = Space.π κ d ≫ inv s := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [← card (s ≫ p ≫ inv m) (by rw [Category.assoc, Category.assoc, hm', ← Category.assoc p, hp, Category.id_comp, IsIso.hom_inv_id]) ?_]
  · refine Nat.card_congr ⟨fun y => ⟨s ≫ y.1 ≫ δ, ?_⟩, fun y => ⟨inv s ≫ y.1 ≫ inv δ, ?_⟩, fun y => Subtype.ext ?_, fun y => Subtype.ext ?_⟩
    · obtain ⟨y, rfl⟩ := y
      simp
    · obtain ⟨y, hy⟩ := y
      simp [reassoc_of% hy]
    · simp
    · simp
  · rintro _ ⟨t, rfl⟩
    change m ((s ≫ p ≫ inv m) t) ∈ V
    rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Scheme.Hom.comp_apply]
    exact sub ⟨_, rfl⟩

theorem isPure_comp {R R' : Type} [CommRing R] [CommRing R'] (s : R ≃+* R') {z : Z ⟶ Sp R'} (h : Chow.IsPure d z) : Chow.IsPure d (z ≫ spectrumMap₂ s.toRingHom) := by
  obtain ⟨⟨n, e, he, rfl⟩, U, dense, smooth⟩ := h
  obtain ⟨e', he', w, -⟩ := Field.Geometry.space s e he
  refine ⟨⟨n, e', he', w⟩, U, dense, ?_⟩
  have := Field.Geometry.isIso s
  have key : SmoothOfRelativeDimension (d + 0) ((U.ι ≫ e ≫ Space.π R' n) ≫ spectrumMap₂ s.toRingHom) := inferInstance
  rwa [add_zero, Category.assoc] at key

theorem isPure_map (φ : κ →+* κ') {f : X ⟶ Sp κ} {g : Z ⟶ Sp κ} {b : Z ⟶ X} (hb : b ≫ f = g) (h : Chow.IsPure d g) :
    Chow.IsPure d (bcMap φ b hb ≫ pullback.snd f (spectrumMap₂ φ)) := by
  rw [map_snd]
  exact ((st_sheets κ d Z).2 g h).2.2.2 κ' φ

variable (ℓ) in
theorem exists_pull (γ : X' ⟶ X) [IsIso γ] (i : ℕ) : ∃ e : H ℓ X i ≃ₗ[ℚ_[ℓ]] H ℓ X' i, ∀ x, e x = pull γ i x :=
  ⟨LinearEquiv.ofLinearMap (pull γ i) (pull (inv γ) i) (LinearMap.ext (pull_inv γ i)) (LinearMap.ext (inv_pull γ i)), fun _ => rfl⟩

theorem carries_pull {γ : X' ⟶ X} {i : ℕ} {e : H ℓ X i ≃ₗ[ℚ_[ℓ]] H ℓ X' i} (he : ∀ x, e x = pull γ i x) {u' : X' ⟶ X'} {u : X ⟶ X} (h : u' ≫ γ = γ ≫ u) :
    Carries e (pull u' i) (pull u i) := fun x => by
  rw [he, he, pull_pull, pull_pull, h]

variable [IsAlgClosed κ]

section

variable [IsAlgClosed κ'] (hℓ : (ℓ : κ) ≠ 0) (hℓ' : (ℓ : κ') ≠ 0) (s : Sp κ' ⟶ Sp κ) [IsIso s] (m : Space κ' d ⟶ Space κ d) [IsIso m]
  (hm : m ≫ Space.π κ d = Space.π κ' d ≫ s)
include hℓ hℓ' hm

theorem primeTrace_pull {z : Z ⟶ Sp κ} {z' : Z' ⟶ Sp κ'} (γ : Z' ⟶ Z) [IsIso γ] (hz : IsPrime d z) (hz' : IsPrime d z')
    (hγ : γ ≫ z = z' ≫ s) (x : H ℓ Z (2 * d)) : primeTrace ℓ d z' (pull γ _ x) = pull m _ (primeTrace ℓ d z x) := by
  have key : IsTrace z' (pull m (2 * d) ∘ₗ primeTrace ℓ d z ∘ₗ pull (inv γ) (2 * d)) := fun φ hφ n hn y => by
    have one := ((Chow.Leaves.prime κ ℓ hℓ d Z).1 z hz).1 (inv γ ≫ φ ≫ m)
      (by rw [Category.assoc, Category.assoc, hm, ← Category.assoc φ, hφ, ← hγ, IsIso.inv_hom_id_assoc]) n (degree s m hm _ hn) (pull (inv m) _ y)
    change primeTrace ℓ d z (pull _ _ _) = _ at one
    rw [← pull_pull, ← pull_pull, pull_inv] at one
    change pull m _ (primeTrace ℓ d z (pull (inv γ) _ (pull φ _ y))) = _
    rw [one, map_smul, pull_inv]
  rw [← ((Chow.Leaves.prime κ' ℓ hℓ' d Z').1 z' hz').2.1 _ key, LinearMap.comp_apply, LinearMap.comp_apply, inv_pull]

theorem trace_pull {z : Z ⟶ Sp κ} {z' : Z' ⟶ Sp κ'} (γ : Z' ⟶ Z) [IsIso γ] (hz : Chow.IsPure d z) (hz' : Chow.IsPure d z')
    (hγ : γ ≫ z = z' ≫ s) (x : H ℓ Z (2 * d)) : Chow.trace ℓ d z' (pull γ _ x) = pull m _ (Chow.trace ℓ d z x) := by
  obtain ⟨_, pz, -⟩ := (st_sheets κ d Z).2 z hz
  obtain ⟨_, pz', -⟩ := (st_sheets κ' d Z').2 z' hz'
  have := Fintype.ofFinite (irreducibleComponents Z)
  have := Fintype.ofFinite (irreducibleComponents Z')
  rw [Chow.trace, Chow.trace, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Fintype.sum_equiv (components γ.homeomorph) _ _ fun C => ?_
  obtain ⟨ε, _, hε⟩ := Chow.Natural.exists_iso γ C (components γ.homeomorph C) rfl
  change primeTrace ℓ d _ (pull _ _ (pull _ _ x)) = pull m _ (primeTrace ℓ d _ (pull _ _ x))
  rw [pull_pull, ← hε, ← pull_pull]
  exact primeTrace_pull hℓ hℓ' s m hm ε (pz _) (pz' C) (by rw [reassoc_of% hε, hγ, Category.assoc]) _

end

variable (J : Qb ≃+* κ)

variable (ℓ d) in
theorem exists_line : ∃ μ : H ℓ (Space Qb d) (2 * d) →ₗ[ℚ_[ℓ]] H ℓ (Space κ d) (2 * d), Function.Injective μ ∧
    (∀ {Z Z' : Scheme.{0}} {z : Z ⟶ Sp Qb} {z' : Z' ⟶ Sp κ} (γ : Z' ⟶ Z) [IsIso γ], Chow.IsPure d z → Chow.IsPure d z' → γ ≫ z = z' ≫ spectrumMap₂ J.toRingHom →
      ∀ x, Chow.trace ℓ d z' (pull γ _ x) = μ (Chow.trace ℓ d z x)) ∧
    ∀ {Z : Scheme.{0}} {z : Z ⟶ Sp κ}, Chow.IsPure d z → ∀ x, Chow.trace ℓ d z x = μ (Chow.trace ℓ d (z ≫ spectrumMap₂ J.toRingHom) x) := by
  have := Field.Geometry.isIso J
  obtain ⟨m, hm, -⟩ := Space.exists_isPullback J.toRingHom d
  have : IsIso m := hm.isIso_fst_of_isIso (Field.Geometry.isIso J)
  have hℓ : (ℓ : Qb) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  have hℓ' : (ℓ : κ) ≠ 0 := fun h => hℓ (J.injective (by rw [map_natCast, h, map_zero]))
  refine ⟨pull m _, Function.LeftInverse.injective (inv_pull m _), fun γ _ hz hz' hγ x => trace_pull hℓ hℓ' _ m hm.w γ hz hz' hγ x, fun hz x => ?_⟩
  rw [← trace_pull hℓ hℓ' _ m hm.w (𝟙 _) (isPure_comp J hz) hz (Category.id_comp _), pull_id]

variable {f : X ⟶ Sp κ} (hf : IsVariety d f) {b : Z ⟶ X}
include J hf

theorem nondegenerate {i j : ℕ} (h : i + j = 2 * d) (x : H ℓ X i) (hx : ∀ y, Chow.trace ℓ d f (adicCupProduct _ h x y) = 0) : x = 0 := by
  obtain ⟨μ, inj, -, nat⟩ := exists_line ℓ d J
  exact (Chow.Leaves.duality ℓ d X _ (Field.Geometry.variety J hf)).2.1 i j h x fun y => inj (by rw [← nat (isPure hf), hx, map_zero])

theorem isGysin_comp (hb : Chow.IsPure d (b ≫ f)) {i : ℕ} (G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ X i) : IsGysin d f b G ↔ IsGysin d (f ≫ spectrumMap₂ J.toRingHom) b G := by
  obtain ⟨μ, inj, -, nat⟩ := exists_line ℓ d J
  refine forall₄_congr fun j h x y => ?_
  rw [nat (isPure hf), nat hb, inj.eq_iff, Category.assoc]

theorem gysin_comp (hb : Chow.IsPure d (b ≫ f)) (i : ℕ) : gysin ℓ d f b i = gysin ℓ d (f ≫ spectrumMap₂ J.toRingHom) b i :=
  congrArg Classical.epsilon (funext fun G => propext (isGysin_comp J hf hb G))

theorem isGysin_iff (hb : Chow.IsPure d (b ≫ f)) {i : ℕ} (G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ X i) : IsGysin d f b G ↔ G = gysin ℓ d f b i := by
  rw [isGysin_comp J hf hb, gysin_comp J hf hb]
  exact Chow.isGysin_iff Chow.Leaves.duality (Field.Geometry.variety J hf) b i G

open Chow Chow.Leaves in
theorem gysin_etale (hb : IsVariety d (b ≫ f)) (finite : IsFinite b) (etale : Etale b) (i : ℕ) : gysin ℓ d f b i = (EtaleCohomologyTheory.W ℓ).tr b i :=
  (gysin_comp J hf (isPure hb) i).trans (st_finiteEtale st_cup st_sheets hyper prime Leaves.duality proj st_degreeAt graph ℓ d X Z _ b (Field.Geometry.variety J hf)
    (Category.assoc b f _ ▸ Field.Geometry.variety J hb) finite etale i)

variable (hb : Chow.IsPure d (b ≫ f)) {f' : X' ⟶ Sp Qb} (hf' : IsVariety d f') {b' : Z' ⟶ X'} (hb' : Chow.IsPure d (b' ≫ f'))
  (γ : X ⟶ X') [IsIso γ] (δ : Z ⟶ Z') [IsIso δ] (hγ : γ ≫ f' = f ≫ spectrumMap₂ J.toRingHom) (hδ : δ ≫ b' = b ≫ γ)
include hb hf' hb' hγ hδ

theorem gysin_pull (i : ℕ) (x : H ℓ Z' i) : gysin ℓ d f b i (pull δ i x) = pull γ i (gysin ℓ d f' b' i x) := by
  obtain ⟨μ, -, nat, -⟩ := exists_line ℓ d J
  have natX := nat γ (isPure hf') (isPure hf) hγ
  have natZ := nat δ hb' hb (by rw [reassoc_of% hδ, hγ, Category.assoc])
  have one : IsGysin d f' b' (gysin ℓ d f' b' i) := (Chow.isGysin_iff Chow.Leaves.duality hf' b' i _).2 rfl
  have two : IsGysin d f b (pull γ i ∘ₗ gysin ℓ d f' b' i ∘ₗ pull (inv δ) i) := fun j h u v => by
    obtain ⟨u, rfl⟩ : ∃ u', u = pull δ i u' := ⟨_, (pull_inv δ i u).symm⟩
    obtain ⟨v, rfl⟩ : ∃ v', v = pull γ j v' := ⟨_, (pull_inv γ j v).symm⟩
    have swap : pull b j (pull γ j v) = pull δ j (pull b' j v) := by rw [pull_pull, pull_pull, hδ]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, inv_pull, ← (st_cup ℓ).pull_cup, natX, one j h, ← natZ, (st_cup ℓ).pull_cup]
    exact congrArg (fun w => Chow.trace ℓ d (b ≫ f) (adicCupProduct _ h (pull δ i u) w)) swap.symm
  refine (LinearMap.congr_fun ((isGysin_iff J hf hb _).1 two).symm _).trans ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, inv_pull]

theorem carries_act {a : Z ⟶ X} {a' : Z' ⟶ X'} (ha : δ ≫ a' = a ≫ γ) {i : ℕ} {e : H ℓ X' i ≃ₗ[ℚ_[ℓ]] H ℓ X i} (he : ∀ x, e x = pull γ i x) :
    Carries e (gysin ℓ d f b i ∘ₗ pull a i) (gysin ℓ d f' b' i ∘ₗ pull a' i) := fun x => by
  rw [he, he, LinearMap.comp_apply, LinearMap.comp_apply, ← gysin_pull J hf hb hf' hb' γ δ hγ hδ, pull_pull a γ, pull_pull δ a', ha]

end

attribute [local irreducible] EtaleCohomologyTheory.W gysin

variable {F : Type} [Field F] {k : Fld} {σ : k ≃+* F} {J : Qb ≃+* AlgebraicClosure F} (hJ : ∀ a, J (algebraMap k _ a) = algebraMap F _ (σ a))
  {X : Scheme.{0}} {d : ℕ} {f : X ⟶ Spec (.of F)}

variable (σ) in
def model (c : Correspondence d f) : Chow.Correspondence d (f ≫ spectrumMap₂ σ.toRingHom) :=
  ⟨c.Z, c.g ≫ spectrumMap₂ σ.toRingHom, c.a, c.b, by rw [← c.ha, Category.assoc], by rw [← c.hb, Category.assoc], isPure_comp σ c.pure⟩

theorem variety_fibre (hf : IsVariety d f) : IsVariety d (fibre f) := hf.baseChange (IsPullback.of_hasPullback f (spectrumMap₂ (algebraMap F (AlgebraicClosure F))))

variable (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

include hJ in
theorem exists_equiv (hf : IsVariety d f) : ∃ e : Projector.Cohomology (f ≫ spectrumMap₂ σ.toRingHom) ℓ i ≃ₗ[ℚ_[ℓ]] Rest.Proj.Cohomology f ℓ i,
    (∀ g g', (∀ z, g' (J z) = J (g z)) → Carries e (Rest.Proj.galois f ℓ i g') (Projector.galois _ ℓ i g)) ∧
    ∀ c : Correspondence d f, Carries e (c.act ℓ i) ((model σ c).act ℓ i) := by
  obtain ⟨e, he⟩ := exists_pull ℓ (Rest.Proj.fibre hJ f).hom i
  refine ⟨e, fun g g' h => ?_, fun c => ?_⟩
  · rw [Rest.Proj.galois, Projector.galois]
    exact carries_pull he (Rest.Proj.fibre_gal hJ h)
  · have ha : c.a ≫ f ≫ spectrumMap₂ σ.toRingHom = c.g ≫ spectrumMap₂ σ.toRingHom := (model σ c).ha
    have hb : c.b ≫ f ≫ spectrumMap₂ σ.toRingHom = c.g ≫ spectrumMap₂ σ.toRingHom := (model σ c).hb
    have key := carries_act J (variety_fibre hf) (isPure_map _ c.hb c.pure)
      ((Field.Geometry.variety σ hf).baseChange (IsPullback.of_hasPullback _ (spectrumMap₂ (algebraMap k Qb)))) (isPure_map _ hb (isPure_comp σ c.pure))
      (Rest.Proj.fibre hJ f).hom (Rest.Proj.fibre hJ c.g).hom (Rest.Proj.fibre_snd hJ) (Rest.Proj.fibre_map hJ c.hb hb) (Rest.Proj.fibre_map hJ c.ha ha) he
    rw [Correspondence.act, Chow.Correspondence.act]
    exact key

variable (J) in
include J in
theorem act_etale (hf : IsVariety d f) (c : Rest.Proj.Correspondence d f) (h : Chow.IsPure d c.g) :
    Correspondence.act ℓ i ⟨c.C, c.g, c.c₁, c.c₂, c.h₁, c.h₂, h⟩ = c.act ℓ i := by
  have square := UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_isPullback (φ := algebraMap F (AlgebraicClosure F)) c.c₂ c.h₂
  have key := gysin_etale (ℓ := ℓ) J (variety_fibre hf) (b := bcMap (algebraMap F (AlgebraicClosure F)) c.c₂ c.h₂) (by rw [map_snd]; exact variety_fibre c.variety)
    (MorphismProperty.of_isPullback square c.finite) (MorphismProperty.of_isPullback square c.etale) i
  rw [Correspondence.act, Rest.Proj.Correspondence.act, ← key]

include hJ in
theorem move (hf : IsVariety d f) {θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)} (hθ : ∀ g z, θ g (J z) = J (g z)) {E : Type} [Field E] (p : Correspondence d f →₀ E)
    (j : E →+* PadicAlgCl ℓ) :
    (IsIdempotentElem (Rest.Proj.combination (Correspondence.act ℓ i) p j) ↔
      IsIdempotentElem (Projector.combination (Chow.Correspondence.act ℓ i) (p.mapDomain (model σ)) j)) ∧
    ∀ (n : ℕ) (T : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), Rest.Proj.IsImage (Rest.Proj.combination (Correspondence.act ℓ i) p j) T ↔
      Projector.IsImage (Projector.combination (Chow.Correspondence.act ℓ i) (p.mapDomain (model σ)) j) (T.comp θ.toMonoidHom) := by
  obtain ⟨e, gal, act⟩ := exists_equiv hJ ℓ i hf
  have h := Rest.Proj.carries_sum (PadicAlgCl ℓ) act p j
  exact ⟨⟨h.symm.idempotent, h.idempotent⟩, fun n T => ⟨h.symm.image (θ := θ) (fun g => ((gal g _ (hθ g)).baseChange _).symm) fun _ => rfl,
    h.image (θ := θ.symm) (fun g => (gal _ g fun z => by rw [← hθ, θ.apply_symm_apply]).baseChange _) fun g => congrArg T (θ.apply_symm_apply g).symm⟩⟩

theorem exists_sum {θ} (t : Field.IsChart σ θ) (hf : IsVariety d f) {E : Type} [Field E] (p : Correspondence d f →₀ E) :
    ∃ (f' : X ⟶ Spec (.of k)) (p' : Chow.Correspondence d f' →₀ E), (∀ (ℓ : ℕ) [Fact ℓ.Prime] (j),
      (IsIdempotentElem (Rest.Proj.combination (Correspondence.act ℓ i) p j) ↔ IsIdempotentElem (Projector.combination (Chow.Correspondence.act ℓ i) p' j)) ∧
      ∀ (n : ℕ) (T : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), Rest.Proj.IsImage (Rest.Proj.combination (Correspondence.act ℓ i) p j) T ↔
        Projector.IsImage (Projector.combination (Chow.Correspondence.act ℓ i) p' j) (T.comp θ.toMonoidHom)) ∧ IsVariety d f' := by
  obtain ⟨J, hJ, hθ⟩ := t
  exact ⟨_, p.mapDomain (model σ), fun ℓ _ j => move hJ ℓ i hf hθ p j, Field.Geometry.variety σ hf⟩

set_option backward.isDefEq.respectTransparency false in
theorem traces [NumberField k] {θ} (t : Field.IsChart σ θ) (hf : IsVariety d f) (c : Correspondence d f) : ∃ a : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    Module.Finite ℚ_[ℓ] (Rest.Proj.Cohomology f ℓ i) ∧ (∀ g, Commute (c.act ℓ i) (Rest.Proj.galois f ℓ i g)) ∧ LinearMap.trace ℚ_[ℓ] _ (c.act ℓ i) = a := by
  obtain ⟨J, hJ, hθ⟩ := t
  obtain ⟨x, h⟩ := (Chow.result.2.2.2.2.1 k X _ d (Field.Geometry.variety σ hf) (model σ c) i).1
  refine ⟨x, fun ℓ _ => ?_⟩
  obtain ⟨e, gal, act⟩ := exists_equiv hJ ℓ i hf
  obtain ⟨finite, comm, eq⟩ := h ℓ
  refine ⟨.equiv e, fun g => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := θ.surjective g
    exact (act c).commute (gal g _ (hθ g)) (comm g)
  · rw [(act c).conj, LinearMap.trace_conj', eq]

end Cycles

attribute [local irreducible] EtaleCohomologyTheory.W gysin

theorem duality : ∀ (F : Type) [Field F] [NumberField F], Duality F := by
  intro F _ _ X f d hf
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  obtain ⟨θ, t⟩ := (Field.st_galois F k σ).2.2.2.1
  obtain ⟨J, -⟩ := id t
  have hf' := Cycles.variety_fibre hf
  refine ⟨hf', fun ℓ _ i j h x => Cycles.nondegenerate J hf' h x, fun c => ⟨((st_sheets F d c.Z).2 c.g c.pure).2.2.2 _ _, fun i => ?_⟩,
    fun Z e _ _ dim => Chow.isPure_of_dimension F d Z _ ?_ dim, fun c => ⟨isPure c.variety, fun ℓ _ i => Cycles.act_etale J ℓ i hf c _⟩⟩
  · obtain ⟨a, h⟩ := Cycles.traces i t hf c
    exact ⟨a, fun ℓ _ => ⟨Cycles.isGysin_iff J hf' (Cycles.isPure_map _ c.hb c.pure), h ℓ⟩⟩
  · obtain ⟨n, m, _, hm⟩ : Chow.IsProjective (pullback.fst f f ≫ f) := hf.square.2
    exact ⟨n, e ≫ m, inferInstance, by rw [Category.assoc, hm]⟩

theorem motives : ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Motives ε rec F := by
  rintro a ε rec L F _ _ X f d hf E _ _ p i m ⟨ℓ₀, prime, j₀, idem⟩
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  obtain ⟨θ, t⟩ := (Field.st_galois F k σ).2.2.2.1
  obtain ⟨f', p', same, hf'⟩ := Cycles.exists_sum i t hf p
  have idem' := (same ℓ₀ j₀).1.1 idem
  obtain ⟨n, P, h⟩ := Chow.result.2.2.2.2.2 k X f' d hf' E p' i m ⟨ℓ₀, prime, j₀, idem'⟩
  have key := Rest.Proj.transfer L (u := fun ℓ _ => Rest.Proj.combination (Correspondence.act ℓ i) p)
    (u' := fun ℓ _ => Projector.combination (Chow.Correspondence.act ℓ i) p') (ℓ₀ := ℓ₀) (j₀ := j₀) t h same idem
  exact ⟨n, _, key⟩

end MainClauses.ArithmeticGeometry.Complete
