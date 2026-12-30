import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj

namespace GroupSchemeLieAlgebra
section
variable {R S S' : Type} [CommRing R] [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']

def dualMap (a : S →ₐ[R] S') (c : S') : DualNumber S →+* DualNumber S' where
  toFun z := (a z.fst, c * a z.snd)
  map_one' := TrivSqZeroExt.ext (map_one a) (by change c * a 0 = 0; rw [map_zero, mul_zero])
  map_mul' x y := TrivSqZeroExt.ext (map_mul a _ _) (by
    rw [DualNumber.snd_mul]
    change c * a (x * y).snd = a x.fst * (c * a y.snd) + c * a x.snd * a y.fst
    rw [DualNumber.snd_mul, map_add, map_mul, map_mul]; ring)
  map_zero' := TrivSqZeroExt.ext (map_zero a) (by change c * a 0 = 0; rw [map_zero, mul_zero])
  map_add' x y := TrivSqZeroExt.ext (map_add a _ _) (by
    change c * a (x.snd + y.snd) = c * a x.snd + c * a y.snd
    rw [map_add, mul_add])

def specHom {A B : Type} [CommRing A] [CommRing B] {f : R →+* A} {g : R →+* B} (h : A →+* B) (e : h.comp f = g) : specAlongRingHom g ⟶ specAlongRingHom f :=
  Over.homMk (Spec.map (CommRingCat.ofHom h)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← e]; rfl)

def dualSpec (a : S →ₐ[R] S') (c : S') : specAlongRingHom (algebraMap R (DualNumber S')) ⟶ specAlongRingHom (algebraMap R (DualNumber S)) :=
  specHom (dualMap a c) (RingHom.ext fun r => TrivSqZeroExt.ext (a.commutes r) (by change c * a 0 = 0; rw [map_zero, mul_zero]))

def originSpec (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : specAlongRingHom (algebraMap R S) ⟶ specAlongRingHom (algebraMap R (DualNumber S)) :=
  specHom (TrivSqZeroExt.fstHom R S S).toRingHom (RingHom.ext fun _ => rfl)

variable {X : Over (Spec (.of R))} [GrpObj X] {Ω : Type} [AddCommGroup Ω] [Module R Ω] (𝔇 : LieData X Ω)

theorem i_natural (a : S →ₐ[R] S') (c : S') (l : Ω →ₗ[R] S) : 𝔇.i S' (c • (a.toLinearMap ∘ₗ l)) = dualSpec a c ≫ 𝔇.i S l :=
  Over.OverMorphism.ext (𝔇.natural S S' (dualMap a c) a c (fun _ => ⟨rfl, rfl⟩) l _ fun _ => rfl)

theorem mem_range (y : specAlongRingHom (algebraMap R (DualNumber S)) ⟶ X) : (∃ l, 𝔇.i S l = y) ↔ originSpec R S ≫ y = 1 :=
  (𝔇.range S y).trans ⟨fun h => Over.OverMorphism.ext h, fun h => congrArg (·.left) h⟩

theorem origin_i (l : Ω →ₗ[R] S) : originSpec R S ≫ 𝔇.i S l = 1 := (mem_range 𝔇 _).1 ⟨l, rfl⟩

theorem i_zero : 𝔇.i S 0 = 1 := by
  have h := i_natural 𝔇 (AlgHom.id R S) 0 0
  let u : specAlongRingHom (algebraMap R (DualNumber S)) ⟶ specAlongRingHom (algebraMap R S) := specHom (algebraMap S (DualNumber S)) (RingHom.ext fun _ => rfl)
  have e : dualSpec (AlgHom.id R S) 0 = u ≫ originSpec R S := Over.OverMorphism.ext (by
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun z => TrivSqZeroExt.ext rfl (zero_mul _)))
  rw [zero_smul, e, Category.assoc, origin_i, MonObj.comp_one] at h
  exact h

theorem linear_of_natural (F : ∀ (S : Type) [CommRing S] [Algebra R S], (specAlongRingHom (algebraMap R (DualNumber S)) ⟶ X) → (specAlongRingHom (algebraMap R (DualNumber S)) ⟶ X) →
      (specAlongRingHom (algebraMap R (DualNumber S)) ⟶ X))
    (hF : ∀ (S S' : Type) [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S'] (w : specAlongRingHom (algebraMap R (DualNumber S')) ⟶ specAlongRingHom (algebraMap R (DualNumber S))) (x y),
      F S' (w ≫ x) (w ≫ y) = w ≫ F S x y)
    (h0 : ∀ (S : Type) [CommRing S] [Algebra R S] (x y), originSpec R S ≫ x = 1 → originSpec R S ≫ y = 1 → originSpec R S ≫ F S x y = 1)
    (N : Type) [AddCommGroup N] [Module R N] (u v : Ω →ₗ[R] N) :
    ∃ q : Ω →ₗ[R] N, ∀ (S : Type) [CommRing S] [Algebra R S] (L : N →ₗ[R] S), 𝔇.i S (L ∘ₗ q) = F S (𝔇.i S (L ∘ₗ u)) (𝔇.i S (L ∘ₗ v)) := by
  letI : Module Rᵐᵒᵖ N := Module.compHom N ((RingHom.id R).fromOpposite mul_comm)
  haveI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  obtain ⟨m, hm⟩ := (mem_range 𝔇 _).2 (h0 (TrivSqZeroExt R N) _ _ (origin_i 𝔇 (TrivSqZeroExt.inrHom R N ∘ₗ u)) (origin_i 𝔇 (TrivSqZeroExt.inrHom R N ∘ₗ v)))
  refine ⟨TrivSqZeroExt.sndHom R N ∘ₗ m, fun S _ _ L => ?_⟩
  obtain ⟨l, hl⟩ := (mem_range 𝔇 _).2 (h0 S _ _ (origin_i 𝔇 (L ∘ₗ u)) (origin_i 𝔇 (L ∘ₗ v)))
  let L' : N →ₗ[R] DualNumber S := (TrivSqZeroExt.inrHom S S).restrictScalars R ∘ₗ L
  let a : TrivSqZeroExt R N →ₐ[R] DualNumber S := TrivSqZeroExt.liftEquivOfComm ⟨L', fun x y => TrivSqZeroExt.inr_mul_inr S (L x) (L y)⟩
  have ha : ∀ z, (a z).snd = L z.snd := fun z => by
    simp [a, L', TrivSqZeroExt.liftEquivOfComm_apply, TrivSqZeroExt.lift_def, TrivSqZeroExt.algebraMap_eq_inl']
  have ha' : ∀ x, a (TrivSqZeroExt.inr x) = TrivSqZeroExt.inr (L x) := fun z => by
    simp [a, L', TrivSqZeroExt.liftEquivOfComm_apply]
  let b : S →ₐ[R] DualNumber S := IsScalarTower.toAlgHom R S (DualNumber S)
  have hb : ∀ s, (DualNumber.eps : DualNumber S) * b s = TrivSqZeroExt.inr s := fun s => by
    change DualNumber.eps * TrivSqZeroExt.inl s = _
    ext <;> simp
  have key : ∀ t : Ω →ₗ[R] N, dualSpec a 1 ≫ 𝔇.i _ (TrivSqZeroExt.inrHom R N ∘ₗ t) = dualSpec b DualNumber.eps ≫ 𝔇.i S (L ∘ₗ t) := fun t => by
    rw [← i_natural, ← i_natural]
    congr 1
    refine LinearMap.ext fun w => ?_
    change 1 * a (TrivSqZeroExt.inr (t w)) = DualNumber.eps * b (L (t w))
    rw [_root_.one_mul, ha', hb]
  have e : dualSpec a 1 ≫ 𝔇.i _ m = dualSpec b DualNumber.eps ≫ 𝔇.i S l := by
    rw [hm, hl, ← hF, ← hF, key, key]
  rw [← i_natural, ← i_natural] at e
  rw [← hl]
  congr 1
  refine LinearMap.ext fun w => ?_
  have e' : 1 * a (m w) = DualNumber.eps * b (l w) := LinearMap.congr_fun (𝔇.inj _ e) w
  rw [_root_.one_mul, hb] at e'
  exact (ha (m w)).symm.trans (congrArg TrivSqZeroExt.snd e')

theorem eq_of_comp {N : Type} [AddCommGroup N] [Module R N] (d d' : Ω →ₗ[R] N) (h : ∀ (S : Type) [CommRing S] [Algebra R S] (L : N →ₗ[R] S), L ∘ₗ d = L ∘ₗ d') : d = d' := by
  letI : Module Rᵐᵒᵖ N := Module.compHom N ((RingHom.id R).fromOpposite mul_comm)
  haveI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  exact LinearMap.ext fun w => congrArg TrivSqZeroExt.snd (LinearMap.congr_fun (h (TrivSqZeroExt R N) (TrivSqZeroExt.inrHom R N)) w)

theorem i_add (l l' : Ω →ₗ[R] S) : 𝔇.i S (l + l') = 𝔇.i S l * 𝔇.i S l' := by
  obtain ⟨q, hq⟩ := linear_of_natural 𝔇 (fun _ _ _ x y => x * y) (fun _ _ _ _ _ _ w x y => (MonObj.comp_mul w x y).symm)
    (fun _ _ _ x y hx hy => by rw [MonObj.comp_mul, hx, hy, _root_.mul_one]) (S × S) (LinearMap.inl R S S ∘ₗ l) (LinearMap.inr R S S ∘ₗ l')
  have h1 := hq S (LinearMap.fst R S S)
  have h2 := hq S (LinearMap.snd R S S)
  have h3 := hq S (LinearMap.fst R S S + LinearMap.snd R S S)
  simp only [← LinearMap.comp_assoc, LinearMap.add_comp, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr,
    LinearMap.id_comp, LinearMap.zero_comp, add_zero, zero_add, i_zero, _root_.mul_one, _root_.one_mul] at h1 h2 h3
  rw [← h3, 𝔇.inj S h1, 𝔇.inj S h2]

theorem exists_induces (Φ : X ⟶ X) (hΦ : ∀ T : Over (Spec (.of R)), (1 : T ⟶ X) ≫ Φ = 1) : ∃! d, 𝔇.Induces Φ d := by
  obtain ⟨q, hq⟩ := linear_of_natural 𝔇 (fun _ _ _ x _ => x ≫ Φ) (fun _ _ _ _ _ _ w x _ => Category.assoc w x Φ)
    (fun _ _ _ x _ hx _ => by rw [← Category.assoc, hx, hΦ]) Ω LinearMap.id LinearMap.id
  exact ⟨q, hq, fun d hd => eq_of_comp d q fun S _ _ L => 𝔇.inj S ((hd S L).trans (hq S L).symm)⟩
end

section base
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : ℕ}

@[reducible] def algebraAlong (U : Type) [CommRing U] [Algebra S U] : Algebra R U := ((algebraMap S U).comp f).toAlgebra

def restrict (U : Type) [CommRing U] [Algebra S U] (l : (Fin g → S) →ₗ[S] U) : letI := algebraAlong f U; (Fin g → R) →ₗ[R] U :=
  letI := algebraAlong f U
  { toFun := fun x => l (f ∘ x)
    map_add' := fun x y => by rw [← map_add]; congr 1; funext j; exact map_add f _ _
    map_smul' := fun r x => by
      change _ = algebraMap S U (f r) * l (f ∘ x)
      rw [← Algebra.smul_def, ← map_smul]; congr 1; funext j; exact map_mul f _ _ }

theorem comp_single (j : Fin g) : f ∘ (Pi.single j 1 : Fin g → R) = Pi.single j 1 := by
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

theorem restrict_bijective (U : Type) [CommRing U] [Algebra S U] : Function.Bijective (restrict f (g := g) U) := by
  letI := algebraAlong f U
  refine ⟨fun l l' h => (Pi.basisFun S (Fin g)).ext fun j => ?_, fun m => ⟨(Pi.basisFun S (Fin g)).constr S fun j => m (Pi.single j 1), (Pi.basisFun R (Fin g)).ext fun j => ?_⟩⟩
  · have : l (f ∘ Pi.single j 1) = l' (f ∘ Pi.single j 1) := LinearMap.congr_fun h (Pi.single j 1)
    rwa [comp_single, ← Pi.basisFun_apply] at this
  · rw [Pi.basisFun_apply]
    change (Pi.basisFun S (Fin g)).constr S _ (f ∘ Pi.single j 1) = _
    rw [comp_single, ← Pi.basisFun_apply, Module.Basis.constr_basis]
end base
end GroupSchemeLieAlgebra
open GroupSchemeLieAlgebra

theorem lie_add : St_lie_add := fun _ _ _ _ _ _ _ 𝔇 =>
  ⟨fun _ _ _ => i_add 𝔇, fun Φ _ => exists_induces 𝔇 Φ fun _ => MonObj.one_comp Φ⟩

theorem lie_base : St_lie_base := by
  intro R S _ _ f X _ Y _ pr g 𝔇 h
  have hs : ∀ (U : Type) [CommRing U] (k : S →+* U), Spec.map (CommRingCat.ofHom (k.comp f)) = Spec.map (CommRingCat.ofHom k) ≫ Spec.map (CommRingCat.ofHom f) :=
    fun U _ k => Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom k)
  have up : ∀ (U : Type) [CommRing U] [Algebra S U] (l : (Fin g → S) →ₗ[S] U), ∃ y : specAlongRingHom (algebraMap S (DualNumber U)) ⟶ Y,
      y.left ≫ pr = (letI := algebraAlong f U; (𝔇.i U (restrict f U l)).left) := fun U _ _ l => by
    letI := algebraAlong f U
    exact h.exists_up _ _ ((Over.w (𝔇.i U (restrict f U l))).trans (hs _ (algebraMap S (DualNumber U))))
  choose i hi using up
  have one : ∀ (U : Type) [CommRing U] [Algebra S U], (1 : specAlongRingHom (algebraMap S U) ⟶ Y).left ≫ pr = (1 : specAlongRingHom ((algebraMap S U).comp f) ⟶ X).left := fun U _ _ =>
    (h.one_left (specAlongRingHom (algebraMap S U)) (specAlongRingHom ((algebraMap S U).comp f)) (𝟙 _) ((Category.id_comp _).trans (hs U _))).symm.trans (Category.id_comp _)
  refine ⟨⟨i, fun U _ _ l l' e => ?_, fun U _ _ y => ?_, fun U U' _ _ _ _ k a c hk l l' hl => ?_⟩, fun Φ φ D hφ hD U _ _ l => h.hom_ext ?_⟩
  · letI := algebraAlong f U
    exact (restrict_bijective f U).1 (𝔇.inj U (Over.OverMorphism.ext ((hi U l).symm.trans (e ▸ hi U l'))))
  · letI := algebraAlong f U
    let y' : specAlongRingHom (algebraMap R (DualNumber U)) ⟶ X := Over.homMk (y.left ≫ pr) ((Over.w (h.down y)).trans (hs _ (algebraMap S (DualNumber U))).symm)
    have e1 : y ∈ Set.range (i U) ↔ y' ∈ Set.range (𝔇.i U) := by
      refine ⟨fun ⟨l, e⟩ => ⟨restrict f U l, Over.OverMorphism.ext ((hi U l).symm.trans (e ▸ rfl))⟩, fun ⟨m, e⟩ => ?_⟩
      obtain ⟨l, rfl⟩ := (restrict_bijective f U).2 m
      exact ⟨l, h.hom_ext ((hi U l).trans (congrArg (·.left) e))⟩
    refine e1.trans ((𝔇.range U y').trans ⟨fun e => ?_, fun e => ?_⟩)
    · exact congrArg (·.left) (h.hom_ext (x := originSpec S U ≫ y) (y := 1) (((Category.assoc _ _ _).trans e).trans (one U).symm))
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pr) e)).trans (one U)
  · letI := algebraAlong f U
    letI := algebraAlong f U'
    let a' : U →ₐ[R] U' := { a.toRingHom with commutes' := fun r => a.commutes (f r) }
    have e := 𝔇.natural U U' k a' c hk (restrict f U l) (restrict f U' l') fun w => hl _
    have hk' : k.comp (algebraMap S (DualNumber U)) = algebraMap S (DualNumber U') := RingHom.ext fun s =>
      TrivSqZeroExt.ext ((hk _).1.trans (a.commutes s)) ((hk _).2.trans (by change c * a 0 = 0; rw [map_zero, mul_zero]))
    refine congrArg (·.left) (h.hom_ext (x := i U' l') (y := specHom k hk' ≫ i U l) ?_)
    exact ((hi U' l').trans e).trans ((congrArg (_ ≫ ·) (hi U l).symm).trans (Category.assoc _ _ _).symm)
  · letI := algebraAlong f U
    have e : restrict f U (l ∘ₗ Matrix.toLin' (D.map f)) = restrict f U l ∘ₗ Matrix.toLin' D := LinearMap.ext fun x => by
      change l ((D.map f).mulVec (f ∘ x)) = l (f ∘ D.mulVec x)
      congr 1
      funext j
      exact (RingHom.map_mulVec f D x j).symm
    change (i U _).left ≫ pr = ((i U l).left ≫ φ.left) ≫ pr
    rw [hi, e, hD U, Category.assoc, hφ, ← Category.assoc, hi]
    rfl

end MainClauses.AbelianCuspForms
