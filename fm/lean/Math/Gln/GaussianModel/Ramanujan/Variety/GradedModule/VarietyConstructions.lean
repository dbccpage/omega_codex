import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GordanLemma

noncomputable section
namespace RamanujanBound.Variety
variable {k k' : Type} [CommRing k] [CommRing k'] (X : Variety k) {Y : Variety k'} {G σ : Type} [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G]

@[instance_reducible] def withIrr (J : Ideal X.A) [h : X.Homog J] (fg : J.FG) : Variety k where
  G := X.G
  A := X.A
  deg := X.deg
  irr := J
  irr_fg := fg
  irr_homog := h.out

section
variable (J : Ideal X.A) [X.Homog J] (fg : J.FG)

instance (I : Ideal X.A) [h : X.Homog I] : (X.withIrr J fg).Homog I := ⟨h.out⟩

@[simps] def openMap (h : J ≤ X.irr.radical) : Map (X.withIrr J fg) X := ⟨.id X.A, .id X.G, id, h.trans (Ideal.radical_mono (Ideal.map_id X.irr).ge)⟩

instance (h) : (X.openMap J fg h).Linear := ⟨fun _ => rfl⟩
end

omit [IsAddTorsionFree G] in
theorem regrade_graded (e : X.G →+ G) : let deg l := ⨆ g : {g // e g = l}, X.deg g; SetLike.GradedMonoid deg ∧ DirectSum.IsInternal deg := by
  intro deg
  have le {g l} (h : e g = l) : X.deg g ≤ deg l := le_iSup (fun g : {g // e g = l} => X.deg g) ⟨g, h⟩
  refine ⟨{ one_mem := le (map_zero e) X.one_mem, mul_mem := fun g h a b ha hb => ?_ },
    isInternal_of_proj (top_le_iff.1 (X.O.iSup_deg.ge.trans (iSup_mono' fun g => ⟨_, le rfl⟩))) fun l => ?_⟩
  · suffices deg g * deg h ≤ deg (g + h) from this (Submodule.mul_mem_mul ha hb)
    rw [Submodule.iSup_mul]
    refine iSup_le fun i => (Submodule.mul_iSup ..).trans_le (iSup_le fun j => Submodule.mul_le.2 fun a ha b hb => ?_)
    exact le (by rw [map_add, i.2, j.2]) (X.mul_mem ha hb rfl)
  · refine (X.O.exists_addHom fun g => if e g = l then .id X.A else 0).imp fun v hv h a ha => ?_
    induction ha using Submodule.iSup_induction' with
    | mem g a ha => rw [hv ha, g.2]; split_ifs <;> rfl
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, ite_add_zero]

@[instance_reducible] def regrade (e : X.G →+ G) : Variety k where
  G := G
  A := X.A
  deg l := ⨆ g : {g // e g = l}, X.deg g
  graded := gradedOf (X.regrade_graded e)
  irr := X.irr
  irr_fg := X.irr_fg
  irr_homog := Ideal.map_id X.irr ▸ X.isHomogeneous_map (.id _) e fun g _ => Submodule.mem_iSup_of_mem (p := fun l : {l // e l = e g} => X.deg l) ⟨g, rfl⟩

section
variable (e : X.G →+ G) {g : X.G}

theorem mem_regrade {a : X.A} (h : a ∈ X.deg g) : a ∈ (X.regrade e).deg (e g) :=
  Submodule.mem_iSup_of_mem (p := fun l : {l // e l = e g} => X.deg l) ⟨g, rfl⟩ h

theorem regrade_deg (i : Function.Injective e) (g : X.G) : (X.regrade e).deg (e g) = X.deg g :=
  le_antisymm (iSup_le fun l => (congrArg X.deg (i l.2)).le) fun _ => X.mem_regrade e

theorem regrade_deg_eq_bot {l : G} (h : ∀ g, e g ≠ l) : (X.regrade e).deg l = ⊥ := iSup_eq_bot.2 fun g => (h g g.2).elim

@[simps] def regradeMap : Map (X.regrade e) X := ⟨.id X.A, e, X.mem_regrade e, (Map.id X).irr_le⟩

instance : (X.regradeMap e).Linear := ⟨fun _ => rfl⟩
end

theorem monomial_mem_iInf (w : σ → X.G) {g l : X.G} {a : X.A} (h : a ∈ X.deg g) (d : σ →₀ ℕ) (e : g + Finsupp.weight w d = l) :
    MvPolynomial.monomial d a ∈ ⨅ d, (X.deg (l - Finsupp.weight w d)).comap ((MvPolynomial.lcoeff X.A d).restrictScalars k) :=
  (Submodule.mem_iInf _).2 fun c => by classical obtain rfl | n := eq_or_ne d c <;> simp [← e, MvPolynomial.coeff_monomial, *, -e]

theorem poly_graded (w : σ → X.G) : let deg g := ⨅ d, (X.deg (g - Finsupp.weight w d)).comap ((MvPolynomial.lcoeff X.A d).restrictScalars k)
    SetLike.GradedMonoid deg ∧ DirectSum.IsInternal deg := by
  classical
  refine ⟨{ one_mem := X.monomial_mem_iInf w X.one_mem 0 (by simp), mul_mem := fun g h p q hp hq => ?_ }, X.isInternal_of_maps (fun S e p => ?_)
    fun p e => MvPolynomial.ext _ _ fun d => e X.O (MvPolynomial.lcoeff X.A d).toAddMonoidHom (-Finsupp.weight w d) (by simp +contextual [← sub_eq_add_neg])⟩
  · simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_restrictScalars, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_mul] at hp hq ⊢
    exact fun d => sum_mem fun c hc => X.mul_mem (hp _) (hq _) (by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hc, map_add]; abel)
  · exact p.induction_on' (fun d => X.O.induction (fun _ _ h => e _ _ (X.monomial_mem_iInf w h d rfl)) (by simp +contextual [add_mem])) fun _ _ => add_mem

open MvPolynomial in
@[instance_reducible] def poly (w : σ → X.G) : Variety k where
  G := X.G
  A := MvPolynomial σ X.A
  deg g := ⨅ d, (X.deg (g - Finsupp.weight w d)).comap ((lcoeff X.A d).restrictScalars k)
  graded := gradedOf (X.poly_graded w)
  irr := X.irr.map C
  irr_fg := X.irr_fg.map _
  irr_homog := X.isHomogeneous_map _ id fun _ _ h => X.monomial_mem_iInf w h 0 (by simp)

section
variable (w : σ → X.G) {g : X.G}

theorem mem_poly {p : MvPolynomial σ X.A} : p ∈ (X.poly w).deg g ↔ ∀ d, p.coeff d ∈ X.deg (g - Finsupp.weight w d) := Submodule.mem_iInf _

theorem monomial_mem {a : X.A} (h : a ∈ X.deg g) (d : σ →₀ ℕ) : MvPolynomial.monomial d a ∈ (X.poly w).deg (g + Finsupp.weight w d : X.G) :=
  X.monomial_mem_iInf w h d rfl

@[simps] def polyMap : Map (X.poly w) X := ⟨MvPolynomial.C, .id X.G, fun h => X.monomial_mem_iInf w h 0 (by simp), Ideal.le_radical⟩

instance : (X.polyMap w).Linear := ⟨fun _ => rfl⟩

@[simps] def polyVar (s : σ) : (X.poly w).Form := ⟨w s, MvPolynomial.X s, X.monomial_mem_iInf w X.one_mem _ (by simp [Finsupp.weight_single])⟩

variable {X}

theorem Map.eval_mem (f : Map Y X) {v : σ → Y.A} (hv : ∀ s, v s ∈ Y.deg (f.deg (w s))) {p : MvPolynomial σ X.A} (h : p ∈ (X.poly w).deg g) :
    p.eval₂ f.ring v ∈ Y.deg (f.deg g) := by
  rw [MvPolynomial.eval₂_eq]
  exact sum_mem fun d _ => Y.mul_mem (f.map_mem ((X.mem_poly w).1 h d)) (SetLike.prod_pow_mem_graded Y.deg _ v d fun s _ => hv s) <| by
    simp [Finsupp.weight_apply, Finsupp.sum]

@[simps] def Map.toPoly (f : Map Y X) (v : σ → Y.A) (hv : ∀ s, v s ∈ Y.deg (f.deg (w s))) : Map Y (X.poly w) :=
  ⟨MvPolynomial.eval₂Hom f.ring v, f.deg, f.eval_mem w hv,
    f.irr_le.trans (Ideal.radical_mono ((Ideal.map_map ..).trans (congrArg (Ideal.map · X.irr) (MvPolynomial.eval₂Hom_comp_C f.ring v))).ge)⟩

instance [Algebra k k'] (f : Map Y X) [f.Linear] (v hv) : (f.toPoly w v hv).Linear :=
  ⟨fun c => (MvPolynomial.eval₂Hom_C f.ring v _).trans (Map.Linear.commutes c)⟩
end

@[instance_reducible] def subring (B : Subalgebra k X.A) (h : ∀ g, ∀ a ∈ B, X.O.proj g a ∈ B) : Variety k where
  G := X.G
  A := B
  deg g := (X.deg g).comap B.val.toLinearMap
  graded := gradedOf ⟨{ one_mem := X.one_mem, mul_mem := fun _ _ _ _ a b => X.mul_mem a b rfl }, X.isInternal_of_maps
    (fun T e a => by
      rw [← show ∑ g ∈ X.O.degrees a, ⟨_, h g a a.2⟩ = a from Subtype.ext (by simpa using X.O.sum_proj a)]
      exact sum_mem fun g _ => e g _ (X.O.proj_mem ..))
    fun _ e => Subtype.ext (e X.O B.val.toAddMonoidHom 0 (by simp))⟩
  irr := ⊤
  irr_fg := Ideal.fg_top _
  irr_homog _ _ _ := trivial

@[simps] def toSubring (B : Subalgebra k X.A) (h) : Map X (X.subring B h) :=
  ⟨B.val.toRingHom, .id X.G, id, le_top.trans ((Ideal.map_top _).ge.trans Ideal.le_radical)⟩

instance (B : Subalgebra k X.A) (h) : (X.toSubring B h).Linear := ⟨fun _ => rfl⟩

theorem proj_mem_adjoin {s : Set X.A} (h : ∀ a ∈ s, ∃ g, a ∈ X.deg g) : ∀ g, ∀ a ∈ Algebra.adjoin k s, X.O.proj g a ∈ Algebra.adjoin k s := by
  intro g
  change (Algebra.adjoin k s).toSubmodule ≤ (Algebra.adjoin k s).toSubmodule.comap (X.O.proj g)
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro a ha
  obtain ⟨l, hl⟩ := Submonoid.closure_le (S := SetLike.homogeneousSubmonoid X.deg) |>.2 h ha
  rw [SetLike.mem_coe, Submodule.mem_comap, X.O.proj_eq_ite hl]
  split_ifs
  exacts [Submodule.subset_span ha, zero_mem _]

theorem isInternal_range_lof {G : Type} [DecidableEq G] (V : G → Type) [∀ g, AddCommGroup (V g)] [∀ g, Module k (V g)] :
    DirectSum.IsInternal fun g => (DirectSum.lof k G V g).range := by
  refine isInternal_of_proj DFinsupp.iSup_range_lsingle fun g => ⟨(DirectSum.lof k G V g ∘ₗ DirectSum.component k G V g).toAddMonoidHom, ?_⟩
  rintro h _ ⟨v, rfl⟩
  obtain rfl | n := eq_or_ne h g <;> simp [DirectSum.component.of, *]

instance (e : G →+ X.G) : SetLike.GradedMonoid fun g => X.deg (e g) where
  one_mem := by simpa using X.one_mem
  mul_mem _ _ _ _ a b := X.mul_mem a b (map_add ..).symm

omit [IsAddTorsionFree G] in
theorem restrict_graded (e : G →+ X.G) : let deg g := (DirectSum.lof k G (fun g => X.deg (e g)) g).range
    SetLike.GradedMonoid deg ∧ DirectSum.IsInternal deg := by
  refine ⟨{ one_mem := ⟨⟨1, by simpa using X.one_mem⟩, rfl⟩, mul_mem := ?_ }, isInternal_range_lof fun g => X.deg (e g)⟩
  rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, (DirectSum.of_mul_of (A := fun g => X.deg (e g)) a b).symm⟩

@[instance_reducible] def restrict (e : G →+ X.G) : Variety k where
  G := G
  A := DirectSum G fun g => X.deg (e g)
  deg g := (DirectSum.lof k G (fun g => X.deg (e g)) g).range
  graded := gradedOf (X.restrict_graded e)
  irr := ⊤
  irr_fg := Ideal.fg_top _
  irr_homog _ _ _ := trivial

section
variable (e : G →+ X.G)

@[simps deg] def toRestrict : Map X (X.restrict e) :=
  ⟨(DirectSum.coeAlgHom fun g => X.deg (e g)).toRingHom, e,
    by rintro g _ ⟨a, rfl⟩; exact Set.mem_of_eq_of_mem (DirectSum.coeAlgHom_of (fun g => X.deg (e g)) g a) a.2, le_top.trans ((Ideal.map_top _).ge.trans Ideal.le_radical)⟩

instance : (X.toRestrict e).Linear := ⟨(DirectSum.coeAlgHom fun g => X.deg (e g)).commutes⟩

theorem bijOn_toRestrict (g : G) : Set.BijOn (X.toRestrict e).ring ((X.restrict e).deg g) (X.deg (e g)) := by
  have q (a) : (X.toRestrict e).ring (DirectSum.lof k G (fun g => X.deg (e g)) g a) = a := DirectSum.coeAlgHom_of (fun g => X.deg (e g)) g a
  refine ⟨fun _ => (X.toRestrict e).map_mem, ?_, fun a h => ⟨_, ⟨_, rfl⟩, q ⟨a, h⟩⟩⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
  rw [Subtype.ext ((q a).symm.trans (h.trans (q b)))]

instance [Algebra.FiniteType k X.A] [AddGroup.FG G] : Algebra.FiniteType k (X.restrict e).A :=
  (X.toRestrict e).finiteType_of_bijOn (X.bijOn_toRestrict e)

abbrev veronese [X.Projective] [AddGroup.FG G] : Variety k :=
  (X.restrict e).withIrr ((X.restrict e).core (X.irr.comap (X.toRestrict e).ring)) <|
    have := Projective.noetherian X; (Algebra.FiniteType.isNoetherianRing k (X.restrict e).A).noetherian _
end

namespace Map
variable {X} (f : Map Y X)

@[simps] def toWithIrr (J : Ideal X.A) [X.Homog J] (fg : J.FG) (h : Y.irr ≤ (J.map f.ring).radical) : Map Y (X.withIrr J fg) :=
  ⟨f.ring, f.deg, f.map_mem, h⟩

instance [Algebra k k'] [l : f.Linear] (J : Ideal X.A) [X.Homog J] (fg h) : (f.toWithIrr J fg h).Linear := ⟨l.commutes⟩

@[simps] def toRegrade (e : X.G →+ G) (d : G →+ Y.G) (h : ∀ g, d (e g) = f.deg g) : Map Y (X.regrade e) := ⟨f.ring, d, fun {l} _ ha =>
  iSup_le (a := (⟨(Y.deg (d l)).toAddSubmonoid.comap f.ring, fun c a ha => by
    simpa [Algebra.smul_def] using Y.mul_mem (f.map_mem (SetLike.algebraMap_mem_graded X.deg c)) ha rfl⟩ : Submodule k X.A))
    (fun g : {g // e g = l} => fun _ ha => by simpa [← h, g.2] using f.map_mem ha) ha, f.irr_le⟩

instance [Algebra k k'] [l : f.Linear] (e : X.G →+ G) (d h) : (f.toRegrade e d h).Linear := ⟨l.commutes⟩

@[simps] def toCut (I : Ideal X.A) [X.Homog I] (h : ∀ a ∈ I, f.ring a = 0) : Map Y (X.cut I) :=
  ⟨Ideal.Quotient.lift I f.ring h, f.deg, by rintro _ _ ⟨a, ha, rfl⟩; exact f.map_mem ha,
    f.irr_le.trans (Ideal.radical_mono (Ideal.map_map (Ideal.Quotient.mk I) (Ideal.Quotient.lift I f.ring h)).ge)⟩

instance [Algebra k k'] [l : f.Linear] (I : Ideal X.A) [X.Homog I] (h) : (f.toCut I h).Linear := ⟨l.commutes⟩
@[simp] theorem cutMap_toCut (I : Ideal X.A) [X.Homog I] (h) : (X.cutMap I).comp (f.toCut I h) = f := rfl

@[simps deg] def toExtend [Algebra k k'] [l : f.Linear] : Map Y (X.extend k') :=
  letI := Algebra.compHom Y.A (algebraMap k k')
  haveI : IsScalarTower k k' Y.A := .of_algebraMap_eq' rfl
  letI u := Algebra.TensorProduct.lift (Algebra.ofId k' Y.A) ⟨f.ring, l.commutes⟩ fun _ _ => .all ..
  ⟨u.toRingHom, f.deg, fun {g} _ h => ((Submodule.baseChange_eq_span ..).trans_le <| Submodule.span_le (p := (Y.deg (f.deg g)).comap u.toLinearMap) |>.2 <| by
      rintro _ ⟨a, ha, rfl⟩; simpa [u] using f.map_mem ha) h,
    f.irr_le.trans <| Ideal.radical_mono <| Ideal.map_le_iff_le_comap.2 fun a h =>
      Set.mem_of_eq_of_mem (show f.ring a = u (1 ⊗ₜ a) by simp [u]) (s := (X.extend k').irr.map u.toRingHom)
        (Ideal.mem_map_of_mem u.toRingHom (Ideal.mem_map_of_mem Algebra.TensorProduct.includeRight.toRingHom h))⟩

@[simp] theorem toExtend_tmul [Algebra k k'] [f.Linear] (c : k') (a : X.A) : f.toExtend.ring (c ⊗ₜ a) = c • f.ring a := (Algebra.smul_def ..).symm
instance [Algebra k k'] [f.Linear] : f.toExtend.Linear := ⟨fun c => (f.toExtend_tmul c 1).trans (by simp [Algebra.smul_def])⟩
@[simp] theorem extendMap_toExtend [Algebra k k'] [f.Linear] : (X.extendMap k').comp f.toExtend = f :=
  Map.ext (RingHom.ext fun a => (f.toExtend_tmul 1 a).trans (one_smul ..)) rfl

variable {Y X' Y' W : Variety k}

@[simp] theorem fst_pair (f : Map W X) (g : Map W Y) [f.Linear] [g.Linear] : (X.fst Y).comp (f.pair g) = f :=
  Map.ext (RingHom.ext (Algebra.TensorProduct.productMap_left_apply f.alg g.alg)) (f.deg.coprod_comp_inl g.deg)
@[simp] theorem snd_pair (f : Map W X) (g : Map W Y) [f.Linear] [g.Linear] : (X.snd Y).comp (f.pair g) = g :=
  Map.ext (RingHom.ext (Algebra.TensorProduct.productMap_right_apply f.alg g.alg)) (f.deg.coprod_comp_inr g.deg)

theorem prod_ext {W : Variety k'} {f g : Map W (X.prod Y)} (a : (X.fst Y).comp f = (X.fst Y).comp g) (b : (X.snd Y).comp f = (X.snd Y).comp g) :
    f = g := Map.ext (Algebra.TensorProduct.ringHom_ext congr(($a).ring) congr(($b).ring)) <|
  (AddMonoidHom.coprod_unique (M := X.G) (N := Y.G) f.deg).symm.trans <| .trans congr(($a).deg.coprod ($b).deg) (AddMonoidHom.coprod_unique (M := X.G) (N := Y.G) g.deg)

abbrev prodMap (f : Map X' X) (g : Map Y' Y) [f.Linear] [g.Linear] : Map (X'.prod Y') (X.prod Y) := (f.comp (X'.fst Y')).pair (g.comp (X'.snd Y'))

abbrev baseChange (f : Map Y X) [f.Linear] (K : Type) [CommRing K] [Algebra k K] : Map (Y.extend K) (X.extend K) := (f.comp (Y.extendMap K)).toExtend

end Map
end RamanujanBound.Variety
