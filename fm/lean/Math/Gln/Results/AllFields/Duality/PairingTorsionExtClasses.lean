import Gln.Results.AllFields.Duality.PairingChangeOfRings
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ModuleBaseChange

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Abelian Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed.Pair

section

variable {C C' : Type 1} [Category.{1} C] [Category.{1} C'] [Abelian C] [Abelian C'] [HasExt.{0} C] [HasExt.{0} C']
  {A A' A'' B B' B'' E E' : C} {i j k : ℕ}

def cj (a : A' ⟶ A) (x : Ext.{0} A B i) (c : B ⟶ B') : Ext.{0} A' B' i := ((Ext.mk₀ a).comp x (zero_add i)).comp (Ext.mk₀ c) (add_zero i)

theorem precomp_prePostComp (a' : A'' ⟶ A') (a : A' ⟶ A) (x : Ext.{0} A B i) (c : B ⟶ B') : (Ext.mk₀ a').comp (cj a x c) (zero_add i) = cj (a' ≫ a) x c := by
  rw [cj, cj, ← Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc]

theorem extPrePostcomp_comp_mk (a : A' ⟶ A) (x : Ext.{0} A B i) (c : B ⟶ B') (c' : B' ⟶ B'') : (cj a x c).comp (Ext.mk₀ c') (add_zero i) = cj a x (c ≫ c') := by
  rw [cj, cj, Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ c), Ext.mk₀_comp_mk₀]

theorem extPrePostcomp_of_comp_mk (a : A' ⟶ A) (x : Ext.{0} A B i) (c : B ⟶ B') (c' : B' ⟶ B'') : cj a (x.comp (Ext.mk₀ c) (add_zero i)) c' = cj a x (c ≫ c') := by
  rw [← extPrePostcomp_comp_mk, cj, cj, Ext.comp_assoc_of_third_deg_zero _ x]

theorem extPrePostcomp_extPrePostcomp (a' : A'' ⟶ A') (a : A' ⟶ A) (x : Ext.{0} A B i) (c : B ⟶ B') (c' : B' ⟶ B'') : cj a' (cj a x c) c' = cj (a' ≫ a) x (c ≫ c') := by
  rw [← extPrePostcomp_comp_mk, ← precomp_prePostComp, cj]

theorem prePostComp_id (x : Ext.{0} A B i) : cj (𝟙 A) x (𝟙 B) = x := by rw [cj, Ext.mk₀_id_comp, Ext.comp_mk₀_id]

theorem extPrePostcomp_add (a : A' ⟶ A) (x y : Ext.{0} A B i) (c : B ⟶ B') : cj a (x + y) c = cj a x c + cj a y c := by
  rw [cj, cj, cj, Ext.comp_add, Ext.add_comp]

theorem extPrePostcomp_comp (a : A' ⟶ A) (x : Ext.{0} A B i) (b : B ≅ B') (y : Ext.{0} B E j) (c : E ⟶ E') (h : i + j = k) :
    (cj a x b.hom).comp (cj b.inv y c) h = cj a (x.comp y h) c := by
  rw [cj, Ext.comp_assoc_of_second_deg_zero, precomp_prePostComp, Iso.hom_inv_id, cj, cj, Ext.mk₀_id_comp, ← Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc _ x y (zero_add i) h (by omega)]

theorem extPrePostcomp_bijective (a : A' ⟶ A) (c : B ⟶ B') [IsIso a] [IsIso c] (i : ℕ) : Bijective fun x : Ext.{0} A B i => cj a x c :=
  bijective_iff_has_inverse.2 ⟨fun x => cj (inv a) x (inv c), fun x => by simp only [extPrePostcomp_extPrePostcomp, IsIso.inv_hom_id, IsIso.hom_inv_id, prePostComp_id],
    fun x => by simp only [extPrePostcomp_extPrePostcomp, IsIso.inv_hom_id, IsIso.hom_inv_id, prePostComp_id]⟩

variable (F G : C ⥤ C') [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem mapExactFunctor_extPrePostcomp (a : A' ⟶ A) (x : Ext.{0} A B i) (c : B ⟶ B') :
    ((cj a x c).mapExactFunctor F : Ext.{0} _ _ i) = cj (F.map a) (x.mapExactFunctor F) (F.map c) := by
  rw [cj, cj, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]

variable {F G} in
theorem mapExactFunctor_eq_extPrePostcomp_of_iso (τ : F ≅ G) (x : Ext.{0} A B i) : (x.mapExactFunctor F : Ext.{0} _ _ i) = cj (τ.hom.app A) (x.mapExactFunctor G) (τ.inv.app B) := by
  rw [cj, ← Ext.mapExactFunctor_comp_mk₀_natTransApp, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app, Ext.comp_mk₀_id]

end

section

variable {Λ Λ' Λ'' : Type} [CommRing Λ] [CommRing Λ'] [CommRing Λ''] (σ : Λ →+* Λ') {X Y : Scheme.{0}} {O A A' B B' : Sh Λ X} {i : ℕ}

def Lin (e : Ext.{0} A B i) : Prop :=
  ∃ (A₀ B₀ : Sh Λ' X) (a : A ⟶ (restrictScalarsSheaf σ X).obj A₀) (b : (restrictScalarsSheaf σ X).obj B₀ ⟶ B) (v : Ext.{0} A₀ B₀ i), e = cj a (v.mapExactFunctor (restrictScalarsSheaf σ X)) b

variable {σ} {e : Ext.{0} A B i}

theorem Lin.cj (h : Lin σ e) (a : A' ⟶ A) (c : B ⟶ B') : Lin σ (cj a e c) := by
  obtain ⟨_, _, _, _, v, rfl⟩ := h
  exact ⟨_, _, _, _, v, extPrePostcomp_extPrePostcomp ..⟩

theorem Lin.pre (h : Lin σ e) (a : A' ⟶ A) : Lin σ ((Ext.mk₀ a).comp e (zero_add i)) := by
  obtain ⟨_, _, _, _, v, rfl⟩ := h
  exact ⟨_, _, _, _, v, precomp_prePostComp ..⟩

theorem Lin.post (h : Lin σ e) (c : B ⟶ B') : Lin σ (e.comp (Ext.mk₀ c) (add_zero i)) := by
  obtain ⟨_, _, _, _, v, rfl⟩ := h
  exact ⟨_, _, _, _, v, extPrePostcomp_comp_mk ..⟩

theorem Lin.pb (h : Lin σ e) (γ : Y ⟶ X) : Lin σ (e.mapExactFunctor (pb Λ γ)) := by
  obtain ⟨_, _, _, _, v, rfl⟩ := h
  rw [mapExactFunctor_extPrePostcomp]
  refine Lin.cj ⟨_, _, (pullbackRestrictScalarsIso σ γ).hom.app _, (pullbackRestrictScalarsIso σ γ).inv.app _, v.mapExactFunctor (EtaleCohomologyTheory.pb Λ' γ), ?_⟩ _ _
  have := mapExactFunctor_eq_extPrePostcomp_of_iso (pullbackRestrictScalarsIso σ γ) v
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at this
  exact this

theorem Lin.of_comp {σ' : Λ' →+* Λ''} (h : Lin (σ'.comp σ) e) : Lin σ e := by
  obtain ⟨_, _, _, _, v, rfl⟩ := h
  have (F : Sh Λ'' X) : IsIso ((restrictScalarsCompMap σ σ' (X := X)).app F) :=
    have : IsIso ((sheafToPresheaf _ _).map ((restrictScalarsCompMap σ σ' (X := X)).app F)) :=
      inferInstanceAs (IsIso (Functor.whiskerLeft F.obj (ModuleCat.restrictScalarsComp σ σ').hom))
    isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  have := NatIso.isIso_of_isIso_app (restrictScalarsCompMap σ σ' (X := X))
  let τ := asIso (restrictScalarsCompMap σ σ' (X := X))
  refine Lin.cj ⟨_, _, τ.hom.app _, τ.inv.app _, v.mapExactFunctor (restrictScalarsSheaf σ' X), ?_⟩ _ _
  have := mapExactFunctor_eq_extPrePostcomp_of_iso τ v
  rw [Ext.comp_mapExactFunctor] at this
  exact this

theorem Lin.normal (hσ : Surjective σ) (h : Lin σ e) {A₀ B₀ : Sh Λ' X} (α : (restrictScalarsSheaf σ X).obj A₀ ≅ A) (β : (restrictScalarsSheaf σ X).obj B₀ ≅ B) :
    ∃ v : Ext.{0} A₀ B₀ i, e = Pair.cj α.inv (v.mapExactFunctor (restrictScalarsSheaf σ X)) β.hom := by
  obtain ⟨_, _, a, b, v, rfl⟩ := h
  have := full X hσ
  refine ⟨Pair.cj ((restrictScalarsSheaf σ X).preimage (α.hom ≫ a)) v ((restrictScalarsSheaf σ X).preimage (b ≫ β.inv)), ?_⟩
  rw [mapExactFunctor_extPrePostcomp, extPrePostcomp_extPrePostcomp, Functor.map_preimage, Functor.map_preimage, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ} {X : Scheme.{0}} {O A B : Sh ℤ_[ℓ] X} {u : O ⟶ A} {i : ℕ}

variable (ℓ n) in
abbrev pr : ℤ_[ℓ] →+* ZMod (ℓ ^ n) := PadicInt.toZModPow n

theorem prime_pow_dvd_of_reduction_eq_zero (r : ℤ_[ℓ]) (h : pr ℓ n r = 0) : ((ℓ ^ n : ℕ) : ℤ_[ℓ]) ∣ r := by
  rw [Nat.cast_pow, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
  exact h

theorem pow_ne : ((ℓ ^ n : ℕ) : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)

theorem kill (F : Sh (ZMod (ℓ ^ n)) X) : ℓ ^ n • 𝟙 ((restrictScalarsSheaf (pr ℓ n) X).obj F) = 0 := by
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)), ZMod.natCast_self, zero_smul, Functor.map_zero]

theorem ess' (h : ℓ ^ n • 𝟙 B = 0) : ∃ F, Nonempty ((restrictScalarsSheaf (pr ℓ n) X).obj F ≅ B) := ess X (ZMod.ringHom_surjective _) prime_pow_dvd_of_reduction_eq_zero B h

theorem bij (hu : IsQuo (ℓ ^ n) u) {A₀ B₀ : Sh (ZMod (ℓ ^ n)) X} (α : (restrictScalarsSheaf (pr ℓ n) X).obj A₀ ≅ A) (β : (restrictScalarsSheaf (pr ℓ n) X).obj B₀ ≅ B) (i : ℕ) :
    Bijective fun v : Ext.{0} A₀ B₀ i => (Ext.mk₀ u).comp (cj α.inv (v.mapExactFunctor (restrictScalarsSheaf (pr ℓ n) X)) β.hom) (zero_add i) := by
  have := full X (ZMod.ringHom_surjective (pr ℓ n))
  have := faithful X (σ := pr ℓ n)
  simp only [precomp_prePostComp]
  exact (bijective_ext_comp_mk_iso β i).comp (abs_bij (restrictScalarsSheaf (pr ℓ n) X) kill (fun _ => ess') (div X pow_ne) hu α B₀ i)

theorem uniq (hu : IsQuo (ℓ ^ n) u) (hB : ℓ ^ n • 𝟙 B = 0) {e e' : Ext.{0} A B i} (h : Lin (pr ℓ n) e) (h' : Lin (pr ℓ n) e')
    (w : (Ext.mk₀ u).comp e (zero_add i) = (Ext.mk₀ u).comp e' (zero_add i)) : e = e' := by
  obtain ⟨_, ⟨α⟩⟩ := ess' hu.kill
  obtain ⟨_, ⟨β⟩⟩ := ess' hB
  obtain ⟨v, rfl⟩ := h.normal (ZMod.ringHom_surjective _) α β
  obtain ⟨v', rfl⟩ := h'.normal (ZMod.ringHom_surjective _) α β
  rw [(bij hu α β i).1 w]

theorem exists_lift (hu : IsQuo (ℓ ^ n) u) (hB : ℓ ^ n • 𝟙 B = 0) (i : ℕ) :
    ∃ E : Ext.{0} O B i →ₗ[ℤ_[ℓ]] Ext.{0} A B i, ∀ x, Lin (pr ℓ n) (E x) ∧ (Ext.mk₀ u).comp (E x) (zero_add i) = x := by
  obtain ⟨_, ⟨α⟩⟩ := ess' hu.kill
  obtain ⟨_, ⟨β⟩⟩ := ess' hB
  choose v hv using (bij hu α β i).2
  beta_reduce at hv
  have l (w) : Lin (pr ℓ n) (cj α.inv (Ext.mapExactFunctor (n := i) (restrictScalarsSheaf (pr ℓ n) X) w) β.hom) := ⟨_, _, _, _, w, rfl⟩
  refine ⟨⟨⟨fun x => cj α.inv ((v x).mapExactFunctor _) β.hom, fun x y => uniq hu hB (l _) ?_ ?_⟩, fun r x => uniq hu hB (l _) ?_ ?_⟩,
    fun x => ⟨l _, hv x⟩⟩
  · rw [← extPrePostcomp_add, ← Ext.mapExactFunctor_add]
    exact l _
  · rw [Ext.comp_add, hv, hv, hv]
  · rw [Ext.smul_eq_comp_mk₀]
    exact (l _).post _
  · rw [Ext.comp_smul, hv, hv, RingHom.id_apply]

theorem Lin.mono {m : ℕ} (h : m ≤ n) {e : Ext.{0} A B i} (he : Lin (pr ℓ m) e) : Lin (pr ℓ n) e := by
  rw [pr, ← PadicInt.zmod_cast_comp_toZModPow m n h] at he
  exact he.of_comp

end MainClauses.ArithmeticGeometry.Mixed.Pair
