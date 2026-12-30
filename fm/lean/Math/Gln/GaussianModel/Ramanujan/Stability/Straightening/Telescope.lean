import Gln.GaussianModel.Ramanujan.Stability.Straightening.LimitLength
import Gln.GaussianModel.Ramanujan.Stability.Milnor

noncomputable section
namespace RamanujanBound.Straightening
open CategoryTheory Limits
open scoped ENNReal

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] {K : ℕ → C}

def sumMap [HasCoproduct K] (φ : ∀ k, K k ⟶ K (k + 1)) (n : ℕ) : (∐ K) ⊞ K n ⟶ ∐ K := biprod.desc (hocolimMap φ) (Sigma.ι K n)

def prodMap [HasProduct K] (φ : ∀ k, K (k + 1) ⟶ K k) (n : ℕ) : ∏ᶜ K ⟶ K n ⊞ ∏ᶜ K := biprod.lift (Pi.π K n) (holimMap φ)

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  (F : C ⥤ D) [F.Additive] {A : ℕ → D} {L : D} (e : ∀ k, F.obj (K k) ≅ A k)

theorem isTri_map_biprod (X Y : C) : IsTri (F.map (biprod.inl : X ⟶ X ⊞ Y)) (F.map biprod.snd) := by
  refine (IsTri.biprod (F.obj X) (F.obj Y)).of_iso (.refl _)
    ⟨biprod.desc (F.map biprod.inl) (F.map biprod.inr), biprod.lift (F.map biprod.fst) (F.map biprod.snd), ?_, by simp only [biprod.lift_desc, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]⟩ (.refl _) (by simp) ?_
  all_goals ext <;> simp [← F.map_comp]

theorem cone_sumMap [HasCoproduct K] [HasCoproduct A] [PreservesColimit (Discrete.functor K) F] {φ : ∀ k, K k ⟶ K (k + 1)} {f : ∀ k, A k ⟶ A (k + 1)}
    (c : ∀ k, F.map (φ k) ≫ (e (k + 1)).hom = (e k).hom ≫ f k) {i : ∀ k, A k ⟶ L} (h : IsHocolim f i) (n : ℕ) :
    ∃ (X : D) (g : L ⟶ X) (g' : _ ⟶ X), IsTri (i n) g ∧ IsTri (F.map (sumMap φ n)) g' := by
  have : HasCoproduct fun k => F.obj (K k) := ⟨_, isColimitOfHasCoproductOfPreservesColimit F K⟩
  obtain ⟨E, s⟩ : ∃ E : ∐ A ≅ F.obj (∐ K), ∀ k, Sigma.ι A k ≫ E.hom = (e k).inv ≫ F.map (Sigma.ι K k) :=
    ⟨⟨Limits.Sigma.map fun k => (e k).inv, Limits.Sigma.map fun k => (e k).hom, by cat_disch, by cat_disch⟩ ≪≫ asIso (sigmaComparison F K), by simp⟩
  have c (k) : f k = (e k).inv ≫ F.map (φ k) ≫ (e (k + 1)).hom := by simp [c]
  have t : IsTri (F.map biprod.inl ≫ F.map (sumMap φ n)) (E.inv ≫ Sigma.desc i) :=
    IsTri.of_iso h E E (.refl _) (by ext; simp only [reassoc_of% s, ← F.map_comp]; simp [sumMap, hocolimMap, s, c])
  obtain ⟨X, g, t'⟩ := IsTri.cone (F.map (sumMap φ n))
  obtain ⟨u, v, o, w, -⟩ := (isTri_map_biprod F _ _).exists_octahedron t' t
  have w : u = F.map (Sigma.ι K n) ≫ E.inv ≫ Sigma.desc i := by simpa [← F.map_comp_assoc, sumMap] using F.map biprod.inr ≫= w
  exact ⟨X, v, g, by simpa [w, ← reassoc_of% s] using o.iso_comp (e n).inv, t'⟩

theorem cone_prodMap [HasProduct K] [HasProduct A] [PreservesLimit (Discrete.functor K) F] {φ : ∀ k, K (k + 1) ⟶ K k} {f : ∀ k, A (k + 1) ⟶ A k}
    (c : ∀ k, F.map (φ k) ≫ (e k).hom = (e (k + 1)).hom ≫ f k) {p : ∀ k, L ⟶ A k} (h : IsHomotopyLimit f p) (n : ℕ) :
    ∃ (X : D) (g : A n ⟶ X) (g' : _ ⟶ X), IsTri (p n) g ∧ IsTri (F.map (prodMap φ n)) g' := by
  have : HasProduct fun k => F.obj (K k) := ⟨_, isLimitOfHasProductOfPreservesLimit F K⟩
  obtain ⟨E, s⟩ : ∃ E : F.obj (∏ᶜ K) ≅ ∏ᶜ A, ∀ k, E.hom ≫ Pi.π A k = F.map (Pi.π K k) ≫ (e k).hom :=
    ⟨asIso (piComparison F K) ≪≫ ⟨Limits.Pi.map fun k => (e k).hom, Limits.Pi.map fun k => (e k).inv, by cat_disch, by cat_disch⟩, by simp⟩
  have m : E.hom ≫ holimMap f = F.map (holimMap φ) ≫ E.hom := by
    ext; simp only [Category.assoc, s, ← F.map_comp_assoc]; simp [holimMap, s, reassoc_of% s, c]
  have t : IsTri (Pi.lift p ≫ E.inv) (F.map (prodMap φ n) ≫ F.map biprod.snd) :=
    IsTri.of_iso h (.refl _) E.symm E.symm (by simp) (by simp [Iso.eq_inv_comp, reassoc_of% m, ← F.map_comp, prodMap])
  obtain ⟨X, g, t'⟩ := IsTri.cocone (F.map (prodMap φ n))
  obtain ⟨u, v, o, -, w⟩ := t'.octahedral_cocone (isTri_map_biprod F _ _) t
  have w : v = Pi.lift p ≫ E.inv ≫ F.map (Pi.π K n) := by simpa [← F.map_comp, prodMap] using w =≫ F.map biprod.fst
  exact ⟨_, _, _, (o.of_iso (f' := u) (.refl _) (.refl _) (e n) (by simp) (by simp [w, ← s])).rot.choose_spec, t'.rot.choose_spec⟩

end

variable {R : Type} [Ring R] [BigLength R] (F : C ⥤ ModuleCat.{0} R) [F.Additive]

def kerLen {X Y : ModuleCat.{0} R} (f : X ⟶ Y) : ℝ≥0∞ := moduleLength R f.hom.ker

def cokerLen {X Y : ModuleCat.{0} R} (f : X ⟶ Y) : ℝ≥0∞ := moduleLength R (Y ⧸ f.hom.range)

theorem map_map {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x) : F.map g (F.map f x) = F.map (f ≫ g) x := by simp

theorem map_total {X Y : C} (x : F.obj (X ⊞ Y)) : x = F.map biprod.inl (F.map biprod.fst x) + F.map biprod.inr (F.map biprod.snd x) := by
  simpa [-biprod.total] using congr(F.map $(biprod.total (X := X) (Y := Y)) x).symm

section
variable [HasProduct K] [PreservesLimit (Discrete.functor K) F] (φ : ∀ k, K (k + 1) ⟶ K k) (n : ℕ)

theorem len_prodMap : kerLen (F.map (prodMap φ n)) ≤ ∑' k, kerLen (F.map (φ (n + k))) ∧
    cokerLen (F.map (prodMap φ n)) ≤ 2 * ∑' k, cokerLen (F.map (φ (n + k))) := by
  obtain ⟨E, s⟩ : ∃ E : F.obj (∏ᶜ K) ≃ₗ[R] ∀ k, F.obj (K k), ∀ x k, E x k = F.map (Pi.π K k) x :=
    ⟨((isLimitOfHasProductOfPreservesLimit F K).conePointUniqueUpToIso (ModuleCat.productConeIsLimit _)).toLinearEquiv, fun _ _ => rfl⟩
  let g : F.obj (K n ⊞ ∏ᶜ K) →ₗ[R] _ := (E.toLinearMap ∘ₗ (F.map biprod.snd).hom).prod (F.map biprod.fst).hom
  have c (x) : towerMap (M := fun k => F.obj (K k)) (fun k => (F.map (φ k)).hom) n (E x) = g (F.map (prodMap φ n) x) := by
    refine towerMap_eq.2 ⟨fun k => show _ = E (F.map _ _) k + _ from ?_, show _ = F.map _ _ from ?_⟩ <;>
      simp only [s, map_map] <;> simp [prodMap, holimMap]
  have i : Function.Injective g := fun x y h => by
    rw [map_total F x, map_total F y]; congr 2; exacts [congr($h.2), E.injective congr($h.1)]
  exact ⟨(moduleLength_submodule_le_of_injOn E.toLinearMap (fun x h => (c x).trans (by rw [LinearMap.mem_ker.1 h, map_zero])) fun _ _ => E.map_eq_zero_iff.1).trans
    (ker_towerMap (c := fun k => kerLen (F.map (φ k))) _ (fun _ => le_rfl) n),
    le_trans (by exact moduleLength_quotient_le_of_comap_le g fun y ⟨x, h⟩ => ⟨E.symm x, i ((c _).symm.trans (by simpa using h))⟩)
      (coker_towerMap (M := fun k => F.obj (K k)) (c := fun k => cokerLen (F.map (φ k))) (fun k => (F.map (φ k)).hom) (fun _ => le_rfl) n)⟩

end

variable [HasCoproduct K] [PreservesColimit (Discrete.functor K) F] (φ : ∀ k, K k ⟶ K (k + 1)) (n : ℕ)

theorem cokerLen_sumMap : cokerLen (F.map (sumMap φ n)) ≤ ∑' k, cokerLen (F.map (φ (n + k))) := by
  set N := (F.map (sumMap φ n)).hom.range
  refine moduleLength_le_of_cocone (M := fun k => F.obj (K k)) (c := fun k => cokerLen (F.map (φ k))) (fun k => (F.map (φ k)).hom) (fun _ => le_rfl)
    (fun k => N.mkQ ∘ₗ (F.map (Sigma.ι K k)).hom) (fun k => LinearMap.ext fun x => Eq.symm ((Submodule.Quotient.eq N).2 ⟨F.map (Sigma.ι K k ≫ biprod.inl) x, ?_⟩)) ?_
    (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨F.map biprod.inr x, ?_⟩)
  · rw [map_map]; simp [sumMap, hocolimMap]
  · set T := ⨆ k, (N.mkQ ∘ₗ (F.map (Sigma.ι K k)).hom).range
    have : ModuleCat.ofHom (T.mkQ ∘ₗ N.mkQ) = 0 := Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit F K) _ _ fun k =>
      ModuleCat.hom_ext (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_iSup_of_mem k ⟨x, rfl⟩))
    exact Submodule.eq_top_iff'.2 (N.mkQ_surjective.forall.2 fun x => (Submodule.Quotient.mk_eq_zero _).1 congr($this x))
  · rw [map_map]; simp [sumMap]

theorem kerLen_sumMap : kerLen (F.map (sumMap φ n)) ≤ ∑' k, kerLen (F.map (φ (n + k))) := by
  obtain ⟨E, s⟩ : ∃ E : F.obj (∐ K) ≃ₗ[R] Π₀ k, F.obj (K k), ∀ k x, E (F.map (Sigma.ι K k) x) = DFinsupp.single k x :=
    have h := isColimitOfHasCoproductOfPreservesColimit F K
    ⟨(h.coconePointUniqueUpToIso (ModuleCat.coproductCoconeIsColimit _)).toLinearEquiv,
      fun k x => congr($(h.comp_coconePointUniqueUpToIso_hom (ModuleCat.coproductCoconeIsColimit _) ⟨k⟩) x)⟩
  have m (x) : E (F.map (hocolimMap φ) x) 0 = E x 0 ∧ ∀ k, E (F.map (hocolimMap φ) x) (k + 1) = E x (k + 1) - F.map (φ k) (E x k) := by
    obtain ⟨x, rfl⟩ := E.symm.surjective x
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha j x y _ _ h =>
      have : E (F.map (hocolimMap φ) (E.symm (.single j x))) = .single j x - .single (j + 1) (F.map (φ j) x) := by
        rw [← s, ← s, E.symm_apply_apply, map_map]; simp [hocolimMap]
      simp only [map_add, DFinsupp.add_apply, h.1, h.2, this, E.apply_symm_apply, DFinsupp.sub_apply]
      refine ⟨by simp, fun k => ?_⟩
      obtain rfl | e := eq_or_ne j k <;> simp [*] <;> abel
  let a := E.toLinearMap ∘ₗ (F.map biprod.fst).hom ∘ₗ (F.map (sumMap φ n)).hom.ker.subtype
  have z (x : (F.map (sumMap φ n)).hom.ker) : E (F.map (hocolimMap φ) (F.map biprod.fst x.1)) + .single n (F.map biprod.snd x.1) = 0 := by
    simpa [sumMap, biprod.desc_eq, s, -EmbeddingLike.map_eq_zero_iff, -LinearMap.map_coe_ker] using congr(E $(LinearMap.mem_ker.1 x.2))
  have e (x k) (l : n ≠ k + 1) : a x (k + 1) = F.map (φ k) (a x k) := by simpa [a, m, l, sub_eq_zero] using congr($(z x) (k + 1))
  refine moduleLength_le_of_eventually_zero (M := fun k => F.obj (K k)) (c := fun k => kerLen (F.map (φ k))) (fun k => (F.map (φ k)).hom) (fun _ => le_rfl)
    (fun k => DFinsupp.lapply k ∘ₗ a) (fun k _ x => e x k (by omega)) (fun x => ?_) fun x o => ?_
  · simpa using ((a x).finite_support.preimage (add_right_injective n).injOn).exists_notMem
  have u : F.map biprod.fst x.1 = 0 := E.map_eq_zero_iff.1 <| DFinsupp.ext fun k => show a x k = 0 by
    induction k with
    | zero =>
      obtain rfl | l := eq_or_ne n 0
      exacts [o, by simpa [a, m, l] using congr($(z x) 0)]
    | succ k i =>
      obtain rfl | l := eq_or_ne n (k + 1)
      exacts [o, by rw [e x k l, i, map_zero]]
  have v : F.map biprod.snd x.1 = 0 := by simpa [u] using z x
  exact Subtype.ext ((map_total F _).trans (by simp [u, v]))

end RamanujanBound.Straightening
