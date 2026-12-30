import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.WeilRestriction

noncomputable section
namespace AbelianMotives.ClassicalResults₂.WeilRes
open CategoryTheory AlgebraicGeometry MonObj ShtukaTheory.Abelian

theorem tate_specAut_mul₂ {K L : Type} [Field K] [Field L] [Algebra K L] (σ τ : Gal(L/K)) :
    specAut (σ * τ) = specAut σ ≫ specAut τ := by
  ext1
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  rfl

def tateModuleTransport {K L : Type} [Field K] [Field L] [Algebra K L] {ℓ : ℕ} [Fact ℓ.Prime] {V W : Type}
    [AddCommGroup V] [Module ℚ_[ℓ] V] [AddCommGroup W] [Module ℚ_[ℓ] W] {A : AbelianVariety K}
    {ρ : Representation ℚ_[ℓ] Gal(L/K) V} {τ : Representation ℚ_[ℓ] Gal(L/K) W} (S : TateModule A ρ)
    (e : W ≃ₗ[ℚ_[ℓ]] V) (he : ∀ σ w, e (τ σ w) = ρ σ (e w)) : TateModule A τ where
  point w := S.point (e w)
  point_add a b := by rw [map_add, S.point_add]
  range P := by
    rw [← S.range]
    exact ⟨fun ⟨w, h⟩ => ⟨e w, h⟩, fun ⟨v, h⟩ => ⟨e.symm v, by rwa [e.apply_symm_apply]⟩⟩
  kernel := by
    obtain ⟨n, b, hb⟩ := S.kernel
    exact ⟨n, b.map e.symm, fun a => hb (e a)⟩
  galois σ a := by rw [he, S.galois]

section
variable (K K' Ω : Type) [Field K] [Field K'] [Field Ω] [Algebra K K'] [Algebra K' Ω] [Algebra K Ω]
  [IsScalarTower K K' Ω]

def tateGaloisGroupInclusion : Gal(Ω/K') →* Gal(Ω/K) := MonoidHom.mk' (fun h => h.restrictScalars K) fun _ _ => rfl

theorem tate_exists_rightCoset_representatives₂ [FiniteDimensional K K'] :
    ∃ (I : Type) (_ : Fintype I) (r : I → Gal(Ω/K)) (k : Gal(Ω/K) → I) (u : Gal(Ω/K) → Gal(Ω/K')),
      (∀ σ, tateGaloisGroupInclusion K K' Ω (u σ) * r (k σ) = σ) ∧ (∀ h σ, k (tateGaloisGroupInclusion K K' Ω h * σ) = k σ) ∧
      (∀ h σ, u (tateGaloisGroupInclusion K K' Ω h * σ) = h * u σ) ∧ (∀ i, k (r i) = i) ∧ ∀ i, u (r i) = 1 := by
  let f : Gal(Ω/K) → (K' →ₐ[K] Ω) := fun σ => (σ.symm : Ω →ₐ[K] Ω).comp (IsScalarTower.toAlgHom K K' Ω)
  let k : Gal(Ω/K) → Set.range f := fun σ => ⟨f σ, σ, rfl⟩
  let r : Set.range f → Gal(Ω/K) := fun i => i.2.choose
  have kr : ∀ i, k (r i) = i := fun i => Subtype.ext i.2.choose_spec
  have inj : Function.Injective (tateGaloisGroupInclusion K K' Ω) := AlgEquiv.restrictScalars_injective K
  have ex : ∀ σ, ∃ h, tateGaloisGroupInclusion K K' Ω h * r (k σ) = σ := fun σ => by
    have e : ∀ x, (r (k σ)).symm (algebraMap K' Ω x) = σ.symm (algebraMap K' Ω x) := fun x =>
      DFunLike.congr_fun (congrArg Subtype.val (kr (k σ))) x
    refine ⟨{ (σ * (r (k σ))⁻¹).toRingEquiv with commutes' := fun x => ?_ }, ?_⟩
    · change σ ((r (k σ)).symm _) = _
      rw [e, σ.apply_symm_apply]
    · exact inv_mul_cancel_right σ (r (k σ))
  choose u hu using ex
  have hk : ∀ h σ, k (tateGaloisGroupInclusion K K' Ω h * σ) = k σ := fun h σ => by
    refine Subtype.ext (AlgHom.ext fun x => ?_)
    change σ.symm (h.symm (algebraMap K' Ω x)) = σ.symm (algebraMap K' Ω x)
    rw [h.symm.commutes]
  refine ⟨Set.range f, Fintype.ofFinite _, r, k, u, hu, hk, fun h σ => inj ?_, kr, fun i => inj ?_⟩
  · apply mul_right_cancel (b := r (k σ))
    rw [map_mul, _root_.mul_assoc, hu, ← hk h σ, hu]
  · apply mul_right_cancel (b := r i)
    have := hu (r i)
    rw [kr] at this
    rw [this, map_one, _root_.one_mul]

variable {K K' Ω}

theorem IsCoinduced.tate_point_ext_of_specAut {A : AbelianVariety K'} {B : AbelianVariety K}
    {π : (specOver K Ω ⟶ B.X) →* (specOver K' Ω ⟶ A.X)} (h : IsCoinduced A B π) {b c : specOver K Ω ⟶ B.X}
    (e : ∀ σ, π (specAut σ ≫ b) = π (specAut σ ≫ c)) : b = c :=
  (h.unique (fun σ => π (specAut σ ≫ c)) fun g σ => by
    rw [tate_specAut_mul₂, Category.assoc, h.equivariant]).unique e fun _ => rfl

theorem weilRestriction_tateModule_coind [FiniteDimensional K K'] {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
    {A : AbelianVariety K'} {B : AbelianVariety K} {π : (specOver K Ω ⟶ B.X) →* (specOver K' Ω ⟶ A.X)}
    (hπ : IsCoinduced A B π) {ρ : Representation ℚ_[ℓ] Gal(Ω/K') V} (S : TateModule A ρ) :
    Nonempty (TateModule B (Representation.coind (tateGaloisGroupInclusion K K' Ω) ρ)) := by
  obtain ⟨I, _, r, k, u, hu, hk, hu', kr, ur⟩ := tate_exists_rightCoset_representatives₂ K K' Ω
  have ex : ∀ w : Representation.coindV (tateGaloisGroupInclusion K K' Ω) ρ, ∃ b, ∀ σ, π (specAut σ ≫ b) = S.point (w.1 σ) :=
    fun w => (hπ.unique (fun σ => S.point (w.1 σ)) fun g σ => by
      rw [← S.galois]
      exact congrArg S.point (w.2 g σ)).exists
  choose pt hpt using ex
  have ext : ∀ {b c : specOver K Ω ⟶ B.X}, (∀ i, π (specAut (r i) ≫ b) = π (specAut (r i) ≫ c)) → b = c :=
    fun {b c} e => hπ.tate_point_ext_of_specAut fun σ => by
      rw [← hu σ, tate_specAut_mul₂, Category.assoc, Category.assoc]
      exact (hπ.equivariant _ _).trans ((congrArg _ (e _)).trans (hπ.equivariant _ _).symm)
  let e : Representation.coindV (tateGaloisGroupInclusion K K' Ω) ρ ≃ₗ[ℚ_[ℓ]] (I → V) :=
    { toFun w i := w.1 (r i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun a := ⟨fun σ => ρ (u σ) (a (k σ)), fun g σ => by
        change ρ (u _) (a (k _)) = ρ g (ρ (u σ) (a (k σ)))
        rw [hk, hu', map_mul]
        rfl⟩
      left_inv w := Subtype.ext <| funext fun σ => (w.2 (u σ) (r (k σ))).symm.trans (congrArg w.1 (hu σ))
      right_inv a := funext fun i => by
        change ρ (u (r i)) (a (k (r i))) = a i
        rw [kr, ur, map_one]
        rfl }
  have hpe : ∀ w i, π (specAut (r i) ≫ pt w) = S.point (e w i) := fun w i => hpt w (r i)
  refine ⟨{ point := pt, point_add := fun a b => ext fun i => ?_, range := fun P => ⟨?_, ?_⟩, kernel := ?_
            galois := fun σ a => ext fun i => ?_ }⟩
  · rw [MonObj.comp_mul, map_mul, hpe, hpe, hpe, map_add, Pi.add_apply, S.point_add]
  · rintro ⟨w, rfl⟩
    choose n hn using fun i => (S.range _).1 ⟨e w i, rfl⟩
    refine ⟨∑ i, n i, ext fun i => ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [MonObj.comp_pow, MonObj.comp_one, map_pow, map_one, hpe, hm, pow_add, pow_mul, hn, one_pow]
  · rintro ⟨n, hn⟩
    choose a ha using fun i => (S.range (π (specAut (r i) ≫ P))).2
      ⟨n, by rw [← map_pow, ← MonObj.comp_pow, hn, MonObj.comp_one, map_one]⟩
    exact ⟨e.symm a, ext fun i => by rw [hpe, e.apply_symm_apply, ha]⟩
  · obtain ⟨n, b, hb⟩ := S.kernel
    refine ⟨_, ((Pi.basis fun _ : I => b).map e.symm).reindex (Fintype.equivFin _), fun w => ?_⟩
    have hr : ∀ j, ((Pi.basis fun _ : I => b).map e.symm).repr w j = b.repr (e w j.1) j.2 := fun j =>
      Pi.basis_repr (fun _ : I => b) (e w) j
    simp only [Module.Basis.repr_reindex_apply, hr]
    constructor
    · intro h j
      refine (hb _).1 ?_ _
      rw [← hpe, h, MonObj.comp_one, map_one]
    · intro h
      refine ext fun i => ?_
      rw [hpe, MonObj.comp_one, map_one]
      refine (hb _).2 fun j => ?_
      have := h (Fintype.equivFin _ ⟨i, j⟩)
      rwa [Equiv.symm_apply_apply] at this
  · rw [← Category.assoc, ← tate_specAut_mul₂, hpt, hpt]
    rfl

end

theorem tate : StTate := by
  intro ℓ _ K K' Ω _ _ _ _ _ _ _ _ A B π n ρ hπ S
  obtain ⟨T⟩ := weilRestriction_tateModule_coind hπ S
  obtain ⟨m, b, -⟩ := T.kernel
  let e := b.equivFun.symm
  let τ : Representation ℚ_[ℓ] Gal(Ω/K) (Fin m → ℚ_[ℓ]) :=
    { toFun σ := e.symm.toLinearMap ∘ₗ Representation.coind (tateGaloisGroupInclusion K K' Ω) ρ σ ∘ₗ e.toLinearMap
      map_one' := LinearMap.ext fun w => by
        rw [map_one]
        exact e.symm_apply_apply w
      map_mul' σ s := LinearMap.ext fun w => by
        rw [map_mul]
        exact congrArg (fun x => e.symm (Representation.coind (tateGaloisGroupInclusion K K' Ω) ρ σ x))
          (e.apply_symm_apply _).symm }
  have he : ∀ σ w, e (τ σ w) = Representation.coind (tateGaloisGroupInclusion K K' Ω) ρ σ (e w) := fun σ w =>
    e.apply_symm_apply _
  let g : (Fin m → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] Fin n → ℚ_[ℓ] :=
    LinearMap.proj (1 : Gal(Ω/K)) ∘ₗ (Representation.coindV (tateGaloisGroupInclusion K K' Ω) ρ).subtype ∘ₗ e.toLinearMap
  have hg : ∀ σ w, g (τ σ w) = (e w).1 σ := fun σ w => by
    change (e (τ σ w)).1 1 = _
    rw [he]
    exact congrArg (e w).1 (_root_.one_mul σ)
  refine ⟨m, τ, g, ⟨tateModuleTransport T e he⟩, fun F hF => ⟨e.symm ⟨F, hF⟩, fun σ => ?_, fun w hw => ?_⟩⟩
  · rw [hg, e.apply_symm_apply]
  · rw [e.eq_symm_apply]
    exact Subtype.ext (funext fun σ => (hg σ w).symm.trans (hw σ))

end AbelianMotives.ClassicalResults₂.WeilRes
