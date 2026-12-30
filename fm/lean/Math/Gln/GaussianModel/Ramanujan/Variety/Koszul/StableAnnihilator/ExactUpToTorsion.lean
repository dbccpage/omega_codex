import Gln.GaussianModel.Ramanujan.Variety.Koszul.StableAnnihilator.ExtAnnihilator

namespace RamanujanBound.Stable
open CategoryTheory Abelian Function TensorProduct

variable {R : Type} [CommRing R] {I : Ideal R} {c : R} {n i : ℕ} {L C Q : Type} [AddCommGroup L] [Module R L] [AddCommGroup C] [Module R C]

variable (L) in
def Perp (I : Ideal R) (i : ℕ) : Prop :=
  ∀ N : ModuleCat.{0} R, (∀ m : N, ∀ a ∈ I, ∃ n : ℕ, a ^ n • m = 0) → ∀ x : Ext.{0} N (.of R L) i, x = 0

theorem short [AddCommGroup Q] [Module R Q] {f : L →ₗ[R] C} {g : C →ₗ[R] Q} (hf : Injective f) (e : Function.Exact f g) (hg : Surjective g) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (ModuleCat.hom_ext e.linearMap_comp_eq_zero)).ShortExact :=
  ModuleCat.shortComplex_shortExact _ e hf hg

theorem Perp.of_injective {f : L →ₗ[R] C} (hf : Injective f) (h : Perp C I i) (h' : ∀ j, j + 1 = i → Perp (C ⧸ f.range) I j) : Perp L I i := by
  intro N hN x
  have S := short hf f.exact_map_mkQ_range (Submodule.mkQ_surjective _)
  cases i with
  | zero =>
    obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    have := S.mono_f
    rw [show u = 0 from (cancel_mono (ModuleCat.ofHom f)).1 ((Ext.mk₀_bijective _ _).1 ((h N hN _).trans (h N hN _).symm)), Ext.mk₀_zero]
  | succ i =>
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ N S x (h N hN _) rfl
    rw [h' i rfl N hN y, Ext.zero_comp]

theorem perp_of_bijective {t : R} (ht : t ∈ I) (bij : Bijective fun m : L => t • m) (i : ℕ) : Perp L I i := by
  induction i generalizing L with
  | zero =>
    intro N hN x
    obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    suffices u = 0 by simp [this]
    ext m
    obtain ⟨n, hn⟩ := hN m t ht
    exact IsSMulRegular.pow n bij.1 (by simpa using congrArg u hn)
  | succ i ih =>
    let S := Localization.Away t
    obtain ⟨E, ι, inj, hι⟩ : ∃ (E : ModuleCat.{0} R) (ι : LocalizedModule (.powers t) L →ₗ[R] E), Module.Injective R E ∧ Injective ι :=
      have ⟨E, i, ι, m⟩ := (EnoughInjectives.presentation (ModuleCat.of R (LocalizedModule (.powers t) L))).some
      ⟨E, ι.hom, Module.injective_module_of_injective_object R E (inj := i), (ModuleCat.mono_iff_injective ι).1 m⟩
    let f : L →ₗ[R] S →ₗ[R] E := ((Algebra.lsmul R R (A := S) _).toLinearMap.flip ∘ₗ LocalizedModule.mkLinearMap (.powers t) L).compr₂ ι
    have hf : Injective f := fun a b h => by
      obtain ⟨⟨_, n, rfl⟩, e⟩ := IsLocalizedModule.exists_of_eq (S := .powers t) (f := LocalizedModule.mkLinearMap (.powers t) L) (x₁ := a) (x₂ := b)
        (hι (by simpa [f] using LinearMap.congr_fun h 1))
      exact IsSMulRegular.pow n bij.1 e
    have b : Bijective fun u : S →ₗ[R] E => t • u := by
      convert ((LinearEquiv.ofBijective (LinearMap.lsmul R S t) (IsLocalization.smul_bijective (M := .powers t) S ⟨t, Submonoid.mem_powers t⟩)).symm.arrowCongr
        (.refl R E) : (S →ₗ[R] E) ≃ₗ[R] S →ₗ[R] E).bijective with u
      ext s; exact (u.map_smul t s).symm
    have : Module.Injective R (S →ₗ[R] E) := ⟨fun A B _ _ _ _ u hu v => by
      obtain ⟨w, hw⟩ := inj.out (u.rTensor S)
        (Module.Flat.rTensor_preserves_injective_linearMap u hu) (lift v)
      exact ⟨curry w, fun a => LinearMap.ext fun s => hw (a ⊗ₜ s)⟩⟩
    have := Module.injective_object_of_injective_module R (S →ₗ[R] E)
    refine .of_injective hf (fun _ _ x => x.eq_zero_of_injective) fun j e => Nat.succ_injective e ▸ ih ⟨?_, ?_⟩
    · refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ t).2 fun u ⟨m, e⟩ => ?_
      obtain ⟨m, rfl⟩ := bij.2 m
      exact ⟨m, b.1 ((f.map_smul t m).symm.trans e)⟩
    · exact .of_comp (g := f.range.mkQ) (f.range.mkQ_surjective.comp b.2)

theorem perp_pi {r : ℕ} {L : Fin r → Type} [∀ j, AddCommGroup (L j)] [∀ j, Module R (L j)] (h : ∀ j, Perp (L j) I i) : Perp (∀ j, L j) I i := by
  intro N hN x
  have : 𝟙 (ModuleCat.of R (∀ j, L j)) = ∑ j, ModuleCat.ofHom (.proj j) ≫ ModuleCat.ofHom (.single R L j) := by ext; simp
  rw [← x.comp_mk₀_id, this, Ext.mk₀_sum, Ext.comp_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero i), h j N hN (x.comp _ _), Ext.zero_comp]

theorem exists_comp_eq_smul (kills : ∀ M, Kills c n M) (perp : ∀ i, Perp L I i) {F : ℕ → Type} [∀ j, AddCommGroup (F j)] [∀ j, Module R (F j)]
    [∀ j, Module.Projective R (F j)] (d : ∀ j, F (j + 1) →ₗ[R] F j) (dd : ∀ j m, d j (d (j + 1) m) = 0)
    (ex : ∀ j m, d j m = 0 → ∀ a ∈ I, ∃ n : ℕ, a ^ n • m ∈ (d (j + 1)).range) {j : ℕ} (hj : n ≤ j) (φ : F (j + 1) →ₗ[R] L)
    (z : ∀ m, φ (d (j + 1) m) = 0) : ∃ ψ : F j →ₗ[R] L, ∀ m, ψ (d j m) = c • φ m := by
  have S j := short Subtype.val_injective (LinearMap.exact_subtype_mkQ (d j).range) (Submodule.mkQ_surjective _)
  let q j := (d (j + 1)).range.liftQ (d j).rangeRestrict (by rintro _ ⟨m, rfl⟩; exact Subtype.ext (dd j m))
  have onto j i (x : Ext.{0} _ (ModuleCat.of R L) i) : ∃ y, (Ext.mk₀ (ModuleCat.ofHom (q j))).comp y (zero_add i) = x := by
    have T := short (q j).ker.injective_subtype (q j).exact_subtype_ker_map (.of_comp (g := Submodule.mkQ _) (d j).surjective_rangeRestrict)
    refine Ext.contravariant_sequence_exact₂ T _ x (perp i (.of R (q j).ker) (fun ⟨m, h⟩ a ha => ?_) _)
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
    exact (ex j m (congrArg Subtype.val (LinearMap.mem_ker.1 h)) a ha).imp fun _ h => Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 h)
  have key j i (h : n ≤ i + j) (x : Ext.{0} (ModuleCat.of R (F j ⧸ (d j).range)) (.of R L) (i + 1)) : c • x = 0 := by
    induction j generalizing i with
    | zero =>
      exact Nat.le_induction (P := fun i _ => ∀ M, Kills c i M) kills
        (fun i _ ih M => (kills_ker (Finsupp.linearCombination_id_surjective R M)).2 (ih _)) i h _ _ x
    | succ j ih =>
      obtain ⟨x, rfl⟩ := onto j _ x
      obtain ⟨y, e⟩ := Ext.contravariant_sequence_exact₁ (S j) _ (c • x) (add_comm 1 (i + 1)) (by rw [Ext.comp_smul]; exact ih _ (by omega) _)
      rw [← Ext.comp_smul, ← e, Ext.eq_zero_of_projective (P := ModuleCat.of R (F j)) y, Ext.comp_zero, Ext.comp_zero]
  obtain ⟨x, e⟩ := onto j 0 (.mk₀ (ModuleCat.ofHom ((d (j + 1)).range.liftQ φ (by rintro _ ⟨m, rfl⟩; exact z m))))
  obtain ⟨y, e'⟩ := Ext.contravariant_sequence_exact₁ (S j) _ (c • x) (add_comm 1 0) (by rw [Ext.comp_smul]; exact key j 0 (by omega) _)
  obtain ⟨x, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  rw [Ext.mk₀_comp_mk₀] at e e'
  rw [← Ext.mk₀_smul] at e'
  exact ⟨y.hom, fun m => (congr($((Ext.mk₀_bijective _ _).1 e') ⟨_, m, rfl⟩)).trans
    (congrArg (c • ·) congr($((Ext.mk₀_bijective _ _).1 e) (Submodule.Quotient.mk m)))⟩

end RamanujanBound.Stable
