import Gln.GaussianModel.Ramanujan.Sheaf.Elements

namespace RamanujanBound
open CategoryTheory Limits Function Variety
noncomputable section

section
variable {C : Type*} [Category C] [Abelian C] {R : Type*} [Ring R] (U : C ⥤ ModuleCat.{0} R) [U.Additive] {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ] {P : ι → C} {Q : κ → C} {S : μ → C}

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

def sumEquiv (P : ι → C) : U.obj (⨁ P) ≃ₗ[R] ∀ i, U.obj (P i) where
  __ := LinearMap.pi fun i => (U.map (biproduct.π P i)).hom
  invFun p := ∑ i, U.map (biproduct.ι P i) (p i)
  left_inv w := by simpa [-biproduct.total] using congr(U.map $(biproduct.total (f := P)) w)
  right_inv p := funext fun j => by
    change U.map (biproduct.π P j) _ = _
    simp only [map_sum, ← ModuleCat.comp_apply, ← U.map_comp]
    rw [Finset.sum_eq_single j] <;> simp +contextual [-Functor.map_comp]

theorem sumEquiv_matrix (f : ∀ i j, P i ⟶ Q j) (w j) : sumEquiv U Q (U.map (biproduct.matrix f) w) j = ∑ i, U.map (f i j) (sumEquiv U P w i) := by
  have e := (biproduct.matrix_π f j).trans biproduct.desc_eq
  simpa [sumEquiv, -biproduct.matrix_π] using congr(U.map $e w)

def Implies (f : ∀ i j, P i ⟶ Q j) (g : ∀ j l, Q j ⟶ S l) : Prop :=
  ∀ q : ∀ j, U.obj (Q j), (∀ l, ∑ j, U.map (g j l) (q j) = 0) → ∃ p : ∀ i, U.obj (P i), ∀ j, ∑ i, U.map (f i j) (p i) = q j

variable [PreservesFiniteLimits U] [PreservesFiniteColimits U]

theorem exact_map_elements {S : ShortComplex C} (h : S.Exact) : Function.Exact (U.map S.f) (U.map S.g) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (h.map U)

theorem ker_le_range_iff {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    (∀ q, U.map g q = 0 → ∃ p, U.map f p = q) ↔ U.map (kernel.ι g ≫ cokernel.π f) = 0 := by
  have a : Function.Exact (U.map (kernel.ι g)) (U.map g) := exact_map_elements U (ShortComplex.exact_kernel g)
  have b : Function.Exact (U.map f) (U.map (cokernel.π f)) := exact_map_elements U (ShortComplex.exact_cokernel f)
  simp [a _, ModuleCat.hom_ext_iff, LinearMap.ext_iff, b _]

theorem implies_iff (f : ∀ i j, P i ⟶ Q j) (g : ∀ j l, Q j ⟶ S l) :
    Implies U f g ↔ U.map (kernel.ι (biproduct.matrix g) ≫ cokernel.π (biproduct.matrix f)) = 0 := by
  rw [← ker_le_range_iff, Implies, (sumEquiv U Q).surjective.forall]
  refine forall_congr' fun q => imp_congr ?_ ((sumEquiv U P).surjective.exists.trans (exists_congr fun p => ?_))
  · simp only [← (sumEquiv U S).map_eq_zero_iff, funext_iff, sumEquiv_matrix, Pi.zero_apply]
  · simp only [← (sumEquiv U Q).injective.eq_iff, funext_iff, sumEquiv_matrix]

theorem exists_solutions (g : ∀ j l, Q j ⟶ S l) : ∃ (W : C) (φ : U.obj W →ₗ[R] ∀ j, U.obj (Q j)), Function.Injective φ ∧
    ∀ q, (∃ w, φ w = q) ↔ ∀ l, ∑ j, U.map (g j l) (q j) = 0 := by
  have a : Function.Exact (U.map (kernel.ι (biproduct.matrix g))) (U.map (biproduct.matrix g)) :=
    exact_map_elements U (ShortComplex.exact_kernel _)
  refine ⟨_, sumEquiv U Q ∘ₗ (U.map (kernel.ι (biproduct.matrix g))).hom,
    (sumEquiv U Q).injective.comp ((ModuleCat.mono_iff_injective _).1 inferInstance), (sumEquiv U Q).surjective.forall.2 fun q => ?_⟩
  have := (a q).symm.trans (sumEquiv U S).map_eq_zero_iff.symm
  simp only [funext_iff, sumEquiv_matrix, Pi.zero_apply] at this
  simpa using this
end

variable {k : Type} [CommRing k] {X : Variety k} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def Variety.Mod.Solves (M : X.Mod) (q : κ → X.G) (f : ι → κ → X.A) (g : κ → μ → X.A) : Prop :=
  ∀ m : κ → M, (∀ j, m j ∈ M.deg (q j)) → (∀ l, ∑ j, g j l • m j = 0) → ∃ n : ι → M, ∀ j, ∑ i, f i j • n i = m j

section
variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] {R R' : Type*} [Ring R] [Ring R'] {E : X.Sheaf C} {p : ι → X.G} {q : κ → X.G}
  {r : μ → X.G} {f : ι → κ → X.A} {g : κ → μ → X.A}

theorem GrMod.solves_iff (U : C ⥤ ModuleCat.{0} R) [U.Additive] (hf : ∀ i j, f i j ∈ X.deg (q j - p i)) (hg : ∀ j l, g j l ∈ X.deg (r l - q j)) :
    (E.mod U).Solves q f g ↔ Implies U (fun i j => E.act (p i) (q j) (f i j)) fun j l => E.act _ (r l) (g j l) := by
  simp only [Implies, ← E.of_inj U, map_sum, map_zero, E.of_act U (hf _ _), E.of_act U (hg _ _)]
  refine ⟨fun h m e => ?_, fun h m hm e => ?_⟩
  · obtain ⟨n, hn⟩ := h _ (fun _ => E.of_mem U _) e
    refine ⟨fun i => E.part U _ (n i), fun j => ?_⟩
    rw [← (E.mod U).proj_of_mem (E.of_mem U (m j)), ← hn]
    simp [of_part, Mod.proj_smul _ (hf _ _)]
  · choose m' hm' using fun j => (E.mem_deg U).1 (hm j)
    obtain ⟨n, hn⟩ := h m' (by simpa only [hm'])
    exact ⟨_, fun j => (hn j).trans (hm' j)⟩

theorem Variety.Mod.Solves.map {U : C ⥤ ModuleCat.{0} R} [U.Additive] [U.Faithful] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (h : (E.mod U).Solves q f g) (hf : ∀ i j, f i j ∈ X.deg (q j - p i)) (hg : ∀ j l, g j l ∈ X.deg (r l - q j))
    (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (U' : D ⥤ ModuleCat.{0} R') [U'.Additive] [PreservesFiniteLimits U'] [PreservesFiniteColimits U'] : ((E.map T).mod U').Solves q f g := by
  rw [GrMod.solves_iff _ hf hg] at h ⊢
  rw [implies_iff, U.map_eq_zero_iff] at h
  have := comp_preservesFiniteLimits T U'
  have := comp_preservesFiniteColimits T U'
  exact (implies_iff (T ⋙ U') _ _).2 (((T ⋙ U').congr_map h).trans (Functor.map_zero ..))
end

variable {C : Type} [SmallCategory C] [Abelian C] {M N : Type} [AddCommGroup M] [AddCommGroup N] {ρ : FreydMitchellRing C → M → M} {ρ' : FreydMitchellRing C → N → N}

def Definable (ρ : FreydMitchellRing C → M → M) (S : Set M) : Prop :=
  ∃ (W : C) (φ : (FreydMitchellEmbedding C).obj W →+ M), Function.Injective φ ∧ Set.range φ = S ∧ ∀ r w, φ (r • w) = ρ r (φ w)

theorem GrMod.definable (E : X.Sheaf C) (a : X.G) : Definable (fun r => E.op (FreydMitchellEmbedding C) r) (E.el.deg a : Set E.el) :=
  ⟨_, E.of _ a, E.of_injective _ a, Set.ext fun _ => (E.mem_deg _).symm, by simp⟩

theorem Definable.image {S : Set M} (h : Definable ρ S) (u : M →+ N) (i : S.InjOn u) (e : ∀ r m, u (ρ r m) = ρ' r (u m)) : Definable ρ' (u '' S) := by
  obtain ⟨W, φ, j, rfl, c⟩ := h
  exact ⟨W, u.comp φ, fun a b h => j (i ⟨a, rfl⟩ ⟨b, rfl⟩ h), Set.range_comp u φ, by simp [c, e]⟩

theorem exists_hom_of_range {W W' : C} (u : (FreydMitchellEmbedding C).obj W →+ M) {φ : (FreydMitchellEmbedding C).obj W' →+ M} (i : Function.Injective φ) (h : ∀ w, u w ∈ Set.range φ)
    (e : ∀ r w, u (r • w) = ρ r (u w)) (e' : ∀ r w, φ (r • w) = ρ r (φ w)) : ∃ f : W ⟶ W', ∀ w, φ ((FreydMitchellEmbedding C).map f w) = u w := by
  choose v hv using h
  exact ⟨(FreydMitchellEmbedding C).preimage (ModuleCat.ofHom ⟨⟨v, fun _ _ => i (by simp [hv])⟩, fun _ _ => i (by simp [hv, e, e'])⟩), by simpa⟩

theorem Definable.of_kernel (S : AddSubgroup M) {P : ι → Set N} {Q : κ → Set N} (hP : ∀ i, Definable ρ' (P i)) (hQ : ∀ l, Definable ρ' (Q l))
    (u : ι → M →+ N) (v : ι → κ → N →+ N) (hS : ∀ r, ∀ m ∈ S, ρ r m ∈ S) (hu : ∀ i r m, u i (ρ r m) = ρ' r (u i m))
    (hv : ∀ i l r n, v i l (ρ' r n) = ρ' r (v i l n)) (mem : ∀ i l, ∀ n ∈ P i, v i l n ∈ Q l) (inj : ∀ m ∈ S, (∀ i, u i m = 0) → m = 0)
    (range : ∀ n : ι → N, (∃ m ∈ S, ∀ i, u i m = n i) ↔ (∀ i, n i ∈ P i) ∧ ∀ l, ∑ i, v i l (n i) = 0) : Definable ρ (S : Set M) := by
  choose A φ iφ rφ eφ using hP
  choose B ψ iψ rψ eψ using hQ
  choose g hg using fun i l => exists_hom_of_range (ρ := ρ') ((v i l).comp (φ i)) (iψ l) (fun w => (rψ l).ge (mem i l _ ((rφ i).le ⟨w, rfl⟩)))
    (by simp [eφ, hv]) (eψ l)
  obtain ⟨W, j, ij, rj⟩ := exists_solutions (FreydMitchellEmbedding C) g
  replace rj q : (∃ w, j w = q) ↔ ∀ l, ∑ i, v i l (φ i (q i)) = 0 :=
    (rj q).trans (forall_congr' fun l => by rw [← map_eq_zero_iff _ (iψ l)]; simp only [map_sum, hg]; rfl)
  choose f hf ef using fun w => (range fun i => φ i (j w i)).2 ⟨fun i => (rφ i).le ⟨_, rfl⟩, (rj _).1 ⟨w, rfl⟩⟩
  have eq {m n} (a : m ∈ S) (b : n ∈ S) (h : ∀ i, u i m = u i n) : m = n := sub_eq_zero.1 (inj _ (sub_mem a b) (by simp [h]))
  refine ⟨W, .mk' f fun _ _ => eq (hf _) (add_mem (hf _) (hf _)) (by simp [ef]), fun a b h => ij (funext fun i => iφ i ?_),
    Set.ext fun m => ⟨by rintro ⟨w, rfl⟩; exact hf w, fun h => ?_⟩, fun r w => eq (hf _) (hS _ _ (hf _)) (by simp [ef, hu, eφ])⟩
  · rw [← ef, ← ef]; exact congrArg _ h
  · obtain ⟨a, b⟩ := (range _).1 ⟨m, h, fun _ => rfl⟩
    choose q hq using fun i => (rφ i).ge (a i)
    obtain ⟨w, rfl⟩ := (rj q).2 (by simpa only [hq])
    exact ⟨w, eq (hf w) h fun i => (ef w i).trans (hq i)⟩

theorem exists_sheaf (M : X.Mod) (ρ : FreydMitchellRing C → M →ₗ[X.A] M) (h : ∀ a, Definable (fun r => ρ r) (M.deg a : Set M)) :
    ∃ (F : X.Sheaf C) (e : F.el ⟶ M), Bijective e.hom ∧ ∀ r m, e (F.op _ r m) = ρ r (e m) := by
  choose W φ i rg c using h
  have mem a w : φ a w ∈ M.deg a := (rg a).le ⟨w, rfl⟩
  choose f hf using fun a b x (hx : x ∈ X.deg (b - a)) => exists_hom_of_range (ρ := fun r => ρ r) (x • φ a) (i b)
    (fun w => (rg b).ge (M.smul_mem' hx (mem a w))) (by simp [c]) (c b)
  let F : X.Sheaf C := .mk' W f (fun a b _ _ _ _ => hom_ext_elements (FreydMitchellEmbedding C) fun w => i b (by simp [hf, add_smul]))
    (fun a _ => hom_ext_elements (FreydMitchellEmbedding C) fun w => i a (by simp [hf])) fun a b d _ _ _ _ _ => hom_ext_elements (FreydMitchellEmbedding C) fun w => i d (by simp [hf, mul_smul])
  obtain ⟨e, he⟩ : ∃ e : F.el ⟶ M, ∀ a w, e (F.of _ a w) = φ a w :=
    ⟨F.descHom _ M φ (fun a b x hx w => by rw [GrMod.mk'_act hx]; exact hf ..) mem, fun _ _ => F.descHom_of ..⟩
  refine ⟨F, e, ⟨fun m n h => F.part_ext _ fun a => i a ?_, fun m => M.mem_of_proj_mem (S := e.hom.range) fun a => ?_⟩,
    fun r => GrMod.mod_induction (fun a w => by rw [GrMod.op_of, he, he]; exact c ..) (by simp +contextual)⟩
  · rw [← he, ← he, GrMod.of_part, GrMod.of_part, ← Mod.proj_hom, h, Mod.proj_hom]
  · obtain ⟨w, hw⟩ := (rg a).ge (M.proj_mem a m)
    exact ⟨_, (he a w).trans hw⟩

end
end RamanujanBound
