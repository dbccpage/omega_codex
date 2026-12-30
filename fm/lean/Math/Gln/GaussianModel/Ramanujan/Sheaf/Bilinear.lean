import Gln.GaussianModel.Ramanujan.Sheaf.Elements

namespace RamanujanBound
open CategoryTheory Limits
noncomputable section

section Matrices
variable {C D : Type*} [Category C] [Category D] {ι κ : Type} [Fintype ι] [Fintype κ] {P : κ → C} {Q : ι → C} {W : C}

structure IsCoker [Preadditive C] (M : ∀ j i, P j ⟶ Q i) (p : ∀ i, Q i ⟶ W) : Prop where
  zero (j) : ∑ i, M j i ≫ p i = 0
  ext {W' : C} (f : W ⟶ W') : (∀ i, p i ≫ f = 0) → f = 0
  desc {W' : C} (q : ∀ i, Q i ⟶ W') : (∀ j, ∑ i, M j i ≫ q i = 0) → ∃ f, ∀ i, p i ≫ f = q i

theorem isCoker_map [Abelian C] [Preadditive D] (M : ∀ j i, P j ⟶ Q i) (T : C ⥤ D) [T.Additive] [PreservesFiniteColimits T] :
    haveI : HasFiniteBiproducts C := .of_hasFiniteProducts
    IsCoker (fun j i => T.map (M j i)) fun i => T.map (biproduct.ι Q i ≫ cokernel.π (biproduct.matrix M)) := by
  classical
  have : HasFiniteBiproducts C := .of_hasFiniteProducts
  have l := isColimitOfHasCokernelOfPreservesColimit T (biproduct.matrix M)
  have ext {ι : Type} [Fintype ι] {Q : ι → C} {W : D} (f : T.obj (⨁ Q) ⟶ W) (h : ∀ i, T.map (biproduct.ι Q i) ≫ f = 0) : f = 0 := by
    rw [← Category.id_comp f, ← T.map_id, ← biproduct.total, T.map_sum, Preadditive.sum_comp]; simp [h]
  have row j : biproduct.ι P j ≫ biproduct.matrix M = ∑ i, M j i ≫ biproduct.ι Q i := by rw [biproduct.ι_matrix, biproduct.lift_eq]
  refine ⟨fun j => ?_, fun f h => Cofork.IsColimit.hom_ext l ?_, fun q h => ?_⟩
  · simp only [← T.map_comp, ← T.map_sum, ← Category.assoc, ← Preadditive.sum_comp, ← row]
    rw [Category.assoc, cokernel.condition]; simp
  · exact (ext (T.map (cokernel.π _) ≫ f) (by simpa using h)).trans comp_zero.symm
  · have e i : T.map (biproduct.ι Q i) ≫ ∑ i, T.map (biproduct.π Q i) ≫ q i = q i := by
      rw [Preadditive.comp_sum, Finset.sum_eq_single i (fun j _ h => by simp [← T.map_comp_assoc, h.symm]) (by simp)]; simp [← T.map_comp_assoc]
    obtain ⟨f, hf⟩ := CokernelCofork.IsColimit.desc' l (∑ i, T.map (biproduct.π Q i) ≫ q i) <| ext _ fun j => by
      rw [← T.map_comp_assoc, row]; simp [Preadditive.sum_comp, e, h]
    exact ⟨f, fun i => by rw [← e i, ← hf, T.map_comp]; exact Category.assoc ..⟩
end Matrices

namespace GrMod
variable {k : Type} [CommRing k] {X : Variety k} {C D : Type*} [Category C] [Category D]

section
variable [Preadditive C] [Preadditive D] {V : X.Mod} {E : X.Sheaf C} {b : X.G} {W W' : C}

@[ext] structure Bilin (E : X.Sheaf C) (V : X.Mod) (b : X.G) (W : C) where
  app (a : X.G) : V →+ (E.obj a ⟶ W)
  of_ne {g a : X.G} {v : V} : v ∈ V.deg g → g + a ≠ b → app a v = 0
  smul {g a a' : X.G} {x : X.A} (v : V) : x ∈ X.deg g → g + a = a' → app a (x • v) = E.act a a' x ≫ app a' v

namespace Bilin
variable (μ : Bilin E V b W)

theorem smul' {g a' : X.G} {v : V} (hv : v ∈ V.deg g) (e : g + a' = b) (a : X.G) (x : X.A) : μ.app a (x • v) = E.act a a' x ≫ μ.app a' v := by
  induction x using X.O.induction with
  | add x y hx hy => simp [add_smul, hx, hy]
  | mem h x hx =>
    by_cases n : h + a = a'
    · exact μ.smul v hx n
    · rw [E.act_of_ne hx n, zero_comp, μ.of_ne (V.smul_mem hx hv) (by grind)]

def comp (f : W ⟶ W') : Bilin E V b W' where
  app a := (Preadditive.rightComp _ f).comp (μ.app a)
  of_ne h n := by simp [Preadditive.rightComp, μ.of_ne h n]
  smul v h e := by simp [Preadditive.rightComp, μ.smul v h e]

@[simp] theorem comp_app (f : W ⟶ W') (a v) : (μ.comp f).app a v = μ.app a v ≫ f := rfl

def map (T : C ⥤ D) [T.Additive] : Bilin (E.map T) V b (T.obj W) where
  app a := T.mapAddHom.comp (μ.app a)
  of_ne h n := by simp [μ.of_ne h n]
  smul v h e := by simp [μ.smul v h e]

@[simp] theorem map_app (T : C ⥤ D) [T.Additive] (a v) : dsimp% (μ.map T).app a v = T.map (μ.app a v) := rfl

structure Universal : Prop where
  eq_zero {W' : C} (f : W ⟶ W') : (∀ a v, μ.app a v ≫ f = 0) → f = 0
  desc {W' : C} (ν : Bilin E V b W') : ∃ f, ∀ a v, μ.app a v ≫ f = ν.app a v

theorem ext_deg {μ ν : Bilin E V b W} (h : ∀ a, ∀ v ∈ V.deg (b - a), μ.app a v = ν.app a v) (a v) : μ.app a v = ν.app a v := by
  induction v using V.induction with
  | add v w hv hw => simp [hv, hw]
  | mem g v hv =>
    by_cases n : g + a = b
    · exact h a v (eq_sub_of_add_eq n ▸ hv)
    · rw [μ.of_ne hv n, ν.of_ne hv n]

variable {μ} in
theorem Universal.ext (h : μ.Universal) {f g : W ⟶ W'} (e : ∀ a, ∀ v ∈ V.deg (b - a), μ.app a v ≫ f = μ.app a v ≫ g) : f = g :=
  sub_eq_zero.1 (h.eq_zero _ fun a v => by simpa [sub_eq_zero] using ext_deg (μ := μ.comp f) (ν := μ.comp g) e a v)
end Bilin

structure Presentation (V : X.Mod) where
  (n m : ℕ)
  d : Fin n → X.G
  e : Fin m → X.G
  v : Fin n → V
  r : Fin m → Fin n → X.A
  v_mem (i) : v i ∈ V.deg (d i)
  r_mem (j i) : r j i ∈ X.deg (e j - d i)
  span_v : Submodule.span X.A (.range v) = ⊤
  span_r : Submodule.span X.A (.range r) = (Fintype.linearCombination X.A v).ker

instance [IsNoetherianRing X.A] [Module.Finite X.A V] : Nonempty (Presentation V) := by
  obtain ⟨n, d, v, hv, s⟩ := V.exists_generators (S := ⊤) Module.Finite.fg_top
  let F : X.Mod := .pi fun i => X.O.twist (-d i)
  let f : F ⟶ V := ⟨Fintype.linearCombination X.A v, fun {g r} h => show ∑ i, r i • v i ∈ _ from sum_mem fun i _ => V.smul_mem' (h i trivial) (hv i)⟩
  have : F.Homog f.hom.ker := by clear_value f F; infer_instance
  obtain ⟨m, e, r, hr, t⟩ := F.exists_generators (S := f.hom.ker) (IsNoetherian.noetherian (M := Fin n → X.A) _)
  exact ⟨n, m, d, e, v, r, hv, fun j i => sub_eq_add_neg (e j) _ ▸ hr j i trivial, s, t⟩

namespace Presentation
variable (P : Presentation V)

theorem surjective : Function.Surjective (Fintype.linearCombination X.A P.v) := LinearMap.range_eq_top.1 (by simpa using P.span_v)

abbrev matrix (E : X.Sheaf C) (b : X.G) (j i) : E.obj (b - P.e j) ⟶ E.obj (b - P.d i) := E.act _ _ (P.r j i)

theorem app_sum (μ : Bilin E V b W) (a r) :
    μ.app a (Fintype.linearCombination X.A P.v r) = ∑ i, E.act a _ (r i) ≫ μ.app (b - P.d i) (P.v i) := by
  simp only [Fintype.linearCombination_apply, map_sum, μ.smul' (P.v_mem _) (add_sub_cancel ..)]

theorem universal {μ : Bilin E V b W} (h : IsCoker (P.matrix E b) fun i => μ.app _ (P.v i)) : μ.Universal := by
  refine ⟨fun f e => h.ext f fun _ => e .., fun ν => (h.desc (fun i => ν.app _ (P.v i)) fun j => ?_).imp fun f e a v => ?_⟩
  · rw [← P.app_sum, P.span_r.le (Submodule.subset_span ⟨j, rfl⟩), map_zero]
  · obtain ⟨r, rfl⟩ := P.surjective v
    simp [P.app_sum, Preadditive.sum_comp, e]

theorem exists_bilin (p : ∀ i, E.obj (b - P.d i) ⟶ W) (h : ∀ j, ∑ i, P.matrix E b j i ≫ p i = 0) :
    ∃ μ : Bilin E V b W, ∀ i, μ.app _ (P.v i) = p i := by
  let F : X.Mod := .pi fun i => X.O.twist (-P.d i)
  let ρ : Bilin E F b W :=
    { app a := .mk' (fun r => ∑ i, E.act a _ (r i) ≫ p i) (by simp [F, Finset.sum_add_distrib])
      of_ne h n := Finset.sum_eq_zero fun i _ => by rw [E.act_of_ne (h i trivial) (by grind), zero_comp]
      smul {g a a' x} r h e := by simp [F, Preadditive.comp_sum, mul_comm x, E.act_mul _ _ h e] }
  have k a (r : F) (m : r ∈ (Fintype.linearCombination X.A P.v).ker) : ρ.app a r = 0 := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.A).1 (P.span_r.ge m)
    refine (map_sum ..).trans (Finset.sum_eq_zero fun j _ => ?_)
    rw [ρ.smul' (g := P.e j) (fun i _ => by simpa [sub_eq_add_neg] using P.r_mem j i) (add_sub_cancel ..)]
    exact (_ ≫= h j).trans comp_zero
  have e a : ∃ f : V →+ (E.obj a ⟶ W), ∀ r, f (Fintype.linearCombination X.A P.v r) = ρ.app a r :=
    ⟨(Fintype.linearCombination X.A P.v).toAddMonoidHom.liftOfSurjective P.surjective ⟨ρ.app a, k a⟩, fun r =>
      AddMonoidHom.liftOfRightInverse_comp_apply (Fintype.linearCombination X.A P.v).toAddMonoidHom ..⟩
  choose f hf using e
  let π : F ⟶ V := ⟨Fintype.linearCombination X.A P.v, fun {g r} h =>
    show ∑ i, r i • P.v i ∈ _ from sum_mem fun i _ => V.smul_mem' (h i trivial) (P.v_mem i)⟩
  refine ⟨⟨f, fun {g a v} hv n => ?_, fun v hx e => ?_⟩, fun i => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Variety.Mod.exists_preimage π hv (P.surjective v)
    exact (hf a r).trans (ρ.of_ne hr n)
  · obtain ⟨r, rfl⟩ := P.surjective v
    rw [← map_smul, hf, hf, ρ.smul r hx e]
  · have := hf (b - P.d i) (Pi.single i 1)
    simp only [Fintype.linearCombination_apply_single, one_smul] at this
    refine this.trans (show ∑ j, E.act _ _ ((Pi.single i 1 : _ → X.A) j) ≫ p j = _ from ?_)
    rw [Finset.sum_eq_single i] <;> simp +contextual
end Presentation
end

variable [Abelian C] [Preadditive D] [IsNoetherianRing X.A] {V : X.Mod} [Module.Finite X.A V] {E : X.Sheaf C} {b : X.G} {W : C}

private theorem exists_aux (E : X.Sheaf C) (V : X.Mod) [Module.Finite X.A V] (b : X.G) (T : C ⥤ D) [T.Additive] [PreservesFiniteColimits T] :
    ∃ (W : C) (μ : Bilin E V b W), μ.Universal ∧ (μ.map T).Universal := by
  obtain ⟨P⟩ : Nonempty (Presentation V) := inferInstance
  have h := isCoker_map (P.matrix E b) (𝟭 C)
  obtain ⟨μ, e⟩ := P.exists_bilin _ h.zero
  refine ⟨_, μ, P.universal (by simp only [e]; exact h), P.universal ?_⟩
  simp only [Bilin.map_app, e]; exact isCoker_map (P.matrix E b) T

theorem exists_universal (E : X.Sheaf C) (V : X.Mod) [Module.Finite X.A V] (b : X.G) : ∃ (W : C) (μ : Bilin E V b W), μ.Universal :=
  let ⟨W, μ, h, _⟩ := exists_aux E V b (𝟭 C); ⟨W, μ, h⟩

theorem Bilin.Universal.map {μ : Bilin E V b W} (h : μ.Universal) (T : C ⥤ D) [T.Additive] [PreservesFiniteColimits T] : (μ.map T).Universal := by
  obtain ⟨W', ν, u, t⟩ := exists_aux E V b T
  obtain ⟨f, hf⟩ := h.desc ν
  obtain ⟨g, hg⟩ := u.desc μ
  refine ⟨fun p e => ?_, fun ρ => ?_⟩
  · rw [← Category.id_comp p, ← T.map_id, ← show f ≫ g = 𝟙 W from h.ext (by simp [reassoc_of% hf, hg]), T.map_comp_assoc,
      t.eq_zero (T.map g ≫ p) (by simpa [← T.map_comp_assoc, hg] using e), comp_zero]
  · obtain ⟨p, e⟩ := t.desc ρ
    exact ⟨T.map f ≫ p, by simpa [← T.map_comp_assoc, hf] using e⟩

end GrMod
end
end RamanujanBound
