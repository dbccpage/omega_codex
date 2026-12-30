import Gln.GaussianModel.Varieties.Contraction.Kernel
import Gln.GaussianModel.Cohomology.Rank.Action
import Gln.GaussianModel.Cohomology.Rank.Ultraproduct
noncomputable section
namespace GaussianVarieties.Transfer
open CategoryTheory Limits Filter Topology Contract GaussianCohomology RamanujanBound
open Jets (rlen)
variable {A Λ Λ' α β : Type} [CommRing A] {G : Local A} [Ring Λ] [Ring Λ'] [Fintype α] [Fintype β] (Q : G.Value Λ) {N : Submodule Λ Q}

def rows (m : Matrix α β G.Oᵐᵒᵖ) : (α → Q) →ₗ[Λ] β → Q := Q.matrix (.of fun b a => (m a b).unop)

theorem rows_apply (m : Matrix α β G.Oᵐᵒᵖ) (x b) : rows Q m x b = ∑ a, Q.op (m a b).unop (x a) := by simp [rows, Local.Value.matrix]

variable [BigLength Λ]

variable (N) in
def rankOn (m : Matrix α β G.Oᵐᵒᵖ) : ℝ := rlen Λ ((Submodule.pi .univ fun _ => N).map (rows Q m))

abbrev restrictLength (f : Λ →+* Λ') : BigLength Λ' where
  elen M := elen ((ModuleCat.restrictScalars f).obj M)
  elength_zero z := BigLength.elength_zero (Functor.map_isZero _ z)
  elength_add S h := moduleLength_eq_add_of_exact (L := (ModuleCat.restrictScalars f).obj S.X₁)
    (N := (ModuleCat.restrictScalars f).obj S.X₃) (M := (ModuleCat.restrictScalars f).obj S.X₂)
    (f := ((ModuleCat.restrictScalars f).map S.f).hom) (g := ((ModuleCat.restrictScalars f).map S.g).hom)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 h.exact) h.moduleCat_injective_f h.moduleCat_surjective_g
  elength_le_iSup_fg M := (BigLength.elength_le_iSup_fg _).trans <| iSup₂_le fun N ⟨(s : Finset M), e⟩ => le_iSup₂_of_le (Submodule.span Λ' (s : Set M)) ⟨s, rfl⟩ <|
    (moduleLength_range_le ((ModuleCat.restrictScalars f).map (ModuleCat.ofHom (Submodule.span Λ' (s : Set M)).subtype)).hom).trans'
      (moduleLength_mono (e.ge.trans (Submodule.span_le.2 fun x m => LinearMap.mem_range.2 ⟨⟨x, Submodule.subset_span m⟩, rfl⟩)))
  elength_pi_le M := BigLength.elength_pi_le fun n => (ModuleCat.restrictScalars f).obj (M n)
  elength_le_iSup_quot M N a z := BigLength.elength_le_iSup_quot ((ModuleCat.restrictScalars f).obj M) (fun n => ⟨(N n).toAddSubmonoid, fun c _ => (N n).smul_mem (f c)⟩) a
    (eq_bot_iff.2 fun _ m => z.le ((Submodule.mem_iInf _).2 ((Submodule.mem_iInf _).1 m :)))
  elength_limOne_le M g := BigLength.elength_limOne_le (fun n => (ModuleCat.restrictScalars f).obj (M n)) fun n => ((ModuleCat.restrictScalars f).map (ModuleCat.ofHom (g n))).hom

theorem exists_length (f : Λ →+* Λ') : ∃ _ : BigLength Λ', ∀ {M M' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ' M'] (e : M ≃+ M'),
    (∀ r x, e (r • x) = f r • e x) → moduleLength Λ M = moduleLength Λ' M' :=
  ⟨restrictLength f, fun {_ M'} _ _ _ _ e h => moduleLength_congr (N := (ModuleCat.restrictScalars f).obj (.of Λ' M')) { e with map_smul' := h }⟩

open BigLength (finite) in
open scoped ModuleCat.Algebra in
theorem exists_rank_algebra {O M : Type} [Ring O] [Algebra Qbar O] [Algebra Qbar Λ] [AddCommGroup M] [Module Λ M] (fin : moduleLength Λ M ≠ ⊤) (pos : 0 < rlen Λ M) (ρ : O →+* Module.End Λ M)
    (h : ∀ c x, ρ (algebraMap Qbar O c) x = algebraMap Qbar Λ c • x) : ∃ (N : NeumannAlg Qbar) (φ : O →+* N), ∀ {α β : Type} [Fintype α] [Fintype β] (m : Matrix β α O),
      rlen Λ (LinearMap.pi fun b => ∑ a, ρ (m b a) ∘ₗ .proj (φ := fun _ => M) a).range = rlen Λ M * mrank (m.map φ) := by
  have : HasFiniteBiproducts (finite Λ).FullSubcategory := Abelian.hasFiniteBiproducts
  let X : (finite Λ).FullSubcategory := ⟨.of Λ M, fin.lt_top⟩
  let σ : O →ₐ[Qbar] End X := { toFun x := ObjectProperty.homMk (ModuleCat.ofHom (ρ x)), map_one' := by rw [map_one]; rfl, map_zero' := by rw [map_zero]; rfl
                                map_mul' _ _ := by rw [map_mul]; rfl, map_add' _ _ := by rw [map_add]; rfl
                                commutes' c := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (h c))) }
  obtain ⟨N, φ, e⟩ := exists_neumann σ pos
  refine ⟨N, φ, fun {α β} _ _ m => Eq.trans ?_ (e m)⟩
  have (α : Type) [Fintype α] : ∃ e : (⨁ fun _ : α => X).obj ≃ₗ[Λ] α → M, ∀ x a, e x a = (biproduct.π (fun _ => X) a).hom x :=
    ⟨((finite Λ).ι.mapBiproduct _ ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv, fun x a => by
      have := congr(((finite Λ).ι.mapBiproduct fun _ : α => X).hom ≫ $((Iso.inv_comp_eq _).1 (ModuleCat.biproductIsoPi_inv_comp_π ((finite Λ).ι.obj ∘ fun _ : α => X) a)))
      exact congr($(this.symm.trans (biproduct.lift_π _ a)) x)⟩
  obtain ⟨i, hi⟩ := this α
  obtain ⟨j, hj⟩ := this β
  have : j.toLinearMap ∘ₗ (FormsAsCovers.Hall.mat σ.toRingHom m).hom.hom = (LinearMap.pi fun b => ∑ a, ρ (m b a) ∘ₗ .proj (φ := fun _ => M) a) ∘ₗ i.toLinearMap := by
    ext x b
    have : FormsAsCovers.Hall.mat σ.toRingHom m ≫ biproduct.π _ b = ∑ a, biproduct.π _ a ≫ (σ (m b a)).asHom := (biproduct.matrix_π ..).trans biproduct.desc_eq
    simpa [hi, hj, σ] using congr($(((finite Λ).ι.congr_map this).trans (Functor.map_sum ..)) x)
  rw [BigLength.rank_eq, erank, ← Jets.moduleLength_map₂ j.toLinearMap j.injective, ← LinearMap.range_comp, this, LinearEquiv.range_comp]; rfl

open TensorProduct in
theorem exists_rank_module {O M : Type} [Ring O] [Algebra Qbar O] [AddCommGroup M] [Module Λ M] (pos : 0 < rlen Λ M) (ρ : O →+* Module.End Λ M) :
    ∃ (N : NeumannAlg Qbar) (φ : O →+* N), ∀ {α β : Type} [Fintype α] [Fintype β] (m : Matrix β α O),
      rlen Λ (LinearMap.pi fun b => ∑ a, ρ (m b a) ∘ₗ .proj (φ := fun _ => M) a).range = rlen Λ M * mrank (m.map φ) := by
  let := Module.compHom M (ρ.comp (algebraMap Qbar O))
  let ρ' (x : O) : Module.End Qbar M := ⟨ρ x, fun c q => congr($((Algebra.commute_algebraMap_right c x).map ρ) q)⟩
  let C := Subalgebra.centralizer Qbar (.range ρ')
  obtain ⟨_, same⟩ := exists_length (Λ' := C) ⟨⟨⟨fun r : Λ => ⟨⟨⟨(r • ·), smul_add r⟩, fun c q => (map_smul (ρ _) r q).symm⟩, Set.forall_mem_range.2 fun x => LinearMap.ext (map_smul (ρ x) r)⟩,
    by ext; simp⟩, fun _ _ => by ext; simp [mul_smul]⟩, by ext; simp, fun _ _ => by ext; simp [add_smul]⟩
  have len := same (.refl M) fun _ _ => rfl
  obtain ⟨σ, h⟩ : ∃ σ : O →+* Module.End C M, ∀ x q, σ x q = ρ x q :=
    ⟨⟨⟨⟨fun x => ⟨ρ x, fun c q => congr($(c.2 _ ⟨x, rfl⟩) q)⟩, by ext; simp⟩, fun _ _ => by ext; simp⟩, by ext; simp, fun _ _ => by ext; simp⟩, fun _ _ => rfl⟩
  unfold rlen at *
  rw [len] at pos ⊢
  obtain ⟨N, φ, e⟩ := exists_rank_algebra (ENNReal.toReal_pos_iff.1 pos).2.ne pos σ fun _ _ => h ..
  exact ⟨N, φ, fun m => (congrArg _ (same (.addSubmonoidCongr (AddSubmonoid.ext (by simp [funext_iff, h]))) fun _ _ => rfl)).trans (e m)⟩

theorem mrank_op {R : Type} [Ring R] [Norm R] [Neumann R] (m : Matrix α β Rᵐᵒᵖ) : mrank m = mrank (.of fun b a => (m a b).unop) := by
  have : IsMatrixRank fun α β _ _ (m : Matrix α β Rᵐᵒᵖ) => mrank (.of fun b a => (m a b).unop) := by
    refine ⟨fun a b c => ?_, fun a b => ?_⟩
    · have {α β γ : Type} [Fintype β] (m : Matrix α β Rᵐᵒᵖ) (n : Matrix β γ Rᵐᵒᵖ) :
          (Matrix.of fun b a => ((m * n) a b).unop) = (Matrix.of fun b a => (n a b).unop) * Matrix.of fun b a => (m a b).unop := by ext; simp [Matrix.mul_apply]
      grw [this, this, mrank_mul_le_right, mrank_mul_le_left]
    · rw [← mrank_fromBlocks]; congr 1; ext (_ | _) (_ | _) <;> rfl
  rw [this.eq m]; simp [mrank_unique]

variable {Q} in
theorem exists_rank (h : Q.Whole N) (pos : 0 < rlen Λ N) : ∃ (R : NeumannAlg Qbar) (φ : G.Oᵐᵒᵖ →+* R), ∀ {α β : Type} [Fintype α] [Fintype β] (m : Matrix α β _),
    rankOn Q N m / rlen Λ N = mrank (m.map φ) := by
  obtain ⟨R, φ, e⟩ := exists_rank_module (O := G.O) pos ⟨⟨⟨fun x => (Q.op x).restrict (h x), by ext; simp⟩, fun _ _ => by ext; simp⟩, by ext; simp, fun _ _ => by ext; simp⟩
  refine ⟨.of Rᵐᵒᵖ, φ.op, fun {α β} _ _ m => ?_⟩
  rw [div_eq_iff pos.ne', mul_comm]
  refine Eq.trans ?_ ((e (.of fun b a => (m a b).unop)).trans (congrArg _ (mrank_op _).symm))
  refine congrArg ENNReal.toReal (Eq.trans (congrArg (fun V : Submodule .. => moduleLength Λ V) ?_) (Jets.moduleLength_map₂ (N.subtype.compLeft β) N.injective_subtype.comp_left))
  rw [show Submodule.pi .univ (fun _ => N) = (N.subtype.compLeft α).range by simp [LinearMap.range_compLeft], ← LinearMap.range_comp, ← LinearMap.range_comp]
  exact congrArg _ (LinearMap.ext fun _ => funext (by simp [rows_apply]))

structure Sight {T : Type} (l : Ultrafilter T) {G : T → Local A} {Λ : T → Type} [∀ t, Ring (Λ t)] [∀ t, BigLength (Λ t)] (Q : ∀ t, (G t).Value (Λ t))
    (N : ∀ t, Submodule (Λ t) (Q t)) where
  {carrier : Type}
  [ring : Ring carrier]
  [norm : Norm carrier]
  [neumann : Neumann carrier]
  ψ : (∀ t, (G t).Oᵐᵒᵖ) →+* carrier
  tendsto {α β : Type} [Fintype α] [Fintype β] (m : ∀ t, Matrix α β _) :
    Tendsto (fun t => rankOn (Q t) (N t) (m t) / rlen (Λ t) (N t)) l (𝓝 (mrank (.of fun a b => ψ (m · a b))))

attribute [instance] Sight.ring Sight.norm Sight.neumann

theorem exists_sight {T : Type} (l : Ultrafilter T) {G : T → Local A} {Λ : T → Type} [∀ t, Ring (Λ t)] [∀ t, BigLength (Λ t)] {Q : ∀ t, (G t).Value (Λ t)}
    {N : ∀ t, Submodule (Λ t) (Q t)} (h : ∀ t, (Q t).Whole (N t)) (pos : ∀ t, 0 < rlen (Λ t) (N t)) : Nonempty (Sight l Q N) := by
  choose R φ e using fun t => exists_rank (h t) (pos t)
  exact ⟨(Neumann.Ultra.mk l (R := (R ·))).comp (.pi fun t => (φ t).comp (Pi.evalRingHom _ t)), fun m =>
    (tendsto_mrank l (Neumann.Ultra.mk l) (Neumann.Ultra.tendsto_norm l) fun t => (m t).map (φ t)).congr fun t => (e t _).symm⟩

end GaussianVarieties.Transfer
