import Gln.GaussianModel.Varieties.CycleClasses.KoszulDefect
import Gln.GaussianModel.Varieties.Relation.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory TensorProduct
open Omega (rows)

variable {R κ κ' : Type} [OpField R] [Algebra Qbar R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S] [Fintype κ] [Fintype κ'] {M M' : X.Rep R}
  {V : Submodule R (κ → R ⊗[Qbar] S.Ring)} {V' : Submodule R (κ' → R ⊗[Qbar] S.Ring)}

structure Realises (M : X.Rep R) (V : Submodule R (κ → R ⊗[Qbar] S.Ring)) (ι : M →ₗ[R] κ → R ⊗[Qbar] S.Ring) : Prop where
  inj : Injective ι
  smul (f : S.Poly Qbar) (m : M) (k : κ) : ι (e.reduce f • m) k = ι m k * 1 ⊗ₜ S.reduce f
  level (g : S.ι → ℤ) : (level M (e.degree g)).map ι = rows S R κ g ⊓ V

def Stable (V : Submodule R (κ → R ⊗[Qbar] S.Ring)) : Prop := ∀ f, ∀ v ∈ V, (v · * 1 ⊗ₜ f) ∈ V

variable (X) in
theorem exists_ringEquiv : ∃ i : X.A ≃ₐ[Qbar] S.Ring, ∀ f, i (e.reduce f) = S.reduce f := by
  have k (f) : S.reduce f = 0 ↔ f ∈ S.ideal Qbar := Ideal.Quotient.eq_zero_iff_mem
  exact ⟨.ofBijective (e.desc S.reduce fun f => (k f).2) ⟨(injective_iff_map_eq_zero _).2 (e.surjective.forall.2 (by simp [k, e.reduce_eq_zero])),
    (Ideal.Quotient.mk_surjective (I := S.ideal Qbar)).forall.2 fun f => ⟨_, e.desc_reduce _ _ f⟩⟩, by simp⟩

variable (X R κ) in
theorem exists_realises_top : ∃ (M : X.Rep R) (ι : _), Realises M (⊤ : Submodule R (κ → _)) ι ∧ M = .pi fun _ : κ => X.O.times R R := by
  obtain ⟨i, h⟩ := exists_ringEquiv X
  let j : X.A ⊗[Qbar] R ≃ₗ[Qbar] R ⊗[Qbar] S.Ring := i.toLinearEquiv.rTensor R ≪≫ₗ TensorProduct.comm ..
  have hj (a r) : j (a ⊗ₜ r) = r ⊗ₜ i a := rfl
  have mem (g z) : z ∈ (S.sections g).baseChange R ↔ z ∈ (X.O.timesDeg R (e.degree g)).map j.1 := by
    constructor
    · rintro ⟨z, rfl⟩
      refine z.inductionOn (fun r ⟨_, f, m, k⟩ => ⟨_, Mod.tmul_mem_times (M := X.O) (e.reduce_mem m) r, (hj ..).trans (congrArg _ ((h f).trans k))⟩) fun _ _ a b => ?_
      rw [map_add]; exact add_mem a b
    · rintro ⟨z, m, rfl⟩
      refine Mod.times_induction (M := X.O) m (fun a m r => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
      obtain ⟨f, l, rfl⟩ := (e.deg_eq g).le m
      exact Submodule.tmul_mem_baseChange_of_mem r ⟨f, l, (h f).symm⟩
  refine ⟨.pi fun _ : κ => X.O.times R R, ?_⟩
  let _ := Variety.Rep.instModuleCarrier (.pi fun _ : κ => X.O.times R R)
  refine ⟨⟨⟨fun m k => j (m k), fun _ _ => funext fun _ => j.map_add ..⟩, fun r m => funext fun k => ?_⟩, ⟨j.injective.comp_left, fun f m k => ?_, fun g => ?_⟩, rfl⟩
  · exact TensorProduct.inductionOn (motive := fun z => j (X.O.actTimes R R r z) = r • j z) (m k) (fun _ _ => rfl) fun _ _ a b => by simp only [map_add, a, b, smul_add]
  · exact TensorProduct.inductionOn (motive := fun z => j (e.reduce f • z) = j z * 1 ⊗ₜ S.reduce f) (m k) (by simp [smul_tmul', hj, h, mul_comm])
      fun _ _ a b => by simp only [map_add, a, b, smul_add, add_mul]
  · refine le_antisymm (fun _ ⟨m, a, b⟩ => b ▸ ⟨fun k _ => (mem ..).2 ⟨_, Mod.mem_pi.1 a k, rfl⟩, trivial⟩) fun z h => ?_
    choose m a b using fun k => (mem ..).1 (h.1 k trivial)
    exact ⟨m, Mod.mem_pi.2 a, funext b⟩

theorem Realises.of_parts {ι : M →ₗ[R] κ → R ⊗[Qbar] S.Ring} (inj : ∀ g, ∀ m ∈ M.deg (e.degree g), ι m = 0 → m = 0) (smul : ∀ f m k, ι (e.reduce f • m) k = ι m k * 1 ⊗ₜ S.reduce f)
    (level : ∀ g, (Class.level M (e.degree g)).map ι = rows S R κ g ⊓ V) : Realises M V ι := by
  obtain ⟨Q, j, q, -⟩ := exists_realises_top R κ X
  choose n a b using fun m => e.degree.surjective.forall (p := fun g => ∃ n ∈ Q.deg g, j n = ι (M.proj g m)).2 fun g =>
    (q.level g).ge ⟨((level g).le ⟨_, M.proj_mem _ m, rfl⟩).1, trivial⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun m z => ?_, smul, level⟩
  classical
  rw [← DirectSum.sum_support_decompose M.deg m] at z ⊢
  have : ∑ g ∈ (DirectSum.decompose M.deg m).support, n m g = 0 := q.inj (by simp only [map_sum, b, map_zero] at z ⊢; exact z)
  refine Finset.sum_eq_zero (e.degree.surjective.forall.2 fun g h => inj g _ (Subtype.prop _) ((b m _).symm.trans ((congrArg j ?_).trans j.map_zero)))
  simpa only [map_sum, Q.proj_eq_ite (a _ _), Finset.sum_ite_eq', h, ite_true, map_zero] using congrArg (Q.proj (e.degree g)) this

variable (X) in
theorem Stable.exists_realises (h : Stable V) : ∃ (M : X.Rep R) (ι : _), Realises M V ι := by
  obtain ⟨F, ι, r, -⟩ := exists_realises_top R κ X
  let P := Submodule.span X.A {m : F | ι m ∈ V ∧ ∃ g, m ∈ F.deg g}
  have : F.Homog P := F.homog_span fun _ => And.right
  let M := F.sub P fun c => show P ≤ P.comap (F.act c) from Submodule.span_le.2 fun m k =>
    Submodule.subset_span ⟨Set.mem_of_eq_of_mem (ι.map_smul c m) (V.smul_mem c k.1), k.2.imp fun _ => F.act_mem c⟩
  have mem (m) (k : m ∈ P) : ι m ∈ V := by
    induction k using Submodule.span_induction with
    | mem _ k => exact k.1
    | zero => simp
    | add _ _ _ _ a b => simpa using add_mem a b
    | smul a m _ k => obtain ⟨f, rfl⟩ := e.surjective a; exact Set.mem_of_eq_of_mem (funext (r.smul f m)) (h _ _ k)
  refine ⟨M, ι ∘ₗ Variety.Rep.Hom.lin (E := M) (F.incl ..), r.inj.comp Subtype.val_injective, fun f m => r.smul f m.1, fun g =>
    le_antisymm (fun _ ⟨m, a, b⟩ => b ▸ ⟨((r.level g).le ⟨m.1, a, rfl⟩).1, mem _ m.2⟩) fun z k => ?_⟩
  obtain ⟨m, a, rfl⟩ := (r.level g).ge ⟨k.1, trivial⟩
  exact ⟨⟨m, Submodule.subset_span ⟨k.2, _, a⟩⟩, a, rfl⟩

namespace Realises
variable {ι ι'} (r : Realises M V ι) (r' : Realises M' V' ι')
include r

def part (g) : M.Part (e.degree g) ≃ₗ[R] ↥(rows S R κ g ⊓ V) := (levelPart M _).symm ≪≫ₗ Submodule.equivMapOfInjective ι r.inj _ ≪≫ₗ .ofEq _ _ (r.level g)

theorem dim (g) : dim M (e.degree g) = rdim R ↥(rows S R κ g ⊓ V) := realModuleDim_congr (r.part g)

theorem spaced (h : ∀ g, Module.Finite R ↥(rows S R κ g ⊓ V)) : Spaced M :=
  ⟨e.degree.surjective.forall.2 fun g => Rep.Space.congr ⟨h g, inferInstance⟩ (r.part g).symm⟩

theorem defect [Spaced M] (u g) : let C := Submodule.pi .univ fun T : Finset (Fin (S.width + 1)) => rows S R κ (fun i => g i + T.card * u i) ⊓ V
    defect M (e.axes u).form (e.degree g) = rdim R C - 2 * rdim R (C.map (Jets.kos fun j => (LinearMap.mulRight R (1 ⊗ₜ S.reduce (S.axes Qbar u j))).compLeft κ)) := by
  intro C
  have k (T : Finset (Fin (S.width + 1))) : e.degree g + ∑ j ∈ T, ((e.axes u).form j).deg = e.degree fun i => g i + T.card * u i := by
    simp only [System.form, Finset.sum_const, Embedded.axes, Embedded.unit, ← map_nsmul, ← map_add]; rfl
  have a : C = (chains M (e.axes u).form (e.degree g)).map (ι.compLeft _) := by
    simp only [C, chains, k, ← r.level]; exact SetLike.ext' (Set.piMap_image_univ_pi (fun _ => ι) _).symm
  have b : (Jets.kos fun j => (LinearMap.mulRight R (1 ⊗ₜ S.reduce (S.axes Qbar u j))).compLeft κ) ∘ₗ ι.compLeft _ = ι.compLeft _ ∘ₗ diff M (e.axes u).form :=
    LinearMap.ext fun c => (Jets.kos_comp (fun _ _ => funext (r.smul _ _)) c).symm
  rw [(defect_eq ..).2, a, ← Submodule.map_comp, b, Submodule.map_comp, ← realModuleDim_congr (Submodule.equivMapOfInjective (ι.compLeft _) r.inj.comp_left _),
    ← realModuleDim_congr (Submodule.equivMapOfInjective (ι.compLeft _) r.inj.comp_left _)]

include r' in
theorem exists_hom_twist (φ : (κ → R ⊗[Qbar] S.Ring) →ₗ[R] κ' → R ⊗[Qbar] S.Ring) (c : ∀ f v k, φ (v · * 1 ⊗ₜ f) k = φ v k * 1 ⊗ₜ f) {d}
    (h : ∀ g, ∀ v ∈ rows S R κ g ⊓ V, φ v ∈ rows S R κ' (g + d) ⊓ V') : ∃ u : M ⟶ M'.twist (e.degree d), ∀ m, ι' (u m) = φ (ι m) := by
  have k : ∀ g, ∀ m ∈ M.deg g, ∃ n ∈ M'.deg (g + e.degree d), ι' n = φ (ι m) := e.degree.surjective.forall.2 fun g m a =>
    map_add e.degree g d ▸ (r'.level _).ge (h g _ ((r.level g).le ⟨m, a, rfl⟩))
  have this (m) : ∃ n, ι' n = φ (ι m) := by
    classical
    rw [← DirectSum.sum_support_decompose M.deg m]
    exact (ι'.range.comap (φ ∘ₗ ι)).sum_mem fun g _ => (k g _ (Subtype.prop _)).imp fun _ => And.right
  choose u hu using this
  exact ⟨⟨⟨⟨⟨u, fun _ _ => r'.inj (by simp [hu])⟩, e.surjective.forall.2 fun f m => r'.inj (funext fun k => by simp [hu, r'.smul, funext (r.smul f m), c])⟩,
    fun a => have ⟨_, a, b⟩ := k _ _ a; Set.mem_of_eq_of_mem (r'.inj ((hu _).trans b.symm)) a⟩,
    fun c m => r'.inj (show ι' (u (c • m)) = ι' (c • u m) by simp [hu])⟩, hu⟩

include r' in
theorem exists_hom (φ : (κ → R ⊗[Qbar] S.Ring) →ₗ[R] κ' → R ⊗[Qbar] S.Ring) (c : ∀ f v k, φ (v · * 1 ⊗ₜ f) k = φ v k * 1 ⊗ₜ f)
    (h : ∀ g, ∀ v ∈ rows S R κ g ⊓ V, φ v ∈ rows S R κ' g ⊓ V') : ∃ u : M ⟶ M', ∀ m, ι' (u m) = φ (ι m) :=
  have ⟨u, k⟩ := r.exists_hom_twist r' φ c (d := 0) (by simpa only [add_zero])
  ⟨⟨⟨u.hom, fun m => (congrArg M'.deg (by simp)).le (u.mod.map_mem m : _ ∈ M'.deg (_ + e.degree 0))⟩, u.comm⟩, k⟩

omit r' in
theorem exists_bijective {V' : Submodule R (κ → R ⊗[Qbar] S.Ring)} {ι'} (r' : Realises M' V' ι') (h : ∀ g, rows S R κ g ⊓ V = rows S R κ g ⊓ V') : ∃ u : M ⟶ M', Bijective u.hom :=
  have ⟨u, a⟩ := r.exists_hom r' .id (fun _ _ _ => rfl) fun g _ m => (h g).le m
  have ⟨v, b⟩ := r'.exists_hom r .id (fun _ _ _ => rfl) fun g _ m => (h g).ge m
  ⟨u, bijective_iff_has_inverse.2 ⟨v.hom, fun m => r.inj ((b _).trans (a m)), fun m => r'.inj ((a _).trans (b m))⟩⟩

end Realises

end GaussianVarieties.Class
