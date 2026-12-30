import Gln.GaussianModel.Ramanujan.Averaging.Poles.Defs
import Gln.GaussianModel.Ramanujan.Sheaf.Abelian
import Gln.GaussianModel.Ramanujan.Sheaf.Elements
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Functoriality

noncomputable section

namespace RamanujanBound.Descent

open CategoryTheory Variety GrMod

variable {k : Type} [CommRing k] {X : Variety k} {C : Type*} [Category C] [Preadditive C] {R : Type} [Ring R] {N : X.Sheaf C}
  {U : C ⥤ ModuleCat.{0} R} [U.Additive]

theorem exists_subsheaf (P : Submodule X.A (N.mod U)) (h : ∀ r, ∀ m ∈ P, N.op U r m ∈ P) :
    ∃ (M : X.Sheaf (ModuleCat.{0} R)) (f : M ⟶ N.map U), (∀ a, Function.Injective (f.app a)) ∧ ∀ a m, (∃ t, f.app a t = m) ↔ N.of U a m ∈ P := by
  let S a : Submodule R (U.obj (N.obj a)) := ⟨P.toAddSubmonoid.comap (N.of U a), fun r m e => by simpa using h r _ e⟩
  have e a b x : ∀ m ∈ S a, (U.map (N.act a b x)).hom m ∈ S b := fun m e => by
    change N.of U b (U.map (N.act a b x) m) ∈ P
    rw [← N.act_decompose, N.of_act U (SetLike.coe_mem _)]; exact P.smul_mem _ e
  refine ⟨⟨fun a => .of R (S a), fun a b => .mk' (fun x => ModuleCat.ofHom (LinearMap.restrict _ (e a b x))) fun _ _ => ?_, fun hx n => ?_,
    fun _ => ?_, fun c y hx n => ?_⟩, ⟨fun a => ModuleCat.ofHom (S a).subtype, fun _ _ _ => rfl⟩, fun _ => Subtype.val_injective,
    fun a m => ⟨fun e => e.choose_spec ▸ e.choose.2, fun e => ⟨⟨m, e⟩, rfl⟩⟩⟩ <;> ext
  exacts [by simp, by simp [N.act_of_ne hx n], by simp, by simp [N.act_mul c y hx n]]

theorem exists_bounded_poles {h : X.G} {σ : X.A} {m D c : ℕ} {ε : ℝ} (p : (N.mod U).SmallPoles h σ m ε D c) (hσ : σ ∈ X.deg (m • h)) (j : ℕ) :
    ∃ (M : X.Sheaf (ModuleCat.{0} R)) (f : M ⟶ N.map U), (∀ a, Function.Injective (f.app a)) ∧
      (∀ b l : ℕ, ε * b + c ≤ (j + l : ℕ) * m → ∀ a, l • m • h + b • h = a → ∀ x, ∃ t, f.app a t = U.map (N.act (b • h) a (σ ^ l)) x) ∧
      ∀ i b : ℕ, ∀ x ∈ ((M.mod (𝟭 _)).H (i + 1)).deg (b • h), σ ^ (c + j) • x = 0 := by
  let P := (N.mod U).spanDeg {D • h}
  obtain ⟨M, f, inj, range⟩ := exists_subsheaf (P.comap (LinearMap.lsmul _ _ (σ ^ j))) fun r x e => by
    have : P ≤ P.comap (N.op U r).hom := Mod.spanDeg_le.2 fun _ b _ e => Mod.mem_spanDeg ((N.op U r).map_mem e) b
    simpa using this e
  refine ⟨M, f, inj, fun b l le a e x => (range _ _).2 ?_, fun i b x d => ?_⟩
  · rw [← N.smul_of U (SetLike.pow_mem_graded l hσ) e]
    simpa [pow_add, mul_smul, smul_comm (σ ^ j)] using p.poles b _ le _ (N.of_mem U x)
  obtain ⟨ι, of⟩ : ∃ ι : M.mod (𝟭 _) ⟶ N.mod U, ∀ a y, ι.hom (M.of (𝟭 _) a y) = N.of U a (f.app a y) :=
    ⟨M.descHom (𝟭 _) _ (fun a => (N.of U a).comp (f.app a).hom.toAddMonoidHom)
      (fun a b x hx y => (congrArg (N.of U b) congr($(f.comm a b x) y)).trans (N.of_act U hx _)) fun _ _ => N.of_mem U _, fun _ _ => descHom_of ..⟩
  have part a y : N.part U a (ι.hom y) = f.app a (M.part (𝟭 _) a y) := by
    induction y using mod_induction with
    | add _ _ a b => simp only [map_add, a, b]
    | of b y => obtain rfl | n := eq_or_ne b a; exacts [by rw [of, N.part_of, M.part_of], by simp [of, part_of_ne _ _ n]]
  have hι : Function.Injective ι.hom := fun y z e => M.part_ext _ fun a => inj a (by rw [← part, ← part, e])
  have mem y : (σ ^ j • ι.hom) y ∈ P := by
    induction y using mod_induction with
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | of a y => rw [LinearMap.smul_apply, of]; exact (range a _).1 ⟨y, rfl⟩
  have le : P ≤ ι.hom.range := Mod.spanDeg_le.2 fun a b y e => by
    obtain ⟨y, rfl⟩ := (N.mem_deg U).1 e
    obtain ⟨t, rfl⟩ := (range a y).2 (P.smul_mem _ (Mod.mem_spanDeg e b))
    exact ⟨_, of a t⟩
  let u := (σ ^ j • ι.hom).codRestrict P mem
  let v := (LinearEquiv.ofInjective _ hι).symm.toLinearMap ∘ₗ Submodule.inclusion le
  have e : v ∘ₗ u = LinearMap.lsmul _ _ (σ ^ j) := LinearMap.ext fun y => hι (by simp [u, v])
  have z := p.higher i (b + j * m) (X.mapH _ u x) (add_smul b (j * m) h ▸ Mod.mapH_mem (N := (N.mod U).sub P) (fun g y e => by
    rw [add_comm, mul_smul]; exact (N.mod U).smul_mem (SetLike.pow_mem_graded j hσ) (ι.map_mem e)) d)
  rw [pow_add, mul_smul, ← mapH_lsmul (σ ^ j) x, ← e, ← mapH_mapH, ← map_smul]
  exact (congrArg _ z).trans (map_zero _)

end RamanujanBound.Descent
