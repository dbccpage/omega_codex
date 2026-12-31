import Gln.GaussianModel.Ramanujan.Laminations.Operators.Defs
import Gln.GaussianModel.Ramanujan.Sheaf.Elements

noncomputable section

namespace RamanujanBound.Variety.Alg

open CategoryTheory GrMod

variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} (𝒜 : X.Alg) (f : Map Y X) {D : Type} [SmallCategory D] [Abelian D]

structure Action (M : Y.Sheaf D) where
  ρ : 𝒜.B →+* Module.End Y.A M.el
  ρ_algebraMap (a : X.A) (m : M.el) : ρ (algebraMap X.A _ a) m = f.ring a • m
  ρ_mem {g : X.G} {a : Y.G} {x : 𝒜.B} {m : M.el} : x ∈ 𝒜.deg g → m ∈ M.el.deg a → ρ x m ∈ M.el.deg (f.deg g + a)
  ρ_op (x : 𝒜.B) (r : FreydMitchellRing D) (m : M.el) : ρ x (M.op (FreydMitchellEmbedding D) r m) = M.op (FreydMitchellEmbedding D) r (ρ x m)

namespace Action

variable {𝒜 f}

section
variable {M N : Y.Sheaf D} (α : 𝒜.Action f M) (β : 𝒜.Action f N) {g : X.G} {a b : Y.G} {x : 𝒜.B}

theorem ρ_smul (c : X.A) (x : 𝒜.B) (m : M.el) : α.ρ (c • x) m = f.ring c • α.ρ x m := by
  rw [Algebra.smul_def, map_mul, Module.End.mul_apply, α.ρ_algebraMap]

private theorem part_op (r : FreydMitchellRing D) (m : M.el) : M.part (FreydMitchellEmbedding D) b (M.op (FreydMitchellEmbedding D) r m) = r • M.part (FreydMitchellEmbedding D) b m := by
  induction m using mod_induction with
  | add m n hm hn => simp only [map_add, smul_add, hm, hn]
  | of a m => obtain rfl | h := eq_or_ne a b <;> simp [part_of_ne, *]

def act (a b : Y.G) : 𝒜.B →+ (M.obj a ⟶ M.obj b) :=
  .mk' (fun x => (FreydMitchellEmbedding D).preimage <| ModuleCat.ofHom
    { toFun m := M.part (FreydMitchellEmbedding D) b (α.ρ x (M.of (FreydMitchellEmbedding D) a m))
      map_add' := by simp
      map_smul' r m := by rw [← op_of, α.ρ_op, part_op]; rfl })
    fun x y => (FreydMitchellEmbedding D).map_injective (by ext; simp)

theorem act_apply (m) : (FreydMitchellEmbedding D).map (α.act a b x) m = M.part (FreydMitchellEmbedding D) b (α.ρ x (M.of (FreydMitchellEmbedding D) a m)) := by simp [act]

theorem of_act (hx : x ∈ 𝒜.deg g) (e : f.deg g + a = b) (m) : M.of (FreydMitchellEmbedding D) b ((FreydMitchellEmbedding D).map (α.act a b x) m) = α.ρ x (M.of (FreydMitchellEmbedding D) a m) := by
  rw [act_apply, of_part]
  exact Mod.proj_of_mem _ (e ▸ α.ρ_mem hx (M.of_mem _ m))

theorem act_of_ne (hx : x ∈ 𝒜.deg g) (e : f.deg g + a ≠ b) : α.act a b x = 0 := (FreydMitchellEmbedding D).map_injective <| by
  ext m
  obtain ⟨n, h⟩ := (M.mem_deg _).1 (α.ρ_mem hx (M.of_mem _ m))
  simpa [act_apply, h] using M.part_of_ne (FreydMitchellEmbedding D) e n

theorem act_algebraMap (c : X.A) : α.act a b (algebraMap X.A _ c) = M.act a b (f.ring c) := (FreydMitchellEmbedding D).map_injective <| by
  ext m
  rw [act_apply, ρ_algebraMap]
  induction f.ring c using Y.O.induction with
  | add x y hx hy => simp [add_smul, hx, hy]
  | mem g y hy =>
    by_cases e : g + a = b
    · rw [M.smul_of _ hy e, part_of]
    · simp [M.smul_of _ hy rfl, M.part_of_ne _ e, M.act_of_ne hy e]

theorem act_comm (φ : M ⟶ N) (h : ∀ m, φ.el (α.ρ x m) = β.ρ x (φ.el m)) : α.act a b x ≫ φ.app b = φ.app a ≫ β.act a b x :=
  (FreydMitchellEmbedding D).map_injective <| by
    ext m
    simpa [act_apply] using congrArg (N.part (FreydMitchellEmbedding D) b) (h (M.of (FreydMitchellEmbedding D) a m))

end

variable {M N : X.Sheaf D} (α : 𝒜.Action (.id X) M) (β : 𝒜.Action (.id X) N)

abbrev module : GrMod 𝒜.deg D where
  obj := M.obj
  act := α.act
  act_of_ne := α.act_of_ne
  act_one a := (FreydMitchellEmbedding D).map_injective (by ext; simp [act_apply])
  act_mul c y hx e := (FreydMitchellEmbedding D).map_injective <| by
    ext m
    rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, act_apply, act_apply, α.of_act hx e, map_mul]; rfl

theorem module_restrict : α.module.restrict (𝒜' := X.deg) (.id _) (algebraMap X.A 𝒜.B) (fun _ _ => 𝒜.algebraMap_mem) = M := by
  have (act h₁ h₂ h₃) (h : act = M.act) : GrMod.mk M.obj act @h₁ h₂ @h₃ = M := by subst h; rfl
  exact this _ _ _ _ (funext₂ fun a b => AddMonoidHom.ext fun x => (α.act_algebraMap _).trans (M.act_decompose a b x))

@[simps] def hom (φ : M ⟶ N) (h : ∀ x m, φ.el (α.ρ x m) = β.ρ x (φ.el m)) : α.module ⟶ β.module := ⟨φ.app, fun _ _ x => α.act_comm β φ (h x)⟩

@[simps] def eval (m : M.el) : 𝒜.B →ₗ[X.A] M.el := ⟨⟨fun x => α.ρ x m, by simp⟩, fun c x => α.ρ_smul c x m⟩

end Action

end RamanujanBound.Variety.Alg
