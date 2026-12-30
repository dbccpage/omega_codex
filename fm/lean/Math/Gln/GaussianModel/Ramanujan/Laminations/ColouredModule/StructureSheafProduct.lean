import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.VectorSpaceProduct
import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.Growth
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Levels
import Gln.GaussianModel.Ramanujan.Laminations.Germs
import Gln.GaussianModel.Ramanujan.Variety.Smooth.AbsoluteFrobenius

noncomputable section

namespace RamanujanBound.Start

open CategoryTheory TensorProduct Variety GrMod LeafTransversalData

variable {k : Type} [Field k] (X : Variety k) (ι : k →+* k) {D : Type} [SmallCategory D] [Abelian D]

section
variable {X} {E F : X.Sheaf D}

scoped instance : Module (FreydMitchellRing D) E.el :=
  letI : SMul (FreydMitchellRing D) E.el := ⟨fun r m => E.op (FreydMitchellEmbedding D) r m⟩
  have h (r : FreydMitchellRing D) (m : E.el) : r • m = E.op (FreydMitchellEmbedding D) r m := rfl
  .ofMinimalAxioms (fun r => (E.op (FreydMitchellEmbedding D) r).hom.map_add)
    (fun r s m => by simp only [h]; clear h; induction m using mod_induction <;> simp [add_smul, add_add_add_comm, *])
    (fun r s m => by simp only [h]; clear h; induction m using mod_induction <;> simp [mul_smul, *])
    fun m => by simp only [h]; clear h; induction m using mod_induction <;> simp [*]

theorem op_eq_smul (r : FreydMitchellRing D) (m) : E.op (FreydMitchellEmbedding D) r m = r • m := rfl

theorem of_smul (r : FreydMitchellRing D) (a m) : E.of (FreydMitchellEmbedding D) a (r • m) = r • E.of (FreydMitchellEmbedding D) a m := (op_of ..).symm

scoped instance : SMulCommClass X.A (FreydMitchellRing D) E.el := ⟨fun x r m => by simp only [← op_eq_smul, map_smul]⟩

def elementMap (f : E ⟶ F) : E.el →ₗ[FreydMitchellRing D] F.el :=
  ⟨f.el.hom.toAddHom, fun r m => by simpa only [op_eq_smul] using! modMap_op (FreydMitchellEmbedding D) r f m⟩

@[simp] theorem elementMap_apply (f : E ⟶ F) (m) : elementMap f m = f.el m := rfl

end

variable [X.Projective] [Linear k D] (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) {W W' W'' : D}

abbrev sections : X.Sheaf (FGModuleCat.{0} k) :=
  .mk' (fun g => .of k ((whole X).deg g)) (fun _ _ _ h => FGModuleCat.ofHom (mulDeg _ h))
    (fun _ _ x y _ _ => FGModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (add_smul x y m.1)))
    (fun _ _ => FGModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (one_smul X.A m.1)))
    fun _ _ _ x y _ _ _ => FGModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (mul_smul y x m.1))

abbrev roots (g : X.G) : X.Sheaf (FGModuleCat.{0} k) :=
  ((sections X).twist g).restrict (X.frobenius p e).deg (X.frobenius p e).ring fun _ _ => (X.frobenius p e).map_mem

abbrev free (W : D) : X.Sheaf D := (sections X).map (timesLeft ι W)

@[simps] def timesNat (f : W ⟶ W') : timesLeft ι W ⟶ timesLeft ι W' where
  app _ := timesMap ι .id f

variable {X} {a b g : X.G} {x : X.A}

theorem free_act (W : D) (h : x ∈ X.deg (b - a)) : (free X ι W).act a b x = timesMap ι (mulDeg (whole X) h) (𝟙 W) :=
  by rw [map_act, mk'_act h]; rfl

theorem roots_act (W : D) (h : x ∈ X.deg (b - a)) :
    ((roots X p e g).map (timesLeft ι W)).act a b x = (free X ι W).act (p ^ e • a + g) (p ^ e • b + g) (x ^ p ^ e) :=
  by rw [map_act, restrict_act _ _ _ _ h]; rfl

variable (X) in
def freeMap (f : W ⟶ W') : (free X ι W).el →ₗ[FreydMitchellRing D] (free X ι W').el := elementMap ((sections X).mapNat (timesNat ι f))

theorem freeMap_of (f : W ⟶ W') (a m) : freeMap X ι f ((free X ι W).of _ a m) =
    (free X ι W').of _ a ((FreydMitchellEmbedding D).map (timesMap ι (.id : (whole X).deg a →ₗ[k] _) f) m) := modMap_of ..

theorem freeMap_smul (f : W ⟶ W') (x : X.A) (m) : freeMap X ι f (x • m) = x • freeMap X ι f m := by simp only [freeMap, elementMap_apply, map_smul]

theorem freeMap_comp (f : W ⟶ W') (g : W' ⟶ W'') (m) : freeMap X ι (f ≫ g) m = freeMap X ι g (freeMap X ι f m) := by
  induction m using mod_induction with
  | add _ _ a b => simp only [map_add, a, b]
  | of a m => rw [freeMap_of, freeMap_of, freeMap_of, ← ModuleCat.comp_apply, ← Functor.map_comp, timesMap_comp]; rfl

theorem freeMap_add (f g : W ⟶ W') (m) : freeMap X ι (f + g) m = freeMap X ι f m + freeMap X ι g m := by
  induction m using mod_induction with
  | add _ _ a b => simp only [map_add, a, b]; abel
  | of a m => rw [freeMap_of, freeMap_of, freeMap_of, ← map_add, map_add (timesMap ι _), Functor.map_add]; rfl

theorem freeMap_scalar (c : k) (m) : freeMap X ι (ι c • 𝟙 W) m = algebraMap k X.A c • m := by
  induction m using mod_induction with
  | add _ _ a b => simp only [map_add, a, b, smul_add]
  | of a m =>
    have h := SetLike.algebraMap_mem_graded X.deg c
    have h' : algebraMap k X.A c ∈ X.deg (a - a) := by rwa [sub_self]
    rw [freeMap_of, smul_of _ _ h (zero_add a), free_act ι W h', show mulDeg (whole X) h' = c • .id from LinearMap.ext fun m =>
      Subtype.ext (algebraMap_smul X.A c m.1), map_smul, map_smulₛₗ]; rfl

variable {R : Type} [Ring R] [Algebra k R] (ρ : R →+* End W) (hρ : ∀ c, ρ (algebraMap k R c) = ι c • 𝟙 W)

include hρ in
theorem exists_matrices : ∃ π : X.A ⊗[k] R →+* Module.End (FreydMitchellRing D) ((free X ι W).el), ∀ x r m, π (x ⊗ₜ r) m = x • freeMap X ι (ρ r) m := by
  have mul (r s m) : freeMap X ι (ρ (r * s)) m = freeMap X ι (ρ r) (freeMap X ι (ρ s) m) := by rw [map_mul]; exact freeMap_comp ..
  let f : R →+ Module.End (FreydMitchellRing D) ((free X ι W).el) :=
    .mk' (fun r => freeMap X ι (ρ r)) fun r s => LinearMap.ext fun m => by rw [map_add]; exact freeMap_add ..
  obtain ⟨π, h⟩ : ∃ π : X.A ⊗[k] R →+ Module.End (FreydMitchellRing D) ((free X ι W).el), ∀ x r m, π (x ⊗ₜ r) m = x • freeMap X ι (ρ r) m := by
    refine ⟨liftAddHom ((AddMonoidHom.mul.comp (Module.toModuleEnd (FreydMitchellRing D) (S := X.A) _).toAddMonoidHom).compl₂ f) fun c x r =>
      LinearMap.ext fun m => ?_, fun _ _ _ => rfl⟩
    change (c • x) • freeMap X ι (ρ r) m = x • freeMap X ι (ρ (c • r)) m
    rw [Algebra.smul_def c r, mul, hρ, freeMap_scalar, Algebra.smul_def c x, mul_comm, mul_smul]
  refine ⟨{ π with map_one' := LinearMap.ext fun m => (h 1 1 m).trans ?_, map_mul' := fun a b => show π _ = π a * π b from ?_ }, h⟩
  · rw [← (algebraMap k R).map_one, hρ, freeMap_scalar, map_one, one_smul, one_smul]; rfl
  induction a with
  | add _ _ a b => simp only [add_mul, map_add, a, b]
  | tmul x r => induction b with
    | add _ _ a b => simp only [mul_add, map_add, a, b]
    | tmul y s => exact LinearMap.ext fun m => by rw [Algebra.TensorProduct.tmul_mul_tmul, Module.End.mul_apply, h, h, h, mul, freeMap_smul, mul_smul]

variable (X) in
def matrices : X.A ⊗[k] R →+* Module.End (FreydMitchellRing D) ((free X ι W).el) := (exists_matrices ι ρ hρ).choose

theorem matrices_tmul (x r m) : matrices X ι ρ hρ (x ⊗ₜ r) m = x • freeMap X ι (ρ r) m := (exists_matrices ι ρ hρ).choose_spec ..

theorem matrices_algebraMap (x : X.A) (m) : matrices X ι ρ hρ (algebraMap X.A _ x) m = x • m :=
  (matrices_tmul ι ρ hρ x 1 m).trans (by rw [← (algebraMap k R).map_one, hρ, freeMap_scalar, map_one, one_smul])

theorem matrices_mem {v} (hv : v ∈ X.constDeg R g) (e : g + a = b) (w) : matrices X ι ρ hρ v ((free X ι W).of _ a w) ∈ (free X ι W).el.deg b := by
  refine constDeg_induction hv (fun x hx r => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
  rw [matrices_tmul, freeMap_of]; exact (free X ι W).el.smul_mem' hx (of_mem ..) e

variable {U : Type} [AddCommGroup U] [Module k U] {δ : X.G} (op : U →ₗ[k] X.A ⊗[k] R) (mem : ∀ u, op u ∈ X.constDeg R δ)

abbrev level : Level (.id X) U δ (p ^ e) D where
  N := (free X ι W).el
  sheaf g := (roots X p e g).map (timesLeft ι W)
  incl g b := ⟨((free X ι W).of (FreydMitchellEmbedding D) (p ^ e • b + g)).toAddHom, fun r m => of_smul (E := free X ι W) r _ m⟩
  injective _ _ := (free X ι W).of_injective (FreydMitchellEmbedding D) _
  std y := matrices X ι ρ hρ (algebraMap X.A _ (y ^ p ^ e))
  root := (matrices X ι ρ hρ).comp (algebraMap X.A _)
  op := (matrices X ι ρ hρ).toAddMonoidHom.comp op.toAddMonoidHom
  incl_act {g b b' y} w h := by
    rw [matrices_algebraMap, roots_act ι p e W h]
    exact ((free X ι W).smul_of (FreydMitchellEmbedding D) (a := p ^ e • b + g) (b := p ^ e • b' + g) (X.pow_mem h _) (by module) w).symm
  root_pow _ := rfl
  op_smul c u := (congrArg (matrices X ι ρ hρ) ((op.map_smul c u).trans (Algebra.smul_def ..))).trans (map_mul ..)
  std_root _ _ := (Algebra.commute_algebraMap_left ..).map (matrices X ι ρ hρ)
  std_op _ _ := (Algebra.commute_algebraMap_left ..).map (matrices X ι ρ hρ)
  root_op _ _ := (Algebra.commute_algebraMap_left ..).map (matrices X ι ρ hρ)
  root_mem {a l x} g b w h := (GrMod.mem_deg (free X ι W) _).1 <|
    matrices_mem ι ρ hρ (a := p ^ e • b + g) (b := p ^ e • (a + b) + (l + g)) (tmul_mem_constDeg h 1) (by module) w
  op_mem u g b w := (GrMod.mem_deg (free X ι W) _).1 <|
    matrices_mem ι ρ hρ (a := p ^ e • b + g) (b := p ^ e • b + (δ + g)) (mem u) (by module) w

theorem isHom_level (ρ' : R →+* End W') (hρ') (f : W ⟶ W') (h : ∀ r, ρ r ≫ f = f ≫ ρ' r) :
    (level ι p e ρ hρ op mem).IsHom (level ι p e ρ' hρ' op mem) ((roots X p e 0).mapNat (timesNat ι f)) := by
  have key (v m) : freeMap X ι f (matrices X ι ρ hρ v m) = matrices X ι ρ' hρ' v (freeMap X ι f m) := by
    induction v with
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]
    | tmul x r => rw [matrices_tmul, matrices_tmul, freeMap_smul, ← freeMap_comp, h, freeMap_comp]
  exact ⟨freeMap X ι f, fun b w => (freeMap_of ι f (p ^ e • b + 0) w).symm, fun g b w => ⟨_, (freeMap_of ι f (p ^ e • b + g) w).symm⟩,
    fun _ => key _, fun _ => key _⟩

end RamanujanBound.Start
