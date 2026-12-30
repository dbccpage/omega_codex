import Gln.GaussianModel.Ramanujan.Laminations.Operators.Action
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Pullback
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Resolutions
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FlatOn

noncomputable section

namespace RamanujanBound.Variety

open TensorProduct CategoryTheory

variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} (f : Map Y X)

namespace Alg

variable (𝒜 : X.Alg) (f : Map Y X)

def Comap : AlgCat Y.A := letI := f.ring.toAlgebra; .of Y.A (Y.A ⊗[X.A] 𝒜.B)

instance : Algebra k' (𝒜.Comap f) := .compHom _ (algebraMap k' Y.A)

instance : IsScalarTower k' Y.A (𝒜.Comap f) := .of_algebraMap_eq fun _ => rfl

def toComap : 𝒜.B →ₛₗ[f.ring] 𝒜.Comap f := f.toPull 𝒜.B

@[simp] theorem toComap_one : 𝒜.toComap f 1 = 1 := rfl

theorem toComap_mul (x y : 𝒜.B) : 𝒜.toComap f (x * y) = 𝒜.toComap f x * 𝒜.toComap f y :=
  letI := f.ring.toAlgebra; map_mul (Algebra.TensorProduct.includeRight : 𝒜.B →ₐ[X.A] Y.A ⊗[X.A] 𝒜.B) x y

def comapDeg (l : Y.G) : Submodule k' (𝒜.Comap f) := .span k' {x | ∃ g h, ∃ b ∈ Y.deg g, ∃ m ∈ 𝒜.deg h, g + f.deg h = l ∧ b • 𝒜.toComap f m = x}

variable {𝒜 f}

theorem exists_algHom {R : Type} [Ring R] [Algebra Y.A R] (ρ : 𝒜.B →+* R) (h : ∀ a, ρ (algebraMap X.A _ a) = algebraMap Y.A R (f.ring a)) :
    ∃ σ : 𝒜.Comap f →ₐ[Y.A] R, ∀ x, σ (𝒜.toComap f x) = ρ x :=
  letI := f.ring.toAlgebra
  letI := Algebra.compHom R f.ring
  haveI : IsScalarTower X.A Y.A R := .of_algebraMap_eq fun _ => rfl
  ⟨AlgHom.liftEquiv X.A Y.A 𝒜.B R ⟨ρ, h⟩, fun x => one_smul Y.A (ρ x)⟩

@[elab_as_elim] theorem comapDeg_induction {P : 𝒜.Comap f → Prop} {l x} (hx : x ∈ 𝒜.comapDeg f l)
    (smul : ∀ g h, ∀ b ∈ Y.deg g, ∀ m ∈ 𝒜.deg h, g + f.deg h = l → P (b • 𝒜.toComap f m)) (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  suffices ∀ c : k', P (c • x) by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨g, h, b, hb, m, hm, e, rfl⟩ := h; exact fun c => smul_assoc c b (𝒜.toComap f m) ▸ smul g h _ (Submodule.smul_mem _ c hb) m hm e
  | zero => simpa using smul l 0 0 (zero_mem _) 0 (zero_mem _)
  | add x y _ _ a b => exact fun c => (smul_add c x y).symm ▸ add _ _ (a c) (b c)
  | smul d x _ a => exact fun c => mul_smul c d x ▸ a _

instance : GradedAlgebra (𝒜.comapDeg f) where
  one_mem := Submodule.subset_span ⟨0, 0, 1, Y.one_mem, 1, SetLike.one_mem_graded 𝒜.deg, by simp, by simp⟩
  mul_mem i j x y hx hy := by
    refine comapDeg_induction hx (fun g h b hb m hm e => ?_) fun _ _ a b => by rw [add_mul]; exact add_mem a b
    refine comapDeg_induction hy (fun g' h' b' hb' m' hm' e' => ?_) fun _ _ a b => by rw [mul_add]; exact add_mem a b
    rw [smul_mul_smul_comm, ← toComap_mul]
    exact Submodule.subset_span ⟨_, _, _, Y.mul_mem hb hb' rfl, _, SetLike.mul_mem_graded hm hm', by rw [← e, ← e', map_add]; abel, rfl⟩
  toDecomposition := DirectSum.IsInternal.chooseDecomposition (𝒜.comapDeg f) (f.pull 𝒜.mod).internal

variable (𝒜 f) in
abbrev comap : Y.Alg where
  B := 𝒜.Comap f
  deg := 𝒜.comapDeg f
  algebraMap_mem h := Submodule.subset_span ⟨_, 0, _, h, 1, SetLike.one_mem_graded 𝒜.deg, by simp, by simp [Algebra.algebraMap_eq_smul_one]⟩

theorem mod_comap : (𝒜.comap f).mod = f.pull 𝒜.mod := rfl

end Alg

namespace Alg.Action

variable {f} {𝒜 : X.Alg} {D : Type} [SmallCategory D] [Abelian D] {M N : Y.Sheaf D} (α : 𝒜.Action f M) (β : 𝒜.Action f N)

theorem exists_comap : ∃ β : (𝒜.comap f).Action (.id Y) M, ∀ x, β.ρ (𝒜.toComap f x) = α.ρ x := by
  obtain ⟨σ, e⟩ := exists_algHom (f := f) α.ρ fun a => LinearMap.ext (α.ρ_algebraMap a)
  refine ⟨⟨σ.toRingHom, fun a => LinearMap.congr_fun (σ.commutes a), fun {l a x m} hx hm => ?_, fun x r m => ?_⟩, e⟩
  · change σ x m ∈ M.el.deg (l + a)
    refine comapDeg_induction hx (fun g h b hb x hx d => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
    rw [map_smul, e]
    exact M.el.smul_mem' hb (α.ρ_mem hx hm) (by rw [← d, add_assoc])
  · change σ x _ = M.op (FreydMitchellEmbedding D) r (σ x m)
    induction x using (𝒜.comap f).mod.induction with
    | add x y a b => simp [a, b]
    | mem l x hx => exact comapDeg_induction hx (fun _ _ _ _ _ _ _ => by simp [e, α.ρ_op]) fun _ _ a b => by simp [a, b]

def comap : (𝒜.comap f).Action (.id Y) M := α.exists_comap.choose

@[simp] theorem comap_toComap (x : 𝒜.B) : α.comap.ρ (𝒜.toComap f x) = α.ρ x := α.exists_comap.choose_spec x

theorem comap_comm (φ : M.el →ₗ[Y.A] N.el) (h : ∀ x m, φ (α.ρ x m) = β.ρ x (φ m)) (x m) : φ (α.comap.ρ x m) = β.comap.ρ x (φ m) := by
  induction x using (𝒜.comap f).mod.induction with
  | add x y a b => simp only [map_add, LinearMap.add_apply, a, b]
  | mem l x hx =>
    refine comapDeg_induction hx (fun _ _ _ _ _ _ _ => ?_) fun _ _ a b => by simp only [map_add, LinearMap.add_apply, a, b]
    rw [ρ_smul, ρ_smul, map_smul, comap_toComap, comap_toComap, h]

end Alg.Action

variable {Γ : Type} [Group Γ] {C : X.Covering Γ} {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ]

abbrev Covering.Operators.comap (𝒜 : C.Operators 𝒞) (f : Map Y X) (flat : f.FlatOn .univ) : (C.comap f).Operators 𝒞 where
  toAlg := 𝒜.toAlg.comap f
  resolvable := 𝒜.resolvable.pull flat
  flat := (FlatOn.pull (M := 𝒜.mod) 𝒜.flat f).mono fun _ => f.le_pt.2
  colour B := (C.arrow f).pull (𝒜.toComap f) (𝒜.colour B)
  colour_mem B := map_zero f.deg ▸ (C.arrow f).pull_mem (M := 𝒜.mod) (M' := (𝒜.toAlg.comap f).mod)
    (fun g m h => Submodule.subset_span ⟨0, g, 1, Y.one_mem, m, h, zero_add _, one_smul ..⟩) (𝒜.colour_mem B)
  colour_shift γ B := ((C.arrow f).shift_pull ..).trans (congrArg _ (𝒜.colour_shift γ B))

end RamanujanBound.Variety
