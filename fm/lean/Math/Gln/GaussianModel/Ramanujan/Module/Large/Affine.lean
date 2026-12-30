import Gln.GaussianModel.Ramanujan.Module.Large.AlgebraOverProjectiveSpace
import Gln.GaussianModel.Ramanujan.Sheaf.Elements
import Gln.GaussianModel.Ramanujan.Variety.Points.Ample
import Gln.GaussianModel.Ramanujan.Variety.Constructions
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces

noncomputable section
namespace RamanujanBound
open CategoryTheory Function

variable {G B σ : Type} [AddCommGroup G] [Ring B] [SetLike σ B] {𝒜 : G → σ} {r : ℕ} {k : Type} [CommRing k] {X : Variety k} {R : Type} [Ring R]

@[simps] def Variety.System.axes (S : X.System (Fin (r + 1))) (h : X.Polarises S.deg) : Axes X.deg r where
  h := S.deg
  x := S.val
  mem := S.mem
  central _ _ := .all ..
  strong g i := by
    obtain ⟨n, e⟩ := (h.ample.eventually_generated g).exists
    refine Ideal.radical_mono (Ideal.span_mono ?_) (Ideal.radical_le_radical_iff.2 (Variety.generated_iff.1 e) (h.mem_radical (S.mem i)))
    exact Set.subset_iUnion_of_subset (n : ℤ) (by simp)

namespace Axes

def Fits (𝔸 : Axes X.deg r) : Prop := (Ideal.span (.range 𝔸.x)).radical = X.irr.radical

theorem _root_.RamanujanBound.Variety.System.fits (S : X.System (Fin (r + 1))) (h : X.Polarises S.deg) : (S.axes h).Fits :=
  le_antisymm (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => h.mem_radical (S.mem i))))
    (Ideal.radical_le_radical_iff.2 S.irr_le)

structure Affine (𝔸 : Axes 𝒜 r) (X : Variety k) where
  deg : X.G →+ G
  ring : X.A →+* B
  mem (g) : ∀ x ∈ X.deg g, ring x ∈ 𝒜 (deg g)
  charts : ∃ (n : ℕ) (s : Fin n → X.Form), X.irr ≤ (Ideal.span (.range fun j => (s j).val)).radical ∧ 𝔸.NoZero (.range fun j => ring (s j).val) ∧
    ∀ j, (s j).val ∈ X.irr.radical ∧ (∀ y, Commute (ring (s j).val) y) ∧ ∃ n : ℕ, ring (s j).val ^ n ∈ Ideal.span (.range 𝔸.x)

variable {𝔸 : Axes 𝒜 r} {𝔸' : Axes X.deg r}

variable (𝔸) in
abbrev Affine.ofSystem (deg : X.G →+ G) (ring : X.A →+* B) (mem : ∀ g, ∀ x ∈ X.deg g, ring x ∈ 𝒜 (deg g)) (S : X.System (Fin (r + 1)))
    (irr : ∀ i, S.val i ∈ X.irr.radical) (e : ∀ i, ring (S.val i) = 𝔸.x i) : 𝔸.Affine X :=
  ⟨deg, ring, mem, _, S.form, S.irr_le, fun i => ⟨1, Ideal.subset_span ⟨i, by simp [e]⟩⟩,
    fun i => ⟨irr i, by simpa [e] using 𝔸.central i, 1, Ideal.subset_span ⟨i, by simp [e]⟩⟩⟩

variable (𝔸) in
abbrev Affine.ofAlgebra [Algebra X.A B] (deg : X.G →+ G) (mem : ∀ {g a}, a ∈ X.deg g → algebraMap X.A B a ∈ 𝒜 (deg g))
    (irr : ∀ i, ∃ n : ℕ, 𝔸.x i ^ n ∈ X.irr • (⊤ : Submodule X.A B))
    (h : ∀ a ∈ X.irr, ∃ n : ℕ, algebraMap X.A B a ^ n ∈ Ideal.span (.range 𝔸.x)) : 𝔸.Affine X :=
  ⟨deg, algebraMap _ _, fun _ _ => mem, by
    obtain ⟨n, s, e⟩ := Variety.exists_forms X.irr_fg
    have m j : (s j).val ∈ X.irr := e.le (Ideal.subset_span ⟨j, rfl⟩)
    refine ⟨n, s, e.ge.trans Ideal.le_radical, fun i => (irr i).imp fun _ w => ?_, fun j => ⟨Ideal.le_radical (m j), Algebra.commutes _, h _ (m j)⟩⟩
    refine Submodule.smul_induction_on w (fun a ha b _ => ?_) fun _ _ => add_mem
    rw [Algebra.smul_def, Algebra.commutes]
    exact Ideal.mul_mem_left _ _ ((Ideal.span_le (I := .comap (algebraMap X.A B) (.span (.range fun j => algebraMap X.A B (s j).val)))).2
      (Set.range_subset_iff.2 fun j => Ideal.subset_span ⟨j, rfl⟩) (e.ge ha))⟩

abbrev Hom.affine (ψ : Hom 𝔸' 𝔸) (h : 𝔸'.Fits) : 𝔸.Affine X :=
  .ofSystem 𝔸 ψ.deg ψ.ring ψ.mem ⟨_, 𝔸'.x, 𝔸'.mem, Ideal.le_radical.trans h.ge⟩ (fun i => h.le (Ideal.le_radical (Ideal.subset_span ⟨i, rfl⟩))) ψ.ring_x

abbrev Fits.affine (h : 𝔸'.Fits) : 𝔸'.Affine X := Hom.affine ⟨.id _, .id _, fun _ _ => id, rfl, fun _ => rfl⟩ h

namespace Affine

structure Elements (φ : 𝔸.Affine X) (d : X.G → G) (N : GrMod 𝒜 (ModuleCat.{0} R)) (M : X.Mod) where
  sub (a b) : φ.deg (b - a) = d b - d a
  of (g) : N.obj (d g) →+ M
  injective (g) : Injective (of g)
  mem_deg {g m} : m ∈ M.deg g ↔ ∃ n, of g n = m
  of_act {a b x} : x ∈ X.deg (b - a) → ∀ n, of b (N.act _ _ (φ.ring x) n) = x • of a n

section
variable (φ : 𝔸.Affine X) {C : Type*} [Category C] [Preadditive C] (E : GrMod 𝒜 C) (U : C ⥤ ModuleCat.{0} R) [U.Additive] (d : X.G → G)
  (sub : ∀ a b, φ.deg (b - a) = d b - d a)

abbrev sheaf : X.Sheaf C :=
  .mk' (fun a => E.obj (d a)) (fun _ _ x _ => E.act _ _ (φ.ring x)) (by simp) (by simp) fun a b c x y hx _ _ => by
    rw [map_mul, E.act_mul _ _ (φ.mem _ _ hx) (by rw [sub, sub_add_cancel])]

@[simps] def elementsAt : φ.Elements d (E.map U) ((φ.sheaf E d sub).mod U) where
  sub := sub
  of := (φ.sheaf E d sub).of U
  injective := GrMod.of_injective _ _
  mem_deg := (φ.sheaf E d sub).mem_deg U
  of_act hx n := by
    have := (φ.sheaf E d sub).of_act U hx n
    rwa [GrMod.mk'_act hx] at this

abbrev elements [DecidableEq G] [AddSubgroupClass σ B] [GradedRing 𝒜] : φ.Elements φ.deg (E.map U) (GrMod.mod (E.restrict φ.deg φ.ring φ.mem) U) :=
  φ.elementsAt E U φ.deg fun _ _ => map_sub ..

@[simps] def _root_.RamanujanBound.Axes.Fits.elements (h : 𝔸'.Fits) (E : X.Sheaf C) (U : C ⥤ ModuleCat.{0} R) [U.Additive] :
    h.affine.Elements (fun g => g) (E.map U) (E.mod U) :=
  ⟨fun _ _ => rfl, E.of U, E.of_injective U, E.mem_deg U, E.of_act U⟩

abbrev _root_.RamanujanBound.Axes.Fits.elements' (h : 𝔸'.Fits) (N : X.Sheaf (ModuleCat.{0} R)) : h.affine.Elements (fun g => g) N (N.mod (𝟭 _)) := h.elements N (𝟭 _)
end

namespace Elements
variable {φ : 𝔸.Affine X} {d : X.G → G} {N N' : GrMod 𝒜 (ModuleCat.{0} R)} {M M' : X.Mod} (E : φ.Elements d N M) (E' : φ.Elements d N' M')

theorem of_mem (g n) : E.of g n ∈ M.deg g := E.mem_deg.2 ⟨n, rfl⟩

@[simp] theorem of_eq_zero {g n} : E.of g n = 0 ↔ n = 0 := map_eq_zero_iff _ (E.injective g)

include E in
theorem other (N' : GrMod 𝒜 (ModuleCat.{0} R)) : ∃ M', Nonempty (φ.Elements d N' M') := ⟨_, ⟨φ.elementsAt N' (𝟭 _) d E.sub⟩⟩

@[elab_as_elim] theorem induction {P : M → Prop} (of : ∀ g n, P (E.of g n)) (add : ∀ m n, P m → P n → P (m + n)) (m) : P m :=
  M.induction (fun g _ h => (E.mem_deg.1 h).elim fun n e => e ▸ of g n) add m

def Over (c : R) (f : N ⟶ N') (u : M →ₗ[X.A] M') : Prop := ∀ g n, u (E.of g n) = E'.of g (c • f.app _ n)

theorem exists_over (c : R) (f : N ⟶ N') : ∃ u : M ⟶ M', E.Over E' c f u.hom := by
  let e g : N.obj (d g) ≃+ M.deg g := .ofBijective ((E.of g).codRestrict _ (E.of_mem g))
    ⟨fun _ _ h => E.injective g congr($h.1), fun m => (E.mem_deg.1 m.2).imp fun _ => Subtype.ext⟩
  let u := M.addOfParts fun g => (E'.of g).comp ((DistribSMul.toAddMonoidHom _ c).comp ((f.app _).hom.toAddMonoidHom.comp (e g).symm.toAddMonoidHom))
  have w g n : u (E.of g n) = E'.of g (c • f.app _ n) :=
    (M.addOfParts_apply _ (E.of_mem g n)).trans congr(E'.of g (c • f.app _ $((e g).symm_apply_apply n)))
  refine ⟨⟨M.linearOf (.id _) u fun g h a ha m hm => ?_, fun hm => ?_⟩, w⟩ <;> obtain ⟨n, rfl⟩ := E.mem_deg.1 hm
  · have : a ∈ X.deg (g + h - h) := by simpa
    rw [← E.of_act this, w, w, RingHom.id_apply, ← E'.of_act this, ← ConcreteCategory.comp_apply, f.comm]
    simp
  · simpa [w] using E'.of_mem ..

end Elements
end Affine
end RamanujanBound.Axes
