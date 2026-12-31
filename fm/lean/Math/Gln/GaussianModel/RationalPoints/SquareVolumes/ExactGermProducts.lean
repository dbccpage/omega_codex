import Gln.GaussianModel.RationalPoints.SquareVolumes.DeterminantalPolynomial
import Gln.GaussianModel.RationalPoints.Height.Product

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter Sheaf
variable {k : Type} [Field k] {I ι κ μ X Y : Type} [Finite ι] [Finite κ] [Finite μ] [Variety k X] [Variety k Y] {l : Filter I} {L : Lin} [World L] [Module k L.M]
  [Scalars k L] {A A' : I → L.Sub ι} {B : I → L.Sub κ}

variable (l) in
def auxiliaryTransform (A : I → L.Sub ι) : (Germs l (Core.lin L)).Sub ι := germ l fun i => sheaf (A i)

def numbers (F : (Germs l (Core.lin L)).Sub ι) : Germ l ℝ × Germ l ℝ :=
  (↑fun i => rk (sat ((germ_surjective F).choose i)), ↑fun i => height ((germ_surjective F).choose i))

theorem numbers_germ (F : I → L.Sheaf ι) : numbers (germ l F) = (↑fun i => rk (sat (F i)), ↑fun i => height (F i)) :=
  have e := germ_eq.1 (germ_surjective (germ l F)).choose_spec
  Prod.ext (Germ.coe_eq.2 (e.mono fun _ h => by simp only [h])) (Germ.coe_eq.2 (e.mono fun _ h => by simp only [h]))

theorem numbers_sheafGerm (a : ∀ i, Bdl (A i)) : numbers (auxiliaryTransform l A) = (↑fun i => rk (A i), ↑fun i => ht (A i)) := by
  simp only [auxiliaryTransform, numbers_germ, sat_sheaf (a _), height_sheaf (a _)]

theorem numbers_exact (f : Matrix κ ι k) (F : (Germs l (Core.lin L)).Sub ι) : numbers F = numbers (F ⊓ scalarKer f) + numbers (F.scalarMap₂ f) := by
  obtain ⟨F, rfl⟩ := germ_surjective F
  rw [scalarKer, ← germ_bot, ← germ_kcomap, ← germ_inf, ← germ_scalarMap]
  simp only [numbers_germ, Prod.mk_add_mk, ← Germ.coe_add, Pi.add_def, height_kexact]; simp [rk_kexact]

theorem sheafGerm_inf_scalarComap (f : Matrix κ ι k) (a : ∀ i, Bdl (A i)) (b : ∀ i, Bdl (B i)) : auxiliaryTransform l (fun i => A i ⊓ (B i).scalarComap f) = auxiliaryTransform l A ⊓ (auxiliaryTransform l B).scalarComap f := by
  simp only [auxiliaryTransform, sheaf_inf (a _) (Bdl.kcomap (b _)), sheaf_kcomap f (b _), germ_inf, germ_kcomap]

theorem germSheaf_pow {A : I → L.Sub Unit} (a : ∀ i, Bdl (A i)) : auxiliaryTransform l (fun i => (A i).pow ι) = (auxiliaryTransform l A).pow ι := by simp only [auxiliaryTransform, sheaf_pow (a _), germ_pow]

theorem sheafGerm_tensor (a : ∀ i, Bdl (A i)) (b : ∀ i, Bdl (B i)) : auxiliaryTransform l (fun i => (A i).tens (B i)) = (auxiliaryTransform l A).tens (auxiliaryTransform l B) := by
  simp only [auxiliaryTransform, sheaf_tens (a _) (b _), germ_tens]

theorem scalarMap_sheaf_of_loss_eq_zero {f : Matrix κ ι k} {A : L.Sub ι} (a : Bdl A) (z : loss f A = 0) : (sheaf A).scalarMap₂ f = sheaf (A.scalarMap₂ f) := by
  have e := height_kexact f (sheaf A)
  rw [← sheaf_scalarKer, ← sheaf_inf a (by in_class), height_sheaf a, height_sheaf (by in_class)] at e
  refine eq_of_le_of_not_lt (scalarMap_sheaf_le f a) fun l => ?_
  have := Core.height_lt l (by simp [a, Bdl.kmap a])
  rw [height_sheaf (Bdl.kmap a)] at this; unfold loss at z; linarith

variable [Ground k]

variable (l) in
structure ExactGerm (S : ∀ {ι : Type} [Finite ι], (X → Submodule k (ι → k)) → I → L.Sub ι) (W : I → L.Sub Unit) : Prop where
  base (i) : Bdl (W i)
  isBundleGerm {ι : Type} [Finite ι] (E : X → Submodule k (ι → k)) (i) : Bdl (S E i)
  top (ι : Type) [Finite ι] : S (fun _ => ⊤) = fun i => (W i).pow ι
  inter {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E G : X → Submodule k (ι → k)} {F} : Subbundle E → Subbundle F → Subbundle G →
    (∀ p v, v ∈ G p ↔ v ∈ E p ∧ act f v ∈ F p) → S G = fun i => S E i ⊓ (S F i).scalarComap f
  image {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E : X → Submodule k (ι → k)} {F} : Subbundle E → Subbundle F →
    (∀ p, (E p).map (actₗ k f) = F p) → ∀ᶠ i in l, (S E i).scalarMap₂ f = S F i ∧ loss f (S E i) = 0

namespace ExactGerm
variable {S : ∀ {ι : Type} [Finite ι], (X → Submodule k (ι → k)) → I → L.Sub ι} {T : ∀ {ι : Type} [Finite ι], (Y → Submodule k (ι → k)) → I → L.Sub ι}
  {W : I → L.Sub Unit} (h : ExactGerm l @S W)

def point : LPoint X (Germs l (Core.lin L)) := .mk' (auxiliaryTransform l W) (fun E => auxiliaryTransform l (S E)) (fun ι _ => by rw [h.top, germSheaf_pow h.base])
  (fun f _ _ _ a b c e => by rw [h.inter f a b c e, sheafGerm_inf_scalarComap f (h.isBundleGerm _) (h.isBundleGerm _)])
  fun f _ _ a b e => .trans (germ_eq.2 ((h.image f a b e).mono fun i e => by rw [scalarMap_sheaf_of_loss_eq_zero (h.isBundleGerm ..) e.2, e.1])) (germ_scalarMap _ f)

theorem point_apply {E : X → Submodule k (ι → k)} (b : Subbundle E) : h.point E = auxiliaryTransform l (S E) := LPoint.mk'_apply b

theorem flat (d : ∀ {ι : Type} [Finite ι] (E : X → Submodule k (ι → k)) (i), Indep (S E i) (B i)) : h.point.Flat (auxiliaryTransform l B) := fun _ _ _ _ f E F a b e => by
  rw [LPoint.image _ f a b e, h.point_apply a]
  simp only [auxiliaryTransform, ← germ_scalarMap, ← germ_tens]
  refine germ_le.2 (.of_forall fun i => ?_)
  obtain ⟨U, u, v⟩ := d E i
  rw [← product_sheaf ⟨U, Class.kmap _ (lies_sheaf u), lies_sheaf v⟩, ← product_sheaf ⟨U, lies_sheaf u, lies_sheaf v⟩, scalarMap_product f ⟨U, lies_sheaf u, lies_sheaf v⟩]

include h in
theorem exists_prod (h' : ExactGerm l @T fun _ => ⊤) (d : ∀ {ι κ : Type} [Finite ι] [Finite κ] (E : X → Submodule k (ι → k)) (F : Y → Submodule k (κ → k)) (i), Indep (S E i) (T F i)) :
    ∃ R : LPoint (X × Y) (Germs l (Core.lin L)),
      (∀ {ι κ : Type} [Finite ι] [Finite κ] {E : X → Submodule k (ι → k)} {F : Y → Submodule k (κ → k)}, Subbundle E → Subbundle F →
        R (fun p => tensor (E p.1) (F p.2)) = auxiliaryTransform l fun i => (S E i).tens (T F i)) ∧
      ∀ {μ : Type} [Finite μ] {E : X × Y → Submodule k (μ → k)} (e : Pres E), Subbundle E → (∀ i, S e.E₁ i ≤ (W i).pow e.ι) →
        R E = auxiliaryTransform l fun i => (W i).pow μ ⊓ ((S e.E₁ i).tens ⊤ ⊔ ((W i).pow e.ι).tens (T e.E₂ i)).scalarComap e.f := by
  have c : h.point.Commute h'.point := ⟨fun b => h'.point_apply b ▸ h.flat fun E => d E _, fun b => h.point_apply b ▸ h'.flat fun F i => (d _ F i).symm⟩
  refine ⟨h.point.prod h'.point, fun a b => ?_, fun e b le => ?_⟩
  · rw [c.prod_tensor a b, h.point_apply a, h'.point_apply b, sheafGerm_tensor (h.isBundleGerm _) (h'.isBundleGerm _)]
  have t : h'.point.base = ⊤ := by simp [point, LPoint.mk', auxiliaryTransform]
  have u := h.isBundleGerm e.E₁
  have v := h'.isBundleGerm e.E₂
  have w := h.base
  rw [c.prod_pres b e, t, h.point_apply e.bundle₁, h'.point_apply e.bundle₂, sheafGerm_inf_scalarComap _ (fun _ => by in_class) fun _ => by in_class, inf_top_eq, germSheaf_pow w]
  congr 2
  have k (i) := Height.sheaf_tens_sup ⟨u i, Bdl.pow (w i), le i⟩ ⟨v i, Bdl.top, le_top⟩ (by simp) (by simp) (by simpa [h.top] using d (ι := e.ι) (fun _ => ⊤) e.E₂ i) (d ..)
  simp only [auxiliaryTransform, k, germ_sup]
  rw [← auxiliaryTransform, ← auxiliaryTransform, ← auxiliaryTransform, ← auxiliaryTransform, sheafGerm_tensor u fun _ => Bdl.top, sheafGerm_tensor (fun i => Bdl.pow (w i)) v, germSheaf_pow w]
  simp [point, LPoint.mk', auxiliaryTransform]

end ExactGerm
end GaussianFoundations.Points.Square
