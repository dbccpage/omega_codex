import Gln.GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.Twist
import Gln.GaussianModel.FormsAsCovers.ShearedStability.StableValues.Induced
import Gln.GaussianModel.FormsAsCovers.ShearedStability.StableValues.Sums
import Gln.GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.Bogomolov
import Gln.GaussianModel.AllRanks.Complexes.StabilityConditions

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Finset RamanujanBound RamanujanBound.Axes FormsAsCovers.Shear.Lines
open scoped UpperHalfPlane

section
variable {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]
  {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]

structure IsProduct (k : Constants) (T : Cond M) (S : Cond V) (row : ℤ → M → V) : Prop where
  mem (X) : T.P X ↔ ∀ n, S.P (row n X)
  Z {X} : T.P X → T.Z X = ∑ n ∈ k.rows, k.coeff n * S.Z (row n X)
  mass_le {X} : T.P X → T.mass X ≤ k.upper * ∑ n ∈ k.rows, S.mass (row n X)
  le_mass {X} (n) : T.P X → S.mass (row n X) ≤ k.lower n * T.mass X

theorem IsProduct.of_iso {k : Constants} {T : Cond M} {S : Cond V} {ρ ρ' : ℤ → M → V} (h : IsProduct k T S ρ) (e : ∀ n X, ρ n X ≅ ρ' n X) :
    IsProduct k T S ρ' := by
  constructor <;> simp only [← S.Z_iso (e _ _), ← S.mass_iso (e _ _), ← S.P.prop_iff_of_iso (e _ _)]
  exacts [h.mem, h.Z, h.mass_le, h.le_mass]

namespace Lines
variable {r : ℕ} [NeZero r] {R : Type} [Ring R] [BigLength R] {S : Stable (Val R)} {z : ℍ}

open Classical in
variable (r) in
def constants (z : ℍ) : Constants where
  rows := Icc 0 r
  coeff n := ∑ e ∈ RamanujanBound.Lines.box r 0, RamanujanBound.Lines.weight (fun _ => z) e * #{b : Symmetric.Descent e | b.deg = n}
  upper := RamanujanBound.Lines.massBound univ (fun _ : Fin r => z) * ∑ e ∈ RamanujanBound.Lines.box r 0, (Fintype.card (Symmetric.Descent e) : ℝ)
  lower n := (exists_mass_row_le fun _ : Fin r => n).choose * RamanujanBound.Lines.massBound univ (fun _ : Fin r => z) * 2

def rowRetract (n : ℤ) (X : (space r).Large R) : Retract ((row _ R n).obj X) (rowAt (fun _ => n) ((up r R).obj X)) :=
  let F (b : Symmetric.Descent (0 : Fin r → ℤ)) := (row _ R b.deg).obj (((space r).twist R n).obj X)
  ((Retract.ofIso (rowTwist (by simp [Symmetric.Descent.one]) X).symm).trans ⟨biproduct.ι F .one, biproduct.π F .one, biproduct.ι_π_self F _⟩).trans <| .ofIso <|
    (rowUp (RamanujanBound.Lines.mem_box.2 fun _ => .inl rfl) _).symm ≪≫ Functor.mapIso _ ((upTwist r R n).app X) ≪≫ rowTwist (zero_add _) _

theorem isProduct {T : Cond M} {G : M → (space r).Large R} (h : Induced T (stable r S z).toCond fun X => (up r R).obj (G X)) :
    IsProduct (constants r z) T S.toCond fun n X => (row _ R n).obj (G X) := by
  have p {X} (t : T.P X) := (h.mem X).1 t
  have q {X} (t : T.P X) n : S.P ((row _ R n).obj (G X)) := S.retract (rowRetract n _) (stable_mem.1 (p t) _)
  have m {e : Fin r → ℤ} (b : Symmetric.Descent e) : b.deg ∈ Icc (0 : ℤ) r := mem_Icc.2 b.mem
  have := RamanujanBound.Lines.massBound_pos univ fun _ : Fin r => z
  refine ⟨fun X => ⟨q, fun k => (h.mem X).2 <| stable_mem.2 <| mem_of_rows S fun e b =>
    S.P.prop_of_iso (rowUp b _).symm (S.sum _ _ fun _ => k _).1⟩, fun t => ?_, fun t => ?_, fun n t => ?_⟩
  · simp only [h.Z, stable_Z (p t), constants, sum_mul, charge]
    rw [sum_comm]
    refine sum_congr rfl fun e b => ?_
    rw [S.Z_iso (rowUp b _), (S.sum _ _ fun _ => q t _).2.1, ← sum_fiberwise_of_maps_to' (fun b _ => m b) fun n => S.Z ((row _ R n).obj (G _))]
    simp [mul_sum, mul_assoc, RamanujanBound.Lines.weight]
  · grw [h.mass_le, (stable_mass (p t)).1]
    simp only [constants, mul_assoc, sum_mul, total]
    gcongr with e b
    grw [S.mass_iso (rowUp b _), (S.sum _ _ fun _ => q t _).2.2, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun b _ => single_le_sum (f := fun n => S.mass ((row _ R n).obj (G _))) (by simp) (m b)
  · obtain ⟨_, l⟩ := (exists_mass_row_le fun _ : Fin r => n).choose_spec
    grw [S.mass_retract (rowRetract n _) (stable_mem.1 (p t) _), l S _ (stable_mem.1 (p t)), (stable_mass (p t)).2, h.le_mass]
    simp [constants, mul_assoc]

variable (r) in
def point (v : ℕ) : ℍ := ⟨⟨0, 80 * r * ((exists_built_up_push r).choose + v) + 1⟩, by positivity⟩

theorem generated_up {v : ℕ} {θ : ℝ} {B} (h : (stable r S (point r v)).below θ B) {n : ℤ} (l : |n| ≤ v) :
    Generated ((stable r S (point r v)).below (θ + 1 / 20)) ((up r R).obj (((space r).twist R n).obj (((lines r).toSpace.push R).obj B))) := by
  refine ((generated_of_built ((exists_built_up_push r).choose_spec R B)).map ((lines r).twist R fun _ => n) ?_).iso ((upTwist r R n).app _).symm
  rintro _ ⟨s, a, m, rfl⟩
  refine .of ((below_twist (below_twist (below_perm h s) m) fun _ => l).mono ?_)
  rw [add_assoc, add_le_add_iff_left, ← add_mul, ← mul_div_assoc, div_le_iff₀ (point r v).im_pos]
  linarith [show (point r v).im = 80 * r * ((exists_built_up_push r).choose + v) + 1 from rfl]

theorem exists_induced [IsTriangulated M] [HasCoproducts.{0} M] [HasProductsOfShape ℕ M] (S : Stable (Val R)) (v : ℕ)
    {G : M ⥤ (space r).Large R} {F} [G.CommShift ℤ] [G.IsTriangulated] [∀ ι : Type, PreservesColimitsOfShape (Discrete ι) G] (j : F ⊣ G)
    (zero : ∀ X, IsZero (G.obj X) → IsZero X) (h : ∀ θ B, (stable r S (point r v)).below θ B →
      Generated (fun X => ∃ (n : ℤ) (B' : _), |n| ≤ v ∧ (stable r S (point r v)).below (θ + 1 / 20) B' ∧
        X = ((space r).twist R n).obj (((lines r).toSpace.push R).obj B')) (G.obj (F.obj (((lines r).toSpace.push R).obj B)))) :
    ∃ T : Stable M, Induced T.toCond (stable r S (point r v)).toCond fun X => (up r R).obj (G.obj X) := by
  refine (stable r S (point r v)).induce ((upAdj r R).comp j) (fun X z => zero X <| Large.isZero_iff.2 fun n k =>
    le_zero_iff.1 ((cohomologyLength_le_up _ n k).trans (Large.isZero_iff.1 z _ k).le)) fun θ B b => (h θ B b).map (up r R) ?_
  rintro _ ⟨n, B', l, b, rfl⟩
  convert generated_up b l using 2; ring

end Lines
end

open Grand Grand.GradedComplexes in
theorem Lines.exists_point (r g : ℕ) [NeZero r] : ∃ z, ∀ {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B]
    [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] (𝔸 : Axes 𝒜 r), (∀ n ≥ g, 𝔸.Good (selfMod 𝒜) (n • 𝔸.h)) →
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (S : Stable (Val R)),
    ∃ T : Stable (𝔸.Large R), Induced T.toCond (stable r S z).toCond fun X => (up r R).obj ((𝔸.toSpace.push R).obj X) := by
  obtain ⟨v, reach⟩ := exists_reach_le r g
  refine ⟨point r v, @fun G B σ _ _ _ _ _ 𝒜 _ 𝔸 good R _ _ _ S => ?_⟩
  have : Algebra (ZMod 0) R := Ring.toIntAlgebra R
  obtain ⟨F, ⟨adj⟩, gen⟩ := exists_free R 𝔸
  replace gen := gen _ <| reach _ fun n l => good_ray 𝔸 _ <| by
    lift n to ℕ using by omega
    simpa using good n (by omega)
  refine exists_induced S v adj (fun X z => Large.isZero_iff.2 fun a j => ?_) fun θ B b =>
    (gen _).trans fun _ ⟨n, l, e⟩ => .of ⟨n, B, l, b.mono, e⟩
  obtain ⟨C, l⟩ := 𝔸.exists_cohomologyLength_le_sum a
  have z (n : ℕ) k : X.hl (n • 𝔸.h) k = 0 := by simpa using Large.isZero_iff.1 z n k
  simpa [z] using l R X j

theorem exists_product (r g : ℕ) [NeZero r] : ∃ k : Constants, ∀ {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B]
    [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] (𝔸 : Axes 𝒜 r), (∀ n ≥ g, 𝔸.Good (Grand.selfMod 𝒜) (n • 𝔸.h)) →
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (S : Stable (Val R)),
    ∃ T : Stable (𝔸.Large R), IsProduct k T.toCond S.toCond fun n => (row 𝔸 R (n • 𝔸.h)).obj :=
  have ⟨z, h⟩ := Lines.exists_point r g
  ⟨constants r z, fun 𝔸 good R _ _ _ S => (h 𝔸 good R S).imp fun _ i => (isProduct i).of_iso fun _ => rowPush 𝔸.toSpace rfl⟩

end FormsAsCovers.Shear
