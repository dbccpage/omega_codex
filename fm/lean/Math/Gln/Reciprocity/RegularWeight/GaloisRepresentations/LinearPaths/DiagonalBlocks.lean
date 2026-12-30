import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FamiliesAwayFromEll
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisLayerDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation
namespace DiagonalBlockLift
variable {m : ℕ} {A : Type} [CommRing A]

def bk : Bool → BlockMatrix₃ m A → Matrix (Fin m) (Fin m) A
  | true, M => M.toBlocks₁₁
  | false, M => M.toBlocks₂₂

def emb : Bool → Fin m → Fin m ⊕ Fin m
  | true, i => Sum.inl i
  | false, i => Sum.inr i

theorem diagBlock_apply (b : Bool) (M : BlockMatrix₃ m A) (i j : Fin m) : bk b M i j = M (emb b i) (emb b j) := by
  cases b <;> rfl

theorem emb_inj (b : Bool) : Function.Injective (emb (m := m) b) := by
  cases b <;> intro i j h <;> simpa [emb] using h

theorem diagBlock_one (b : Bool) : bk b (1 : BlockMatrix₃ m A) = 1 := by
  ext i j; rw [diagBlock_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg fun e => h (emb_inj b e)]

theorem diagBlock_map {B : Type} [CommRing B] (f : A →+* B) (b : Bool) (M : BlockMatrix₃ m A) :
    bk b (M.map f) = (bk b M).map f := by
  ext i j; simp [diagBlock_apply]

theorem diagBlock_mul_of_blockDiagonal (b : Bool) (M N : BlockMatrix₃ m A) (h1 : M.toBlocks₁₂ = 0) (h2 : M.toBlocks₂₁ = 0) :
    bk b (M * N) = bk b M * bk b N := by
  have e1 : ∀ i j, M (Sum.inl i) (Sum.inr j) = 0 := fun i j => congrFun (congrFun h1 i) j
  have e2 : ∀ i j, M (Sum.inr i) (Sum.inl j) = 0 := fun i j => congrFun (congrFun h2 i) j
  ext i j
  cases b <;> simp [bk, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, e1, e2]

def bu (b : Bool) (ρ : G → BlockMatrix₃ m A) (H : Subgroup G) : Rep m A := fun g =>
  if h : g ∈ H ∧ bk b (ρ g) * bk b (ρ g⁻¹) = 1 ∧ bk b (ρ g⁻¹) * bk b (ρ g) = 1 then
    ⟨bk b (ρ g), bk b (ρ g⁻¹), h.2.1, h.2.2⟩ else 1

theorem bk_mul_bk_inv {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A} {ρ : G → BlockMatrix₃ m A}
    (hg : IsBlockInducedHom pol L H a ρ) (hH : H ≤ Gal L) (b : Bool) {g : G} (g1 : g ∈ H) :
    bk b (ρ g) * bk b (ρ g⁻¹) = 1 := by
  have gi : g⁻¹ ∈ H := H.inv_mem g1
  rw [← diagBlock_mul_of_blockDiagonal b _ _ (hg.ev g g1 (hH g1)).1 (hg.ev g g1 (hH g1)).2, ← hg.hom g g1 _ gi, mul_inv_cancel,
    hg.one, diagBlock_one]

theorem bu_val_eq_bk {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A} {ρ : G → BlockMatrix₃ m A}
    (hg : IsBlockInducedHom pol L H a ρ) (hH : H ≤ Gal L) (b : Bool) {g : G} (g1 : g ∈ H) :
    (bu b ρ H g).val = bk b (ρ g) := by
  have gi : g⁻¹ ∈ H := H.inv_mem g1
  have m1 : bk b (ρ g) * bk b (ρ g⁻¹) = 1 := by
    rw [← diagBlock_mul_of_blockDiagonal b _ _ (hg.ev g g1 (hH g1)).1 (hg.ev g g1 (hH g1)).2, ← hg.hom g g1 _ gi, mul_inv_cancel,
      hg.one, diagBlock_one]
  have m2 : bk b (ρ g⁻¹) * bk b (ρ g) = 1 := by
    rw [← diagBlock_mul_of_blockDiagonal b _ _ (hg.ev _ gi (hH gi)).1 (hg.ev _ gi (hH gi)).2, ← hg.hom _ gi g g1, inv_mul_cancel,
      hg.one, diagBlock_one]
  simp only [bu, dif_pos (And.intro g1 (And.intro m1 m2))]


theorem diagBlock_sub (b : Bool) (M N : BlockMatrix₃ m A) : bk b (M - N) = bk b M - bk b N := by
  cases b <;> ext <;> rfl

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem isLift_diagBlockUnit {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {H : Subgroup G} {R : CompleteNoetherianLocalAlgebra E}
    {ρ : G → BlockMatrix₃ m R.R} (hL : IsContinuousLift pol L a r₀ H R ρ) (hH : H ≤ Gal L)
    (hr : ∀ g ∈ H, ∀ s u, ‖(((r₀ g - 1) s u : OE E) : Ql l)‖ < 1) (b : Bool) :
    IsLift E H (fun _ => 1) (maximalIdeal R.R) (bu b ρ H) := by
  have hg := hL.gh
  refine ⟨fun x hx y hy => ?_, fun N => ?_, fun g g1 i j => ?_⟩
  · apply Units.ext
    rw [Units.val_mul, bu_val_eq_bk hg hH b (H.mul_mem hx hy), bu_val_eq_bk hg hH b hx, bu_val_eq_bk hg hH b hy,
      hg.hom x hx y hy, diagBlock_mul_of_blockDiagonal b _ _ (hg.ev x hx (hH hx)).1 (hg.ev x hx (hH hx)).2]
  · obtain ⟨Nf, fN, hN⟩ := hL.cont N
    refine ⟨_, Gal_nhds Nf fN, fun g gN g1 i j => ?_⟩
    have e : ((bu b ρ H g).val - 1) i j = (ρ g - 1) (emb b i) (emb b j) := by
      rw [bu_val_eq_bk hg hH b g1, ← diagBlock_one b, ← diagBlock_sub, diagBlock_apply]
    rw [e]; exact hN g g1 gN _ _
  · refine ⟨(1 : BlockMatrix₃ m (OE E)) (emb b i) (emb b j), ?_, ?_⟩
    · have e : (bu b ρ H g).val i j - algebraMap _ R.R ((1 : BlockMatrix₃ m (OE E)) (emb b i) (emb b j)) =
          (ρ g (emb b i) (emb b j) - algebraMap _ R.R (r₀ g (emb b i) (emb b j))) +
          algebraMap _ R.R ((r₀ g - 1) (emb b i) (emb b j)) := by
        rw [bu_val_eq_bk hg hH b g1, diagBlock_apply, Matrix.sub_apply, map_sub]; ring
      rw [e]
      exact Ideal.add_mem _ (hL.red g g1 _ _) (R.lam _ (hr g g1 _ _))
    · simp only [Units.val_one, Matrix.one_apply, (emb_inj b).eq_iff]
      split_ifs <;> simp

theorem over_one (E : Cf l) (H : Subgroup G) : Over E H (fun _ => (1 : GL (Fin m) (kl l))) := by
  refine ⟨fun _ _ _ _ => (mul_one 1).symm, ⟨⊥, inferInstance, fun _ _ _ => rfl⟩, fun g _ i j => ?_⟩
  simp only [Units.val_one, Matrix.one_apply]
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩

end DiagonalBlockLift
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.DiagonalBlockLift

noncomputable section
namespace FramedDeformation
namespace DerivationDeterminedByBlocks
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

theorem d_one {R : Type} [CommRing R] [Algebra (OE E) R] (y : R →ₐ[OE E] Ql l) (D : R →ₗ[OE E] Ql l)
    (hD : ∀ a b, D (a * b) = y a * D b + y b * D a) : D 1 = 0 := by
  have h := hD 1 1
  rw [mul_one, map_one y, one_mul] at h
  linear_combination -h

theorem d_alg {R : Type} [CommRing R] [Algebra (OE E) R] (y : R →ₐ[OE E] Ql l) (D : R →ₗ[OE E] Ql l)
    (hD : ∀ a b, D (a * b) = y a * D b + y b * D a) (c : OE E) : D (algebraMap _ R c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, d_one y D hD, smul_zero]

theorem der_Y {R : Type} [CommRing R] [Algebra (OE E) R] (y : R →ₐ[OE E] Ql l) (D : R →ₗ[OE E] Ql l)
    (hD : ∀ a b, D (a * b) = y a * D b + y b * D a) (X X' Y : Matrix (Fin m) (Fin m) R) (c : OE E)
    (hXX : X * X' = 1) (hXY : X * Yᵀ = algebraMap _ R c • 1) (hX : ∀ i j, D (X i j) = 0) :
    ∀ i j, D (Y i j) = 0 := by
  set Xy := X.map y
  set DY : Matrix (Fin m) (Fin m) (Ql l) := Matrix.of fun i j => D (Y i j)
  have h0 : Xy * DYᵀ = 0 := by
    ext i j
    have e := congrArg D (congrFun (congrFun hXY i) j)
    have e2 : (algebraMap (OE E) R c • (1 : Matrix (Fin m) (Fin m) R)) i j =
        algebraMap _ R (c * (1 : Matrix (Fin m) (Fin m) (OE E)) i j) := by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> simp
    rw [e2, d_alg y D hD, Matrix.mul_apply, map_sum] at e
    rw [Matrix.mul_apply, Matrix.zero_apply, ← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.transpose_apply, hD, hX, mul_zero, add_zero, Xy, DY, Matrix.map_apply, Matrix.of_apply]
  have h1 : Xy * X'.map y = 1 := by
    rw [show Xy * X'.map y = (X * X').map y from (Matrix.map_mul).symm, hXX, Matrix.map_one _ (map_zero y) (map_one y)]
  have h2 : X'.map y * Xy = 1 := mul_eq_one_comm.1 h1
  have h3 : DYᵀ = 0 := by rw [← Matrix.one_mul DYᵀ, ← h2, Matrix.mul_assoc, h0, Matrix.mul_zero]
  intro i j
  have := congrFun (congrFun h3 j) i
  simpa [DY] using this

theorem xy_orth {A : Type} [CommRing A] {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A}
    {ρ : G → BlockMatrix₃ m A} (hg : IsBlockInducedHom pol L H a ρ) (hH : H ≤ Gal L) (hp : pol) {g : G} (g1 : g ∈ H) :
    bk true (ρ g) * (bk false (ρ g))ᵀ = a g • 1 := by
  have h := hg.orth hp g g1
  obtain ⟨e1, e2⟩ := hg.ev g g1 (hH g1)
  have hb : ρ g = Matrix.fromBlocks (bk true (ρ g)) 0 0 (bk false (ρ g)) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (ρ g)]
    rw [e1, e2]; rfl
  rw [hb] at h
  have := congrArg Matrix.toBlocks₁₂ h
  simpa [SplitSymmetricForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul] using this

theorem ent_zero {R : Type} [CommRing R] [Algebra (OE E) R] {pol : Prop} {L : Fld} {H : Subgroup G}
    {a₀ : G → OE E} {ρ : G → BlockMatrix₃ m R} (hg : IsBlockInducedHom pol L H (fun g => algebraMap (OE E) R (a₀ g)) ρ)
    (hH : H ≤ Gal L) (y : R →ₐ[OE E] Ql l) (D : R →ₗ[OE E] Ql l)
    (hD : ∀ a b, D (a * b) = y a * D b + y b * D a) {g : G} (g1 : g ∈ H)
    (hb : ∀ b : Bool, (pol → b = true) → ∀ i j, D (bk b (ρ g) i j) = 0) : ∀ s u, D (ρ g s u) = 0 := by
  have ht := hb true fun _ => rfl
  have hf : ∀ i j, D (bk false (ρ g) i j) = 0 := by
    by_cases hp : pol
    · exact der_Y y D hD (bk true (ρ g)) (bk true (ρ g⁻¹)) _ (a₀ g) (bk_mul_bk_inv hg hH true g1)
        (xy_orth hg hH hp g1) ht
    · exact hb false fun h => absurd h hp
  obtain ⟨e1, e2⟩ := hg.ev g g1 (hH g1)
  rintro (s | s) (u | u)
  · exact ht s u
  · rw [show ρ g (Sum.inl s) (Sum.inr u) = 0 from congrFun (congrFun e1 s) u, map_zero]
  · rw [show ρ g (Sum.inr s) (Sum.inl u) = 0 from congrFun (congrFun e2 s) u, map_zero]
  · exact hf s u

theorem det_app (hDet : FramedDeformation.TangentBoundStatements₂.Det) {pol : Prop} {L : Fld} {a₀ : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)}
    {ι : Type} {Dg : ι → Subgroup G} {Rp : CompleteNoetherianLocalAlgebra E} {ρ : ι → G → BlockMatrix₃ m Rp.R} (fE : FiniteDimensional ℚ_[l] E)
    (hloc : IsLoc pol L a₀ r₀ Dg Rp ρ) (hDL : ∀ v, Dg v ≤ Gal L) (y : OPt Rp) (δ : Rp.R →ₗ[OE E] Ql l)
    (hδ : ∀ a b, δ (a * b) = y.pt a * δ b + y.pt b * δ a)
    (hb : ∀ v, ∀ g ∈ Dg v, ∀ b : Bool, (pol → b = true) → ∀ i j, δ (bk b (ρ v g) i j) = 0) : δ = 0 :=
  hDet l E m pol L a₀ r₀ ι Dg Rp ρ y δ fE hloc
    (show δ ∈ Tan Rp ⊥ y.pt from ⟨hδ, fun a ha => by rw [Submodule.mem_bot] at ha; rw [ha, map_zero]⟩)
    fun v g hg s u => ent_zero (hloc.1 v).gh (hDL v) y.pt δ hδ hg (hb v g hg) s u

end DerivationDeterminedByBlocks
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace ChainStatements

def MapPreservesLift : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (pol : Prop) (L : Fld) (a : G → OE E)
  (r₀ : G → BlockMatrix₃ m (OE E)) (H : Subgroup G) (A B : CompleteNoetherianLocalAlgebra E) (σ : G → BlockMatrix₃ m A.R) (φ : A.R →ₐ[OE E] B.R),
  IsContinuousLift pol L a r₀ H A σ → IsContinuousLift pol L a r₀ H B fun g => (σ g).map φ
def ConstantLift : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (pol : Prop) (L : Fld) (a : G → OE E)
  (r₀ r : G → BlockMatrix₃ m (OE E)) (H : Subgroup G) (B : CompleteNoetherianLocalAlgebra E), FiniteDimensional ℚ_[l] E →
  IsIntegralLift pol L a r₀ H r → IsContinuousLift pol L a r₀ H B fun g => (r g).map (algebraMap (OE E) B.R)
def LiftSpecialisesIntegral : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (pol : Prop) (L : Fld) (a : G → OE E)
  (r₀ : G → BlockMatrix₃ m (OE E)) (H : Subgroup G) (A : CompleteNoetherianLocalAlgebra E) (σ : G → BlockMatrix₃ m A.R) (y : OPt A),
  FiniteDimensional ℚ_[l] E → IsContinuousLift pol L a r₀ H A σ → IsIntegralLift pol L a r₀ H fun g => (σ g).map y
def DependsOnlyOnEllComponents : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (Rp : CompleteNoetherianLocalAlgebra E) ρ f
  (y y' : OPt D.R₀), D.Ok → D.AtL Rp ρ f →
  (∀ P : D.PlacesAboveResidueChar₂, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1.1,
    (D.ρ (Sum.inl P.1) g).map y = (D.ρ (Sum.inl P.1) g).map y') → y.comp f = y'.comp f
def FamLink : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (ϖ : OE E) (c N : ℕ)
  (A Λ B : CompleteNoetherianLocalAlgebra E) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (rt : G → BlockMatrix₃ m Λ.R) (x₀ : D.R₀.R →ₐ[OE E] Λ.R)
  (Rp : CompleteNoetherianLocalAlgebra E) ρ f (Jp : Ideal Rp.R) (e : A.R →ₐ[OE E] B.R) (ψ : Rp.R →ₐ[OE E] B.R)
  (σ : FramedPlace D.F D.T → G → BlockMatrix₃ m B.R) (b b' : OPt B) (y y' : OPt D.R₀),
  D.Ok → Unif ϖ → ϖ ^ c ∣ ϖ ^ N → D.AtL Rp ρ f → D.J = Jp.map f → IsDomain B.R → (l : B.R) ≠ 0 →
  Jp ≤ RingHom.ker ψ → (∀ v, IsContinuousLift D.pol D.L D.a D.R' (dgp D.F D.T D.c v) B (σ v)) →
  (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g) →
  (∀ P : D.PlacesAboveResidueChar₂, ∀ g ∈ AutomorphyLiftingStatement.loc D.L P.1.1, (ρ P g).map ψ = σ (Sum.inl P.1) g) →
  (∀ v, ∀ g ∈ dgp D.F D.T D.c v, ∀ i i' (s : A.R), Ideal.Quotient.mk _ s = j (rt g i i') →
    σ v g i i' - e s ∈ spanAlgebraMapPow ϖ c B.R) →
  (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map y = (σ v g).map b ∧ (D.ρ v g).map y' = (σ v g).map b') →
  Link ϖ c N D.J (j.comp x₀) (y, b.comp e) (y', b'.comp e)
def RealFam : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (ϖ x : OE E) (c N : ℕ)
  (r : G → BlockMatrix₃ m (OE E)) (A Λ : CompleteNoetherianLocalAlgebra E) (t : A.R) (j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A)
  (rt : G → BlockMatrix₃ m Λ.R) (v : InfinitePlace D.F),
  D.Ok → Unif ϖ → x ≠ 0 → ϖ ^ c * x ∣ ϖ ^ N → IsDisc A t → a₀ t = x → a₁ t = 0 →
  FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt →
  ∃ σ : G → BlockMatrix₃ m A.R, IsContinuousLift D.pol D.L D.a D.R' (Subgroup.zpowers (D.c v : G)) A σ ∧
    (∀ g ∈ Subgroup.zpowers (D.c v : G), ∀ i i' (s : A.R), Ideal.Quotient.mk _ s = j (rt g i i') →
      σ g i i' - s ∈ spanAlgebraMapPow ϖ c A.R) ∧
    ∀ g ∈ Subgroup.zpowers (D.c v : G), (σ g).map a₀ = D.R' g ∧ (σ g).map a₁ = r g
def PtMax : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (y : OPt A) (a : A.R),
  a ∈ maximalIdeal A.R → ‖(y a : Ql l)‖ < 1
def DiscDom : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (t : A.R),
  FiniteDimensional ℚ_[l] E → IsDisc A t → IsDomain A.R
def PowerSeriesCompleteLocalDomain : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (B : CompleteNoetherianLocalAlgebra E), FiniteDimensional ℚ_[l] E →
  IsDomain B.R → ∃ (B' : CompleteNoetherianLocalAlgebra E) (ι : B.R →ₐ[OE E] B'.R) (s : B'.R), IsDomain B'.R ∧
    s ∈ maximalIdeal B'.R ∧ ∀ (b : OPt B) (o : OE E), ‖(o : Ql l)‖ < 1 →
      ∃ b' : OPt B', b'.comp ι = b ∧ b' s = o
def OffLin : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (pol : Prop) (L k : Fld) (P : Ideal Zb)
  (a : G → OE E) (R' ρ ρ' : G → BlockMatrix₃ m (OE E)) (B : CompleteNoetherianLocalAlgebra E) (s : B.R) (x z : OE E),
  T.LinPath → FiniteDimensional ℚ_[l] E → FiniteDimensional ℚ k → P.IsMaximal → AutomorphyLiftingStatement.loc k P ≤ Gal L →
  ‖(x : Ql l)‖ < 1 → x ≠ 0 → s ∈ maximalIdeal B.R →
  IsIntegralLift pol L a R' (AutomorphyLiftingStatement.loc k P) ρ → IsIntegralLift pol L a R' (AutomorphyLiftingStatement.loc k P) ρ' →
  OneMod (AutomorphyLiftingStatement.loc k P) (Ideal.span {z * x}) ρ → OneMod (AutomorphyLiftingStatement.loc k P) (Ideal.span {z * x}) ρ' →
  (∀ g ∈ Ine P ⊓ Gal k, ρ g = ρ' g) →
  ∃ σ : G → BlockMatrix₃ m B.R, IsContinuousLift pol L a R' (AutomorphyLiftingStatement.loc k P) B σ ∧
    OneMod (AutomorphyLiftingStatement.loc k P) (Ideal.span {algebraMap (OE E) B.R z}) σ ∧ ∀ b : OPt B,
      (b s = 0 → ∀ g ∈ AutomorphyLiftingStatement.loc k P, (σ g).map b = ρ' g) ∧
      (b s = x → ∀ g ∈ AutomorphyLiftingStatement.loc k P, (σ g).map b = ρ g)

end ChainStatements
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.CiA1
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem gHom_map_ringHom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {pol : Prop} {L : Fld}
    {H : Subgroup G} {a : G → A} {r : G → BlockMatrix₃ m A} (h : IsBlockInducedHom pol L H a r) :
    IsBlockInducedHom pol L H (fun g => f (a g)) (fun g => (r g).map f) := by
  have J : (SplitSymmetricForm m A).map f = SplitSymmetricForm m B := by
    ext (i | i) (j | j) <;> simp [SplitSymmetricForm, Matrix.one_apply, apply_ite f]
  refine ⟨fun x hx y hy => ?_, ?_, fun g hg hL => ?_, fun g hg hL => ?_, fun hp g hg => ?_⟩
  · rw [h.hom x hx y hy]; exact Matrix.map_mul
  · rw [h.one]; exact Matrix.map_one _ (map_zero f) (map_one f)
  · obtain ⟨h1, h2⟩ := h.ev g hg hL
    constructor <;> ext i j
    · simpa [Matrix.toBlocks₁₂] using congrArg f (congrFun (congrFun h1 i) j)
    · simpa [Matrix.toBlocks₂₁] using congrArg f (congrFun (congrFun h2 i) j)
  · obtain ⟨h1, h2⟩ := h.od g hg hL
    constructor <;> ext i j
    · simpa [Matrix.toBlocks₁₁] using congrArg f (congrFun (congrFun h1 i) j)
    · simpa [Matrix.toBlocks₂₂] using congrArg f (congrFun (congrFun h2 i) j)
  · have := congrArg (fun X : BlockMatrix₃ m A => X.map f) (h.orth hp g hg)
    simp only [Matrix.map_mul, J] at this
    rw [Matrix.transpose_map] at this
    rw [this]; ext i j; rw [← J]
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem isContinuousLift_map₂ {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {H : Subgroup G}
    {A B : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m A.R} (h : IsContinuousLift pol L a r₀ H A r) (f : A.R →ₐ[OE E] B.R) :
    IsContinuousLift pol L a r₀ H B fun g => (r g).map f := by
  refine ⟨?_, fun K => ?_, fun g hg i j => ?_⟩
  · have := gHom_map_ringHom (f : A.R →+* B.R) h.gh
    simpa only [RingHom.coe_coe, AlgHom.commutes] using this
  · obtain ⟨N, hN, H1⟩ := h.cont K
    refine ⟨N, hN, fun g hg hgN i j => ?_⟩
    have := Ideal.le_comap_pow f K (Ideal.pow_right_mono (J := (maximalIdeal B.R).comap f)
      (fun _ => LocalLiftingRing.A.map_max f) K (H1 g hg hgN i j))
    simpa [Matrix.one_apply, apply_ite f] using this
  · simpa using LocalLiftingRing.A.map_max f (h.red g hg i j)

theorem pow_dvd_of_norm {o : OE E} {K : ℕ} (h : ‖(o : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K) :
    (l : OE E) ^ K ∣ o := by
  refine dvd_of_norm (by simpa using pow_ne_zero K l_ne) ?_
  simpa [norm_pow] using h

theorem lft_map_algebraMap_of_isIntegralLift {pol : Prop} {L : Fld} {a : G → OE E} {r₀ r : G → BlockMatrix₃ m (OE E)} {H : Subgroup G}
    (B : CompleteNoetherianLocalAlgebra E) (h : IsIntegralLift pol L a r₀ H r) :
    IsContinuousLift pol L a r₀ H B fun g => (r g).map (algebraMap (OE E) B.R) := by
  refine ⟨gHom_map_ringHom (algebraMap (OE E) B.R) h.gh, fun K => ?_, fun g hg i j => ?_⟩
  · obtain ⟨N, hN, H1⟩ := h.cont (‖(l : Ql l)‖ ^ K) (pow_pos (norm_pos_iff.2 l_ne) K)
    refine ⟨N, hN, fun g hg hgN i j => ?_⟩
    obtain ⟨c, hc⟩ := pow_dvd_of_norm (H1 g hg hgN i j)
    have e : ((r g).map (algebraMap (OE E) B.R) - 1) i j = algebraMap (OE E) B.R ((r g - 1) i j) := by
      simp [Matrix.one_apply, apply_ite (algebraMap (OE E) B.R)]
    rw [e, hc, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (B.lam _ norm_natCast_coefficientRing_lt_one) K)
  · have := B.lam _ (h.red g hg i j)
    simpa using this

theorem pt_max (A : CompleteNoetherianLocalAlgebra E) (y : OPt A) {a : A.R} (ha : a ∈ maximalIdeal A.R) : ‖(y a : Ql l)‖ < 1 := by
  exact pt_lt (E := E) (OPt.pt y) ha

theorem isIntegralLift_map_point_of_lft {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {H : Subgroup G}
    (A : CompleteNoetherianLocalAlgebra E) {σ : G → BlockMatrix₃ m A.R} (y : OPt A) (h : IsContinuousLift pol L a r₀ H A σ) :
    IsIntegralLift pol L a r₀ H fun g => (σ g).map y := by
  refine ⟨?_, fun ε hε => ?_, fun g hg i j => ?_⟩
  · have := gHom_map_ringHom (y : A.R →+* OE E) h.gh
    simpa only [RingHom.coe_coe, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using this
  · obtain ⟨c, h1, h0, hc⟩ := pt_pow A (OPt.pt y)
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε h1
    obtain ⟨N, hN, H1⟩ := h.cont K
    refine ⟨N, hN, fun g hg hgN i j => ?_⟩
    have e : ((((σ g).map y - 1) i j : OE E) : Ql l) = OPt.pt y ((σ g - 1) i j) := by
      by_cases hij : i = j <;> simp [OPt.pt, Matrix.one_apply, hij] <;> rfl
    rw [e]
    exact (hc K _ (H1 g hg hgN i j)).trans hK.le
  · have := pt_max A y (h.red g hg i j)
    simpa using this

theorem loc_mono {F L : Fld} (h : F ≤ L) (P : Ideal Zb) : AutomorphyLiftingStatement.loc L P ≤ AutomorphyLiftingStatement.loc F P :=
  inf_le_inf_left _ (IntermediateField.fixingSubgroup_antitone h)

theorem comp_eq_of_local_map_eq (D : GlobalLiftingData l E m) (Rp : CompleteNoetherianLocalAlgebra E) (ρ : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ m Rp.R) (f : Rp.R →ₐ[OE E] D.R₀.R)
    (y y' : OPt D.R₀) (hD : D.Ok) (hA : D.AtL Rp ρ f)
    (h : ∀ P : D.PlacesAboveResidueChar₂, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1.1,
      (D.ρ (Sum.inl P.1) g).map y = (D.ρ (Sum.inl P.1) g).map y') : y.comp f = y'.comp f := by
  let S := integersCompleteLocal E hD.fd
  have key : ∀ z : OPt D.R₀, ∀ P : D.PlacesAboveResidueChar₂, ∀ g ∈ AutomorphyLiftingStatement.loc D.L P.1.1,
      (ρ P g).map (z.comp f) = (D.ρ (Sum.inl P.1) g).map z := fun z P g hg => by
    rw [← hA.2 P g hg, Matrix.map_map]; rfl
  have hσ := fun P => isContinuousLift_map₂ (B := S) (hA.1.1 P) (y.comp f)
  exact (hA.1.2 S _ hσ).unique (fun _ _ _ => rfl) fun P g hg => by
    change (ρ P g).map (y'.comp f) = (ρ P g).map (y.comp f)
    rw [key y' P g hg, key y P g hg, h P g (loc_mono hD.cm.le P.1.1 hg)]

end FramedDeformation.CiA1
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

noncomputable section
namespace FramedDeformation.CiA2
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ps_ev (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) (a : Fin 1 → A.R)
    (ha : ∀ i, a i ∈ maximalIdeal A.R) :
    ∃ f : (mvPowerSeriesCompleteLocal fd (Fin 1)).R →ₐ[OE E] A.R, ∀ i, f (X i) = a i := by
  have := A.complete
  have hle : ∀ N, MvPolynomial.idealOfVars (Fin 1) (OE E) ^ N ≤
      (maximalIdeal A.R ^ N).comap (MvPolynomial.aeval (R := OE E) a) := fun N =>
    le_trans (Ideal.pow_right_mono
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simpa using ha i)) N)
      (Ideal.le_comap_pow _ N)
  let F : ∀ N, MvPowerSeries (Fin 1) (OE E) →ₐ[OE E] A.R ⧸ maximalIdeal A.R ^ N := fun N =>
    (Ideal.quotientMapₐ _ _ (hle N)).comp ((truncTotalAlgHom (Fin 1) (OE E) N).restrictScalars _)
  have hF : ∀ {m N : ℕ} (h : m ≤ N),
      (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right h)).comp (F N) = F m :=
    fun {m N} h => AlgHom.ext fun p => Ideal.Quotient.eq.2 (by
      have := hle m (truncTotal_sub_truncTotal_mem_pow_idealOfVars h le_rfl p)
      simpa using this)
  refine ⟨IsAdicComplete.liftAlgHom _ F hF, fun i => haus_eq (I := maximalIdeal A.R) fun N => ?_⟩
  refine Ideal.Quotient.eq.1 ((IsAdicComplete.mk_liftAlgHom _ F hF N (X i)).trans ?_)
  have := (truncTotalAlgHom (Fin 1) (OE E) N).commutes (MvPolynomial.X i)
  rw [alg_eq, MvPolynomial.coe_X] at this
  change Ideal.quotientMapₐ _ _ (hle N) (truncTotalAlgHom (Fin 1) (OE E) N (X i)) = _
  rw [this]
  exact congrArg (Ideal.Quotient.mk _) (MvPolynomial.aeval_X a i)

theorem disc_dom (A : CompleteNoetherianLocalAlgebra E) (t : A.R) (fd : FiniteDimensional ℚ_[l] E) (h : IsDisc A t) :
    IsDomain A.R := by
  let P := mvPowerSeriesCompleteLocal fd (Fin 1)
  have : IsDomain P.R := by
    change IsDomain (MvPowerSeries (Fin 1) (OE E)); exact NoZeroDivisors.to_isDomain _
  obtain ⟨φ, -, hφ⟩ := (h.up P (fun v => v.elim) (fun _ => X 0)
    (fun _ => mem_max.2 (by simp))).exists
  obtain ⟨ψ, hψ⟩ := ps_ev fd A (fun _ => t) fun _ => h.mem 0
  have e : ψ.comp φ = AlgHom.id (OE E) A.R :=
    (h.up A (fun v => v.elim) (fun _ => t) fun _ => h.mem 0).unique
      ⟨fun v => v.elim, fun i => by simp [hφ i, hψ 0]⟩ ⟨fun v => v.elim, fun _ => rfl⟩
  have hi : Function.Injective φ := fun x y hxy => by
    have := congrArg ψ hxy
    simpa [← AlgHom.comp_apply, e] using this
  exact Function.Injective.isDomain (φ : A.R →+* P.R) hi

end FramedDeformation.CiA2
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

noncomputable section
namespace FramedDeformation.CiA3
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def psB (B : CompleteNoetherianLocalAlgebra E) : CompleteNoetherianLocalAlgebra E :=
  have := B.complete
  have := ps_prec (σ := Fin 1) (O := B.R)
  { R := MvPowerSeries (Fin 1) B.R
    complete := ⟨⟩
    lam := fun o ho => mem_max.2 (by simpa [MvPowerSeries.algebraMap_apply] using B.lam o ho)
    res := fun r => by
      obtain ⟨o, ho⟩ := B.res (constantCoeff r)
      exact ⟨o, mem_max.2 (by simpa [MvPowerSeries.algebraMap_apply] using ho)⟩ }

def powerSeriesMapAlongPoint (B : CompleteNoetherianLocalAlgebra E) (b : B.R →ₐ[OE E] OE E) :
    MvPowerSeries (Fin 1) B.R →ₐ[OE E] MvPowerSeries (Fin 1) (OE E) :=
  { MvPowerSeries.map (b : B.R →+* OE E) with
    commutes' := fun o => by simp [MvPowerSeries.algebraMap_apply] }

theorem exists_powerSeries_extension_points (B : CompleteNoetherianLocalAlgebra E) (fd : FiniteDimensional ℚ_[l] E) (hB : IsDomain B.R) :
    ∃ (B' : CompleteNoetherianLocalAlgebra E) (ι : B.R →ₐ[OE E] B'.R) (s : B'.R), IsDomain B'.R ∧
      s ∈ maximalIdeal B'.R ∧ ∀ (b : OPt B) (o : OE E), ‖(o : Ql l)‖ < 1 →
        ∃ b' : OPt B', b'.comp ι = b ∧ b' s = o := by
  let B' := psB B
  have hD : IsDomain B'.R := by
    change IsDomain (MvPowerSeries (Fin 1) B.R); exact NoZeroDivisors.to_isDomain _
  let ι : B.R →ₐ[OE E] B'.R := IsScalarTower.toAlgHom (OE E) B.R (MvPowerSeries (Fin 1) B.R)
  refine ⟨B', ι, (X 0 : MvPowerSeries (Fin 1) B.R), hD, mem_max.2 (by simp), fun b o ho => ?_⟩
  let S := integersCompleteLocal E fd
  obtain ⟨ev, hev⟩ := CiA2.ps_ev fd S (fun _ => o) fun _ => mem_lam.2 ho
  refine ⟨ev.comp (powerSeriesMapAlongPoint B b), AlgHom.ext fun r => ?_, ?_⟩
  · change ev (MvPowerSeries.map (b : B.R →+* OE E) (C r)) = b r
    rw [MvPowerSeries.map_C]
    exact ev.commutes (b r)
  · change ev (MvPowerSeries.map (b : B.R →+* OE E) (X 0)) = o
    rw [MvPowerSeries.map_X]
    exact hev 0

end FramedDeformation.CiA3
end
end
section

noncomputable section
namespace FramedDeformation.ChainStatements

theorem mapPreservesLift_holds : MapPreservesLift := fun _ _ _ _ _ _ _ _ _ _ _ _ φ h => CiA1.isContinuousLift_map₂ h φ
theorem constantLift_holds : ConstantLift := fun _ _ _ _ _ _ _ _ _ _ B _ h => CiA1.lft_map_algebraMap_of_isIntegralLift B h
theorem liftSpecialisesIntegral_holds : LiftSpecialisesIntegral := fun _ _ _ _ _ _ _ _ _ A _ y _ h => CiA1.isIntegralLift_map_point_of_lft A y h
theorem lPart_holds : DependsOnlyOnEllComponents := fun _ _ _ _ D Rp ρ f y y' hD hA h => CiA1.comp_eq_of_local_map_eq D Rp ρ f y y' hD hA h
theorem ptMax_holds : PtMax := fun _ _ _ A y _ ha => CiA1.pt_max A y ha
theorem discDom_holds : DiscDom := fun _ _ _ A t fd h => CiA2.disc_dom A t fd h
theorem pSer_holds : PowerSeriesCompleteLocalDomain := fun _ _ _ B fd hB => CiA3.exists_powerSeries_extension_points B fd hB

end FramedDeformation.ChainStatements

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LinearPaths
def IsSmoothHomOn {Γ : Type} [Group Γ] (H : Subgroup G) (f : G → Γ) : Prop := IsHom H f ∧ Sm H f
def ConjBy (φ : Qb →+* ℂ) (c : G) : Prop := ∀ x, φ (c x) = (starRingEnd ℂ) (φ x)

def HasseNormTheorem : Prop := ∀ (p : ℕ) (k L : Fld) (s₀ : G) (a : Qb), p.Prime → FiniteDimensional ℚ L → GalOver k L →
  (Gal L).relIndex (Gal k) = p → s₀ ∈ Gal k → s₀ ∉ Gal L → a ∈ k → a ≠ 0 →
  (∀ P : Ideal Zb, P.IsMaximal → ∀ s ∈ AutomorphyLiftingStatement.loc k P, s ∉ Gal L →
    ∃ b : Qb, (∀ g ∈ AutomorphyLiftingStatement.loc L P, g b = b) ∧ ∏ i ∈ Finset.range p, (s ^ i) b = a) →
  (∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal k → c ∉ Gal L → ∃ b : Qb, b * c b = a) →
  ∃ b ∈ L, ∏ i ∈ Finset.range p, (s₀ ^ i) b = a
def SmoothHilbert90 : Prop := ∀ (H : Subgroup G) (β : G → Qb), (∀ g ∈ H, β g ≠ 0) →
  (∀ g ∈ H, ∀ h ∈ H, β (g * h) = β g * g (β h)) → Sm H β → ∃ b : Qb, b ≠ 0 ∧ ∀ g ∈ H, β g * b = g b
def Sign : Prop := ∀ (K : Fld) (φ : Qb →+* ℂ) (c : G), FiniteDimensional ℚ K → ConjBy φ c → c ∈ Gal K →
  ∃ χ : G → ℤˣ, IsSmoothHomOn (Gal K) χ ∧ ∀ φ' c', ConjBy φ' c' → c' ∈ Gal K → (χ c' = -1 ↔ ∀ x ∈ K, φ' x = φ x)
def ExistsSeparatingCharacter : Prop := ∀ (p : ℕ) (F M N : Fld), p.Prime → FiniteDimensional ℚ M → GalOver F M → AutomorphyLiftingStatement.cyc p ≤ M →
  FiniteDimensional ℚ N → ∃ (χ : G → Multiplicative (ZMod p)) (τ : G), IsSmoothHomOn (Gal M) χ ∧ τ ∈ Gal M ∧ τ ∈ Gal N ∧
    χ τ ≠ 1 ∧ ∀ t ∈ Gal F, t ∉ Gal M → χ (t⁻¹ * τ * t) = 1
def LocLift : Prop := ∀ (K : Fld) (P : Ideal Zb) (Γ' Γ : Type) [Group Γ'] [Group Γ] [Finite Γ'] (π : Γ' →* Γ)
  (ψ : G → Γ), FiniteDimensional ℚ K → P.IsMaximal → Function.Surjective π → IsSmoothHomOn (AutomorphyLiftingStatement.loc K P) ψ →
  (∀ g ∈ Ine P ⊓ Gal K, ψ g = 1) → ∃ ψ' : G → Γ', IsSmoothHomOn (AutomorphyLiftingStatement.loc K P) ψ' ∧ ∀ g ∈ AutomorphyLiftingStatement.loc K P, π (ψ' g) = ψ g
def CSplit : Prop := ∀ (p : ℕ) (K : Fld) (Γ' Γ : Type) [Group Γ'] [Group Γ] [Finite Γ'] (π : Γ' →* Γ)
  (ψ : G → Γ), p.Prime → FiniteDimensional ℚ K → AutomorphyLiftingStatement.cyc p ≤ K → Function.Surjective π → IsPGroup p Γ →
  π.ker ≤ Subgroup.center Γ' → Nat.card π.ker = p → IsSmoothHomOn (Gal K) ψ →
  (∀ P : Ideal Zb, P.IsMaximal → ∃ ψ' : G → Γ', IsSmoothHomOn (AutomorphyLiftingStatement.loc K P) ψ' ∧ ∀ g ∈ AutomorphyLiftingStatement.loc K P, π (ψ' g) = ψ g) →
  (∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal K → ∃ γ, π γ = ψ c ∧ γ * γ = 1) →
  ∃ ψ' : G → Γ', IsSmoothHomOn (Gal K) ψ' ∧ ∀ g ∈ Gal K, π (ψ' g) = ψ g
def GaschutzLift : Prop := ∀ (p : ℕ) (F K : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀] [Finite Γ₁] (π : Γ₁ →* Γ₀)
  (σ : G → Γ₀) (ψ : G → Γ₁), p.Prime → FiniteDimensional ℚ K → F ≤ K → ¬ p ∣ (Gal K).relIndex (Gal F) →
  Function.Surjective π → (∀ v ∈ π.ker, v ^ p = 1) → (∀ v ∈ π.ker, ∀ w ∈ π.ker, v * w = w * v) →
  IsSmoothHomOn (Gal F) σ → IsSmoothHomOn (Gal K) ψ → (∀ g ∈ Gal K, π (ψ g) = σ g) →
  ∃ ψ' : G → Γ₁, IsSmoothHomOn (Gal F) ψ' ∧ ∀ g ∈ Gal F, π (ψ' g) = σ g
def Tower : Prop := (∀ (L X N : Fld) (B : Finset ℕ), Fd L → FiniteDimensional ℚ X → GalOver (kp L) X →
    FiniteDimensional ℚ N → ∃ L', FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') X ∧
      ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal N) ∧
  (∀ N : Fld, FiniteDimensional ℚ N → ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ≤ Gal N) ∧
  (∀ L L' : Fld, FieldTower₃ L L' → L ≤ L') ∧
  (∀ L L' : Fld, Fd L → Fd L' → L ≤ L' → kp L ≤ kp L' ∧ Gal L' = Gal (kp L') ⊓ Gal L) ∧
  (∀ L : Fld, Fd L → FiniteDimensional ℚ (kp L) ∧ ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal (kp L) ∧ c * c = 1) ∧
  ∀ (K : Fld) (H : Subgroup G) (N : Fld), FiniteDimensional ℚ N → H ≤ Gal K → Gal K ⊓ Gal N ≤ H →
    FiniteDimensional ℚ K → ∃ K' : Fld, FiniteDimensional ℚ K' ∧ K ≤ K' ∧ Gal K' = H

structure Emb (p : ℕ) (L M : Fld) {Γ₁ Γ₀ : Type} [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀) (σ : G → Γ₀)
    (𝓘 : Set Γ₁) : Prop where
  prime : p.Prime
  fin : Finite Γ₁
  fd : Fd L
  fdM : FiniteDimensional ℚ M
  gal : GalOver (kp L) M
  le : L ≤ M
  mu : AutomorphyLiftingStatement.cyc (4 * p) ≤ M
  surj : Function.Surjective π
  kerIsPGroup : IsPGroup p π.ker
  hom : IsHom (Gal (kp L)) σ
  ker : ∀ g ∈ Gal (kp L), σ g = 1 ↔ g ∈ Gal M
  onto : ∀ γ, ∃ g ∈ Gal (kp L), σ g = γ
  sq : ∀ γ ∈ 𝓘, γ * γ = 1
  cj : ∀ γ ∈ 𝓘, ∀ δ, δ * γ * δ⁻¹ ∈ 𝓘
  inv : ∀ c, GreenbergWilesCohomology.Conj c → ∃ γ ∈ 𝓘, π γ = σ c
def LiftOverSylowField : Prop := ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀) (σ : G → Γ₀)
  (𝓘 : Set Γ₁), Emb p L M π σ 𝓘 → ∃ (L' K : Fld) (ψ : G → Γ₁), FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') M ∧
    FiniteDimensional ℚ K ∧ kp L' ≤ K ∧ ¬ p ∣ (Gal K).relIndex (Gal (kp L')) ∧ IsSmoothHomOn (Gal K) ψ ∧
    ∀ g ∈ Gal K, π (ψ g) = σ g
def TwSign : Prop := ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀) (σ : G → Γ₀)
  (𝓘 : Set Γ₁) (ψ : G → Γ₁), Emb p L M π σ 𝓘 → (∀ v ∈ π.ker, v ^ p = 1) →
  (∀ v ∈ π.ker, ∀ w ∈ π.ker, v * w = w * v) → IsSmoothHomOn (Gal (kp L)) ψ → (∀ g ∈ Gal (kp L), π (ψ g) = σ g) →
  ∃ ψ' : G → Γ₁, IsSmoothHomOn (Gal (kp L)) ψ' ∧ (∀ g ∈ Gal (kp L), π (ψ' g) = σ g) ∧ ∀ c, GreenbergWilesCohomology.Conj c → ψ' c ∈ 𝓘
def TwOnto : Prop := ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀) (σ : G → Γ₀)
  (𝓘 : Set Γ₁) (ψ : G → Γ₁), Emb p L M π σ 𝓘 → (∀ v ∈ π.ker, v ^ p = 1) →
  (∀ v ∈ π.ker, ∀ w ∈ π.ker, v * w = w * v) → (∀ W : Subgroup Γ₁, W.Normal → W ≤ π.ker → W = ⊥ ∨ W = π.ker) →
  IsSmoothHomOn (Gal (kp L)) ψ → (∀ g ∈ Gal (kp L), π (ψ g) = σ g) → (∀ c, GreenbergWilesCohomology.Conj c → ψ c ∈ 𝓘) →
  ∃ ψ' : G → Γ₁, IsSmoothHomOn (Gal (kp L)) ψ' ∧ (∀ g ∈ Gal (kp L), π (ψ' g) = σ g) ∧ (∀ c, GreenbergWilesCohomology.Conj c → ψ' c ∈ 𝓘) ∧
    ∀ γ, ∃ g ∈ Gal (kp L), ψ' g = γ
def Cores : Prop := ∀ (p : ℕ) (F K : Fld) (Γ₁ : Type) [Group Γ₁] [Finite Γ₁] (V : Subgroup Γ₁) (ψ : G → Γ₁)
  (χ : G → Multiplicative (ZMod p)) (ν : Γ₁), p.Prime → FiniteDimensional ℚ K → F ≤ K → V.Normal →
  (∀ v ∈ V, v ^ p = 1) → (∀ v ∈ V, ∀ w ∈ V, v * w = w * v) → IsSmoothHomOn (Gal F) ψ → IsSmoothHomOn (Gal K) χ → ν ∈ V →
  (∀ g ∈ Gal K, ψ g * ν = ν * ψ g) →
  ∃ x : G → Γ₁, (∀ g ∈ Gal F, x g ∈ V) ∧ IsSmoothHomOn (Gal F) (fun g => x g * ψ g) ∧
    (∀ g ∈ Gal K, (∀ t ∈ Gal F, t⁻¹ * g * t ∈ Gal K) → (∀ t ∈ Gal F, t ∉ Gal K → χ (t⁻¹ * g * t) = 1) →
      x g = ν ^ (Multiplicative.toAdd (χ g)).val) ∧
    ∀ c ∈ Gal F, c * c = 1 → ((∀ t ∈ Gal F, t⁻¹ * c * t ∈ Gal K → χ (t⁻¹ * c * t) = 1) →
        ∃ w ∈ V, x c * ψ c = w * ψ c * w⁻¹) ∧
      (c ∈ Gal K → (∀ t ∈ Gal F, t ∉ Gal K → t⁻¹ * c * t ∈ Gal K → χ (t⁻¹ * c * t) = 1) →
        ∃ w ∈ V, x c * ψ c = w * (ν ^ (Multiplicative.toAdd (χ c)).val * ψ c) * w⁻¹)
end FramedDeformation.LinearPaths
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LpTwSt
open FramedDeformation.LinearPaths

def TowerKillsLocalExtensions : Prop := ∀ (L X N : Fld) (B : Finset ℕ), Fd L → FiniteDimensional ℚ X → GalOver (kp L) X →
    FiniteDimensional ℚ N → ∃ L', FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') X ∧
      ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal N
def UnramifiedOutsideFinite : Prop := ∀ N : Fld, FiniteDimensional ℚ N → ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P →
  Ine P ≤ Gal N
def TowerInclusionProperties : Prop := (∀ L L' : Fld, FieldTower₃ L L' → L ≤ L') ∧
  (∀ L L' : Fld, Fd L → Fd L' → L ≤ L' → kp L ≤ kp L' ∧ Gal L' = Gal (kp L') ⊓ Gal L) ∧
  (∀ L : Fld, Fd L → FiniteDimensional ℚ (kp L) ∧ ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal (kp L) ∧ c * c = 1)
def OpenSubgroupGaloisCorrespondence : Prop := ∀ (K : Fld) (H : Subgroup G) (N : Fld), FiniteDimensional ℚ N → H ≤ Gal K →
  Gal K ⊓ Gal N ≤ H → FiniteDimensional ℚ K → ∃ K' : Fld, FiniteDimensional ℚ K' ∧ K ≤ K' ∧ Gal K' = H
def ComplexEmbeddingsConjugate : Prop := ∀ φ φ' : Qb →+* ℂ, ∃ t : G, ∀ x, φ' x = φ (t x)
def SignOdd : Prop := ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀) (σ : G → Γ₀)
  (𝓘 : Set Γ₁) (ψ : G → Γ₁), p ≠ 2 → Emb p L M π σ 𝓘 → (∀ v ∈ π.ker, v ^ p = 1) →
  (∀ v ∈ π.ker, ∀ w ∈ π.ker, v * w = w * v) → IsSmoothHomOn (Gal (kp L)) ψ → (∀ g ∈ Gal (kp L), π (ψ g) = σ g) →
  ∃ ψ' : G → Γ₁, IsSmoothHomOn (Gal (kp L)) ψ' ∧ (∀ g ∈ Gal (kp L), π (ψ' g) = σ g) ∧ ∀ c, GreenbergWilesCohomology.Conj c → ψ' c ∈ 𝓘
def SignTw : Prop := ∀ (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀) (σ : G → Γ₀)
  (𝓘 : Set Γ₁) (ψ : G → Γ₁), Emb 2 L M π σ 𝓘 → (∀ v ∈ π.ker, v ^ 2 = 1) →
  (∀ v ∈ π.ker, ∀ w ∈ π.ker, v * w = w * v) → IsSmoothHomOn (Gal (kp L)) ψ → (∀ g ∈ Gal (kp L), π (ψ g) = σ g) →
  ∃ ψ' : G → Γ₁, IsSmoothHomOn (Gal (kp L)) ψ' ∧ (∀ g ∈ Gal (kp L), π (ψ' g) = σ g) ∧ ∀ c, GreenbergWilesCohomology.Conj c → ψ' c ∈ 𝓘
def Elem : Prop := ∀ (p : ℕ) (Q : Type) [Group Q] [Finite Q] (N : Subgroup Q), p.Prime → N.Normal →
  IsPGroup p N → (∀ W : Subgroup Q, W.Normal → W ≤ N → W = ⊥ ∨ W = N) →
  (∀ v ∈ N, v ^ p = 1) ∧ ∀ v ∈ N, ∀ w ∈ N, v * w = w * v
def Sol (p : ℕ) (L M : Fld) {Γ₁ Γ₀ : Type} [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀) (σ : G → Γ₀)
    (𝓘 : Set Γ₁) : Prop :=
  ∃ (L' : Fld) (ψ : G → Γ₁), FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') M ∧ IsSmoothHomOn (Gal (kp L')) ψ ∧
    (∀ g ∈ Gal (kp L'), π (ψ g) = σ g) ∧ (∀ c, GreenbergWilesCohomology.Conj c → ψ c ∈ 𝓘) ∧ ∀ γ, ∃ g ∈ Gal (kp L'), ψ g = γ
def MinimalKernelEmbeddingStep : Prop := ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀) (σ : G → Γ₀)
  (𝓘 : Set Γ₁), Emb p L M π σ 𝓘 → (∀ v ∈ π.ker, v ^ p = 1) → (∀ v ∈ π.ker, ∀ w ∈ π.ker, v * w = w * v) →
  (∀ W : Subgroup Γ₁, W.Normal → W ≤ π.ker → W = ⊥ ∨ W = π.ker) → Sol p L M π σ 𝓘
def EmbeddingProblemSolvable : Prop := ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀) (σ : G → Γ₀)
  (𝓘 : Set Γ₁), Emb p L M π σ 𝓘 → Sol p L M π σ 𝓘

theorem tower_of (hA : TowerKillsLocalExtensions) (hB : UnramifiedOutsideFinite) (hE : TowerInclusionProperties) (hC : OpenSubgroupGaloisCorrespondence) : Tower :=
  ⟨hA, hB, hE.1, hE.2.1, hE.2.2, hC⟩

theorem twSign_of (hO : SignOdd) (h2 : SignTw) : TwSign := by
  intro p L M Γ₁ Γ₀ _ _ π σ 𝓘 ψ he hv hc hψ hl
  by_cases hp : p = 2
  · subst hp; exact h2 L M Γ₁ Γ₀ π σ 𝓘 ψ he hv hc hψ hl
  · exact hO p L M Γ₁ Γ₀ π σ 𝓘 ψ hp he hv hc hψ hl

theorem realise_of (hI : EmbeddingProblemSolvable) : FramedDeformation.T.Realise := by
  intro p L M Γ₁ Γ₀ _ _ _ π σ hp hL hM hgal hLM hmu hs hpg hσ hk ho hinv
  obtain ⟨L', ψ, h1, h2, h3, h4, h5, -, h7⟩ := hI p L M Γ₁ Γ₀ π σ {γ | γ * γ = 1}
    { prime := hp, fin := inferInstance, fd := hL, fdM := hM, gal := hgal, le := hLM, mu := hmu, surj := hs,
      kerIsPGroup := hpg, hom := hσ, ker := hk, onto := ho, sq := fun γ h => h,
      cj := fun γ h δ => by
        show δ * γ * δ⁻¹ * (δ * γ * δ⁻¹) = 1
        have : γ * γ = 1 := h
        calc δ * γ * δ⁻¹ * (δ * γ * δ⁻¹) = δ * (γ * γ) * δ⁻¹ := by group
          _ = 1 := by rw [this]; group
      inv := fun c hc => by obtain ⟨γ, h1, h2⟩ := hinv c hc; exact ⟨γ, h2, h1⟩ }
  exact ⟨L', ψ, h1, h2, h3, h4.1, h4.2, h5, h7⟩

end FramedDeformation.LpTwSt
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LpTwR
open FramedDeformation.LinearPaths

theorem rStep_holds (hW : LiftOverSylowField) (hG : GaschutzLift) (hS : TwSign) (hO : TwOnto) (hT : Tower) :
    FramedDeformation.LpTwSt.MinimalKernelEmbeddingStep := by
  intro p L M Γ₁ Γ₀ _ _ π σ 𝓘 he hv hc hmin
  have := he.fin
  obtain ⟨-, -, T3, T4, -, -⟩ := hT
  obtain ⟨L₁, K, ψ₀, hTw, hF₁, hD, hKf, hKle, hidx, hψ₀, hl₀⟩ := hW p L M Γ₁ Γ₀ π σ 𝓘 he
  obtain ⟨hkp, hGL₁⟩ := T4 L L₁ he.fd hF₁ (T3 L L₁ hTw)
  have hsub : Gal (kp L₁) ≤ Gal (kp L) := Gal_anti hkp
  have hML : Gal M ≤ Gal L := Gal_anti he.le
  have hσ : IsSmoothHomOn (Gal (kp L₁)) σ :=
    ⟨fun a ha b hb => he.hom a (hsub ha) b (hsub hb),
      ⟨M, he.fdM, fun g hg hgM => (he.ker g (hsub hg)).2 hgM⟩⟩
  obtain ⟨ψ₁, hψ₁, hl₁⟩ := hG p (kp L₁) K Γ₁ Γ₀ π σ ψ₀ he.prime hKf hKle hidx he.surj hv hc hσ hψ₀ hl₀
  have hfL₁ : FiniteDimensional ℚ L₁ := hF₁.1.fd
  have hfM : FiniteDimensional ℚ M := he.fdM
  have hM₁ : Gal (M ⊔ L₁) = Gal M ⊓ Gal L₁ := Gal_sup M L₁
  have hker : ∀ g ∈ Gal (kp L₁), g ∈ Gal M → g ∈ Gal (M ⊔ L₁) := by
    intro g hg hgM
    rw [hM₁, hGL₁]
    exact ⟨hgM, hg, hML hgM⟩
  have he₁ : Emb p L₁ (M ⊔ L₁) π σ 𝓘 :=
    { prime := he.prime, fin := he.fin, fd := hF₁, fdM := inferInstance,
      gal := ⟨(inf_le_left : kp L₁ ≤ L₁).trans le_sup_right, fun g hg h hh => by
        rw [hM₁] at hh
        have h1 : g * h * g⁻¹ ∈ Gal M := he.gal.2 g (hsub hg) h hh.1
        have h2 : h ∈ Gal (kp L₁) := Gal_anti (inf_le_left : kp L₁ ≤ L₁) hh.2
        exact hker _ (mul_mem (mul_mem hg h2) (inv_mem hg)) h1⟩,
      le := le_sup_right, mu := he.mu.trans le_sup_left, surj := he.surj, kerIsPGroup := he.kerIsPGroup,
      hom := hσ.1,
      ker := fun g hg => ⟨fun h => hker g hg ((he.ker g (hsub hg)).1 h), fun h => by
        rw [hM₁] at h; exact (he.ker g (hsub hg)).2 h.1⟩,
      onto := fun γ => by
        obtain ⟨g, hg, rfl⟩ := he.onto γ
        obtain ⟨h, hh, hhg⟩ := hD g hg
        refine ⟨h, hh, ?_⟩
        have e := he.hom h (hsub hh) (h⁻¹ * g) (mul_mem (inv_mem (hsub hh)) hg)
        rw [mul_inv_cancel_left, (he.ker _ (mul_mem (inv_mem (hsub hh)) hg)).2 hhg, mul_one] at e
        exact e.symm,
      sq := he.sq, cj := he.cj, inv := he.inv }
  obtain ⟨ψ₂, hψ₂, hl₂, hI₂⟩ := hS p L₁ (M ⊔ L₁) Γ₁ Γ₀ π σ 𝓘 ψ₁ he₁ hv hc hψ₁ hl₁
  obtain ⟨ψ₃, hψ₃, hl₃, hI₃, hon⟩ := hO p L₁ (M ⊔ L₁) Γ₁ Γ₀ π σ 𝓘 ψ₂ he₁ hv hc hmin hψ₂ hl₂ hI₂
  exact ⟨L₁, ψ₃, hTw, hF₁, hD, hψ₃, hl₃, hI₃, hon⟩

end FramedDeformation.LpTwR
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LpTwE

theorem le_of_tower₁₂ {L L' : Fld} (h : FieldTower₃ L L') : L ≤ L' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => obtain ⟨d, hd⟩ := hs; exact ih.trans hd.2.2.2.1

theorem towerInclusionProperties_holds : FramedDeformation.LpTwSt.TowerInclusionProperties := by
  refine ⟨fun L L' h => le_of_tower₁₂ h, fun L L' hL hL' h => ⟨PolarisedDeformation.hu.totally_real_subfield_mono h, ?_⟩, fun L hL => ⟨?_, ?_⟩⟩
  · refine le_antisymm (le_inf (Gal_anti inf_le_left) (Gal_anti h)) (PolarisedDeformation.hu.cm_key hL hL' h)
  · have : FiniteDimensional ℚ L := hL.1.fd
    exact Module.Finite.of_injective (IntermediateField.inclusion (inf_le_left : kp L ≤ L)).toLinearMap
      (IntermediateField.inclusion (inf_le_left : kp L ≤ L)).injective
  · exact fun c hc => ⟨PolarisedDeformation.hu.conj_mem hc, PolarisedDeformation.hf.conj_sq hc⟩

end FramedDeformation.LpTwE
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LpTwB

theorem fin_mem (d : Zb) (hd : d ≠ 0) : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → d ∉ P := by
  have h := Ideal.comap_ne_bot_of_integral_mem (R := ℤ) (I := Ideal.span {d}) hd
    (Ideal.mem_span_singleton_self d) (Algebra.IsIntegral.isIntegral d)
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨n.natAbs.primeFactors, fun P hP hB hdP => ?_⟩
  have := hP.isPrime
  have h1 : algebraMap ℤ Zb n ∈ P := (Ideal.span_singleton_le_iff_mem P).2 hdP (Ideal.mem_comap.1 hn)
  have h2 : ((n.natAbs : ℕ) : Zb) ∈ P := by
    rcases Int.natAbs_eq n with e | e
    · rw [e] at h1; simpa using h1
    · rw [e] at h1; simpa using h1
  obtain ⟨p, hp, hpP⟩ := exists_prime_mem (P := P) (Int.natAbs_ne_zero.2 hn0) h2
  exact hB p hp (Nat.prime_of_mem_primeFactors hp) hpP

theorem fix_int (y : Qb) (hy : IsIntegral ℤ y) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P, g y = y := by
  have key : ∀ z ∈ ((minpoly ℚ y).aroots Qb).toFinset, ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal →
      Off B P → ∀ x : Zb, (x : Qb) = y - z → x ∉ P ∨ z = y := by
    intro z _
    by_cases hz : ∃ x₀ : Zb, (x₀ : Qb) = y - z ∧ z ≠ y
    · obtain ⟨x₀, hx₀, hne⟩ := hz
      have h0 : x₀ ≠ 0 := by
        intro h
        have e : y - z = 0 := by rw [← hx₀, h]; simp
        exact hne (sub_eq_zero.1 e).symm
      obtain ⟨B, hB⟩ := fin_mem x₀ h0
      exact ⟨B, fun P hP hO x hx => Or.inl (by
        rw [show x = x₀ from NumberField.RingOfIntegers.ext (hx.trans hx₀.symm)]; exact hB P hP hO)⟩
    · exact ⟨∅, fun P hP hO x hx => Or.inr (by by_contra hne; exact hz ⟨x, hx, hne⟩)⟩
  choose! Bf hBf using key
  refine ⟨((minpoly ℚ y).aroots Qb).toFinset.biUnion Bf, fun P hP hO g hg => ?_⟩
  by_contra hne
  have hy0 : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
  have hz : g y ∈ ((minpoly ℚ y).aroots Qb).toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hy0, ?_⟩
    have e := Polynomial.aeval_algHom_apply (g : Qb →ₐ[ℚ] Qb) y (minpoly ℚ y)
    rw [minpoly.aeval, map_zero] at e
    exact e
  let yZ : Zb := ⟨y, hy⟩
  have h1 : ((g • yZ : Zb) : Qb) = g (yZ : Qb) := rfl
  have h2 : (yZ : Qb) = y := rfl
  have hx : ((yZ - g • yZ : Zb) : Qb) = y - g y := by
    rw [show ((yZ - g • yZ : Zb) : Qb) = (yZ : Qb) - ((g • yZ : Zb) : Qb) from map_sub _ _ _, h1, h2]
  have hm : g • yZ - yZ ∈ P := hg yZ
  have hm' : yZ - g • yZ ∈ P := by rw [← neg_sub]; exact P.neg_mem hm
  rcases hBf (g y) hz P hP (fun p hp => hO p (Finset.mem_biUnion.2 ⟨g y, hz, hp⟩)) _ hx with h | h
  · exact h hm'
  · exact hne h

theorem unramifiedOutsideFinite_holds : FramedDeformation.LpTwSt.UnramifiedOutsideFinite := by
  intro N hN
  have hfg : N.toSubalgebra.toSubmodule.FG := Module.Finite.iff_fg.1 hN
  obtain ⟨t, ht⟩ := IntermediateField.fg_of_fg_toSubalgebra N (Subalgebra.fg_of_fg_toSubmodule hfg)
  have key : ∀ s ∈ t, ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P, g s = s := by
    intro s _
    obtain ⟨m, hm, hmi⟩ := IsAlgebraic.exists_integral_multiple
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic s))
    obtain ⟨B, hB⟩ := fix_int _ hmi
    refine ⟨B, fun P hP hO g hg => ?_⟩
    have e := hB P hP hO g hg
    rw [zsmul_eq_mul, map_mul, map_intCast] at e
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 hm) e
  choose! Bf hBf using key
  refine ⟨t.biUnion Bf, fun P hP hO => ?_⟩
  intro g hg
  rw [← ht]
  have hsub : (t : Set Qb) ⊆ IntermediateField.fixedField (Subgroup.zpowers g) := by
    intro s hs
    have e : g s = s := hBf s hs P hP (fun p hp => hO p (Finset.mem_biUnion.2 ⟨s, hs, hp⟩)) g hg
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    have : f ∈ MulAction.stabilizer G s := Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 e) hf
    exact MulAction.mem_stabilizer_iff.1 this
  exact (IntermediateField.le_iff_le (Subgroup.zpowers g) _).1 (IntermediateField.adjoin_le_iff.2 hsub)
    (Subgroup.mem_zpowers g)

end FramedDeformation.LpTwB
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LpTwC

theorem complexEmbeddingsConjugate_holds : FramedDeformation.LpTwSt.ComplexEmbeddingsConjugate := by
  intro φ φ'
  let _ : Algebra Qb ℂ := φ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun q => by
    simp [RingHom.algebraMap_toAlgebra]
  exact ⟨(φ'.toRatAlgHom).restrictNormal' Qb, fun x => by
    have e := AlgHom.restrictNormal_commutes (φ'.toRatAlgHom) Qb x
    exact e.symm⟩

theorem openSubgroupGaloisCorrespondence_holds : FramedDeformation.LpTwSt.OpenSubgroupGaloisCorrespondence := by
  intro K H N hN hHK hKN hK
  have hs : Gal (K ⊔ N) ≤ H := by rw [Gal_sup]; exact hKN
  have ho : IsOpen (H : Set G) :=
    Subgroup.isOpen_mono hs (IntermediateField.fixingSubgroup_isOpen (K ⊔ N))
  let Hc : ClosedSubgroup G := ⟨H, H.isClosed_of_isOpen ho⟩
  refine ⟨IntermediateField.fixedField H, ?_, (IntermediateField.le_iff_le H K).2 hHK,
    InfiniteGalois.fixingSubgroup_fixedField Hc⟩
  have hle : IntermediateField.fixedField H ≤ K ⊔ N := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (K ⊔ N)]
    exact IntermediateField.fixedField_le hs
  exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

end FramedDeformation.LpTwC
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.LpTwO

theorem hom_one {Γ : Type} [Group Γ] {H : Subgroup G} {f : G → Γ} (h : IsHom H f) : f 1 = 1 := by
  have e := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

theorem odd_conj {Γ : Type} [Group Γ] (p : ℕ) (hp : p % 2 = 1) (γ x : Γ) (hγ : γ * γ = 1)
    (hx : x * x = 1) (hv : (x * γ⁻¹) ^ p = 1) : ∃ k : ℕ, x = (x * γ⁻¹) ^ k * γ * ((x * γ⁻¹) ^ k)⁻¹ := by
  set v := x * γ⁻¹ with hvd
  have hi : γ⁻¹ = γ := inv_eq_of_mul_eq_one_right hγ
  have hxv : x = v * γ := by rw [hvd]; group
  have h1 : γ * v * γ⁻¹ = v⁻¹ := by
    have e : v * (γ * v * γ) = 1 := by rw [← hx, hxv]; group
    rw [hi]; exact eq_inv_of_mul_eq_one_right e
  refine ⟨(p + 1) / 2, ?_⟩
  set w := v ^ ((p + 1) / 2)
  have h2 : γ * w * γ⁻¹ = w⁻¹ := by
    show γ * v ^ ((p + 1) / 2) * γ⁻¹ = (v ^ ((p + 1) / 2))⁻¹
    rw [← conj_pow, h1, inv_pow]
  have h3 : w * w = v := by
    rw [← pow_add, show (p + 1) / 2 + (p + 1) / 2 = p + 1 by omega, pow_succ, hv, one_mul]
  calc x = w * w * γ := by rw [h3, hxv]
    _ = w * (γ * w * γ⁻¹)⁻¹ * γ := by rw [h2, inv_inv]
    _ = w * γ * w⁻¹ := by group

theorem signOdd_holds : FramedDeformation.LpTwSt.SignOdd := by
  intro p L M Γ₁ Γ₀ _ _ π σ 𝓘 ψ hp2 he hv hc hψ hl
  refine ⟨ψ, hψ, hl, fun c hcc => ?_⟩
  have hcG : c ∈ Gal (kp L) := PolarisedDeformation.hu.conj_mem hcc
  obtain ⟨γ, hγI, hγ⟩ := he.inv c hcc
  have hx : ψ c * ψ c = 1 := by
    rw [← hψ.1 c hcG c hcG, PolarisedDeformation.hf.conj_sq hcc, hom_one hψ.1]
  have hker : ψ c * γ⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hγ, hl c hcG, mul_inv_cancel]
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (he.prime.odd_of_ne_two hp2)
  obtain ⟨k, hk⟩ := odd_conj p hodd γ (ψ c) (he.sq γ hγI) hx (hv _ hker)
  rw [hk]; exact he.cj γ hγI _

end FramedDeformation.LpTwO
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.FiniteGroupMinimalQuotient
open FramedDeformation.LinearPaths FramedDeformation.LpTwSt

theorem hom_one {Γ : Type} [Group Γ] {H : Subgroup G} {f : G → Γ} (hf : IsHom H f) : f 1 = 1 := by
  have h := hf 1 H.one_mem 1 H.one_mem
  rw [one_mul] at h
  calc f 1 = (f 1)⁻¹ * (f 1 * f 1) := by group
    _ = 1 := by rw [← h]; group

theorem hom_inv {Γ : Type} [Group Γ] {H : Subgroup G} {f : G → Γ} (hf : IsHom H f) {g : G} (hg : g ∈ H) :
    f g⁻¹ = (f g)⁻¹ := by
  have h := hf g⁻¹ (H.inv_mem hg) g hg
  rw [inv_mul_cancel, hom_one hf] at h
  exact eq_inv_of_mul_eq_one_left h.symm

def kerOn {Γ : Type} [Group Γ] (H : Subgroup G) (f : G → Γ) (hf : IsHom H f) : Subgroup G where
  carrier := {g | g ∈ H ∧ f g = 1}
  one_mem' := ⟨H.one_mem, hom_one hf⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨H.mul_mem ha hb, by rw [hf a ha b hb, ha', hb', one_mul]⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨H.inv_mem ha, by rw [hom_inv hf ha, ha', inv_one]⟩

theorem leOfGal {a b : Fld} (h : Gal b ≤ Gal a) : a ≤ b :=
  fun _ hx => mem_of_fixed fun _ hg => mem_Gal.1 (h hg) _ hx

variable {Γ₁ Γ₀ : Type} [Group Γ₁] [Group Γ₀]

theorem quo_emb {p : ℕ} {L M : Fld} {π : Γ₁ →* Γ₀} {σ : G → Γ₀} {𝓘 : Set Γ₁} (e : Emb p L M π σ 𝓘)
    (W : Subgroup Γ₁) [W.Normal] (hW : W ≤ π.ker) :
    Emb p L M (QuotientGroup.lift W π hW) σ ((fun x : Γ₁ => (x : Γ₁ ⧸ W)) '' 𝓘) := by
  have := e.fin
  refine
    { prime := e.prime, fin := inferInstance, fd := e.fd, fdM := e.fdM, gal := e.gal, le := e.le,
      mu := e.mu, surj := ?_, kerIsPGroup := ?_, hom := e.hom, ker := e.ker, onto := e.onto, sq := ?_, cj := ?_,
      inv := ?_ }
  · intro y
    obtain ⟨x, hx⟩ := e.surj y
    exact ⟨(x : Γ₁ ⧸ W), by rw [QuotientGroup.lift_mk]; exact hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have hx : x ∈ π.ker := by rw [MonoidHom.mem_ker] at hy ⊢; rwa [QuotientGroup.lift_mk] at hy
    obtain ⟨k, hk⟩ := e.kerIsPGroup ⟨x, hx⟩
    refine ⟨k, Subtype.ext ?_⟩
    have := congrArg Subtype.val hk
    simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one] at this ⊢
    rw [← QuotientGroup.mk_pow, this, QuotientGroup.mk_one]
  · rintro _ ⟨γ, hγ, rfl⟩
    show ((γ : Γ₁ ⧸ W)) * (γ : Γ₁ ⧸ W) = 1
    rw [← QuotientGroup.mk_mul, e.sq γ hγ, QuotientGroup.mk_one]
  · rintro _ ⟨γ, hγ, rfl⟩ δ
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective δ
    exact ⟨d * γ * d⁻¹, e.cj γ hγ d, by simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩
  · intro c hc
    obtain ⟨γ, hγ, h⟩ := e.inv c hc
    exact ⟨(γ : Γ₁ ⧸ W), ⟨γ, hγ, rfl⟩, by rw [QuotientGroup.lift_mk]; exact h⟩

theorem ker_lift_mem {π : Γ₁ →* Γ₀} (W : Subgroup Γ₁) [W.Normal] (hW : W ≤ π.ker) (x : Γ₁) :
    (x : Γ₁ ⧸ W) ∈ (QuotientGroup.lift W π hW).ker ↔ x ∈ π.ker := by
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, QuotientGroup.lift_mk]

theorem quo_min [Finite Γ₁] {π : Γ₁ →* Γ₀} (W : Subgroup Γ₁) [W.Normal] (hW : W ≤ π.ker)
    (hmax : ∀ W' : Subgroup Γ₁, W'.Normal → W ≤ W' → W' < π.ker → Nat.card W' ≤ Nat.card W) :
    ∀ V : Subgroup (Γ₁ ⧸ W), V.Normal → V ≤ (QuotientGroup.lift W π hW).ker →
      V = ⊥ ∨ V = (QuotientGroup.lift W π hW).ker := by
  intro V hV hVk
  have hW'n : (V.comap (QuotientGroup.mk' W)).Normal := Subgroup.Normal.comap hV _
  have hle : W ≤ V.comap (QuotientGroup.mk' W) := fun x hx => by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact V.one_mem
  have hk : V.comap (QuotientGroup.mk' W) ≤ π.ker := fun x hx => (ker_lift_mem W hW x).mp (hVk hx)
  rcases lt_or_eq_of_le hk with hlt | heq
  · left
    have hcard := hmax _ hW'n hle hlt
    have h0 : W = V.comap (QuotientGroup.mk' W) := Subgroup.eq_of_le_of_card_ge hle hcard
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have hx : x ∈ V.comap (QuotientGroup.mk' W) := hy
    rw [← h0] at hx
    exact (Subgroup.mem_bot).mpr ((QuotientGroup.eq_one_iff x).mpr hx)
  · right
    refine le_antisymm hVk ?_
    intro y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have hx : x ∈ V.comap (QuotientGroup.mk' W) := by rw [heq]; exact (ker_lift_mem W hW x).mp hy
    exact hx

theorem exists_max [Finite Γ₁] (K : Subgroup Γ₁) (hK : K ≠ ⊥) :
    ∃ W : Subgroup Γ₁, W.Normal ∧ W < K ∧
      ∀ W' : Subgroup Γ₁, W'.Normal → W ≤ W' → W' < K → Nat.card W' ≤ Nat.card W := by
  have hex : ∃ n, ∃ W : Subgroup Γ₁, W.Normal ∧ W < K ∧ Nat.card K - Nat.card W = n :=
    ⟨_, ⊥, inferInstance, bot_lt_iff_ne_bot.mpr hK, rfl⟩
  obtain ⟨W, hWn, hWK, hWc⟩ := Nat.find_spec hex
  refine ⟨W, hWn, hWK, fun W' hn _ hlt => ?_⟩
  have h1 := Nat.find_min' hex ⟨W', hn, hlt, rfl⟩
  have h2 := Subgroup.card_le_of_le hlt.le
  have h3 := Subgroup.card_le_of_le hWK.le
  omega

end FramedDeformation.FiniteGroupMinimalQuotient
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.FiniteGroupInduction
open FramedDeformation.LinearPaths FramedDeformation.LpTwSt FramedDeformation.FiniteGroupMinimalQuotient

variable {Γ₁ Γ₀ : Type} [Group Γ₁] [Group Γ₀]

theorem mk_emb (hT : FramedDeformation.LinearPaths.Tower) {p : ℕ} {L M L₁ : Fld} {π : Γ₁ →* Γ₀} {σ : G → Γ₀} {𝓘 : Set Γ₁}
    (e : Emb p L M π σ 𝓘) (W : Subgroup Γ₁) [W.Normal] (hW : W ≤ π.ker) (ψ₁ : G → Γ₁ ⧸ W)
    (hL₁ : FieldTower₃ L L₁) (hF₁ : Fd L₁) (hψ : IsSmoothHomOn (Gal (kp L₁)) ψ₁)
    (hπψ : ∀ g ∈ Gal (kp L₁), QuotientGroup.lift W π hW (ψ₁ g) = σ g)
    (hc : ∀ c, GreenbergWilesCohomology.Conj c → ψ₁ c ∈ (fun x : Γ₁ => (x : Γ₁ ⧸ W)) '' 𝓘)
    (hon : ∀ γ, ∃ g ∈ Gal (kp L₁), ψ₁ g = γ) :
    ∃ M₂ : Fld, Emb p L₁ M₂ (QuotientGroup.mk' W) ψ₁ 𝓘 ∧ Gal M₂ ≤ Gal M := by
  have hLL := hT.2.2.1 L L₁ hL₁
  obtain ⟨hkp, hgal⟩ := hT.2.2.2.1 L L₁ e.fd hF₁ hLL
  obtain ⟨hfd, -⟩ := hT.2.2.2.2.1 L₁ hF₁
  obtain ⟨N, hN, hNk⟩ := hψ.2
  have hHM : kerOn (Gal (kp L₁)) ψ₁ hψ.1 ≤ Gal M := fun g hg => by
    have h1 : g ∈ Gal (kp L) := Gal_anti hkp hg.1
    refine (e.ker g h1).mp ?_
    rw [← hπψ g hg.1, hg.2, map_one]
  obtain ⟨M₂, hM₂, hkM, hGM⟩ := hT.2.2.2.2.2 (kp L₁) (kerOn (Gal (kp L₁)) ψ₁ hψ.1) N hN
    (fun g hg => hg.1) (fun g hg => ⟨hg.1, hNk g hg.1 hg.2⟩) hfd
  have hM₂M : Gal M₂ ≤ Gal M := by rw [hGM]; exact hHM
  have hL₁M₂ : Gal M₂ ≤ Gal L₁ := fun g hg => by
    rw [hgal]
    have hg' : g ∈ kerOn (Gal (kp L₁)) ψ₁ hψ.1 := by rw [← hGM]; exact hg
    exact ⟨hg'.1, Gal_anti e.le (hM₂M hg)⟩
  refine ⟨M₂,
    { prime := e.prime, fin := e.fin, fd := hF₁, fdM := hM₂, gal := ⟨hkM, ?_⟩, le := leOfGal hL₁M₂,
      mu := le_trans e.mu (leOfGal hM₂M), surj := QuotientGroup.mk'_surjective W, kerIsPGroup := ?_, hom := hψ.1,
      ker := ?_, onto := hon, sq := e.sq, cj := e.cj, inv := ?_ }, hM₂M⟩
  · intro g hg h hh
    rw [hGM] at hh ⊢
    have hgh : g * h ∈ Gal (kp L₁) := Subgroup.mul_mem _ hg hh.1
    have hgi : g⁻¹ ∈ Gal (kp L₁) := Subgroup.inv_mem _ hg
    refine ⟨Subgroup.mul_mem _ hgh hgi, ?_⟩
    rw [hψ.1 _ hgh _ hgi, hψ.1 _ hg _ hh.1, hh.2, mul_one, ← hψ.1 _ hg _ hgi, mul_inv_cancel,
      hom_one hψ.1]
  · rw [QuotientGroup.ker_mk']; exact e.kerIsPGroup.to_le hW
  · intro g hg
    rw [hGM]; exact ⟨fun h => ⟨hg, h⟩, fun h => h.2⟩
  · intro c hc'
    obtain ⟨γ, hγ, h⟩ := hc c hc'
    exact ⟨γ, hγ, h⟩

theorem card_lt [Finite Γ₁] {W K : Subgroup Γ₁} (h : W < K) : Nat.card W < Nat.card K := by
  rcases (Subgroup.card_le_of_le h.le).lt_or_eq with h1 | h1
  · exact h1
  · exact absurd (Subgroup.eq_of_le_of_card_ge h.le h1.ge) h.ne

theorem rInd (hS : FramedDeformation.LpTwSt.MinimalKernelEmbeddingStep) (hE : FramedDeformation.LpTwSt.Elem) (hT : FramedDeformation.LinearPaths.Tower) : FramedDeformation.LpTwSt.EmbeddingProblemSolvable := by
  suffices h : ∀ n : ℕ, ∀ (p : ℕ) (L M : Fld) (Γ₁ Γ₀ : Type) [Group Γ₁] [Group Γ₀] (π : Γ₁ →* Γ₀)
      (σ : G → Γ₀) (𝓘 : Set Γ₁), Nat.card π.ker = n → Emb p L M π σ 𝓘 → FramedDeformation.LpTwSt.Sol p L M π σ 𝓘 by
    intro p L M Γ₁ Γ₀ _ _ π σ 𝓘 e
    exact h _ p L M Γ₁ Γ₀ π σ 𝓘 rfl e
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p L M Γ₁ Γ₀ _ _ π σ 𝓘 hn e
  have := e.fin
  by_cases hK : π.ker = ⊥
  · apply hS p L M Γ₁ Γ₀ π σ 𝓘 e
    · intro v hv; rw [hK, Subgroup.mem_bot] at hv; rw [hv, one_pow]
    · intro v hv w hw; rw [hK, Subgroup.mem_bot] at hv hw; rw [hv, hw]
    · intro W _ hW; left; rw [hK] at hW; exact eq_bot_iff.mpr hW
  obtain ⟨W, hWn, hWK, hmax⟩ := exists_max π.ker hK
  have hWk : W ≤ π.ker := hWK.le
  have e' := quo_emb e W hWk
  have hmin := quo_min W hWk hmax
  have hel := hE p (Γ₁ ⧸ W) (QuotientGroup.lift W π hWk).ker e.prime inferInstance e'.kerIsPGroup hmin
  obtain ⟨L₁, ψ₁, hL₁, hF₁, hD₁, hψ₁, hπ₁, hc₁, ho₁⟩ :=
    hS p L M (Γ₁ ⧸ W) Γ₀ (QuotientGroup.lift W π hWk) σ _ e' hel.1 hel.2 hmin
  obtain ⟨M₂, e₂, hM₂⟩ := mk_emb hT e W hWk ψ₁ hL₁ hF₁ hψ₁ hπ₁ hc₁ ho₁
  have hlt : Nat.card (QuotientGroup.mk' W).ker < n := by
    rw [QuotientGroup.ker_mk', ← hn]; exact card_lt hWK
  obtain ⟨L₂, ψ₂, hL₂, hF₂, hD₂, hψ₂, hπ₂, hc₂, ho₂⟩ :=
    ih _ hlt p L₁ M₂ Γ₁ (Γ₁ ⧸ W) (QuotientGroup.mk' W) ψ₁ 𝓘 rfl e₂
  have lieTransportOfStructure₃ := hT.2.2.1 L₁ L₂ hL₂
  have hkp := (hT.2.2.2.1 L₁ L₂ hF₁ hF₂ lieTransportOfStructure₃).1
  refine ⟨L₂, ψ₂, hL₁.trans hL₂, hF₂, ?_, hψ₂, ?_, hc₂, ho₂⟩
  · intro g hg
    obtain ⟨h₁, hh₁, h1⟩ := hD₁ g hg
    obtain ⟨h₂, hh₂, h2⟩ := hD₂ h₁ hh₁
    refine ⟨h₂, hh₂, ?_⟩
    have := Subgroup.mul_mem _ (hM₂ h2) h1
    simpa [mul_assoc] using this
  · intro g hg
    rw [← hπ₁ g (Gal_anti hkp hg), ← hπ₂ g hg]
    rw [QuotientGroup.mk'_apply, QuotientGroup.lift_mk]

end FramedDeformation.FiniteGroupInduction
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace FramedDeformation.LpScSt

def TorsionPadicRootsOfUnityBounded : Prop := ∀ (l : ℕ) [Fact l.Prime], ∃ k : ℕ, 0 < k ∧
  ∀ u : ℤ_[l]ˣ, ∀ j : ℕ, 0 < j → u ^ j = 1 → u ^ k = 1

def EpsInf : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld), FiniteDimensional ℚ L →
  ∀ k : ℕ, 0 < k → ∃ g ∈ Gal L, eps l g ^ k ≠ 1

def Core : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (K : Type) [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] (ι : Type) [Fintype ι] (n : ι → ℕ)
  (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (ψ : K →* ℤ_[l]ˣ),
  FiniteDimensional ℚ_[l] E →
  (∀ i, Continuous (ρ i) ∧ (∀ g s t, ρ i g s t ∈ OE E) ∧
    Submodule.span (Ql l) (Set.range (ρ i)) = ⊤) →
  Continuous ψ → (∀ g, (∀ i, ∃ z : Ql l, ρ i g = z • 1) → ψ g = 1) →
  ∃ k : ℕ, 0 < k ∧ ∀ g, ψ g ^ k = 1

open Filter Topology

noncomputable def dq {l : ℕ} [Fact l.Prime] {K : Type} [Group K] {ι : Type} {n : ι → ℕ}
    (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (m : ℕ) (g : K) :
    ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l) :=
  fun i => ((l : Ql l) ^ m)⁻¹ • (ρ i g - 1)

def Fam {l : ℕ} [Fact l.Prime] (E : Cf l) {K : Type} [Group K] [TopologicalSpace K] {ι : Type}
    {n : ι → ℕ} (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) : Prop :=
  FiniteDimensional ℚ_[l] E ∧ ∀ i, Continuous (ρ i) ∧ (∀ g s t, ρ i g s t ∈ OE E) ∧
    Submodule.span (Ql l) (Set.range (ρ i)) = ⊤

def LieLimitElement : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (K : Type) [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] (ι : Type) [Fintype ι] (n : ι → ℕ)
  (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (i₀ : ι), Fam E ρ → n i₀ = 1 →
  (∀ k : ℕ, 0 < k → ∃ g, ρ i₀ g ^ k ≠ 1) →
  ∃ (g : ℕ → K) (c : ι → Ql l), c i₀ ≠ 0 ∧ Tendsto (fun m => dq ρ m (g m)) atTop (𝓝 fun i => c i • 1)

def Filt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (K : Type) [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] (ι : Type) [Fintype ι] (n : ι → ℕ)
  (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (i₀ : ι), Fam E ρ → n i₀ = 1 →
  (∀ g, (∀ i, ∃ z : Ql l, ρ i g = z • 1) → ρ i₀ g = 1) →
  ∀ (g : ℕ → K) (c : ι → Ql l), Tendsto (fun m => dq ρ m (g m)) atTop (𝓝 fun i => c i • 1) → c i₀ = 0

end FramedDeformation.LpScSt
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology

namespace FramedDeformation.LpScSt2

attribute [local instance 100] LieRing.ofAssociativeRing

def LL {l : ℕ} [Fact l.Prime] {K : Type} [Group K] {ι : Type} {n : ι → ℕ}
    (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) :
    Set (∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) :=
  {X | ∃ g : ℕ → K, Tendsto (fun m => LpScSt.dq ρ m (g m)) atTop (𝓝 X)}

noncomputable def ComponentwiseAdjoint {l : ℕ} [Fact l.Prime] {K : Type} [Group K] {ι : Type} {n : ι → ℕ}
    (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (k : K)
    (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l) :=
  fun i => ρ i k * X i * ρ i k⁻¹

def LieLimitAddClosed : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (K : Type) [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] (ι : Type) [Fintype ι] (n : ι → ℕ)
  (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)), LpScSt.Fam E ρ →
  ∀ X ∈ LL ρ, ∀ Y ∈ LL ρ, X + Y ∈ LL ρ

def LieLimitPadicSmulClosed : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (K : Type) [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] (ι : Type) [Fintype ι] (n : ι → ℕ)
  (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)), LpScSt.Fam E ρ →
  ∀ X ∈ LL ρ, ∀ a : ℤ_[l], (a : ℚ_[l]) • X ∈ LL ρ

def LieLimitConjStable : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (K : Type) [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] (ι : Type) [Fintype ι] (n : ι → ℕ)
  (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)), LpScSt.Fam E ρ →
  ∀ X ∈ LL ρ, ∀ k : K, ComponentwiseAdjoint ρ k X ∈ LL ρ

def LieLimitBracketMemSpan : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (K : Type) [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] (ι : Type) [Fintype ι] (n : ι → ℕ)
  (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)), LpScSt.Fam E ρ →
  ∀ X ∈ LL ρ, ∀ Y ∈ LL ρ, X * Y - Y * X ∈ Submodule.span ℚ_[l] (LL ρ)

def LieLimitEntriesMem : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (K : Type) [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] (ι : Type) [Fintype ι] (n : ι → ℕ)
  (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)), LpScSt.Fam E ρ →
  ∀ X ∈ LL ρ, ∀ i s t, X i s t ∈ E

def LieLimitNonzeroEntry : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (K : Type) [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] (ι : Type) [Fintype ι] (n : ι → ℕ)
  (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (i₀ : ι), LpScSt.Fam E ρ → n i₀ = 1 →
  (∀ k : ℕ, 0 < k → ∃ g, ρ i₀ g ^ k ≠ 1) → ∃ X ∈ LL ρ, X i₀ ≠ 0

def Perf : Prop := ∀ (F : Type) [Field F] [CharZero F] (L : Type) [LieRing L] [LieAlgebra F L]
  [FiniteDimensional F L] (M : Type) [AddCommGroup M] [Module F M] (f : L →ₗ[F] M), (∀ x y : L, f ⁅x, y⁆ = 0) → f ≠ 0 →
  ∃ x ∈ LieAlgebra.radical F L, f x ≠ 0

def RadAut : Prop := ∀ (F : Type) [Field F] (L : Type) [LieRing L] [LieAlgebra F L]
  [FiniteDimensional F L] (φ : L ≃ₗ⁅F⁆ L), ∀ x ∈ LieAlgebra.radical F L, φ x ∈ LieAlgebra.radical F L

def Fix : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Group K] (ι : Type) [Fintype ι] (n : ι → ℕ)
  (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l))
  (r : LieSubalgebra ℚ_[l] (∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l))),
  FiniteDimensional ℚ_[l] r → LieAlgebra.IsSolvable r →
  (∀ i, Submodule.span (Ql l) (Set.range (ρ i)) = ⊤) → (∀ k, ∀ x ∈ r, ComponentwiseAdjoint ρ k x ∈ r) →
  ∃ U : Subgroup K, U.FiniteIndex ∧ ∀ u ∈ U, ∀ x ∈ r, ComponentwiseAdjoint ρ u x = x

def Avg : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Group K] (ι : Type) [Fintype ι] (n : ι → ℕ)
  (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (i₀ : ι)
  (gg : Submodule ℚ_[l] (∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)))
  (x : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (U : Subgroup K),
  (∀ i, Submodule.span (Ql l) (Set.range (ρ i)) = ⊤) → n i₀ = 1 → (∀ k, ∀ X ∈ gg, ComponentwiseAdjoint ρ k X ∈ gg) →
  x ∈ gg → x i₀ ≠ 0 → U.FiniteIndex → (∀ u ∈ U, ComponentwiseAdjoint ρ u x = x) →
  ∃ x' ∈ gg, (∀ i, ∃ z : Ql l, x' i = z • 1) ∧ x' i₀ ≠ 0

end FramedDeformation.LpScSt2
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology

noncomputable section
namespace FramedDeformation.LieLimitClosure
open FramedDeformation.LpScSt FramedDeformation.LpScSt2

variable {l : ℕ} [Fact l.Prime] {K : Type} [Group K] {ι : Type} {n : ι → ℕ}

theorem differenceQuotient_mul (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (m : ℕ) (a b : K) :
    dq ρ m (a * b) = dq ρ m a + dq ρ m b + ((l : Ql l) ^ m) • (dq ρ m a * dq ρ m b) := by
  funext i
  have hl : ((l : Ql l) ^ m) ≠ 0 := pow_ne_zero _ LocalLiftingRing.l_ne
  have hc : (l : Ql l) ^ m * ((l : Ql l) ^ m)⁻¹ * ((l : Ql l) ^ m)⁻¹ = ((l : Ql l) ^ m)⁻¹ := by
    field_simp
  simp only [dq, map_mul, Pi.add_apply, Pi.mul_apply, Pi.smul_apply]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, hc, ← smul_add, ← smul_add]
  congr 1
  noncomm_ring

theorem ad_differenceQuotient (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (m : ℕ) (k a : K) :
    ComponentwiseAdjoint ρ k (dq ρ m a) = dq ρ m (k * a * k⁻¹) := by
  funext i
  have h1 : ρ i k * ρ i k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  simp only [FramedDeformation.LpScSt2.ComponentwiseAdjoint, dq, map_mul]
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_one, h1]

theorem tendsto_ell_pow_zero : Tendsto (fun m : ℕ => (l : Ql l) ^ m) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one LocalLiftingRing.norm_l

theorem lieLimit_add_closed_holds : FramedDeformation.LpScSt2.LieLimitAddClosed := by
  intro l _ E K _ _ _ _ ι _ n ρ _ X hX Y hY
  obtain ⟨g, hg⟩ := hX
  obtain ⟨h, hh⟩ := hY
  refine ⟨fun m => g m * h m, ?_⟩
  have h0 : Tendsto (fun m => ((l : Ql l) ^ m) • (dq ρ m (g m) * dq ρ m (h m))) atTop (𝓝 0) := by
    have := (tendsto_ell_pow_zero (l := l)).smul (hg.mul hh)
    rwa [zero_smul] at this
  have := (hg.add hh).add h0
  rw [add_zero] at this
  exact this.congr fun m => (differenceQuotient_mul ρ m (g m) (h m)).symm

theorem lieLimit_conj_stable_holds : FramedDeformation.LpScSt2.LieLimitConjStable := by
  intro l _ E K _ _ _ _ ι _ n ρ _ X hX k
  obtain ⟨g, hg⟩ := hX
  refine ⟨fun m => k * g m * k⁻¹, ?_⟩
  have hcont : Continuous (FramedDeformation.LpScSt2.ComponentwiseAdjoint ρ k) :=
    continuous_pi fun i => (continuous_const.mul (continuous_apply i)).mul continuous_const
  exact ((hcont.tendsto X).comp hg).congr fun m => ad_differenceQuotient ρ m k (g m)

theorem llE : FramedDeformation.LpScSt2.LieLimitEntriesMem := by
  intro l _ E K _ _ _ _ ι _ n ρ hF X hX i s t
  obtain ⟨g, hg⟩ := hX
  have hfd : FiniteDimensional ℚ_[l] (Subalgebra.toSubmodule E.toSubalgebra) := hF.1
  have hcl : IsClosed ((Subalgebra.toSubmodule E.toSubalgebra : Submodule ℚ_[l] (Ql l)) : Set (Ql l)) :=
    Submodule.closed_of_finiteDimensional _
  have hcont : Continuous fun Z : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l) => Z i s t :=
    (continuous_apply i).matrix_elem s t
  refine hcl.mem_of_tendsto ((hcont.tendsto X).comp hg) (Eventually.of_forall fun m => ?_)
  show dq ρ m (g m) i s t ∈ E
  simp only [dq, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  refine mul_mem (inv_mem (pow_mem (natCast_mem E l) m)) (sub_mem ((LocalLiftingRing.mem_coefficientRing_iff.1 ((hF.2 i).2.1 _ s t)).1) ?_)
  rw [Matrix.one_apply]
  split_ifs
  · exact one_mem E
  · exact zero_mem E

end FramedDeformation.LieLimitClosure
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.GaloisGroupInclusions
open FramedDeformation.LinearPaths

theorem gal_iff (K : Fld) (g : G) : g ∈ Gal K ↔ ∀ x ∈ K, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff K g

theorem hom_one {Γ : Type} [Group Γ] {H : Subgroup G} {f : G → Γ} (h : IsHom H f) : f 1 = 1 := by
  have e := h 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

theorem hom_inv {Γ : Type} [Group Γ] {H : Subgroup G} {f : G → Γ} (h : IsHom H f) {g : G} (hg : g ∈ H) :
    f g⁻¹ = (f g)⁻¹ := by
  have e := h g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, hom_one h] at e
  exact eq_inv_of_mul_eq_one_left e.symm

theorem hom_conj {Γ : Type} [Group Γ] {H : Subgroup G} {f : G → Γ} (h : IsHom H f) {t c : G}
    (ht : t ∈ H) (hc : c ∈ H) : f (t⁻¹ * c * t) = (f t)⁻¹ * f c * f t := by
  rw [h _ (mul_mem (inv_mem ht) hc) _ ht, h _ (inv_mem ht) _ hc, hom_inv h ht]

def cmp (φ : Qb →+* ℂ) (t : G) : Qb →+* ℂ := φ.comp t.toAlgHom.toRingHom

theorem cmp_apply (φ : Qb →+* ℂ) (t : G) (x : Qb) : cmp φ t x = φ (t x) := rfl

theorem conjBy_conj {φ : Qb →+* ℂ} {c : G} (h : ConjBy φ c) (t : G) : ConjBy (cmp φ t) (t⁻¹ * c * t) := by
  intro x
  simp only [cmp_apply, AlgEquiv.mul_apply]
  rw [show t (t⁻¹ (c (t x))) = c (t x) from t.apply_symm_apply _]
  exact h (t x)

theorem conj_of {φ : Qb →+* ℂ} {c : G} (h : ConjBy φ c) : GreenbergWilesCohomology.Conj c := ⟨φ, h⟩

theorem cyc_le (m n : ℕ) (h : m ∣ n) : AutomorphyLiftingStatement.cyc m ≤ AutomorphyLiftingStatement.cyc n := by
  unfold AutomorphyLiftingStatement.cyc
  refine IntermediateField.adjoin_le_iff.2 fun z hz => IntermediateField.subset_adjoin _ _ ?_
  obtain ⟨k, rfl⟩ := h
  show z ^ (m * k) = 1
  rw [pow_mul, show z ^ m = 1 from hz, one_pow]

theorem not_gal_of_conj {φ : Qb →+* ℂ} {c : G} (h : ConjBy φ c) {M : Fld} (hM : AutomorphyLiftingStatement.cyc 4 ≤ M) :
    c ∉ Gal M := by
  intro hc
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qb) (by norm_num : 0 < 2)
  have hz4 : z ∈ AutomorphyLiftingStatement.cyc 4 := IntermediateField.subset_adjoin _ _ (by
    show z ^ 4 = 1
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz]; norm_num)
  have hcz : c z = z := (gal_iff M c).1 hc z (hM hz4)
  have e := h z
  rw [hcz] at e
  set w := φ z
  have hw : w ^ 2 = -1 := by simp only [w, ← map_pow, hz, map_neg, map_one]
  have hr : ((w.re : ℝ) : ℂ) = w := Complex.conj_eq_iff_re.1 e.symm
  have h2 : ((w.re ^ 2 : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by
    push_cast; rw [hr, hw]
  have h3 : w.re ^ 2 = -1 := Complex.ofReal_injective h2
  nlinarith [sq_nonneg w.re]

theorem conj_sq {L : Fld} (hT : Tower) (hL : Fd L) {c : G} (hc : GreenbergWilesCohomology.Conj c) :
    c ∈ Gal (kp L) ∧ c * c = 1 := (hT.2.2.2.2.1 L hL).2 c hc

theorem kp_le_of_emb {p : ℕ} {L M : Fld} {Γ₁ Γ₀ : Type} [Group Γ₁] [Group Γ₀] {π : Γ₁ →* Γ₀} {σ : G → Γ₀}
    {𝓘 : Set Γ₁} (he : Emb p L M π σ 𝓘) : kp L ≤ M := le_trans inf_le_left he.le

theorem gal_le_gal_realSubfield_of_embeddingProblem {p : ℕ} {L M : Fld} {Γ₁ Γ₀ : Type} [Group Γ₁] [Group Γ₀] {π : Γ₁ →* Γ₀} {σ : G → Γ₀}
    {𝓘 : Set Γ₁} (he : Emb p L M π σ 𝓘) : Gal M ≤ Gal (kp L) := fun g hg =>
  (gal_iff _ g).2 fun x hx => (gal_iff _ g).1 hg x (kp_le_of_emb he hx)

end FramedDeformation.GaloisGroupInclusions
end
end
section

namespace FramedDeformation.LpScSt3

def SolvableLieImageIrreducible : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Group K] (ι : Type) [Fintype ι] (n : ι → ℕ)
  (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (AutomorphyLiftingStatement.Ql l)) (L : Type) [LieRing L]
  [LieAlgebra ℚ_[l] L] [FiniteDimensional ℚ_[l] L] [LieAlgebra.IsSolvable L]
  (φ : L →ₗ[ℚ_[l]] (∀ i, Matrix (Fin (n i)) (Fin (n i)) (AutomorphyLiftingStatement.Ql l))),
  (∀ x y : L, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) →
  (∀ i, Submodule.span (AutomorphyLiftingStatement.Ql l) (Set.range (ρ i)) = ⊤) →
  (∀ k x, ∃ y, φ y = LpScSt2.ComponentwiseAdjoint ρ k (φ x)) →
  ∃ U : Subgroup K, U.FiniteIndex ∧ ∀ u ∈ U, ∀ x, LpScSt2.ComponentwiseAdjoint ρ u (φ x) = φ x

end FramedDeformation.LpScSt3
end
