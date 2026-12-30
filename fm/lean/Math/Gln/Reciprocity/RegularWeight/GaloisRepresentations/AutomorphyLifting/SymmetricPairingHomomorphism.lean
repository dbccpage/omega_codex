import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.CoefficientSystems
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.GoodPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix

noncomputable section
namespace FramedDeformation.GradedHomFromPairing
variable {A : Type} [CommRing A] {m : ℕ}

def dg (ρ : G → Matrix (Fin m) (Fin m) A) (b : G → A) (g : G) : BlockMatrix₃ m A :=
  fromBlocks (ρ g) 0 0 (b g • (ρ g⁻¹)ᵀ)
def cm (X Y : Matrix (Fin m) (Fin m) A) : BlockMatrix₃ m A := fromBlocks 0 X Y 0
def rr (K : Subgroup G) (c : G) (ρ : G → Matrix (Fin m) (Fin m) A) (b : G → A) (X Y : Matrix (Fin m) (Fin m) A)
    (g : G) : BlockMatrix₃ m A := by
  classical exact if g ∈ K then dg ρ b g else dg ρ b (g * c) * cm X Y
def aa (K : Subgroup G) (c : G) (b : G → A) (g : G) : A := by
  classical exact if g ∈ K then b g else b (g * c)

structure Hyp (H K : Subgroup G) (c : G) (ρ : G → Matrix (Fin m) (Fin m) A) (b : G → A)
    (X Y : Matrix (Fin m) (Fin m) A) : Prop where
  le : K ≤ H
  cH : c ∈ H
  cK : c ∉ K
  cc : c * c = 1
  two : ∀ g ∈ H, ∀ h ∈ H, g ∉ K → h ∉ K → g * h ∈ K
  hom : IsHom K ρ
  one : ρ 1 = 1
  isHom_b : IsHom K b
  b1 : b 1 = 1
  bc : ∀ g ∈ K, b (c * g * c) = b g
  xy : X * Y = 1
  yx : Y * X = 1
  sym : Xᵀ = X
  pairingCondition : ∀ g ∈ K, ρ (c * g * c) * X * (ρ g)ᵀ = b g • X

section
variable {H K : Subgroup G} {c : G} {ρ : G → Matrix (Fin m) (Fin m) A} {b : G → A}
  {X Y : Matrix (Fin m) (Fin m) A}

lemma blockDiagonal_one₃ (h : Hyp H K c ρ b X Y) : dg ρ b 1 = 1 := by
  simp [dg, h.one, h.b1, fromBlocks_one]

lemma blockDiagonal_mul₃ (h : Hyp H K c ρ b X Y) {g k : G} (hg : g ∈ K) (hk : k ∈ K) :
    dg ρ b (g * k) = dg ρ b g * dg ρ b k := by
  have e1 : ρ (g * k) = ρ g * ρ k := h.hom g hg k hk
  have e2 : ρ (g * k)⁻¹ = ρ k⁻¹ * ρ g⁻¹ := by
    rw [_root_.mul_inv_rev]; exact h.hom _ (K.inv_mem hk) _ (K.inv_mem hg)
  have e3 : b (g * k) = b g * b k := h.isHom_b g hg k hk
  simp only [dg, fromBlocks_multiply, e1, e2, e3, transpose_mul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (b g), smul_zero]

lemma inv_self (h : Hyp H K c ρ b X Y) {g : G} (hg : g ∈ K) : ρ g * ρ g⁻¹ = 1 := by
  rw [← h.hom _ hg _ (K.inv_mem hg), mul_inv_cancel, h.one]

lemma self_inv (h : Hyp H K c ρ b X Y) {g : G} (hg : g ∈ K) : ρ g⁻¹ * ρ g = 1 := by
  rw [← h.hom _ (K.inv_mem hg) _ hg, inv_mul_cancel, h.one]

lemma b_inv (h : Hyp H K c ρ b X Y) {g : G} (hg : g ∈ K) : b g * b g⁻¹ = 1 := by
  rw [← h.isHom_b _ hg _ (K.inv_mem hg), mul_inv_cancel, h.b1]

lemma cm_sq (h : Hyp H K c ρ b X Y) : cm X Y * cm X Y = 1 := by
  simp [cm, fromBlocks_multiply, h.xy, h.yx, fromBlocks_one]

lemma c_inv (h : Hyp H K c ρ b X Y) : c⁻¹ = c := inv_eq_of_mul_eq_one_right h.cc

lemma conj_mem_subgroup (h : Hyp H K c ρ b X Y) {g : G} (hg : g ∈ K) : c * g * c ∈ K := by
  have h1 : c * g ∉ K := fun hm => h.cK (by simpa using K.mul_mem hm (K.inv_mem hg))
  exact h.two _ (H.mul_mem h.cH (h.le hg)) _ h.cH h1 h.cK

lemma off_mem (h : Hyp H K c ρ b X Y) {g : G} (hH : g ∈ H) (hg : g ∉ K) : g * c ∈ K :=
  h.two _ hH _ h.cH hg h.cK


lemma key (h : Hyp H K c ρ b X Y) {k : G} (hk : k ∈ K) :
    cm X Y * dg ρ b k = dg ρ b (c * k * c) * cm X Y := by
  have i1 : ρ (c * k * c) * X = b k • (X * (ρ k⁻¹)ᵀ) := by
    calc ρ (c * k * c) * X = ρ (c * k * c) * X * ((ρ k)ᵀ * (ρ k⁻¹)ᵀ) := by
          rw [← transpose_mul, self_inv h hk, transpose_one, Matrix.mul_one]
      _ = (ρ (c * k * c) * X * (ρ k)ᵀ) * (ρ k⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = b k • (X * (ρ k⁻¹)ᵀ) := by rw [h.pairingCondition k hk, Matrix.smul_mul]
  have hinv : (c * k * c)⁻¹ = c * k⁻¹ * c := by
    simp only [_root_.mul_inv_rev, c_inv h, mul_assoc]
  have t : ρ k⁻¹ * (X * (ρ (c * k⁻¹ * c))ᵀ) = b k⁻¹ • X := by
    have := congrArg transpose (h.pairingCondition _ (K.inv_mem hk))
    simpa only [transpose_mul, transpose_transpose, h.sym, transpose_smul, Matrix.mul_assoc] using this
  have t2 : X * (ρ (c * k⁻¹ * c))ᵀ = b k⁻¹ • (ρ k * X) := by
    calc X * (ρ (c * k⁻¹ * c))ᵀ = ρ k * ρ k⁻¹ * (X * (ρ (c * k⁻¹ * c))ᵀ) := by
          rw [inv_self h hk, Matrix.one_mul]
      _ = ρ k * (ρ k⁻¹ * (X * (ρ (c * k⁻¹ * c))ᵀ)) := Matrix.mul_assoc _ _ _
      _ = b k⁻¹ • (ρ k * X) := by rw [t, Matrix.mul_smul]
  have t3 : (ρ (c * k⁻¹ * c))ᵀ * Y = b k⁻¹ • (Y * ρ k) := by
    calc (ρ (c * k⁻¹ * c))ᵀ * Y = Y * X * (ρ (c * k⁻¹ * c))ᵀ * Y := by rw [h.yx, Matrix.one_mul]
      _ = Y * (X * (ρ (c * k⁻¹ * c))ᵀ) * Y := by simp only [Matrix.mul_assoc]
      _ = b k⁻¹ • (Y * ρ k * (X * Y)) := by
          rw [t2]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = b k⁻¹ • (Y * ρ k) := by rw [h.xy, Matrix.mul_one]
  have i2 : b (c * k * c) • ((ρ (c * k * c)⁻¹)ᵀ * Y) = Y * ρ k := by
    rw [hinv, t3, h.bc k hk, smul_smul, b_inv h hk, one_smul]
  simp only [dg, cm, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_smul, Matrix.smul_mul, i1, i2, smul_zero]

lemma y_sym (h : Hyp H K c ρ b X Y) : Yᵀ = Y := by
  calc Yᵀ = Yᵀ * (X * Y) := by rw [h.xy, Matrix.mul_one]
    _ = (X * Y)ᵀ * Y := by rw [transpose_mul, h.sym, Matrix.mul_assoc]
    _ = Y := by rw [h.xy, transpose_one, Matrix.one_mul]

lemma blockDiagonal_splitSymmetricForm (h : Hyp H K c ρ b X Y) {k : G} (hk : k ∈ K) :
    dg ρ b k * SplitSymmetricForm m A * (dg ρ b k)ᵀ = b k • SplitSymmetricForm m A := by
  have e : (ρ k⁻¹)ᵀ * (ρ k)ᵀ = 1 := by rw [← transpose_mul, inv_self h hk, transpose_one]
  simp only [dg, SplitSymmetricForm, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_smul, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, transpose_zero, transpose_smul,
    transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, inv_self h hk, e, smul_zero]

lemma cm_J (h : Hyp H K c ρ b X Y) : cm X Y * SplitSymmetricForm m A * (cm X Y)ᵀ = SplitSymmetricForm m A := by
  simp only [cm, SplitSymmetricForm, fromBlocks_multiply, fromBlocks_transpose, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, transpose_zero, y_sym h, h.sym,
    h.xy, h.yx]

lemma cc' (h : Hyp H K c ρ b X Y) (x : G) : c * (c * x) = x := by rw [← mul_assoc, h.cc, one_mul]

lemma gradedHom_of_mem (g : G) (hg : g ∈ K) : rr K c ρ b X Y g = dg ρ b g := by simp [rr, hg]
lemma gradedHom_of_notMem (g : G) (hg : g ∉ K) : rr K c ρ b X Y g = dg ρ b (g * c) * cm X Y := by simp [rr, hg]
lemma aa_of_mem (g : G) (hg : g ∈ K) : aa K c b g = b g := by simp [aa, hg]
lemma aa_of_not_mem (g : G) (hg : g ∉ K) : aa K c b g = b (g * c) := by simp [aa, hg]

lemma gradedHom_mul (h : Hyp H K c ρ b X Y) {g k : G} (hg : g ∈ H) (hk : k ∈ H) :
    rr K c ρ b X Y (g * k) = rr K c ρ b X Y g * rr K c ρ b X Y k := by
  by_cases gK : g ∈ K <;> by_cases kK : k ∈ K
  · rw [gradedHom_of_mem _ (K.mul_mem gK kK), gradedHom_of_mem _ gK, gradedHom_of_mem _ kK, blockDiagonal_mul₃ h gK kK]
  · have gk : g * k ∉ K := fun m => kK (by simpa using K.mul_mem (K.inv_mem gK) m)
    rw [gradedHom_of_notMem _ gk, gradedHom_of_mem _ gK, gradedHom_of_notMem _ kK, mul_assoc g, blockDiagonal_mul₃ h gK (off_mem h hk kK), Matrix.mul_assoc]
  · have gk : g * k ∉ K := fun m => gK (by simpa using K.mul_mem m (K.inv_mem kK))
    rw [gradedHom_of_notMem _ gk, gradedHom_of_notMem _ gK, gradedHom_of_mem _ kK, Matrix.mul_assoc, key h kK, ← Matrix.mul_assoc,
      ← blockDiagonal_mul₃ h (off_mem h hg gK) (conj_mem_subgroup h kK)]
    congr 2; simp only [mul_assoc, cc' h]
  · have gk : g * k ∈ K := h.two _ hg _ hk gK kK
    have e1 := key h (off_mem h hk kK)
    rw [gradedHom_of_mem _ gk, gradedHom_of_notMem _ gK, gradedHom_of_notMem _ kK, Matrix.mul_assoc, ← Matrix.mul_assoc (cm X Y), e1,
      Matrix.mul_assoc, cm_sq h, Matrix.mul_one, ← blockDiagonal_mul₃ h (off_mem h hg gK) (conj_mem_subgroup h (off_mem h hk kK))]
    congr 1; simp only [mul_assoc, cc' h, h.cc, mul_one]

lemma rr_mul_splitSymmetricForm_mul_transpose (h : Hyp H K c ρ b X Y) {g : G} (hg : g ∈ H) :
    rr K c ρ b X Y g * SplitSymmetricForm m A * (rr K c ρ b X Y g)ᵀ = aa K c b g • SplitSymmetricForm m A := by
  by_cases gK : g ∈ K
  · rw [gradedHom_of_mem _ gK, aa_of_mem _ gK, blockDiagonal_splitSymmetricForm h gK]
  · rw [gradedHom_of_notMem _ gK, aa_of_not_mem _ gK, transpose_mul, ← blockDiagonal_splitSymmetricForm h (off_mem h hg gK)]
    calc dg ρ b (g * c) * cm X Y * SplitSymmetricForm m A * ((cm X Y)ᵀ * (dg ρ b (g * c))ᵀ)
        = dg ρ b (g * c) * (cm X Y * SplitSymmetricForm m A * (cm X Y)ᵀ) * (dg ρ b (g * c))ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [cm_J h]

theorem gHom (h : Hyp H K c ρ b X Y) (pol : Prop) (L : Fld) (hL : Gal L = K) :
    FramedDeformation.IsBlockInducedHom pol L H (aa K c b) (rr K c ρ b X Y) where
  hom := fun g hg k hk => gradedHom_mul h hg hk
  one := by rw [gradedHom_of_mem _ K.one_mem, blockDiagonal_one₃ h]
  ev := fun g _ hg => by
    rw [hL] at hg; rw [gradedHom_of_mem _ hg]; simp [dg]
  od := fun g _ hg => by
    rw [hL] at hg; rw [gradedHom_of_notMem _ hg]
    simp [dg, cm, fromBlocks_multiply]
  orth := fun _ g hg => rr_mul_splitSymmetricForm_mul_transpose h hg

lemma rr_upperLeft_block (g : G) (hg : g ∈ K) : (rr K c ρ b X Y g).toBlocks₁₁ = ρ g := by
  rw [gradedHom_of_mem _ hg]; simp [dg]

end
end FramedDeformation.GradedHomFromPairing
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix FramedDeformation.GradedHomFromPairing

noncomputable section
namespace FramedDeformation.GradedHomBaseChange
variable {A A' : Type} [CommRing A] [CommRing A'] {m : ℕ}

lemma blockDiagonal_map₂ (f : A →+* A') (ρ : G → Matrix (Fin m) (Fin m) A) (b : G → A) (g : G) :
    (dg ρ b g).map f = dg (fun g => (ρ g).map f) (fun g => f (b g)) g := by
  simp [dg, fromBlocks_map, transpose_map, Matrix.map_smul']

lemma cm_map (f : A →+* A') (X Y : Matrix (Fin m) (Fin m) A) :
    (cm X Y).map f = cm (X.map f) (Y.map f) := by
  simp [cm, fromBlocks_map]

lemma gradedHom_map₂ (f : A →+* A') (K : Subgroup G) (c : G) (ρ : G → Matrix (Fin m) (Fin m) A) (b : G → A)
    (X Y : Matrix (Fin m) (Fin m) A) (g : G) :
    (rr K c ρ b X Y g).map f = rr K c (fun g => (ρ g).map f) (fun g => f (b g)) (X.map f) (Y.map f) g := by
  by_cases hg : g ∈ K
  · rw [gradedHom_of_mem _ hg, gradedHom_of_mem _ hg, blockDiagonal_map₂]
  · rw [gradedHom_of_notMem _ hg, gradedHom_of_notMem _ hg, Matrix.map_mul, blockDiagonal_map₂, cm_map]

lemma map_aa (f : A →+* A') (K : Subgroup G) (c : G) (b : G → A) (g : G) :
    f (aa K c b g) = aa K c (fun g => f (b g)) g := by
  by_cases hg : g ∈ K
  · rw [aa_of_mem _ hg, aa_of_mem _ hg]
  · rw [aa_of_not_mem _ hg, aa_of_not_mem _ hg]

end FramedDeformation.GradedHomBaseChange
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix FramedDeformation.GradedHomFromPairing PolarisedDeformation

noncomputable section
namespace FramedDeformation.GradedHomCyclotomicCharacter
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

lemma eps_one' : eps l 1 = 1 := LocalLiftingRing.B.eps_one
lemma eps_inv_mul (g : G) : eps l g⁻¹ * eps l g = 1 := by
  rw [← LocalLiftingRing.B.eps_mul, inv_mul_cancel, eps_one']
lemma eps_norm (g : G) : ‖eps l g‖ ≤ 1 := by
  rw [eps, norm_algebraMap']; exact PadicInt.norm_le_one _

def eO (l : ℕ) [Fact l.Prime] (g : G) : Ol l := ⟨eps l g, mem_padicClosureIntegers_iff_norm_le_one₂.2 (eps_norm g)⟩
def bO (l m : ℕ) [Fact l.Prime] (g : G) : Ol l := eO l g⁻¹ ^ (m - 1)
abbrev fo (l : ℕ) [Fact l.Prime] : Ol l →+* Ql l := algebraMap (Ol l) (Ql l)
def rho (R : Rep m (Ol l)) (g : G) : Matrix (Fin m) (Fin m) (Ql l) := (R g).val.map (fo l)
def bq (l m : ℕ) [Fact l.Prime] (g : G) : Ql l := fo l (bO l m g)
def pairingMatrix₂ (X : GL (Fin m) (Ol l)) : Matrix (Fin m) (Fin m) (Ql l) := X.val.map (fo l)
def yq (X : GL (Fin m) (Ol l)) : Matrix (Fin m) (Fin m) (Ql l) := (X⁻¹).val.map (fo l)

lemma bq_eq_eps_inv_pow (g : G) : bq l m g = eps l g⁻¹ ^ (m - 1) := by
  simp [bq, bO, eO]

lemma rho_gen (R : Rep m (Ol l)) (g : G) : rho R g = (gen R g).val := rfl

lemma auxiliaryMap_mul {a b : G} : bq l m (a * b) = bq l m a * bq l m b := by
  rw [bq_eq_eps_inv_pow, bq_eq_eps_inv_pow, bq_eq_eps_inv_pow, _root_.mul_inv_rev, LocalLiftingRing.B.eps_mul, mul_pow, mul_comm]

theorem hyp {L : Fld} {c : G} {R : Rep m (Ol l)} {X : GL (Fin m) (Ol l)} (hcm : CM (kp L) L)
    (hR : IsRep (Gal L) R) (hc : GreenbergWilesCohomology.Conj c) (hX : FramedDeformation.IsSymmetricPerfectPairing L c R X) :
    Hyp (Gal (kp L)) (Gal L) c (rho R) (bq l m) (pairingMatrix₂ X) (yq X) where
  le := IntermediateField.fixingSubgroup_antitone hcm.le
  cH := PolarisedDeformation.hu.conj_mem hc
  cK := hcm.cx c hc
  cc := PolarisedDeformation.hf.conj_sq hc
  two := hcm.two
  hom := fun a ha b hb => by simp [rho, hR.1 a ha b hb, Matrix.map_mul]
  one := by
    have h1 := hR.1 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    rw [mul_one] at h1
    have h2 : R 1 = 1 := by
      have := congrArg (fun u => (R 1)⁻¹ * u) h1
      simpa using this.symm
    simp [rho, h2, Matrix.map_one _ (map_zero (fo l)) (map_one (fo l))]
  isHom_b := fun a _ b _ => auxiliaryMap_mul
  b1 := by rw [bq_eq_eps_inv_pow, inv_one, eps_one', one_pow]
  bc := fun g _ => by
    have cc := PolarisedDeformation.hf.conj_sq hc
    have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right cc
    have e : eps l c * eps l c = 1 := by rw [← LocalLiftingRing.B.eps_mul, cc, eps_one']
    rw [bq_eq_eps_inv_pow, bq_eq_eps_inv_pow, _root_.mul_inv_rev, _root_.mul_inv_rev, ci, LocalLiftingRing.B.eps_mul, LocalLiftingRing.B.eps_mul]
    congr 1; rw [mul_comm, mul_assoc, e, mul_one]
  xy := by simp [pairingMatrix₂, yq, ← Matrix.map_mul, Matrix.map_one _ (map_zero (fo l)) (map_one (fo l))]
  yx := by simp [pairingMatrix₂, yq, ← Matrix.map_mul, Matrix.map_one _ (map_zero (fo l)) (map_one (fo l))]
  sym := by rw [pairingMatrix₂, ← transpose_map, hX.1]
  pairingCondition := fun g hg => by
    have h := hX.2 g hg
    rw [bq_eq_eps_inv_pow, ← rho_gen, ← rho_gen] at *
    calc rho R (c * g * c) * pairingMatrix₂ X * (rho R g)ᵀ
        = (eps l g⁻¹ ^ (m - 1) * eps l g ^ (m - 1)) • (rho R (c * g * c) * pairingMatrix₂ X * (rho R g)ᵀ) := by
          rw [← mul_pow, eps_inv_mul, one_pow, one_smul]
      _ = eps l g⁻¹ ^ (m - 1) • pairingMatrix₂ X := by rw [← smul_smul]; congr 1

end FramedDeformation.GradedHomCyclotomicCharacter
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix FramedDeformation.GradedHomFromPairing FramedDeformation.GradedHomCyclotomicCharacter PolarisedDeformation

noncomputable section
namespace FramedDeformation.GradedHomSubringEntries
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

section gen
variable {A : Type} [CommRing A]

lemma gradedHom_congr {H K : Subgroup G} {c : G} {ρ₁ ρ₂ : G → Matrix (Fin m) (Fin m) A} {b₁ b₂ : G → A}
    {X Y : Matrix (Fin m) (Fin m) A} (hoff : ∀ g ∈ H, g ∉ K → g * c ∈ K)
    (hρ : ∀ g ∈ K, ρ₁ g = ρ₂ g) (hb : ∀ g ∈ K, b₁ g = b₂ g) {g : G} (hg : g ∈ H) :
    rr K c ρ₁ b₁ X Y g = rr K c ρ₂ b₂ X Y g := by
  by_cases gK : g ∈ K
  · rw [gradedHom_of_mem _ gK, gradedHom_of_mem _ gK, dg, dg, hρ g gK, hρ _ (K.inv_mem gK), hb g gK]
  · have h1 := hoff g hg gK
    rw [gradedHom_of_notMem _ gK, gradedHom_of_notMem _ gK, dg, dg, hρ _ h1, hρ _ (K.inv_mem h1), hb _ h1]

def EntriesInSubring₃ {ι κ : Type} (S : Subring A) (M : Matrix ι κ A) : Prop := ∀ i j, M i j ∈ S

lemma EntriesInSubring₃.mul {ι κ μ : Type} [Fintype κ] {S : Subring A} {M : Matrix ι κ A} {N : Matrix κ μ A}
    (hM : EntriesInSubring₃ S M) (hN : EntriesInSubring₃ S N) : EntriesInSubring₃ S (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact S.sum_mem fun k _ => S.mul_mem (hM i k) (hN k j)

lemma EntriesInSubring₃.blocks {ι : Type} {S : Subring A} {P Q U V : Matrix ι ι A} (h1 : EntriesInSubring₃ S P) (h2 : EntriesInSubring₃ S Q)
    (h3 : EntriesInSubring₃ S U) (h4 : EntriesInSubring₃ S V) : EntriesInSubring₃ S (fromBlocks P Q U V) := by
  rintro (i | i) (j | j) <;> simp [h1 i j, h2 i j, h3 i j, h4 i j]

lemma EntriesInSubring₃.zero {ι : Type} {S : Subring A} : EntriesInSubring₃ S (0 : Matrix ι ι A) := fun _ _ => S.zero_mem

lemma EntriesInSubring₃.tr {ι : Type} {S : Subring A} {M : Matrix ι ι A} (h : EntriesInSubring₃ S M) : EntriesInSubring₃ S Mᵀ := fun i j => h j i

lemma EntriesInSubring₃.smul {ι : Type} {S : Subring A} {M : Matrix ι ι A} {s : A} (hs : s ∈ S) (h : EntriesInSubring₃ S M) :
    EntriesInSubring₃ S (s • M) := fun i j => S.mul_mem hs (h i j)

lemma inS_rr {H K : Subgroup G} {c : G} {ρ : G → Matrix (Fin m) (Fin m) A} {b : G → A}
    {X Y : Matrix (Fin m) (Fin m) A} (S : Subring A) (hoff : ∀ g ∈ H, g ∉ K → g * c ∈ K)
    (hρ : ∀ g ∈ K, EntriesInSubring₃ S (ρ g)) (hb : ∀ g ∈ K, b g ∈ S) (hX : EntriesInSubring₃ S X) (hY : EntriesInSubring₃ S Y)
    {g : G} (hg : g ∈ H) : EntriesInSubring₃ S (rr K c ρ b X Y g) := by
  have hd : ∀ k ∈ K, EntriesInSubring₃ S (dg ρ b k) := fun k hk =>
    EntriesInSubring₃.blocks (hρ k hk) EntriesInSubring₃.zero EntriesInSubring₃.zero (EntriesInSubring₃.smul (hb k hk) (hρ _ (K.inv_mem hk)).tr)
  by_cases gK : g ∈ K
  · rw [gradedHom_of_mem _ gK]; exact hd g gK
  · rw [gradedHom_of_notMem _ gK]; exact (hd _ (hoff g hg gK)).mul (EntriesInSubring₃.blocks EntriesInSubring₃.zero hX hY EntriesInSubring₃.zero)

end gen

lemma res_zero' {x : Ol l} (h : IsLocalRing.residue (Ol l) x = 0) : ‖(x : Ql l)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff] at h
  rw [← PadicAlgCl.valuation_coe]; exact_mod_cast h

end FramedDeformation.GradedHomSubringEntries
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix FramedDeformation.GradedHomFromPairing FramedDeformation.GradedHomCyclotomicCharacter FramedDeformation.GradedHomSubringEntries PolarisedDeformation

noncomputable section
namespace FramedDeformation.GradedHomRationality
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

abbrev rT (L : Fld) (c : G) (R : Rep m (Ol l)) (X : GL (Fin m) (Ol l)) : G → FramedDeformation.BlockMatrix₃ m (Ql l) :=
  rr (Gal L) c (rho R) (bq l m) (pairingMatrix₂ X) (yq X)

lemma hoff {L : Fld} {c : G} (hcm : CM (kp L) L) (hc : GreenbergWilesCohomology.Conj c) :
    ∀ g ∈ Gal (kp L), g ∉ Gal L → g * c ∈ Gal L := fun g hg gK =>
  hcm.two g hg c (PolarisedDeformation.hu.conj_mem hc) gK (hcm.cx c hc)

lemma rT_eq_gradedHom_map (L : Fld) (c : G) (R : Rep m (Ol l)) (X : GL (Fin m) (Ol l)) (g : G) :
    rT L c R X g = (rr (Gal L) c (fun g => (R g).val) (bO l m) X.val (X⁻¹).val g).map (fo l) :=
  by rw [FramedDeformation.GradedHomBaseChange.gradedHom_map₂]; rfl

lemma red_val (R : Rep m (Ol l)) (g : G) :
    (red R g).val = (R g).val.map (IsLocalRing.residue (Ol l)) := rfl

lemma res_eq {L : Fld} {c : G} {R R' : Rep m (Ol l)} {X X' : GL (Fin m) (Ol l)} (hcm : CM (kp L) L)
    (hc : GreenbergWilesCohomology.Conj c) (hred : ∀ g ∈ Gal L, red R g = red R' g)
    (hXr : X.val.map (IsLocalRing.residue (Ol l)) = X'.val.map (IsLocalRing.residue (Ol l)))
    (hYr : (X⁻¹).val.map (IsLocalRing.residue (Ol l)) = (X'⁻¹).val.map (IsLocalRing.residue (Ol l)))
    {g : G} (hg : g ∈ Gal (kp L)) :
    (rr (Gal L) c (fun g => (R g).val) (bO l m) X.val (X⁻¹).val g).map (IsLocalRing.residue (Ol l)) =
      (rr (Gal L) c (fun g => (R' g).val) (bO l m) X'.val (X'⁻¹).val g).map (IsLocalRing.residue (Ol l)) := by
  rw [FramedDeformation.GradedHomBaseChange.gradedHom_map₂, FramedDeformation.GradedHomBaseChange.gradedHom_map₂, hXr, hYr]
  refine gradedHom_congr (hoff hcm hc) (fun g hg => ?_) (fun _ _ => rfl) hg
  rw [← red_val, ← red_val, hred g hg]

lemma fo_apply_eq_coe (x : Ol l) : fo l x = (x : Ql l) := rfl

lemma xr {X X' : GL (Fin m) (Ol l)} (hXX : ∀ i j, ‖((X.val i j - X'.val i j : Ol l) : Ql l)‖ < 1) :
    X.val.map (IsLocalRing.residue (Ol l)) = X'.val.map (IsLocalRing.residue (Ol l)) := by
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, ← sub_eq_zero, ← map_sub]
  exact res_zero (hXX i j)

lemma yr {X X' : GL (Fin m) (Ol l)}
    (hXr : X.val.map (IsLocalRing.residue (Ol l)) = X'.val.map (IsLocalRing.residue (Ol l))) :
    (X⁻¹).val.map (IsLocalRing.residue (Ol l)) = (X'⁻¹).val.map (IsLocalRing.residue (Ol l)) := by
  have hGL : Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) X =
      Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) X' := Units.ext hXr
  have := congrArg (fun u => (u⁻¹ : GL (Fin m) (kl l)).val) hGL
  simp only [← map_inv] at this
  exact this

theorem cong {L : Fld} {c : G} {R R' : Rep m (Ol l)} {X X' : GL (Fin m) (Ol l)} (hcm : CM (kp L) L)
    (hc : GreenbergWilesCohomology.Conj c) (hred : ∀ g ∈ Gal L, red R g = red R' g)
    (hXX : ∀ i j, ‖((X.val i j - X'.val i j : Ol l) : Ql l)‖ < 1) :
    ∀ g ∈ Gal (kp L), ∀ i j, ‖rT L c R X g i j - rT L c R' X' g i j‖ < 1 := by
  intro g hg i j
  have e1 := congrFun (congrFun (res_eq (m := m) hcm hc hred (xr hXX) (yr (xr hXX)) hg) i) j
  rw [Matrix.map_apply, Matrix.map_apply] at e1
  have e2 : IsLocalRing.residue (Ol l) ((rr (Gal L) c (fun g => (R g).val) (bO l m) X.val (X⁻¹).val g) i j -
      (rr (Gal L) c (fun g => (R' g).val) (bO l m) X'.val (X'⁻¹).val g) i j) = 0 := by
    rw [map_sub, e1, sub_self]
  have e3 := res_zero' e2
  rw [rT_eq_gradedHom_map, rT_eq_gradedHom_map, Matrix.map_apply, Matrix.map_apply, ← map_sub, fo_apply_eq_coe]
  exact e3

theorem unr {L : Fld} {c : G} {R : Rep m (Ol l)} {X : GL (Fin m) (Ol l)} {P : Ideal Zb}
    (hcm : CM (kp L) L) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hu : Unram L P R) :
    ∀ g ∈ Ine P ⊓ Gal (kp L), rT L c R X g = 1 := by
  intro g hg
  have gK : g ∈ Gal L := hcm.unr P hP hg
  have gi : g⁻¹ ∈ Ine P ⊓ Gal L := ⟨(Ine P).inv_mem hg.1, (Gal L).inv_mem gK⟩
  rw [rT, gradedHom_of_mem _ gK]
  simp [dg, rho, hu g ⟨hg.1, gK⟩, hu _ gi, bq_eq_eps_inv_pow, LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP hl ((Ine P).inv_mem hg.1),
    fromBlocks_one, Matrix.map_one _ (map_zero (fo l)) (map_one (fo l))]

lemma eps_mem_integerRing (E : LocalLiftingRing.Cf l) (g : G) : eps l g ∈ LocalLiftingRing.OE E :=
  LocalLiftingRing.mem_coefficientRing_iff.2 ⟨by rw [eps]; exact E.algebraMap_mem _, eps_norm g⟩

theorem rat {L : Fld} {c : G} {R : Rep m (Ol l)} {X : GL (Fin m) (Ol l)} (hcm : CM (kp L) L)
    (hc : GreenbergWilesCohomology.Conj c) (E : LocalLiftingRing.Cf l) (hR : ∀ g ∈ Gal L, ∀ i j, (gen R g).val i j ∈ E)
    (hX : ∀ i j, ((X.val i j : Ol l) : Ql l) ∈ E ∧ (((X⁻¹).val i j : Ol l) : Ql l) ∈ E) :
    ∀ g ∈ Gal (kp L), aa (Gal L) c (bq l m) g ∈ LocalLiftingRing.OE E ∧ ∀ i j, rT L c R X g i j ∈ LocalLiftingRing.OE E := by
  have hb : ∀ g, bq l m g ∈ LocalLiftingRing.OE E := fun g => by
    rw [bq_eq_eps_inv_pow]; exact (LocalLiftingRing.OE E).pow_mem (eps_mem_integerRing E _) _
  intro g hg
  refine ⟨?_, inS_rr (LocalLiftingRing.OE E) (hoff hcm hc) (fun g hg i j => ?_) (fun g _ => hb g)
    (fun i j => ?_) (fun i j => ?_) hg⟩
  · by_cases gK : g ∈ Gal L
    · rw [aa_of_mem _ gK]; exact hb g
    · rw [aa_of_not_mem _ gK]; exact hb _
  · exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hR g hg i j, mem_padicClosureIntegers_iff_norm_le_one₂.1 ((R g).val i j).2⟩
  · exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨(hX i j).1, mem_padicClosureIntegers_iff_norm_le_one₂.1 (X.val i j).2⟩
  · exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨(hX i j).2, mem_padicClosureIntegers_iff_norm_le_one₂.1 ((X⁻¹).val i j).2⟩

end FramedDeformation.GradedHomRationality
end
end
section

open scoped Matrix Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix FramedDeformation.GradedHomFromPairing FramedDeformation.GradedHomCyclotomicCharacter FramedDeformation.GradedHomRationality PolarisedDeformation Filter

noncomputable section
namespace FramedDeformation.GradedHomContinuity
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

lemma entry_bound {b x d : Ql l} {δ : ℝ} (hb : ‖b‖ ≤ 1) (hb1 : ‖b - 1‖ ≤ δ) (hx : ‖x - d‖ ≤ δ)
    (hd : ‖d‖ ≤ 1) : ‖b * x - d‖ ≤ 2 * δ := by
  have e : b * x - d = b * (x - d) + (b - 1) * d := by ring
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hb1
  rw [e]
  calc ‖b * (x - d) + (b - 1) * d‖ ≤ ‖b * (x - d)‖ + ‖(b - 1) * d‖ := norm_add_le _ _
    _ = ‖b‖ * ‖x - d‖ + ‖b - 1‖ * ‖d‖ := by rw [norm_mul, norm_mul]
    _ ≤ 1 * δ + δ * 1 := add_le_add (mul_le_mul hb hx (norm_nonneg _) zero_le_one)
        (mul_le_mul hb1 hd (norm_nonneg _) hδ)
    _ = 2 * δ := by ring

lemma one_norm (i j : Fin m) : ‖(1 : Matrix (Fin m) (Fin m) (Ql l)) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

lemma rep_one {L : Fld} {R : Rep m (Ol l)} (hR : IsRep (Gal L) R) : R 1 = 1 := by
  have h1 := hR.1 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
  rw [mul_one] at h1
  have := congrArg (fun u => (R 1)⁻¹ * u) h1
  simpa using this.symm

lemma gen_one {L : Fld} {R : Rep m (Ol l)} (hR : IsRep (Gal L) R) : (gen R 1).val = 1 := by
  simp [gen, rep_one hR]

lemma norm_bq_le_one (g : G) : ‖bq l m g‖ ≤ 1 := by
  rw [bq_eq_eps_inv_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (eps_norm _)

lemma continuous_bq : Continuous (bq l m) := by
  have : bq l m = fun g => eps l g⁻¹ ^ (m - 1) := funext fun g => bq_eq_eps_inv_pow g
  rw [this]; exact (LocalLiftingRing.B.eps_cont.comp continuous_inv).pow _

theorem near {L : Fld} {R : Rep m (Ol l)} (hR : IsRep (Gal L) R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal L, g ∈ Gal N →
      (∀ i j, ‖(gen R g).val i j - (1 : Matrix (Fin m) (Fin m) (Ql l)) i j‖ < δ) ∧
      (∀ i j, ‖(gen R g⁻¹).val i j - (1 : Matrix (Fin m) (Fin m) (Ql l)) i j‖ < δ) ∧
      ‖bq l m g - 1‖ < δ := by
  have hc : ContinuousOn (fun g => (gen R g).val) (Gal L) := hR.2
  have hc' : ContinuousOn (fun g => (gen R g⁻¹).val) (Gal L) :=
    hc.comp continuous_inv.continuousOn fun g hg => (Gal L).inv_mem hg
  have e1 : ∀ i j, ∀ᶠ g in 𝓝[(Gal L : Set G)] 1,
      ‖(gen R g).val i j - (1 : Matrix (Fin m) (Fin m) (Ql l)) i j‖ < δ := fun i j => by
    have t : Tendsto (fun g => (gen R g).val i j) (𝓝[(Gal L : Set G)] 1)
        (𝓝 ((1 : Matrix (Fin m) (Fin m) (Ql l)) i j)) := by
      have := (continuous_id.matrix_elem i j).continuousAt.tendsto.comp (hc 1 (Subgroup.one_mem _))
      simpa [Function.comp_def, gen_one hR] using this
    exact (t.eventually (Metric.ball_mem_nhds _ hδ)).mono fun g hg => by simpa [dist_eq_norm] using hg
  have e2 : ∀ i j, ∀ᶠ g in 𝓝[(Gal L : Set G)] 1,
      ‖(gen R g⁻¹).val i j - (1 : Matrix (Fin m) (Fin m) (Ql l)) i j‖ < δ := fun i j => by
    have t : Tendsto (fun g => (gen R g⁻¹).val i j) (𝓝[(Gal L : Set G)] 1)
        (𝓝 ((1 : Matrix (Fin m) (Fin m) (Ql l)) i j)) := by
      have := (continuous_id.matrix_elem i j).continuousAt.tendsto.comp (hc' 1 (Subgroup.one_mem _))
      simpa [Function.comp_def, gen_one hR] using this
    exact (t.eventually (Metric.ball_mem_nhds _ hδ)).mono fun g hg => by simpa [dist_eq_norm] using hg
  have e3 : ∀ᶠ g in 𝓝[(Gal L : Set G)] 1, ‖bq l m g - 1‖ < δ := by
    have t := (continuous_bq (l := l) (m := m)).continuousAt (x := 1)
    have b1 : bq l m 1 = 1 := by rw [bq_eq_eps_inv_pow, inv_one, eps_one', one_pow]
    rw [ContinuousAt, b1] at t
    exact nhdsWithin_le_nhds ((t.eventually (Metric.ball_mem_nhds _ hδ)).mono fun g hg => by
      simpa [dist_eq_norm] using hg)
  have hall := ((eventually_all.2 fun i => eventually_all.2 (e1 i)).and
    ((eventually_all.2 fun i => eventually_all.2 (e2 i)).and e3))
  rw [eventually_nhdsWithin_iff] at hall
  obtain ⟨K, fd, hK⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 hall
  exact ⟨K, fd, fun g hgL hgK => hK hgK hgL⟩

lemma blockDiagonal_sub_one (ρ : G → Matrix (Fin m) (Fin m) (Ql l)) (b : G → Ql l) (g : G) :
    dg ρ b g - 1 = fromBlocks (ρ g - 1) 0 0 (b g • (ρ g⁻¹)ᵀ - 1) := by
  ext (i | i) (j | j) <;> simp [dg, Matrix.one_apply]

theorem cont {L : Fld} {c : G} {R : Rep m (Ol l)} {X : GL (Fin m) (Ol l)} (hR : IsRep (Gal L) R)
    {ε : ℝ} (hε : 0 < ε) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal L, g ∈ Gal N →
      ∀ i j, ‖(rT L c R X g - 1) i j‖ ≤ ε := by
  obtain ⟨N, fd, hN⟩ := near hR (δ := ε / 2) (by positivity)
  refine ⟨N, fd, fun g hgL hgN i j => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN g hgL hgN
  show ‖(rr (Gal L) c (rho R) (bq l m) (pairingMatrix₂ X) (yq X) g - 1) i j‖ ≤ ε
  rw [gradedHom_of_mem _ hgL, blockDiagonal_sub_one]
  rcases i with i | i <;> rcases j with j | j
  · simp only [fromBlocks_apply₁₁, Matrix.sub_apply, rho_gen]; linarith [h1 i j]
  · simp [fromBlocks_apply₁₂]; positivity
  · simp [fromBlocks_apply₂₁]; positivity
  · simp only [fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, rho_gen,
      smul_eq_mul]
    have e : (1 : Matrix (Fin m) (Fin m) (Ql l)) i j = (1 : Matrix (Fin m) (Fin m) (Ql l)) j i := by
      rw [← Matrix.transpose_apply (1 : Matrix (Fin m) (Fin m) (Ql l)), Matrix.transpose_one]
    rw [e]
    have := entry_bound (norm_bq_le_one g) (h3.le) (h2 j i).le (one_norm j i)
    linarith

end FramedDeformation.GradedHomContinuity
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation
namespace IntegralGeneralLinearLift
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem mem_integers_iff_norm_le_one₁₃ {x : Ql l} : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl

theorem blk_mul_right {A : Type} [CommRing A] (X α : BlockMatrix₃ m A) (h : α.toBlocks₂₁ = 0) :
    (X * α).toBlocks₁₁ = X.toBlocks₁₁ * α.toBlocks₁₁ := by
  ext i j
  have h0 : ∀ k, α (Sum.inr k) (Sum.inl j) = 0 := fun k => by
    simpa [Matrix.toBlocks₂₁] using congrFun (congrFun h k) j
  simp [Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, h0]

theorem blk_mul_left {A : Type} [CommRing A] (α X : BlockMatrix₃ m A) (h : α.toBlocks₁₂ = 0) :
    (α * X).toBlocks₁₁ = α.toBlocks₁₁ * X.toBlocks₁₁ := by
  ext i j
  have h0 : ∀ k, α (Sum.inl i) (Sum.inr k) = 0 := fun k => by
    simpa [Matrix.toBlocks₁₂] using congrFun (congrFun h i) k
  simp [Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, h0]

theorem unit_blk {A : Type} [CommRing A] (α : BlockMatrix₃ m A) (h21 : α.toBlocks₂₁ = 0)
    (hu : IsUnit α) : IsUnit α.toBlocks₁₁ := by
  rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
  have e : α = Matrix.fromBlocks α.toBlocks₁₁ α.toBlocks₁₂ 0 α.toBlocks₂₂ := by
    rw [← h21, Matrix.fromBlocks_toBlocks]
  rw [e, Matrix.det_fromBlocks_zero₂₁] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem ex_gl (M : Matrix (Fin m) (Fin m) (Ql l)) (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (ρ : GL (Fin m) (Ol l)) (hd : M.det = algebraMap (Ol l) (Ql l) ρ.val.det) :
    ∃ u : GL (Fin m) (Ol l), (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) u).val = M := by
  let N : Matrix (Fin m) (Fin m) (Ol l) := Matrix.of fun i j => ⟨M i j, mem_integers_iff_norm_le_one₁₃.2 (hM i j)⟩
  have hN : (algebraMap (Ol l) (Ql l)).mapMatrix N = M := by ext i j; rfl
  have inj : Function.Injective (algebraMap (Ol l) (Ql l)) := Subtype.val_injective
  have hdet : N.det = ρ.val.det := by
    apply inj
    rw [RingHom.map_det, hN, hd]
  have hu : IsUnit N := (Matrix.isUnit_iff_isUnit_det N).2
    (hdet ▸ (Matrix.isUnit_iff_isUnit_det _).1 ρ.isUnit)
  exact ⟨hu.unit, hN⟩

theorem up_inv (pol : Prop) (C : LocalRepCondition l m) (hC : C.Inv) : (C.up).Inv pol := by
  rintro k P σ σ' α ⟨h12, h21, -⟩ hu hcomm hbd ⟨ρ, hρ, hCρ⟩
  have hA := unit_blk α h21 hu
  let X : GL (Fin m) (Ql l) := hA.unit
  have rel : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (σ' g).toBlocks₁₁ * α.toBlocks₁₁ = α.toBlocks₁₁ * (gen ρ g).val := by
    intro g hg
    rw [← blk_mul_right _ _ h21, hcomm g hg, blk_mul_left _ _ h12, hρ g hg]
  have conj : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (σ' g).toBlocks₁₁ = X.val * (gen ρ g).val * X⁻¹.val := by
    intro g hg
    calc (σ' g).toBlocks₁₁ = (σ' g).toBlocks₁₁ * α.toBlocks₁₁ * X⁻¹.val := by
          rw [mul_assoc, hA.mul_val_inv, mul_one]
      _ = X.val * (gen ρ g).val * X⁻¹.val := by rw [rel g hg]; rfl
  have key : ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∃ u : GL (Fin m) (Ol l),
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) u).val = (σ' g).toBlocks₁₁ := by
    intro g hg
    refine ex_gl _ (fun i j => hbd g hg (Sum.inl i) (Sum.inl j)) (ρ g) ?_
    have hg' : (gen ρ g).val = (algebraMap (Ol l) (Ql l)).mapMatrix (ρ g).val := rfl
    rw [conj g hg, Matrix.det_mul, Matrix.det_mul, mul_comm (X.val.det), mul_assoc,
      ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, mul_one, hg', ← RingHom.map_det]
  choose! f hf using key
  refine ⟨f, fun g hg => hf g hg, hC k P ρ f ⟨X, fun h hh => ?_⟩ hCρ⟩
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  exact (hf h hh).trans (conj h hh)

end IntegralGeneralLinearLift
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.DefiniteSystemInputs

def CMBaseEqMaximalReal : Prop := ∀ F L : Fld, PolarisedDeformation.CM F L → F = PolarisedDeformation.kp L

def IrrSpan : Prop := ∀ (l m : ℕ) [Fact l.Prime] (L : Fld) (X : G → Matrix (Fin m) (Fin m) (Ql l))
  (R : Rep m (Ol l)), Submodule.span (Ql l) {Y | ∃ g ∈ Gal L, Y = X g} = ⊤ →
  (∀ g ∈ Gal L, X g = (gen R g).val) → Irr (Gal L) (gen R)

def ConjSelfDualWeightDominant : Prop := ∀ (a : ℕ) (K : Fld) [NumberField K] (π : Cusp K (Fin a)) (wt : (K →+* ℂ) → Fin a → ℤ),
  PolarisedDeformation.IsUnitaryConjSelfDual π → π.Wt wt → TameTaylorWilesSystems.IsDominantConjSelfDualWeight wt

def SphericalAtInertPlaces₂ : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (T : Finset (Ideal Zb))
  (wt : (K →+* ℂ) → Fin a → ℤ) (π : Cusp K (Fin a)), AutomorphyLifting.IsDefiniteUnitaryBaseField l a K → PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T →
  (∀ P ∈ T, AutomorphyLiftingStatement.loc (PolarisedDeformation.kp K) P ≤ Gal K) → PolarisedDeformation.IsUnitaryConjSelfDual π → π.Wt wt →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → PolarisedDeformation.Sph π P) → AutomorphyLifting.IsConjSelfDualSphericalInert wt π

def AuxiliaryLevelChoice : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (iw : Prop) (T : Finset (Ideal Zb))
  (π : Cusp K (Fin a)), AutomorphyLifting.IsDefiniteUnitaryBaseField l a K → PolarisedDeformation.CM (PolarisedDeformation.kp K) K → PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T →
  (∀ P ∈ T, AutomorphyLiftingStatement.loc (PolarisedDeformation.kp K) P ≤ Gal K) →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → (l : Zb) ∉ P) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → FramedDeformation.Lvl iw π P) →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → PolarisedDeformation.Sph π P) → (∃ P ∈ T, (l : Zb) ∉ P) →
  ∃ (Q : Finset (TameTaylorWilesSystems.Pl K)) (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)),
    (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → ∀ w ∈ Q, ¬ TameTaylorWilesSystems.Ov w P) ∧
    TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) ∧ (∀ w ∈ Q, IsOpen (J w : Set (TameTaylorWilesSystems.Gv w a))) ∧
    (∃ w₀ ∈ Q, (l : 𝓞 K) ∉ w₀.asIdeal ∧ ∃ m₀, 1 ≤ m₀ ∧ J w₀ ≤ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin a) m₀) ∧
    (∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal → J w = if iw then TameTaylorWilesSystems.IwahoriSubgroup₃ w a else TameTaylorWilesSystems.Kx w a) ∧
    (∀ (ι : Ql l ≃+* ℂ), ∀ w ∈ Q, TameTaylorWilesSystems.Iso (π.loc w).π (J w) (fun _ => ι 1) ≠ ⊥) ∧
    ∀ w, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w → (∀ w' ∈ Q, TameTaylorWilesSystems.Apart (PolarisedDeformation.kp K) w w') → (π.loc w).Sph

def SmallQ : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (E : Cf l)
  (Q : Finset (TameTaylorWilesSystems.Pl K)) (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)), (∀ w ∈ Q, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w) →
  (∀ w ∈ Q, IsOpen (J w : Set (TameTaylorWilesSystems.Gv w a))) → ∀ w₀ ∈ Q, (l : 𝓞 K) ∉ w₀.asIdeal → ∀ m₀, 1 ≤ m₀ →
  J w₀ ≤ SymplecticTransfer.PrincipalCongruenceSubgroupGL w₀ (Fin a) m₀ → TameTaylorWilesSystems.Small (OE E) 𝒢.Δ (𝒢.D.levelAtPlaces Q J)

def AutLvl : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (wt : (K →+* ℂ) → Fin a → ℤ) (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) (iw : Prop) (Q Q' : Finset (TameTaylorWilesSystems.Pl K))
  (J J' : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (TameTaylorWilesSystems.Gv w a)) (x : 𝒟.X), 1 < a → AutomorphyLifting.IsDefiniteUnitaryBaseField l a K → 𝒢.n = 1 → (∀ g, 𝒢.ρ g = 1) →
  TameTaylorWilesSystems.IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun _ _ => (1 : Ql l)) →
  (∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal → J w = if iw then TameTaylorWilesSystems.IwahoriSubgroup₃ w a else TameTaylorWilesSystems.Kx w a) →
  (∀ w ∈ Q', TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w ∧ (l : 𝓞 K) ∉ w.asIdeal ∧ ∀ w' ∈ Q, TameTaylorWilesSystems.Apart (PolarisedDeformation.kp K) w w') → 𝒟.gd x →
  𝒟.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J ⊓ ⨅ w ∈ Q', (J' w).comap (𝒢.D.p w)) (𝒢.τ 𝒟.ξ) ≠ ⊥ →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → FramedDeformation.Lvl iw (𝒟.π x) P

def SphericalHeckeConstituents : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (wt : (K →+* ℂ) → Fin a → ℤ) (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) (x : 𝒟.X) (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb),
  𝒟.gd x → TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w → TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P →
  𝒟.V x ⊓ TameTaylorWilesSystems.Iso (𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (TameTaylorWilesSystems.Kx w a) 1 ≠ ⊥ →
  ∀ ϖ φ, TameTaylorWilesSystems.Unif ϖ → IsFrob K P φ → ∀ k ≤ a,
    ∀ f ∈ 𝒟.V x ⊓ TameTaylorWilesSystems.Iso (𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (TameTaylorWilesSystems.Kx w a) 1,
      (Ideal.absNorm w.asIdeal : Ql l) ^ (k * (k - 1) / 2) •
        TameTaylorWilesSystems.hkR (𝒢.D.tr w _ _) (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a k)) f =
      ((-1 : Ql l) ^ k * (gen (𝒟.r x) φ⁻¹).val.charpoly.coeff (a - k)) • f

def UniEx : Prop := ∀ (K : Fld) [NumberField K] (w : TameTaylorWilesSystems.Pl K), ∃ ϖ : (TameTaylorWilesSystems.Fv w)ˣ, TameTaylorWilesSystems.Unif ϖ

end FramedDeformation.DefiniteSystemInputs
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.SymmetricPairingHomomorphism

theorem smallQ : FramedDeformation.DefiniteSystemInputs.SmallQ := by
  intro l a _ K _ 𝒢 E Q J hQ hO w₀ hw₀ hl₀ m₀ hm₀ hJ₀
  set V := 𝒢.D.levelAtPlaces Q J
  set U' := 𝒢.D.levelAtPlaces {w₀} fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) m₀
  have hsm : TameTaylorWilesSystems.Small (OE E) 𝒢.Δ U' :=
    TameTaylorWilesSystems.UnitaryFormTowers.small 𝒢 E {w₀} (fun w hw => by rw [Finset.mem_singleton.1 hw]; exact hQ w₀ hw₀) hm₀
      (Finset.mem_singleton_self w₀) hl₀
  have hVU : V ≤ U' := fun x hx => by
    rw [TameTaylorWilesSystems.UnitaryFormTowers.mem_levelAtPlaces] at hx ⊢
    refine ⟨hx.1, fun w hw => ?_⟩
    rw [Finset.mem_singleton.1 hw]
    exact hJ₀ (hx.2 w₀ hw₀)
  have hU'U : U' ≤ 𝒢.U := inf_le_left
  have hfU : Finite (𝒢.U ⧸ V.subgroupOf 𝒢.U) := TameTaylorWilesSystems.A2.lev_fin 𝒢 Q J hQ hO
  have h1 : V.relIndex 𝒢.U ≠ 0 := Subgroup.index_ne_zero_iff_finite.2 hfU
  have h2 := Subgroup.relIndex_mul_relIndex V U' 𝒢.U hVU hU'U
  have h3 : V.relIndex U' ≠ 0 := fun h => h1 (by rw [← h2, h, zero_mul])
  have hfin : Finite (U' ⧸ V.subgroupOf U') := Subgroup.index_ne_zero_iff_finite.1 h3
  exact TameTaylorWilesSystems.IntegralTwistedLevel.small_sub (RingHom.id (OE E)) hVU hfin hsm

end FramedDeformation.SymmetricPairingHomomorphism
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace FramedDeformation.AtBLoc

variable {K : Fld} [NumberField K]

def plQ (T : Finset (Ideal Zb)) (hT : ∀ P ∈ T, P.IsMaximal) : Finset (TameTaylorWilesSystems.Pl K) :=
  T.attach.image fun P => (PolarisedDeformation.pt K P.1 (hT P.1 P.2)).v

theorem mem_plQ {T : Finset (Ideal Zb)} (hT : ∀ P ∈ T, P.IsMaximal) (w : TameTaylorWilesSystems.Pl K) :
    w ∈ plQ (K := K) T hT ↔ ∃ P ∈ T, TameTaylorWilesSystems.Ov w P := by
  constructor
  · intro h
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨P.1, P.2, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ _⟩
  · rintro ⟨P, hP, h⟩
    exact Finset.mem_image.2 ⟨⟨P, hP⟩, Finset.mem_attach _ _, (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq w (hT P hP)).1 h⟩

theorem same_of_plQ {T : Finset (Ideal Zb)} (hT : ∀ P ∈ T, P.IsMaximal) {w : TameTaylorWilesSystems.Pl K}
    (hw : w ∈ plQ (K := K) T hT) {P' : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P') : ∃ P ∈ T, Same K P P' := by
  obtain ⟨P, hP, h0⟩ := (mem_plQ hT w).1 hw
  exact ⟨P, hP, TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver h0 h⟩

theorem isOpen_iwahori₆ (w : TameTaylorWilesSystems.Pl K) (a : ℕ) : IsOpen (TameTaylorWilesSystems.IwahoriSubgroup₃ w a : Set (TameTaylorWilesSystems.Gv w a)) := by
  refine Subgroup.isOpen_mono (H₁ := SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) 1) ?_ (SymplecticTransfer.principalCongruenceSubgroupGL_open 1)
  intro g hg
  refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j hij => ?_⟩
  · have h := SymplecticTransfer.mem_integralGLSubgroup.1 (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 1 hg)
    exact ⟨(TameTaylorWilesSystems.UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).1 (h.1 i j), (TameTaylorWilesSystems.UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).1 (h.2 i j)⟩
  · have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    have h := hg.1 i j
    rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero, pow_one] at h
    exact (TameTaylorWilesSystems.UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).1 (h.trans_lt (SymplecticTransfer.inv_residueCard_lt_one₂ w))

theorem isOpen_maximalCompact₂ (w : TameTaylorWilesSystems.Pl K) (a : ℕ) : IsOpen (TameTaylorWilesSystems.Kx w a : Set (TameTaylorWilesSystems.Gv w a)) := by
  rw [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact SymplecticTransfer.integralGLSubgroup_open

end FramedDeformation.AtBLoc
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace FramedDeformation.AtBLc
open FramedDeformation.AtBLoc

variable {K : Fld} [NumberField K] {a : ℕ}

theorem good (π : Cusp K (Fin a)) (w : TameTaylorWilesSystems.Pl K) : (π.loc w).Good := (LocalCoefficients.locF_holds K a π w).1.1

def mm (π : Cusp K (Fin a)) (w : TameTaylorWilesSystems.Pl K) : ℕ := max 1 (TameTaylorWilesSystems.UnitaryFormTowers.iso_deep (good π w)).choose

theorem one_le_local_invariant (π : Cusp K (Fin a)) (w : TameTaylorWilesSystems.Pl K) : 1 ≤ mm π w := le_max_left _ _

theorem isotypic_principalCongruence_ne_bot (π : Cusp K (Fin a)) (w : TameTaylorWilesSystems.Pl K) (ψ : TameTaylorWilesSystems.Gv w a → ℂ) (hψ : ∀ g, ψ g = 1) :
    TameTaylorWilesSystems.Iso (π.loc w).π (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) (mm π w)) ψ ≠ ⊥ :=
  (TameTaylorWilesSystems.UnitaryFormTowers.iso_deep (good π w)).choose_spec _ (le_max_right _ _) ψ hψ

def lvJ (l : ℕ) (iw : Prop) (π : Cusp K (Fin a)) (w : TameTaylorWilesSystems.Pl K) : Subgroup (TameTaylorWilesSystems.Gv w a) :=
  if (l : 𝓞 K) ∈ w.asIdeal then (if iw then TameTaylorWilesSystems.IwahoriSubgroup₃ w a else TameTaylorWilesSystems.Kx w a) else SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) (mm π w)

theorem localLevel_of_mem {l : ℕ} {iw : Prop} {π : Cusp K (Fin a)} {w : TameTaylorWilesSystems.Pl K} (h : (l : 𝓞 K) ∈ w.asIdeal) :
    lvJ l iw π w = if iw then TameTaylorWilesSystems.IwahoriSubgroup₃ w a else TameTaylorWilesSystems.Kx w a := if_pos h

theorem localLevel_of_notMem {l : ℕ} {iw : Prop} {π : Cusp K (Fin a)} {w : TameTaylorWilesSystems.Pl K} (h : (l : 𝓞 K) ∉ w.asIdeal) :
    lvJ l iw π w = SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) (mm π w) := if_neg h

theorem localLevel_le_maximalCompact (l : ℕ) (iw : Prop) (π : Cusp K (Fin a)) (w : TameTaylorWilesSystems.Pl K) : lvJ l iw π w ≤ TameTaylorWilesSystems.Kx w a := by
  unfold lvJ
  split_ifs
  · exact TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _
  · exact le_rfl
  · exact TameTaylorWilesSystems.UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx _

theorem exists_congruenceSubgroup_le_localLevel (l : ℕ) (iw : Prop) (π : Cusp K (Fin a)) (w : TameTaylorWilesSystems.Pl K) :
    ∃ m, TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w a m ≤ lvJ l iw π w := by
  unfold lvJ
  split_ifs
  · exact ⟨1, TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _⟩
  · exact ⟨1, TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_parahoric le_rfl _⟩
  · exact ⟨mm π w, TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_principalCongruenceGL _⟩

theorem isOpen_localLevel (l : ℕ) (iw : Prop) (π : Cusp K (Fin a)) (w : TameTaylorWilesSystems.Pl K) :
    IsOpen (lvJ l iw π w : Set (TameTaylorWilesSystems.Gv w a)) := by
  unfold lvJ
  split_ifs
  · exact isOpen_iwahori₆ w a
  · exact isOpen_maximalCompact₂ w a
  · exact SymplecticTransfer.principalCongruenceSubgroupGL_open _

end FramedDeformation.AtBLc
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace FramedDeformation.AtBLc2
open FramedDeformation.AtBLoc FramedDeformation.AtBLc

theorem locCh : FramedDeformation.DefiniteSystemInputs.AuxiliaryLevelChoice := by
  intro l a _ K _ iw T π _ _ hR hloc _ hlvl hsph hex
  have hT : ∀ P ∈ T, P.IsMaximal := hR.1
  set F := PolarisedDeformation.kp K
  set Q := plQ (K := K) T hT
  have gd : ∀ w ∈ Q, TameTaylorWilesSystems.Gd F ∅ w := by
    intro w hw P' h
    obtain ⟨P, hP, g, hg, rfl⟩ := same_of_plQ hT hw h
    exact ⟨fun _ h' => absurd h' (Finset.notMem_empty _), TameTaylorWilesSystems.UnitaryFormTowers.spl_conj (hloc P hP) hg⟩
  have ap : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → TameTaylorWilesSystems.Apart F w w' := by
    intro w hw w' hw' hne P P' h h' hs
    obtain ⟨P0, hP0, h0⟩ := (mem_plQ hT w).1 hw
    obtain ⟨P1, hP1, h1⟩ := (mem_plQ hT w').1 hw'
    have s0 : Same F P0 P := TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver h0 h)
    have s1 : Same F P' P1 := TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver h' h1)
    have e : P0 = P1 := hR.2 P0 hP0 P1 hP1 (TameTaylorWilesSystems.UnitaryFormTowers.same_trans (TameTaylorWilesSystems.UnitaryFormTowers.same_trans s0 hs) s1)
    subst e
    exact hne (((TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq w (hT P0 hP0)).1 h0).symm.trans ((TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq w' (hT P0 hP0)).1 h1))
  refine ⟨Q, lvJ l iw π, ?_, ⟨fun w hw => ⟨gd w hw, localLevel_le_maximalCompact l iw π w, rfl, fun _ _ _ _ => by simp, ?_⟩, ap⟩,
    fun w _ => isOpen_localLevel l iw π w, ?_, fun w _ hl => localLevel_of_mem hl, ?_, ?_⟩
  ·
    intro P _ hout w hw hov
    obtain ⟨P0, hP0, hs⟩ := same_of_plQ hT hw hov
    exact hout P0 hP0 (TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) hs)
  · obtain ⟨m, hm⟩ := exists_congruenceSubgroup_le_localLevel l iw π w
    exact ⟨m, hm, fun _ _ => rfl⟩
  · obtain ⟨P₀, hP₀, hl₀⟩ := hex
    obtain ⟨w₀, hov0⟩ : ∃ w₀ : TameTaylorWilesSystems.Pl K, TameTaylorWilesSystems.Ov w₀ P₀ := ⟨_, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ (hT P₀ hP₀)⟩
    have hl0 : (l : 𝓞 K) ∉ w₀.asIdeal := fun h => hl₀ ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver hov0 l).2 h)
    refine ⟨w₀, (mem_plQ hT _).2 ⟨P₀, hP₀, hov0⟩, hl0, mm π w₀, one_le_local_invariant π _, ?_⟩
    rw [localLevel_of_notMem hl0]
  · intro ι w hw
    have hψ : ∀ g : TameTaylorWilesSystems.Gv w a, (fun _ => ι 1) g = 1 := fun _ => map_one ι
    by_cases hl : (l : 𝓞 K) ∈ w.asIdeal
    · obtain ⟨P, hP, hov⟩ := (mem_plQ hT w).1 hw
      have hlP : (l : Zb) ∈ P := (TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver hov l).2 hl
      have hL := hlvl P (hT P hP) hlP
      rw [localLevel_of_mem hl]
      unfold FramedDeformation.Lvl at hL
      split_ifs at hL ⊢
      · obtain ⟨hP', y, hy, hfix⟩ := hL
        have e : (PolarisedDeformation.pt K P hP').v = w := (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq w hP').1 hov
        subst e
        exact TameTaylorWilesSystems.UnitaryFormTowers.iso_ne_bot hy (fun k hk => hfix k (TameTaylorWilesSystems.A2.iwahoriSubgroup_le_iwahoriSubgroup hk)) _ hψ
      · obtain ⟨hP', y, hy, hfix⟩ := hL
        have hkx : ∀ k, k ∈ TameTaylorWilesSystems.Kx w a → k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin a) := fun k hk => by rwa [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hk
        have e : (PolarisedDeformation.pt K P hP').v = w := (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq w hP').1 hov
        subst e
        exact TameTaylorWilesSystems.UnitaryFormTowers.iso_ne_bot hy (fun k hk => hfix k (hkx k hk)) _ hψ
    · rw [localLevel_of_notMem hl]
      exact isotypic_principalCongruence_ne_bot π w _ hψ
  · intro w _ hapart
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over K w
    have hov : TameTaylorWilesSystems.Ov w P := ⟨hP, e⟩
    have hout : PolarisedDeformation.GreenbergWilesCohomology.Out F T P := by
      intro P' hP' hs
      exact hapart _ ((mem_plQ hT _).2 ⟨P', hP', TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ (hT P' hP')⟩) P P' hov
        (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ (hT P' hP')) (TameTaylorWilesSystems.UnitaryFormTowers.same_symm hs)
    obtain ⟨hP', hs⟩ := hsph P hP hout
    have e' : (PolarisedDeformation.pt K P hP').v = w := (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq w hP').1 hov
    rw [← e']; exact hs

end FramedDeformation.AtBLc2
end
end
section

open scoped Classical NumberField Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace FramedDeformation.AutomorphicLevelSubgroups

variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem auIw_le_lrIw (w : TameTaylorWilesSystems.Pl K) : AutomorphicRepresentationsGL.Iw w a ≤ TameTaylorWilesSystems.IwahoriSubgroup₃ w a := by
  refine (Subgroup.closure_le _).2 fun g hg => ?_
  have h := SymplecticTransfer.mem_integralGLSubgroup.1 hg.1
  exact ((TameTaylorWilesSystems.finIdx K w a (fun i => i.val) (fun i => i.val) 1).2.1 g).2
    ⟨fun i j => ⟨(TameTaylorWilesSystems.UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).1 (h.1 i j), (TameTaylorWilesSystems.UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).1 (h.2 i j)⟩,
      fun i j hij => (TameTaylorWilesSystems.UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).1 (hg.2 i j hij)⟩

theorem iwahori_le_integralGL₂ (w : TameTaylorWilesSystems.Pl K) : AutomorphicRepresentationsGL.Iw w a ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin a) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

theorem isCompact_iwahori₄ (w : TameTaylorWilesSystems.Pl K) : IsCompact (TameTaylorWilesSystems.IwahoriSubgroup₃ w a : Set (TameTaylorWilesSystems.Gv w a)) :=
  TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.isCompact_maximalCompact₅.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (FramedDeformation.AtBLoc.isOpen_iwahori₆ w a))
    (TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _)

theorem sph_of {π : Cusp K (Fin a)} {w : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} (hov : TameTaylorWilesSystems.Ov w P)
    (h : ∃ z : (π.loc w).Y, z ≠ 0 ∧ ∀ k ∈ TameTaylorWilesSystems.Kx w a, (π.loc w).π k z = z) : PolarisedDeformation.Sph π P := by
  obtain ⟨z, hz0, hz⟩ := h
  have hz' : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin a), (π.loc w).π k z = z := fun k hk => hz k (by rw [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact hk)
  have hP := hov.1
  have e : (PolarisedDeformation.pt K P hP).v = w := (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq w hP).1 hov
  refine ⟨hP, ?_⟩
  clear hov hz
  subst e
  exact ⟨z, hz0, hz'⟩

theorem iwahoriSpherical_of_fixed_vector {π : Cusp K (Fin a)} {w : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} (hov : TameTaylorWilesSystems.Ov w P)
    (h : ∃ z : (π.loc w).Y, z ≠ 0 ∧ ∀ k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w a, (π.loc w).π k z = z) : PolarisedDeformation.HasIwahoriFixedVector π P := by
  obtain ⟨z, hz0, hz⟩ := h
  have hz' : ∀ k ∈ AutomorphicRepresentationsGL.Iw w a, (π.loc w).π k z = z := fun k hk => hz k (auIw_le_lrIw w hk)
  have hP := hov.1
  have e : (PolarisedDeformation.pt K P hP).v = w := (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq w hP).1 hov
  refine ⟨hP, ?_⟩
  clear hov hz
  subst e
  exact ⟨z, hz0, hz'⟩

theorem iwa_of_spherical {π : Cusp K (Fin a)} {P : Ideal Zb} (h : PolarisedDeformation.Sph π P) : PolarisedDeformation.HasIwahoriFixedVector π P := by
  obtain ⟨hP, z, hz0, hz⟩ := h
  exact ⟨hP, z, hz0, fun k hk => hz k (iwahori_le_integralGL₂ _ hk)⟩

variable {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ}

theorem act_fix (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) (hρ : ∀ g, 𝒢.ρ g = 1) {L : Subgroup 𝒢.Γ}
    {f : 𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒢.Δ L (𝒢.τ 𝒟.ξ)) (w : TameTaylorWilesSystems.Pl K) (h : TameTaylorWilesSystems.Gv w a)
    (hm : 𝒢.D.i w h ∈ L) : 𝒢.D.act 𝒟.ξ w h f = f := by
  funext x
  have : 𝒢.τ 𝒟.ξ (𝒢.D.i w h) *ᵥ f (x * 𝒢.D.i w h) = f x := hf.2 _ hm x
  rw [TameTaylorWilesSystems.DefiniteUnitaryGroupDatum.τ, hρ] at this
  simpa [TameTaylorWilesSystems.Fac.act, TameTaylorWilesSystems.sh] using this

theorem fix_loc (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) (x : 𝒟.X) (hxg : 𝒟.gd x) {w : TameTaylorWilesSystems.Pl K}
    (hgd : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w) (H : Subgroup (TameTaylorWilesSystems.Gv w a)) (hH : IsCompact (H : Set (TameTaylorWilesSystems.Gv w a)))
    {f : 𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l} (hf : f ∈ 𝒟.V x) (h0 : f ≠ 0)
    (hfix : ∀ h ∈ H, 𝒢.D.act 𝒟.ξ w h f = f) :
    ∃ z : ((𝒟.π x).loc w).Y, z ≠ 0 ∧ ∀ k ∈ H, ((𝒟.π x).loc w).π k z = z := by
  obtain ⟨z, hz, z0⟩ := AutomorphyLifting.E.AutomorphicCongruenceAllRanks.exists_ne_zero_mem_local_isotypic_everyRank 𝒢 𝒟 x hxg hgd (FramedDeformation.AtBLc.good (𝒟.π x) w).1 H hH 1
    (by simp only [MonoidHom.one_apply, Set.ofPred_true]; exact isOpen_univ) hf h0
    (fun h => by rw [hfix _ h.2]; simp)
  exact ⟨z, z0, fun k hk => by simpa using hz ⟨k, hk⟩⟩

end FramedDeformation.AutomorphicLevelSubgroups
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.AtBSt

def LevelAtConjugatePlace : Prop := ∀ (a : ℕ) (K : Fld) [NumberField K] (iw : Prop) (π : Cusp K (Fin a)), PolarisedDeformation.CM (PolarisedDeformation.kp K) K →
  PolarisedDeformation.IsUnitaryConjSelfDual π → ∀ P P' : Ideal Zb, P.IsMaximal → P'.IsMaximal → Same (PolarisedDeformation.kp K) P P' → FramedDeformation.Lvl iw π P → FramedDeformation.Lvl iw π P'

def ConjugatePlacesExchanged : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K], PolarisedDeformation.CM (PolarisedDeformation.kp K) K →
  ∀ (P P' : Ideal Zb), Same (PolarisedDeformation.kp K) P P' → ¬ Same K P P' → ∀ w w' : TameTaylorWilesSystems.Pl K, TameTaylorWilesSystems.Ov w P → TameTaylorWilesSystems.Ov w' P' →
    ∀ x : 𝓞 K, x ∈ w'.asIdeal ↔ RingOfIntegers.mapRingHom (IsCMField.complexConj K).toRingEquiv.toRingHom x ∈ w.asIdeal

def FixedVectorsAtConjugatePlace : Prop := ∀ (a : ℕ) (K : Fld) [NumberField K] [IsCMField K] (π : Cusp K (Fin a)),
  π.cj (IsCMField.complexConj K).toRingEquiv = π.dual → ∀ w w' : TameTaylorWilesSystems.Pl K,
  (∀ x : 𝓞 K, x ∈ w'.asIdeal ↔ RingOfIntegers.mapRingHom (IsCMField.complexConj K).toRingEquiv.toRingHom x ∈ w.asIdeal) →
  (AutomorphicRepresentationsGL.Fixes (π.loc w) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) → AutomorphicRepresentationsGL.Fixes (π.loc w') (SymplecticTransfer.IntegralGLSubgroup w' (Fin a))) ∧
  (AutomorphicRepresentationsGL.Fixes (π.loc w) (AutomorphicRepresentationsGL.Iw w a) → AutomorphicRepresentationsGL.Fixes (π.loc w') (AutomorphicRepresentationsGL.Iw w' a))

end FramedDeformation.AtBSt
end
end
section

open scoped Classical NumberField Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace FramedDeformation.AutomorphicLevel

theorem autLvl (hCj : FramedDeformation.AtBSt.LevelAtConjugatePlace) : FramedDeformation.DefiniteSystemInputs.AutLvl := by
  intro l a _ K _ ι wt 𝒢 𝒟 iw Q Q' J J' x _ hB _ hρ hA hJl hQ' hxg hne P hP hlP
  set F := PolarisedDeformation.kp K
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hcsd : PolarisedDeformation.IsUnitaryConjSelfDual (𝒟.π x) := (𝒟.mem x hxg).conjSelfDual₂
  have gdl : ∀ (w : TameTaylorWilesSystems.Pl K) (P1 : Ideal Zb), TameTaylorWilesSystems.Ov w P1 → (l : Zb) ∈ P1 → TameTaylorWilesSystems.Gd F ∅ w := by
    intro w P1 hov hl P' h'
    obtain ⟨g, hg, rfl⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hov h'
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _), TameTaylorWilesSystems.UnitaryFormTowers.spl_conj (hB.ell P1 hov.1 hl).1 hg⟩
  have apl : ∀ (w : TameTaylorWilesSystems.Pl K), (l : 𝓞 K) ∈ w.asIdeal → ∀ w'' ∈ Q', TameTaylorWilesSystems.Apart F w w'' := by
    intro w hl w'' hw'' P1 P2 h1 h2 hs
    exact (hQ' w'' hw'').2.1 ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver h2 l).1 ((TameTaylorWilesSystems.UnitaryFormTowers.same_nat hs l).1 ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver h1 l).2 hl)))
  have mem : ∀ w : TameTaylorWilesSystems.Pl K, TameTaylorWilesSystems.Gd F ∅ w → (l : 𝓞 K) ∈ w.asIdeal → (∀ w' ∈ Q, w' ≠ w → TameTaylorWilesSystems.Apart F w w') →
      ∀ h ∈ TameTaylorWilesSystems.Kx w a, (w ∈ Q → h ∈ J w) →
        𝒢.D.i w h ∈ 𝒢.D.levelAtPlaces Q J ⊓ ⨅ w ∈ Q', (J' w).comap (𝒢.D.p w) := by
    intro w hgd hl hQ h hh hJ
    refine Subgroup.mem_inf.2 ⟨(TameTaylorWilesSystems.UnitaryFormTowers.mem_levelAtPlaces 𝒢.D Q J _).2 ⟨𝒢.D.iU w hgd h hh, fun w' hw' => ?_⟩, ?_⟩
    · by_cases e : w' = w
      · subst e; rw [𝒢.D.pi w' hgd]; exact hJ hw'
      · rw [𝒢.D.po w w' hgd (hA.1 w' hw').1 (hQ w' hw' e) h]; exact one_mem _
    · refine Subgroup.mem_iInf.2 fun w'' => Subgroup.mem_iInf.2 fun hw'' => ?_
      rw [Subgroup.mem_comap, 𝒢.D.po w w'' hgd (hQ' w'' hw'').1 (apl w hl w'' hw'') h]; exact one_mem _
  have key : ∀ (w : TameTaylorWilesSystems.Pl K) (P1 : Ideal Zb), TameTaylorWilesSystems.Ov w P1 → (l : Zb) ∈ P1 →
      (∀ w' ∈ Q, w' ≠ w → TameTaylorWilesSystems.Apart F w w') → FramedDeformation.Lvl iw (𝒟.π x) P1 := by
    intro w P1 hov hl1 hQ
    have hl : (l : 𝓞 K) ∈ w.asIdeal := (TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver hov l).1 hl1
    have hgd := gdl w P1 hov hl1
    by_cases hw : w ∈ Q
    · have hJw := hJl w hw hl
      unfold FramedDeformation.Lvl
      split_ifs with hiw
      · rw [if_pos hiw] at hJw
        exact FramedDeformation.AutomorphicLevelSubgroups.iwahoriSpherical_of_fixed_vector hov (FramedDeformation.AutomorphicLevelSubgroups.fix_loc 𝒢 𝒟 x hxg hgd _ (FramedDeformation.AutomorphicLevelSubgroups.isCompact_iwahori₄ w) hf.1 h0
          fun h hh => FramedDeformation.AutomorphicLevelSubgroups.act_fix 𝒢 𝒟 hρ hf.2 w h
            (mem w hgd hl hQ h (TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _ hh) fun _ => by rw [hJw]; exact hh))
      · rw [if_neg hiw] at hJw
        exact FramedDeformation.AutomorphicLevelSubgroups.sph_of hov (FramedDeformation.AutomorphicLevelSubgroups.fix_loc 𝒢 𝒟 x hxg hgd _ TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.isCompact_maximalCompact₅ hf.1 h0
          fun h hh => FramedDeformation.AutomorphicLevelSubgroups.act_fix 𝒢 𝒟 hρ hf.2 w h (mem w hgd hl hQ h hh fun _ => by rw [hJw]; exact hh))
    · have hs : PolarisedDeformation.Sph (𝒟.π x) P1 := FramedDeformation.AutomorphicLevelSubgroups.sph_of hov (FramedDeformation.AutomorphicLevelSubgroups.fix_loc 𝒢 𝒟 x hxg hgd _ TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.isCompact_maximalCompact₅
        hf.1 h0 fun h hh => FramedDeformation.AutomorphicLevelSubgroups.act_fix 𝒢 𝒟 hρ hf.2 w h (mem w hgd hl hQ h hh fun h' => absurd h' hw))
      unfold FramedDeformation.Lvl
      split_ifs
      · exact FramedDeformation.AutomorphicLevelSubgroups.iwa_of_spherical hs
      · exact hs
  obtain ⟨w, hov⟩ : ∃ w : TameTaylorWilesSystems.Pl K, TameTaylorWilesSystems.Ov w P := ⟨_, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hP⟩
  by_cases hQ : ∀ w' ∈ Q, w' ≠ w → TameTaylorWilesSystems.Apart F w w'
  · exact key w P hov hlP hQ
  obtain ⟨w', hw', -, hna⟩ : ∃ w' ∈ Q, w' ≠ w ∧ ¬ TameTaylorWilesSystems.Apart F w w' := by
    by_contra hc
    exact hQ fun w' hw' hne => by_contra fun hna => hc ⟨w', hw', hne, hna⟩
  obtain ⟨P1, P2, h1, h2, hs⟩ : ∃ P1 P2, TameTaylorWilesSystems.Ov w P1 ∧ TameTaylorWilesSystems.Ov w' P2 ∧ Same F P1 P2 := by
    by_contra hc
    exact hna fun P1 P2 h1 h2 hs => hc ⟨P1, P2, h1, h2, hs⟩
  have s1 : Same F P P1 := TameTaylorWilesSystems.UnitaryFormTowers.same_mono (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self K) (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hov h1)
  have hl2 : (l : Zb) ∈ P2 := (TameTaylorWilesSystems.UnitaryFormTowers.same_nat hs l).1 ((TameTaylorWilesSystems.UnitaryFormTowers.same_nat s1 l).1 hlP)
  have L2 := key w' P2 h2 hl2 fun w'' hw'' hne => hA.2 w' hw' w'' hw'' (Ne.symm hne)
  have L1 := hCj a K iw (𝒟.π x) hB.fd.1 hcsd P2 P1 h2.1 h1.1 (TameTaylorWilesSystems.UnitaryFormTowers.same_symm hs) L2
  exact hCj a K iw (𝒟.π x) hB.fd.1 hcsd P1 P h1.1 hP (TameTaylorWilesSystems.UnitaryFormTowers.same_symm s1) L1

end FramedDeformation.AutomorphicLevel
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace FramedDeformation.FixedVectorsConjugateLevel

variable {K : Fld} [NumberField K] {a : ℕ}

theorem iwahoriSpherical_iff_fixes {π : Cusp K (Fin a)} {w : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} (hov : TameTaylorWilesSystems.Ov w P) :
    PolarisedDeformation.HasIwahoriFixedVector π P ↔ AutomorphicRepresentationsGL.Fixes (π.loc w) (AutomorphicRepresentationsGL.Iw w a) := by
  have hP := hov.1
  have e : (PolarisedDeformation.pt K P hP).v = w := (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq w hP).1 hov
  clear hov
  subst e
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hP, h⟩⟩

theorem sph_iff {π : Cusp K (Fin a)} {w : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} (hov : TameTaylorWilesSystems.Ov w P) :
    PolarisedDeformation.Sph π P ↔ AutomorphicRepresentationsGL.Fixes (π.loc w) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) := by
  have hP := hov.1
  have e : (PolarisedDeformation.pt K P hP).v = w := (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_iff_place_eq w hP).1 hov
  clear hov
  subst e
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hP, h⟩⟩

theorem levelAtConjugatePlace_of (h1 : FramedDeformation.AtBSt.ConjugatePlacesExchanged) (h2 : FramedDeformation.AtBSt.FixedVectorsAtConjugatePlace) : FramedDeformation.AtBSt.LevelAtConjugatePlace := by
  intro a K _ iw π hcm hcsd P P' hP hP' hs hL
  obtain ⟨w, hov⟩ : ∃ w : TameTaylorWilesSystems.Pl K, TameTaylorWilesSystems.Ov w P := ⟨_, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hP⟩
  obtain ⟨w', hov'⟩ : ∃ w : TameTaylorWilesSystems.Pl K, TameTaylorWilesSystems.Ov w P' := ⟨_, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hP'⟩
  have tr : (AutomorphicRepresentationsGL.Fixes (π.loc w) (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) → AutomorphicRepresentationsGL.Fixes (π.loc w') (SymplecticTransfer.IntegralGLSubgroup w' (Fin a))) ∧
      (AutomorphicRepresentationsGL.Fixes (π.loc w) (AutomorphicRepresentationsGL.Iw w a) → AutomorphicRepresentationsGL.Fixes (π.loc w') (AutomorphicRepresentationsGL.Iw w' a)) := by
    by_cases hK : Same K P P'
    · have e : w = w' := by
        apply HeightOneSpectrum.ext
        rw [← hov.2, ← hov'.2]
        exact hK.under
      subst e
      exact ⟨id, id⟩
    · obtain ⟨_, hcmf, e⟩ := hcsd
      exact h2 a K π e w w' (h1 K hcm P P' hs hK w w' hov hov')
  unfold FramedDeformation.Lvl at hL ⊢
  split_ifs at hL ⊢
  · exact (iwahoriSpherical_iff_fixes hov').2 (tr.2 ((iwahoriSpherical_iff_fixes hov).1 hL))
  · exact (sph_iff hov').2 (tr.1 ((sph_iff hov).1 hL))

end FramedDeformation.FixedVectorsConjugateLevel
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
set_option linter.unusedSectionVars false

noncomputable section
namespace FramedDeformation.ConjugateIwahoriHyperspecial

variable {K : Fld} [NumberField K] {a : ℕ}

theorem iwC (w : TameTaylorWilesSystems.Pl K) (x : TameTaylorWilesSystems.Gv w a) : x ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w a ↔
    (∀ i j, Valued.v (x.val i j) ≤ 1 ∧ Valued.v (x⁻¹.val i j) ≤ 1) ∧
      ∀ i j : Fin a, j.val < i.val → Valued.v (x.val i j) < 1 :=
  (TameTaylorWilesSystems.finIdx K w a (fun i => i.val) (fun i => i.val) 1).2.1 x

theorem starGL_mem_integralGL {w : TameTaylorWilesSystems.Pl K} {k : TameTaylorWilesSystems.Gv w a} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin a)) :
    SymplecticTransfer.starGL k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin a) := by
  have h := SymplecticTransfer.mem_integralGLSubgroup.1 hk
  have hi := SymplecticTransfer.mem_integralGLSubgroup.1 (inv_mem hk)
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩
  · simpa [SymplecticTransfer.starGL_val] using hi.1 (Fin.rev j) (Fin.rev i)
  · rw [← SymplecticTransfer.starGL_inv]; simpa [SymplecticTransfer.starGL_val] using h.1 (Fin.rev j) (Fin.rev i)

theorem starGL_mem_iwahori {w : TameTaylorWilesSystems.Pl K} {k : TameTaylorWilesSystems.Gv w a} (hk : k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w a) : SymplecticTransfer.starGL k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w a := by
  have h1 := (iwC w k).1 hk
  have h2 := (iwC w k⁻¹).1 (inv_mem hk)
  refine (iwC w _).2 ⟨fun i j => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · simpa [SymplecticTransfer.starGL_val] using (h2.1 (Fin.rev j) (Fin.rev i)).1
  · rw [← SymplecticTransfer.starGL_inv]; simpa [SymplecticTransfer.starGL_val] using (h1.1 (Fin.rev j) (Fin.rev i)).1
  · have : (Fin.rev i).val < (Fin.rev j).val := by simp only [Fin.val_rev]; omega
    simpa [SymplecticTransfer.starGL_val] using h2.2 (Fin.rev j) (Fin.rev i) this

theorem v_map {w w' : TameTaylorWilesSystems.Pl K} (c : TameTaylorWilesSystems.Fv w' ≃+* TameTaylorWilesSystems.Fv w) (hc : Isometry c) (x : TameTaylorWilesSystems.Fv w') :
    ‖c x‖ = ‖x‖ := hc.norm_map_of_map_zero (map_zero c) x

theorem vle_map {w w' : TameTaylorWilesSystems.Pl K} (c : TameTaylorWilesSystems.Fv w' ≃+* TameTaylorWilesSystems.Fv w) (hc : Isometry c) (x : TameTaylorWilesSystems.Fv w') :
    Valued.v (c x) ≤ 1 ↔ Valued.v x ≤ 1 := by
  rw [← TameTaylorWilesSystems.UnitaryFormTowers.norm_le_one_iff_valued_le_one₃, ← TameTaylorWilesSystems.UnitaryFormTowers.norm_le_one_iff_valued_le_one₃, v_map c hc]

theorem vlt_map {w w' : TameTaylorWilesSystems.Pl K} (c : TameTaylorWilesSystems.Fv w' ≃+* TameTaylorWilesSystems.Fv w) (hc : Isometry c) (x : TameTaylorWilesSystems.Fv w') :
    Valued.v (c x) < 1 ↔ Valued.v x < 1 := by
  rw [← TameTaylorWilesSystems.UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂, ← TameTaylorWilesSystems.UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂, v_map c hc]

theorem map_mem_iwahori₂ {w w' : TameTaylorWilesSystems.Pl K} (c : TameTaylorWilesSystems.Fv w' ≃+* TameTaylorWilesSystems.Fv w) (hc : Isometry c) {g : TameTaylorWilesSystems.Gv w' a}
    (hg : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w' a) : Matrix.GeneralLinearGroup.map c.toRingHom g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w a := by
  have h1 := (iwC w' g).1 hg
  refine (iwC w _).2 ⟨fun i j => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · simpa [vle_map c hc] using (h1.1 i j).1
  · have e : ((Matrix.GeneralLinearGroup.map c.toRingHom g)⁻¹).val i j = c ((g⁻¹).val i j) := by
      rw [← map_inv]; rfl
    rw [e, vle_map c hc]; exact (h1.1 i j).2
  · simpa [vlt_map c hc] using h1.2 i j hij

theorem map_mem_integralGL {w w' : TameTaylorWilesSystems.Pl K} (c : TameTaylorWilesSystems.Fv w' ≃+* TameTaylorWilesSystems.Fv w) (hc : Isometry c) {g : TameTaylorWilesSystems.Gv w' a}
    (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup w' (Fin a)) : Matrix.GeneralLinearGroup.map c.toRingHom g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin a) := by
  have h := SymplecticTransfer.mem_integralGLSubgroup.1 hg
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩
  · simpa [v_map c hc] using h.1 i j
  · have e : ((Matrix.GeneralLinearGroup.map c.toRingHom g)⁻¹).val i j = c ((g⁻¹).val i j) := by
      rw [← map_inv]; rfl
    rw [e, v_map c hc]; exact h.2 i j

end FramedDeformation.ConjugateIwahoriHyperspecial
end
end
section

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace FramedDeformation.ConjugateFixedVectors
open FramedDeformation.ConjugateIwahoriHyperspecial

theorem fixCj : FramedDeformation.AtBSt.FixedVectorsAtConjugatePlace := by
  intro a K _ _ π e w w' hpl
  have hconj : AutomorphicRepresentationsGL.IsConj (IsCMField.complexConj K).toRingEquiv (π.cj (IsCMField.complexConj K).toRingEquiv) π := by
    have h := ((LocalCoefficients.conj K K (IsCMField.complexConj K).toRingEquiv a).2 π).exists
    unfold AutomorphicRepresentationsGL.Cusp.cj
    rw [dif_pos h]
    exact h.choose_spec
  obtain ⟨c, hc, -, hloc⟩ := LocalCoefficients.locConj K K (IsCMField.complexConj K).toRingEquiv a _ π w' w hconj hpl
  rw [e] at hloc
  have r1 := (LocalCoefficients.locF_holds K a π.dual w').2.2.1 _ hloc
  have hd := (LocalCoefficients.locF_holds K a π w').2.2.2.2.2.2.1 ⟨(π.loc w').Y, (π.loc w').π.comp SymplecticTransfer.starGLHom⟩
    ⟨LinearEquiv.refl ℂ _, fun g y => rfl⟩
  have r2 := (LocalCoefficients.locF_holds K a π.dual w').2.2.1 _ hd
  obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.Loc.RIso.trans r1 (AutomorphicRepresentationsGL.Loc.RIso.symm r2)
  have key : ∀ (H : Subgroup (TameTaylorWilesSystems.Gv w a)) (H' : Subgroup (TameTaylorWilesSystems.Gv w' a)),
      (∀ k ∈ H', Matrix.GeneralLinearGroup.map c.toRingHom (SymplecticTransfer.starGL k) ∈ H) →
        AutomorphicRepresentationsGL.Fixes (π.loc w) H → AutomorphicRepresentationsGL.Fixes (π.loc w') H' := by
    rintro H H' hH ⟨y, hy0, hy⟩
    refine ⟨Φ y, fun h => hy0 (Φ.injective (by rw [h, map_zero])), fun k hk => ?_⟩
    have h1 : Φ ((π.loc w).π (Matrix.GeneralLinearGroup.map c.toRingHom (SymplecticTransfer.starGL k)) y) =
        (π.loc w').π (SymplecticTransfer.starGL (SymplecticTransfer.starGL k)) (Φ y) := hΦ (SymplecticTransfer.starGL k) y
    rw [SymplecticTransfer.starGL_starGL, hy _ (hH k hk)] at h1
    exact h1.symm
  exact ⟨key _ _ fun k hk => map_mem_integralGL c hc (starGL_mem_integralGL hk),
    key _ _ fun k hk => TameTaylorWilesSystems.A2.iwahoriSubgroup_le_iwahoriSubgroup (map_mem_iwahori₂ c hc (starGL_mem_iwahori (FramedDeformation.AutomorphicLevelSubgroups.auIw_le_lrIw w' hk)))⟩

end FramedDeformation.ConjugateFixedVectors
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace FramedDeformation.MultiplierConjugation

theorem conj_eq {K : Fld} [NumberField K] [IsCMField K] {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) (y : K) :
    c (y : Qb) = ((IsCMField.complexConj K y : K) : Qb) := by
  obtain ⟨φ, hφ⟩ := hc
  let ψ : K →+* ℂ := φ.comp (algebraMap K Qb)
  have h := IsCMField.complexEmbedding_complexConj K ψ y
  apply φ.injective
  rw [hφ]
  exact h.symm

theorem out_eq {K : Fld} [NumberField K] [IsCMField K] (hCM : PolarisedDeformation.CM (PolarisedDeformation.kp K) K) {g : G}
    (hg : g ∈ Gal (PolarisedDeformation.kp K)) (hgK : g ∉ Gal K) (y : K) :
    g (y : Qb) = ((IsCMField.complexConj K y : K) : Qb) := by
  obtain ⟨c, hc⟩ := PolarisedDeformation.hu.conj_ex
  have hcK : c ∉ Gal K := hCM.cx c hc
  have hcp : c ∈ Gal (PolarisedDeformation.kp K) := PolarisedDeformation.hu.conj_mem hc
  have h1 : c⁻¹ * g ∈ Gal K := hCM.two _ (inv_mem hcp) _ hg
    (fun h => hcK (by simpa using inv_mem h)) hgK
  have h2 := mem_Gal.1 h1 (y : Qb) y.2
  rw [AlgEquiv.mul_apply] at h2
  have h3 : g (y : Qb) = c (y : Qb) := by
    have := congrArg c h2
    simpa using this
  rw [h3, conj_eq hc]

end FramedDeformation.MultiplierConjugation

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section

theorem FramedDeformation.AtBSt.conjugatePlacesExchanged_holds : FramedDeformation.AtBSt.ConjugatePlacesExchanged := by
  intro K _ _ hCM P P' hS hN w w' hw hw' x
  obtain ⟨g, hg, rfl⟩ := hS
  have hgK : g⁻¹ ∉ Gal K := fun h => hN ⟨g, by simpa using inv_mem h, rfl⟩
  have key := FramedDeformation.MultiplierConjugation.out_eq hCM (inv_mem hg) hgK (x : K)
  rw [← hw.2, ← hw'.2, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : g⁻¹ • algebraMap (𝓞 K) Zb x =
      algebraMap (𝓞 K) Zb (RingOfIntegers.mapRingHom (IsCMField.complexConj K).toRingEquiv.toRingHom x) := by
    apply Subtype.ext
    exact key
  rw [e]

end

end
section

theorem FramedDeformation.DefiniteSystemInputs.locCh_holds : FramedDeformation.DefiniteSystemInputs.AuxiliaryLevelChoice := FramedDeformation.AtBLc2.locCh

theorem FramedDeformation.AtBSt.fixCj_holds : FramedDeformation.AtBSt.FixedVectorsAtConjugatePlace := FramedDeformation.ConjugateFixedVectors.fixCj

theorem FramedDeformation.AtBSt.levelAtConjugatePlace_holds : FramedDeformation.AtBSt.LevelAtConjugatePlace :=
  FramedDeformation.FixedVectorsConjugateLevel.levelAtConjugatePlace_of FramedDeformation.AtBSt.conjugatePlacesExchanged_holds FramedDeformation.AtBSt.fixCj_holds

theorem FramedDeformation.DefiniteSystemInputs.autLvl_holds : FramedDeformation.DefiniteSystemInputs.AutLvl := FramedDeformation.AutomorphicLevel.autLvl FramedDeformation.AtBSt.levelAtConjugatePlace_holds

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.AtSSt

def SphericalHeckeConstituentsPosRank : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (wt : (K →+* ℂ) → Fin a → ℤ) (𝒢 : TameTaylorWilesSystems.DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) (x : 𝒟.X) (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb),
  PolarisedDeformation.Fd K → 0 < a → 𝒟.gd x → TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w → TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P →
  𝒟.V x ⊓ TameTaylorWilesSystems.Iso (𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (TameTaylorWilesSystems.Kx w a) 1 ≠ ⊥ →
  ∀ ϖ φ, TameTaylorWilesSystems.Unif ϖ → IsFrob K P φ → ∀ k ≤ a,
    ∀ f ∈ 𝒟.V x ⊓ TameTaylorWilesSystems.Iso (𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (TameTaylorWilesSystems.Kx w a) 1,
      (Ideal.absNorm w.asIdeal : Ql l) ^ (k * (k - 1) / 2) •
        TameTaylorWilesSystems.hkR (𝒢.D.tr w _ _) (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a k)) f =
      ((-1 : Ql l) ^ k * (gen (𝒟.r x) φ⁻¹).val.charpoly.coeff (a - k)) • f

end FramedDeformation.AtSSt
end
end
