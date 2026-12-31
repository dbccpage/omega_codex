import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.ReducedNorm
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdelesAwayFromPrimes

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Topology MeasureTheory
open scoped MatrixGroups

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] {S : Finset (Place F)}

variable (R) in
def Alg.unitOf : Bˣ →* (Alg B R)ˣ := Units.map (Alg.of R).toMonoidHom

def central : Rˣ →* (Alg B R)ˣ := Units.map (algebraMap R (Alg B R)).toMonoidHom

def unitReducedNorm : (Alg B R)ˣ →* Rˣ := Units.map reducedNorm₂

@[simp] theorem val_unitAddr (δ : Bˣ) : (Alg.unitOf R δ).1 = Alg.of R δ.1 := rfl
@[simp] theorem val_central (z : Rˣ) : (central z).1 = algebraMap R (Alg B R) z := rfl
@[simp] theorem val_unitNrd (h : (Alg B R)ˣ) : (unitReducedNorm h).1 = reducedNorm₂ h.1 := rfl

def modulus : (Alg B (Away S))ˣ →* ℝ := inorm.comp (Away.idele.comp unitReducedNorm)

theorem modulus_pos (h : (Alg B (Away S))ˣ) : 0 < modulus h := inorm_pos _

variable (B R) in
def NormOneGroup : Subgroup (Alg B R)ˣ := unitReducedNorm.ker

variable (B) in
def Gamma : Subgroup Bˣ := (Units.map baseReducedNorm).ker

variable (B R) in
def Tilde : Subgroup (Alg B R)ˣ := (unitReducedNorm.comp (Alg.unitOf (B := B) R)).range.comap unitReducedNorm

theorem mem_G {h : (Alg B R)ˣ} : h ∈ NormOneGroup B R ↔ reducedNorm₂ h.1 = 1 := Units.ext_iff
theorem mem_Γ {δ : Bˣ} : δ ∈ Gamma B ↔ baseReducedNorm δ.1 = 1 := Units.ext_iff
@[simp] theorem G.reducedNorm₂ (g : NormOneGroup B R) : reducedNorm₂ g.1.1 = 1 := mem_G.1 g.2
@[simp] theorem G.unitReducedNorm_eq_one (g : NormOneGroup B R) : unitReducedNorm g.1 = 1 := g.2
@[simp] theorem Γ.baseReducedNorm_eq_one (γ : Gamma B) : baseReducedNorm γ.1.1 = 1 := mem_Γ.1 γ.2
@[simp] theorem G.modulus (g : NormOneGroup B (Away S)) : modulus g.1 = 1 := by simp [SteinbergForms.modulus]

instance : (NormOneGroup B R).Normal := MonoidHom.normal_ker _
instance : (Gamma B).Normal := MonoidHom.normal_ker _
instance : (Tilde B R).Normal := Subgroup.normal_comap _
instance instCountableUnits_gaussianModel_1 : Countable Bˣ := have := Cyclic.countable B; Units.val_injective.countable

theorem G_le_Gt : NormOneGroup B R ≤ Tilde B R := fun _ h => ⟨1, by simpa using h.symm⟩
theorem unitAddr_mem_Gt (δ : Bˣ) : Alg.unitOf R δ ∈ Tilde B R := ⟨δ, rfl⟩

@[simp] theorem unitAddr_mem_G [Nontrivial R] {δ : Bˣ} : Alg.unitOf R δ ∈ NormOneGroup B R ↔ δ ∈ Gamma B := by
  rw [mem_G, mem_Γ, val_unitAddr, reducedNorm_of₂, map_eq_one_iff _ (algebraMap F R).injective]

theorem mem_Gt {h : (Alg B R)ˣ} : h ∈ Tilde B R ↔ ∃ (δ : Bˣ) (g : NormOneGroup B R), Alg.unitOf R δ * g = h := by
  refine ⟨fun ⟨δ, e⟩ => ⟨δ, ⟨(Alg.unitOf R δ)⁻¹ * h, ?_⟩, by simp⟩, fun ⟨δ, g, e⟩ => e ▸ mul_mem (unitAddr_mem_Gt δ) (G_le_Gt g.2)⟩
  show unitReducedNorm _ = 1
  rw [map_mul, map_inv, inv_mul_eq_one]; exact e

variable (R) in
def NormOneGroup.of : Gamma B →* NormOneGroup B R := ((Alg.unitOf R).comp (Gamma B).subtype).codRestrict _ fun γ => mem_G.2 (by simp)

variable (R) in
def Tilde.of : Bˣ →* Tilde B R := (Alg.unitOf R).codRestrict _ unitAddr_mem_Gt

def G.toGt : NormOneGroup B R →* Tilde B R := Subgroup.inclusion G_le_Gt

def NormOneGroup.map (φ : R →ₐ[F] R') : NormOneGroup B R →* NormOneGroup B R' :=
  ((Units.map (Alg.map φ).toMonoidHom).comp (NormOneGroup B R).subtype).codRestrict _ fun γ => mem_G.2 (by simp)

@[simp] theorem Γ.val_normOneGroup_of (γ : Gamma B) : (NormOneGroup.of R γ).1 = Alg.unitOf R γ.1 := rfl
@[simp] theorem val_toGt (δ : Bˣ) : (Tilde.of R δ).1 = Alg.unitOf R δ := rfl
@[simp] theorem G.val_toGt (g : NormOneGroup B R) : (G.toGt g).1 = g := rfl
@[simp] theorem NormOneGroup.val_map (φ : R →ₐ[F] R') (g : NormOneGroup B R) : (map φ g).1.1 = Alg.map φ g.1.1 := rfl
theorem NormOneGroup.ext {g g' : NormOneGroup B R} (h : g.1.1 = g'.1.1) : g = g' := Subtype.ext (Units.ext h)
@[simp] theorem NormOneGroup.map_of (φ : R →ₐ[F] R') (γ : Gamma B) : map φ (of R γ) = of R' γ := ext (by simp)

def G.conj : (Alg B R)ˣ →* MulAut (NormOneGroup B R) := MulAut.conjNormal

@[simp] theorem G.val_conj (h : (Alg B R)ˣ) (g : NormOneGroup B R) : (G.conj h g).1 = h * g * h⁻¹ := rfl

namespace SplitPrime

variable {p : ℕ} [Fact p.Prime] (P : SplitPrime B p)

def unitMat : Bˣ →* GL (Fin n) ℚ_[p] := Units.map P.mat.toMonoidHom

def toSL : Gamma B →* SL(n, ℚ_[p]) where
  toFun γ := ⟨P.mat γ.1.1, by simp⟩
  map_one' := Subtype.ext (map_one P.mat)
  map_mul' _ _ := Subtype.ext (map_mul P.mat ..)

@[simp] theorem val_unitMat (δ) : (P.unitMat δ).1 = P.mat δ := rfl
@[simp] theorem val_toSL (γ) : (P.toSL γ).1 = P.mat γ.1.1 := rfl

end SplitPrime

section

variable [TopologicalSpace R] [IsTopologicalRing R]

@[fun_prop] theorem continuous_unitNrd : Continuous (unitReducedNorm (B := B) (R := R)) := Units.continuous_map continuous_reducedNorm₃
@[fun_prop] theorem continuous_central : Continuous (central (B := B) (R := R)) := Units.continuous_map (continuous_algebraMap R (Alg B R))

@[fun_prop] theorem G.continuous_conj {X : Type*} [TopologicalSpace X] {h : X → (Alg B R)ˣ} {g : X → NormOneGroup B R} (a : Continuous h) (b : Continuous g) :
    Continuous fun x => G.conj (h x) (g x) := continuous_induced_rng.2 ((a.mul b.subtype_val).mul a.inv)

theorem NormOneGroup.continuous_map [TopologicalSpace R'] [IsTopologicalRing R'] {φ : R →ₐ[F] R'} (h : Continuous φ) : Continuous (map (B := B) φ) :=
  continuous_induced_rng.2 ((Units.continuous_map (f := (Alg.map φ).toMonoidHom) (Alg.continuous_map h)).comp continuous_subtype_val)

theorem isClosed_G [T2Space R] : IsClosed (NormOneGroup B R : Set (Alg B R)ˣ) := isClosed_eq continuous_unitNrd continuous_const

instance [SecondCountableTopology R] : SecondCountableTopology (Alg B R)ˣ :=
  have := (MulOpposite.opHomeomorph (M := Alg B R)).symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology

instance : IsTopologicalGroup (NormOneGroup B R) := inferInstance
instance [T2Space R] : T2Space (NormOneGroup B R) := inferInstance
instance [T2Space R] [LocallyCompactSpace R] : LocallyCompactSpace (NormOneGroup B R) := isClosed_G.locallyCompactSpace
instance [SecondCountableTopology R] : SecondCountableTopology (NormOneGroup B R) := IsEmbedding.subtypeVal.secondCountableTopology
instance (priority := high) : MeasurableSpace (NormOneGroup B R) := borel _
instance (priority := high) : BorelSpace (NormOneGroup B R) := ⟨rfl⟩

variable [T2Space R] [LocallyCompactSpace R]

instance : MeasureSpace (NormOneGroup B R) := ⟨Measure.haar⟩

instance : (volume : Measure (NormOneGroup B R)).IsHaarMeasure := inferInstanceAs (Measure.haar (G := NormOneGroup B R)).IsHaarMeasure

end

@[fun_prop] theorem continuous_modulus : Continuous (modulus (B := B) (S := S)) := continuous_inorm.comp (Away.continuous_idele.comp continuous_unitNrd)

variable (B S)

namespace Adelic

def multiples (N : ℕ) : AddSubgroup (Alg B (Away S)) where
  carrier := {x | ∀ i, Away.adele (Alg.coords x i) ∈ GaussianFoundations.Ideles.multiples F N}
  zero_mem' i := by simp
  neg_mem' h i := by simpa using h i
  add_mem' h k i := by simpa using add_mem (h i) (k i)

def small (N : ℕ) (r : ℝ) : Set (Alg B (Away S)) := {x | ∀ i, Away.adele (Alg.coords x i) ∈ GaussianFoundations.Ideles.small F N r}

def realUnit : Away S := Away.proj S (withArch 1 0)

def finite : AddSubgroup (Alg B (Away S)) := (DistribSMul.toAddMonoidHom (Alg B (Away S)) (realUnit S)).ker

def lattice (N : ℕ) : AddSubgroup (Alg B (Away S)) := finite B S ⊓ multiples B S N

end Adelic

variable {B S}

namespace Addr

open Adelic

variable {x y : Alg B (Away S)} {N N' : ℕ}

theorem mem_finite : x ∈ finite B S ↔ realUnit S • x = 0 := .rfl

theorem mul_mem_multiples (h : x ∈ Adelic.multiples B S N) (k : y ∈ Adelic.multiples B S N') : x * y ∈ Adelic.multiples B S (N * N') := by
  rw [← (Alg.basis B _).sum_repr x, ← (Alg.basis B _).sum_repr y, Finset.sum_mul_sum]
  refine sum_mem fun i _ => sum_mem fun j _ l v => ?_
  rw [smul_mul_smul_comm, Alg.basis_apply, Alg.basis_apply, ← map_mul, map_smul, Pi.smul_apply, Alg.coords_apply, Alg.repr_of]
  simp only [smul_eq_mul, map_mul, norm_mul, Nat.cast_mul]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans (mul_le_mul (h i v) (k j v) (norm_nonneg _) (norm_nonneg _))
  by_cases s : v ∈ S
  · simp [Away.ev_adele s]
  · rw [← Away.fin_apply s, Away.fin_algebraMap]; exact isIntegral_iff.1 (isIntegral_basisD B i j l) v

theorem multiples_le (h : N ∣ N') : Adelic.multiples B S N' ≤ Adelic.multiples B S N := fun _ m i => GaussianFoundations.Ideles.multiples_le h (m i)

theorem mul_mem_lattice (h : x ∈ lattice B S N) (k : y ∈ lattice B S N) : x * y ∈ lattice B S N :=
  ⟨mem_finite.2 (by rw [← smul_mul_assoc, mem_finite.1 h.1, zero_mul]), multiples_le (Dvd.intro _ rfl) (mul_mem_multiples h.2 k.2)⟩

end Addr

variable (B S)

def Adelic.level (N : ℕ) : Subgroup (Alg B (Away S))ˣ where
  carrier := {h | h.1 - 1 ∈ lattice B S N ∧ h⁻¹.1 - 1 ∈ lattice B S N}
  one_mem' := by simp
  inv_mem' h := ⟨h.2, by simpa using h.1⟩
  mul_mem' {g h} a b := by
    have k {x y} (a : x - 1 ∈ lattice B S N) (b : y - 1 ∈ lattice B S N) : x * y - 1 ∈ lattice B S N := by
      convert add_mem (add_mem a b) (Addr.mul_mem_lattice a b) using 1; noncomm_ring
    exact ⟨k a.1 b.1, by simpa using k b.2 a.2⟩

def NormOneGroup.level (N : ℕ) : Subgroup (NormOneGroup B (Away S)) := (Adelic.level B S N).subgroupOf _

end SteinbergForms
