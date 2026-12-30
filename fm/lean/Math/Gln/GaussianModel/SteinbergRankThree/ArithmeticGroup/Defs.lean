import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.ReducedNorm
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.AdelesAwayFromPrime

noncomputable section

namespace SteinbergRankThree

open NumberField IsDedekindDomain GaussianFoundations.Ideles Topology MeasureTheory
open scoped MatrixGroups

variable [Datum]

abbrev Scal := Away lam

abbrev Addr := Alg Scal

abbrev addr : D →+* Addr := Alg.of Scal

instance : MeasureSpace Addr := ⟨Measure.addHaar⟩
instance : (volume : Measure Addr).IsAddHaarMeasure := inferInstanceAs (Measure.addHaar (G := Addr)).IsAddHaarMeasure

def unitAddr : Dˣ →* Addrˣ := Units.map addr.toMonoidHom

def unitMat : Dˣ →* GL (Fin 3) ℚ_[ℓ] := Units.map matL.toMonoidHom

def central : Scalˣ →* Addrˣ := Units.map (algebraMap Scal Addr).toMonoidHom

def unitReducedNorm₂ : Addrˣ →* Scalˣ := Units.map reducedNorm₂

@[simp] theorem val_unitAddr (δ : Dˣ) : (unitAddr δ).1 = addr δ := rfl
@[simp] theorem val_unitMat (δ : Dˣ) : (unitMat δ).1 = matL δ := rfl
@[simp] theorem val_central (z : Scalˣ) : (central z).1 = algebraMap Scal Addr z := rfl
@[simp] theorem val_unitNrd (h : Addrˣ) : (unitReducedNorm₂ h).1 = reducedNorm₂ h.1 := rfl
@[fun_prop] theorem continuous_unitNrd : Continuous unitReducedNorm₂ := Units.continuous_map continuous_reducedNorm₂
@[fun_prop] theorem continuous_central : Continuous central := Units.continuous_map (continuous_algebraMap Scal Addr)

omit [Datum] in
def Away.idele {K : Type} [Field K] [NumberField K] {v : Place K} : (Away v)ˣ →* Idele K :=
  Units.map ⟨⟨fun x => adele x + adeleAt v 1, by simp [adele_one]⟩, fun x y => Adele.ext (by simp) fun w => by
    obtain rfl | h := eq_or_ne w v
    · simp
    · simp [ev_adeleAt_ne h]⟩

def modulus : Addrˣ →* ℝ := inorm.comp (Away.idele.comp unitReducedNorm₂)

theorem modulus_pos (h : Addrˣ) : 0 < modulus h := inorm_pos _

def G : Subgroup Addrˣ := unitReducedNorm₂.ker

def Γ : Subgroup Dˣ := (Units.map divisionReducedNorm).ker

def Gt : Subgroup Addrˣ := (unitReducedNorm₂.comp unitAddr).range.comap unitReducedNorm₂

theorem mem_G {h : Addrˣ} : h ∈ G ↔ reducedNorm₂ h.1 = 1 := Units.ext_iff
theorem mem_Γ {δ : Dˣ} : δ ∈ Γ ↔ divisionReducedNorm δ = 1 := Units.ext_iff
@[simp] theorem G.reducedNorm₂ (g : G) : reducedNorm₂ g.1.1 = 1 := mem_G.1 g.2
@[simp] theorem G.unitReducedNorm_eq_one₂ (g : G) : unitReducedNorm₂ g.1 = 1 := g.2
@[simp] theorem Γ.divisionReducedNorm_eq_one (γ : Γ) : divisionReducedNorm γ.1.1 = 1 := mem_Γ.1 γ.2
@[simp] theorem G.modulus (g : G) : modulus g.1 = 1 := by simp [SteinbergRankThree.modulus]

instance : G.Normal := MonoidHom.normal_ker _
instance : Γ.Normal := MonoidHom.normal_ker _
instance : Gt.Normal := Subgroup.normal_comap _
instance : Countable Dˣ := Units.val_injective.countable

theorem G_le_Gt : G ≤ Gt := fun _ h => ⟨1, by simpa using h.symm⟩
theorem unitAddr_mem_Gt (δ : Dˣ) : unitAddr δ ∈ Gt := ⟨δ, rfl⟩

@[simp] theorem unitAddr_mem_G {δ : Dˣ} : unitAddr δ ∈ G ↔ δ ∈ Γ := by
  rw [mem_G, mem_Γ, val_unitAddr, reducedNorm_of, map_eq_one_iff _ (algebraMap E Scal).injective]

theorem mem_Gt {h : Addrˣ} : h ∈ Gt ↔ ∃ (δ : Dˣ) (g : G), unitAddr δ * g = h := by
  refine ⟨fun ⟨δ, e⟩ => ⟨δ, ⟨(unitAddr δ)⁻¹ * h, ?_⟩, by simp⟩, fun ⟨δ, g, e⟩ => e ▸ mul_mem (unitAddr_mem_Gt δ) (G_le_Gt g.2)⟩
  show unitReducedNorm₂ _ = 1
  rw [map_mul, map_inv, inv_mul_eq_one]; exact e

def Γ.toG : Γ →* G := (unitAddr.comp Γ.subtype).codRestrict _ fun γ => unitAddr_mem_G.2 γ.2

def Γ.toSL : Γ →* SL(3, ℚ_[ℓ]) where
  toFun γ := ⟨matL γ.1.1, by simp⟩
  map_one' := Subtype.ext (map_one matL)
  map_mul' _ _ := Subtype.ext (map_mul matL ..)

def toGt : Dˣ →* Gt := unitAddr.codRestrict _ unitAddr_mem_Gt
def G.toGt : G →* Gt := Subgroup.inclusion G_le_Gt

@[simp] theorem Γ.val_toG (γ : Γ) : (Γ.toG γ).1 = unitAddr γ := rfl
@[simp] theorem Γ.val_toSL (γ : Γ) : (Γ.toSL γ).1 = matL γ.1.1 := rfl
@[simp] theorem val_toGt (δ : Dˣ) : (toGt δ).1 = unitAddr δ := rfl
@[simp] theorem G.val_toGt (g : G) : (G.toGt g).1 = g := rfl

def G.conj : Addrˣ →* MulAut G := MulAut.conjNormal

@[simp] theorem G.val_conj (h : Addrˣ) (g : G) : (G.conj h g).1 = h * g * h⁻¹ := rfl

@[fun_prop] theorem G.continuous_conj {X : Type*} [TopologicalSpace X] {h : X → Addrˣ} {g : X → G} (a : Continuous h) (b : Continuous g) :
    Continuous fun x => G.conj (h x) (g x) := continuous_induced_rng.2 ((a.mul b.subtype_val).mul a.inv)

theorem isClosed_G : IsClosed (G : Set Addrˣ) := isClosed_eq continuous_unitNrd continuous_const

instance : SecondCountableTopology Addrˣ :=
  have := (MulOpposite.opHomeomorph (M := Addr)).symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology

instance : IsTopologicalGroup G := inferInstance
instance : T2Space G := inferInstance
instance : LocallyCompactSpace G := isClosed_G.locallyCompactSpace
instance : SecondCountableTopology G := IsEmbedding.subtypeVal.secondCountableTopology
instance (priority := high) : MeasurableSpace G := borel _
instance (priority := high) : BorelSpace G := ⟨rfl⟩

instance : MeasureSpace G := ⟨Measure.haar⟩

instance : (volume : Measure G).IsHaarMeasure := inferInstanceAs (Measure.haar (G := G)).IsHaarMeasure

namespace Addr

def multiples (N : ℕ) : AddSubgroup Addr where
  carrier := {x | ∀ i, Away.adele (Alg.coords x i) ∈ GaussianFoundations.Ideles.multiples E N}
  zero_mem' i := by simp
  neg_mem' h i := by simpa using h i
  add_mem' h k i := by simpa using add_mem (h i) (k i)

def small (N : ℕ) (r : ℝ) : Set Addr := {x | ∀ i, Away.adele (Alg.coords x i) ∈ GaussianFoundations.Ideles.small E N r}

def realUnit : Scal := Away.proj lam (withArch 1 0)

def finite : AddSubgroup Addr := (DistribSMul.toAddMonoidHom Addr realUnit).ker

theorem mem_finite {x : Addr} : x ∈ finite ↔ realUnit • x = 0 := .rfl

def lattice (N : ℕ) : AddSubgroup Addr := finite ⊓ multiples N

theorem mul_mem_multiples {x y : Addr} {N M : ℕ} (h : x ∈ multiples N) (k : y ∈ multiples M) : x * y ∈ multiples (N * M) := by
  rw [← (Alg.basis Scal).sum_repr x, ← (Alg.basis Scal).sum_repr y, Finset.sum_mul_sum]
  refine sum_mem fun i _ => sum_mem fun j _ l v => ?_
  rw [smul_mul_smul_comm, Alg.basis_apply, Alg.basis_apply, ← map_mul, map_smul, Pi.smul_apply, Alg.coords_apply, Alg.repr_of]
  simp only [smul_eq_mul, map_mul, norm_mul, Nat.cast_mul]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans (mul_le_mul (h i v) (k j v) (norm_nonneg _) (norm_nonneg _))
  obtain rfl | n := eq_or_ne v lam
  · simp
  · rw [← Away.fin_apply n, Away.fin_algebraMap]; exact isIntegral_iff.1 (isIntegral_basisD i j l) v

theorem multiples_le {N M : ℕ} (h : N ∣ M) : multiples M ≤ multiples N := fun _ m i => GaussianFoundations.Ideles.multiples_le h (m i)

theorem mul_mem_lattice {x y : Addr} {N : ℕ} (h : x ∈ lattice N) (k : y ∈ lattice N) : x * y ∈ lattice N :=
  ⟨mem_finite.2 (by rw [← smul_mul_assoc, mem_finite.1 h.1, zero_mul]), multiples_le (Dvd.intro _ rfl) (mul_mem_multiples h.2 k.2)⟩

end Addr

def level (N : ℕ) : Subgroup Addrˣ where
  carrier := {h | h.1 - 1 ∈ Addr.lattice N ∧ h⁻¹.1 - 1 ∈ Addr.lattice N}
  one_mem' := by simp
  inv_mem' h := ⟨h.2, by simpa using h.1⟩
  mul_mem' {g h} a b := by
    have k {x y : Addr} (a : x - 1 ∈ Addr.lattice N) (b : y - 1 ∈ Addr.lattice N) : x * y - 1 ∈ Addr.lattice N := by
      convert add_mem (add_mem a b) (Addr.mul_mem_lattice a b) using 1; noncomm_ring
    exact ⟨k a.1 b.1, by simpa using k b.2 a.2⟩

def G.level (N : ℕ) : Subgroup G := (SteinbergRankThree.level N).subgroupOf G

end SteinbergRankThree
