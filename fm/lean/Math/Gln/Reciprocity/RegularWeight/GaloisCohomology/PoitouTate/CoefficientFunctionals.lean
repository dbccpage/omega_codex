import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.GroupRingModules
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.ArithmeticSide
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ReciprocityAtMinusOne
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.UnramifiedPlaces
section

open scoped Classical
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll FramedDeformation.GreenbergWiles₄.CharactersSeparatePoints

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.CoefficientFunctionals
variable {Γ : Type} [Group Γ] {L n : ℕ}

abbrev ee (Γ : Type) [Group Γ] {n : ℕ} (j : Fin n) : Fin n → IntegralGroupRing₂ Γ := Pi.single j 1

theorem zk (L : ℕ) (z : ZMod L) : L • z = 0 := by simp

def cf0 (Γ : Type) [Group Γ] (L : ℕ) {n : ℕ} (j : Fin n) : (Fin n → IntegralGroupRing₂ Γ) →+ ZMod L :=
  AddMonoidHom.mk' (fun x => (((x j).coeff 1 : ℤ) : ZMod L)) fun x y => by
    simp [MonoidAlgebra.coeff_add]

theorem exists_coeffFunctional_descend (Γ : Type) [Group Γ] (L : ℕ) {n : ℕ} (j : Fin n) :
    ∃ t : Q Γ L (Fin n → IntegralGroupRing₂ Γ) →+ ZMod L, ∀ x, t (mq Γ L _ x) = cf0 Γ L j x :=
  descQ (zk L) _

def co (Γ : Type) [Group Γ] (L : ℕ) {n : ℕ} (j : Fin n) : Q Γ L (Fin n → IntegralGroupRing₂ Γ) →+ ZMod L :=
  Classical.choose (exists_coeffFunctional_descend Γ L j)

theorem coeffFunctional_mk (j : Fin n) (x : Fin n → IntegralGroupRing₂ Γ) :
    co Γ L j (mq Γ L _ x) = (((x j).coeff 1 : ℤ) : ZMod L) :=
  Classical.choose_spec (exists_coeffFunctional_descend Γ L j) x

theorem coeffFunctional_smul_mk (j : Fin n) (g : Γ) (x : Fin n → IntegralGroupRing₂ Γ) :
    co Γ L j (o g • mq Γ L _ x) = (((x j).coeff g⁻¹ : ℤ) : ZMod L) := by
  rw [← (mq Γ L _).map_smul, coeffFunctional_mk]
  simp only [Pi.smul_apply, smul_eq_mul, coeff_o_mul, mul_one]

theorem co_basis (i j : Fin n) (g : Γ) :
    co Γ L i (o g • mq Γ L _ (ee Γ j)) = if i = j ∧ g = 1 then 1 else 0 := by
  rw [coeffFunctional_smul_mk]
  by_cases h : i = j
  · subst h
    simp only [Pi.single_eq_same]
    have : (1 : IntegralGroupRing₂ Γ) = o 1 := by simp
    rw [this, coeff_o]
    by_cases hg : g = 1
    · simp [hg]
    · have : ¬ (1 = g⁻¹) := fun h => hg (by simpa using h.symm)
      simp [this, hg]
  · simp [h]

theorem groupRing_eq_sum_coeff_smul [Fintype Γ] (b : IntegralGroupRing₂ Γ) : b = ∑ g : Γ, b.coeff g • o g := by
  ext h
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply, coeff_o]
  simp

theorem Q_ext [Fintype Γ] {q : Q Γ L (Fin n → IntegralGroupRing₂ Γ)} (h : ∀ j (g : Γ), co Γ L j (o g • q) = 0) : q = 0 := by
  obtain ⟨x, rfl⟩ := mq_surjective q
  have h1 : ∀ j g, (L : ℤ) ∣ (x j).coeff g := fun j g => by
    have := h j g⁻¹
    rw [coeffFunctional_smul_mk, inv_inv] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  choose c hc using h1
  refine mq_eq_zero_iff.2 ⟨fun j => ∑ g : Γ, c j g • o g, ?_⟩
  funext j
  conv_rhs => rw [groupRing_eq_sum_coeff_smul (x j)]
  simp only [Pi.smul_apply, Finset.smul_sum, hc, mul_smul]
  exact Finset.sum_congr rfl fun g _ => by simp

variable [Fintype Γ] {M : Type} [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M]

theorem co_z_ext {z z' : M →ₗ[IntegralGroupRing₂ Γ] Q Γ L (Fin n → IntegralGroupRing₂ Γ)}
    (h : ∀ j x, co Γ L j (z x) = co Γ L j (z' x)) : z = z' := by
  refine LinearMap.ext fun x => sub_eq_zero.1 (Q_ext fun j g => ?_)
  rw [smul_sub, ← z.map_smul, ← z'.map_smul, map_sub, h, sub_self]

def rkL [NeZero L] {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (hM : ∀ m : Y, L • m = 0)
    (ξ : X →+ ZMod L) (m : Y) : X →+ Y :=
  AddMonoidHom.mk' (fun x => (ξ x).val • m) fun a b => by rw [map_add, val_add_smul (hM m)]

def z0 [NeZero L] (ξ : Fin n → M →+ ZMod L) : M →+ Q Γ L (Fin n → IntegralGroupRing₂ Γ) :=
  ∑ j, rkL Q_kill (ξ j) (mq Γ L _ (ee Γ j))

theorem z0_apply [NeZero L] (ξ : Fin n → M →+ ZMod L) (x : M) :
    z0 (Γ := Γ) ξ x = ∑ j, (ξ j x).val • mq Γ L _ (ee Γ j) := by
  simp [z0, rkL]

theorem co_Nr [NeZero L] (ξ : Fin n → M →+ ZMod L) (i : Fin n) (x : M) :
    co Γ L i (Nr Γ (z0 (Γ := Γ) ξ) x) = ξ i x := by
  rw [Nr_apply, map_sum]
  have h1 : ∀ g : Γ, co Γ L i (o g • z0 (Γ := Γ) ξ (o g⁻¹ • x)) =
      if g = 1 then ξ i x else 0 := fun g => by
    rw [z0_apply, Finset.smul_sum, map_sum]
    have : ∀ j, co Γ L i (o g • (ξ j (o g⁻¹ • x)).val • mq Γ L _ (ee Γ j)) =
        (ξ j (o g⁻¹ • x)) * (if i = j ∧ g = 1 then 1 else 0) := fun j => by
      rw [smul_comm, map_nsmul, co_basis, nsmul_eq_mul, ZMod.natCast_zmod_val]
    simp only [this]
    by_cases hg : g = 1
    · subst hg
      simp
    · simp [hg]
  simp only [h1]
  simp

theorem ex_z [NeZero L] (ξ : Fin n → M →+ ZMod L) :
    ∃ z : M →ₗ[IntegralGroupRing₂ Γ] Q Γ L (Fin n → IntegralGroupRing₂ Γ), ∀ j x, co Γ L j (z x) = ξ j x :=
  ⟨Nr Γ (z0 ξ), co_Nr ξ⟩

def xi (z : M →ₗ[IntegralGroupRing₂ Γ] Q Γ L (Fin n → IntegralGroupRing₂ Γ)) (j : Fin n) : M →+ ZMod L :=
  (co Γ L j).comp z.toAddMonoidHom

theorem z_exp [NeZero L] (z : M →ₗ[IntegralGroupRing₂ Γ] Q Γ L (Fin n → IntegralGroupRing₂ Γ)) (x : M) :
    z x = ∑ g : Γ, ∑ j, (xi z j (o g⁻¹ • x)).val • o g • mq Γ L _ (ee Γ j) := by
  have : z = Nr Γ (z0 (xi z)) := co_z_ext fun j x => by rw [co_Nr]; rfl
  conv_lhs => rw [this, Nr_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [z0_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

end FramedDeformation.GreenbergWiles₄.CoefficientFunctionals
end
end
section

open scoped Classical
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll FramedDeformation.GreenbergWiles₄.CharactersSeparatePoints FramedDeformation.GreenbergWiles₄.CoefficientFunctionals

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.CoefficientPairing
variable {Γ : Type} [Group Γ] {L n t : ℕ}

theorem x_exp (x : Fin n → IntegralGroupRing₂ Γ) : x = ∑ j, x j • ee Γ j := by
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

variable {M : Type} [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M]

theorem co_smul (a : IntegralGroupRing₂ Γ) (j : Fin n) (y : Fin n → IntegralGroupRing₂ Γ) :
    co Γ L j (a • mq Γ L _ y) = (((a * y j).coeff 1 : ℤ) : ZMod L) := by
  rw [← (mq Γ L _).map_smul, coeffFunctional_mk]; rfl

theorem coeffFunctional_quotientMap (g : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ)) (j : Fin n) (w : Q Γ L (Fin t → IntegralGroupRing₂ Γ)) :
    co Γ L j (qm L g w) = ∑ i, co Γ L i (g (ee Γ i) j • w) := by
  obtain ⟨y, rfl⟩ := mq_surjective w
  rw [quotientMapModEll_mk, coeffFunctional_mk]
  simp only [co_smul]
  conv_lhs => rw [x_exp y, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [tr_comm]

def sx (j : Fin n) : M →+ ((Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) :=
  AddMonoidHom.mk' (fun m => LinearMap.toSpanSingleton (IntegralGroupRing₂ Γ) M m ∘ₗ LinearMap.proj j) fun a b => by
    ext x; simp

theorem coordSmulHom_apply (j : Fin n) (m : M) (x : Fin n → IntegralGroupRing₂ Γ) : sx j m x = x j • m := rfl

theorem linearMap_eq_sum_coordSmulHom (f : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) : f = ∑ j, sx j (f (ee Γ j)) := by
  refine LinearMap.ext fun x => ?_
  conv_lhs => rw [x_exp x, map_sum]
  simp [LinearMap.sum_apply, coordSmulHom_apply]

def BB (Γ : Type) [Group Γ] (L n : ℕ) (M : Type) [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] :
    ((Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) →+ (M →ₗ[IntegralGroupRing₂ Γ] Q Γ L (Fin n → IntegralGroupRing₂ Γ)) →+ ZMod L :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun z => ∑ j, co Γ L j (z (f (ee Γ j)))) fun a b => by
      simp [Finset.sum_add_distrib]) fun a b => by
    ext z; simp [Finset.sum_add_distrib]

theorem tracePairing_apply (f : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) (z : M →ₗ[IntegralGroupRing₂ Γ] Q Γ L (Fin n → IntegralGroupRing₂ Γ)) :
    BB Γ L n M f z = ∑ j, co Γ L j (z (f (ee Γ j))) := rfl

theorem BB_sx_eq_co (j : Fin n) (m : M) (z : M →ₗ[IntegralGroupRing₂ Γ] Q Γ L (Fin n → IntegralGroupRing₂ Γ)) :
    BB Γ L n M (sx j m) z = co Γ L j (z m) := by
  rw [tracePairing_apply, Finset.sum_eq_single j]
  · simp [coordSmulHom_apply]
  · intro i _ hi
    simp [coordSmulHom_apply, Pi.single_eq_of_ne hi.symm]
  · simp

theorem BB_comp_eq_BB_qm_comp (g : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ)) (f : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M)
    (z : M →ₗ[IntegralGroupRing₂ Γ] Q Γ L (Fin t → IntegralGroupRing₂ Γ)) :
    BB Γ L t M (f ∘ₗ g) z = BB Γ L n M f (qm L g ∘ₗ z) := by
  simp only [tracePairing_apply, LinearMap.comp_apply, coeffFunctional_quotientMap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [x_exp (g (ee Γ i))]
  simp only [map_sum, map_smul]

variable [Fintype Γ]

theorem co_z_zero {z : M →ₗ[IntegralGroupRing₂ Γ] Q Γ L (Fin n → IntegralGroupRing₂ Γ)} (h : ∀ f, BB Γ L n M f z = 0) : z = 0 :=
  co_z_ext fun j x => by rw [← BB_sx_eq_co, h]; simp

theorem mem_of_forall_BB_eq_zero [NeZero L] (hM : ∀ x : M, L • x = 0) (U : AddSubgroup ((Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M))
    (f : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M)
    (h : ∀ z, (∀ f' ∈ U, BB Γ L n M f' z = 0) → BB Γ L n M f z = 0) : f ∈ U := by
  by_contra hf
  have hk : ∀ w : ((Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) ⧸ U, L • w = 0 := fun w => by
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective w
    have : L • φ = 0 := LinearMap.ext fun x => by simp [hM]
    rw [← QuotientAddGroup.mk_nsmul, this]; rfl
  have hne : (QuotientAddGroup.mk f : ((Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) ⧸ U) ≠ 0 := fun h0 =>
    hf ((QuotientAddGroup.eq_zero_iff f).1 h0)
  obtain ⟨ψ, hψ⟩ := exists_zmod_character_ne_zero hk hne
  let ψ' : ((Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) →+ ZMod L := ψ.comp (QuotientAddGroup.mk' U)
  obtain ⟨z, hz⟩ := ex_z (Γ := Γ) (L := L) (n := n) fun j => ψ'.comp (sx j)
  have key : ∀ f', BB Γ L n M f' z = ψ' f' := fun f' => by
    rw [tracePairing_apply]
    conv_rhs => rw [linearMap_eq_sum_coordSmulHom f', map_sum]
    exact Finset.sum_congr rfl fun j _ => hz j _
  refine hψ ?_
  have := h z fun f' hf' => by
    rw [key]
    have : (QuotientAddGroup.mk f' : ((Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) ⧸ U) = 0 :=
      (QuotientAddGroup.eq_zero_iff f').2 hf'
    simp only [ψ', AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, this, map_zero]
  rw [key] at this
  exact this

end FramedDeformation.GreenbergWiles₄.CoefficientPairing
end
end
section

open scoped Classical
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll FramedDeformation.GreenbergWiles₄.CharactersSeparatePoints FramedDeformation.GreenbergWiles₄.CoefficientFunctionals FramedDeformation.GreenbergWiles₄.CoefficientPairing

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.InducedCharacterPairing
variable {Γ : Type} [Group Γ] [Fintype Γ] {L n : ℕ}

theorem sum_tr {A : Type} [AddCommMonoid A] (S : Subgroup Γ) (R : Finset Γ)
    (hR : ∀ γ, ∃! r, r ∈ R ∧ r⁻¹ * γ ∈ S) (F : Γ → A) :
    ∑ g : Γ, F g = ∑ s ∈ Finset.univ.filter (· ∈ S), ∑ r ∈ R, F (s * r⁻¹) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2⁻¹) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · rintro ⟨s, r⟩ h ⟨s', r'⟩ h' e
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
    simp only at e
    have hr : r = r' := by
      refine (hR (r * s⁻¹)).unique ⟨h.2, ?_⟩ ⟨h'.2, ?_⟩
      · simpa using S.inv_mem h.1
      · have : r * s⁻¹ = r' * s'⁻¹ := by
          have := congrArg (·⁻¹) e
          simpa using this
        rw [this]; simpa using S.inv_mem h'.1
    subst hr
    simp only [Prod.mk.injEq, and_true]
    simpa using e
  · intro g _
    obtain ⟨r, ⟨hr, hs⟩, -⟩ := hR g⁻¹
    refine ⟨((r⁻¹ * g⁻¹)⁻¹, r), ?_, by simp⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨S.inv_mem hs, hr⟩

variable {M : Type} [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M]

theorem o_mul_smul (g h : Γ) (x : M) : o (g * h) • x = o g • o h • x := by
  rw [map_mul, mul_smul]

theorem ind_val [NeZero L] (S : Subgroup Γ) (R : Finset Γ) (χ : (Fin n → IntegralGroupRing₂ Γ) →+ ZMod L) (e : M)
    (f : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] M) (z : M →ₗ[IntegralGroupRing₂ Γ] Q Γ L (Fin n → IntegralGroupRing₂ Γ))
    (hR : ∀ γ, ∃! r, r ∈ R ∧ r⁻¹ * γ ∈ S) (he : ∀ s ∈ S, o s • e = e)
    (hf : ∀ x, f x = ∑ r ∈ R, (χ (o r⁻¹ • x)).val • o r • e) :
    ∃ y, z e = mq Γ L _ (GroupRingNormElement₂ S • y) ∧ BB Γ L n M f z = χ y := by
  refine ⟨∑ j, ∑ r ∈ R, (xi z j (o r • e)).val • o r⁻¹ • ee Γ j, ?_, ?_⟩
  · rw [z_exp, sum_tr S R hR, GroupRingNormElement₂, Finset.sum_smul, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s ∈ S := (Finset.mem_filter.1 hs).2
    rw [Finset.sum_comm, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : o (s * r⁻¹)⁻¹ • e = o r • e := by
      have : (s * r⁻¹)⁻¹ = r * s⁻¹ := by group
      rw [this, o_mul_smul, he _ (S.inv_mem hs')]
    rw [h1, smul_comm (o s), map_nsmul, o_mul_smul, (mq Γ L _).map_smul, (mq Γ L _).map_smul]
  · rw [tracePairing_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, hf, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_nsmul, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, mul_comm]
    rfl

theorem pair : FramedDeformation.GreenbergWiles₄.Pair := by
  intro L Γ _ _ M _ _ _ hL hM
  have : NeZero L := ⟨hL.ne'⟩
  refine ⟨fun n => BB Γ L n M, fun n U f h => mem_of_forall_BB_eq_zero hM U f h, fun n z h => co_z_zero h,
    fun n t g f z => BB_comp_eq_BB_qm_comp g f z, fun n β f z => rfl, ?_⟩
  intro n S R χ e f z hR he _ hf
  exact ind_val S R χ e f z hR he hf

end FramedDeformation.GreenbergWiles₄.InducedCharacterPairing
end
end
section

open scoped Classical
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll FramedDeformation.GreenbergWiles₄.CharactersSeparatePoints FramedDeformation.GreenbergWiles₄.CoefficientFunctionals

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.FreeCoverModPrimePow

theorem exB {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Finite V] (hV : ∀ x : V, l • x = 0) :
    ∃ (d : ℕ) (b : Fin d → V), (∀ y, ∃ e : Fin d → ℕ, y = ∑ i, e i • b i) ∧
      ∀ e : Fin d → ℕ, ∑ i, e i • b i = 0 → ∀ i, l ∣ e i := by
  obtain ⟨_⟩ : Nonempty (Module (ZMod l) V) := ⟨AddCommGroup.zmodModule hV⟩
  have : Module.Finite (ZMod l) V := Module.Finite.of_finite
  let b := Module.finBasis (ZMod l) V
  refine ⟨_, b, fun y => ⟨fun i => (b.repr y i).val, ?_⟩, fun e he i => ?_⟩
  · conv_lhs => rw [← b.sum_repr y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Nat.cast_smul_eq_nsmul (ZMod l), ZMod.natCast_zmod_val]
  · have h0 : ∑ i, (e i : ZMod l) • b i = 0 := by
      rw [← he]
      exact Finset.sum_congr rfl fun i _ => Nat.cast_smul_eq_nsmul (ZMod l) _ _
    have := Fintype.linearIndependent_iff.1 b.linearIndependent _ h0 i
    exact (ZMod.natCast_eq_zero_iff _ _).1 this

theorem nat_val_smul {L : ℕ} [NeZero L] {M : Type} [AddCommGroup M] {m : M} (hm : L • m = 0)
    (e : ℕ) : ((e : ZMod L)).val • m = e • m := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div e L]
  rw [add_smul, mul_comm, mul_smul, hm, smul_zero, add_zero]

variable {l N : ℕ} {P P' : Type} [AddCommGroup P] [AddCommGroup P']

structure Fr (l N : ℕ) (ρ : P →+ P') : Prop where
  surj : Function.Surjective ρ
  kill : ∀ x : P, l ^ N • x = 0
  kill' : ∀ x : P', l • x = 0
  ker : ∀ x, ρ x = 0 → ∃ y, x = l • y
  ker' : ∀ y, ρ (l • y) = 0
  tor : ∀ j < N, ∀ z : P, l ^ j • z = 0 → ∃ y, z = l • y

theorem Fr.gen {ρ : P →+ P'} (h : Fr l N ρ) {d : ℕ} {b : Fin d → P'} {β : Fin d → P}
    (hβ : ∀ i, ρ (β i) = b i) (hb : ∀ y, ∃ e : Fin d → ℕ, y = ∑ i, e i • b i) (k : ℕ) (w : P) :
    ∃ (e : Fin d → ℕ) (w' : P), w = ∑ i, e i • β i + l ^ k • w' := by
  induction k with
  | zero => exact ⟨0, w, by simp⟩
  | succ k ih =>
    obtain ⟨e, w', rfl⟩ := ih
    obtain ⟨c, hc⟩ := hb (ρ w')
    have h0 : ρ (w' - ∑ i, c i • β i) = 0 := by
      simp [hc, hβ]
    obtain ⟨y, hy⟩ := h.ker _ h0
    refine ⟨fun i => e i + l ^ k * c i, y, ?_⟩
    have : w' = ∑ i, c i • β i + l • y := by rw [← hy]; abel
    conv_lhs => rw [this]
    simp only [add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, mul_smul, pow_succ,
      add_assoc]

theorem Fr.inj {ρ : P →+ P'} (h : Fr l N ρ) (hl : l ≠ 0) {d : ℕ} {b : Fin d → P'} {β : Fin d → P}
    (hβ : ∀ i, ρ (β i) = b i) (hb : ∀ e : Fin d → ℕ, ∑ i, e i • b i = 0 → ∀ i, l ∣ e i) (k : ℕ)
    (hk : k ≤ N) (e : Fin d → ℕ) (he : ∑ i, e i • β i = 0) : ∀ i, l ^ k ∣ e i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    choose e' he' using h1
    have h2 : l ^ k • ∑ i, e' i • β i = 0 := by
      rw [← he, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [he' i, mul_smul]
    obtain ⟨y, hy⟩ := h.tor k (by omega) _ h2
    have h3 : ∑ i, e' i • b i = 0 := by
      have := h.ker' y
      rw [← hy, map_sum] at this
      simpa [hβ] using this
    intro i
    obtain ⟨c, hc⟩ := hb e' h3 i
    exact ⟨c, by rw [he' i, hc, pow_succ, mul_assoc]⟩

theorem Fr.equiv [Finite P'] {ρ : P →+ P'} (h : Fr l N ρ) (hl : l.Prime) [NeZero (l ^ N)] :
    ∃ (d : ℕ) (β : Fin d → P) (E : (Fin d → ZMod (l ^ N)) ≃+ P),
      ∀ c, E c = ∑ i, (c i).val • β i := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨d, b, hb, hi⟩ := exB h.kill'
  choose β hβ using fun i => h.surj (b i)
  let Φ : (Fin d → ZMod (l ^ N)) →+ P := ∑ i, rkL h.kill (Pi.evalAddMonoidHom _ i) (β i)
  have hΦ : ∀ c, Φ c = ∑ i, (c i).val • β i := fun c => by
    simp [Φ, rkL]
  have bij : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero Φ).2 fun c hc => ?_, fun w => ?_⟩
    · funext i
      have := h.inj hl.ne_zero hβ hi N le_rfl (fun i => (c i).val) (by rw [← hΦ, hc]) i
      have h0 := Nat.eq_zero_of_dvd_of_lt this (ZMod.val_lt _)
      exact (ZMod.val_eq_zero _).1 h0
    · obtain ⟨e, w', hw⟩ := h.gen hβ hb N w
      refine ⟨fun i => (e i : ZMod (l ^ N)), ?_⟩
      rw [hΦ, hw, h.kill, add_zero]
      exact Finset.sum_congr rfl fun i _ => nat_val_smul (h.kill _) _
  exact ⟨d, β, AddEquiv.ofBijective Φ bij, hΦ⟩

theorem Fr.lift [Finite P'] {ρ : P →+ P'} (h : Fr l N ρ) (hl : l.Prime) [NeZero (l ^ N)]
    {Y Z : Type} [AddCommGroup Y] [AddCommGroup Z] (s : Y →+ Z) (hs : Function.Surjective s)
    (hY : ∀ y : Y, l ^ N • y = 0) (f : P →+ Z) : ∃ g : P →+ Y, ∀ x, s (g x) = f x := by
  obtain ⟨d, β, E, hE⟩ := h.equiv hl
  choose y hy using fun i => hs (f (β i))
  let Ψ : (Fin d → ZMod (l ^ N)) →+ Y := ∑ i, rkL hY (Pi.evalAddMonoidHom _ i) (y i)
  have hΨ : ∀ c, Ψ c = ∑ i, (c i).val • y i := fun c => by
    simp [Ψ, rkL]
  refine ⟨Ψ.comp E.symm.toAddMonoidHom, fun x => ?_⟩
  obtain ⟨c, rfl⟩ := E.surjective x
  change s (Ψ (E.symm (E c))) = f (E c)
  rw [E.symm_apply_apply, hΨ, hE, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_nsmul, map_nsmul, hy]

theorem Fr.fin [Finite P'] {ρ : P →+ P'} (h : Fr l N ρ) (hl : l.Prime) [NeZero (l ^ N)] :
    Finite P := by
  obtain ⟨d, β, E, -⟩ := h.equiv hl
  exact Finite.of_equiv _ E.toEquiv

end FramedDeformation.GreenbergWiles₄.FreeCoverModPrimePow
end
end
section

open scoped Classical
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll FramedDeformation.GreenbergWiles₄.FreeCoverModPrimePow

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.ExistsFreeCover
variable {Γ : Type} [Group Γ] {n : ℕ} {A : Type} [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A]
  {π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A} {l K : ℕ}

theorem exists_eq_add_pow_smul (hm : ∀ a, ∃ p b, a = π p + l • b) (k : ℕ) (a : A) :
    ∃ p b, a = π p + l ^ k • b := by
  induction k with
  | zero => exact ⟨0, a, by simp⟩
  | succ k ih =>
    obtain ⟨p, b, rfl⟩ := ih
    obtain ⟨p', b', rfl⟩ := hm b
    refine ⟨p + l ^ k • p', b', ?_⟩
    simp only [map_add, map_nsmul, smul_add, pow_succ, mul_smul, add_assoc]

theorem exists_eq_pow_smul_of_dvd (hm : ∀ a, ∃ p b, a = π p + l • b) {j k N : ℕ} (hjk : j + k = N) (x : S1 (l ^ N) π)
    (p : Fin n → IntegralGroupRing₂ Γ) (hx : x.1.1 = l ^ k • p) (hp : π p = l ^ j • x.1.2) :
    ∃ w : S1 (l ^ N) π, m1 (l ^ N) π x = l ^ k • m1 (l ^ N) π w := by
  obtain ⟨y, c, hc⟩ := exists_eq_add_pow_smul hm k x.1.2
  have hu : π (p - l ^ j • y) = l ^ N • c := by
    rw [map_sub, hp, hc, map_nsmul, smul_add, add_sub_cancel_left, ← mul_smul, ← pow_add, hjk]
  let w : S1 (l ^ N) π := ⟨(p - l ^ j • y, c), mem_S1.2 hu⟩
  refine ⟨w, ?_⟩
  rw [← map_nsmul, ← sub_eq_zero, ← map_sub, m1_zero]
  refine ⟨y, ?_, ?_⟩
  · have : (x - l ^ k • w).1.1 = x.1.1 - l ^ k • (p - l ^ j • y) := rfl
    rw [this, hx, smul_sub, sub_sub_cancel, ← mul_smul, ← pow_add, add_comm k j, hjk]
  · have : (x - l ^ k • w).1.2 = x.1.2 - l ^ k • c := rfl
    rw [this, hc, add_sub_cancel_right]

def fS (l K : ℕ) (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A) : S1 (l ^ (K + 1)) π →ₗ[IntegralGroupRing₂ Γ] S1 l π :=
  LinearMap.codRestrict (S1 l π)
    (((LinearMap.id : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] _).prodMap (l ^ K • (LinearMap.id : A →ₗ[IntegralGroupRing₂ Γ] A))) ∘ₗ
      (S1 (l ^ (K + 1)) π).subtype) fun x => by
    have := mem_S1.1 x.2
    refine mem_S1.2 ?_
    change π x.1.1 = l • l ^ K • x.1.2
    rw [this, ← mul_smul]
    exact congrArg (· • x.1.2) (pow_succ' l K)

theorem fS_fst (x : S1 (l ^ (K + 1)) π) : (fS l K π x).1.1 = x.1.1 := rfl
theorem fS_snd (x : S1 (l ^ (K + 1)) π) : (fS l K π x).1.2 = l ^ K • x.1.2 := rfl

theorem exRho (hm : ∀ a, ∃ p b, a = π p + l • b) (hl : l ≠ 0) :
    ∃ ρ : P1 (l ^ (K + 1)) π →ₗ[IntegralGroupRing₂ Γ] P1 l π, FramedDeformation.GreenbergWiles₄.FreeCoverModPrimePow.Fr l (K + 1) ρ.toAddMonoidHom := by
  obtain ⟨ρ, hρ⟩ := desc (m1 (l ^ (K + 1)) π) m1_surj (m1 l π ∘ₗ fS l K π) fun x hx => by
    obtain ⟨p, h1, h2⟩ := m1_zero.1 hx
    refine m1_zero.2 ⟨l ^ K • p, ?_, ?_⟩
    · rw [fS_fst, ← h1, ← mul_smul, pow_succ, mul_comm]
    · rw [fS_snd, map_nsmul, h2]
  have hρ' : ∀ x, ρ (m1 (l ^ (K + 1)) π x) = m1 l π (fS l K π x) := hρ
  refine ⟨ρ, ⟨?_, P1_kill, P1_kill, ?_, ?_, ?_⟩⟩
  · intro y
    obtain ⟨x, rfl⟩ := m1_surj y
    have hx := mem_S1.1 x.2
    obtain ⟨q, a, ha⟩ := exists_eq_add_pow_smul hm K x.1.2
    have hu : π (x.1.1 - l • q) = l ^ (K + 1) • a := by
      rw [map_sub, hx, ha, map_nsmul, smul_add, add_sub_cancel_left, ← mul_smul, pow_succ, mul_comm]
    let w : S1 (l ^ (K + 1)) π := ⟨(x.1.1 - l • q, a), mem_S1.2 hu⟩
    refine ⟨m1 _ π w, ?_⟩
    change ρ (m1 _ π w) = _
    rw [hρ', ← sub_eq_zero, ← map_sub, m1_zero]
    refine ⟨-q, ?_, ?_⟩
    · have : (fS l K π w - x).1.1 = (x.1.1 - l • q) - x.1.1 := rfl
      rw [this]; simp
    · have : (fS l K π w - x).1.2 = l ^ K • a - x.1.2 := rfl
      rw [this, ha]; simp
  · intro z hz
    obtain ⟨x, rfl⟩ := m1_surj z
    have hz' : ρ (m1 _ π x) = 0 := hz
    rw [hρ', m1_zero] at hz'
    obtain ⟨p, h1, h2⟩ := hz'
    obtain ⟨w, hw⟩ := exists_eq_pow_smul_of_dvd hm (j := K) (k := 1) rfl x p (by rw [pow_one, h1]; rfl) h2
    exact ⟨m1 _ π w, by rw [hw, pow_one]⟩
  · intro y
    change ρ (l • y) = 0
    rw [map_nsmul, P1_kill]
  · intro j hj z hz
    obtain ⟨x, rfl⟩ := m1_surj z
    rw [← map_nsmul, m1_zero] at hz
    obtain ⟨p, h1, h2⟩ := hz
    have hk : j + (K + 1 - j) = K + 1 := by omega
    have h3 : x.1.1 = l ^ (K + 1 - j) • p := by
      refine pi_groupRing_nsmul_cancel (pow_ne_zero j hl) ?_
      rw [← mul_smul, ← pow_add, hk, h1]; rfl
    obtain ⟨w, hw⟩ := exists_eq_pow_smul_of_dvd hm hk x p h3 h2
    have h4 : K + 1 - j = (K - j) + 1 := by omega
    refine ⟨l ^ (K - j) • m1 _ π w, ?_⟩
    rw [hw, h4, ← mul_smul]
    exact congrArg (· • m1 _ π w) (pow_succ' l (K - j))

end FramedDeformation.GreenbergWiles₄.ExistsFreeCover
end
end
section

open scoped Classical
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll FramedDeformation.GreenbergWiles₄.FreeCoverModPrimePow FramedDeformation.GreenbergWiles₄.ExistsFreeCover

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.HigmanLifting
variable {Γ : Type} [Group Γ] [Fintype Γ] {l N : ℕ} {P P' : Type} [AddCommGroup P] [AddCommGroup P']
  [Module (IntegralGroupRing₂ Γ) P] [Module (IntegralGroupRing₂ Γ) P']

theorem higman_lift [Finite P'] [NeZero (l ^ N)] (ρ : P →ₗ[IntegralGroupRing₂ Γ] P') (h : Fr l N ρ.toAddMonoidHom)
    (hl : l.Prime) (hH : SatisfiesHigmanCriterion Γ P') : SatisfiesHigmanCriterion Γ P := by
  obtain ⟨θ', hθ'⟩ := hH
  obtain ⟨θ, hθ⟩ := h.lift hl ρ.toAddMonoidHom h.surj h.kill (θ'.comp ρ.toAddMonoidHom)
  have hθ2 : ∀ x, ρ (θ x) = θ' (ρ x) := hθ
  have hν : ∀ x, ρ (Nr Γ θ x) = ρ x := fun x => by
    rw [Nr_apply, map_sum]
    conv_rhs => rw [← hθ' (ρ x)]
    exact Finset.sum_congr rfl fun g _ => by rw [ρ.map_smul, hθ2, ρ.map_smul]
  let D : Module.End (IntegralGroupRing₂ Γ) P := Nr Γ θ - 1
  have hD : ∀ x, ∃ y, D x = l • y := fun x => h.ker _ (by
    change ρ (Nr Γ θ x - x) = 0
    rw [map_sub, hν, sub_self])
  have hDk : ∀ (k : ℕ) x, ∃ y, (D ^ k) x = l ^ k • y := fun k => by
    induction k with
    | zero => exact fun x => ⟨x, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      obtain ⟨y', hy'⟩ := hD y
      refine ⟨y', ?_⟩
      rw [pow_succ', Module.End.mul_apply, hy, map_nsmul, hy', ← mul_smul, pow_succ]
  have hnil : IsNilpotent D := ⟨N, LinearMap.ext fun x => by
    obtain ⟨y, hy⟩ := hDk N x
    rw [hy, h.kill]; rfl⟩
  obtain ⟨u, hu⟩ := hnil.isUnit_one_add
  have h1 : (1 : Module.End (IntegralGroupRing₂ Γ) P) + D = Nr Γ θ := by simp [D]
  have h2 : ∀ y, Nr Γ θ ((↑u⁻¹ : Module.End (IntegralGroupRing₂ Γ) P) y) = y := fun y => by
    rw [← h1, ← hu]
    exact congrArg (fun e : Module.End (IntegralGroupRing₂ Γ) P => e y) u.mul_inv
  refine ⟨θ.comp (↑u⁻¹ : Module.End (IntegralGroupRing₂ Γ) P).toAddMonoidHom, fun y => ?_⟩
  conv_rhs => rw [← h2 y, Nr_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  change o g • θ ((↑u⁻¹ : Module.End (IntegralGroupRing₂ Γ) P) (o g⁻¹ • y)) = _
  rw [LinearMap.map_smul]

theorem prj [Finite P'] [Finite P] [NeZero (l ^ N)] (ρ : P →ₗ[IntegralGroupRing₂ Γ] P') (h : Fr l N ρ.toAddMonoidHom)
    (hl : l.Prime) (hH : SatisfiesHigmanCriterion Γ P) : ∃ (t : ℕ) (r : Q Γ (l ^ N) (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] P)
    (i : P →ₗ[IntegralGroupRing₂ Γ] Q Γ (l ^ N) (Fin t → IntegralGroupRing₂ Γ)), r ∘ₗ i = LinearMap.id := by
  obtain ⟨θ, hθ⟩ := hH
  let E := Finite.equivFin P
  let r0 : (Fin (Nat.card P) → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] P :=
    ∑ i, LinearMap.toSpanSingleton (IntegralGroupRing₂ Γ) P (E.symm i) ∘ₗ LinearMap.proj i
  have hr0 : ∀ i, r0 (Pi.single i 1) = E.symm i := fun i => by
    simp [r0, LinearMap.sum_apply, Pi.single_apply]
  obtain ⟨r, hr⟩ := descQL (Γ := Γ) (l := l ^ N) h.kill r0
  have hs : Function.Surjective r.toAddMonoidHom := fun p =>
    ⟨mq Γ (l ^ N) _ (Pi.single (E p) 1), by
      change r _ = p
      rw [hr, hr0, E.symm_apply_apply]⟩
  obtain ⟨s0, hs0⟩ := h.lift hl r.toAddMonoidHom hs Q_kill (AddMonoidHom.id P)
  have hs1 : ∀ x, r (s0 x) = x := hs0
  refine ⟨_, r, Nr Γ (s0.comp θ), LinearMap.ext fun x => ?_⟩
  rw [LinearMap.comp_apply, Nr_apply, map_sum, LinearMap.id_apply]
  conv_rhs => rw [← hθ x]
  exact Finset.sum_congr rfl fun g _ => by
    rw [r.map_smul, AddMonoidHom.comp_apply, hs1]

theorem cnt (ρ : P →ₗ[IntegralGroupRing₂ Γ] P') (h : Fr l N ρ.toAddMonoidHom) (M : Type) [AddCommGroup M]
    [Module (IntegralGroupRing₂ Γ) M] (hM : ∀ x : M, l • x = 0) :
    Nat.card (P →ₗ[IntegralGroupRing₂ Γ] M) = Nat.card (P' →ₗ[IntegralGroupRing₂ Γ] M) := by
  refine (Nat.card_eq_of_bijective (fun f : P' →ₗ[IntegralGroupRing₂ Γ] M => f ∘ₗ ρ) ⟨fun a b e => ?_, fun g => ?_⟩).symm
  · refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := h.surj y
    exact LinearMap.congr_fun e x
  · obtain ⟨t, ht⟩ := desc ρ h.surj g fun x hx => by
      obtain ⟨y, rfl⟩ := h.ker x hx
      rw [map_nsmul, hM]
    exact ⟨t, LinearMap.ext ht⟩

theorem projectiveModPrimePow₂ : FramedDeformation.GreenbergWiles₄.ProjectiveModPrimePow := by
  intro l N Γ _ _ n A _ _ π hl hN hm hH hF
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have : NeZero (l ^ (K + 1)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨ρ, h⟩ := exRho (K := K) hm hl.ne_zero
  have := h.fin hl
  exact ⟨prj ρ h hl (higman_lift ρ h hl hH), fun M _ _ hM => cnt ρ h M hM⟩

end FramedDeformation.GreenbergWiles₄.HigmanLifting
end
end
section

theorem FramedDeformation.GreenbergWiles₄.pair_holds : FramedDeformation.GreenbergWiles₄.Pair := FramedDeformation.GreenbergWiles₄.InducedCharacterPairing.pair
theorem FramedDeformation.GreenbergWiles₄.projectiveModPrimePow_holds : FramedDeformation.GreenbergWiles₄.ProjectiveModPrimePow := FramedDeformation.GreenbergWiles₄.HigmanLifting.projectiveModPrimePow₂

end
section

open scoped NumberField Pointwise Classical Topology Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField Filter PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GreenbergWiles₄.ContinuousCocycles
variable {l : ℕ} {E : Dat l} {M : Type} [AddCommGroup M] [Module (IntegralGroupRing₂ E.Γ) M] (O : Obj E)

structure IsContinuousCocycle (x : Gal E.F → M) : Prop where
  mul : ∀ g g' : Gal E.F, x (g * g') = x g + o (E.p g) • x g'
  cont : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal E.F, (g : G) ∈ Gal N → x g = 0

theorem IsContinuousCocycle.one {x : Gal E.F → M} (hx : IsContinuousCocycle x) : x 1 = 0 := by
  have := hx.mul 1 1
  rw [mul_one, map_one, o_one_smul] at this
  simpa using this

theorem IsContinuousCocycle.conj {x : Gal E.F → M} (hx : IsContinuousCocycle x) (g n : Gal E.F) (hn : (n : G) ∈ Gal E.K) :
    x (g * n * g⁻¹) = o (E.p g) • x n := by
  have h1 := hx.mul g g⁻¹
  rw [mul_inv_cancel, hx.one] at h1
  have hp : E.p n = 1 := E.p_one.2 hn
  rw [hx.mul, hx.mul, map_mul, hp, mul_one, add_comm (x g), add_assoc, ← h1, add_zero]

theorem IsContinuousCocycle.lift {x : Gal E.F → M} (hx : IsContinuousCocycle x) :
    ∃ f₀ : GroupRingModuleOfAction O.aX →ₗ[IntegralGroupRing₂ E.Γ] M, ∀ n : Gal E.F, E.p n = 1 → x n = f₀ (O.r n) := by
  have hle : Gal E.K ≤ Gal E.F := IsPerfectModEll.gal_le (E := E)
  let χ : Gal E.K →* Multiplicative M :=
    { toFun := fun n => Multiplicative.ofAdd (x ⟨n, hle n.2⟩)
      map_one' := by show Multiplicative.ofAdd (x 1) = 1; rw [hx.one]; rfl
      map_mul' := fun n n' => by
        rw [← ofAdd_add]; congr 1
        rw [show (⟨((n * n' : Gal E.K) : G), hle (n * n').2⟩ : Gal E.F) = ⟨n, hle n.2⟩ * ⟨n', hle n'.2⟩
          from rfl, hx.mul]
        rw [E.p_one.2 n.2, o_one_smul] }
  obtain ⟨N, hN, hxN⟩ := hx.cont
  have ho : IsOpen (χ.ker : Set (Gal E.K)) := by
    refine Subgroup.isOpen_mono (H₁ := (Gal N).comap (Gal E.K).subtype) (fun n hn => ?_)
      ((isOpen_Gal N).preimage continuous_subtype_val)
    change Multiplicative.ofAdd _ = 1
    rw [hxN ⟨n, hle n.2⟩ hn]; rfl
  let F0 : Ab (Gal E.K) →* Multiplicative M := QuotientGroup.lift _ χ
    (Subgroup.topologicalClosure_minimal (t := χ.ker) _ (Abelianization.commutator_subset_ker χ)
      (χ.ker.isClosed_of_isOpen ho))
  have hF0 : ∀ n, F0 (toAb n) = χ n := fun n => rfl
  let f : GroupRingModuleOfAction O.aX →+ M :=
    { toFun := fun z => Multiplicative.toAdd (F0 z.val)
      map_zero' := by rw [GroupRingModuleOfAction.val_zero, map_one]; rfl
      map_add' := fun z z' => by rw [GroupRingModuleOfAction.val_add, map_mul]; rfl }
  have hf : ∀ (n : Gal E.F) (hn : (n : G) ∈ Gal E.K), f (GroupRingModuleOfAction.mk _ (toAb ⟨n, hn⟩)) = x n := fun n hn => rfl
  refine ⟨mkLin f fun γ z => ?_, fun n hn => ?_⟩
  · obtain ⟨g, rfl⟩ := E.p_surj γ
    obtain ⟨n, e⟩ := QuotientGroup.mk_surjective z.val
    have e2 : z = GroupRingModuleOfAction.mk _ (toAb n) := GroupRingModuleOfAction.ext e.symm
    subst e2
    have hn' : ((g * ⟨n, hle n.2⟩ * g⁻¹ : Gal E.F) : G) ∈ Gal E.K := E.gal.2 g g.2 n n.2
    have e3 := O.haX g n ⟨_, hn'⟩ rfl
    have e4 : o (E.p g) • GroupRingModuleOfAction.mk O.aX (toAb n) = GroupRingModuleOfAction.mk _ (toAb (⟨_, hn'⟩ : Gal E.K)) := GroupRingModuleOfAction.ext (by
      rw [GroupRingModuleOfAction.val_smul, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk, e3])
    rw [e4]
    exact (hf _ hn').trans (hx.conj g ⟨n, hle n.2⟩ n.2)
  · have hn' := E.p_one.1 hn
    rw [IsPerfectModEll.r_of O n hn']; exact (hf n hn').symm

theorem IsContinuousCocycle.decomp {x : Gal E.F → M} (hx : IsContinuousCocycle x) (f₀ : GroupRingModuleOfAction O.aX →ₗ[IntegralGroupRing₂ E.Γ] M)
    (hf₀ : ∀ n : Gal E.F, E.p n = 1 → x n = f₀ (O.r n))
    (hD : ∀ (P : E.T) (g : Gal E.F), (g : G) ∈ Dec P.1 → E.p g = 1 → x g = 0) (W : Finset (ClassFieldsTheory.Pl E.K))
    (hW : ∀ v : ClassFieldsTheory.Pl E.K, v ∉ W → (∀ i (γ : E.Γ), γ • E.y i ≠ v) →
      ∀ g : Gal E.F, (g : G) ∈ Ine (ptV E.K v).P → x g = 0)
    (u : GroupRingModuleOfAction O.aJ) (hu : u ∈ O.U) (hu0 : ∀ w ∈ W, O.pr w u = 0) : f₀ (O.Φ u) = 0 := by
  have hle : Gal E.K ≤ Gal E.F := IsPerfectModEll.gal_le (E := E)
  have key : ∀ g : Gal E.K, f₀ (GroupRingModuleOfAction.mk _ (toAb g)) = x ⟨g, hle g.2⟩ := fun g => by
    rw [hf₀ _ (E.p_one.2 g.2), IsPerfectModEll.r_of O _ g.2]
  let Y : Subgroup (Ab (Gal E.K)) :=
    { carrier := {z | f₀ (GroupRingModuleOfAction.mk _ z) = 0}
      one_mem' := by
        show f₀ (GroupRingModuleOfAction.mk _ 1) = 0
        exact (congrArg f₀ (GroupRingModuleOfAction.ext rfl : GroupRingModuleOfAction.mk O.aX 1 = 0)).trans (map_zero f₀)
      mul_mem' := fun {z z'} hz hz' => by
        show f₀ (GroupRingModuleOfAction.mk _ (z * z')) = 0
        rw [show GroupRingModuleOfAction.mk O.aX (z * z') = GroupRingModuleOfAction.mk _ z + GroupRingModuleOfAction.mk _ z' from rfl, map_add, hz, hz', add_zero]
      inv_mem' := fun {z} hz => by
        show f₀ (GroupRingModuleOfAction.mk _ z⁻¹) = 0
        rw [show GroupRingModuleOfAction.mk O.aX z⁻¹ = -GroupRingModuleOfAction.mk _ z from rfl, map_neg, hz, neg_zero] }
  have hY : IsOpen (Y : Set (Ab (Gal E.K))) := by
    obtain ⟨N, hN, hxN⟩ := hx.cont
    have h1 : IsOpen ((QuotientGroup.mk : Gal E.K → Ab (Gal E.K)) ⁻¹' Y) := by
      refine Subgroup.isOpen_mono (H₁ := (Gal N).comap (Gal E.K).subtype)
        (H₂ := Y.comap (QuotientGroup.mk' _)) (fun n hn => ?_) ((isOpen_Gal N).preimage continuous_subtype_val)
      change f₀ (GroupRingModuleOfAction.mk _ (toAb n)) = 0
      rw [key]; exact hxN _ hn
    have := QuotientGroup.isOpenMap_coe (N := (commutator (Gal E.K)).topologicalClosure) _ h1
    rwa [Set.image_preimage_eq _ (QuotientGroup.mk_surjective)] at this
  let Z : Subgroup (IdeleGroup₄ E.K) := Y.comap (globalArtinMap₂ E.K)
  have hZ : IsClosed (Z : Set (IdeleGroup₄ E.K)) :=
    Z.isClosed_of_isOpen (hY.preimage (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).1)
  have e0 : O.Φ u = GroupRingModuleOfAction.mk _ (globalArtinMap₂ E.K (1, u.val)) := GroupRingModuleOfAction.ext (O.hΦ u)
  rw [e0]
  change ((1, u.val) : IdeleGroup₄ E.K) ∈ Z
  refine hZ.mem_of_tendsto (tends_prod (1, u.val)) (Eventually.of_forall fun S => Z.prod_mem fun v _ => ?_)
  change f₀ (GroupRingModuleOfAction.mk _ (globalArtinMap₂ E.K (atI v (evI v (1, u.val))))) = 0
  by_cases hv : v ∈ W
  · have e1 := IsPerfectModEll.ideleComponent_proj O v u
    rw [hu0 v hv, IsPerfectModEll.evI_zero] at e1
    rw [← e1, map_one, map_one]; exact Y.one_mem
  obtain ⟨g, hgD, hgI, hg⟩ := phiLoc v (ptV E.K v).max (ptV E.K v).ov (evI v (1, u.val))
  rw [hg, key]
  by_cases hT : ∃ i, ∃ γ : E.Γ, γ • E.y i = v
  · obtain ⟨i, γ, hγ⟩ := hT
    obtain ⟨s, rfl⟩ := E.p_surj γ
    have e2 : IsPerfectModEll.ptK E (ptV E.K v).P (ptV E.K v).max =
        IsPerfectModEll.ptK E ((s : G) • i.1) (WeilDeligneTheory.A.max_smul (E.reps.1 i.1 i.2) _) := by
      rw [IsPerfectModEll.place_of_placePoint_eq, ← IsPerfectModEll.smul_pt, ← IsPerfectModEll.y_eq, hγ]
      exact E.reps.1 i.1 i.2
    obtain ⟨n, hn, e3⟩ := IsPerfectModEll.pt_same E _ _ e2
    let t : Gal E.F := s⁻¹ * ⟨n, hle hn⟩
    have ht : (t : G) • (ptV E.K v).P = i.1 := by
      simp only [t, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, ← e3, inv_smul_smul]
    have hD' : ((t * ⟨g, hle g.2⟩ * t⁻¹ : Gal E.F) : G) ∈ Dec i.1 := by
      change ((t * ⟨g, hle g.2⟩ * t⁻¹ : Gal E.F) : G) • i.1 = i.1
      rw [← ht]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]
      rw [show (g : G) • (ptV E.K v).P = (ptV E.K v).P from hgD]
    have h4 := hD i _ hD' (E.p_one.2 (E.gal.2 t t.2 g g.2))
    rw [hx.conj t _ g.2] at h4
    have h5 := congrArg (fun m => o (E.p t)⁻¹ • m) h4
    simpa [o_smul_smul, o_one_smul] using h5
  · push Not at hT
    exact hW v hv hT _ (hgI (mem_completionUnits_iff_ord.1 ((O.hU u).1 hu v hT)))

end FramedDeformation.GreenbergWiles₄.ContinuousCocycles
end
end
section

open scoped NumberField Pointwise Classical Topology Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField Filter PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GreenbergWiles₄.OrbitSumTerms
open FramedDeformation.GreenbergWiles₄.ContinuousCocycles
variable {l : ℕ} {E : Dat l} {M : Type} [AddCommGroup M] [Module (IntegralGroupRing₂ E.Γ) M]

theorem orbit_R {Γ Y V : Type} [Group Γ] [Fintype Γ] [MulAction Γ Y] [AddCommMonoid V] (w : Y)
    (S : Subgroup Γ) (hS : MulAction.stabilizer Γ w = S) (R : Finset Γ)
    (hR : ∀ γ, ∃! r, r ∈ R ∧ r⁻¹ * γ ∈ S) (F : Y → V) :
    ∑ y ∈ Finset.univ.image (fun γ : Γ => γ • w), F y = ∑ r ∈ R, F (r • w) := by
  have e : Finset.univ.image (fun γ : Γ => γ • w) = R.image (fun γ : Γ => γ • w) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨γ, rfl⟩
      obtain ⟨r, ⟨hr, hs⟩, -⟩ := hR γ
      refine ⟨r, hr, ?_⟩
      have h1 : (r⁻¹ * γ) • w = w := by
        rw [← hS] at hs; exact MulAction.mem_stabilizer_iff.1 hs
      rw [mul_smul, inv_smul_eq_iff] at h1
      exact h1.symm
    · rintro ⟨r, -, rfl⟩; exact ⟨r, rfl⟩
  rw [e, Finset.sum_image]
  intro r hr r' hr' h
  have h1 : (r'⁻¹ * r) ∈ S := by
    rw [← hS, MulAction.mem_stabilizer_iff, mul_smul]
    exact inv_smul_eq_iff.2 h
  exact (hR r).unique ⟨hr, by simp [S.one_mem]⟩ ⟨hr', h1⟩

theorem not_same_of_not_mem_orbits {q : ℕ} (P : Fin q → Ideal Zb) (hm : ∀ i, (P i).IsMaximal) (v : ClassFieldsTheory.Pl E.K)
    (hv : v ∉ Finset.univ.biUnion fun i => Finset.univ.image fun γ : E.Γ => γ • IsPerfectModEll.ptK E (P i) (hm i))
    (i : Fin q) : ¬ Same E.F (P i) (ptV E.K v).P := by
  rintro ⟨s, hs, e⟩
  refine hv (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨E.p ⟨s, hs⟩,
    Finset.mem_univ _, ?_⟩⟩)
  rw [IsPerfectModEll.smul_pt]
  refine Eq.trans ?_ (IsPerfectModEll.place_of_placePoint_eq v)
  exact IsPerfectModEll.pt_congr E _ _ e.symm

theorem w_inj {q : ℕ} (P : Fin q → Ideal Zb) (hm : ∀ i, (P i).IsMaximal)
    (hi : ∀ i j, Same E.F (P i) (P j) → i = j) {i j : Fin q} {γ γ' : E.Γ}
    (e : γ • IsPerfectModEll.ptK E (P i) (hm i) = γ' • IsPerfectModEll.ptK E (P j) (hm j)) : i = j := by
  obtain ⟨s, rfl⟩ := E.p_surj γ
  obtain ⟨s', rfl⟩ := E.p_surj γ'
  rw [IsPerfectModEll.smul_pt, IsPerfectModEll.smul_pt] at e
  obtain ⟨κ, hκ, e2⟩ := IsPerfectModEll.pt_same E _ _ e
  refine hi i j ⟨(s' : G)⁻¹ * κ * s, ?_, ?_⟩
  · exact mul_mem (mul_mem (inv_mem s'.2) (IsPerfectModEll.gal_le hκ)) s.2
  · rw [mul_smul, mul_smul, ← e2, inv_smul_smul]

variable (O : Obj E)

theorem term (hF : O.IsClassFieldData) {N : ℕ} (hl : ∀ m : M, l ^ N • m = 0) (f₀ : GroupRingModuleOfAction O.aX →ₗ[IntegralGroupRing₂ E.Γ] M)
    {P : Ideal Zb} (hP : P.IsMaximal) {φ τ : Gal E.F} {χJ χ u}
    (hc : IsTameCharacterMod O (l ^ N) P hP φ τ χJ χ u) (r : E.Γ) (v) (hv : v ∈ O.U) :
    f₀ (O.Φ (O.pr (r • IsPerfectModEll.ptK E P hP) v)) = (χJ (o r⁻¹ • v)).val • o r • f₀ (O.Φ u) := by
  have hv' : o r⁻¹ • v ∈ O.U := O.U.smul_mem _ hv
  have e2 : O.pr (r • IsPerfectModEll.ptK E P hP) v = o r • O.pr (IsPerfectModEll.ptK E P hP) (o r⁻¹ • v) := by
    rw [hF.projectionSmul₂, o_smul_smul, mul_inv_cancel, o_one_smul]
  obtain ⟨v', e3⟩ := hc.gen _ hv'
  rw [e2, e3, map_smul, map_smul, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul, hl,
    add_zero, smul_comm]

theorem sumB (hF : O.IsClassFieldData) {N q : ℕ} (P : Fin q → Ideal Zb) (hm : ∀ i, (P i).IsMaximal)
    (hi : ∀ i j, Same E.F (P i) (P j) → i = j)
    (hl : ∀ m : M, l ^ N • m = 0) {x : Gal E.F → M} (hx : IsContinuousCocycle x)
    (f₀ : GroupRingModuleOfAction O.aX →ₗ[IntegralGroupRing₂ E.Γ] M) (hf₀ : ∀ n : Gal E.F, E.p n = 1 → x n = f₀ (O.r n))
    (hDK : ∀ (P : E.T) (g : Gal E.F), (g : G) ∈ Dec P.1 → E.p g = 1 → x g = 0)
    (hUnr : ∀ P' : Ideal Zb, P'.IsMaximal → Out E.F E.T P' → (∀ i, ¬ Same E.F (P i) P') →
      ∀ g : Gal E.F, (g : G) ∈ Ine P' → x g = 0)
    (φ τ : Fin q → Gal E.F) (χJ : Fin q → GroupRingModuleOfAction O.aJ →+ ZMod (l ^ N)) (χ : Fin q → TateDataModule O →+ ZMod (l ^ N))
    (u : Fin q → GroupRingModuleOfAction O.aJ) (R : Fin q → Finset E.Γ)
    (hc : ∀ i, IsTameCharacterMod O (l ^ N) (P i) (hm i) (φ i) (τ i) (χJ i) (χ i) (u i))
    (hR : ∀ i γ, ∃! r, r ∈ R i ∧ r⁻¹ * γ ∈ Subgroup.zpowers (E.p (φ i)))
    (v : GroupRingModuleOfAction O.aJ) (hv : v ∈ O.U) :
    f₀ (O.Φ v) = ∑ i, ∑ r ∈ R i, (χJ i (o r⁻¹ • v)).val • o r • f₀ (O.Φ (u i)) := by
  set W : Finset (ClassFieldsTheory.Pl E.K) := Finset.univ.biUnion fun i => Finset.univ.image fun γ : E.Γ =>
    γ • IsPerfectModEll.ptK E (P i) (hm i) with hWdef
  set v₁ := v - ∑ y ∈ W, O.pr y v with hv₁def
  have hv₁ : v₁ ∈ O.U := O.U.sub_mem hv (O.U.sum_mem fun y _ => hF.projection_on_subgroup y v hv)
  have hv₀ : ∀ y ∈ W, O.pr y v₁ = 0 := fun y hy => by
    rw [hv₁def, map_sub, map_sum, Finset.sum_eq_single_of_mem y hy fun y' _ ne => hF.projectionOrthogonal₂ y y' v ne.symm,
      hF.pr_idem, sub_self]
  have hdec := hx.decomp O f₀ hf₀ hDK W (fun y hy hT g hg => hUnr _ (ptV E.K y).max (IsPerfectModEll.out_w hT)
    (not_same_of_not_mem_orbits P hm y hy) g hg) v₁ hv₁ hv₀
  have e1 : f₀ (O.Φ v) = ∑ y ∈ W, f₀ (O.Φ (O.pr y v)) := by
    have : v = v₁ + ∑ y ∈ W, O.pr y v := by rw [hv₁def, sub_add_cancel]
    conv_lhs => rw [this]
    rw [map_add, map_add, hdec, zero_add, map_sum, map_sum]
  rw [e1, hWdef, Finset.sum_biUnion (fun i _ j _ hne => Finset.disjoint_left.2 fun y hy hy' => by
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨γ', -, e⟩ := Finset.mem_image.1 hy'
    exact hne (w_inj P hm hi e).symm)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [orbit_R _ _ (hc i).stab (R i) (hR i)]
  exact Finset.sum_congr rfl fun r _ => term O hF hl f₀ (hm i) (hc i) r v hv

end FramedDeformation.GreenbergWiles₄.OrbitSumTerms
end
end
section

open scoped NumberField Pointwise Classical Topology Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField Filter PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace SelmerToMapsProof
open FramedDeformation.GreenbergWiles₄.ContinuousCocycles FramedDeformation.GreenbergWiles₄.OrbitSumTerms

theorem evalFinsupp_single_one_eq {Λ I D : Type} [CommRing Λ] [AddCommGroup D] [Module Λ D] (c : I) (σ : I → D) :
    evalFinsupp (Finsupp.single c (1 : Λ)) σ = σ c := by
  simp [evalFinsupp]

theorem evalFinsupp_eq_linearCombination {Λ I D : Type} [CommRing Λ] [AddCommGroup D] [Module Λ D] (w : I →₀ Λ) (σ : I → D) :
    evalFinsupp w σ = Finsupp.linearCombination Λ σ w := (Finsupp.linearCombination_apply Λ w).symm

theorem alg_i {Λ ω D B P : Type} [CommRing Λ] [Fintype ω] [AddCommGroup D] [Module Λ D] [Fintype B]
    (S : Finset P) (n : P → ℕ) (A : P → Matrix ω ω Λ) (w : B → ω → Λ) (d : B → D) (j : ω) :
    ∑ r ∈ S, n r • ∑ t, A r j t • ∑ b, w b t • d b = ∑ b, (∑ r ∈ S, n r • (A r *ᵥ w b)) j • d b := by
  have h : ∀ b, (∑ r ∈ S, n r • (A r *ᵥ w b)) j • d b = ∑ r ∈ S, n r • ∑ t, A r j t • w b t • d b := fun b => by
    rw [Finset.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Pi.smul_apply, smul_assoc]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [Finset.smul_sum]

section
variable {Γ Λ ω : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω]
  (a : Γ →* Matrix ω ω Λ) (D : Type) [AddCommGroup D] [Module Λ D]
def evalCoord (j : ω) : MatrixActionModule a D →+ D where
  toFun m := m j
  map_zero' := rfl
  map_add' _ _ := rfl
theorem evalCoord_of_smul (g : Γ) (m : MatrixActionModule a D) (j : ω) : evalCoord a D j (o g • m) = ∑ t, a g j t • m t := by
  rw [MatrixActionModule.smul]; rfl
end

section
variable {l : ℕ} {E : Dat l} (O : Obj E) {Λ ω : Type} [CommRing Λ] [Fintype ω] [DecidableEq ω]
  (a' : E.Γ →* Matrix ω ω Λ) (q k : ℕ)

def IsLinearFormValue (b : GlobalPresentationModule O) (j : ω) : Prop := ∃ w : SelmerCoordinate E.F E.T ω q k →₀ Λ, ∀ (D : Type) [AddCommGroup D] [Module Λ D]
  (x : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] MatrixActionModule a' D) (σ : SelmerCoordinate E.F E.T ω q k → D),
  (∀ g j, x (bd E.p O.r E.c E.T g) j = σ (Sum.inl (g, j))) →
  (∀ v j, x (bb E.p O.r E.c E.T v) j = σ (Sum.inr (Sum.inl (v, j)))) → x b j = evalFinsupp w σ

def LinearFormValueSubmodule : Submodule (IntegralGroupRing₂ E.Γ) (GlobalPresentationModule O) := mkSub
  { carrier := {b | ∀ j, IsLinearFormValue O a' q k b j}
    zero_mem' := fun j => ⟨0, fun D _ _ x σ _ _ => by
      rw [evalFinsupp_eq_linearCombination, map_zero, map_zero]; rfl⟩
    add_mem' := fun {b b'} hb hb' j => by
      obtain ⟨w, hw⟩ := hb j
      obtain ⟨w', hw'⟩ := hb' j
      refine ⟨w + w', fun D _ _ x σ h1 h2 => ?_⟩
      have e1 := hw D x σ h1 h2
      have e2 := hw' D x σ h1 h2
      have e3 : evalFinsupp (w + w') σ = evalFinsupp w σ + evalFinsupp w' σ := by simp only [evalFinsupp_eq_linearCombination, map_add]
      rw [e3, ← e1, ← e2, map_add]; rfl
    neg_mem' := fun {b} hb j => by
      obtain ⟨w, hw⟩ := hb j
      refine ⟨-w, fun D _ _ x σ h1 h2 => ?_⟩
      have e1 := hw D x σ h1 h2
      have e3 : evalFinsupp (-w) σ = -evalFinsupp w σ := by simp only [evalFinsupp_eq_linearCombination, map_neg]
      rw [e3, ← e1, map_neg]; rfl }
  fun g b hb j => by
    choose w hw using hb
    refine ⟨∑ t, a' g j t • w t, fun D _ _ x σ h1 h2 => ?_⟩
    have e0 : evalFinsupp (∑ t, a' g j t • w t) σ = ∑ t, a' g j t • evalFinsupp (w t) σ := by
      simp only [evalFinsupp_eq_linearCombination, map_sum, map_smul]
    rw [e0]
    change evalCoord a' D j (x (o g • b)) = _
    rw [map_smul, evalCoord_of_smul]
    exact Finset.sum_congr rfl fun t _ => by rw [hw t D x σ h1 h2]
end

end SelmerToMapsProof
open SelmerToMapsProof ContinuousCocycles OrbitSumTerms

theorem valuesLinearInGenerators_holds : ValuesLinearInGenerators := by
  intro l E O hF Λ ω _ _ _ a' q k b j
  have hbd : ∀ g, bd E.p O.r E.c E.T g ∈ LinearFormValueSubmodule O a' q k := fun g j =>
    ⟨Finsupp.single (Sum.inl (g, j)) 1, fun D _ _ x σ h1 _ => by
      rw [h1, evalFinsupp_single_one_eq]⟩
  have hV : b ∈ LinearFormValueSubmodule O a' q k := BB.top (LinearFormValueSubmodule O a' q k) (fun y => by
    obtain ⟨n, hn, rfl⟩ := hF.r_surj y
    rw [← bd_ker _ hn]; exact hbd n) hbd (fun s j =>
    ⟨Finsupp.single (Sum.inr (Sum.inl (s, j))) 1, fun D _ _ x σ _ h2 => by
      rw [h2, evalFinsupp_single_one_eq]⟩) b
  exact hV j

set_option maxHeartbeats 2000000 in
theorem selmerToMaps_holds : SelmerToMaps := by
  intro l N E O hF Λ ω _ _ _ a ε a' q k Q e φ τ χJ χ u R h D _ _ σ hσ
  obtain ⟨⟨hmul, hcont, hunr⟩, hdec, hτ⟩ := hσ
  let x : Gal E.F → MatrixActionModule a' D := fun g j => σ (Sum.inl (g, j))
  let α : E.T ⊕ InfinitePlace E.F → MatrixActionModule a' D := fun v j => σ (Sum.inr (Sum.inl (v, j)))
  have hx : IsContinuousCocycle x := ⟨fun g g' => by rw [MatrixActionModule.smul, h.ha]; exact hmul g g', hcont⟩
  have h3 : ∀ j, x (E.c j) = (o (E.p (E.c j)) - 1) • α (Sum.inr j) := fun j => by
    rw [sub1, MatrixActionModule.smul, h.ha]
    exact hdec (Sum.inr j) (E.c j) (Subgroup.mem_zpowers _)
  have hdi : ∀ (P : E.T) (g : Gal E.F), (g : G) ∈ Dec P.1 →
      x g = o (E.p g) • α (Sum.inl P) - α (Sum.inl P) := fun P g hg => by
    rw [MatrixActionModule.smul, h.ha]
    exact hdec (Sum.inl P) g ⟨hg, g.2⟩
  have hDK : ∀ (P : E.T) (g : Gal E.F), (g : G) ∈ Dec P.1 → E.p g = 1 → x g = 0 := fun P g hg hp => by
    rw [hdi P g hg, hp, o_one_smul, sub_self]
  obtain ⟨f₀, hf₀⟩ := hx.lift O
  let f : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] MatrixActionModule a' D :=
    BB.lift (p := E.p) (r := O.r) (c := E.c) (T := E.T) f₀ x α hx.mul hf₀ h3
  have e1 : ∀ g, f (bd E.p O.r E.c E.T g) = x g := BB.lift_bd _ _ _ _ _ _
  have e2 : ∀ s, f (bb E.p O.r E.c E.T s) = α s := BB.lift_apply_framingGenerator _ _ _ _ _ _
  have e3 : ∀ y, f (dm O hF (inJ E.p E.D O.ρ y)) = f₀ (O.Φ y) := fun y => by
    rw [localToPresentation_inclusion]; exact BB.lift_apply_moduleInclusion _ _ _ _ _ _ _
  have e4 : ∀ i g, f (dm O hF (dd E.p E.D O.ρ i g)) = 0 := fun i g => by
    rw [localToPresentation_localCocycle, map_sub, map_smul, e1, e2, sub1, sub_eq_zero]
    exact hdi i g (IsPerfectModEll.D_dec g.2)
  refine ⟨f, fun g j => congrFun (e1 g) j, fun v j => congrFun (e2 v) j, fun c j => ?_⟩
  obtain ⟨y, hy, s, hs, hys⟩ := Submodule.mem_sup.1 (mem_SpU.1 c.2)
  obtain ⟨v, hv, rfl⟩ := hy
  have hs0 : f (dm O hF s) = 0 := by
    have : Submodule.span (IntegralGroupRing₂ E.Γ) {w | ∃ i g, w = dd E.p E.D O.ρ i g} ≤ LinearMap.ker (f ∘ₗ dm O hF) :=
      Submodule.span_le.2 (by rintro _ ⟨i, g, rfl⟩; exact e4 i g)
    exact this hs
  have e5 : f (dm O hF c.1) = f₀ (O.Φ v) := by
    rw [← hys, map_add, map_add, hs0, add_zero, e3]
  have e6 : ∀ i (r : E.Γ), χ i (o r⁻¹ • c) = χJ i (o r⁻¹ • v) := fun i r => by
    refine (h.chi i).chi _ _ ?_
    change o r⁻¹ • (c : LocalPresentationModule O) - inJ E.p E.D O.ρ (o r⁻¹ • v) ∈ _
    rw [map_smul, ← smul_sub, ← hys, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ hs
  have hl : ∀ m : MatrixActionModule a' D, l ^ N • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul Λ, Nat.cast_pow, h.gs.char, zero_smul]
  have key := sumB O hF Q.P h.ok.max h.ok.inj hl hx f₀ hf₀ hDK
    (fun P' a₁ a₂ a₃ g hg => hunr P' a₁ a₂ a₃ g hg) φ τ χJ χ u R h.chi h.hR v hv
  have e7 : ∀ i, f₀ (O.Φ (u i)) = x (τ i) := fun i => by
    obtain ⟨hp, y, hy⟩ := (h.chi i).tau
    rw [hf₀ _ hp, hy, map_add, map_nsmul, hl, add_zero]
  have e9 : f (dm O hF c) = ∑ i, ∑ r ∈ R i, (χ i (o r⁻¹ • c)).val • o r • x (τ i) := by
    refine e5.trans (key.trans ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    rw [e6, e7]
  change evalCoord a' D j (f (dm O hF c)) = _
  rw [e9, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  have e10 := alg_i (R i) (fun r => (χ i (o r⁻¹ • c)).val) (fun r => a' r) (e i)
    (fun b => σ (Sum.inr (Sum.inr (i, b)))) j
  refine Eq.trans ?_ e10
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_nsmul, evalCoord_of_smul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  exact hτ i (τ i) (h.hτ i) t

end FramedDeformation.GreenbergWiles₄

end
end
section

open scoped NumberField Pointwise Classical Topology Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace TameCharacterPowers
variable {l : ℕ} {E : Dat l} (O : Obj E)

theorem pr_eq_nsmul_of_eq_pow (L : ℕ) (w : ClassFieldsTheory.Pl E.K) (v : GroupRingModuleOfAction O.aJ) (z : (FinitePlaceCompletion w)ˣ) (h : evI w (1, v.val) = z ^ L) :
    O.pr w v = L • GroupRingModuleOfAction.mk O.aJ (atI w z).2 := by
  apply GroupRingModuleOfAction.ext
  rw [O.hpr, h, map_pow, Prod.pow_snd, GroupRingModuleOfAction.val_nsmul, GroupRingModuleOfAction.val_mk]

variable {O}
theorem chi_pow (hF : O.IsClassFieldData) {L : ℕ} {P : Ideal Zb} {hP : P.IsMaximal} {φ τ : Gal E.F} {χJ : GroupRingModuleOfAction O.aJ →+ ZMod L}
    {χ : TateDataModule O →+ ZMod L} {u : GroupRingModuleOfAction O.aJ} (ok : IsTameCharacterMod O L P hP φ τ χJ χ u) (γ : E.Γ) (v : GroupRingModuleOfAction O.aJ)
    (z : (FinitePlaceCompletion (γ⁻¹ • IsPerfectModEll.ptK E P hP))ˣ) (h : evI (γ⁻¹ • IsPerfectModEll.ptK E P hP) (1, v.val) = z ^ L) :
    χJ (o γ • v) = 0 := by
  have e := hF.projectionSmul₂ γ (γ⁻¹ • IsPerfectModEll.ptK E P hP) v
  rw [smul_inv_smul, pr_eq_nsmul_of_eq_pow O L _ v z h, smul_comm] at e
  rw [← ok.loc, ← e, map_nsmul]
  simp

theorem openB {L : ℕ} (hL : 0 < L) (B : AddSubgroup (GroupRingModuleOfAction O.aJ)) (W : Finset (ClassFieldsTheory.Pl E.K))
    (hB : ∀ a : GroupRingModuleOfAction O.aJ, (∀ w ∈ W, ∃ z : (FinitePlaceCompletion w)ˣ, evI w (1, a.val) = z ^ L) → a ∈ B) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal E.F, (g : G) ∈ Gal E.K → (g : G) ∈ Gal N →
      ∃ a ∈ O.U, O.r g = O.Φ a ∧ a ∈ B := by
  let Z₀ : Subgroup (IdeleGroup₄ E.K) :=
    { carrier := {a | ArithmeticModuleLemmas.jm E O a ∈ O.U ∧ ArithmeticModuleLemmas.jm E O a ∈ B}
      one_mem' := ⟨O.U.zero_mem, B.zero_mem⟩
      mul_mem' := fun {a b} ha hb => ⟨O.U.add_mem ha.1 hb.1, B.add_mem ha.2 hb.2⟩
      inv_mem' := fun {a} ha => by
        have e : ArithmeticModuleLemmas.jm E O a⁻¹ = -ArithmeticModuleLemmas.jm E O a := GroupRingModuleOfAction.ext rfl
        exact ⟨e ▸ O.U.neg_mem ha.1, e ▸ B.neg_mem ha.2⟩ }
  have ho : IsOpen (Z₀ : Set (IdeleGroup₄ E.K)) := by
    have m1 : ((IdelesUnitOutside₂ ∅ : Subgroup (IdeleGroup₄ E.K)) : Set (IdeleGroup₄ E.K)) ∈ 𝓝 (1 : IdeleGroup₄ E.K) :=
      (isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _)
    have m2 : (⋂ w ∈ W, evI w ⁻¹' (((powMonoidHom L : (FinitePlaceCompletion w)ˣ →* (FinitePlaceCompletion w)ˣ).range : Subgroup (FinitePlaceCompletion w)ˣ) :
        Set (FinitePlaceCompletion w)ˣ)) ∈ 𝓝 (1 : IdeleGroup₄ E.K) :=
      (Filter.biInter_finset_mem W).2 fun w _ => (continuous_ideleComponent₄ w).continuousAt.preimage_mem_nhds
        ((IsPerfectModEll.pow_open w hL).mem_nhds (by rw [map_one]; exact one_mem _))
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (inter_mem m1 m2)
      fun a ha => ⟨ArithmeticModuleLemmas.mem_U O ha.1, hB _ fun w hw => ?_⟩)
    obtain ⟨z, hz⟩ := Set.mem_iInter₂.1 ha.2 w hw
    exact ⟨z, hz.symm⟩
  have ho' : IsOpen ((Z₀ ⊔ (principalIdele₄ E.K).range : Subgroup (IdeleGroup₄ E.K)) : Set (IdeleGroup₄ E.K)) :=
    Subgroup.isOpen_mono le_sup_left ho
  obtain ⟨L', hL', e⟩ := ClassFieldsTheory.classFieldTheory_of_reciprocity.ge E.K _ ho' ((ClassFieldsTheory.openSub _ _ ho').2.2.1 le_sup_right) le_sup_right
  refine ⟨L', hL'.2.1, fun g hK hN => ?_⟩
  obtain ⟨a, ha⟩ := ArithmeticModuleLemmas.phi_surj' (ArithmeticModuleLemmas.noReal E) ⟨g, hK⟩
  obtain ⟨z, hz, _, ⟨u, rfl⟩, e2⟩ := Subgroup.mem_sup.1
    ((e a).2 ((((ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).2.2 L' hL').1 a _ ha).1 hN))
  refine ⟨ArithmeticModuleLemmas.jm E O z, hz.1, GroupRingModuleOfAction.ext ?_, hz.2⟩
  rw [IsPerfectModEll.r_of O g hK, GroupRingModuleOfAction.val_mk, ArithmeticModuleLemmas.val_Φ, ← ha, ← e2, map_mul, (ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).2.1, mul_one]

variable (O) in
theorem inertia_eq_local_unit {P : Ideal Zb} (hP : P.IsMaximal) (h : Out E.F E.T P) (g : Gal E.F) (hg : (g : G) ∈ Ine P) :
    E.p g = 1 ∧ ∃ a ∈ O.U, O.r g = O.Φ a ∧ O.pr (IsPerfectModEll.ptK E P hP) a = a := by
  have hK : (g : G) ∈ Gal E.K := E.unr P hP h ⟨hg, g.2⟩
  let x := ptP E.K E.fd P hP
  have hI : (g : G) ∈ LocalInertiaGroup x.k x.P := ⟨hg, hK⟩
  let σ : x.D := ⟨g, (weil.le x).2 ((weil.le x).1 hI)⟩
  obtain ⟨u, hu⟩ := unit_surj ClassFieldsTheory.classFieldTheory_of_reciprocity.le (phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x) (σ := σ) hI
  have h0 : od u = 0 := by
    rw [← weil.uniq x _ _ (phi_deg (phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x) hu)]
    exact (weil.ker x _ ((weil.le x).1 hI)).1.2 hI
  have h1 : globalArtinMap₂ E.K (atI x.v u) = toAb ⟨g, hK⟩ :=
    (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).2.1 x.v P hP x.ov u _ σ (isLocalIdeleAtFinitePlace_localIdele _ _) hu
  obtain ⟨w₀, u₀, hw, h0, h1, h2⟩ : ∃ (w₀ : ClassFieldsTheory.Pl E.K) (u₀ : (FinitePlaceCompletion w₀)ˣ), w₀ = IsPerfectModEll.ptK E P hP ∧ od u₀ = 0 ∧
    globalArtinMap₂ E.K (atI w₀ u₀) = toAb ⟨g, hK⟩ ∧ ∀ i (γ : E.Γ), γ • E.y i ≠ w₀ :=
    ⟨IsPerfectModEll.ptK E P hP, u, rfl, h0, h1, U.off hP h⟩
  subst hw
  have e1 : O.pr _ (GroupRingModuleOfAction.mk _ (atI _ u₀).2) = GroupRingModuleOfAction.mk _ (atI _ u₀).2 := GroupRingModuleOfAction.ext (by
    rw [O.hpr, GroupRingModuleOfAction.val_mk, IsPerfectModEll.one_at, (isLocalIdeleAtFinitePlace_localIdele _ _).self])
  refine ⟨E.p_one.2 hK, GroupRingModuleOfAction.mk _ (atI _ u₀).2, (O.hU _).2 fun w _ => ?_, GroupRingModuleOfAction.ext ?_, e1⟩
  · rw [GroupRingModuleOfAction.val_mk, IsPerfectModEll.one_at]
    by_cases e : w = IsPerfectModEll.ptK E P hP
    · subst e; rw [(isLocalIdeleAtFinitePlace_localIdele _ _).self]; exact h0
    · rw [(isLocalIdeleAtFinitePlace_localIdele _ _).ne e]; exact one_mem _
  · rw [IsPerfectModEll.r_of O g hK, O.hΦ, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk, IsPerfectModEll.one_at, h1]

theorem pt_ne {P P' : Ideal Zb} (hP : P.IsMaximal) (hP' : P'.IsMaximal) (h : ¬ Same E.F P P') (γ : E.Γ) :
    γ • IsPerfectModEll.ptK E P hP ≠ IsPerfectModEll.ptK E P' hP' := fun e => by
  obtain ⟨s, rfl⟩ := E.p_surj γ
  rw [IsPerfectModEll.smul_pt] at e
  obtain ⟨κ, hκ, e2⟩ := IsPerfectModEll.pt_same E _ _ e
  exact h ⟨κ * s, mul_mem (IsPerfectModEll.gal_le hκ) s.2, by rw [e2, mul_smul]⟩

theorem chi_off (hF : O.IsClassFieldData) {L : ℕ} {P P' : Ideal Zb} {hP : P.IsMaximal} {hP' : P'.IsMaximal}
    {φ τ φ' τ' : Gal E.F} {χJ χJ' : GroupRingModuleOfAction O.aJ →+ ZMod L} {χ χ' : TateDataModule O →+ ZMod L} {u u' : GroupRingModuleOfAction O.aJ}
    (ok : IsTameCharacterMod O L P hP φ τ χJ χ u) (ok' : IsTameCharacterMod O L P' hP' φ' τ' χJ' χ' u') (r : E.Γ)
    (hne : r⁻¹ • IsPerfectModEll.ptK E P hP ≠ IsPerfectModEll.ptK E P' hP') : χJ' (o r⁻¹ • u) = 0 := by
  have hb := hF.projectionSmul₂ r⁻¹ (IsPerfectModEll.ptK E P hP) u
  rw [ok.supp] at hb
  rw [← ok'.loc, hb, hF.projectionOrthogonal₂ _ _ _ hne.symm, map_zero]

theorem chi_on {L : ℕ} {P : Ideal Zb} {hP : P.IsMaximal} {φ τ : Gal E.F} {χJ : GroupRingModuleOfAction O.aJ →+ ZMod L}
    {χ : TateDataModule O →+ ZMod L} {u : GroupRingModuleOfAction O.aJ} (ok : IsTameCharacterMod O L P hP φ τ χJ χ u) (r : E.Γ)
    (hr : r ∈ Subgroup.zpowers (E.p φ)) : χJ (o r⁻¹ • u) = 1 := by
  have h : r⁻¹ ∈ Submonoid.powers (E.p φ) :=
    mem_powers_iff_mem_zpowers.2 (inv_mem hr)
  obtain ⟨n, hn⟩ := h
  rw [← hn]
  have : ∀ n : ℕ, o (E.p φ ^ n) • u ∈ O.U ∧ χJ (o (E.p φ ^ n) • u) = 1 := fun n => by
    induction n with
    | zero => rw [pow_zero, o_one_smul]; exact ⟨ok.mem, ok.one⟩
    | succ n ih =>
      rw [pow_succ', ← o_smul_smul]
      exact ⟨O.U.smul_mem _ ih.1, (ok.inv _ ih.1).trans ih.2⟩
  exact (this n).2

end TameCharacterPowers
end FramedDeformation.GreenbergWiles₄
end
end
section

open scoped NumberField Pointwise Classical Topology Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField Filter PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace CocycleFromMap
open TameCharacterPowers
variable {l N : ℕ} {E : Dat l} {O : Obj E} (hF : O.IsClassFieldData) {Λ ω : Type} [CommRing Λ] [Fintype ω] [DecidableEq ω]
  {a : G → Matrix ω ω Λ} {ε : G → Λ} {a' : E.Γ →* Matrix ω ω Λ} {q k : ℕ} {Q : TaylorWilesPrimes q}
  {e : Fin q → Fin k → ω → Λ} {φ τ : Fin q → Gal E.F} {χJ : Fin q → GroupRingModuleOfAction O.aJ →+ ZMod (l ^ N)}
  {χ : Fin q → TateDataModule O →+ ZMod (l ^ N)} {u : Fin q → GroupRingModuleOfAction O.aJ} {R : Fin q → Finset E.Γ}
  (h : TrSet O N a ε a' Q e φ τ χJ χ u R) (x : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] MatrixActionModule a' Λ) (η : Fin q × Fin k → Λ)
  (hx : ∀ (c : TateDataModule O) j, x (dm O hF c) j = ∑ i, Psi O a' e χ R i c j • η i)

abbrev xv (x : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] MatrixActionModule a' Λ) (b : GlobalPresentationModule O) : ω → Λ := x b

include h in
theorem x_mul (g g' : Gal E.F) : xv x (bd E.p O.r E.c E.T (g * g')) =
    xv x (bd E.p O.r E.c E.T g) + act (a g) (xv x (bd E.p O.r E.c E.T g')) := by
  have e1 := congrArg x (bd_mul (p := E.p) (r := O.r) (c := E.c) (T := E.T) g g')
  rw [map_add, map_smul, MatrixActionModule.smul, h.ha] at e1
  exact e1

theorem act_one' (v : ω → Λ) : act (1 : Matrix ω ω Λ) v = v := by
  funext i; simp [act, Matrix.one_apply]

include h in
theorem x_one : xv x (bd E.p O.r E.c E.T 1) = 0 := by
  have e1 := x_mul h x 1 1
  rw [mul_one] at e1
  have e2 : a ((1 : Gal E.F) : G) = 1 := h.gs.one
  rw [e2, act_one'] at e1
  exact left_eq_add.1 e1

include h in
theorem chi_smul_eq_zero_of_mem_span_dd (c : TateDataModule O) (hc : (c : LocalPresentationModule O) ∈ Submodule.span (IntegralGroupRing₂ E.Γ)
    {w | ∃ i g, w = dd E.p E.D O.ρ i g}) (i : Fin q) (γ : E.Γ) : χ i (o γ • c) = 0 := by
  refine ((h.chi i).chi (o γ • c) 0 ?_).trans (map_zero _)
  rw [map_zero, sub_zero, Submodule.coe_smul]
  exact Submodule.smul_mem _ _ hc

include h hx in
theorem apply_dm_eq_zero_of_mem_span_dd (c : TateDataModule O) (hc : (c : LocalPresentationModule O) ∈ Submodule.span (IntegralGroupRing₂ E.Γ)
    {w | ∃ i g, w = dd E.p E.D O.ρ i g}) : x (dm O hF c) = 0 := by
  funext j
  rw [hx]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : Psi O a' e χ R i c = 0 := Finset.sum_eq_zero fun r _ => by
    rw [chi_smul_eq_zero_of_mem_span_dd h c hc, ZMod.val_zero, zero_smul]
  rw [this, Pi.zero_apply, zero_smul]

include h hx in
theorem x_D (P : E.T) (g : E.D P) : xv x (bd E.p O.r E.c E.T g) =
    act (a' (E.p g)) (xv x (bb E.p O.r E.c E.T (Sum.inl P))) - xv x (bb E.p O.r E.c E.T (Sum.inl P)) := by
  have hm : dd E.p E.D O.ρ P g ∈ Submodule.span (IntegralGroupRing₂ E.Γ) {w | ∃ i g, w = dd E.p E.D O.ρ i g} :=
    Submodule.subset_span ⟨P, g, rfl⟩
  have e1 := apply_dm_eq_zero_of_mem_span_dd hF h x η hx ⟨dd E.p E.D O.ρ P g, mem_SpU.2 (Submodule.mem_sup_right hm)⟩ hm
  rw [localToPresentation_localCocycle, map_sub, map_smul, sub1, sub_eq_zero, MatrixActionModule.smul] at e1
  exact e1

include h in
theorem chi_smul_eq_of_eq_inJ (v : GroupRingModuleOfAction O.aJ) (c : TateDataModule O) (e1 : (c : LocalPresentationModule O) = inJ E.p E.D O.ρ v) (i : Fin q) (γ : E.Γ) :
    χ i (o γ • c) = χJ i (o γ • v) := by
  refine (h.chi i).chi (o γ • c) _ ?_
  rw [Submodule.coe_smul, e1, map_smul, sub_self]
  exact Submodule.zero_mem _

include h hx in
theorem x_U (v : GroupRingModuleOfAction O.aJ) (hv : v ∈ O.U) (j : ω) : x (bX E.p O.r E.c E.T (O.Φ v)) j =
    ∑ i : Fin q × Fin k, (∑ r ∈ R i.1, (χJ i.1 (o r⁻¹ • v)).val • (a' r *ᵥ e i.1 i.2) j) • η i := by
  have hm : inJ E.p E.D O.ρ v ∈ TateDataModule O := mem_SpU.2 (Submodule.mem_sup_left ⟨v, hv, rfl⟩)
  rw [← localToPresentation_inclusion O hF, show inJ E.p E.D O.ρ v = ((⟨_, hm⟩ : TateDataModule O) : LocalPresentationModule O) from rfl, hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Psi, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_congr rfl fun r _ => by rw [chi_smul_eq_of_eq_inJ h v ⟨_, hm⟩ rfl]]

include h hx in
theorem x_zero (v : GroupRingModuleOfAction O.aJ) (hv : v ∈ O.U) (h0 : ∀ i (γ : E.Γ), χJ i (o γ • v) = 0) :
    x (bX E.p O.r E.c E.T (O.Φ v)) = 0 := by
  funext j
  rw [x_U hF h x η hx v hv]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_eq_zero fun r _ => by rw [h0, ZMod.val_zero, zero_smul], zero_smul]

variable (χJ) in
def TameCharacterKernel : AddSubgroup (GroupRingModuleOfAction O.aJ) where
  carrier := {v | ∀ i (γ : E.Γ), χJ i (o γ • v) = 0}
  zero_mem' := fun i γ => by rw [smul_zero, map_zero]
  add_mem' := fun {v w} hv hw i γ => by rw [smul_add, map_add, hv, hw, add_zero]
  neg_mem' := fun {v} hv i γ => by rw [smul_neg, map_neg, hv, neg_zero]

include hF h hx in
theorem x_open : ∃ M : Fld, FiniteDimensional ℚ M ∧ Gal M ≤ Gal E.K ∧
    ∀ g : Gal E.F, (g : G) ∈ Gal M → x (bd E.p O.r E.c E.T g) = 0 := by
  have hL : 0 < l ^ N := pow_pos h.gs.prime.pos N
  let W : Finset (ClassFieldsTheory.Pl E.K) := Finset.univ.biUnion fun i : Fin q => Finset.univ.image fun γ : E.Γ =>
    γ⁻¹ • IsPerfectModEll.ptK E (Q.P i) (h.ok.max i)
  obtain ⟨M, hM, H⟩ := openB (O := O) hL (TameCharacterKernel χJ) W fun v hv i γ => by
    obtain ⟨z, hz⟩ := hv (γ⁻¹ • IsPerfectModEll.ptK E (Q.P i) (h.ok.max i)) (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_image.2 ⟨γ, Finset.mem_univ _, rfl⟩⟩)
    exact chi_pow hF (h.chi i) γ v z hz
  have : FiniteDimensional ℚ E.K := E.fd
  refine ⟨M ⊔ E.K, inferInstance, fun g hg => ?_, fun g hg => ?_⟩
  · rw [Gal_sup] at hg; exact hg.2
  · rw [Gal_sup] at hg
    obtain ⟨v, hv, e1, h0⟩ := H g hg.2 hg.1
    rw [bd_ker _ (E.p_one.2 hg.2), e1]
    exact x_zero hF h x η hx v hv h0

include hF h hx in
theorem apply_bd_eq_zero_of_mem_inertia (P : Ideal Zb) (hP : P.IsMaximal) (hO : Out E.F E.T P) (hQ : ∀ i, ¬ Same E.F (Q.P i) P)
    (g : Gal E.F) (hg : (g : G) ∈ Ine P) : x (bd E.p O.r E.c E.T g) = 0 := by
  obtain ⟨hp, v, hv, e1, hs⟩ := inertia_eq_local_unit O hP hO g hg
  rw [bd_ker _ hp, e1]
  refine x_zero hF h x η hx v hv fun i γ => ?_
  have hb := hF.projectionSmul₂ γ (IsPerfectModEll.ptK E P hP) v
  rw [hs] at hb
  have hne : γ • IsPerfectModEll.ptK E P hP ≠ IsPerfectModEll.ptK E (Q.P i) (h.ok.max i) := fun e2 =>
    pt_ne (h.ok.max i) hP (hQ i) γ⁻¹ (by rw [← e2, inv_smul_smul])
  rw [← (h.chi i).loc, hb, hF.projectionOrthogonal₂ _ _ _ hne.symm, map_zero]

include hF h in
theorem x_c (v : InfinitePlace E.F) (g : Gal E.F) (hg : (g : G) ∈ Subgroup.zpowers (E.c v : G)) :
    xv x (bd E.p O.r E.c E.T g) = act (a g) (xv x (bb E.p O.r E.c E.T (Sum.inr v))) -
      xv x (bb E.p O.r E.c E.T (Sum.inr v)) := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hg
  have hn' : g = E.c v ^ n := Subtype.ext (by rw [Subgroup.coe_zpow]; exact hn.symm)
  have hc : E.c v ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hF.c_sq v
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have : g = 1 := by rw [hn', zpow_mul, hc, one_zpow]
    subst this
    have e2 : a ((1 : Gal E.F) : G) = 1 := h.gs.one
    rw [x_one h x, e2, act_one', sub_self]
  · have : g = E.c v := by rw [hn', zpow_add, zpow_mul, hc, one_zpow, one_mul, zpow_one]
    subst this
    have e1 := congrArg x (bd_c (p := E.p) (r := O.r) (c := E.c) (T := E.T) v)
    rw [map_smul, sub1, MatrixActionModule.smul, h.ha] at e1
    exact e1

end CocycleFromMap
end FramedDeformation.GreenbergWiles₄
end
end
section

open scoped NumberField Pointwise Classical Topology Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField Filter PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace SelmerFromMapsProof
open TameCharacterPowers CocycleFromMap
variable {l N : ℕ} {E : Dat l} {O : Obj E} (hF : O.IsClassFieldData) {Λ ω : Type} [CommRing Λ] [Fintype ω] [DecidableEq ω]
  {a : G → Matrix ω ω Λ} {ε : G → Λ} {a' : E.Γ →* Matrix ω ω Λ} {q k : ℕ} {Q : TaylorWilesPrimes q}
  {e : Fin q → Fin k → ω → Λ} {φ τ : Fin q → Gal E.F} {χJ : Fin q → GroupRingModuleOfAction O.aJ →+ ZMod (l ^ N)}
  {χ : Fin q → TateDataModule O →+ ZMod (l ^ N)} {u : Fin q → GroupRingModuleOfAction O.aJ} {R : Fin q → Finset E.Γ}
  (h : TrSet O N a ε a' Q e φ τ χJ χ u R) (x : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] MatrixActionModule a' Λ) (η : Fin q × Fin k → Λ)
  (hx : ∀ (c : TateDataModule O) j, x (dm O hF c) j = ∑ i, Psi O a' e χ R i c j • η i)

include hF h hx in
theorem x_dec (P : E.T) (g : Gal E.F) (hg : (g : G) ∈ AutomorphyLiftingStatement.loc E.F P.1) : xv x (bd E.p O.r E.c E.T g) =
    act (a g) (xv x (bb E.p O.r E.c E.T (Sum.inl P))) - xv x (bb E.p O.r E.c E.T (Sum.inl P)) := by
  obtain ⟨M, hM, hMK, hM0⟩ := x_open hF h x η hx
  have hPm : P.1.IsMaximal := E.reps.1 P.1 P.2
  have : FiniteDimensional ℚ E.F := E.tr.1
  let y : Pt := ptP E.F E.tr.1 P.1 hPm
  obtain ⟨w, hw, hw'⟩ := WeilDeligneTheory.weil.dense y M hM g ⟨hg.1, g.2⟩
  have wF : w ∈ Gal E.F := ((WeilDeligneTheory.weil.le y).2 hw).2
  let w' : Gal E.F := ⟨w, wF⟩
  have e0 : g = w' * (w'⁻¹ * g) := by group
  have hn : ((w'⁻¹ * g : Gal E.F) : G) ∈ Gal M := hw'
  have h3 := x_D hF h x η hx P ⟨w', hw⟩
  have hp : E.p g = E.p w' := by
    have h1 : E.p (w'⁻¹ * g) = 1 := E.p_one.2 (hMK hn)
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  have e1 := x_mul h x w' (w'⁻¹ * g)
  rw [← e0] at e1
  have e2 : xv x (bd E.p O.r E.c E.T (w'⁻¹ * g)) = 0 := hM0 _ hn
  rw [e2] at e1
  have e3 : act (a w') (0 : ω → Λ) = 0 := by funext i; simp [act]
  rw [e3, add_zero] at e1
  rw [e1, ← h.ha g, hp]
  exact h3

include h in
theorem a_fix (i : Fin q) (b : Fin k) (r : E.Γ) (hr : r ∈ Subgroup.zpowers (E.p (φ i))) :
    a' r *ᵥ e i b = e i b := by
  have hz : r ∈ Submonoid.powers (E.p (φ i)) := mem_powers_iff_mem_zpowers.2 hr
  obtain ⟨n, hn⟩ := hz
  replace hn : E.p (φ i) ^ n = r := hn
  subst hn
  clear hr
  have hmax := h.ok.max i
  have hnf : NumberField E.F := by
    have := h.gs.tr.1
    exact inferInstance
  have hd : (φ i : G) ∈ AutomorphyLiftingStatement.loc E.F (Q.P i) := by
    rw [h.hφ i]
    exact ⟨frob_Dec (h.ok.frob i), (h.ok.frob i).1⟩
  have h1 : a' (E.p (φ i)) *ᵥ e i b = e i b := by rw [h.ha]; exact h.he i b _ hd
  induction n with
  | zero => rw [pow_zero, map_one, Matrix.one_mulVec]
  | succ n ih => rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec, h1, ih]

include h in
theorem val_one' : ((1 : ZMod (l ^ N))).val = 1 := by
  have := h.gs.loc
  have hN : N ≠ 0 := fun e0 => by
    have := h.gs.char
    rw [e0, pow_zero] at this
    exact one_ne_zero this
  exact ZMod.val_one'' (Nat.one_lt_pow hN h.gs.prime.one_lt).ne'

include hF h in
theorem coef_self (i : Fin q) (b : Fin k) (j : ω) :
    ∑ r ∈ R i, (χJ i (o r⁻¹ • u i)).val • (a' r *ᵥ e i b) j = e i b j := by
  obtain ⟨r₀, ⟨hr₀, hz⟩, hu⟩ := h.hR i 1
  have hz' : r₀ ∈ Subgroup.zpowers (E.p (φ i)) := by
    rw [mul_one] at hz; simpa using hz
  rw [Finset.sum_eq_single_of_mem r₀ hr₀ fun r hr ne => ?_]
  · rw [chi_on (h.chi i) r₀ hz', val_one' h, one_smul, a_fix h i b r₀ hz']
  · have hn : r ∉ Subgroup.zpowers (E.p (φ i)) := fun hm =>
      ne (hu r ⟨hr, by rw [mul_one]; exact inv_mem hm⟩)
    rw [chi_off hF (h.chi i) (h.chi i) r fun e1 => hn ?_, ZMod.val_zero, zero_smul]
    have : r⁻¹ ∈ MulAction.stabilizer E.Γ (IsPerfectModEll.ptK E (Q.P i) (h.ok.max i)) := e1
    rw [(h.chi i).stab] at this
    simpa using this

include hF h in
theorem coef_ne (i i' : Fin q) (hne : i' ≠ i) (r : E.Γ) : χJ i' (o r⁻¹ • u i) = 0 :=
  chi_off hF (h.chi i) (h.chi i') r (pt_ne _ _ (fun hs => hne (h.ok.inj _ _ hs).symm) _)

include hF h hx in
theorem x_tau (i : Fin q) (g : Gal E.F) (hg : (g : G) = Q.τ i) (j : ω) :
    x (bd E.p O.r E.c E.T g) j = ∑ b, e i b j • η (i, b) := by
  have e0 : g = τ i := Subtype.ext (hg.trans (h.hτ i).symm)
  subst e0
  obtain ⟨hp, y, hy⟩ := (h.chi i).tau
  have hL : ∀ v : MatrixActionModule a' Λ, l ^ N • v = 0 := fun v => by
    funext j
    change l ^ N • v j = 0
    rw [nsmul_eq_mul, Nat.cast_pow, h.gs.char, zero_mul]
  rw [bd_ker _ hp, hy, map_add, map_add, map_nsmul, map_nsmul, hL, add_zero, x_U hF h x η hx _ (h.chi i).mem,
    Fintype.sum_prod_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun i' _ hne => ?_]
  · exact Finset.sum_congr rfl fun b _ => by rw [coef_self hF h i b j]
  · refine Finset.sum_eq_zero fun b _ => ?_
    simp only
    rw [Finset.sum_eq_zero fun r _ => by rw [coef_ne hF h i i' hne, ZMod.val_zero, zero_smul], zero_smul]

end SelmerFromMapsProof

theorem selmerFromMaps_holds : SelmerFromMaps := by
  intro l N E O hF Λ ω _ _ _ a ε a' q k Q e φ τ χJ χ u R h x σ h1 h2 h3
  open TameCharacterPowers CocycleFromMap SelmerFromMapsProof in
  have hv : ∀ g, (fun j => σ (Sum.inl (g, j))) = xv x (bd E.p O.r E.c E.T g) := fun g =>
    funext fun j => (h1 g j).symm
  have hb : ∀ s, (fun j => σ (Sum.inr (Sum.inl (s, j)))) = xv x (bb E.p O.r E.c E.T s) := fun s =>
    funext fun j => (h2 s j).symm
  have hx := h3
  let η : Fin q × Fin k → Λ := fun i => σ (Sum.inr (Sum.inr i))
  refine ⟨⟨fun g g' => ?_, ?_, fun P hP hO hQ g hg => ?_⟩, fun v g hg => ?_, fun i g hg j => ?_⟩
  · simp only [hv]; exact x_mul h x g g'
  · obtain ⟨M, hM, -, H⟩ := x_open hF h x η hx
    exact ⟨M, hM, fun g hg => by simp only [hv]; exact H g hg⟩
  · simp only [hv]; exact apply_bd_eq_zero_of_mem_inertia hF h x η hx P hP hO hQ g hg
  · simp only [hv, hb]
    rcases v with P | v
    · exact x_dec hF h x η hx P g hg
    · exact x_c hF h x v g hg
  · rw [← h1]
    exact x_tau hF h x η hx i g hg j

end FramedDeformation.GreenbergWiles₄

end
end
