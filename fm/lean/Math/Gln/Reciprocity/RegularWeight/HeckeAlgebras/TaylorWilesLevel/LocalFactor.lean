import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.Congruence
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

noncomputable section
namespace FramedDeformation.LocalFactorTranslation

section
variable {Γ : Type} [Group Γ]
theorem mem_cap_iff_conj_mem {V W : Subgroup Γ} {g : Γ} {x : V} : x ∈ TameTaylorWilesSystems.cap V W g ↔ g⁻¹ * x * g ∈ W := by
  simp only [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨y, hy, e⟩ => by rw [← e]; simpa [mul_assoc] using hy, fun h => ⟨_, h, by simp [mul_assoc]⟩⟩
end

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ} {Γ : Type} [Group Γ]

def trGl (i : TameTaylorWilesSystems.Gv v a →* Γ) (A ι : Type) [CommRing A] : Representation A (TameTaylorWilesSystems.Gv v a) (Γ → ι → A) where
  toFun h := { toFun := fun f x => f (x * i h), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_assoc]

theorem rightTranslation_apply₄ (i : TameTaylorWilesSystems.Gv v a →* Γ) {A ι : Type} [CommRing A] (h : TameTaylorWilesSystems.Gv v a) (f : Γ → ι → A) (x : Γ) :
    trGl i A ι h f x = f (x * i h) := rfl

def KernelLevelForms {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (Δ U : Subgroup Γ) (p : Γ →* TameTaylorWilesSystems.Gv v a)
    (τ : Γ → Matrix ι ι A) : Submodule A (Γ → ι → A) where
  carrier := {F | (∀ δ ∈ Δ, ∀ x, F (δ * x) = F x) ∧ ∀ u ∈ U, p u = 1 → ∀ x, τ u *ᵥ F (x * u) = F x}
  add_mem' := fun {f g} h h' => ⟨fun δ d x => by simp [h.1 δ d, h'.1 δ d], fun u d e x => by
    simp [Matrix.mulVec_add, h.2 u d e, h'.2 u d e]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ => by simp⟩
  smul_mem' := fun c f h => ⟨fun δ d x => by simp [h.1 δ d], fun u d e x => by
    simp [Matrix.mulVec_smul, h.2 u d e]⟩

theorem heckeOp_trivial_char_eq_doubleCosetOp {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (TameTaylorWilesSystems.Gv v a) M)
    (J : Subgroup (TameTaylorWilesSystems.Gv v a)) (d : TameTaylorWilesSystems.Gv v a) : TameTaylorWilesSystems.hkR ρ J J 1 d = NormFunctor.hkG ρ J J d := by
  unfold TameTaylorWilesSystems.hkR NormFunctor.hkG
  exact finsum_congr fun c => by simp

theorem iso_fix {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (TameTaylorWilesSystems.Gv v a) M)
    (J : Subgroup (TameTaylorWilesSystems.Gv v a)) {m : M} : m ∈ TameTaylorWilesSystems.Iso ρ J 1 ↔ m ∈ NormFunctor.fixedVectors₂ ρ J := by
  rw [TameTaylorWilesSystems.IwahoriCharacters.mem_Iso ρ, NormFunctor.HeckeFixedSubmoduleBasics.mem_fixedVectors_iff₂ ρ]; simp

structure LocalLevelFactor (i : TameTaylorWilesSystems.Gv v a →* Γ) (p : Γ →* TameTaylorWilesSystems.Gv v a) (U : Subgroup Γ) (Kl : Subgroup (TameTaylorWilesSystems.Gv v a)) : Prop where
  pi : ∀ h, p (i h) = h
  cm : ∀ g h, p g = 1 → Commute g (i h)
  iK : ∀ k ∈ Kl, i k ∈ U
  pK : ∀ u ∈ U, p u ∈ Kl

variable {i : TameTaylorWilesSystems.Gv v a →* Γ} {p : Γ →* TameTaylorWilesSystems.Gv v a} {U : Subgroup Γ} {Kl : Subgroup (TameTaylorWilesSystems.Gv v a)}
  (hL : LocalLevelFactor i p U Kl)
include hL

theorem p_rest (u : Γ) : p ((i (p u))⁻¹ * u) = 1 := by
  rw [map_mul, map_inv, hL.pi, inv_mul_cancel]

theorem i_cap (d k : TameTaylorWilesSystems.Gv v a) : (i d)⁻¹ * i k * i d ∈ U ↔ d⁻¹ * k * d ∈ Kl := by
  rw [← map_inv, ← map_mul, ← map_mul]
  refine ⟨fun h => ?_, fun h => hL.iK _ h⟩
  have := hL.pK _ h
  rwa [hL.pi] at this

theorem ker_cap {u : Γ} (hu : u ∈ U) (h1 : p u = 1) (d : TameTaylorWilesSystems.Gv v a) : (i d)⁻¹ * u * i d ∈ U := by
  rw [mul_assoc, (hL.cm u d h1).eq, ← mul_assoc, inv_mul_cancel, one_mul]; exact hu

theorem rest_mem {u : Γ} (hu : u ∈ U) : (i (p u))⁻¹ * u ∈ U :=
  U.mul_mem (U.inv_mem (hL.iK _ (hL.pK u hu))) hu

section forms
variable {Δ : Subgroup Γ} {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] {τ : Γ → Matrix ι ι A}
  (hrep : TameTaylorWilesSystems.RepOn U τ) (hinv : ∀ g h, τ (g * i h) = τ g)
include hrep hinv

theorem tau_i (h : TameTaylorWilesSystems.Gv v a) : τ (i h) = 1 := by rw [← one_mul (i h), hinv, hrep.1]

theorem tau_rest (u : Γ) : τ u = τ ((i (p u))⁻¹ * u) := by
  have hu_eq : u = i (p u) * ((i (p u))⁻¹ * u) := by group
  conv_lhs => rw [hu_eq, ← (hL.cm _ (p u) (p_rest hL u)).eq]
  exact hinv _ _

theorem translate_mem_kernelLevelForms {F : Γ → ι → A} (hF : F ∈ KernelLevelForms Δ U p τ) (h : TameTaylorWilesSystems.Gv v a) : trGl i A ι h F ∈ KernelLevelForms Δ U p τ := by
  refine ⟨fun δ hδ x => ?_, fun u hu hp x => ?_⟩
  · simp only [rightTranslation_apply₄]; rw [mul_assoc]; exact hF.1 δ hδ _
  · simp only [rightTranslation_apply₄]
    rw [mul_assoc, (hL.cm u h hp).eq, ← mul_assoc]
    exact hF.2 u hu hp _

theorem mem_forms_of_kernelLevelForms_of_isotypic {F : Γ → ι → A} (hF : F ∈ KernelLevelForms Δ U p τ) (hI : F ∈ TameTaylorWilesSystems.Iso (trGl i A ι) Kl 1) : F ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ := by
  refine ⟨hF.1, fun u hu x => ?_⟩
  have e2 : x * u = (x * i (p u)) * ((i (p u))⁻¹ * u) := by group
  rw [tau_rest hL hrep hinv u, e2, hF.2 _ (rest_mem hL hu) (p_rest hL u)]
  have := (TameTaylorWilesSystems.IwahoriCharacters.mem_Iso (trGl i A ι)).1 hI (p u) (hL.pK u hu)
  have := congrFun this x
  simpa [rightTranslation_apply₄] using this

variable {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ)
include hf

theorem form_mem_kerC : f ∈ KernelLevelForms Δ U p τ := ⟨hf.1, fun u hu _ x => hf.2 u hu x⟩

theorem f_inv {h : TameTaylorWilesSystems.Gv v a} (hh : h ∈ Kl) (y : Γ) : f (y * i h) = f y := by
  have e := hf.2 _ (hL.iK h hh) y
  rwa [tau_i hL hrep hinv, Matrix.one_mulVec] at e

theorem form_mem_isotypic_localLevel : f ∈ TameTaylorWilesSystems.Iso (trGl i A ι) Kl 1 := by
  refine (TameTaylorWilesSystems.IwahoriCharacters.mem_Iso (trGl i A ι)).2 fun u hu => ?_
  funext x
  simp [rightTranslation_apply₄, f_inv hL hrep hinv hf hu]

theorem sh_eq {u : Γ} (hu : u ∈ U) (d : TameTaylorWilesSystems.Gv v a) :
    TameTaylorWilesSystems.sh τ u (i d) f = trGl i A ι (p u * d) f := by
  have hc : ∀ h, Commute ((i (p u))⁻¹ * u) (i h) := fun h => hL.cm _ h (p_rest hL u)
  have hu_eq : u = i (p u) * ((i (p u))⁻¹ * u) := by group
  funext x
  show τ u *ᵥ f (x * u * i d) = f (x * i (p u * d))
  have e2 : x * u * i d = (x * i (p u * d)) * ((i (p u))⁻¹ * u) := by
    have key : ∀ (k : TameTaylorWilesSystems.Gv v a) (w y : Γ), y = i k * w → Commute w (i d) →
        x * y * i d = x * i (k * d) * w := by
      rintro k w y rfl hw
      rw [map_mul]; simp only [mul_assoc]; rw [hw.eq]
    exact key _ _ _ hu_eq (hc d)
  rw [tau_rest hL hrep hinv u, e2]
  exact hf.2 _ (rest_mem hL hu) _

theorem tr_congr {d k : TameTaylorWilesSystems.Gv v a} {u : Γ} (h : (i d)⁻¹ * ((i k)⁻¹ * u) * i d ∈ U) :
    trGl i A ι (p u * d) f = trGl i A ι (k * d) f := by
  have hm := hL.pK _ h
  simp only [map_mul, map_inv, hL.pi] at hm
  funext x
  show f (x * i (p u * d)) = f (x * i (k * d))
  have e : p u * d = (k * d) * (d⁻¹ * (k⁻¹ * p u) * d) := by group
  rw [e, map_mul, ← mul_assoc, f_inv hL hrep hinv hf hm]

theorem tr_pres {h : TameTaylorWilesSystems.Gv v a} (hn : ∀ k ∈ Kl, h⁻¹ * k * h ∈ Kl) : trGl i A ι h f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ := by
  refine mem_forms_of_kernelLevelForms_of_isotypic hL hrep hinv (translate_mem_kernelLevelForms hL hrep hinv (form_mem_kerC hL hrep hinv hf) h) ?_
  refine (TameTaylorWilesSystems.IwahoriCharacters.mem_Iso (trGl i A ι)).2 fun k hk => ?_
  funext x
  simp only [rightTranslation_apply₄, Pi.one_apply, one_smul]
  have e : x * i k * i h = x * i h * i (h⁻¹ * k * h) := by
    simp only [map_mul, map_inv]; group
  rw [e, f_inv hL hrep hinv hf (hn k hk)]
end forms

end FramedDeformation.LocalFactorTranslation
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

noncomputable section
namespace FramedDeformation.LocalFactorHecke
open FramedDeformation.LocalFactorTranslation

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ} {Γ : Type} [Group Γ]
  {i : TameTaylorWilesSystems.Gv v a →* Γ} {p : Γ →* TameTaylorWilesSystems.Gv v a} {U : Subgroup Γ} {Kl : Subgroup (TameTaylorWilesSystems.Gv v a)}
  (hL : LocalLevelFactor i p U Kl)
include hL

section cosets
variable (d : TameTaylorWilesSystems.Gv v a)

def localToGlobalCosetMap : Kl ⧸ TameTaylorWilesSystems.cap Kl Kl d → U ⧸ TameTaylorWilesSystems.cap U U (i d) :=
  fun c => QuotientGroup.mk ⟨i (c.out : TameTaylorWilesSystems.Gv v a), hL.iK _ c.out.2⟩

theorem mem_cap_image_iff_mem_cap_local (x y : Kl) : ((⟨i x, hL.iK _ x.2⟩ : U)⁻¹ * ⟨i y, hL.iK _ y.2⟩ ∈
    TameTaylorWilesSystems.cap U U (i d)) ↔ x⁻¹ * y ∈ TameTaylorWilesSystems.cap Kl Kl d := by
  rw [mem_cap_iff_conj_mem, mem_cap_iff_conj_mem]
  have := i_cap hL d ((x : TameTaylorWilesSystems.Gv v a)⁻¹ * y)
  simpa [map_mul, map_inv, mul_assoc] using this

theorem localToGlobalCosetMap_mk (x : Kl) : localToGlobalCosetMap hL d (QuotientGroup.mk x) = QuotientGroup.mk ⟨i x, hL.iK _ x.2⟩ :=
  QuotientGroup.eq.mpr ((mem_cap_image_iff_mem_cap_local hL d _ _).mpr (QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk x))))

theorem localToGlobalCosetMap_bijective : Function.Bijective (localToGlobalCosetMap hL d) := by
  refine ⟨fun c1 c2 h => ?_, fun c' => ?_⟩
  · rw [← QuotientGroup.out_eq' c1, ← QuotientGroup.out_eq' c2]
    exact QuotientGroup.eq.mpr ((mem_cap_image_iff_mem_cap_local hL d _ _).mp (QuotientGroup.eq.mp h))
  · induction c' using QuotientGroup.induction_on with
    | H u =>
      refine ⟨QuotientGroup.mk ⟨p u, hL.pK _ u.2⟩, ?_⟩
      rw [localToGlobalCosetMap_mk]
      refine QuotientGroup.eq.mpr ?_
      rw [mem_cap_iff_conj_mem]
      simpa using ker_cap hL (rest_mem hL u.2) (p_rest hL (u : Γ)) d
end cosets

section main
variable {Δ : Subgroup Γ} {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] {τ : Γ → Matrix ι ι A}
  (hrep : TameTaylorWilesSystems.RepOn U τ) (hinv : ∀ g h, τ (g * i h) = τ g) {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ)
include hrep hinv hf

theorem hk_eq (d : TameTaylorWilesSystems.Gv v a) [hfin : Finite (Kl ⧸ TameTaylorWilesSystems.cap Kl Kl d)] :
    TameTaylorWilesSystems.hk U U τ (i d) f = TameTaylorWilesSystems.hkR (trGl i A ι) Kl Kl 1 d f := by
  let e := Equiv.ofBijective _ (localToGlobalCosetMap_bijective hL d)
  have := Fintype.ofFinite (Kl ⧸ TameTaylorWilesSystems.cap Kl Kl d)
  have : Finite (U ⧸ TameTaylorWilesSystems.cap U U (i d)) := Finite.of_equiv _ e
  have := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U U (i d))
  simp only [TameTaylorWilesSystems.hk, TameTaylorWilesSystems.hkR]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply,
    ← e.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Pi.one_apply, one_smul]
  rw [sh_eq hL hrep hinv hf (e c).out.2 d]
  apply tr_congr hL hrep hinv hf
  have h1 : (QuotientGroup.mk (e c).out : U ⧸ TameTaylorWilesSystems.cap U U (i d)) =
      QuotientGroup.mk ⟨i (c.out : TameTaylorWilesSystems.Gv v a), hL.iK _ c.out.2⟩ := QuotientGroup.out_eq' _
  have h2 := QuotientGroup.eq.mp h1.symm
  rw [mem_cap_iff_conj_mem] at h2
  simpa [mul_assoc] using h2

theorem localHeckeOp_mem_forms (d : TameTaylorWilesSystems.Gv v a) [hfin : Finite (Kl ⧸ TameTaylorWilesSystems.cap Kl Kl d)] :
    TameTaylorWilesSystems.hkR (trGl i A ι) Kl Kl 1 d f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ := by
  refine mem_forms_of_kernelLevelForms_of_isotypic hL hrep hinv ?_ ?_
  · exact TameTaylorWilesSystems.HeckeOperatorCongruence.heckeOp_mem_invariantSubmodule (trGl i A ι) 1 d (KernelLevelForms Δ U p τ) (fun h F hF => translate_mem_kernelLevelForms hL hrep hinv hF h) (form_mem_kerC hL hrep hinv hf)
  · rw [iso_fix, heckeOp_trivial_char_eq_doubleCosetOp]
    exact NormFunctor.HeckeFixedSubmoduleBasics.heckeOperator_mem_fixedVectors (trGl i A ι) ((iso_fix _ _).1 (form_mem_isotypic_localLevel hL hrep hinv hf))

theorem hk_local_mem_Fm (d : TameTaylorWilesSystems.Gv v a) [hfin : Finite (Kl ⧸ TameTaylorWilesSystems.cap Kl Kl d)] : TameTaylorWilesSystems.hk U U τ (i d) f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ := by
  rw [hk_eq hL hrep hinv hf d]; exact localHeckeOp_mem_forms hL hrep hinv hf d
end main
end FramedDeformation.LocalFactorHecke
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx uniformiserDiagonal₂ diagonalPowerOnSet)
open NormFunctor.HeckeFixedSubmoduleBasics NormFunctor.HeckeCompositionNormalizer

noncomputable section
namespace FramedDeformation.IwahoriPowerDiagonalHecke

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}

theorem finite_iwahoriPowerSubgroup_quotient_cap (g : Gv v m) : Finite (NormFunctor.IwahoriPowerSubgroup v m M ⧸ TameTaylorWilesSystems.cap (NormFunctor.IwahoriPowerSubgroup v m M) (NormFunctor.IwahoriPowerSubgroup v m M) g) :=
  loc_fin (iwahoriPowerSubgroup_le_iwahori₂.trans iwahori_le_maximalCompact₃) le_rfl g

theorem iwahoriPowerSubgroup_le_maximalCompact₂ : NormFunctor.IwahoriPowerSubgroup v m M ≤ Kx v m := iwahoriPowerSubgroup_le_iwahori₂.trans iwahori_le_maximalCompact₃

theorem normalizes_iwahoriPowerSubgroup_of_mem_iwahori {d : Gv v m} (hd : d ∈ IwahoriSubgroup₃ v m) : NormalisesSubgroup (NormFunctor.IwahoriPowerSubgroup v m M) d :=
  ⟨fun u hu => by
      have := conj_mem_iwahoriPowerSubgroup_of_mem_iwahori (M := M) ((IwahoriSubgroup₃ v m).inv_mem hd) hu
      simpa using this,
    fun u hu => conj_mem_iwahoriPowerSubgroup_of_mem_iwahori hd hu⟩

theorem exists_iwahoriPower_doubleCoset_reps {ϖ : (Fv v)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {a : Fin m → ℤ} (ha : Antitone a) :
    ∃ X : Finset (Gv v m), IsHeckeCosetRepresentatives₂ (NormFunctor.IwahoriPowerSubgroup v m M) (NormFunctor.IwahoriPowerSubgroup v m M) (uniformiserDiagonal₂ ϖ a) X ∧
      ∀ x ∈ X, x ∈ (TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (Gv v m)) :=
  reps_in integralUnipotent_le_iwahoriPowerSubgroup (finite_iwahoriPowerSubgroup_quotient_cap _) fun u hu => exists_unipotent_dia_conj_mem_iwahoriPower (M := M) hϖ ha hu

theorem hecke_diag_mul_eq_add {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T (Gv v m) N)
    {ϖ : (Fv v)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {a b : Fin m → ℤ} (ha : Antitone a) (hb : Antitone b)
    {x : N} (hx : x ∈ NormFunctor.fixedVectors₂ ρ (NormFunctor.IwahoriPowerSubgroup v m M)) :
    NormFunctor.hkG ρ (NormFunctor.IwahoriPowerSubgroup v m M) (NormFunctor.IwahoriPowerSubgroup v m M) (uniformiserDiagonal₂ ϖ a) (NormFunctor.hkG ρ (NormFunctor.IwahoriPowerSubgroup v m M) (NormFunctor.IwahoriPowerSubgroup v m M) (uniformiserDiagonal₂ ϖ b) x) =
      NormFunctor.hkG ρ (NormFunctor.IwahoriPowerSubgroup v m M) (NormFunctor.IwahoriPowerSubgroup v m M) (uniformiserDiagonal₂ ϖ (a + b)) x := by
  obtain ⟨X1, hX1, hN1⟩ := exists_iwahoriPower_doubleCoset_reps (M := M) hϖ ha
  obtain ⟨X2, hX2, hN2⟩ := exists_iwahoriPower_doubleCoset_reps (M := M) hϖ hb
  rw [TameTaylorWilesSystems.IntegralUnitriangular₂.dia_add_eq_mul]
  refine heckeOperator_comp_eq_mul ρ integralUnipotent_le_iwahoriPowerSubgroup (fun n hn => TameTaylorWilesSystems.DoubleCosetRepresentatives₅.conj_mem_unitriangular_of_antitone hϖ ha hn) (fun n hn => TameTaylorWilesSystems.DoubleCosetRepresentatives₅.conj_mem_unitriangular_of_antitone hϖ hb hn) ?_
    hX1 hX2 hN1 hN2 hx
  intro n hn h
  rw [← TameTaylorWilesSystems.IntegralUnitriangular₂.dia_add_eq_mul] at h ⊢
  exact TameTaylorWilesSystems.DoubleCosetRepresentatives₅.conj_Nn TameTaylorWilesSystems.finIdx ϖ (a + b) hn (iwahoriPowerSubgroup_le_iwahori₂ h)

def indicatorExponent₂ (S : Finset (Fin m)) : Fin m → ℤ := fun i => if i ∈ S then 1 else 0

theorem diagonalPowerOnSet_eq_dia_indicatorExponent (ϖ : (Fv v)ˣ) (S : Finset (Fin m)) : diagonalPowerOnSet ϖ S = uniformiserDiagonal₂ ϖ (indicatorExponent₂ S) := rfl

theorem ex_anti (k : ℕ) : Antitone (indicatorExponent₂ (TameTaylorWilesSystems.firstS m k)) := by
  intro i j hij
  simp only [indicatorExponent₂, TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and]
  have : i.val ≤ j.val := hij
  split_ifs <;> omega

theorem u_comm {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T (Gv v m) N)
    {ϖ : (Fv v)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (k k' : ℕ) {x : N} (hx : x ∈ NormFunctor.fixedVectors₂ ρ (NormFunctor.IwahoriPowerSubgroup v m M)) :
    NormFunctor.hkG ρ (NormFunctor.IwahoriPowerSubgroup v m M) (NormFunctor.IwahoriPowerSubgroup v m M) (diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k))
        (NormFunctor.hkG ρ (NormFunctor.IwahoriPowerSubgroup v m M) (NormFunctor.IwahoriPowerSubgroup v m M) (diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k')) x) =
      NormFunctor.hkG ρ (NormFunctor.IwahoriPowerSubgroup v m M) (NormFunctor.IwahoriPowerSubgroup v m M) (diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k'))
        (NormFunctor.hkG ρ (NormFunctor.IwahoriPowerSubgroup v m M) (NormFunctor.IwahoriPowerSubgroup v m M) (diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m k)) x) := by
  simp only [diagonalPowerOnSet_eq_dia_indicatorExponent]
  rw [hecke_diag_mul_eq_add ρ hϖ (ex_anti k) (ex_anti k') hx, hecke_diag_mul_eq_add ρ hϖ (ex_anti k') (ex_anti k) hx, add_comm]

theorem diagonalPower_mul_comm (ϖ u : (Fv v)ˣ) (n n' : Fin m → ℤ) : uniformiserDiagonal₂ u n * uniformiserDiagonal₂ ϖ n' = uniformiserDiagonal₂ ϖ n' * uniformiserDiagonal₂ u n := by
  refine Units.ext ?_
  show Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; exact mul_comm _ _

theorem d_comm {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T (Gv v m) N)
    {u : (Fv v)ˣ} (hu : Valued.v (u : Fv v) = 1) (l : Fin m) (ϖ : (Fv v)ˣ) (S : Finset (Fin m))
    {x : N} (hx : x ∈ NormFunctor.fixedVectors₂ ρ (NormFunctor.IwahoriPowerSubgroup v m M)) :
    ρ (NormFunctor.diagonalUnitAt u l) (NormFunctor.hkG ρ (NormFunctor.IwahoriPowerSubgroup v m M) (NormFunctor.IwahoriPowerSubgroup v m M) (diagonalPowerOnSet ϖ S) x) =
      NormFunctor.hkG ρ (NormFunctor.IwahoriPowerSubgroup v m M) (NormFunctor.IwahoriPowerSubgroup v m M) (diagonalPowerOnSet ϖ S) (ρ (NormFunctor.diagonalUnitAt u l) x) := by
  have hd : NormFunctor.diagonalUnitAt u l ∈ IwahoriSubgroup₃ v m := by
    show uniformiserDiagonal₂ u (indicatorExponent₂ {l}) ∈ IwahoriSubgroup₃ v m
    exact diagonal_unit_zpow_mem_iwahori hu _
  rw [apply_heckeOperator_of_normalisesSubgroup ρ (normalizes_iwahoriPowerSubgroup_of_mem_iwahori hd) (finite_iwahoriPowerSubgroup_quotient_cap _) hx, heckeOperator_apply_of_normalisesSubgroup ρ (normalizes_iwahoriPowerSubgroup_of_mem_iwahori hd) (finite_iwahoriPowerSubgroup_quotient_cap _) hx]
  show NormFunctor.hkG ρ _ _ (uniformiserDiagonal₂ u (indicatorExponent₂ {l}) * uniformiserDiagonal₂ ϖ (indicatorExponent₂ S)) x = NormFunctor.hkG ρ _ _ (uniformiserDiagonal₂ ϖ (indicatorExponent₂ S) * uniformiserDiagonal₂ u (indicatorExponent₂ {l})) x
  rw [diagonalPower_mul_comm]
end FramedDeformation.IwahoriPowerDiagonalHecke
end
end
