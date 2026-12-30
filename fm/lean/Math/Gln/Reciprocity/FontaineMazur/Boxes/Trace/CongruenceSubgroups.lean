import Gln.Reciprocity.FontaineMazur.Boxes.Defs

noncomputable section

open NumberField

namespace FontaineMazurTheory.Boxes

namespace Completion

variable (B : Base)

theorem not_isUnit_ϖ : ¬IsUnit B.ϖ := fun h => by
  obtain ⟨a, ha⟩ := h.exists_right_inv
  have small (w : InfinitePlace B.E) : w a < 1 := by
    have : w B.ϖ * w a = 1 := by rw [← map_mul]; simpa using congrArg (fun x : 𝓞 B.E => w x) ha
    nlinarith [B.two_le w]
  exact (small (Classical.arbitrary _)).not_ge
    (InfinitePlace.one_le_of_lt_one (right_ne_zero_of_mul_eq_one ha) fun z _ => small z)

theorem algebraMap_injective : Function.Injective (algebraMap (𝓞 B.E) B.Adic) := by
  refine (injective_iff_map_eq_zero _).2 fun a h => by_contra fun ne => ?_
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit (not_isUnit_ϖ B) ne
  exact hn (B.gen_pow_dvd_iff.1 (h ▸ dvd_zero _))

theorem gen_ne_zero : B.gen ≠ 0 := (map_ne_zero_iff _ (algebraMap_injective B)).2 B.ϖ_ne_zero

theorem not_isUnit_gen : ¬IsUnit B.gen := fun h =>
  not_isUnit_ϖ B (isUnit_of_dvd_one (by simpa using B.gen_pow_dvd_iff (n := 1) (a := 1) |>.1 (h.pow 1).dvd))

variable {B}

theorem exists_dvd_gen_pow {a : B.Adic} (h : a ≠ 0) : ∃ n : ℕ, a ∣ B.gen ^ n := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B.Adic
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible h hπ
  refine ⟨n, hn.dvd.trans (pow_dvd_pow_of_dvd ?_ n)⟩
  rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq]
  exact not_isUnit_gen B

theorem exists_forall_dvd {ι : Type} [Nonempty ι] (f : ι → B.Adic) : ∃ x, ∀ y, f x ∣ f y :=
  ⟨Function.argmin fun x => IsDiscreteValuationRing.addVal _ (f x), fun y =>
    IsDiscreteValuationRing.addVal_le_iff_dvd.1
      (Function.argmin_le (fun x => IsDiscreteValuationRing.addVal _ (f x)) y)⟩

end Completion

variable {Γ : Type} [Group Γ] {B : Base} {M : Type} [AddCommGroup M] [Module B.Adic M]
  (ρ : Representation B.Adic Γ M) {m n : ℕ} {k : Γ}

def reduction (n : ℕ) : Representation B.Adic Γ (B.Level M n) where
  toFun g := QuotSMulTop.map _ (ρ g)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

def congruence (n : ℕ) : Subgroup Γ := MonoidHom.ker (reduction ρ n)

instance : (congruence ρ n).Normal := MonoidHom.normal_ker _

instance [Module.Finite B.Adic M] : (congruence ρ n).FiniteIndex := by
  have : Finite (B.Level M n →ₗ[B.Adic] B.Level M n) := DFunLike.finite _
  rw [congruence, ← MonoidHom.ker_toHomUnits]
  infer_instance

variable {ρ}

theorem mem_congruence : k ∈ congruence ρ n ↔ ∀ f, ∃ f', ρ k f = f + B.gen ^ n • f' := by
  rw [congruence, MonoidHom.mem_ker, LinearMap.ext_iff, (Submodule.Quotient.mk_surjective _).forall]
  refine forall_congr' fun f => ?_
  change (Submodule.Quotient.mk (ρ k f) : B.Level M n) = Submodule.Quotient.mk f ↔ _
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, B.mk_eq_zero]
  exact exists_congr fun f' => by rw [eq_sub_iff_add_eq', eq_comm]

theorem fixes_of_mem_congruence (h : k ∈ congruence ρ 1) (f : M) : ∃ f', ρ k f = f + B.gen • f' := by
  simpa using mem_congruence.1 h f

variable (ρ) in
theorem congruence_anti : Antitone (congruence ρ) := fun m n le k h => mem_congruence.2 fun f => by
  obtain ⟨f', e⟩ := mem_congruence.1 h f
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨B.gen ^ d • f', by rw [e, pow_add, mul_smul]⟩

theorem AdicRep.kernel_eq_inf_congruence (L : AdicRep Γ B) (n : ℕ) :
    L.kernel n = L.coarse ⊓ congruence L.ρ n := by
  ext k
  exact and_congr_right' (Equiv.ext_iff.trans (LinearMap.ext_iff (f := reduction L.ρ n k) (g := 1)).symm)

variable (ρ) in
def twisted (χ : Γ →* B.Adic) : Representation B.Adic Γ M where
  toFun g := χ g • ρ g
  map_one' := by simp
  map_mul' _ _ := by ext; simp [smul_smul, mul_comm]

@[simp] theorem twisted_apply (χ : Γ →* B.Adic) (g : Γ) (f : M) : twisted ρ χ g f = χ g • ρ g f := rfl

theorem mem_congruence_twisted {χ : Γ →* B.Adic} (h : k ∈ congruence ρ n) (h' : B.gen ^ n ∣ χ k - 1) :
    k ∈ congruence (twisted ρ χ) n := mem_congruence.2 fun f => by
  obtain ⟨f', e⟩ := mem_congruence.1 h f
  obtain ⟨c, hc⟩ := h'
  refine ⟨f' + c • (f + B.gen ^ n • f'), ?_⟩
  rw [twisted_apply, e, sub_eq_iff_eq_add.1 hc]
  module

def lineRep (χ : Γ →* B.Adic) : Representation B.Adic Γ B.Adic := twisted (.trivial _ _ _) χ

theorem mem_congruence_lineRep {χ : Γ →* B.Adic} : k ∈ congruence (lineRep χ) n ↔ B.gen ^ n ∣ χ k - 1 := by
  refine ⟨fun h => ?_, mem_congruence_twisted (mem_congruence.2 fun f => ⟨0, by simp⟩)⟩
  obtain ⟨c, e⟩ := mem_congruence.1 h 1
  exact ⟨c, by simpa [lineRep, sub_eq_iff_eq_add'] using e⟩

end FontaineMazurTheory.Boxes
