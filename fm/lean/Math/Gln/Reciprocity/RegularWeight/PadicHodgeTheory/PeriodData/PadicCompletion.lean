import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenFinitenessStatements
section

open TensorProduct

namespace PhiModuleTheory.X.PadicCompletionUniversal

variable (p : ℕ) [Fact p.Prime]

def Sep (Y : Type) [AddCommGroup Y] [Module ℤ_[p] Y] : Prop :=
  ∀ y : Y, (∀ N : ℕ, ∃ z : Y, y = (p : ℤ_[p]) ^ N • z) → y = 0

theorem exists_nat_add_prime_pow_mul₂ (a : ℤ_[p]) (N : ℕ) : ∃ (n : ℕ) (b : ℤ_[p]), a = (n : ℤ_[p]) + (p : ℤ_[p]) ^ N * b := by
  have h := PadicInt.appr_spec N a
  rw [Ideal.mem_span_singleton] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨a.appr N, b, by rw [← hb]; ring⟩

theorem pow_smul_eq {Y : Type} [AddCommGroup Y] [Module ℤ_[p] Y] (N : ℕ) (y : Y) :
    (p : ℤ_[p]) ^ N • y = (p ^ N) • y := by
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
  push_cast
  rfl

variable {p}

theorem add_lin {X Y : Type} [AddCommGroup X] [Module ℤ_[p] X] [AddCommGroup Y] [Module ℤ_[p] Y]
    (hY : Sep p Y) (f : X →+ Y) (a : ℤ_[p]) (x : X) : f (a • x) = a • f x := by
  have key : f (a • x) - a • f x = 0 := by
    refine hY _ fun N => ?_
    obtain ⟨n, b, rfl⟩ := exists_nat_add_prime_pow_mul₂ p a N
    refine ⟨f (b • x) - b • f x, ?_⟩
    simp only [add_smul, mul_smul, map_add, pow_smul_eq p N, Nat.cast_smul_eq_nsmul, map_nsmul, smul_sub]
    abel
  exact sub_eq_zero.mp key

theorem sep_of_killed {Y : Type} [AddCommGroup Y] [Module ℤ_[p] Y] (m : ℕ)
    (h : ∀ y : Y, p ^ m • y = 0) : Sep p Y := by
  intro y hy
  obtain ⟨z, rfl⟩ := hy m
  rw [pow_smul_eq p m z, h]

variable (p) in
noncomputable abbrev padicModuleOfTorsion {B : Type} [AddCommGroup B] (m : ℕ) (h : ∀ b : B, p ^ m • b = 0) : Module ℤ_[p] B :=
  letI := AddCommGroup.zmodModule h
  Module.compHom B (PadicInt.toZModPow (p := p) m)

section cm
variable (p)
variable (S : Type) [AddCommGroup S]

noncomputable def InfinitelyDivisibleSubmodule : Submodule ℤ_[p] (ℤ_[p] ⊗[ℤ] S) :=
  ⨅ N : ℕ, LinearMap.range ((p : ℤ_[p]) ^ N • (LinearMap.id : (ℤ_[p] ⊗[ℤ] S) →ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] S)))

def PadicCompletionQuotient : Type := (ℤ_[p] ⊗[ℤ] S) ⧸ InfinitelyDivisibleSubmodule p S

noncomputable instance : AddCommGroup (PadicCompletionQuotient p S) := inferInstanceAs (AddCommGroup ((ℤ_[p] ⊗[ℤ] S) ⧸ InfinitelyDivisibleSubmodule p S))
noncomputable instance : Module ℤ_[p] (PadicCompletionQuotient p S) := inferInstanceAs (Module ℤ_[p] ((ℤ_[p] ⊗[ℤ] S) ⧸ InfinitelyDivisibleSubmodule p S))

noncomputable def qm : (ℤ_[p] ⊗[ℤ] S) →ₗ[ℤ_[p]] PadicCompletionQuotient p S := (InfinitelyDivisibleSubmodule p S).mkQ

theorem completionQuotientMap_surjective : Function.Surjective (qm p S) := (InfinitelyDivisibleSubmodule p S).mkQ_surjective

theorem completionQuotientMap_eq_zero_iff (x) : qm p S x = 0 ↔ x ∈ InfinitelyDivisibleSubmodule p S := Submodule.Quotient.mk_eq_zero _

theorem mem_infinitelyDivisibleSubmodule (x) : x ∈ InfinitelyDivisibleSubmodule p S ↔ ∀ N : ℕ, ∃ y, x = (p : ℤ_[p]) ^ N • y := by
  simp only [InfinitelyDivisibleSubmodule, Submodule.mem_iInf, LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply, eq_comm]

theorem sep_Cm : Sep p (PadicCompletionQuotient p S) := by
  intro y hy
  obtain ⟨x, rfl⟩ := completionQuotientMap_surjective p S y
  rw [completionQuotientMap_eq_zero_iff, mem_infinitelyDivisibleSubmodule]
  intro N
  obtain ⟨z, hz⟩ := hy N
  obtain ⟨w, rfl⟩ := completionQuotientMap_surjective p S z
  rw [← map_smul, ← sub_eq_zero, ← map_sub, completionQuotientMap_eq_zero_iff, mem_infinitelyDivisibleSubmodule] at hz
  obtain ⟨v, hv⟩ := hz N
  exact ⟨w + v, by rw [smul_add, ← hv]; abel⟩

noncomputable def jm : S →+ PadicCompletionQuotient p S where
  toFun s := qm p S (1 ⊗ₜ s)
  map_zero' := by simp
  map_add' a b := by simp [tmul_add]

variable {S}
variable {Y : Type} [AddCommGroup Y] [Module ℤ_[p] Y]

noncomputable def lft (hY : Sep p Y) (h : S →+ Y) : PadicCompletionQuotient p S →ₗ[ℤ_[p]] Y :=
  Submodule.liftQ _ (h.toIntLinearMap.liftBaseChange ℤ_[p]) (by
    intro x hx
    rw [LinearMap.mem_ker]
    refine hY _ fun N => ?_
    obtain ⟨y, rfl⟩ := (mem_infinitelyDivisibleSubmodule p S x).mp hx N
    exact ⟨_, map_smul _ _ _⟩)

theorem completionLift_toCompletion (hY : Sep p Y) (h : S →+ Y) (s : S) : lft p hY h (jm p S s) = h s := by
  change (h.toIntLinearMap.liftBaseChange ℤ_[p]) (1 ⊗ₜ s) = h s
  simp

variable (S) in
theorem span_j : Submodule.span ℤ_[p] (Set.range (jm p S)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨x, rfl⟩ := completionQuotientMap_surjective p S y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a s =>
    have : qm p S (a ⊗ₜ s) = a • jm p S s := by
      change _ = a • qm p S (1 ⊗ₜ s)
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

theorem hom_ext {f g : PadicCompletionQuotient p S →ₗ[ℤ_[p]] Y} (h : ∀ s, f (jm p S s) = g (jm p S s)) : f = g := by
  refine LinearMap.ext_on_range (v := jm p S) (span_j p S) h

theorem exists_approx_mod_prime_pow (N : ℕ) (x : PadicCompletionQuotient p S) : ∃ (s : S) (w : PadicCompletionQuotient p S), x = jm p S s + (p : ℤ_[p]) ^ N • w := by
  have hx : x ∈ Submodule.span ℤ_[p] (Set.range (jm p S)) := by rw [span_j]; trivial
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨s, rfl⟩ := h; exact ⟨s, 0, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, w, rfl⟩ := hx
    obtain ⟨s', w', rfl⟩ := hy
    exact ⟨s + s', w + w', by simp only [map_add, smul_add]; abel⟩
  | smul a x _ hx =>
    obtain ⟨s, w, rfl⟩ := hx
    obtain ⟨n, b, rfl⟩ := exists_nat_add_prime_pow_mul₂ p a N
    refine ⟨n • s, b • jm p S s + ((n : ℤ_[p]) + (p : ℤ_[p]) ^ N * b) • w, ?_⟩
    simp only [add_smul, mul_smul, smul_add, map_nsmul, Nat.cast_smul_eq_nsmul]
    rw [smul_comm ((p : ℤ_[p]) ^ N) b w, smul_comm ((p : ℤ_[p]) ^ N) n w]
    abel

theorem dvd_of_j (N : ℕ) (s : S) (w : PadicCompletionQuotient p S) (h : jm p S s = (p : ℤ_[p]) ^ N • w) :
    ∃ s' : S, s = p ^ N • s' := by
  let D : AddSubgroup S := (nsmulAddMonoidHom (p ^ N) : S →+ S).range
  have hk : ∀ b : S ⧸ D, p ^ N • b = 0 := by
    intro b
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨x, rfl⟩
  let _ := padicModuleOfTorsion p N hk
  have hs : Sep p (S ⧸ D) := sep_of_killed N hk
  have h2 := congrArg (lft p hs (QuotientAddGroup.mk' D)) h
  rw [completionLift_toCompletion, map_smul, pow_smul_eq p N, hk] at h2
  have h3 : s ∈ D := (QuotientAddGroup.eq_zero_iff s).mp h2
  obtain ⟨x, hx⟩ := h3
  exact ⟨x, hx.symm⟩

theorem tors_lift (m : ℕ) (hf : Finite {s : S // p ^ m • s = 0}) (w : PadicCompletionQuotient p S)
    (hw : (p : ℤ_[p]) ^ m • w = 0) : ∃ y : S, p ^ m • y = 0 ∧ jm p S y = w := by
  have step : ∀ N : ℕ, ∃ y : {s : S // p ^ m • s = 0}, ∃ z : PadicCompletionQuotient p S,
      w - jm p S y.1 = (p : ℤ_[p]) ^ N • z := by
    intro N
    obtain ⟨s, v, hv⟩ := exists_approx_mod_prime_pow p (N + m) w
    have h1 : jm p S (p ^ m • s) = (p : ℤ_[p]) ^ (N + m) • (-((p : ℤ_[p]) ^ m • v)) := by
      have := congrArg (fun x => (p : ℤ_[p]) ^ m • x) hv
      simp only [hw, smul_add] at this
      rw [map_nsmul, ← pow_smul_eq p m, smul_neg, smul_comm]
      exact eq_neg_of_add_eq_zero_left this.symm
    obtain ⟨s', hs'⟩ := dvd_of_j p _ _ _ h1
    refine ⟨⟨s - p ^ N • s', ?_⟩, (p : ℤ_[p]) ^ m • v + jm p S s', ?_⟩
    · rw [smul_sub, hs', smul_smul, ← pow_add, add_comm m N, sub_self]
    · rw [map_sub, map_nsmul, ← pow_smul_eq p N, hv, smul_add, smul_smul, ← pow_add]
      abel
  choose f z hz using step
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  have hinf : (f ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
  refine ⟨y.1, y.2, ?_⟩
  have : w - jm p S y.1 = 0 := by
    refine sep_Cm p S _ fun N => ?_
    obtain ⟨N', hN', hlt⟩ := hinf.exists_gt N
    have h2 : f N' = y := hN'
    refine ⟨(p : ℤ_[p]) ^ (N' - N) • z N', ?_⟩
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hlt.le, ← h2]
    exact hz N'
  exact (sub_eq_zero.mp this).symm

end cm

section rep
variable {Q S : Type} [Group Q] [AddCommGroup S]

variable (p) in
noncomputable def padicCompletionRep (ρ : Representation ℤ Q S) : Representation ℤ_[p] Q (PadicCompletionQuotient p S) where
  toFun g := lft p (sep_Cm p S) ((jm p S).comp (ρ g).toAddMonoidHom)
  map_one' := by
    refine hom_ext p fun s => ?_
    rw [completionLift_toCompletion]; simp
  map_mul' a b := by
    refine hom_ext p fun s => ?_
    rw [completionLift_toCompletion, Module.End.mul_apply, completionLift_toCompletion]
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, completionLift_toCompletion]
    simp

theorem padicCompletionRep_toCompletion (ρ : Representation ℤ Q S) (g : Q) (s : S) :
    padicCompletionRep p ρ g (jm p S s) = jm p S (ρ g s) := by
  change lft p (sep_Cm p S) _ _ = _
  rw [completionLift_toCompletion]; rfl

end rep
end PhiModuleTheory.X.PadicCompletionUniversal
end
section

namespace PhiModuleTheory.X.SeparatedTorsionStructure
open PadicCompletionUniversal Module
noncomputable section

theorem exists_coords_torsion_finite (T : Type) [AddCommGroup T] [Module.Finite ℤ T] :
    ∃ (n : ℕ) (c : T →+ (Fin (finrank ℤ T) → ℤ)) (β : Fin (finrank ℤ T) → T),
      0 < n ∧ (∀ i, c (β i) = Pi.single i 1) ∧ (∀ t, c t = 0 → n • t = 0) ∧
        Finite {t // c t = 0} := by
  let F := Submodule.torsion ℤ T
  have hF : Module.IsTorsion ℤ F := Submodule.torsion_isTorsion
  have hfF : Finite F := Module.finite_of_fg_torsion F hF
  have hr : finrank ℤ (T ⧸ F) = finrank ℤ T := by
    have h1 := F.finrank_quotient_add_finrank
    have h2 : finrank ℤ F = 0 := Module.finrank_eq_zero_iff_isTorsion.mpr hF
    omega
  let b := (Module.finBasis ℤ (T ⧸ F)).reindex (finCongr hr)
  let c : T →+ (Fin (finrank ℤ T) → ℤ) := (b.equivFun.toLinearMap ∘ₗ F.mkQ).toAddMonoidHom
  have hcF : ∀ t, c t = 0 → t ∈ F := by
    intro t ht
    have h1 : b.equivFun (F.mkQ t) = 0 := ht
    have h2 : F.mkQ t = 0 := by simpa using h1
    simpa using h2
  refine ⟨Nat.card F, c, fun i => Function.surjInv F.mkQ_surjective (b i), Nat.card_pos, ?_, ?_, ?_⟩
  · intro i
    change b.equivFun (F.mkQ _) = _
    rw [Function.surjInv_eq F.mkQ_surjective]
    ext j
    simp [Pi.single_apply, eq_comm]
  · intro t ht
    have : Nat.card F • (⟨t, hcF t ht⟩ : F) = 0 := card_nsmul_eq_zero'
    exact congrArg (Subtype.val : F → T) this
  · exact Finite.of_injective (fun t : {t // c t = 0} => (⟨t.1, hcF t.1 t.2⟩ : F))
      fun a b h => Subtype.ext (congrArg (Subtype.val : F → T) h)

variable (p : ℕ) [Fact p.Prime]

theorem padicSeparated_padicInt : Sep p ℤ_[p] := by
  intro y hy
  refine PadicInt.ext_of_toZModPow.mp fun N => ?_
  obtain ⟨z, rfl⟩ := hy N
  have h0 : ((p : ZMod (p ^ N))) ^ N = 0 := by exact_mod_cast ZMod.natCast_self (p ^ N)
  simp [h0]

theorem sep_pi {ι : Type} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℤ_[p] (Y i)]
    (h : ∀ i, Sep p (Y i)) : Sep p (∀ i, Y i) := by
  intro y hy
  funext i
  refine h i _ fun N => ?_
  obtain ⟨z, hz⟩ := hy N
  exact ⟨z i, congrFun hz i⟩

theorem sep_prod {Y Y' : Type} [AddCommGroup Y] [Module ℤ_[p] Y] [AddCommGroup Y'] [Module ℤ_[p] Y']
    (h : Sep p Y) (h' : Sep p Y') : Sep p (Y × Y') := by
  intro y hy
  refine Prod.ext (h _ fun N => ?_) (h' _ fun N => ?_)
  · obtain ⟨z, hz⟩ := hy N
    exact ⟨z.1, congrArg Prod.fst hz⟩
  · obtain ⟨z, hz⟩ := hy N
    exact ⟨z.2, congrArg Prod.snd hz⟩

structure Dat {S : Type} [AddCommGroup S] (U : AddSubgroup S) (d r : ℕ) where
  e : U ≃+ (Fin d → ℤ_[p])
  n : ℕ
  npos : 0 < n
  c : S →+ (Fin r → ℤ)
  β : Fin r → S
  cβ : ∀ i, c (β i) = Pi.single i 1
  cU : ∀ u ∈ U, c u = 0
  nU : ∀ s, c s = 0 → n • s ∈ U

variable {p}
variable {S : Type} [AddCommGroup S] {U : AddSubgroup S} {d r : ℕ} (D : Dat p U d r)
namespace Dat

def bb : (Fin r → ℤ) →+ S :=
  AddMonoidHom.mk' (fun z => ∑ i, z i • D.β i) fun a b => by
    simp [add_smul, Finset.sum_add_distrib]

theorem retraction_section_apply (z) : D.c (D.bb z) = z := by
  change D.c (∑ i, z i • D.β i) = z
  rw [map_sum]
  simp only [map_zsmul, D.cβ]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

def pr : S →+ U :=
  AddMonoidHom.mk' (fun s => ⟨D.n • (s - D.bb (D.c s)), D.nU _ (by simp [retraction_section_apply])⟩) fun a b => by
    ext
    simp only [map_add, AddSubgroup.coe_add, smul_sub, smul_add]
    abel

def toZ : (Fin r → ℤ) →+ (Fin r → ℤ_[p]) :=
  AddMonoidHom.mk' (fun z i => (z i : ℤ_[p])) fun a b => by
    funext i; simp

def psi : S →+ (Fin d → ℤ_[p]) × (Fin r → ℤ_[p]) :=
  AddMonoidHom.mk' (fun s => (D.e (D.pr s), D.n • toZ (D.c s))) fun a b => by
    simp only [map_add, smul_add]; rfl

theorem padicSeparated_pi_prod : Sep p ((Fin d → ℤ_[p]) × (Fin r → ℤ_[p])) :=
  sep_prod p (sep_pi p fun _ => padicSeparated_padicInt p) (sep_pi p fun _ => padicSeparated_padicInt p)

def CompletedComparisonMap : PadicCompletionQuotient p S →ₗ[ℤ_[p]] (Fin d → ℤ_[p]) × (Fin r → ℤ_[p]) := lft p padicSeparated_pi_prod D.psi

theorem Ps_j (s : S) : D.CompletedComparisonMap (jm p S s) = D.psi s := completionLift_toCompletion p _ _ _

def ph1 : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] PadicCompletionQuotient p S where
  toFun a := jm p S (D.e.symm a : S)
  map_add' a b := by simp
  map_smul' c a :=
    add_lin (sep_Cm p S) ((jm p S).comp (U.subtype.comp D.e.symm.toAddMonoidHom)) c a

def ph2 : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] PadicCompletionQuotient p S :=
  Fintype.linearCombination ℤ_[p] fun i => jm p S (D.β i)

def ph : ((Fin d → ℤ_[p]) × (Fin r → ℤ_[p])) →ₗ[ℤ_[p]] PadicCompletionQuotient p S := D.ph1.coprod D.ph2

theorem ph2_toZ (z : Fin r → ℤ) : D.ph2 (toZ z) = jm p S (D.bb z) := by
  simp only [ph2, Fintype.linearCombination_apply, toZ, bb, AddMonoidHom.mk'_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ => Int.cast_smul_eq_zsmul ℤ_[p] _ _

theorem ph_ps_eq_smul (x : PadicCompletionQuotient p S) : D.ph (D.CompletedComparisonMap x) = (D.n : ℤ_[p]) • x := by
  have h : D.ph ∘ₗ D.CompletedComparisonMap = (D.n : ℤ_[p]) • LinearMap.id := by
    refine hom_ext p fun s => ?_
    simp only [LinearMap.comp_apply, Ps_j, LinearMap.smul_apply, LinearMap.id_apply]
    change D.ph1 (D.e (D.pr s)) + D.ph2 (D.n • toZ (D.c s)) = _
    rw [map_nsmul, ph2_toZ]
    simp only [Nat.cast_smul_eq_nsmul]
    have h1 : D.ph1 (D.e (D.pr s)) = jm p S (D.n • (s - D.bb (D.c s))) := by
      change jm p S ((D.e.symm (D.e (D.pr s)) : U) : S) = _
      rw [AddEquiv.symm_apply_apply]
      rfl
    rw [h1, ← map_nsmul (jm p S) D.n (D.bb _), ← map_add, ← map_nsmul (jm p S) D.n s]
    congr 1
    rw [smul_sub]; abel
  exact LinearMap.congr_fun h x

theorem projection_on_subgroup (u : U) : D.pr u = D.n • u := by
  apply Subtype.ext
  change D.n • ((u : S) - D.bb (D.c u)) = _
  rw [D.cU u u.2]
  simp

theorem bb_single_one (i : Fin r) : D.bb (Pi.single i 1) = D.β i := by
  simp [bb, Pi.single_apply]

theorem pr_beta_eq_zero (i : Fin r) : D.pr (D.β i) = 0 := by
  apply Subtype.ext
  change D.n • (D.β i - D.bb (D.c (D.β i))) = 0
  rw [D.cβ, bb_single_one]
  simp

theorem toZ_single (i : Fin r) : toZ (p := p) (Pi.single i 1) = Pi.single i 1 := by
  funext j
  simp [toZ, Pi.single_apply]

theorem completedComparisonMap_comp_eq_smul (v) : D.CompletedComparisonMap (D.ph v) = (D.n : ℤ_[p]) • v := by
  obtain ⟨a, w⟩ := v
  have h1 : D.CompletedComparisonMap (D.ph1 a) = ((D.n : ℤ_[p]) • a, 0) := by
    change D.CompletedComparisonMap (jm p S _) = _
    rw [Ps_j]
    change (D.e (D.pr ((D.e.symm a : U) : S)), D.n • toZ (D.c ((D.e.symm a : U) : S))) = _
    rw [projection_on_subgroup, map_nsmul, D.cU _ (D.e.symm a).2, AddEquiv.apply_symm_apply, Nat.cast_smul_eq_nsmul,
      map_zero, smul_zero]
  have h2 : D.CompletedComparisonMap (D.ph2 w) = (0, (D.n : ℤ_[p]) • w) := by
    simp only [ph2, Fintype.linearCombination_apply, map_sum, map_smul, Ps_j]
    have h3 : ∀ i, D.psi (D.β i) = (0, (D.n : ℤ_[p]) • Pi.single i 1) := by
      intro i
      change (D.e (D.pr (D.β i)), D.n • toZ (D.c (D.β i))) = _
      rw [pr_beta_eq_zero, D.cβ, toZ_single, map_zero, Nat.cast_smul_eq_nsmul]
    simp only [h3]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_sum, Prod.smul_snd]
      funext j
      simp [Finset.sum_apply, Pi.single_apply, mul_comm]
  change D.CompletedComparisonMap (D.ph1 a + D.ph2 w) = _
  rw [map_add, h1, h2]
  simp

end Dat
end
end PhiModuleTheory.X.SeparatedTorsionStructure
end
section

namespace PhiModuleTheory.X.PadicCompletionFinite
open PadicCompletionUniversal SeparatedTorsionStructure Module
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem fr_le {M N : Type} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup N] [Module ℤ_[p] N]
    [Module.Finite ℤ_[p] M] [Module.Finite ℤ_[p] N] (f : M →ₗ[ℤ_[p]] N) (g : N →ₗ[ℤ_[p]] M)
    (n : ℤ_[p]) (hn : n ≠ 0) (h : ∀ x, g (f x) = n • x) : finrank ℤ_[p] M ≤ finrank ℤ_[p] N := by
  have h1 := (LinearMap.ker f).finrank_quotient_add_finrank
  have h2 : finrank ℤ_[p] (LinearMap.ker f) = 0 := by
    refine Module.finrank_eq_zero_iff_isTorsion.mpr fun x => ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
    apply Subtype.ext
    change n • (x : M) = 0
    rw [← h, LinearMap.mem_ker.mp x.2, map_zero]
  have h3 := f.quotKerEquivRange.finrank_eq
  have h4 := Submodule.finrank_le (LinearMap.range f)
  omega

variable {S : Type} [AddCommGroup S] {U : AddSubgroup S} {d r : ℕ} (D : Dat p U d r)

theorem n_ne : (D.n : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr D.npos.ne'

include D in
theorem rank_Cm [Module.Finite ℤ_[p] (PadicCompletionQuotient p S)] : finrank ℤ_[p] (PadicCompletionQuotient p S) = d + r := by
  have h1 := fr_le D.CompletedComparisonMap D.ph _ (n_ne D) D.ph_ps_eq_smul
  have h2 := fr_le D.ph D.CompletedComparisonMap _ (n_ne D) D.completedComparisonMap_comp_eq_smul
  simp only [Module.finrank_prod, Module.finrank_fin_fun] at h1 h2
  omega

theorem pi_prod_eq_zero_of_smul_eq_zero (a : ℤ_[p]) (ha : a ≠ 0) {v : (Fin d → ℤ_[p]) × (Fin r → ℤ_[p])} (h : a • v = 0) : v = 0 := by
  refine Prod.ext ?_ ?_
  · funext i
    have := congrFun (congrArg Prod.fst h) i
    simpa [ha] using this
  · funext i
    have := congrFun (congrArg Prod.snd h) i
    simpa [ha] using this

theorem psi_c {s : S} (h : D.psi s = 0) : D.c s = 0 := by
  have h1 : D.n • Dat.toZ (p := p) (D.c s) = 0 := congrArg Prod.snd h
  funext i
  have h2 := congrFun h1 i
  have h3 : (D.n : ℤ_[p]) * ((D.c s i : ℤ) : ℤ_[p]) = 0 := by simpa [Dat.toZ] using h2
  have h4 : ((D.c s i : ℤ) : ℤ_[p]) = 0 := (mul_eq_zero.mp h3).resolve_left (n_ne D)
  simpa using h4

theorem psi_n {s : S} (h : D.psi s = 0) : D.n • s = 0 := by
  have h1 : D.e (D.pr s) = 0 := congrArg Prod.fst h
  have h2 : D.pr s = 0 := by simpa using h1
  have h3 : D.n • (s - D.bb (D.c s)) = 0 := congrArg Subtype.val h2
  rwa [psi_c D h, map_zero, sub_zero] at h3

theorem psi_t {s : S} {k : ℕ} (hk : k ≠ 0) (h : k • s = 0) : D.psi s = 0 := by
  refine pi_prod_eq_zero_of_smul_eq_zero (k : ℤ_[p]) (Nat.cast_ne_zero.mpr hk) ?_
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, h, map_zero]

include D in
theorem ker_j {s : S} (h : jm p S s = 0) : ∃ k : ℕ, k.Coprime p ∧ k • s = 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨a, k, hk, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd D.npos.ne' p hp.ne_one
  obtain ⟨s', rfl⟩ := dvd_of_j p a s 0 (by rw [h, smul_zero])
  have h1 : D.psi (p ^ a • s') = 0 := by rw [← D.Ps_j, h, map_zero]
  have h2 : D.psi s' = 0 := by
    refine pi_prod_eq_zero_of_smul_eq_zero ((p : ℤ_[p]) ^ a) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)) ?_
    rw [pow_smul_eq p a, ← map_nsmul, h1]
  refine ⟨k, ((Nat.Prime.coprime_iff_not_dvd hp).mpr hk).symm, ?_⟩
  rw [smul_smul, mul_comm, ← hn]
  exact psi_n D h2

theorem fin_tors {cT : (S ⧸ U) →+ (Fin r → ℤ)} (hf : Finite {t // cT t = 0})
    (hc : ∀ s : S, D.c s = cT (s : S ⧸ U)) (m : ℕ) : Finite {s : S // p ^ m • s = 0} := by
  have hp := (Fact.out : p.Prime)
  have hm : p ^ m ≠ 0 := pow_ne_zero _ hp.ne_zero
  refine Finite.of_injective (fun s : {s : S // p ^ m • s = 0} =>
    (⟨(s.1 : S ⧸ U), by rw [← hc]; exact psi_c D (psi_t D hm s.2)⟩ : {t // cT t = 0})) ?_
  intro a b hab
  have h1 : (a.1 : S ⧸ U) = b.1 := congrArg Subtype.val hab
  have h2 : b.1 - a.1 ∈ U := by
    have := QuotientAddGroup.eq.mp h1
    simpa [sub_eq_add_neg, add_comm] using this
  have h3 : p ^ m • (⟨_, h2⟩ : U) = 0 := by
    apply Subtype.ext
    change p ^ m • (b.1 - a.1) = 0
    rw [smul_sub, a.2, b.2, sub_zero]
  have h4 : D.e ⟨_, h2⟩ = 0 := by
    have h5 : (((p ^ m : ℕ) : ℤ_[p])) • D.e ⟨_, h2⟩ = 0 := by
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, h3, map_zero]
    have h6 : ((p ^ m : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm
    funext i
    have := congrFun h5 i
    simpa [h6, hp.ne_zero] using this
  have h7 : (⟨_, h2⟩ : U) = 0 := by simpa using h4
  have h8 : b.1 - a.1 = 0 := congrArg Subtype.val h7
  exact Subtype.ext (sub_eq_zero.mp h8).symm

include D in
theorem fin_Cm [Module.Finite ℤ (S ⧸ U)] : Module.Finite ℤ_[p] (PadicCompletionQuotient p S) := by
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := ℤ) (M := S ⧸ U)
  have hsu : Function.Surjective (QuotientAddGroup.mk : S → S ⧸ U) := QuotientAddGroup.mk_surjective
  let lif : S ⧸ U → S := Function.surjInv hsu
  have hlif : ∀ t, (lif t : S ⧸ U) = t := Function.surjInv_eq hsu
  let W : Submodule ℤ_[p] (PadicCompletionQuotient p S) := LinearMap.range D.ph1 ⊔
    Submodule.span ℤ_[p] ((fun t => jm p S (lif t)) '' (G : Set (S ⧸ U)))
  have hW : W.FG := Submodule.FG.sup (Module.Finite.iff_fg.mp inferInstance)
    (Submodule.fg_span (G.finite_toSet.image _))
  have hU : ∀ u ∈ U, jm p S u ∈ W := by
    intro u hu
    refine Submodule.mem_sup_left ⟨D.e ⟨u, hu⟩, ?_⟩
    change jm p S ((D.e.symm (D.e ⟨u, hu⟩) : U) : S) = _
    rw [AddEquiv.symm_apply_apply]
  have hd : ∀ a b : S, (a : S ⧸ U) = b → jm p S b ∈ W → jm p S a ∈ W := by
    intro a b hab hb
    have h1 : a - b ∈ U := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hab, sub_self]
    have h2 : a = (a - b) + b := by abel
    rw [h2, map_add]
    exact W.add_mem (hU _ h1) hb
  have key : ∀ t ∈ Submodule.span ℤ (G : Set (S ⧸ U)), jm p S (lif t) ∈ W := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht => exact Submodule.mem_sup_right (Submodule.subset_span ⟨t, ht, rfl⟩)
    | zero => exact hU _ ((QuotientAddGroup.eq_zero_iff _).mp (hlif 0))
    | add a b _ _ ha hb =>
      refine hd (lif (a + b)) (lif a + lif b) ?_ (by rw [map_add]; exact W.add_mem ha hb)
      rw [hlif, QuotientAddGroup.mk_add, hlif, hlif]
    | smul c a _ ha =>
      refine hd (lif (c • a)) (c • lif a) ?_ (by rw [map_zsmul]; exact zsmul_mem ha c)
      rw [hlif, QuotientAddGroup.mk_zsmul, hlif]
  have htop : W = ⊤ := by
    rw [eq_top_iff, ← span_j p S, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    refine hd s (lif (s : S ⧸ U)) (hlif _).symm (key _ ?_)
    rw [hG]; trivial
  exact ⟨htop ▸ hW⟩

theorem ex_dat (e : U ≃+ (Fin d → ℤ_[p])) [Module.Finite ℤ (S ⧸ U)] :
    ∃ D : Dat p U d (finrank ℤ (S ⧸ U)), ∀ m : ℕ, Finite {s : S // p ^ m • s = 0} := by
  obtain ⟨n, cT, βT, npos, h1, h2, h3⟩ := exists_coords_torsion_finite (S ⧸ U)
  have hsu : Function.Surjective (QuotientAddGroup.mk : S → S ⧸ U) := QuotientAddGroup.mk_surjective
  let D : Dat p U d (finrank ℤ (S ⧸ U)) :=
    { e := e
      n := n
      npos := npos
      c := cT.comp (QuotientAddGroup.mk' U)
      β := fun i => Function.surjInv hsu (βT i)
      cβ := fun i => by
        change cT (QuotientAddGroup.mk (Function.surjInv hsu (βT i))) = _
        rw [Function.surjInv_eq hsu, h1]
      cU := fun u hu => by
        change cT (u : S ⧸ U) = 0
        rw [(QuotientAddGroup.eq_zero_iff u).mpr hu, map_zero]
      nU := fun s hs => by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
        exact h2 _ hs }
  exact ⟨D, fin_tors D h3 fun _ => rfl⟩

end
end PhiModuleTheory.X.PadicCompletionFinite
end
section

namespace PhiModuleTheory.X.GroupNormTransfer
noncomputable section

variable {Q : Type} [Group Q] [Fintype Q]

section gen
variable {R X : Type} [CommRing R] [AddCommGroup X] [Module R X] (ρ : Representation R Q X)

def nrm (x : X) : X := ∑ g, ρ g x

theorem nrm_add (x y : X) : nrm ρ (x + y) = nrm ρ x + nrm ρ y := by
  simp [nrm, Finset.sum_add_distrib]

theorem nrm_inv (h : Q) (x : X) : ρ h (nrm ρ x) = nrm ρ x := by
  simp only [nrm, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  simp [map_mul]

theorem nrm_sub (h : Q) (x : X) : nrm ρ (ρ h x - x) = 0 := by
  have : nrm ρ (ρ h x) = nrm ρ x := by
    simp only [nrm]
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
    simp [map_mul]
  simp only [nrm, map_sub, Finset.sum_sub_distrib] at this ⊢
  rw [this, sub_self]

theorem nrm_eq (x : X) : nrm ρ x = Fintype.card Q • x + ∑ g, (ρ g x - x) := by
  simp [nrm, Finset.sum_sub_distrib]

theorem nrm_fix {x : X} (hx : ∀ g, ρ g x = x) : nrm ρ x = Fintype.card Q • x := by
  simp [nrm, hx]

theorem nrm_nsmul (k : ℕ) (x : X) : nrm ρ (k • x) = k • nrm ρ x := by
  simp [nrm, Finset.smul_sum]

theorem nrm_sum {ι : Type} (t : Finset ι) (f : ι → X) : nrm ρ (∑ i ∈ t, f i) = ∑ i ∈ t, nrm ρ (f i) := by
  simp only [nrm, map_sum]
  exact Finset.sum_comm
end gen

variable {R S C : Type} [CommRing R] [AddCommGroup S] [AddCommGroup C] [Module R C]
  (ρ : Representation ℤ Q S) (ρ' : Representation R Q C) (j : S →+ C)

theorem nBr_transfer (hj : ∀ g s, ρ' g (j s) = j (ρ g s))
    (C1 : ∀ x : C, ∃ (s : S) (w : C), x = j s + Fintype.card Q • w)
    (C2 : ∀ (w : C) (s : S), Fintype.card Q • w = j s → ∃ s', w = j s')
    (K1 : ∀ s, j s = 0 → ∃ t, s = Fintype.card Q • t ∧ j t = 0)
    (K2 : ∀ s, j s = 0 → Fintype.card Q • s = 0 → s = 0)
    (hN : NBr ρ) : NBr ρ' := by
  have hnj : ∀ s, j (nrm ρ s) = nrm ρ' (j s) := by
    intro s
    simp only [nrm, map_sum, hj]
  have hfix : ∀ t, j t = 0 → (∀ g, ρ g (Fintype.card Q • t) = Fintype.card Q • t) → ∀ g, ρ g t = t := by
    intro t ht hi g
    have h1 : j (ρ g t - t) = 0 := by rw [map_sub, ← hj, ht, map_zero, sub_zero]
    have h2 : Fintype.card Q • (ρ g t - t) = 0 := by
      rw [smul_sub, ← map_nsmul, hi, sub_self]
    exact sub_eq_zero.mp (K2 _ h1 h2)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨s, w, hxe⟩ := C1 x
    have hw : ∀ g, ∃ s', ρ' g w - w = j s' := by
      intro g
      refine C2 _ (s - ρ g s) ?_
      have h1 : Fintype.card Q • w = x - j s := by rw [hxe]; abel
      rw [smul_sub, ← map_nsmul, h1, map_sub, hx g, map_sub, hj]
      abel
    choose f hf using hw
    have hs2 : x = nrm ρ' w + j (s - ∑ g, f g) := by
      rw [nrm_eq, map_sub, map_sum, hxe]
      simp only [hf]
      abel
    set s2 := s - ∑ g, f g with hs2d
    have hinv : ∀ g, ρ' g (j s2) = j s2 := by
      intro g
      have h1 : j s2 = x - nrm ρ' w := by rw [hs2]; abel
      rw [h1, map_sub, hx, nrm_inv]
    obtain ⟨b, hb, hjb⟩ := K1 (nrm ρ s2 - Fintype.card Q • s2) (by
      rw [map_sub, hnj, nrm_fix ρ' hinv, map_nsmul, sub_self])
    have hq : Fintype.card Q • (s2 + b) = nrm ρ s2 := by
      rw [smul_add, ← hb]; abel
    have hjt : j (s2 + b) = j s2 := by rw [map_add, hjb, add_zero]
    have hti : ∀ g, ρ g (s2 + b) = s2 + b := by
      intro g
      have h1 : j (ρ g (s2 + b) - (s2 + b)) = 0 := by rw [map_sub, ← hj, hjt, hinv, sub_self]
      have h2 : Fintype.card Q • (ρ g (s2 + b) - (s2 + b)) = 0 := by
        rw [smul_sub, ← map_nsmul, hq, nrm_inv, sub_self]
      exact sub_eq_zero.mp (K2 _ h1 h2)
    obtain ⟨y, hy⟩ := hN.1 _ hti
    refine ⟨w + j y, ?_⟩
    change x = nrm ρ' (w + j y)
    rw [nrm_add, ← hnj]
    change _ = _ + j (∑ g, ρ g y)
    rw [← hy, hjt, ← hs2]
  · have hx' : nrm ρ' x = 0 := hx
    obtain ⟨s, w, hxe⟩ := C1 x
    set I' := AddSubgroup.closure {z | ∃ g y, z = ρ' g y - y} with hI
    have hd : ∑ g, (ρ' g w - w) ∈ I' :=
      sum_mem fun g _ => AddSubgroup.subset_closure ⟨g, w, rfl⟩
    obtain ⟨s2, hs2⟩ : ∃ s2, nrm ρ' w = j s2 := by
      refine C2 _ (-nrm ρ s) ?_
      have h1 := congrArg (nrm ρ') hxe
      rw [hx', nrm_add, nrm_nsmul, ← hnj] at h1
      rw [← nrm_nsmul, map_neg, hnj, nrm_nsmul]
      rw [← hnj]
      exact eq_neg_of_add_eq_zero_right h1.symm
    have hx3 : x = j (s + s2) - ∑ g, (ρ' g w - w) := by
      have h1 := nrm_eq ρ' w
      rw [hs2] at h1
      rw [map_add, hxe, h1]
      abel
    have hz : nrm ρ' (∑ g, (ρ' g w - w)) = 0 := by
      rw [nrm_sum]
      exact Finset.sum_eq_zero fun g _ => nrm_sub ρ' g w
    have hj3 : j (nrm ρ (s + s2)) = 0 := by
      have h1 : j (s + s2) = x + ∑ g, (ρ' g w - w) := by rw [hx3]; abel
      rw [hnj, h1, nrm_add, hx', hz, add_zero]
    obtain ⟨k, hk, hjk⟩ := K1 _ hj3
    have hki : ∀ g, ρ g k = k := hfix k hjk (fun g => by rw [← hk, nrm_inv])
    have hn0 : nrm ρ (s + s2 - k) = 0 := by
      have h1 : nrm ρ (s + s2 - k) + nrm ρ k = nrm ρ (s + s2) := by
        rw [← nrm_add]; congr 1; abel
      rw [nrm_fix ρ hki, ← hk] at h1
      exact add_eq_right.mp h1
    have hmem := hN.2 _ hn0
    have hle : AddSubgroup.closure {z | ∃ g y, z = ρ g y - y} ≤ I'.comap j := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨g, y, rfl⟩
      refine AddSubgroup.subset_closure ⟨g, j y, ?_⟩
      rw [map_sub, hj]
    have h5 : j (s + s2 - k) ∈ I' := hle hmem
    rw [map_sub, hjk, sub_zero] at h5
    rw [hx3]
    exact I'.sub_mem h5 hd

end
end PhiModuleTheory.X.GroupNormTransfer
end
section

namespace PhiModuleTheory.X
namespace TorsionHomBijection
open PadicCompletionUniversal SeparatedTorsionStructure PadicCompletionFinite GroupNormTransfer Module
noncomputable section

variable {p : ℕ} [Fact p.Prime]

section kk
variable {S : Type} [AddCommGroup S]

theorem kq (k : ℕ) (h : ∀ {s : S}, jm p S s = 0 → ∃ c : ℕ, c.Coprime p ∧ c • s = 0) (s : S)
    (hs : jm p S s = 0) : ∃ b : ℤ, s = (p ^ k) • (b • s) := by
  obtain ⟨c, hc, hcs⟩ := h hs
  have hco : IsCoprime (c : ℤ) ((p ^ k : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_right k hc)
  obtain ⟨a, b, hab⟩ := hco
  refine ⟨b, ?_⟩
  have h1 : (a * c + b * ((p ^ k : ℕ) : ℤ)) • s = s := by rw [hab, one_smul]
  rw [add_smul, mul_smul, natCast_zsmul, hcs, smul_zero, zero_add, mul_comm, mul_smul, natCast_zsmul] at h1
  exact h1.symm

theorem kz (k : ℕ) (h : ∀ {s : S}, jm p S s = 0 → ∃ c : ℕ, c.Coprime p ∧ c • s = 0) (s : S)
    (hs : jm p S s = 0) (h2 : p ^ k • s = 0) : s = 0 := by
  obtain ⟨b, hb⟩ := kq (p := p) k h s hs
  rw [hb, smul_comm, h2, smul_zero]

theorem cq (k : ℕ) (hf : Finite {s : S // p ^ k • s = 0}) (w : PadicCompletionQuotient p S) (s : S)
    (h : p ^ k • w = jm p S s) : ∃ s', w = jm p S s' := by
  obtain ⟨s', rfl⟩ := dvd_of_j p k s w (by rw [pow_smul_eq p k, h])
  have h1 : (p : ℤ_[p]) ^ k • (w - jm p S s') = 0 := by
    rw [pow_smul_eq p k, smul_sub, ← map_nsmul, h, sub_self]
  obtain ⟨y, -, hy⟩ := tors_lift p k hf _ h1
  exact ⟨y + s', by rw [map_add, hy]; abel⟩
end kk

variable {Q S A : Type} [Group Q] [AddCommGroup S] [AddCommGroup A]

def padicLinearRep [Module ℤ_[p] A] (hA : Sep p A) (τ : Representation ℤ Q A) : Representation ℤ_[p] Q A where
  toFun g :=
    { toFun := τ g
      map_add' := map_add _
      map_smul' := fun a x => add_lin hA (τ g).toAddMonoidHom a x }
  map_one' := by ext x; simp
  map_mul' a b := by
    ext x
    simp
    rfl

variable [Module ℤ_[p] A] (hA : Sep p A) (ρ : Representation ℤ Q S) (τ : Representation ℤ Q A)

def hom1 : EquivariantLinearMap ρ τ ≃ EquivariantLinearMap (padicCompletionRep p ρ) (padicLinearRep hA τ) where
  toFun f := ⟨lft p hA f.1.toAddMonoidHom, fun g x => by
    have : (lft p hA f.1.toAddMonoidHom) ∘ₗ padicCompletionRep p ρ g = padicLinearRep hA τ g ∘ₗ lft p hA f.1.toAddMonoidHom := by
      refine hom_ext p fun s => ?_
      simp only [LinearMap.comp_apply, padicCompletionRep_toCompletion, completionLift_toCompletion]
      exact f.2 g s
    exact LinearMap.congr_fun this x⟩
  invFun F := ⟨(F.1.toAddMonoidHom.comp (jm p S)).toIntLinearMap, fun g x => by
    change F.1 (jm p S (ρ g x)) = τ g (F.1 (jm p S x))
    rw [← padicCompletionRep_toCompletion, F.2]
    rfl⟩
  left_inv f := by
    apply Subtype.ext
    ext s
    exact completionLift_toCompletion p hA _ s
  right_inv F := by
    apply Subtype.ext
    refine hom_ext p fun s => ?_
    exact completionLift_toCompletion p hA _ s

def hom2 (f : EquivariantLinearMap τ ρ) : EquivariantLinearMap (padicLinearRep hA τ) (padicCompletionRep p ρ) :=
  ⟨{ toFun := fun a => jm p S (f.1 a)
     map_add' := fun a b => by rw [map_add, map_add]
     map_smul' := fun a x => add_lin (sep_Cm p S) ((jm p S).comp f.1.toAddMonoidHom) a x },
    fun g x => by
      change jm p S (f.1 (τ g x)) = padicCompletionRep p ρ g (jm p S (f.1 x))
      rw [f.2, padicCompletionRep_toCompletion]⟩

theorem hom2_bij (m : ℕ) (hAm : ∀ a : A, p ^ m • a = 0) (hf : Finite {s : S // p ^ m • s = 0})
    (hK : ∀ s, jm p S s = 0 → p ^ m • s = 0 → s = 0) : Function.Bijective (hom2 hA ρ τ) := by
  have uq : ∀ s s' : S, p ^ m • s = 0 → p ^ m • s' = 0 → jm p S s = jm p S s' → s = s' := by
    intro s s' h1 h2 h3
    refine sub_eq_zero.mp (hK _ ?_ ?_)
    · rw [map_sub, h3, sub_self]
    · rw [smul_sub, h1, h2, sub_self]
  have hkill : ∀ (f : EquivariantLinearMap τ ρ) (a : A), p ^ m • f.1 a = 0 := by
    intro f a
    rw [← map_nsmul, hAm, map_zero]
  refine ⟨fun f f' h => ?_, fun F => ?_⟩
  · apply Subtype.ext
    ext a
    exact uq _ _ (hkill f a) (hkill f' a) (LinearMap.congr_fun (congrArg Subtype.val h) a)
  · have hex : ∀ a, ∃ y : S, p ^ m • y = 0 ∧ jm p S y = F.1 a := by
      intro a
      refine tors_lift p m hf _ ?_
      rw [pow_smul_eq p m, ← map_nsmul, hAm, map_zero]
    choose L hL1 hL2 using hex
    have hadd : ∀ a b, L (a + b) = L a + L b := by
      intro a b
      refine uq _ _ (hL1 _) (by rw [smul_add, hL1, hL1, add_zero]) ?_
      rw [hL2, map_add, map_add, hL2, hL2]
    refine ⟨⟨(AddMonoidHom.mk' L hadd).toIntLinearMap, fun g x => ?_⟩, ?_⟩
    · change L (τ g x) = ρ g (L x)
      refine uq _ _ (hL1 _) (by rw [← map_nsmul, hL1, map_zero]) ?_
      rw [hL2, ← padicCompletionRep_toCompletion, hL2]
      exact F.2 g x
    · apply Subtype.ext
      ext a
      exact hL2 a

theorem fin1 {C : Type} [AddCommGroup C] [Module ℤ_[p] C] [Module.Finite ℤ_[p] C] [Finite A]
    (ρ' : Representation ℤ_[p] Q C) (τ' : Representation ℤ_[p] Q A) : Finite (EquivariantLinearMap ρ' τ') := by
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := ℤ_[p]) (M := C)
  refine Finite.of_injective (fun (F : EquivariantLinearMap ρ' τ') (g : G) => F.1 g.1) fun a b h => ?_
  refine Subtype.ext (LinearMap.ext_on hG fun x hx => ?_)
  exact congrFun h ⟨x, hx⟩

end
end TorsionHomBijection

open PadicCompletionUniversal SeparatedTorsionStructure PadicCompletionFinite GroupNormTransfer TorsionHomBijection in
theorem algZ_of (p : ℕ) [Fact p.Prime] (h : CountingLemmaPadicGroupRing p) : CountingLemmaIntegralGroupRing p := by
  intro Q S A _ _ _ _ _ ρ τ N d m U hQ hN he hT hrk hAm
  obtain ⟨e⟩ := he
  obtain ⟨D, hfin⟩ := ex_dat e
  have hfC : Module.Finite ℤ_[p] (PadicCompletionQuotient p S) := fin_Cm D
  let _ := padicModuleOfTorsion p m hAm
  have hA : Sep p A := sep_of_killed m hAm
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQ
  have hcard : Fintype.card Q = p ^ k := by rw [← Nat.card_eq_fintype_card]; exact hk
  have hker : ∀ {s : S}, jm p S s = 0 → ∃ c : ℕ, c.Coprime p ∧ c • s = 0 := fun hs => ker_j D hs
  have hNB : NBr (padicCompletionRep p ρ) := by
    refine nBr_transfer ρ _ (jm p S) (fun g s => padicCompletionRep_toCompletion ρ g s) ?_ ?_ ?_ ?_ hN
    · intro x
      obtain ⟨s, w, hx⟩ := exists_approx_mod_prime_pow p k x
      exact ⟨s, w, by rw [hcard, ← pow_smul_eq p k]; exact hx⟩
    · intro w s hh
      exact cq k (hfin k) w s (by rw [← hcard]; exact hh)
    · intro s hs
      obtain ⟨b, hb⟩ := kq k hker s hs
      exact ⟨b • s, by rw [hcard]; exact hb, by rw [map_zsmul, hs, smul_zero]⟩
    · intro s hs h2
      exact kz k hker s hs (by rw [← hcard]; exact h2)
  have hmain := h Q (PadicCompletionQuotient p S) A (padicCompletionRep p ρ) (padicLinearRep hA τ) N hQ hNB (by rw [rank_Cm D]; exact hrk)
  have e2 := Equiv.ofBijective _ (hom2_bij hA ρ τ m hAm (hfin m) (kz m hker))
  have hf1 : Finite (EquivariantLinearMap ρ τ) :=
    have := fin1 (padicCompletionRep p ρ) (padicLinearRep hA τ)
    Finite.of_equiv _ (hom1 hA ρ τ).symm
  have hf2 : Finite (EquivariantLinearMap τ ρ) := by
    have := hfin m
    refine Finite.of_injective (fun (f : EquivariantLinearMap τ ρ) (a : A) =>
      (⟨f.1 a, by rw [← map_nsmul, hAm, map_zero]⟩ : {s : S // p ^ m • s = 0})) fun a b hab => ?_
    apply Subtype.ext
    ext x
    exact congrArg Subtype.val (congrFun hab x)
  refine ⟨hf1, hf2, ?_⟩
  rw [Nat.card_congr (hom1 hA ρ τ), Nat.card_congr e2]
  exact hmain

end PhiModuleTheory.X
end
