import Gln.GaussianModel.SteinbergForms.Definite.Forms.Eigenforms
import Gln.GaussianModel.SteinbergForms.Definite.Forms.HeckeMultiplication
import Gln.GaussianModel.SteinbergForms.Crossing.Eigenform.TracePreservingTranslate
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.DegreeOnePrimes
import Gln.GaussianModel.Foundations.ArtinReciprocity.DirichletRayClassCharacters
import Mathlib.Algebra.Module.Submodule.Union

noncomputable section
namespace SteinbergForms.Definite
open Crossing Filter GaussianFoundations.Ideles MeasureTheory Module

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {W : Submodule ℂ V} [FiniteDimensional ℂ W] {x : V} (ne : x ≠ 0)
include ne

theorem Forms.finrank_map_lt {f : End ℂ V} (mem : x ∈ W) (zero : f x = 0) : finrank ℂ (W.map f) < finrank ℂ W := by
  rw [← LinearMap.range_domRestrict, ← (f.domRestrict W).finrank_range_add_finrank_ker]
  exact Nat.lt_add_of_pos_right (finrank_pos_iff_exists_ne_zero.2 ⟨⟨⟨x, mem⟩, zero⟩, fun z => ne (congrArg (·.1.1) z)⟩)

theorem Forms.exists_basis {S : Set V} (mem : x ∈ S) (le : S ⊆ W) (ge : W ≤ .span ℂ S) :
    ∃ (r : ℕ) (σ : Fin (r + 1) → V), σ 0 = x ∧ (∀ j, σ j ∈ S) ∧ LinearIndependent ℂ σ ∧ finrank ℂ W ≤ r + 1 := by
  obtain ⟨B, sub, first, span, free⟩ := exists_linearIndepOn_id_extension (K := ℂ) (s := {x}) (.singleton ne) (Set.singleton_subset_iff.2 mem)
  have : Finite B := (LinearIndependent.of_comp (v := fun x : B => (⟨x.1, le (sub x.2)⟩ : W)) W.subtype free).finite
  obtain ⟨r, σ, zero⟩ : ∃ (r : ℕ) (σ : Fin (r + 1) ≃ B), (σ 0).1 = x := by
    obtain ⟨_ | r, ⟨σ⟩⟩ := Finite.exists_equiv_fin B
    exacts [(σ ⟨_, first rfl⟩).elim0, ⟨r, (Equiv.swap 0 (σ ⟨_, first rfl⟩)).trans σ.symm, by simp⟩]
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range (Subtype.val ∘ σ))
  exact ⟨r, Subtype.val ∘ σ, zero, fun j => sub (σ j).2, LinearIndependent.comp free σ σ.injective,
    (Submodule.finrank_mono (t := .span ℂ (.range (Subtype.val ∘ σ))) (ge.trans (Submodule.span_le.2 (by simpa using span)))).trans
      ((finrank_range_le_card _).trans (Fintype.card_fin _).le)⟩

end

variable [Datum] {U : Wide} {e : LeafGroup → ℝ} {a : Place F → ℂ} {φ : (Full D)ˣ → ℂ}

namespace Forms

def forms (hasse : HassePrinciple) (a : Place F → ℂ) : Submodule ℂ auto := .ofLinearComb {φ | IsForm a φ.1}
  ⟨0, continuous_const, fun _ _ => rfl, ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun a b => (hasse.two a b).elim, ⟨1, one_ne_zero, fun _ _ _ => rfl⟩,
    .of_forall fun _ _ _ _ _ _ => hasTrace_iff.2 ⟨fun _ _ _ => rfl, by simp⟩⟩ fun φ (f : IsForm ..) ψ (g : IsForm ..) c d => by
  obtain ⟨M, pos, l⟩ := f.level
  obtain ⟨N, pos', l'⟩ := g.level
  have s := (c • φ + d • ψ).2
  refine ⟨s.1, s.2, ⟨s.3, fun _ _ m e => by simp [f.fixed.ramified _ m e, g.fixed.ramified _ m e]⟩, fun a b => (hasse.two a b).elim,
    ⟨_, mul_ne_zero pos pos', fun _ k m => by simp [l _ k (level_le (dvd_mul_right ..) m), l' _ k (level_le (dvd_mul_left ..) m)]⟩, ?_⟩
  filter_upwards [f.trace, g.trace] with v f g p _ P e i
  obtain ⟨u, a⟩ := hasTrace_iff.1 (f p P e i)
  obtain ⟨v, b⟩ := hasTrace_iff.1 (g p P e i)
  exact hasTrace_iff.2 ⟨fun g _ m => by simp [u g m, v g m], by rw [map_add, map_smul, map_smul, a, b]; module⟩

theorem exists_lives (hasse : HassePrinciple) (t : IsTest U e) (f : IsForm a φ) (ne : act e φ 1 ≠ 0) : ∃ ψ, IsForm a ψ ∧ ∀ h ∈ U.group, act e ψ h ≠ 0 := by
  obtain ⟨N, pos, l⟩ := f.level
  have := U.finite pos
  let S := ((steady N).subgroupOf U.group).normalCore
  let V : Submodule ℂ auto := forms hasse a ⊓ ⨅ s : S, (shift s.1.1).eqLocus 1
  have mem (h : U.group) : shift h.1 ⟨φ, isAuto f⟩ ∈ V := ⟨f.mul_right h, (Submodule.mem_iInf _).2 fun s => Subtype.ext <| funext fun g => by
    obtain ⟨-, z, k, m, e⟩ := s.2 h⁻¹
    have : φ (g * h.1 * (central z * k)) = φ (g * h.1) := by rw [← (commute_central ..).left_comm, f.fixed.central, l _ _ m]
    simpa [e, mul_assoc] using this⟩
  let L (h) : auto →ₗ[ℂ] ℂ := LinearMap.proj 1 ∘ₗ res ∘ₗ action t ∘ₗ shift h
  obtain ⟨ψ, ⟨g, inv⟩, all⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists (K := ℂ) (M := auto) V (fun q : U.group ⧸ S => L q.out.1)
    fun q => ⟨_, mem q.out⁻¹, show act e (fun g => φ (g * q.out.1 * q.out.1⁻¹)) 1 ≠ 0 by simpa⟩
  refine ⟨ψ, g, fun h m => ?_⟩
  obtain ⟨s, o⟩ := QuotientGroup.mk_out_eq_mul S ⟨h, m⟩
  have : act e (shift (QuotientGroup.mk (s := S) ⟨h, m⟩).out.1 ψ).1 1 ≠ 0 := all _
  rw [o, Subgroup.coe_mul, map_mul, End.mul_apply, show shift s.1.1 ψ = ψ from (Submodule.mem_iInf _).1 inv s] at this
  rwa [← one_mul h, t.act_mul m]

theorem exists_rigid (t : IsTest U e) (hasse : HassePrinciple) (f : IsForm a φ) (ne : act e φ 1 ≠ 0) : ∃ e, IsTest U e ∧ act e φ 1 ≠ 0 ∧
    ∀ᶠ v in cofinite, ∀ (p) [Fact p.Prime] (P : SplitPrime D p), P.place = v → P.full.Integral → ∀ c, ∀ ψ ∈ image e, ψ ≠ 0 → heckeOperatorOnForms P c ψ = 0 → p ^ m * ‖a v‖ ^ 2 = c := by
  obtain ⟨e, ⟨t, ne⟩, least⟩ := (measure fun e => finrank ℂ (image e)).wf.has_min {e | IsTest U e ∧ act e φ 1 ≠ 0} ⟨e, t, ne⟩
  refine ⟨e, t, ne, ?_⟩
  have := t.finite
  have i := t.isFinite.integrable
  filter_upwards [eventually_isTest t, (t.isForm hasse f).trace] with v test tr p _ P eq int c ψ mem nz zero
  refine by_contra fun no => least (times P e c) ⟨test p P eq int c, fun z => ?_⟩ ((Submodule.finrank_mono (image_times i)).trans_lt (finrank_map_lt nz mem zero))
  have := (congrFun (conv_times (P := P) (c := c) i (isAuto f).isPeriodic) 1).symm.trans z
  rw [heckeSquareSub_apply, sub_eq_zero] at this
  exact no (Complex.ofReal_injective (mul_right_cancel₀ ne ((sum_square ((isAuto f).act i) (tr p P eq int) 1).symm.trans this)))

theorem frequently_prime : ∃ᶠ v : Place F in cofinite, (pnorm v).Prime := by
  refine frequently_cofinite_iff_infinite.2 (.of_image pnorm (Set.infinite_of_forall_exists_gt fun N => ?_))
  obtain ⟨q, p, l, -⟩ := GaussianFoundations.Artin.Ray.exists_prime (F := F) (r := 2) (ψ := fun _ => 1) (B := ℕ) ⟨one_lt_two, fun _ _ => rfl, fun _ _ => rfl⟩ (𝔞 := ⊤) (by simp [GaussianFoundations.Artin.Away]) N
  exact ⟨_, ⟨⟨q, Ideal.isPrime_of_irreducible_absNorm p, fun e => p.ne_zero (by simp [e])⟩, p, rfl⟩, l⟩

end Forms
open Forms

theorem IsTest.exists_family (hasse : HassePrinciple) (t : IsTest U e) (f : IsForm a φ) (ne : act e φ 1 ≠ 0) (ramanujan : ∀ᶠ v in cofinite, ‖a v‖ ≤ n) :
    ∃ e, IsTest U e ∧ ∫ u, e u = 0 ∧ Nonempty (Family U e a) := by
  obtain ⟨e, t, ne, rigid⟩ := exists_rigid t hasse f ne
  have i := t.isFinite.integrable
  refine ⟨e, t, by_contra fun no => ?_, ?_⟩
  · obtain ⟨v, prime, rigid, split, small, big⟩ :=
      (frequently_prime.and_eventually (rigid.and (Fibres.eventually_splitPrime.and (ramanujan.and (Fibres.tendsto_pnorm.eventually_gt_atTop (n ^ 2)))))).exists
    generalize pnorm v = p at *
    have := Fact.mk prime
    obtain ⟨P, eq, int⟩ := split p rfl
    obtain ⟨c, pos, map⟩ := exists_map_toGc
    have nz : ∫ g, e (Full.toGc g) ≠ 0 := by
      rw [← integral_map Full.isOpenQuotientMap_toGc.continuous.aemeasurable t.continuous.aestronglyMeasurable, map]; simp [no, pos.ne']
    have := rigid p P eq int (valency p ^ 2) (conv e 1) ((mem_image i).2 ⟨1, ⟨continuous_const, fun _ _ => rfl⟩, rfl⟩)
      (fun z => nz (by simpa [conv, integral_complex_ofReal] using congrFun z 1)) (funext fun _ => by simp [heckeSquareSub_apply, conv, sq])
    replace this : valency p ^ 2 ≤ p ^ m * n ^ 2 := by rify; grw [← this, small]; simp
    grw [← show p ^ m ≤ valency p from Finset.single_le_sum (f := (p ^ ·)) (by simp) (Finset.self_mem_range_succ m), sq] at this
    exact big.not_ge ((Nat.le_self_pow (NeZero.ne m) p).trans (Nat.le_of_mul_le_mul_left this (pow_pos prime.pos m)))
  obtain ⟨ψ, f, lives⟩ := exists_lives hasse t f ne
  let ρ (φ) (x : NormOneGroup D FullAdeleRing) := act e φ x
  have := t.finite
  obtain ⟨r, σ, zero, sub, free, le⟩ := Forms.exists_basis (W := image e) (x := ρ ψ) (S := {f | ∃ b φ, IsForm b φ ∧ ρ φ = f}) (fun z => lives 1 (one_mem _) (congrFun z 1))
    ⟨a, ψ, f, rfl⟩ (by rintro _ ⟨_, φ, f, rfl⟩; exact res_mem t ⟨φ, isAuto f⟩) (image_le t hasse)
  have all (j) : ∃ b φ, IsForm b φ ∧ ρ φ = σ j ∧ (j = 0 → b = a ∧ φ = ψ) := by
    obtain rfl | ne := eq_or_ne j 0
    exacts [⟨a, ψ, f, zero.symm, by simp⟩, by simpa [ne] using sub j]
  choose b φ form eq start using all
  obtain rfl : (fun j => ρ (φ j)) = σ := funext eq
  refine ⟨r, b, φ, form, fun j => ?_, le, free, (start 0 rfl).1, fun m => ⟨1, by simpa [start] using lives _ m⟩⟩
  filter_upwards [rigid, Fibres.eventually_splitPrime, (t.isForm hasse (form j)).trace] with v rigid split tr prime
  generalize pnorm v = p at split prime
  have := Fact.mk prime
  obtain ⟨P, place, int⟩ := split p rfl
  simpa [prime.ne_zero] using (rigid p P place int (p ^ m * ‖b j v‖ ^ 2) (ρ (φ j)) (res_mem t ⟨_, isAuto (form j)⟩) (free.ne_zero j)
    (funext fun x => (heckeSquareSub_apply x).trans (sub_eq_zero.2 (sum_square ((isAuto (form j)).act i) (tr p P place int) x)))).symm

end SteinbergForms.Definite
