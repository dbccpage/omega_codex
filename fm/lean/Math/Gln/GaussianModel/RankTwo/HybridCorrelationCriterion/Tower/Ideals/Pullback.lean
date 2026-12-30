import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.SchwarzLemma
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.Lemmas

set_option linter.unusedSectionVars false
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass

section
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {ι ι' : Type} [Fintype ι] [Fintype ι'] [Nonempty ι] [Nonempty ι']
  (𝓕 : Varieties (fun _ : ℕ => Ω) ι) (𝓖 : Varieties (fun _ : ℕ => Ω') ι') (σ : SitedFieldEmbedding Ω Ω') {K X : ℕ → SubsystemClass Ω}

structure Carries (φ : NS 𝓕 →ₗ[ℝ] NS 𝓖) : Prop where
  filter : 𝓖.𝒰 = 𝓕.𝒰
  const (n) {C : Ω.Sub Unit} : 𝓕.const n C → 𝓖.const n (σ C)
  rational {X : _} : 𝓕.Rational X → 𝓖.Rational fun n => σ.sysMap (X n)
  cls {X : _} : 𝓕.Rational X → φ (NS.cls 𝓕 X) = NS.cls 𝓖 fun n => σ.sysMap (X n)

variable {𝓕 𝓖 σ} {φ : NS 𝓕 →ₗ[ℝ] NS 𝓖} (h : Carries 𝓕 𝓖 σ φ)
include h

theorem Carries.limShare (X : ℕ → SubsystemClass Ω) : limShare 𝓖 (fun n => σ.subsystemMap (X n)) = limShare 𝓕 X := by simp [Hybrid.limShare, Varieties.lim, h.filter]

theorem Carries.isPart (x : IsPart 𝓕 X) : IsPart 𝓖 fun n => σ.subsystemMap (X n) := by
  obtain ⟨C, N, A, rfl⟩ := exists_subsystemClassMk X
  simp only [SitedFieldEmbedding.subsystemMap_subsys]
  exact isPart_subsystemClassMk (by simpa using h.rational x.2) (h.filter ▸ x.1.mono fun n o => ⟨h.const n (over_subsystemClassMk.1 o).1, σ.mono (over_subsystemClassMk.1 o).2.1⟩)

theorem Carries.isIdeal (x : IsIdeal 𝓕 X) : IsIdeal 𝓖 fun n => σ.subsystemMap (X n) := ⟨h.isPart x.1, (h.limShare X).trans x.2⟩

theorem Carries.divisor (x : IsPart 𝓕 X) : divisor 𝓖 (fun n => σ.subsystemMap (X n)) = φ (divisor 𝓕 X) := by
  simp only [Hybrid.divisor, h.limShare, map_sub, map_smul, h.cls x.2, SitedFieldEmbedding.whole_subsystemMap, SitedFieldEmbedding.sub_subsystemMap]
  obtain z | p := x.share_mem.1.eq_or_lt
  exacts [by simp [← z], by rw [h.cls (x.rational p)]]

theorem Carries.localShare (k : IsPart 𝓕 K) (x : IsPart 𝓕 X) :
    localShare 𝓖 (fun n => σ.subsystemMap (K n)) (fun n => σ.subsystemMap (X n)) = φ (localShare 𝓕 K X) := by
  simp only [Hybrid.localShare, map_sub, ← h.divisor k, ← h.divisor (k.add x)]; simp [Pi.add_def]

end

namespace Multi
variable {A : Multi} {u : ℕ → ℕ} {n : ℕ} [NeZero n] {j : Fin n} {K X : ℕ → SubsystemClass (Fun A.k)} {t : ℝ}

theorem sum_lift_rulings : ∑ j : Fin n, A.lift u j ((A.S j).V.family.scale u).rulings = NS.H _ := by
  simp only [NS.H, Varieties.rulings, map_sum, lift_ruling, Fintype.sum_prod_type]

theorem lift_le_of_short {ξ : ((A.S j).V.family.scale u).Cl} (h : Short (NS.mk ξ) t) : A.lift u j ξ ≤ t • NS.H _ := by
  obtain ⟨p, a, b⟩ := h
  rw [deg_mk_mul_mk] at a b
  have := lift_nonneg (A := A) (u := u) (j := j) (ξ := t • Varieties.rulings _ - ξ) ?_ ?_
  · rw [map_sub, map_smul, sub_nonneg] at this
    refine this.trans (smul_le_smul_of_nonneg_left ?_ p)
    rw [← sum_lift_rulings]
    exact Finset.single_le_sum (f := fun j : Fin n => A.lift u j (Varieties.rulings _)) (fun _ _ => by simpa using lift_mono (Varieties.nef_rulings _).nonneg) (Finset.mem_univ j)
  all_goals
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, Varieties.dot_rulings_self, Varieties.dot_comm _ ξ]; nlinarith

theorem const_pull {C : (Fun A.k).Sub Unit} (c : (A.S j).V.const C) : (A.var n).const (Fun.value A.k j C) := by
  rw [(A.S j).const_eq] at c
  obtain ⟨C, -, rfl⟩ := c
  rw [var_const]; exact ⟨C, trivial, (Fun.value_const j C).symm⟩

variable (A u j) in
theorem exists_carries : ∃ φ, Carries ((A.S j).V.family.scale u) (A.scaled u n) (Fun.value A.k j) φ ∧ ∀ ξ, φ (NS.mk ξ) = A.lift u j ξ := by
  obtain ⟨s, hs⟩ := (NS.mk (𝓕 := (A.S j).V.family.scale u)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 NS.mk_surjective)
  have le {ξ η} (e : NS.mk ξ = NS.mk η) : A.lift u j ξ ≤ A.lift u j η := by
    simpa using lift_le_of_short (ξ := ξ - η) (t := 0) (by constructor <;> simp [e])
  have e (ξ) : (A.lift u j ∘ₗ s) (NS.mk ξ) = A.lift u j ξ := (le congr($hs (NS.mk ξ))).antisymm (le congr($hs.symm (NS.mk ξ)))
  exact ⟨_, ⟨rfl, fun _ _ => const_pull, (A.pull u j).rational, fun x => (e _).trans (lift_cls x)⟩, e⟩

theorem isPart_value (x : IsPart ((A.S j).V.family.scale u) X) : IsPart (A.scaled u n) fun i => (Fun.value A.k j).subsystemMap (X i) :=
  (exists_carries A u j).elim fun _ h => h.1.isPart x

theorem isIdeal_value (x : IsIdeal ((A.S j).V.family.scale u) X) : IsIdeal (A.scaled u n) fun i => (Fun.value A.k j).subsystemMap (X i) :=
  (exists_carries A u j).elim fun _ h => h.1.isIdeal x

theorem localShare_value_le (k : IsIdeal ((A.S j).V.family.scale u) K) (x : IsPart ((A.S j).V.family.scale u) X) (_ : 0 ≤ t)
    (h : Short (localShare ((A.S j).V.family.scale u) K X) t) :
    localShare (A.scaled u n) (fun i => (Fun.value A.k j).subsystemMap (K i)) (fun i => (Fun.value A.k j).subsystemMap (X i)) ≤ t • NS.H _ := by
  obtain ⟨φ, c, e⟩ := exists_carries A u j
  obtain ⟨ξ, f⟩ := NS.mk_surjective (localShare ((A.S j).V.family.scale u) K X)
  rw [c.localShare k.1 x, ← f, e]; exact lift_le_of_short (f ▸ h)

theorem divisor_value_eq_zero (x : IsPart ((A.S j).V.family.scale u) X) (h : divisor ((A.S j).V.family.scale u) X = 0) :
    divisor (A.scaled u n) (fun i => (Fun.value A.k j).subsystemMap (X i)) = 0 := by
  obtain ⟨φ, c, -⟩ := exists_carries A u j
  rw [c.divisor x, h, map_zero]

end Multi
end RankTwoForms.Hybrid
