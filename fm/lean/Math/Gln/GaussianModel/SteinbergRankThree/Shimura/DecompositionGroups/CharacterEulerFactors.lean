import Gln.GaussianModel.SteinbergRankThree.Shimura.Ideles.LocalIdeles
import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.IdeleClassCharacters

noncomputable section
namespace SteinbergRankThree.Decomposition
open GaussianFoundations NumberField Filter GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement
open GaussianFoundations.Ideles (Place pnorm primeClass atFin pos)

variable {F : Type} [Field F] [NumberField F] {v w u : Place F} {c d : Ideles.Class F} {χ η : Ideles.Class F →ₜ* Circle}

def completion (v : Place F) : Subgroup (Ideles.Class F) := ((QuotientGroup.mk' _).comp (atFin v)).range

theorem isClosed_completion : IsClosed (completion v : Set (Ideles.Class F)) := (isClosedEmbedding_atFin (v := v)).isClosed_range

theorem primeClass_mem : primeClass v ∈ completion v := ⟨_, rfl⟩

theorem eq_of_mul_mem (a : c ∈ completion v) (b : d ∈ completion w) (m : c * d ∈ completion u) (p : 0 < pos c) (q : 0 ≤ pos d) : v = u := by
  obtain ⟨x, rfl⟩ := a; obtain ⟨y, rfl⟩ := b; obtain ⟨z, e⟩ := m
  replace e : atFin u z = atFin v x * atFin w y := (ideleClass_eq_iff_of_arch (by rw [Units.val_mul, map_mul, arch_atFin, arch_atFin, arch_atFin, one_mul])).1 e
  replace p : ‖x.1‖ < 1 := (Real.log_neg_iff x.norm_pos).1 (neg_pos.1 (p.trans_eq (SteinbergRankThree.pos_atFin x)))
  replace q : ‖y.1‖ ≤ 1 := (Real.log_nonpos_iff (norm_nonneg _)).1 (neg_nonneg.1 (q.trans_eq (SteinbergRankThree.pos_atFin y)))
  by_contra n
  have le : ‖(Ideles.fin v (atFin w y)).1‖ ≤ 1 := by
    obtain rfl | n := eq_or_ne v w
    exacts [by rwa [Ideles.fin_self], by simp [Ideles.fin_ne n]]
  have := congrArg (fun t => ‖(Ideles.fin v t).1‖) e
  simp only [map_mul, Ideles.fin_ne n, Ideles.fin_self, Units.val_one, norm_one, Units.val_mul, norm_mul] at this
  exact ((mul_le_of_le_one_right (norm_nonneg _) le).trans_lt p).ne' this

def Unramified (χ : Ideles.Class F →ₜ* Circle) (v : Place F) : Prop := ∀ c ∈ completion v, pos c = 0 → χ c = 1

theorem unramified_iff : Unramified χ v ↔ ∀ u : (v.adicCompletion F)ˣ, Valued.v u.1 = 1 → pull χ (atFin v u) = 1 := by
  refine Set.forall_mem_range.trans (forall_congr' fun u => imp_congr_left ?_)
  change pos (atFin v u : Ideles.Class F) = 0 ↔ _
  rw [SteinbergRankThree.pos_atFin, neg_eq_zero, ← Real.log_one, Real.log_injOn_pos.eq_iff u.norm_pos (by simp), le_antisymm_iff, le_antisymm_iff,
    Valued.toNormedField.norm_le_one_iff, Valued.toNormedField.one_le_norm_iff]

open Classical in
def euler (χ : Ideles.Class F →ₜ* Circle) (v : Place F) : ℂ := if Unramified χ v then χ (primeClass v) else 0

theorem Unramified.euler_mul (h : Unramified χ v) (η) : euler (η * χ) v = euler η v * χ (primeClass v) := by
  have : Unramified (η * χ) v ↔ Unramified η v := forall₃_congr fun c m z => by simp [h c m z]
  by_cases k : Unramified η v <;> simp [euler, this, k]

theorem exists_separating {S : Subgroup (Ideles.Class F)} (h : IsClosed (S : Set (Ideles.Class F))) (z : pos c = 0) (n : c ∉ S) :
    ∃ χ : Ideles.Class F →ₜ* Circle, (∀ u ∈ S, pos u = 0 → χ u = 1) ∧ χ c ≠ 1 := by
  let T : Subgroup (Ideles.Class F) := S ⊓ { carrier := {c | pos c = 0}, one_mem' := by simp, mul_mem' := by simp +contextual, inv_mem' := by simp }
  have closed : IsClosed (T : Set (Ideles.Class F)) := h.inter (isClosed_eq Ideles.continuous_pos continuous_const)
  have zero c (m : c ∈ T) : pos c = 0 := m.2
  let f := Ideles.toQuotient _ closed zero
  let _ : CommGroup (Ideles.quotient _ closed zero).ker := { mul_comm := fun _ _ => Subtype.ext (mul_comm' _ _) }
  let g := ContinuousMonoidHom.comp ⟨Zeros.toKer _, Zeros.continuous_toKer _⟩ f.map
  have ker {c} (z : pos c = 0) : g c = 1 ↔ c ∈ T := by
    rw [← Ideles.toQuotient_eq_one (closed := closed) (zero := zero), Subtype.ext_iff]
    change Flow.phase _ (f.map c) = 1 ↔ f.map c = 1
    conv_rhs => rw [← Flow.real_mul_phase _ (f.map c), f.pos_map, z, Flow.real_zero, one_mul]
  obtain ⟨χ, h⟩ := exists_char (a := g c) fun e => n ((ker z).1 e).1
  exact ⟨χ.comp g, fun u m z => (congrArg χ ((ker z).2 ⟨m, z⟩)).trans (map_one χ), h⟩

theorem exists_primitive (χ : Ideles.Class F →ₜ* Circle) : ∃ ψ : Hecke F, ψ.Primitive ∧ Matches χ ψ ∧ ∀ v : Place F, ψ.χ v.asIdeal = euler χ v := by
  obtain ⟨φ, same, unram⟩ := exists_hecke (pull χ) (pull_diag χ)
  obtain ⟨ψ, prim, le, -, -, eq⟩ := φ.exists_primitive
  obtain ⟨η, triv, val, -⟩ := exists_idelic ψ
  have all := ext_uniformizer (pull_diag χ) triv φ.ne_bot fun v ϖ c e => Circle.ext <| by
    rw [same v ϖ c e, val v ϖ (Hecke.coprime_mono c le), eq _ c]; simp [ord, e]
  have m : Matches χ ψ := fun v ϖ c e => by rw [all, val v ϖ c]; simp [ord, e]
  refine ⟨ψ, prim, m, fun v => ?_⟩
  rw [euler, unramified_iff]; split_ifs with h
  · exact (m.prime (Hecke.coprime_mono ((unram v).1 h) le)).symm
  · exact ψ.eq_zero _ fun c => h fun u e => Circle.ext (by rw [all, val v u c]; simp [ord, e])

theorem exists_xi (χ : Ideles.Class F →ₜ* Circle) (h : ∀ τ : ℝ, (∀ c, χ c = normChar F τ c) → τ = 0) :
    ∃ (ψ : Hecke F) (m : ℕ) (Λ : ℂ → ℂ), ψ.IsXi m 0 Λ ∧ ∀ v : Place F, ψ.χ v.asIdeal = euler χ v := by
  obtain ⟨ψ, prim, same, e⟩ := exists_primitive χ
  obtain ⟨m, τ, Λ, xi⟩ := ψ.exists_xi prim
  refine ⟨ψ, m, Λ, ?_, e⟩
  obtain rfl | n := eq_or_ne m 0
  · refine ⟨by simp, by simp, xi.entire, fun b => ?_, xi.symm, fun l => by simpa using xi.eq l⟩
    obtain ⟨C, le⟩ := xi.growth b
    refine ⟨|C| * (1 + |τ|) ^ 2, fun s l => (le s l).trans ?_⟩
    rw [mul_assoc, ← mul_pow]
    have : ‖s - τ * Complex.I‖ ≤ ‖s‖ + |τ| := (norm_sub_le ..).trans (by simp)
    gcongr
    · exact le_abs_self C
    · simp only [Complex.ofReal_zero, zero_mul, sub_zero]; nlinarith [abs_nonneg τ, norm_nonneg s]
  · rwa [h τ fun c => Circle.ext ((same.isPower_iff.1 (xi.power n).1 c).trans (normChar_apply ..).symm)] at xi

theorem eventually_euler (χ : Ideles.Class F →ₜ* Circle) : ∀ᶠ v in cofinite, euler χ v = χ (primeClass v) :=
  let ⟨ψ, _, m, e⟩ := exists_primitive χ
  (Ideal.finite_factors ψ.ne_bot).eventually_cofinite_notMem.mono fun v n => ((m.prime (coprime_iff.2 n)).trans (e v)).symm

end SteinbergRankThree.Decomposition
