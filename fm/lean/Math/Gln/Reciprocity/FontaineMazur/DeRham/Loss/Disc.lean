import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Local
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Mean
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.Disc

noncomputable section

open Filter Set NumberField IsDedekindDomain
open RealFiltration (const)
open scoped BigOperators

namespace FontaineMazurTheory.DeRham.Jet.HasDifferent

variable {Γ : Type} [Fintype Γ] [Nonempty Γ] [DecidableEq Γ] {Λ : DepthSpace} {G : Ground Λ} {F : Type} [Field F] [NumberField F]
  {P : PrimeDepths Λ} {V : FieldDepths P F} (Φ : Formats G V) {𝔭 : HeightOneSpectrum (𝓞 F)} {z : Γ → 𝓞 F} {𝔡 b : ℕ} {r : 𝓞 F}
  (hz : HasDifferent 𝔭.asIdeal z 𝔡)
include hz

theorem extend_loss_eq (mem : r ∈ 𝔭.asIdeal ^ b) (notMem : r ∉ 𝔭.asIdeal ^ (b + 1)) :
    extend (loss Φ 𝔭 (b + 𝔡) (disc 𝔭.asIdeal z r)) = extend (loss Φ 𝔭 𝔡 (disc 𝔭.asIdeal z 1)) := by
  refine funext fun y => congrArg (limUnder atTop) (funext fun R => congrArg lim (Filter.map_congr ?_))
  filter_upwards [eventually_ge_atTop (R : ℝ), eventually_gt_atTop 0] with a le pos
  have unit := size_pos (place_pos V 𝔭)
  have hy (γ) := lowered_mem ((y γ).isBounded_truncate R) le
  obtain ⟨n, h, h'⟩ := ((con_line Φ hz mem notMem (by positivity) hy (lt_add_one _)).and
    (con_line Φ hz (r := 1) (b := 0) (by simp) (by simpa using 𝔭.isPrime.one_notMem) (by positivity) hy (lt_add_one _))).exists
  rw [eq_add_of_sub_eq (h.symm.trans h')]
  push_cast
  field_simp
  ring

theorem exists_energy [G.Perms] : ∃ L : Energy G Γ (V 𝔭) (10 * 𝔡), L.toFun = extend (loss Φ 𝔭 𝔡 (disc 𝔭.asIdeal z 1)) ∧
    ∀ {y : Γ → RealFiltration G.Sub} {a δ : ℝ}, 0 < a → (∀ γ, y γ ∈ Icc (const (-a)) (const 0)) → 2 * 𝔡 * a < δ → ∀ᶠ n : ℝ in atTop,
      n / Fintype.card Γ * Transfer.con (δ • V 𝔭) .univ (fun γ => Transfer.sections (Φ.lineSub n (.some (z γ))) (y γ)) =
        size (V 𝔭) * (𝔡 / 2 * 𝔼 γ, ‖y γ‖ ^ 2 - L y) := by
  obtain ⟨r, mem, notMem⟩ : ∃ r ∈ 𝔭.asIdeal ^ 𝔡, r ∉ 𝔭.asIdeal ^ (𝔡 + 1) := ⟨_, hz (Classical.arbitrary Γ)⟩
  have hY := Kummer.Jets.isSystem_disc 𝔭 hz mem notMem le_rfl
  have unit := size_pos (place_pos V 𝔭)
  refine ⟨(hY.isEnergy Φ).extend.mono (by push_cast; linarith [𝔡.cast_nonneg (α := ℝ)]), hz.extend_loss_eq Φ mem notMem,
    fun {y a δ} pos hy deep => (con_line Φ hz mem notMem pos hy deep).mono fun n eq => ?_⟩
  rw [eq, Energy.mono_toFun, IsEnergy.extend_toFun, extend_eq (a := a) fun γ => ⟨(hy γ).1, (hy γ).2.trans (Pairing.const_mono pos.le)⟩,
    hY.loss_eq Φ pos hy]
  push_cast
  field_simp
  ring

end FontaineMazurTheory.DeRham.Jet.HasDifferent
