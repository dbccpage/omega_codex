import Gln.GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodes
import Gln.GaussianModel.LanglandsGroup.Models.Scale.LargeMatrices
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.Rescaling
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.NumberFields.Model.Main
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.NumberFields.MarkedLine.Main

namespace LanglandsGroupTheory.AnyScale
open GaussianFoundations GaussianFoundations.Motives Maass Filter Topology NumberField Module
open GaussianFoundations.Theta (IsTheta)
open GaussianFoundations.Theta.Marks (HasCharges)
variable {τ : Scale} {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {C : ℝ} (W : AllFields τ L)

theorem exists_degreeRescaled (i : K →+* Qbar) :
    ∃ 𝓜 : LargeMatrices K (DegreeRescaled L (AllFields.degree K)), ∀ v, DegreeRescaled.div (𝓜.div v) = (W.wide i).div v :=
  (exists_large ((W.wide i).rescaleDegree _) (by simp [finrank_pos.ne'])).imp fun _ h v => by rw [h, Wide.div_rescaleDegree]

theorem exists_scaling (i : K →+* Qbar) :
    ∃ 𝓜 : LargeMatrices K (DegreeRescaled L (AllFields.degree K)), Nonempty (Fields.Scaling 𝓜 fun 𝔭 => W.part i (some 𝔭)) :=
  (exists_degreeRescaled W i).imp fun 𝓜 e => ⟨{
    toEmb := DegreeRescaled.val.toEmb
    ht_le h := ⟨h, le_mul_of_one_le_left (ht_nonneg ((DegreeRescaled.finiteHeight_iff_val _).1 h)) (Nat.one_le_cast.2 (AllFields.degree K).2)⟩
    distAt_le := ⟨finrank ℚ K, mod_cast finrank_pos, fun t p 𝔭 X Y => by
      rw [DegreeRescaled.distAt_eq X, map_smul, AllFields.part, smul_smul, mul_comm, e]
      have l : (Motives.Fields.NumberFieldEmbedding.weight (some 𝔭) * t : ℝ) ≤ finrank ℚ K * t := by gcongr; exact Motives.Fields.NumberFieldEmbedding.weight_le 𝔭
      exact distAt_smul_mono _ _ ((W.wide i).div_nonneg _) (mul_pos (Adic.weight_cast_pos _) p) l⟩ }⟩

theorem exists_rate (H : HasCharges L C) (i : K →+* Qbar) {N : ℕ} (n : N ≠ 0) : ∃ b : ℕ → ℝ,
    ∀ {e : ℕ → ℕ+} {𝒰} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun n => e n) L'), (∀ᶠ n in atTop, b n ≤ e n) →
      ∃ M A, IsTheta (RayClassTheory.spotDiv (.stretch Λ fun _ => W) i) M A ∧ ∀ u, A u = A 1 → u ∈ Ideles.U K N := by
  obtain ⟨𝓜, div⟩ := exists_degreeRescaled W i
  refine (eventually_atTop.1 (eventually_isTheta 𝓜 (DegreeRescaled.hasCharges H) n)).imp fun b h e 𝒰 L' _ Λ l => ?_
  have d := finrank_pos (R := ℚ) (M := K)
  obtain ⟨Λ', t⟩ := RayClassTheory.exists_adjusted Λ (AllFields.degree K) (c' := fun n => max (b n) (finrank ℚ K * e n)) (fun n => by positivity)
    (Λ.le_atTop (l.mono fun n l => max_eq_right (l.trans (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 d)))))
  refine h _ (fun _ => le_max_left ..) Λ' _ fun n p => DegreeRescaled.div.injective ?_
  rw [t, map_smul, div]
  simp [smul_smul, d.ne']

theorem exists_ground (charges : HasCharges L C) :
    ∃ (e : ℕ → ℕ+) (L₀ : Lin) (_ : World L₀) (Λ : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => e n) L₀),
      (∀ n : ℕ, (n + 1).factorial ∣ (e n : ℕ)) ∧ Nonempty (RayClassTheory.Ground (.stretch Λ fun _ => W)) := by
  obtain ⟨rat, div⟩ := exists_large W.rat W.unit_rat
  let B : Fields.Base L := ⟨W.splitting, ⟨C, charges⟩, rat, fun _ => congrFun div _⟩
  obtain ⟨a, fast⟩ := eventually_atTop.1 B.eventually_theta
  choose b code using fun k : {K : Subfield Qbar // NumberField K} × ℕ+ => have := k.1.2; exists_rate W charges k.1.1.subtype k.2.ne_zero
  obtain ⟨num, inj⟩ := exists_injective_nat ({K : Subfield Qbar // NumberField K} × ℕ+)
  have (n : ℕ) : ∃ e : ℕ+, (n + 1).factorial ∣ e ∧ a n ≤ e ∧ ∀ k ∈ num ⁻¹' .Iic n, b k n ≤ e := by
    have t : Tendsto (fun m : ℕ => (((n + 1).factorial * (m + 1) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun m => m.le_succ.trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))) tendsto_id)
    obtain ⟨m, h⟩ := (t.eventually ((eventually_ge_atTop (a n)).and (((Set.finite_Iic n).preimage inj.injOn).eventually_all.2 fun k _ => eventually_ge_atTop (b k n)))).exists
    exact ⟨⟨_, by positivity⟩, ⟨m + 1, rfl⟩, h⟩
  choose e d l big using this
  obtain ⟨L₀, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun n => e n) Nat.hyperfilter_le_atTop (by simp)
  obtain ⟨S, Θ, primes, term⟩ := fast (fun n => e n) l Λ
  obtain rfl := AllFields.splitting_stretch Λ (fun _ => W) term
  refine ⟨e, L₀, _, Λ, d, ⟨Θ, primes.symm, fun n g ne => ?_, fun {F} _ _ i N n => ?_⟩⟩
  · obtain ⟨_, ⟨ψ⟩⟩ := exists_scaling W (algebraMap (Motives.Fields.layer n) Qbar)
    exact Fields.exists_fieldCode ψ Λ (term · n) (Motives.Fields.Splitting.divisorDegree_part_pos _ n) (DegreeRescaled.hasCharges charges)
      (fun n => (d n).imp fun _ h => mod_cast h) ne
  have k : NumberField i.fieldRange := .of_ringEquiv _ _ i.rangeRestrictFieldEquiv
  obtain ⟨M, A, h, faithful⟩ := code (⟨_, k⟩, ⟨N, Nat.pos_of_ne_zero n⟩) Λ ((eventually_ge_atTop _).mono (big · _))
  exact RayClassTheory.nonempty_ideleCode i.rangeRestrictFieldEquiv _ _ h faithful

end LanglandsGroupTheory.AnyScale
