import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FlickerUnfolding.Orbits
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FlickerUnfolding.LastRows
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FlickerUnfolding.Chains

noncomputable section
namespace AutomorphicGLn.Family.FlickerUnfolding
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  [IsImaginaryQuadratic k] {F : G k n → ℂ} {δ : k}
open Matrix

theorem exists_lead (hn : 0 < n) (hδ : ∀ x : ℚ, δ ≠ x) : ∃ lead : (Fin n → k) → Fin n → ℚ, (∀ v, lead v = 0 → v = 0) ∧
    (∀ v (γ : GL (Fin n) ℚ), lead (v ᵥ* γ.1.map Rat.cast) = lead v ᵥ* γ.1) ∧ ∀ f : (Fin n → k) → ℂ, Summable f →
      ∑' v : {v // lead v = lastBasis}, f v = f lastBasis + (f (fun j => δ * lastBasis j) +
        ∑' b : {b : Fin n → ℚ // b ≠ 0}, f fun j => lastBasis j + δ * b.1 j) := by
  obtain ⟨re, im, sum, parts⟩ := exists_parts hδ
  let e : (Fin n → k) ≃ (Fin n → ℚ) × (Fin n → ℚ) := ⟨fun v => (re ∘ v, im ∘ v), fun p j => p.1 j + δ * p.2 j,
    fun v => funext fun j => sum _, fun p => Prod.ext (funext fun j => (parts ..).1) (funext fun j => (parts ..).2)⟩
  have lin (f : k →ₗ[ℚ] ℚ) (v : Fin n → k) (A : Matrix (Fin n) (Fin n) ℚ) : f ∘ (v ᵥ* A.map Rat.cast) = (f ∘ v) ᵥ* A := by
    ext j
    simp only [Function.comp, vecMul, dotProduct, map_apply, mul_comm (v _), ← Rat.smul_def, map_sum, map_smul]
    simp [mul_comm]
  have cast (j : Fin n) : ((lastBasis j : ℚ) : k) = lastBasis j := by unfold lastBasis; split_ifs <;> simp
  have ne : (lastBasis : Fin n → ℚ) ≠ 0 := Function.ne_iff.2 ⟨⟨n - 1, by omega⟩, by simp [lastBasis]; omega⟩
  let lead (v) := if (e v).1 = 0 then (e v).2 else (e v).1
  refine ⟨lead, fun v h => ?_, fun v γ => ?_, fun f hf => ?_⟩
  · have : e v = 0 := by simp only [lead] at h; split_ifs at h with z; exacts [Prod.ext z h, (z h).elim]
    rw [← e.symm_apply_apply v, this]
    ext; simp [e]
  · have z (a : Fin n → ℚ) : a ᵥ* γ.1 = 0 ↔ a = 0 := (vecMul_injective_of_isUnit γ.isUnit).eq_iff' (zero_vecMul _)
    have : e (v ᵥ* γ.1.map Rat.cast) = ((e v).1 ᵥ* γ.1, (e v).2 ᵥ* γ.1) := Prod.ext (lin ..) (lin ..)
    simp only [lead, this, z]
    split_ifs <;> rfl
  let p : Unit ⊕ (Fin n → ℚ) → (Fin n → ℚ) × (Fin n → ℚ) := Sum.elim (fun _ => (0, lastBasis)) fun b => (lastBasis, b)
  have inj : Function.Injective (e.symm ∘ p) := e.symm.injective.comp (by rintro (a | a) (b | b) <;> simp [p, ne, ne.symm])
  have range : {v | lead v = lastBasis} = Set.range (e.symm ∘ p) := by
    ext v
    obtain ⟨⟨a, b⟩, rfl⟩ := e.symm.surjective v
    by_cases h : a = 0 <;> simp [lead, p, h, ne, eq_comm (b := a), eq_comm (b := b)]
  have s := hf.comp_injective inj
  refine (tsum_congr_set_coe f range).trans ((tsum_range f inj).trans ?_)
  rw [Summable.tsum_sum (f := fun x => f ((e.symm ∘ p) x)) .of_finite (s.comp_injective Sum.inr_injective),
    ← Summable.sum_add_tsum_compl (s := {0}) (f := fun b => f ((e.symm ∘ p) (.inr b))) (s.comp_injective Sum.inr_injective),
    tsum_congr_set_coe (fun b => f ((e.symm ∘ p) (.inr b))) (t := {b | b ≠ 0}) (by ext; simp), add_left_comm]
  simp only [p, e, Function.comp, Sum.elim_inl, Sum.elim_inr, Equiv.coe_fn_symm_mk, cast]
  congr 1
  · simp
  congr 1
  simp

theorem integral_orbitSum_top (hn : 0 < n) (hδ : ∀ x : ℚ, δ ≠ x) (per : IsPeriodic F) (mF : Measurable F)
    (cpt : CompactMod (Uni k n) F)
    (fin : ∑' c : Cosets (⊤ : Subgroup (G k n)), ∫⁻ g, ‖F (c.out.1 * g)‖ₑ ∂dquot (global k n ⊓ real k n ⊓ ⊤) (real k n) ≠ ∞) :
    Integrable (fun g => orbitSum (MirabolicSubgroup₄ k n) F g + interaction δ F g) (dquot (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n) (real k n)) ∧
    ∫ g, orbitSum ⊤ F g ∂dquot (global k n ⊓ real k n ⊓ ⊤) (real k n) =
      ∫ g, orbitSum (MirabolicSubgroup₄ k n) F g + interaction δ F g ∂dquot (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n) (real k n) := by
  obtain ⟨lead, zero, mul, sum⟩ := exists_lead hn hδ
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i.1 + 1 = n := ⟨⟨n - 1, by omega⟩, by simp; omega⟩
  have ex (c : Cosets (⊤ : Subgroup (G k n))) : ∃ v, ∀ w, HasRow c.out.1 w ↔ v = w := by
    choose A hA using mem_global_iff.1 c.out.2.1
    exact ⟨A i, fun w => ⟨fun h => funext fun j => (principal k).injective ((hA i j).trans (h i j hi)),
      fun h i' j hi' => by rw [← h, hA, show i' = i by omega]⟩⟩
  choose row hrow using ex
  let ι : GL (Fin n) ℚ →* GL (Fin n) k := GeneralLinearGroup.map (Rat.castHom k)
  let j (γ : GL (Fin n) ℚ) : ↥(global k n ⊓ real k n ⊓ ⊤) := ⟨ofGlobal (ι γ), mem_global_real_iff.2 fun a b => ⟨γ a b, rfl⟩, trivial⟩
  have surj : Function.Surjective j := fun γ => by
    choose A hA using mem_global_real_iff.1 γ.2.1
    refine ⟨.mkOfDetNeZero (.of A) fun h => (isUnits_det_units γ.1).ne_zero ?_, Subtype.ext (Units.ext (Matrix.ext hA))⟩
    rw [show γ.1.1 = ((principal k).comp (Rat.castHom k)).mapMatrix (.of A) from (Matrix.ext hA).symm, ← RingHom.map_det, h, map_zero]
  have key (γ c) : lead (row (j γ • c)) = lastBasis ↔ lead (row c) = lastBasis ᵥ* γ.1 := by
    have := ((hrow (j γ • c) _).2 rfl).mul (ι γ)
    rw [← inv_mul_cancel_right (_ * ofGlobal _) c.out.1, hasRow_mirabolic_mul_iff (Uni_le_Mir (smul_eq_iff.1 (rfl : j γ • c = _))), hrow] at this
    rw [this, show (ι γ).1 = γ.1.map Rat.cast from rfl, mul]
    exact (vecMul_injective_of_isUnit γ.isUnit).eq_iff.symm
  have mf (c : Cosets (⊤ : Subgroup (G k n))) : Measurable fun g => F (c.out.1 * g) := by fun_prop
  obtain ⟨fin', eq⟩ := unfold (Γ := global k n ⊓ real k n ⊓ ⊤) inf_le_left mf (smul_out per) fin {c | lead (row c) = lastBasis}
    (fun _ => global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n) (fun _ => inf_le_inf_left _ le_top) (fun c => by
      obtain ⟨γ, h⟩ := exists_lastBasis_vecMul (v := lead (row c)) fun h => (isUnits_det_units c.out.1).ne_zero
        (det_eq_zero_of_row_eq_zero i fun l => ((hrow c 0).2 (zero _ h) i l hi).trans (map_zero _))
      exact ⟨j γ, (key ..).2 h.symm⟩) (fun c (hc : _ = _) γ => by
      obtain ⟨γ, rfl⟩ := surj γ
      refine (key ..).trans ?_
      rw [hc, lastBasis_vecMul _ hi, Subgroup.mem_inf, and_iff_right (show _ ∈ global k n ⊓ real k n from (j γ).2.1), ← hasRow_lastBasis_iff]
      have cast (j : Fin n) : ((lastBasis j : ℚ) : k) = lastBasis j := by unfold lastBasis; split_ifs <;> simp
      refine ⟨fun h i' l hi' => ?_, fun h => funext fun l => Rat.cast_injective (α := k) ((principal k).injective ?_)⟩
      · rw [← cast, h, show i' = i by omega]; rfl
      · rw [cast, ← h i l hi]; rfl) fun _ _ _ _ => rfl
  have pt (g) : orbitSum (MirabolicSubgroup₄ k n) F g + interaction δ F g = ∑' c : {c | lead (row c) = lastBasis}, F (c.1.out.1 * g) := by
    have s := summable_cosets ⊤ cpt g
    have fib (v) : rowSum F v g = ∑' c : row ⁻¹' {v}, F (c.1.out.1 * g) :=
      tsum_congr_subtype (fun c : Cosets ⊤ => F (c.out.1 * g)) fun c => hrow c v
    have := sum (rowSum F · g) (by simpa only [fib] using (s.hasSum.tsum_fiberwise row).summable)
    rw [rowSum_eq per (one_mem _) (hasRow_lastBasis_iff.2 (one_mem _)), one_mul] at this
    refine this.symm.trans ?_
    let e := Equiv.sigmaSubtypeFiberEquivSubtype row (p := fun c => lead (row c) = lastBasis) (q := fun v => lead v = lastBasis) fun _ => .rfl
    simp only [fib]
    exact (s.comp_injective (Subtype.val_injective.comp e.injective)).tsum_sigma.symm.trans (e.tsum_eq fun c => F (c.1.out.1 * g))
  simp only [pt]
  exact ⟨integrable_tsum (fun _ => mf _) fin', eq.trans (integral_tsum (fun _ => (mf _).aestronglyMeasurable) fin').symm⟩

end AutomorphicGLn.Family.FlickerUnfolding
