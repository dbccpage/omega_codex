import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.JointFiniteness
import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.DeepLevel
import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.NormEnlargement

noncomputable section
namespace SteinbergForms.Definite
open Crossing Tests MeasureTheory Function
variable [Datum] {a : GaussianFoundations.Ideles.Place F → ℂ} {φ : (Full D)ˣ → ℂ} {U : Wide} {N : ℕ}

theorem Tests.proj_conj {h} (m : h ∈ U.group) (u) : realFactor.proj (LeafGroup.conj (Full.toAddr h) u) = realFactor.proj u := by
  obtain ⟨c, r, one, rfl⟩ := realFactor.exists_eq u
  suffices realFactor.proj (LeafGroup.conj (Full.toAddr h) c) = 1 by simp [U.real _ m, one, this]
  obtain ⟨g, rfl⟩ := G.toGc_surjective c
  simp only [LeafGroup.conj_toGc, realFactor_proj, ArchimedeanGroup.toReal_eq_one, Matrix.SpecialLinearGroup.mem_center_iff] at one ⊢
  refine fun w => (one w).imp fun z => .imp_right fun (e : _ = (realSplit D' lams w).mat g.1.1) => show _ = (realSplit D' lams w).mat (_ * g.1.1 * _) from ?_
  rw [map_mul, map_mul, ← e, ← (Matrix.scalar_commute z (.all z) _).eq, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

theorem Tests.isTest {e} {pos : N ≠ 0} (c : (cylinder U pos).Carries e) (int : U.P.full.Integral) (unit : ‖(N : ℚ_[U.p])‖ = 1) : IsTest U e := by
  have right {g} (u) (m : g ∈ core N U) (r : ∀ w, G.realPart g w ∈ Subgroup.center _) : e (u * Full.toGc g) = e u :=
    c.congr (mul_mem_cancel_right (mem_cylinder.2 m)) (by rw [map_mul, ← Full.toGc_toG, proj_toG, ArchimedeanGroup.ofD_eq_one.2 r, mul_one])
  refine ⟨c.1, c.isFinite, c.finite, c.symm, fun {h} u m => c.congr ?_ (Tests.proj_conj m u), c.twist,
    fun u s => right u (silent_le_core (mem_silent.2 s.2)) fun w => Subgroup.mem_center_iff.2 fun x => Subtype.ext (s.1 w x.1),
    (G.exists_level_subset (core_mem_nhds pos)).imp fun _ => .imp_right fun sub u g m => right u (sub m) (by simp [G.realPart_of_level m]),
    .of_forall fun _ _ _ _ _ i _ z => core_integral i (mem_cylinder.1 (c.support z)), fun z => core_iwahori (mem_cylinder.1 (c.support z)),
    fun u k => right u (sl_mem_core int unit k) fun w => Set.mem_of_eq_of_mem (((U.P.isAt_split _).apart_real w).symm.slAt_sl _) (Subgroup.one_mem _)⟩
  obtain ⟨g, rfl⟩ := Full.isOpenQuotientMap_toGc.surjective u
  rw [← toGc_conj, mem_cylinder, mem_cylinder]
  exact ⟨fun k => by simpa using conj_core (inv_mem m) k, conj_core m⟩

theorem exists_isTest (f : IsForm a φ) (ne : φ 1 ≠ 0) : ∃ U e, IsTest U e ∧ act e φ 1 ≠ 0 := by
  obtain ⟨N, pos, level⟩ := f.level
  obtain ⟨U, int, unit⟩ := exists_wide pos
  have o := Full.isOpenQuotientMap_toGc
  obtain ⟨ψ, val⟩ : ∃ ψ : LeafGroup → ℂ, ∀ g, ψ (Full.toGc g) = φ g := ⟨fun u => φ (surjInv o.surjective u).1, fun g => by
    simpa using f.unseen (x := g⁻¹ * surjInv o.surjective (Full.toGc g)) (by simp [surjInv_eq]) g⟩
  have cont : Continuous ψ := o.continuous_comp_iff.1 ((f.continuous.comp continuous_subtype_val).congr fun g => (val g).symm)
  obtain ⟨C, le⟩ : ∃ C, ∀ u, ‖ψ u‖ ≤ C := by simpa only [o.surjective.forall, val, mul_one] using f.exists_bound 1
  have b : Bounded fun u => (ψ u / φ 1).re := ⟨by fun_prop, C / ‖φ 1‖, fun u => (Complex.abs_re_le_norm _).trans (by grw [norm_div, le])⟩
  obtain ⟨e, near, c⟩ := (cylinder U pos).exists_carries
    (((b.1.comp (map_continuous realFactor.incl)).tendsto 1).eventually_const_lt (u := 0) (by simp [show ψ 1 = φ 1 by simpa using val 1, ne]))
  obtain ⟨i, big⟩ := near.exists_pos b <| by
    rintro _ ⟨⟨g, m, rfl⟩, lt⟩
    obtain ⟨r, s, a, e, l, b, rfl⟩ := exists_of_core m
    refine lt_of_lt_of_eq lt (congrArg (fun z => (z / φ 1).re) ?_)
    rw [val, ← Full.toGc_toG, proj_toG, map_mul, map_mul G.realPart, e, G.realPart_of_level b, G.realPart_real, mul_one, mul_one, incl_ofD, Full.toGc_toG, val]
    exact ((level _ _ b).trans (f.fixed.of_pow (h := s) ⟨fun w x => (congrArg (Commute x ·.1) (congrFun e w)).mpr (.one_right x), mem_silent.1 a⟩ (fun _ _ => ⟨1, by simp⟩) _)).symm
  refine ⟨U, e i, Tests.isTest (c i) int unit, fun z => big.ne' ?_⟩
  obtain ⟨k, nz, p⟩ := exists_preserving
  have j : Integrable fun u => e i u * ψ u := (near.1 i).ofReal.mul_bdd cont.aestronglyMeasurable (.of_forall le)
  have zero : ∫ u, e i u * ψ u = 0 := by
    simp only [act, one_mul, ← val] at z
    replace z := (integral_map p.aemeasurable (p.map_eq ▸ j.smul_measure_nnreal.1)).trans z
    rw [p.map_eq, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul] at z
    exact (mul_eq_zero.1 z).resolve_left (mod_cast nz)
  have := integral_re (j.div_const (φ 1))
  rw [integral_div, zero] at this
  simpa [mul_div_assoc] using this

end SteinbergForms.Definite
