import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.ModelExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.BigPolytope
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.CommonBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.OpenUnitPole
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Models

noncomputable section
namespace FormsAsCovers.Summit.Total
open Filter Topology Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period NumberField Diagonal.True
open GaussianFoundations (Lin World)
open FormsAsCovers.Cover.Model (Special)
open scoped Pointwise

variable {L : Lin} [World L] [Arith L] {n o d : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} {T : Total 𝓖 𝓗 S} (full : T.IsFull) {J P α : Type} [Countable J] [Divisors P] [Fintype α]

theorem val_half (j p) : T.val p (full.hom.exp (full.holds.half j)) = (T.place p).1.det.val (legs (Graph.base n) (Pi.single j 1)) := by
  obtain ⟨r, eq, e⟩ : ∃ r, r = -Pi.single j 1 ∧ parts 𝓖 𝓗 S (full.hom.exp (full.holds.half j)) = (0, 0, r, 0) := ⟨_, rfl, by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [parts, Core.IsFull.hom, Powers.expMap, Source.Holds.half, Core.IsFull.holds]⟩
  have k {n} [HasField n] (c : Chain n) (a) : c.val (anomalyExponent a) = c.fieldAnomaly a := by simp [anomalyExponent, Chain.fieldAnomaly]
  have leg (q : Pair n) : q.det.val (legs (Graph.base n) r) = q.chain.val (legs n r) := by
    simp only [legs, Fintype.linearCombination_apply, Fin.sum_univ_two, map_add, map_rat_smul, Matrix.cons_val, ← Chain.fieldMirror_val, k, ← Pair.first, ← Pair.second]; rfl
  rw [← neg_eq_iff_eq_neg.2 eq]
  have := leg (T.place p).1; simp [val, back, e, Over.val, Pair.val] at this ⊢; linarith

theorem half_eq (j p) : max (T.val p (full.hom.exp (full.holds.half j))) 0 =
    Real.log 2 * ![(T.place p).1.det.z, (T.place p).1.det.mirror.z] j + T.val p (full.hom.exp (full.holds.half j)) := by
  have seg (c : Chain (Graph.base n)) : max (-c.val (anomalyExponent (JointVariety.two _))) 0 = Real.log 2 * c.z := by
    rw [Chain.z, mul_div_cancel₀ _ (by positivity)]; simp [JointVariety.val_two, Chain.anomaly]
  have e := seg (T.place p).1.det.fieldMirror
  rw [Chain.fieldMirror_val, Chain.fieldMirror_z] at e
  rw [val_half]; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, legs, Fintype.linearCombination_apply_single, one_smul, Matrix.cons_val]
  exacts [by rw [← seg]; grind, by rw [← e]; grind]

theorem pull_exp (φ p) : (T.toBase full).pull ((T.toBase full).counted.val · φ) p = T.val p (full.hom.exp φ) :=
  (T.toBase full).cases p (fun q => by rw [Counted.Base.pull_val]; rfl) fun p z => by
    rw [Counted.Base.pull_zero z]; exact (DFunLike.congr_fun (Counted.Base.val_zero z) φ).symm

theorem pull_poles (v p) : (T.toBase full).pull (Prime.Yoneda.poles (Prime.Yoneda.marked (W := (T.toBase full).counted) full.holds) v) p =
    v.1 * max (T.val p (full.hom.exp (full.holds.half 0))) 0 + v.2 * max (T.val p (full.hom.exp (full.holds.half 1))) 0 := by
  refine (T.toBase full).cases p (fun q => by rw [Counted.Base.pull_val]; rfl) fun p z => ?_
  have this (ψ) : T.val p (full.hom.exp ψ) = 0 := DFunLike.congr_fun (Counted.Base.val_zero z) ψ
  rw [Counted.Base.pull_zero z, this, this]; simp

end FormsAsCovers.Summit.Total

namespace FormsAsCovers.Summit.Main
open Model Model.Over
open Prime.Yoneda (poles marked)

variable {G : Given} {C : Choices G} {Q H} (F : C.Frame Q H)

theorem Choices.Frame.exists_flow (n) (α β : ℕ) {f : ℚ≥0} (f0 : 0 < f) : ∃ ρ : Fin 2 → ℚ, (∀ j, 0 < ρ j) ∧ ∀ (deg : ℝ × ℝ →ₗ[ℝ] Deg H) {k} (φ : Fin 2 → C.top.E k),
    (∀ j q, C.top.val k q (φ j) = C.T.val (C.place 0 q) (C.target.square.full.hom.exp (C.target.square.full.holds.half j))) →
    (∀ v, (deg v).1 = C.base.pull (poles ((marked C.holds).flow ρ) v) ∘ C.place 0) → ∃ Λ : ℝ × ℝ →ₗ[ℝ] Deg H,
      (α + 1 : ℝ) • Λ (1, 0) = F.frame.slow.deg n ∧ (β + 1 : ℝ) • Λ (0, 1) = F.frame.deg (Products.Lat.Dir.fast.by f) n ∧ 
        ∀ a b : ℕ, ∃ ψ : C.top.E k, ∀ q, C.top.val k q ψ = (Λ (a, b) - deg (b, a)).1 q := by
  obtain ⟨⟨N, N', x, y⟩, p, q, -⟩ := And.intro (F.rational n) (F.pos n)
  rw [x, Rat.cast_pos] at p; rw [y, Rat.cast_pos] at q
  obtain ⟨ρ, pos, a, b⟩ : ∃ ρ : Fin 2 → ℚ, (∀ j, 0 < ρ j) ∧ ρ 0 = 2 * f * N' / (β + 1) ∧ ρ 1 = 2 * ⌈Real.exp (F.L n / 9)⌉₊ * N / (α + 1) :=
    ⟨![_, _], Fin.forall_fin_two.2 ⟨by dsimp; positivity, by dsimp; positivity⟩, rfl, rfl⟩
  refine ⟨ρ, pos, fun deg k φ val eq => ⟨.coprod (.toSpanSingleton ℝ _ ((α + 1 : ℝ)⁻¹ • F.frame.slow.deg n)) (.toSpanSingleton ℝ _ ((β + 1 : ℝ)⁻¹ • F.frame.deg (Products.Lat.Dir.fast.by f) n)),
    by simp [α.cast_add_one_ne_zero], by simp [β.cast_add_one_ne_zero], fun i j => ⟨-((j * ρ 0) • φ 0 + (i * ρ 1) • φ 1), fun t => ?_⟩⟩⟩
  simp only [LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, Products.Lat.Frame.deg_by, Products.Lat.Frame.dir, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, F.fast, F.slow, eq,
    Prime.Term.poles_flow _ (pos · |>.le), Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Function.comp, smul_eq_mul, map_neg, map_add, map_rat_smul, Rat.smul_def, val]
  erw [Total.pull_poles, Total.half_eq, Total.half_eq]
  simp only [a, b, x, y, Matrix.cons_val, Choices.fast, Choices.slow, Scene.pr, legUnit]; push_cast; ring

end FormsAsCovers.Summit.Main
