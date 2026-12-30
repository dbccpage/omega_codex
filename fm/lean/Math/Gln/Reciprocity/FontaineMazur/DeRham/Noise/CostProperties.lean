import Gln.Reciprocity.FontaineMazur.DeRham.Noise.Main
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Submodularity

noncomputable section

open Real Discrete CatZeroCone FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point FontaineMazurTheory.DeRham.Tate
open scoped NNReal

namespace FontaineMazurTheory.DeRham.TruncatedTateFiltrationsNoise

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {K V ι : Type} [Fintype K] [Group K] [AddCommGroup V] [Finite V]
  [Fintype ι] {ϖ : Λ} {Δ C μ : ℝ} {N M w k : ℕ} [NeZero N] [NeZero M] (L : Energy G K ϖ Δ)

theorem isSublevelCostSetOfMarks_setOf_le (pos : 0 < μ) (c : ℝ) : HasSublevelCostSetClosureRules {y | L.FiltrationFunctionalLECost μ y c} where
  isClosed := L.isClosed_filtrationFunctionalLECost c μ
  convex y h y' h' s t sum := by
    have one : (s + t : ℝ) = 1 := mod_cast sum
    simpa [← add_mul, one] using Energy.FiltrationFunctionalLECost.convex h h' pos sum
  perm y h g := Energy.FiltrationFunctionalLECost.perm h g
  coneAdd y h u hu := by simpa using Energy.FiltrationFunctionalLECost.coneAdd h pos hu

omit [Group K] [Fintype K] in
theorem times_lift_eq {Z : Type} [AddCommGroup Z] [Finite Z] {q : ℕ} (hV : Function.Bijective fun v : V => q • v)
    (hZ : Function.Bijective fun v : Z => q • v) {f f' : Z → V} (eq : ∀ z, f' z = q • f z) (y : Point G Z) :
    times q (lift f y) = relabel ((Equiv.refl V).prodCongr (scale Z q)) (lift f' y) := by
  have key := relabel_raise G.points f y (f' := f')
    ⟨scale V q, fun a b => by simp only [Equiv.toFun_as_coe, scale_apply hV, smul_add]⟩ (.refl _) fun z =>
      (eq z).trans (scale_apply hV _).symm
  rw [G.points.relabel_refl] at key
  change G.points.relabel _ (raise G.points f y) = G.points.relabel _ (raise G.points f' y)
  rw [← key, G.points.relabel_relabel, scale_eq_prodCongr hV hZ]
  exact congrArg (G.points.relabel · _) (Equiv.ext fun _ => rfl)

theorem cyclotomicMarks_eq (y : Point G (ι → ZMod M)) (κ : (ZMod (N * M))ˣ) : cyclotomicMarks w N y κ =
    (Placement.std _ 0).perm ((Equiv.refl (ι → ZMod N)).prodCongr (scale (ι → ZMod M) ((κ.1.val : ZMod M).val ^ w))) •
      (lift (fun (e : ι → ZMod M) i => (κ.1.val : ZMod N) ^ w * ((e i).val : ℤ)) y).filt := by
  have coprime := (ZMod.val_coe_unit_coprime κ).pow_left w
  have hN := bijective_entries (ι := ι) coprime.coprime_mul_right_right
  have eq : (fun v : ι → ZMod M => (κ.1.val : ZMod M).val ^ w • v) = fun v => κ.1.val ^ w • v := by
    ext v i; simp only [Pi.smul_apply, nsmul_eq_mul (_ ^ _) (v i), Nat.cast_pow, ZMod.natCast_zmod_val]
  have hM := bijective_entries (ι := ι) coprime.coprime_mul_left_right
  have same : scale (ι → ZMod M) ((κ.1.val : ZMod M).val ^ w) = scale _ (κ.1.val ^ w) :=
    Equiv.ext fun v => by rw [scale_apply hM, scale_apply (eq ▸ hM)]; exact congrFun eq v
  rw [← filt_relabel_perm, cyclotomicMarks, same, ← times_lift_eq hN hM]
  intro e; ext i; simp

theorem compares_of_loss [DistribMulAction K V] {loss : ∀ k : ℕ, ((ZMod k)ˣ → RealFiltration G.Sub) → ℝ}
    (h : ∀ (M : ℕ) [NeZero M], N.Coprime M → Loss.Compares V (fun κ : (ZMod (N * M))ˣ => (κ.1.val : ZMod N) ^ w)
      (fun κ => (κ.1.val : ZMod M)) k C L (loss (N * M))) :
    Compares (fun μ c => {y | L.FiltrationFunctionalLECost μ y c}) (MulAction.toPermHom K V) loss w N k (size ϖ * (k ^ 2 + |C|)) where
  isSublevelCostSetOfMarks μ pos c := isSublevelCostSetOfMarks_setOf_le L pos c
  mem {ι _ M _} ξ y μ t c coprime on ht pos small le := by
    lift μ to ℝ≥0 using pos.le
    have key := h M coprime (fun (e : ι → ZMod M) i => (e i).val) ξ y
      (fun t => (Placement.std _ 0).perm ((Equiv.refl (ι → ZMod N)).prodCongr (scale (ι → ZMod M) (t.val ^ w)))) μ on
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht.le)
    have marks : sheetMarks (fun κ => (MulAction.toPermHom K V κ).prodCongr (.refl _)) (lift (seed ξ) ((k : ℝ≥0) • y)) =
        fun γ : K => (lift (fun e : ι → ZMod M => γ⁻¹ • ∑ i, ((e i).val : ℤ) • ξ i) ((k : ℝ≥0) • y)).filt := funext fun γ =>
      congrArg Point.filt <| (relabel_raise G.points (seed ξ) _ (DistribMulAction.toAddEquiv V γ).symm (.refl _) fun e => by
        simp only [natCast_zsmul]; rfl).trans (congrArg _ (G.points.relabel_refl _))
    rw [funext (cyclotomicMarks_eq y), show (k * μ : ℝ).toNNReal = k * μ from Real.toNNReal_coe (r := k * μ)] at small
    rw [marks]
    refine ⟨fun _ => k * t, fun _ => htLE_lift _ (ht.smul k), le.trans' ?_⟩
    have s := size_nonneg L.isEnergy.pos.le
    rw [Fintype.expect_const, Real.toNNReal_coe]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (key.trans (add_le_add small le_rfl)) (by positivity)).trans ?_)
    have e : 0 ≤ ‖y‖ ^ 2 + log (Nat.card (ι → ZMod M)) := by positivity
    rw [add_assoc 1]
    generalize ‖y‖ ^ 2 + log (Nat.card (ι → ZMod M)) = E at e
    calc _ = size ϖ * μ * (k ^ 2 + C * E) := by field_simp
      _ ≤ size ϖ * μ * ((k ^ 2 + |C|) * (1 + E)) := by
        gcongr; nlinarith [le_abs_self C, abs_nonneg C, sq_nonneg (k : ℝ)]
      _ = _ := by ring

end FontaineMazurTheory.DeRham.TruncatedTateFiltrationsNoise
