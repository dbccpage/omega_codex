import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Jets.Main
import Gln.GaussianModel.AllRanks.Heights.FarCycle
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.LegHeights
namespace FormsAsCovers.Blur.Thin
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Function MeasureTheory 𝔸 Matrix Set
open Curves (V)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {W : ℝ} {α₀ α : Profile (FarGroup n)}

theorem thin_jets (S : Finset (FarHeightComposite L n)) (line : ∀ s ∈ S, IsLegLineHeight s.toSight) (p : 0 < W) (smooth : α₀ ∈ Base.smooth n) (pos : 0 < α₀.mass) :
    ∃ C, ∀ ε > 0, ∃ δ > 0, ∃ B, IsCompact B ∧ ∀ ν, Curves.Far B δ ν → ∀ α, Fits W α₀ α → ∀ η > 0,
      ∃ T ∈ (Sht.line (matrices L) n).frames, T.width = W ∧ T.K 0 = ⊤ ∧ ν.real {a | ∃ s ∈ S, ¬HasSize (s.emb (T.K (α.about a))) (C * α.mass) η} ≤ ε := by
  obtain ⟨l, _, h⟩ := exists_thinBase L n p
  choose C C0 bound using fun s : S => h.far_le (line s s.2) smooth pos
  obtain ⟨M, large⟩ := Finite.exists_le C
  refine ⟨M, fun ε q => ?_⟩
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt q (2 * S.card)
  choose B compact bound using fun s => bound s δ q
  refine ⟨δ, q, _, isCompact_iUnion compact, fun ν far α fits η z => ?_⟩
  have := far.prob; have m0 := α.mass_nonneg
  obtain ⟨Λ, Λ0, price⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (M * α.mass / η))).exists
  obtain ⟨T, ⟨m, w, top⟩, bad⟩ := (h.frame.and (eventually_all.2 fun s =>
    bound s δ ν ⟨far.prob, fun m u i => far.le m u (mem_iUnion_of_mem s i)⟩ α fits Λ Λ0)).exists
  refine ⟨T, m, w, top, le_trans (measureReal_mono ?_) (((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun s _ => bad s)).trans (by simp; linarith))⟩
  refine fun a ⟨s, i, no⟩ => mem_iUnion_of_mem ⟨s, i⟩ (not_le.1 fun le => no (((hasSize_tiltHt Λ0 (le.trans (mul_le_mul_of_nonneg_right (large _) m0)))).mono le_rfl ?_))
  exact (div_le_comm₀ z Λ0).1 price

theorem IsLegLineHeight.isFar {s : Sight n (Sht (matrices L) n)} (h : IsLegLineHeight s) : s.IsFar := by
  induction h with
  | second => exact .second _
  | first m => exact .first _ m
  | flow _ ξ h => exact h.flow ξ
  | act _ g h => exact h.act g

open FarCycle Real in
theorem isLine_line {m : ℕ} [Fact (frank n = m + 1)] (C : FarCycle.Base (matrices L) (embeddingInAlgebraicClosure₂ n) (Fin m)) (d i) : IsLine (C.line d i) := .of_forall fun p =>
  (le_mul_of_one_le_right ((C.line d i).side_pos p).le (C.one_le_sum p.unpair.2)).trans ((le_exp_log _).trans (exp_le_exp.2 (le_max_right ..)))

open FarCycle Lower in
variable (L n) in
theorem exists_farData {m : ℕ} [NeZero m] (e : frank n = m + 1) : ∃ D : FarData L n m, ∀ d i, IsLine (D.H d i) := by
  have := Fact.mk e
  have C : Base (matrices L) (embeddingInAlgebraicClosure₂ n) (Fin m) := Classical.arbitrary _
  have one : (1 : ℝ) ≤ m := mod_cast NeZero.pos m
  exact ⟨{
    C := C.cycle
    H := C.line
    c := (5 * m)⁻¹
    pos := by positivity
    near l A := C.tendsto_val_act A (one_pos.trans_le l)
    heights d := C.hasHeights d
    excess d i := (C.intPoint d i).tendsto_excess
    size d i φ := (C.size_line d i φ).mono (mul_le_mul_of_nonneg_right (by rw [inv_inv]; linarith) (apply_nonneg mass φ)) le_rfl
    ample d _ h := C.ample d h (by gcongr; linarith) }, isLine_line C⟩

omit [HasField n] in
theorem Fits.similar (h : Fits W α₀ α) : Curves.Similar α₀ α :=
  have ⟨g, e⟩ := h.2; ⟨(𝔸.mulEquiv g).toAddEquiv.toContinuousAddEquiv fun _ => (𝔸.mulEquiv g).toHomeomorph.isOpen_preimage, e⟩

theorem exists_image (α₀ : Profile (FarGroup n)) (g : GL (Fin n) 𝔸) :
    ∃ α : Profile (FarGroup n), α.mass = (absDet g)⁻¹ * α₀.mass ∧ ∀ u, α (shift u) = α₀ (shift (g.1 *ᵥ u)) := by
  obtain ⟨α, e⟩ := Theta.exists_profile (χ := fun u => α₀ (shift (g.1 *ᵥ u))) (fun _ => α₀.nonneg _) (α₀.continuous.comp (by fun_prop))
    ((α₀.hasCompactSupport.comp_homeomorph shift).comp_homeomorph (𝔸.mulEquiv g).toHomeomorph)
  refine ⟨α, ?_, fun _ => e _⟩
  simp only [Divisor.mass_eq_integral, e]; exact integral_mulVec g fun u => α₀ (shift u)

end FormsAsCovers.Blur.Thin
