import Gln.GaussianModel.SteinbergRankThree.GaussPoints.MultiplicityLaws
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.NearlyConstant
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Image
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.CellIdeals

noncomputable section
namespace SteinbergRankThree.Gauss.Cell
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {X : Sys F} {Γ : Cell F} {ε : ℝ}

theorem order_bot {k : SubField F} {B : Fibre k} {N A} {s : ℝ} (p : 0 < s) (y : B.Rat) : (piece N A ⊥ s).order y = ⊤ :=
  funext fun w => ENNReal.eq_top_of_forall_nnreal_le fun r => le_iSup₂_of_le ((r + 1) / s) (by positivity) <| by
    rw [excMod_of_le (by simp), sub_zero, div_mul_cancel₀ _ p.ne', ← ENNReal.ofReal_coe_nnreal]; gcongr; simp

theorem letters_zero [Complete F] (X : Sys F) : (zero X).letters = .single X X.rank.toNNReal := by simp [zero, letters, Sys.rank]

variable [Complete F] [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} {v : S.Var} [v.Pointed] {ψ : Profile G}

theorem Separates.area_le (x : Separates v ε X) (top : v.field = ⊤) (M : Multiplicity v.variety) {t : ℝ≥0} {a : Letters F}
    (valid : Γ.Valid v.variety.toPolarised) (h : Γ.Vanishes v ψ) (small : tsupport ψ ⊆ S.nhd) (thin : S.bound * ψ.peak ≤ t) (f : a.Finite v.variety)
    (l : Γ.letters + .single X t ≤ a) {B : Fibre v.variety.const} (y : B.Rat) : (1 - ε) * ψ.area ≤ M.mult a (Γ.order y) := by
  have e : (t : ℝ) • (t : ℝ)⁻¹ • ψ = ψ := by
    obtain rfl | n := eq_or_ne t 0 <;> ext u
    · simpa using (ψ.nonneg u).antisymm ((ψ.le_peak u).trans (nonpos_of_mul_nonpos_right thin S.bound_pos))
    · simp [n]
  rw [M.eq]
  refine le_of_eq_of_le ?_ (x.le_mult top valid (h.mono e.le) ((tsupport_smul_subset ..).trans small) ?_ f l y)
  · conv_lhs => rw [← e, area_smul, max_eq_left t.coe_nonneg]
    ring
  · simpa [mul_left_comm S.bound] using inv_mul_le_one_of_le₀ thin t.coe_nonneg

theorem Separates.fills (x : Separates v ε X) (top : v.field = ⊤) (M : Multiplicity v.variety) {s t : ℝ≥0} {Δ : Cell F}
    (letters : Δ.letters = .single X s) (inf : ∀ {B : Fibre v.variety.const} (y : B.Rat), Δ.order y = ⊤) (small : tsupport ψ ⊆ S.nhd)
    (thin : S.bound * ψ.peak ≤ s) (p : 0 < t) (valid : Γ.Valid v.variety.toPolarised) (h : Γ.Vanishes v ((t : ℝ) • ψ)) :
    M.Fills (.inf Γ (.smul t Δ)) (t ^ 2 * ((1 - ε) * ψ.area)) := fun B y a f l => by
  convert x.area_le top M (t := t * s) valid h ((tsupport_smul_subset ..).trans small) (by simp [mul_left_comm S.bound]; gcongr) f
    (by simpa [Cell.letters, letters] using l) y using 1
  · simp [mul_left_comm]
  · rw [order, order, inf y]; exact congrArg _ (inf_eq_left.2 fun w => show _ ≤ t • ∞ by simp [ENNReal.smul_top, p.ne'])

variable (v)

theorem exists_area_le (top : v.field = ⊤) (e : 0 < ε) : ∃ X, v.variety.Finite X ∧ v.variety.cls X ≤ (10 / ε) • v.H ∧
    ∀ (M : Multiplicity v.variety) {Γ : Cell F} {ψ : Profile G} {t : ℝ≥0} {a : Letters F}, Γ.Valid v.variety.toPolarised → Γ.Vanishes v ψ →
      tsupport ψ ⊆ S.nhd → S.bound * ψ.peak ≤ t → a.Finite v.variety → Γ.letters + .single X t ≤ a →
        ∀ {B : Fibre v.variety.const} (y : B.Rat), (1 - ε) * ψ.area ≤ M.mult a (Γ.order y) :=
  let ⟨_, m, w⟩ := v.exists_frame (w := 5 / ε) (by positivity)
  let ⟨_, x, l⟩ := (thin_separates v m e w).exists
  ⟨_, x.finite, l, fun M _ _ _ _ => x.area_le top M⟩

theorem exists_fills_map (s : tsupport ψ ⊆ S.nhd) (e : 0 < ε) : ∃ Δ : Cell F, Δ.Valid v.variety.toPolarised ∧
    (∀ {F' : Lin} [Tensor F'] (σ : SitedFieldEmbedding F F') {k : SubField F'} {B : Fibre k} (y : B.Rat), (Δ.map σ).order y = ⊤) ∧
    Δ.letters.cls v.variety ≤ (10 / ε * (S.bound * ψ.peak + 1)) • v.H ∧
      ∀ {F' : Lin} [Tensor F'] [Complete F'] [IsRich F'] {P' : Type} [MulAction G P'] {S' : Surface F' G P'} {v' : S'.Var} [v'.Pointed] {σ : SitedFieldEmbedding F F'},
        Carries σ v v' 1 → S.nhd ⊆ S'.nhd → ∀ (M : Multiplicity v'.variety) {Γ : Cell F'} {t : ℝ≥0}, 0 < t → Γ.Valid v'.variety.toPolarised →
          Γ.Vanishes v' ((t : ℝ) • ψ) → M.Fills (.inf Γ (.smul t (Δ.map σ))) (t ^ 2 * ((1 - ε) * ψ.area)) := by
  obtain ⟨T, m, w⟩ := v.exists_frame (w := 5 / ε) (by positivity)
  obtain ⟨α, x, l⟩ := (thin_separates v m e w).exists
  have valid : (zero (v.pad T α)).Valid _ := valid_zero x.finite (T.K_le ..)
  generalize v.pad T α = X at x l valid
  have p := x.finite.over.pos
  have z : 0 < S.bound * ψ.peak + 1 := by have := S.bound_pos; have := ψ.peak_nonneg; positivity
  let Δ := smul ((S.bound * ψ.peak + 1) / X.rank).toNNReal (zero X)
  have eq : Δ.letters = .single X (S.bound * ψ.peak + 1).toNNReal := by
    rw [letters, letters_zero, Finsupp.smul_single', ← Real.toNNReal_mul (by positivity), div_mul_cancel₀ _ p.ne']
  have inf {F' : Lin} [Tensor F'] (σ : SitedFieldEmbedding F F') {k : SubField F'} {B : Fibre k} (y : B.Rat) : (Δ.map σ).order y = ⊤ := by
    change _ • (piece _ _ (σ ⊥) _).order y = _
    ext w; simp [order_bot p, ENNReal.smul_top, p, z]
  refine ⟨Δ, valid, inf, ?_, fun {_ _ _ _ _ _ _ v' _ σ} c n M Γ t =>
    Separates.fills (X := image σ X) ⟨e, (c.width (Set.image_subset_iff.2 n) x.width).mono (one_mul _).le, ?_⟩ c.top' M
    (by rw [letters_map, eq, Finsupp.mapDomain_single]) (inf σ) (s.trans n) (by simp [c.bound_eq])⟩
  · rw [eq, Letters.cls, Finsupp.linearCombination_single, NNReal.smul_def, Real.coe_toNNReal _ z.le, mul_comm (10 / ε), mul_smul]
    exact smul_le_smul_of_nonneg_left l z.le
  · simpa [c.cls_image x.finite, show (1 : Scaling G).scale = 1 from rfl] using x.volume

theorem exists_fills (top : v.field = ⊤) (s : tsupport ψ ⊆ S.nhd) (e : 0 < ε) : ∃ Δ : Cell F, Δ.Valid v.variety.toPolarised ∧
    (∀ {k : SubField F} {B : Fibre k} (y : B.Rat), Δ.order y = ⊤) ∧ Δ.letters.cls v.variety ≤ (10 / ε * (S.bound * ψ.peak + 1)) • v.H ∧
      ∀ (M : Multiplicity v.variety) {Γ : Cell F} {t : ℝ≥0}, 0 < t → Γ.Valid v.variety.toPolarised → Γ.Vanishes v ((t : ℝ) • ψ) →
        M.Fills (.inf Γ (.smul t Δ)) (t ^ 2 * ((1 - ε) * ψ.area)) := by
  have eq (Δ : Cell F) : Δ.map (.id F) = Δ := by induction Δ <;> simp [*]
  obtain ⟨Δ, valid, inf, l, h⟩ := exists_fills_map v s e
  exact ⟨Δ, valid, fun y => eq Δ ▸ inf (.id F) y, l, fun M _ _ => eq Δ ▸ h (σ := .id F) ⟨top, top, id, rfl,
    fun m => ⟨_, m, (one_mul _).symm, by simp⟩, fun m => ⟨_, m, rfl, (one_mul _).symm, by simp⟩⟩ le_rfl M⟩

end SteinbergRankThree.Gauss.Cell
