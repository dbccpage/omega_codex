import Gln.Reciprocity.FontaineMazur.LinearSystem.Perfect.NearlySemistable

noncomputable section

open Filter Topology MetricLattice ValuedModule
open scoped Kronecker

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {M : System Λ} {γ : κ → Λ}
  {T' T : M.Sub ι} {S' S Z : M.Sub κ} {t : ℝ}

variable (M) in
def overlap (Z : M.Sub κ) (T : M.Sub ι) : ℝ := val (M.left κ T ⊓ M.right ι Z) - val T * val Z

@[simp] theorem overlap_bot : M.overlap Z (⊥ : M.Sub ι) = 0 := by simp [overlap]

@[simp] theorem overlap_top : M.overlap Z (⊤ : M.Sub ι) = 0 := by simp [overlap]

theorem overlap_comm (Z : M.Sub κ) (T : M.Sub ι) : M.overlap Z T = M.overlap T Z := by
  rw [overlap, ← val_swap, swap_inf, swap_left, swap_right, inf_comm, mul_comm, overlap]

@[simp] theorem overlap_act (m) : M.overlap Z ((M.act m).app T) = M.overlap Z T := by
  rw [overlap, ← first_left, ← first_right m Z, ← Hom.app_inf, val_hom_app, val_hom_app, overlap]

@[fun_prop] theorem continuous_overlap : Continuous (M.overlap (ι := ι) Z) := by unfold overlap; fun_prop

theorem Independent.overlap_eq (h : M.Independent Z) (hT : M.FinDeg T) : M.overlap T Z = 0 :=
  (overlap_comm ..).trans (sub_eq_zero.2 (h hT))

theorem Independent.act (h : M.Independent Z) (m) : M.Independent ((M.act m).app Z) := fun ι _ T hT =>
  sub_eq_zero.1 <| (overlap_comm _ T).trans <| (overlap_act m).trans (h.overlap_eq hT)

theorem isClosed_independent : IsClosed {Z : M.Sub κ | M.Independent Z} := by
  simp only [Independent, Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) (by fun_prop)

theorem overlap_add_le (Z : M.Sub κ) (A : M.Sub ι) (t : Matrix μ ι ℚ) (B : M.Sub μ) :
    M.overlap Z A + M.overlap Z B ≤ M.overlap Z (A.infComap t B) + M.overlap Z (A.mapSup t B) := by
  classical
  have h₁ : (M.left κ A ⊓ M.right ι Z).infComap (t ⊗ₖ 1) (M.left κ B ⊓ M.right μ Z) ≤
      M.left κ (A.infComap t B) ⊓ M.right ι Z := by
    refine le_inf ?_ ((Sub.infComap_le_left ..).trans inf_le_right)
    simp only [left, even, Hom.app_infComap, onFst_infComap]
    exact Sub.infComap_mono inf_le_left inf_le_left
  have h₂ : (M.left κ A ⊓ M.right ι Z).mapSup (t ⊗ₖ 1) (M.left κ B ⊓ M.right μ Z) ≤
      M.left κ (A.mapSup t B) ⊓ M.right μ Z := by
    refine le_inf ?_ (Sub.mapSup_le_iff.2 ⟨Sub.hom_mono inf_le_right le_rfl (kronecker_one_mem_hom _ t), inf_le_right⟩)
    simp only [left, even, Hom.app_mapSup, onFst_mapSup]
    exact Sub.mapSup_mono inf_le_left inf_le_left
  unfold overlap
  linear_combination val_mono h₁ + val_mono h₂ + val Z * val_mapSup_add_val_infComap A t B -
    val_mapSup_add_val_infComap (M.left κ A ⊓ M.right ι Z) (t ⊗ₖ 1) (M.left κ B ⊓ M.right μ Z)

theorem IsComplete.independent_of_thin (h : M.IsComplete) {σ : ℝ} (ne : σ ≠ 0)
    (slab : ∀ η > 0, ∃ ε > 0, ∀ {ι : Type} [Fintype ι] {U' U : M.Sub ι} {s}, M.Thin 0 U' U s ε →
      σ * M.overlap Z U - σ * M.overlap Z U' ≤ η * (val U - val U')) : M.Independent Z := by
  intro ι _ T hT
  have key {A' A : M.Sub ι} := h.antitone_of_thin (A' := A') (A := A) (F := fun U => σ * M.overlap Z U) (by fun_prop)
    fun η hη => let ⟨ε, hε, H⟩ := slab η hη; ⟨ε, hε, fun _ _ _ => H⟩
  have : σ * M.overlap Z T = 0 :=
    le_antisymm (by simpa using key .bot hT bot_le) (by simpa using key hT .top le_top)
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ne)

theorem left_inf_sup (le : T' ≤ T) : M.left κ T ⊓ (M.left κ T' ⊔ M.right ι Z) = M.between T' T Z := by
  rw [inf_comm, sup_inf_assoc_of_le _ (left_mono le), inf_comm, between]

theorem IsNeutral.degOn_top (h : M.IsNeutral) (δ : ι → Λ) (hZ : M.FinDeg Z) :
    M.degOn δ γ ⊥ ⊤ Z = Fintype.card ι * M.deg γ Z := by
  simp [degOn, between, deg_right _ _ hZ, h.deg_top, mul_comm]

theorem PieceBound.degMultiplies (bound : M.PieceBound γ S' S t (M.deg γ Z - t * val Z)) (complete : M.IsComplete)
    (neutral : M.IsNeutral) (hZ : M.FinDeg Z) (ind : M.Independent Z) (h₁ : S' ≤ Z) (h₂ : Z ≤ S) :
    M.DegMultiplies γ Z := by
  intro ι _ δ
  have upper {T' T} (hT' : M.FinDeg T') (hT : M.FinDeg T) (le : T' ≤ T) :
      M.degOn δ γ T' T Z ≤ (val T - val T') * M.deg γ Z := by
    have := bound.deg_le complete δ hT' hT le (hT'.left.sup hZ.right)
      (inf_le_of_right_le (le_sup_of_le_right (right_mono h₁))) (by gcongr) 0 (CompleteMetricLattice.val_nonneg Z) ?_
    · rw [inf_sup_self, left_inf_sup le, ind.val_between hT' hT le, val_left] at this
      rw [degOn]; linarith
    · intro U hU ge _ B hB _
      obtain ⟨hB, leB⟩ : M.FinDeg B ∧ T' ≤ B := by rcases hB with rfl | rfl <;> simp [*]
      rw [Hom.app_sup, first_left, first_right, left_inf_sup ge, left_inf_sup leB, ind.val_between hT' hB leB,
        ind.val_between (hT'.act _) hU ge, val_hom_app]
      linarith
  have add {T' T} (hT' : M.FinDeg T') (hT : M.FinDeg T) (le : T' ≤ T) :
      M.degOn δ γ ⊥ T Z ≤ M.degOn δ γ ⊥ T' Z + M.degOn δ γ T' T Z := by
    simp only [degOn, between, left_bot, bot_sup_eq]
    linarith [deg_left_inf_sub_le (prodTwist δ γ) hT' hT le hZ.right]
  intro T' T hT' hT le
  have a := upper .bot hT' bot_le
  have b := upper hT .top le_top
  rw [val_bot_sub] at a
  rw [val_top_sub] at b
  linarith [upper hT' hT le, add hT' hT le, add hT .top le_top, neutral.degOn_top (γ := γ) δ hZ]

variable (M) in
structure MostUnstable (γ : κ → Λ) (S' S Z : M.Sub κ) (t : ℝ) (g : ℝ → ℝ) : Prop where
  complete : M.IsComplete
  neutral : M.IsNeutral
  finDeg : M.FinDeg Z
  ge : S' ≤ Z
  le : Z ≤ S
  zero : g t = 0
  deriv : HasDerivAt g 0 t
  bound : ∀ s, M.PieceBound γ S' S s (M.deg γ Z - s * val Z + g s)

namespace MostUnstable

variable {g : ℝ → ℝ} (h : M.MostUnstable γ S' S Z t g)
include h

theorem eq_zero (v : ℝ) {e : ℝ} (nonneg : ∀ s, 0 ≤ g s * v + (s - t) * e) : e = 0 := by
  have min : IsLocalMin (fun s => g s * v + (s - t) * e) t := .of_forall fun s => by simpa [h.zero] using nonneg s
  simpa using min.hasDerivAt_eq_zero ((h.deriv.mul_const v).add (((hasDerivAt_id t).sub_const t).mul_const e))

theorem exists_deficit (δ : ι → Λ) : ∃ Φ : M.Sub ι → ℝ, Φ ⊤ = Φ ⊥ ∧ ∀ (s a : ℝ) {A' A}, M.FinDeg A' → M.FinDeg A →
    A' ≤ A → (∀ U, M.FinDeg U → M.even A' ≤ U → U ≤ M.even A → ∀ B, B = A' ∨ B = A →
      M.deg δ B - a * val B < M.deg δ U - a * val U → M.overlap Z U ≤ M.overlap Z B) →
    Φ A - Φ A' ≤ g s * (val A - val A') + (s + a) * (M.overlap Z A - M.overlap Z A') := by
  refine ⟨fun U => M.deg (prodTwist δ γ) (M.left κ U ⊓ M.right ι Z) - val Z * M.deg δ U - val U * M.deg γ Z,
    by simp [deg_right _ _ h.finDeg, h.neutral.deg_top, mul_comm], fun s a A' A hA' hA le sign => ?_⟩
  have := (h.bound s).deg_le h.complete δ hA' hA le h.finDeg.right (inf_le_of_right_le (right_mono h.ge))
    (le_sup_of_le_right (right_mono h.le)) a (CompleteMetricLattice.val_nonneg Z)
    (by simpa only [first_right, overlap, mul_comm (val Z)] using sign)
  simp only [overlap]
  linarith

theorem overlap_nonpos (hT : M.FinDeg T) : M.overlap Z T ≤ 0 := by
  classical
  by_contra! pos
  obtain ⟨n, large⟩ := exists_lt_nsmul pos (-M.deg 0 T)
  rw [nsmul_eq_mul] at large
  obtain ⟨A, hA, max⟩ := ((h.complete.closedDegree (0 : ι → Λ)).add (e := fun U => n * M.overlap Z U) (by fun_prop)
    (C := n * Fintype.card (ι × κ))
    (fun U => mul_le_mul_of_nonneg_left ((sub_le_self _ (mul_nonneg (CompleteMetricLattice.val_nonneg U)
      (CompleteMetricLattice.val_nonneg Z))).trans (val_le_card _)) n.cast_nonneg)
    fun U V => by simpa [mul_add] using mul_le_mul_of_nonneg_left (overlap_add_le Z U 1 V) n.cast_nonneg).exists_max hT
  have sign (U : M.Sub ι) (hU : M.FinDeg U) (B) (hB : B = A ∨ M.deg 0 B = 0) (lt : M.deg 0 B - 0 * val B < M.deg 0 U - 0 * val U) :
      M.overlap Z U ≤ M.overlap Z B := by
    obtain rfl | zero := hB
    · exact (lt_of_mul_lt_mul_left (by linarith [max U hU]) n.cast_nonneg).le
    · linarith [deg_nonpos hU]
  obtain ⟨Φ, ends, le⟩ := h.exists_deficit (0 : ι → Λ)
  have zero : M.overlap Z A = 0 := h.eq_zero (val A) fun s => by
    have a := le s 0 .bot hA bot_le fun U hU _ _ B hB => sign U hU B (by rcases hB with rfl | rfl <;> simp)
    have b := le t 0 hA .top le_top fun U hU _ _ B hB => sign U hU B (by rcases hB with rfl | rfl <;> simp [h.neutral.deg_top])
    simp only [h.zero, overlap_bot, overlap_top, val_bot_sub] at a b
    linarith
  have := max T hT
  simp only [zero] at this
  linarith [deg_nonpos hA]

theorem overlap_self (hS' : M.FinDeg S') (hS : M.FinDeg S) (i' : M.Independent S') (i : M.Independent S) :
    M.overlap Z Z = 0 := by
  obtain ⟨Φ, ends, le⟩ := h.exists_deficit γ
  have e' := i'.overlap_eq h.finDeg
  have e := i.overlap_eq h.finDeg
  have max {U} (hU : M.FinDeg U) (h₁ : M.even S' ≤ U) (h₂ : U ≤ M.even S) :
      ¬M.deg γ Z - t * val Z < M.deg γ U - t * val U := by
    simpa [h.zero] using (h.bound t).le h.neutral hU h₁ h₂
  refine h.eq_zero (val Z - val S') fun s => ?_
  have a := le t 0 .bot hS' bot_le (by rintro U hU _ _ B (rfl | rfl) _ <;> simpa [e'] using h.overlap_nonpos hU)
  have b := le s t hS' h.finDeg h.ge (by
    rintro U hU h₁ h₂ B (rfl | rfl) lt
    exacts [e' ▸ h.overlap_nonpos hU, (max hU h₁ (h₂.trans (act_mono _ h.le)) lt).elim])
  have c := le t t h.finDeg hS h.le (by
    rintro U hU h₁ h₂ B (rfl | rfl) lt
    exacts [(max hU ((act_mono _ h.ge).trans h₁) h₂ lt).elim, e ▸ h.overlap_nonpos hU])
  have d := le t 0 hS .top le_top (by rintro U hU _ _ B (rfl | rfl) _ <;> simpa [e] using h.overlap_nonpos hU)
  simp only [h.zero, overlap_bot, overlap_top, e, e'] at a b c d
  linarith

def commutant : M.Subsystem where
  Mem T := M.FinDeg T ∧ M.overlap Z T = 0
  finDeg := And.left
  closed := by
    refine ⟨fun _ _ => ⟨.bot, overlap_bot⟩, fun {_ _ _ _ A} hA t B hB => ⟨hA.1.mapSup t hB.1, ?_⟩,
      fun {_ _ _ _ A} hA t B hB => ⟨hA.1.infComap t hB.1, ?_⟩⟩ <;>
    linarith [overlap_add_le Z A t B, hA.2, hB.2, h.overlap_nonpos (hA.1.mapSup t hB.1), h.overlap_nonpos (hA.1.infComap t hB.1)]
  top := ⟨.top, overlap_top⟩
  act m _ hS := ⟨hS.1.act m, (overlap_act m).trans hS.2⟩

end MostUnstable

theorem IsMultiplicative.isPerfect (mul : M.IsMultiplicative) (complete : M.IsComplete)
    (H : ∀ {κ : Type} [Fintype κ] {γ : κ → Λ} {S' S t c}, M.FinDeg S' → M.FinDeg S → S' ≤ S →
      (∀ U, M.FinDeg U → S' ≤ U → U ≤ S → M.deg γ U - t * val U ≤ c) → M.PieceBound γ S' S t c) : M.IsPerfect := by
  refine ⟨mul, complete, ?_⟩
  rintro ι κ _ _ δ γ T' T S' S a b h k ⟨hT', hT, le, excess⟩ ⟨hS', hS, le', excess'⟩
  refine ⟨(hT'.left.inf hS.right).sup (hT.left.inf hS'.right), hT.left.inf hS.right, sup_le (by gcongr) (by gcongr),
    fun V hV ge top => ?_⟩
  obtain ⟨ge₁, ge₂⟩ := sup_le_iff.1 ge
  obtain ⟨top₁, top₂⟩ := le_inf_iff.1 top
  have bound := H (γ := γ) (t := b) (c := M.deg γ S' - b * val S' + k) hS' hS le' fun U hU h₁ h₂ => by
    linarith [excess' hU h₁ h₂]
  obtain ⟨A, ⟨hA, A₁, A₂⟩, max⟩ := ((complete.closedDegree δ).interval T' T).exists_isStep ⟨hT, le, le_rfl⟩ a
  have stable := H hT' hT le fun U hU h₁ h₂ => max U ⟨hU, h₁, h₂⟩
  have bottom : M.left κ T' ⊓ V = M.left κ T' ⊓ M.right ι S := le_antisymm (by gcongr) (le_inf inf_le_left ge₁)
  have i₁ := bound.deg_le complete δ hT' hA A₁ hV (le_trans (by gcongr) ge₂) (le_sup_of_le_right top₂) a
    (CompleteMetricLattice.val_nonneg S) (by
      rintro U hU h₁ h₂ B (rfl | rfl) lt
      · have := val_mono (inf_le_inf_left (M.left κ U) (act_mono (Move.rename IndexRelabelling.even).first top₂))
        rw [first_right, mul.independent hS hU] at this
        rw [bottom, mul.independent hS hT']
        linarith
      · exact (lt.not_ge (stable.le mul.isNeutral hU h₁ (h₂.trans (act_mono _ A₂)))).elim)
  have i₂ := bound.deg_le complete δ hA hT A₂ hV ge₂ (le_sup_of_le_right top₂) a
    (CompleteMetricLattice.val_nonneg S') (by
      rintro U hU h₁ h₂ B (rfl | rfl) lt
      · exact (lt.not_ge (stable.le mul.isNeutral hU ((act_mono _ A₁).trans h₁) h₂)).elim
      · have := relVal_mono (act_mono (Move.rename IndexRelabelling.even).first ge₂) (le_refl (M.left κ U))
        rw [relVal, relVal, val_hom_app, val_hom_app, inf_comm _ (M.left κ U), inf_comm _ (M.left κ U), Hom.app_inf,
          first_left, first_right, left_inf_inf h₂, mul.independent hS' hU, mul.independent hS' hT] at this
        rw [inf_eq_right.2 top₁]
        linarith)
  rw [bottom, mul.deg_inf _ _ hT' hS, mul.independent hS hT'] at i₁
  rw [inf_eq_right.2 top₁] at i₂
  rw [mul.deg_sup _ _ hT' hT hS' hS le le', mul.val_sup hT' hT hS' hS le le']
  linear_combination i₁ + i₂ + mul_le_mul_of_nonneg_left (excess hA A₁ A₂) (sub_nonneg.2 (val_mono le'))

end FontaineMazurTheory.System
