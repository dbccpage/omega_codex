import Gln.Reciprocity.FontaineMazur.Cover.Defect.Basic

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice

namespace FontaineMazurTheory.Cover

open Bundle Defect

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {E W T : Bundle Λ} [IsSpace W] {X : Scales ℕ} [X.IsFar] [law.Along X] {V : Places P law} {d η η' : ℝ}
  {S : (Pt K → ℝ) → E.Sub} {t : Tensor E W T} {c c' : ℝ → ℝ} {D : Pt K → ℝ} {U U' : T.Sub} {Y Y' : (X.farBundle W).Lat}
  {κ : ℝ} {R : E.Sub}

theorem Defect.exists_maximal {s : Set (Pt K → ℝ)} {M : Pt K → ℝ} (hM : IsDivisor M) (zero : 0 ∈ s)
    (bound : ∀ D ∈ s, IsDivisor D ∧ D ≤ M)
    (closed : ∀ (F : ℕ → Pt K → ℝ) D, (∀ n, F n ∈ s) → IsDivisor D → D ≤ M → (∀ n, F n ≤ D) →
      Tendsto (fun n => deg (F n)) atTop (𝓝 (deg D)) → D ∈ s) :
    ∃ D ∈ s, ∀ D' ∈ s, D ≤ D' → deg D' ≤ deg D := by
  have step (n : ℕ) (D : s) : ∃ D' : s, D ≤ D' ∧ ∀ D'' : s, D ≤ D'' → deg D''.1 ≤ deg D'.1 + 1 / (n + 1) := by
    have bdd : BddAbove ((fun D : s => deg D.1) '' Ici D) :=
      ⟨deg M, forall_mem_image.2 fun D _ => (bound _ D.2).1.deg_mono hM (bound _ D.2).2⟩
    obtain ⟨_, ⟨D', le, rfl⟩, lt⟩ := exists_lt_of_lt_csSup ((nonempty_Ici (a := D)).image fun D : s => deg D.1)
      (sub_lt_self _ (Nat.one_div_pos_of_nat (n := n)))
    exact ⟨D', le, fun D'' h => by linarith [le_csSup bdd (mem_image_of_mem _ (mem_Ici.2 h))]⟩
  choose next le near using step
  let F (n : ℕ) : s := Nat.rec ⟨0, zero⟩ next n
  have mono (x) : Monotone fun n => (F n).1 x := monotone_nat_of_le_succ fun n => le n (F n) x
  have hF (n) := bound _ (F n).2
  let D (x) := ⨆ n, (F n).1 x
  have lim (x) : Tendsto (fun n => (F n).1 x) atTop (𝓝 (D x)) :=
    tendsto_atTop_ciSup (mono x) ⟨M x, forall_mem_range.2 fun n => (hF n).2 x⟩
  have ge (n) : (F n).1 ≤ D := fun x => (mono x).ge_of_tendsto (lim x) n
  have top : D ≤ M := fun x => ciSup_le fun n => (hF n).2 x
  have hD : IsDivisor D :=
    hM.of_le (aestronglyMeasurable_of_tendsto_ae _ (fun n => (hF n).1.2.1) (.of_forall lim)) (ge 0) top
  refine ⟨D, closed _ D (fun n => (F n).2) hD top ge
    (integral_tendsto_of_tendsto_of_monotone (fun n => (hF n).1.2) hD.2 (.of_forall mono) (.of_forall lim)),
    fun D' mem h => le_of_forall_pos_le_add fun ε pos => ?_⟩
  obtain ⟨n, lt⟩ := exists_nat_one_div_lt pos
  exact (near n (F n) ⟨D', mem⟩ ((ge n).trans h)).trans (add_le_add ((hF (n + 1)).1.deg_mono hD (ge (n + 1))) lt.le)

theorem HasJets.exists_generating (h : HasJets V d S c) (ge : S (base c) ≤ R) (le : κ ≤ 1) :
    ∃ D, IsDivisor D ∧ D ≤ base c ∧ d * relVal R (S D) ≤ κ * deg D ∧
      ∀ F, IsDivisor F → Weil.deg c + deg F ≤ d → κ * deg F ≤ d * relVal (R ⊓ S D) (S (D + F)) := by
  have pos := h.curve.pos.le
  obtain ⟨D, ⟨hD, top, small⟩, max⟩ := exists_maximal (s := {D | IsDivisor D ∧ D ≤ base c ∧ d * relVal R (S D) ≤ κ * deg D})
    h.isDivisor ⟨.zero, h.isDivisor.1, by simp [h.curve.map_zero, relVal]⟩ (fun _ h => ⟨h.1, h.2.1⟩)
    fun F D mem hD top le lim => ⟨hD, top, by
      have := ge_of_tendsto' (b := d * relVal R (S D)) ((lim.const_mul κ).add (lim.const_sub (deg D))) fun n => by
        have := mul_le_mul_of_nonneg_left (relVal_triangle R (S (F n)) (S D)) pos
        rw [relVal_of_ge (h.curve.anti (mem n).1 hD (le n))] at this
        linarith [(mem n).2.2, h.curve.val_sub_le (mem n).1 hD (le n)]
      linarith⟩
  refine ⟨D, hD, top, small, fun F hF room => ?_⟩
  have hc := h.isDivisor
  have sum := hD.add hF
  have mid := sum.inf hc
  have above : D ≤ (D + F) ⊓ base c := le_inf (le_add_of_nonneg_right hF.1) top
  have h₁ : κ * (deg ((D + F) ⊓ base c) - deg D) ≤ d * (relVal R (S ((D + F) ⊓ base c)) - relVal R (S D)) := by
    by_contra! lt
    rw [le_antisymm (max _ ⟨mid, inf_le_right, by linarith⟩ above) (hD.deg_mono mid above)] at lt
    linarith [mul_le_mul_of_nonneg_left (relVal_mono (le_refl R) (h.curve.anti hD mid above)) pos]
  have h₂ := mul_le_mul_of_nonneg_left
    (relVal_mono (le_inf ge (h.curve.anti mid hc inf_le_right)) (le_refl (S (D + F)))) pos
  have h₃ := deg_sup_add_deg_inf sum.2 hc.2
  have h₄ := h.curve.val_eq (sum.sup hc)
  rw [hD.deg_add hF, deg_base] at h₃
  rw [max_eq_left (by linarith [hD.deg_mono mid above]), h.curve.map_sup sum hc, inf_comm] at h₄
  simp only [relVal, inf_assoc, inf_of_le_right (h.curve.anti mid sum inf_le_left),
    inf_of_le_right (h.curve.add_le_left hD hF)] at h₁ h₂ ⊢
  linarith [h.val_base, mul_nonneg (sub_nonneg.2 le) (sub_nonneg.2 ((mid.deg_mono sum inf_le_left).trans_eq (hD.deg_add hF)))]

theorem HasJets.le_mapLength_of_isRational (h : HasJets V d S c) (t : Tensor E W T) {N} {fibre : Pt K → E.Sub}
    (hN : X.IsRational V N fibre) {k : ℝ} (rank : ∀ y, k ≤ relVal R (fibre y))
    (hY : Y ∈ Icc (-X.farDepth V (base c) +ᵥ (X.farBundle W).o) (X.farBundle W).o) :
    k * -val Y ≤ mapLength ((X.farTensor t).left (X.old R)) (X.farBundle T).o ((X.farTensor t).left N)
      ((X.farTensor t).lat (X.farBundle E).o Y) := le_of_forall_pos_le_add fun ε pos => by
  obtain ⟨ε', pos', lt⟩ := exists_pos_mul_lt pos (size (X.farChart V (base c)))
  obtain ⟨θ, hθ, near⟩ := hN ε' pos'
  refine (le_mapLength_of_locally (X.farTensor t) (X.farChart V) (ε := ε') (fun y => ?_) h.isDivisor.2 h.isDivisor.1 hY).trans
    (add_le_add le_rfl (by linarith))
  have ball := isDivisor_ballIndicator y θ
  refine ⟨_, (ball.smul hθ.le).2, (ball.smul hθ.le).1, ⟨θ, hθ, ?_⟩, fun δ hδ le =>
    ⟨X.old (fibre y), (X.farLimit E).contact_constLimit _ _ hδ, by simpa using rank y, ?_⟩⟩
  · filter_upwards [Metric.ball_mem_nhds y hθ] with x hx
    simp [indicator_of_mem hx]
  · have := near y δ hδ (le.trans_eq (X.farDepth_smul V θ ball.2))
    rw [dist_red] at this
    rw [IsSpace.dim_eq]
    linarith [lengthMod_nonneg δ (X.old (fibre y)) N]

theorem HasJets.le_farLength_of_generating (h : HasJets V d S c) (t : Tensor E W T) (hD : IsDivisor D) (top : D ≤ base c)
    (le : R ≤ S D) (gen : ∀ F, IsDivisor F → Weil.deg c + deg F ≤ d → κ * deg F ≤ d * relVal R (S (D + F)))
    (hY : Y ∈ Icc (-X.farDepth V (base c) +ᵥ (X.farBundle W).o) (-X.farDepth V D +ᵥ (X.farBundle W).o)) :
    κ * (-val Y - deg D) ≤ X.farLength d S t (t.left R) Y := h.curve.le_farLength t fun ε pos => by
  filter_upwards [eventually_bump (sub_pos.2 h.lt), h.curve.eventually_lengthMod_le X hD (half_pos pos),
    h.eventually_le_fibreLength (h.left_le t hD top) hY.1 _ (half_pos pos)] with ψ ⟨hψ, zpos, room⟩ vanish whole
  have hδ := X.farDepth_nonneg V hD
  have hZ := Lat.le_neg_vadd_iff.1 hY.2
  have rank := h.le_mapLength_of_isRational t (h.curve.isRational_inf_farSections X hD hψ) (R := R) (k := κ * (deg ψ / d))
    (fun y => by
      rw [← mul_div_assoc, div_le_iff₀' h.curve.pos]
      simpa only [deg_left] using gen _ (hψ.isDivisor.left y) (by rw [deg_left]; linarith))
    ⟨hY.1.trans (Lat.le_vadd hδ Y), hZ⟩
  have mono := OrderHomClass.mono (X.farTensor t).left
  have exchange := mapLength_exchange (mono (OrderHomClass.mono X.old le)) (mono (inf_le_left (b := X.farSections S ψ)))
    (mono inf_le_right) (X.farBundle T).o ((X.farTensor t).lat (X.farBundle E).o Y)
    ((X.farTensor t).lat (X.farBundle E).o (X.farDepth V D +ᵥ Y))
  have slab := ((X.farTensor t).mapLength_subquotientTensor (inf_le_left (a := X.old (S D)) (b := X.farSections S ψ)) (X.farBundle E).o
    (X.farBundle W).o (X.farDepth V D +ᵥ Y)).trans_le
    (mul_le_mul_of_nonneg_right (h.curve.relVal_farSections_le X hψ.isDivisor _) (relVal_nonneg ..))
  have twist := (X.farTensor t).mapLength_left (X.old (S D)) (X.farSections S ψ) (X.farBundle E).o
    (-X.farDepth V D +ᵥ (X.farBundle E).o) (X.farDepth V D +ᵥ Y)
  rw [Tensor.vadd_lat, ← Tensor.lat_vadd, neg_vadd_vadd, mapLength_o hδ] at twist
  rw [Tensor.lat_o, relVal_of_ge hZ] at slab
  rw [← sub_le_iff_le_add, Scales.fibreLength, le_unit_iff h.curve.pos zpos, X.farSubspace_left] at whole ⊢
  simp only [Lat.val_vadd, X.size_farDepth V hD.2, IsSpace.dim_eq, val_o, t.val_left] at rank slab twist whole
  generalize deg ψ / d = z at *
  linarith [congrArg (· * z) (h.val_eq hD top)]

end FontaineMazurTheory.Cover
