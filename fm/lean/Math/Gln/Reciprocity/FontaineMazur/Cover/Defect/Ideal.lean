import Gln.Reciprocity.FontaineMazur.Cover.Defect.Functoriality
import Gln.Reciprocity.FontaineMazur.Cover.Defect.GeneratedLattice

noncomputable section

open Filter MetricLattice

namespace FontaineMazurTheory.Scales

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {E W T : Bundle Λ} [IsSpace W] {X : Scales ℕ} [X.IsFar] [law.Along X] {V : Places P law} {d η η' : ℝ}
  {S : (Pt K → ℝ) → E.Sub} {t : Tensor E W T} {c c' : ℝ → ℝ} {D : Pt K → ℝ} {U U' : T.Sub} {Y Y' : (X.farBundle W).Lat}
  {κ : ℝ}

theorem HasDefect.exists_divisor {R : E.Sub} (h : X.HasDefect V d S t c (t.left R) Y η) (pos : 0 < κ) (le : κ ≤ 1) :
    ∃ f, IsDivisor f ∧ f ≤ base c ∧ d * dist R (S f) ≤ κ * Weil.deg c + η / κ := by
  have ge : S (base c) ≤ R := (t.leftEmbedding IsSpace.dim_eq).sub_le_sub.1 h.ge
  obtain ⟨D, hD, top, small, gen⟩ := h.jets.exists_generating ge le
  have h' := h.inf (h.jets.hasDefect_sections X t hD top)
  rw [← InfHomClass.map_inf, add_zero] at h'
  have length := h.jets.le_farLength_of_generating t hD top inf_le_right gen ⟨h'.lat_ge, inf_le_right⟩
  have defect := mul_le_mul_of_nonneg_left h'.le pos.le
  rw [t.val_left, IsSpace.dim_eq] at defect
  refine ⟨D, hD, top, ?_⟩
  rw [dist_eq_relVal_add_relVal, mul_add, ← deg_base (K := K)]
  refine add_le_add (small.trans (mul_le_mul_of_nonneg_left (hD.deg_mono h.jets.isDivisor top) pos.le)) ?_
  rw [le_div_iff₀ pos, relVal, inf_comm]
  linarith [congrArg (κ * ·) (h.jets.val_eq hD top), mul_le_mul_of_nonneg_left h'.farLength_le (sub_nonneg.2 le),
    mul_nonneg pos.le (h.jets.curve.farLength_nonneg t (t.left (R ⊓ S D)) (Y ⊓ (-X.farDepth V D +ᵥ (X.farBundle W).o)))]

variable {G : Ground Λ} {S : (Pt K → ℝ) → G.Sub} {R : G.Sub} {Y : (X.farBundle G.toBundle).Lat}

theorem HasLattice.exists_divisor_tensorOn {i j : ℕ ↪ ℕ} {ne : ∀ m n, i m ≠ j n}
    (h : X.HasLattice V d S (G.tensorOn i j ne) c ((G.tensorOn i j ne).left R) Y η) (pos : 0 < κ) (le : κ ≤ 1) :
    ∃ f, IsDivisor f ∧ f ≤ base c ∧ d * dist R (S f) ≤ κ * Weil.deg c + 3 * η / κ := by
  classical
  obtain ⟨U, h⟩ := h
  have curve := h.jets.curve
  let k : ℕ ↪ ℕ := ⟨fun n => if n ∈ Set.range i then 2 * n else 2 * n + 1, fun m n e => by
    dsimp only at e; split_ifs at e <;> omega⟩
  have ki : i.trans k = i.trans IndexRelabelling.even := by ext n; exact if_pos ⟨n, rfl⟩
  have kj : j.trans k = j.trans IndexRelabelling.odd := by ext n; exact if_neg fun ⟨m, e⟩ => ne m n e
  let both := IndexRelabelling.join (j.trans IndexRelabelling.even) (j.trans IndexRelabelling.odd) fun m n => by simp; omega
  let t' := G.tensorOn (i.trans IndexRelabelling.even) both fun m n => by
    have := ne m (n / 2)
    rw [IndexRelabelling.join_apply]; split_ifs <;> simp <;> omega
  have h₁ := h.map (t' := t') curve (G.rename IndexRelabelling.even) (G.rename IndexRelabelling.even)
    (by simp [t', G.rename_rename_sub]) (by simp [t', both, G.rename_rename_lat])
  have h₂ := h.map (t' := t') curve (G.rename k) (G.rename IndexRelabelling.odd)
    (by simp [t', G.rename_rename_sub, ki]) (by simp [t', both, G.rename_rename_lat, kj])
  have near : dist ((G.rename IndexRelabelling.even).sub U) ((G.rename k).sub U) ≤ 2 * dist ((G.tensorOn i j ne).left R) U := by
    refine (dist_triangle_left _ _ ((G.rename k).sub ((G.tensorOn i j ne).left R))).trans ?_
    rw [Embedding.dist_sub, G.tensorOn_left, G.rename_rename_sub, ki, ← G.rename_rename_sub, Embedding.dist_sub, two_mul]
  have gap := mul_nonneg curve.pos.le (dist_nonneg (x := (G.tensorOn i j ne).left R) (y := U))
  have h₃ := ((h₁.of_dist_lat h₂.lat_ge h₂.lat_le).mono (η' := 3 * η - κ * (d * dist ((G.tensorOn i j ne).left R) U)) (by
    linarith [(abs_le.1 (h₁.abs_dist_le h₂)).1, mul_le_mul_of_nonneg_left near curve.pos.le,
      mul_le_mul_of_nonneg_right le gap])).regroup (t' := G.tensor) (curve.map (G.rename i)) (.refl _)
    (by simp [t', G.left_eq, G.rename_rename_sub])
    (farEmbedding_lat_eq_of_forall _ _ (G.rename j) (by simp [t', both, G.unit_lat, G.rename_rename_lat]) Y)
  rw [Embedding.refl_sub, ← G.left_eq] at h₃
  refine (h₃.exists_divisor pos le).imp fun f ⟨hf, top, bound⟩ => ⟨hf, top, ?_⟩
  rw [sub_div, mul_div_cancel_left₀ _ pos.ne', G.tensorOn_left] at bound
  rw [← (G.rename i).dist_sub]
  linarith [mul_le_mul_of_nonneg_left (dist_triangle ((G.rename i).sub R) U ((G.rename i).sub (S f))) curve.pos.le]

theorem HasLattice.exists_divisor (h : X.HasLattice V d S G.tensor c (G.tensor.left R) Y η) (pos : 0 < κ) (le : κ ≤ 1) :
    ∃ f, IsDivisor f ∧ f ≤ base c ∧ d * dist R (S f) ≤ κ * Weil.deg c + 3 * η / κ := by
  have ne : ∀ m n, IndexRelabelling.even m ≠ IndexRelabelling.odd n := fun m n => by simp; omega
  have := h.map (t' := G.tensorOn _ _ ne) h.jets.curve (.refl _) (.refl _) (by simp [G.left_eq]) (by simp [G.unit_lat])
  rw [Embedding.refl_sub, G.left_eq, ← G.tensorOn_left _ _ ne] at this
  exact this.exists_divisor_tensorOn pos le

end FontaineMazurTheory.Scales
