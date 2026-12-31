import Gln.Reciprocity.FontaineMazur.Cover.Defect.Length

noncomputable section

open Filter MetricLattice

namespace FontaineMazurTheory

open Cover Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {E W T : Bundle Λ} [IsSpace W] {X : Scales ℕ} [X.IsFar] [law.Along X] {V : Places P law} {d η η' : ℝ}
  {S : (Pt K → ℝ) → E.Sub} {t : Tensor E W T} {c c' : ℝ → ℝ} {D : Pt K → ℝ} {U U' : T.Sub} {Y Y' : (X.farBundle W).Lat}

variable (X t) in
theorem Cover.HasJets.hasDefect_sections (h : HasJets V d S c) (hD : IsDivisor D) (le : D ≤ base c) :
    X.HasDefect V d S t c (t.left (S D)) (-X.farDepth V D +ᵥ (X.farBundle W).o) 0 := by
  refine ⟨h, h.left_le t hD le, h.twist_le X W hD le, Lat.neg_vadd_le (X.farDepth_nonneg V hD) _, ?_⟩
  simp only [t.val_left, Lat.val_vadd, IsSpace.dim_eq, size_neg, X.size_farDepth V hD.2, val_o]
  linarith [h.val_eq hD le, h.curve.farLength_sections_le X t hD]

namespace Scales.HasDefect

omit [IsSpace W] [law.Along X] in
theorem mono (h : X.HasDefect V d S t c U Y η) (le : η ≤ η') : X.HasDefect V d S t c U Y η' :=
  { h with le := h.le.trans le }

omit [IsSpace W] [law.Along X] in
theorem hasLattice (h : X.HasDefect V d S t c U Y η) : X.HasLattice V d S t c U Y η := ⟨U, by simpa using h⟩

variable (h : X.HasDefect V d S t c U Y η) (h' : X.HasDefect V d S t c U' Y' η')
include h

theorem farLength_le : X.farLength d S t U Y ≤ η := by linarith [h.le, h.jets.le_farLength h.ge h.lat_ge]

theorem nonneg : 0 ≤ η := (h.jets.curve.farLength_nonneg t U Y).trans h.farLength_le

theorem abs_val_le : |d * (1 - val U) + val Y| ≤ η := by
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [h.le, h.jets.le_farLength h.ge h.lat_ge, h.jets.curve.farLength_nonneg t U Y]

theorem of_dist_lat (ge : -X.farDepth V (base c) +ᵥ (X.farBundle W).o ≤ Y') (le : Y' ≤ (X.farBundle W).o) :
    X.HasDefect V d S t c U Y' (η + dist Y Y') := ⟨h.jets, h.ge, ge, le, by
  linarith [h.le, h.jets.curve.farLength_le_add t U Y Y', dist_eq_relVal_add_relVal Y Y', val_sub_val Y Y']⟩

theorem of_le (ge : t.left (S (base c)) ≤ U') (le : U' ≤ U) :
    X.HasDefect V d S t c U' Y (η + d * (val U - val U')) :=
  ⟨h.jets, ge, h.lat_ge, h.lat_le, by linarith [h.le, h.jets.curve.farLength_mono t le Y]⟩

theorem of_jets_le (jets : HasJets V d S c') (le : c ≤ c') : X.HasDefect V d S t c' U Y η :=
  ⟨jets, (jets.left_le t h.jets.isDivisor (base_mono le)).trans h.ge,
    (jets.twist_le X W h.jets.isDivisor (base_mono le)).trans h.lat_ge, h.lat_le, h.le⟩

theorem relVal_le_farLength (le : Y' ≤ Y) (U' : T.Sub) : d * relVal U' U ≤ η + X.farLength d S t U' Y' := by
  have := h.jets.curve.farLength_sup_le t U' U (le.trans h.lat_le) h.lat_le
  rw [sup_of_le_right le] at this
  rw [relVal_eq_val_sup_sub]
  linarith [h.le, h.jets.le_farLength (le_sup_of_le_right (a := U') h.ge) h.lat_ge, h.jets.curve.farLength_nonneg t U Y]

theorem relVal_le_farRank {Z : (X.farBundle W).Sub} (le : Z.red (X.farDepth V (base c)) ≤ Y) (U' : T.Sub) :
    d * relVal U' U ≤ η + Weil.deg c * X.farRank d S t U' Z := by
  rw [← h.jets.size_depth X]
  linarith [h.relVal_le_farLength le U', h.jets.curve.farLength_red_le t (h.jets.depth_nonneg X) U' Z]

section

include h'

theorem sup : X.HasDefect V d S t c (U ⊔ U') (Y ⊔ Y') (η + η') := by
  refine ⟨h.jets, le_sup_of_le_left h.ge, le_sup_of_le_left h.lat_ge, sup_le h.lat_le h'.lat_le, ?_⟩
  linarith [h.le, h'.le, h.jets.curve.farLength_sup_le t U U' h.lat_le h'.lat_le, val_sup_add_val_inf Y Y',
    congrArg (d * ·) (val_sup_add_val_inf U U'), (h.jets.curve.farLength_submodular t U U' h.lat_le h'.lat_le).1
      (h.jets.eventually_le_fibreLength (le_inf h.ge h'.ge) (le_inf h.lat_ge h'.lat_ge))]

theorem inf : X.HasDefect V d S t c (U ⊓ U') (Y ⊓ Y') (η + η') := by
  refine ⟨h.jets, le_inf h.ge h'.ge, le_inf h.lat_ge h'.lat_ge, inf_le_of_left_le h.lat_le, ?_⟩
  linarith [h.le, h'.le, h.jets.curve.farLength_inf_le t U U' h.lat_le h'.lat_le, val_sup_add_val_inf Y Y',
    congrArg (d * ·) (val_sup_add_val_inf U U'), (h.jets.curve.farLength_submodular t U U' h.lat_le h'.lat_le).2
      (h.jets.eventually_le_fibreLength (le_sup_of_le_left h.ge) (le_sup_of_le_left h.lat_ge))]

theorem abs_dist_le : |d * dist U U' - dist Y Y'| ≤ η + η' := by
  rw [MetricLattice.dist_eq, MetricLattice.dist_eq]
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [h.le, h'.le, val_sup_add_val_inf Y Y', congrArg (d * ·) (val_sup_add_val_inf U U'),
    h.jets.curve.farLength_inf_le t U U' h.lat_le h'.lat_le, h.jets.curve.farLength_sup_le t U U' h.lat_le h'.lat_le,
    h.jets.le_farLength (h.sup h').ge (h.sup h').lat_ge, h.jets.le_farLength (h.inf h').ge (h.inf h').lat_ge]

theorem abs_relVal_le : |d * relVal U U' - relVal Y Y'| ≤ η + η' := by
  have h₁ := abs_le.1 (h.abs_dist_le h')
  have h₂ := abs_le.1 h.abs_val_le
  have h₃ := abs_le.1 h'.abs_val_le
  simp only [dist_eq_val_add_sub, relVal] at h₁ ⊢
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

end

theorem restrict (jets : HasJets V d S c') (le : c' ≤ c) :
    X.HasDefect V d S t c' (U ⊔ t.left (S (base c'))) (Y ⊔ (-X.farDepth V (base c') +ᵥ (X.farBundle W).o)) η :=
  have := h.sup (h.jets.hasDefect_sections X t jets.isDivisor (base_mono le))
  ⟨jets, le_sup_right, le_sup_right, this.lat_le, this.le.trans (add_zero _).le⟩

end Scales.HasDefect

namespace Scales.HasLattice

section

omit [IsSpace W] [law.Along X]

theorem jets (h : X.HasLattice V d S t c U Y η) : HasJets V d S c := h.choose_spec.jets

theorem lat_ge (h : X.HasLattice V d S t c U Y η) : -X.farDepth V (base c) +ᵥ (X.farBundle W).o ≤ Y := h.choose_spec.lat_ge

theorem lat_le (h : X.HasLattice V d S t c U Y η) : Y ≤ (X.farBundle W).o := h.choose_spec.lat_le

theorem mono (h : X.HasLattice V d S t c U Y η) (le : η ≤ η') : X.HasLattice V d S t c U Y η' :=
  h.imp fun _ h => h.mono (by linarith)

theorem of_dist (h : X.HasLattice V d S t c U Y η) (U' : T.Sub) : X.HasLattice V d S t c U' Y (η + d * dist U U') :=
  h.imp fun A h => h.mono (by linarith [mul_le_mul_of_nonneg_left (dist_triangle_left U' A U) h.jets.curve.pos.le])

end

variable (h : X.HasLattice V d S t c U Y η) (h' : X.HasLattice V d S t c U' Y' η')
include h

theorem abs_val_le : |d * (1 - val U) + val Y| ≤ η := by
  obtain ⟨A, h⟩ := h
  have h₁ := abs_le.1 h.abs_val_le
  have h₂ := abs_le.1 (abs_val_sub_val_le U A)
  have pos := h.jets.curve.pos.le
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [h₁.1, h₁.2, mul_le_mul_of_nonneg_left h₂.1 pos, mul_le_mul_of_nonneg_left h₂.2 pos]

theorem nonneg : 0 ≤ η := (abs_nonneg _).trans h.abs_val_le

theorem of_dist_lat (ge : -X.farDepth V (base c) +ᵥ (X.farBundle W).o ≤ Y') (le : Y' ≤ (X.farBundle W).o) :
    X.HasLattice V d S t c U Y' (η + dist Y Y') := h.imp fun _ h => (h.of_dist_lat ge le).mono (by linarith)

theorem of_jets_le (jets : HasJets V d S c') (le : c ≤ c') : X.HasLattice V d S t c' U Y η :=
  h.imp fun _ h => h.of_jets_le jets le

theorem restrict (jets : HasJets V d S c') (le : c' ≤ c) :
    X.HasLattice V d S t c' (U ⊔ t.left (S (base c'))) (Y ⊔ (-X.farDepth V (base c') +ᵥ (X.farBundle W).o)) η :=
  let ⟨_, h⟩ := h
  ⟨_, (h.restrict jets le).mono (sub_le_sub_left
    (mul_le_mul_of_nonneg_left ((dist_sup_sup_le_add ..).trans (by simp)) jets.curve.pos.le) _)⟩

include h'

theorem sup : X.HasLattice V d S t c (U ⊔ U') (Y ⊔ Y') (η + η') :=
  let ⟨A, h⟩ := h
  let ⟨A', h'⟩ := h'
  ⟨_, (h.sup h').mono (by linarith [mul_le_mul_of_nonneg_left (dist_sup_sup_le_add U A U' A') h.jets.curve.pos.le])⟩

theorem inf : X.HasLattice V d S t c (U ⊓ U') (Y ⊓ Y') (η + η') :=
  let ⟨A, h⟩ := h
  let ⟨A', h'⟩ := h'
  ⟨_, (h.inf h').mono (by linarith [mul_le_mul_of_nonneg_left (dist_inf_inf_le_add U A U' A') h.jets.curve.pos.le])⟩

theorem abs_dist_le : |d * dist U U' - dist Y Y'| ≤ η + η' := by
  obtain ⟨A, h⟩ := h
  obtain ⟨A', h'⟩ := h'
  have h₁ := abs_le.1 (h.abs_dist_le h')
  have h₂ := abs_le.1 ((Real.dist_eq ..).ge.trans (dist_dist_dist_le U U' A A'))
  have pos := h.jets.curve.pos.le
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [h₁.1, h₁.2, mul_le_mul_of_nonneg_left h₂.1 pos, mul_le_mul_of_nonneg_left h₂.2 pos]

theorem abs_relVal_le : |d * relVal U U' - relVal Y Y'| ≤ η + η' := by
  have h₁ := abs_le.1 (h.abs_dist_le h')
  have h₂ := abs_le.1 h.abs_val_le
  have h₃ := abs_le.1 h'.abs_val_le
  simp only [dist_eq_val_add_sub, relVal] at h₁ ⊢
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

end Scales.HasLattice

section

variable {ι : Type*} {s : Finset ι} (ne : s.Nonempty) {U : ι → T.Sub} {Y : ι → (X.farBundle W).Lat} {η : ι → ℝ}

theorem Scales.HasDefect.finsetSup (h : ∀ i ∈ s, X.HasDefect V d S t c (U i) (Y i) (η i)) :
    X.HasDefect V d S t c (s.sup U) (s.sup' ne Y) (∑ i ∈ s, η i) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h
  | cons i s _ ne ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sup_cons, Finset.sup'_cons ne, Finset.sum_cons]
    exact h.1.sup (ih h.2)

theorem Scales.HasDefect.finsetInf (h : ∀ i ∈ s, X.HasDefect V d S t c (U i) (Y i) (η i)) :
    X.HasDefect V d S t c (s.inf U) (s.inf' ne Y) (∑ i ∈ s, η i) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h
  | cons i s _ ne ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.inf_cons, Finset.inf'_cons ne, Finset.sum_cons]
    exact h.1.inf (ih h.2)

theorem Scales.HasLattice.finsetSup (h : ∀ i ∈ s, X.HasLattice V d S t c (U i) (Y i) (η i)) :
    X.HasLattice V d S t c (s.sup U) (s.sup' ne Y) (∑ i ∈ s, η i) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h
  | cons i s _ ne ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sup_cons, Finset.sup'_cons ne, Finset.sum_cons]
    exact h.1.sup (ih h.2)

theorem Scales.HasLattice.finsetInf (h : ∀ i ∈ s, X.HasLattice V d S t c (U i) (Y i) (η i)) :
    X.HasLattice V d S t c (s.inf U) (s.inf' ne Y) (∑ i ∈ s, η i) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h
  | cons i s _ ne ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.inf_cons, Finset.inf'_cons ne, Finset.sum_cons]
    exact h.1.inf (ih h.2)

end

namespace Cover.HasJets

variable (h : HasJets V d S c) (X t)
include h

theorem hasDefect_top : X.HasDefect V d S t c ⊤ (X.farBundle W).o 0 := by
  simpa [h.curve.map_zero] using h.hasDefect_sections X t .zero h.isDivisor.1

theorem hasDefect_of_farRank (U : T.Sub) (Z : (X.farBundle W).Sub) :
    X.HasDefect V d S t c (U ⊔ t.left (S (base c))) (Z.red (X.farDepth V (base c)))
      (2 * Weil.deg c * X.farRank d S t U Z + (Weil.deg c * val Z - d * relVal U (t.left (S (base c))))) := by
  have hδ := h.depth_nonneg X
  refine ⟨h, le_sup_right, Z.le_red _, Z.red_le_o hδ, ?_⟩
  have h₁ := h.curve.farLength_sup_le t U (t.left (S (base c))) (Z.red_le_o hδ) (Lat.neg_vadd_le hδ _)
  have h₂ := h.curve.farLength_red_le t hδ U Z
  rw [Z.red_sup_vadd le_rfl] at h₁
  simp only [Z.val_red hδ, h.size_depth X, IsSpace.dim_eq, relVal_eq_val_sup_sub, t.val_left] at h₂ ⊢
  linarith [h.val_base, h.curve.farLength_sections_le X t h.isDivisor]

theorem hasDefect_right (Z : W.Sub) :
    X.HasDefect V d S t c (t.right Z ⊔ t.left (S (base c))) ((X.old Z).red (X.farDepth V (base c))) 0 := by
  refine (h.hasDefect_of_farRank X t _ _).mono ?_
  rw [le_antisymm ((h.curve.farRank_right_le t Z _).trans (relVal_nonpos_iff.2 le_rfl)) (h.curve.farRank_nonneg ..),
    relVal, inf_comm, t.val_inf, t.val_right, h.curve.dim_eq, Scales.BundleLimit.val_constLimit]
  linarith [congrArg (· * val Z) h.val_base]

theorem hasDefect_condition (hD : IsDivisor D) (le : D ≤ base c) (Z : W.Sub) :
    X.HasDefect V d S t c (t.left (S D) ⊔ t.right Z) ((X.old Z).red (X.farDepth V D)) 0 := by
  have := (h.hasDefect_right X t Z).sup (h.hasDefect_sections X t hD le)
  rwa [Sub.red_sup_vadd (X.farDepth_mono V hD.2 h.isDivisor.2 le), sup_assoc, sup_of_le_right (h.left_le t hD le),
    sup_comm, add_zero] at this

theorem hasDefect_product (hD : IsDivisor D) (le : D ≤ base c) (Z : W.Sub) :
    X.HasDefect V d S t c (t.left (S D) ⊓ t.right Z ⊔ t.left (S (base c)))
      ((X.old Z).cut (-X.farDepth V D +ᵥ (X.farBundle W).o) (-X.farDepth V (base c) +ᵥ (X.farBundle W).o)) 0 := by
  have sections := h.hasDefect_sections X t hD le
  have := (h.hasDefect_right X t Z).inf sections
  rwa [Sub.red, Sub.cut_inf _ _ sections.lat_ge, inf_of_le_right sections.lat_le, inf_comm,
    ← inf_sup_assoc_of_le _ sections.ge, add_zero] at this

end Cover.HasJets

end FontaineMazurTheory
