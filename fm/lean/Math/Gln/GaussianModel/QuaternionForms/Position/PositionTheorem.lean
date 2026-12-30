import Gln.GaussianModel.QuaternionForms.Statement.Newton
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.Theorems
import Gln.GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Places

noncomputable section
namespace QuaternionForms.Position
open Set Function MeasureTheory Quaternion

variable {F E D ι : Type} [VField F] [VComplete F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D}
  {Δ : Disc S} {c : Const F →ᵣ 𝒪 E} {Z : Shape D} {x : ι → Point c} {a : ι → ℍ}

theorem _root_.QuaternionForms.PreDisc.Places.exists_of_eq (h : Δ.Places Z x a) {i j} (e : x i = x j) : ∃ g ∈ Z.H, a i = a j * g.1 := by
  by_cases t : Z.H = ⊤
  · have : ‖a i‖ = ‖a j‖ := by
      have := h.depth i
      rw [e, h.depth j, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at this
      simpa using this.symm
    exact ⟨⟨(a j)⁻¹ * a i, by simp [this, h.ne_zero]⟩, by simp [t], by simp [h.ne_zero]⟩
  have k := h.comp ![j, j]
  rw [show x ∘ ![j, j] = x ∘ ![i, j] from funext (Fin.forall_fin_two.2 ⟨e.symm, rfl⟩)] at k
  have := congrFun ((h.comp ![i, j]).density_eq k 0 1) 1
  simp only [(Supplement.rep_one Z).density, inv_one, mul_one] at this
  exact (newton_eq_top_iff t).1 (this.trans ((newton_eq_top_iff t).2 ⟨1, one_mem _, by simp⟩))

theorem mk_eq_mk {H : Subgroup S3} {a b : ℍˣ} : (a : Newton.Cone H) = b ↔ ∃ g ∈ H, b.1 = a.1 * g.1 := by
  rw [QuotientGroup.eq, Subgroup.mem_map]
  exact exists_congr fun g => and_congr_right' (by rw [eq_inv_mul_iff_mul_eq, Units.ext_iff, eq_comm]; rfl)

theorem potential_eq (H : Subgroup S3) [CompactSpace H] [IsClosed (H : Set S3)] (a b : ℍˣ) : Newton.potential H a b = newton H a b := by
  obtain ⟨g, m, u⟩ := mk_eq_mk.1 (QuotientGroup.out_eq' (a : Newton.Cone H)).symm
  obtain ⟨h, n, v⟩ := mk_eq_mk.1 (QuotientGroup.out_eq' (b : Newton.Cone H)).symm
  rw [← newton_mul_mem_left m, ← newton_mul_mem_right n, ← u, ← v, newton, Newton.potential]
  let := borel H
  have : BorelSpace H := ⟨rfl⟩
  have : IsProbabilityMeasure (Measure.haarMeasure (G := H) ⊤) := ⟨Measure.haarMeasure_self⟩
  have e := map_eq_haarOn (Measure.haarMeasure (G := H) ⊤) H.subtype continuous_subtype_val
  rw [H.range_subtype] at e
  rw [← e, H.coe_subtype, lintegral_map (by fun_prop) (Continuous.measurable continuous_subtype_val)]

theorem exists_positions (h : Δ.Obeys Z) (c : Const F →ᵣ 𝒪 E) : ∃ b : Point c → Newton.Cone Z.H, ∀ x y : Point c,
    x.depth ≠ 0 → x.depth ≠ ⊤ → y.depth ≠ 0 → y.depth ≠ ⊤ → Δ.Places Z ![x, y] ![(b x).out.1, (b y).out.1] := by
  obtain ⟨a, h⟩ := h (fun x : {x : Point c // x.depth ≠ 0 ∧ x.depth ≠ ⊤} => x.1) (·.2.1) (·.2.2)
  obtain ⟨b, e⟩ := Subtype.val_injective.surjective_comp_right (γ := Newton.Cone Z.H) fun x => (Units.mk0 _ (h.ne_zero x) :)
  choose g m e using fun x : {x : Point c // x.depth ≠ 0 ∧ x.depth ≠ ⊤} => mk_eq_mk.1 ((QuotientGroup.out_eq' (b x.1)).trans (congrFun e x)).symm
  simp only [Units.val_mk0] at e
  refine ⟨b, fun x y z t z' t' => ?_⟩
  have := (h.mul_mem m).comp ![⟨x, z, t⟩, ⟨y, z', t'⟩]
  simp only [← e] at this
  rwa [← FinVec.map_eq, ← FinVec.map_eq] at this

theorem position_move {x : Point c} {σ : D} {a b : ℍˣ} (h : Δ.Places Z ![S.move σ x, x] ![a.1, b.1]) {w : ℍˣ} (r : Supplement.Rep Z σ w) :
    (a : Newton.Cone Z.H) = (b * w⁻¹ : ℍˣ) := by
  obtain ⟨g, m, e⟩ := (h.move ![1, σ]).exists_of_eq (i := 0) (j := 1) (by simp)
  have := ((r.mul (Supplement.rep_u Z σ).inv).mul (Supplement.rep_one_iff.2 ⟨g, m, rfl⟩)).mul (Supplement.rep_u Z 1)
  simp only [mul_inv_cancel, mul_one] at this
  obtain ⟨k, n, f⟩ := Supplement.rep_one_iff.1 this
  refine (mk_eq_mk.2 ⟨k, n, ?_⟩).symm
  simpa [← f, mul_assoc] using (mul_inv_eq_iff_eq_mul₀ (Z.u_ne_zero _)).1 e

theorem theoremB_of (h : ∀ (F D : Type) [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] (S : Scaling F D)
    (Δ : Disc S), ∃ Z, Δ.Obeys Z) : TheoremB := by
  intro F D _ _ _ _ _ _ S Δ'
  obtain ⟨Δ, agrees⟩ := Δ'.exists_disc
  obtain ⟨Z, h⟩ := h F D S Δ
  obtain ⟨u, cont, -, rep⟩ := Z.exists_hom (posHom D) (continuous_pos (D := D))
  have : CompactSpace Z.H := isCompact_iff_compactSpace.1 Z.isClosed_H.isCompact
  refine ⟨Z.H, this, u, cont, fun E _ _ c => ?_⟩
  obtain ⟨b, h⟩ := exists_positions h c
  have move {x : Point c} (z : x.depth ≠ 0) (t : x.depth ≠ ⊤) {σ} {w : ℍˣ} (r : Supplement.Rep Z σ w) : b (S.move σ x) = ((b x).out * w⁻¹ : ℍˣ) :=
    (QuotientGroup.out_eq' _).symm.trans (position_move (h (S.move σ x) x (by rw [S.depth_move]; simp [z])
      (by rw [S.depth_move]; exact ENNReal.mul_ne_top (by simp) t) z t) r)
  refine ⟨b, fun x z t => ⟨by simpa using (h x x z t z t).depth_eq 0, fun σ => move z t ((rep σ _).1 (QuotientGroup.out_eq' _)), fun y z' t' => ?_⟩⟩
  have h := h x y z t z' t'
  have e (σ) := h.mem_unequal (σ := σ) (i := 0) (j := 1)
  have g := h.green 0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e g
  simp only [← e, ofPred_mem_eq]
  rw [agrees x y z z', g, Shape.measure]
  congr 2; funext σ
  rw [move (w := .mk0 _ (Z.u_ne_zero σ)) z' t' (Supplement.rep_u Z σ), ← QuotientGroup.out_eq' (b x), potential_eq]; simp [Shape.density]

end QuaternionForms.Position
