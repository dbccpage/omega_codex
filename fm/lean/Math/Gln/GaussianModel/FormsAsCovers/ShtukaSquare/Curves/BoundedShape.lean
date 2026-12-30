import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Volumes
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open Maass (Divisor Margin)
open scoped Pointwise
variable {n : ℕ} [NeZero n] {α α₀ : Profile (FarGroup n)} {δ C : ℝ}

def drift (α : Profile (FarGroup n)) (u : V n) : ℝ := 1 - (∫ x, min (α (shift x)) (α (shift (x - u)))) / α.mass

structure Shape (α : Profile (FarGroup n)) (δ C : ℝ) where
  φ : Ball.CompactlySupportedFunctions n
  Q : Set (V n)
  (γ χ : Profile (FarGroup n))
  compact : IsCompact Q
  zero : 0 ∈ Q
  range (u) : φ u ∈ Icc 0 1
  mem (u) : φ u ≠ 0 → u ∈ Q
  near (u) : φ u ≠ 0 → drift α u ≤ 2 * δ
  one (u) : drift α u ≤ δ → φ u = 1
  poles : tsupport (α ∘ shift) - tsupport (α ∘ shift) ⊆ Q
  vol : volume.real (Q - Q) ≤ C * α.mass
  bump : α.mass ≤ C * ∫ u, φ u
  le : γ ≤ α
  most : (1 - δ / 2) * α.mass ≤ γ.mass
  margin : Margin γ χ α
  thick : α.mass ≤ C * χ.mass

theorem mass_eq (α : Profile (FarGroup n)) : α.mass = ∫ x, α (shift x) := α.mass_eq_integral

theorem mass_sup (p : 0 < α.mass) (a u : V n) : (α.about (shift a) ⊔ α.about (shift (a + u)) : Profile _).mass = (1 + drift α u) * α.mass := by
  have e : (α.about (shift a) ⊓ α.about (shift (a + u)) : Profile _).mass = ∫ x, min (α (shift x)) (α (shift (x - u))) := by
    rw [mass_eq, ← integral_add_left_eq_self _ a]; congr with x
    simp only [Divisor.inf_apply, Divisor.about_group_apply, shift_inv, shift_mul]; congr 3 <;> abel
  have s (A B : Profile (FarGroup n)) : (A ⊔ B).mass + (A ⊓ B).mass = A.mass + B.mass := by
    simp only [← Divisor.mass_add]; congr 1; ext; simp
  have := s (α.about (shift a)) (α.about (shift (a + u)))
  rw [Divisor.mass_about, Divisor.mass_about] at this
  rw [drift, ← e]; field_simp; linarith

theorem drift_le (u) : drift α u ≤ 1 := sub_le_self _ (div_nonneg (integral_nonneg fun _ => by simp) α.mass_nonneg)

theorem exists_shape (p : 0 < α.mass) (q : 0 < δ) (l : δ ≤ 1 / 2) : ∃ C > 0, Nonempty (Shape α δ C) := by
  have k : IsCompact (tsupport (α ∘ shift)) := α.hasCompactSupport.comp_homeomorph shift
  set Q := tsupport (α ∘ shift) - tsupport (α ∘ shift)
  have cQ : IsCompact Q := by simpa only [Q, sub_eq_add_neg] using k.add k.neg
  have c : Continuous (drift α) := continuous_const.sub (.div_const (continuousOn_univ.1 <| continuousOn_integral_of_compact_support k
    (Continuous.continuousOn (by fun_prop)) fun u x _ m => by simp [show α (shift x) = 0 from image_eq_zero_of_notMem_tsupport m]) _)
  let f (u) := max 0 (min 1 (2 - drift α u / δ))
  have near (u) (h : f u ≠ 0) : drift α u < 2 * δ := (div_lt_iff₀ q).1 (by simp only [f] at h; grind)
  have one (u) (h : drift α u ≤ δ) : f u = 1 := by have := (div_le_one q).2 h; simp only [f]; grind
  have mem (u) (h : f u ≠ 0) : u ∈ Q := by
    obtain ⟨x, z⟩ := exists_ne_zero_of_integral_ne_zero (μ := volume) (f := fun x => min (α (shift x)) (α (shift (x - u)))) fun z => by
      have := near u h; rw [drift, z, zero_div] at this; linarith
    exact ⟨x, subset_tsupport _ fun (e : α _ = 0) => z (by simp [e]), x - u, subset_tsupport _ fun (e : α _ = 0) => z (by simp [e]), by simp⟩
  have z : f 0 ≠ 0 := by simp [one 0 (by simp [drift, ← mass_eq, p.ne', q.le])]
  let φ : Ball.CompactlySupportedFunctions n := ⟨⟨f, by fun_prop⟩, .of_support_subset_isCompact cQ mem⟩
  have i : 0 < ∫ u, φ u := φ.1.2.integral_pos_of_hasCompactSupport_nonneg_nonzero φ.2 (fun _ => le_max_left ..) z
  obtain ⟨ε, most, e⟩ := ((((Divisor.tendsto_mass_lower α).eventually_const_lt (u := (1 - δ / 2) * α.mass) (by nlinarith)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨χ, m, pos⟩ := ((Divisor.thin_margin α e).and Maass.thin_mass_pos).exists
  have big {a : ℝ} (p : 0 < a) (b) : ∀ᶠ C in atTop, b ≤ C * a := (tendsto_id.atTop_mul_const p).eventually_ge_atTop b
  obtain ⟨C, c₀, c₁, c₂, c₃⟩ := ((eventually_gt_atTop 0).and <| (big p (volume.real (Q - Q))).and <| (big i α.mass).and (big pos α.mass)).exists
  exact ⟨C, c₀, ⟨φ, Q, α.lower ε, χ, cQ, mem 0 z, fun _ => ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩, mem, fun u h => (near u h).le, one, le_rfl, c₁, c₂,
    Divisor.le_def.2 (by simp), most.le, fun u x a b => by rw [add_comm, smul_eq_mul, Translates.comm (V n)]; exact m x u b a, c₃⟩⟩

theorem exists_shapes (α₀ : Profile (FarGroup n)) (q : 0 < δ) (l : δ ≤ 1 / 2) : ∃ C > 0, ∀ α, Similar α₀ α → 0 < α.mass → Nonempty (Shape α δ C) := by
  obtain ⟨C, c, h⟩ : ∃ C > 0, 0 < α₀.mass → Nonempty (Shape α₀ δ C) := by
    by_cases p : 0 < α₀.mass
    exacts [by simpa [p] using exists_shape p q l, ⟨1, one_pos, fun h => (p h).elim⟩]
  refine ⟨C, c, fun α ⟨g, e⟩ p => ?_⟩
  obtain ⟨k, map⟩ : ∃ k : NNReal, volume.map g = k • volume := ⟨_, Measure.isAddLeftInvariant_eq_smul ..⟩
  have emb : MeasurableEmbedding g := g.toHomeomorph.measurableEmbedding
  have int (f : V n → ℝ) : ∫ x, f (g x) = k * ∫ x, f x := by rw [← emb.integral_map, map, integral_smul_nnreal_measure]; rfl
  have mass : α.mass = k * α₀.mass := by simp only [mass_eq, e, int (α₀ <| shift ·)]
  have pk : (0 : ℝ) < k := pos_of_mul_pos_left (mass ▸ p) α₀.mass_nonneg
  obtain ⟨S⟩ := h (pos_of_mul_pos_right (mass ▸ p) pk.le)
  have move (u) : drift α u = drift α₀ (g u) := by
    simp only [drift, e, map_sub, mass, int fun x => min (α₀ (shift x)) (α₀ (shift (x - g u))), mul_div_mul_left _ _ pk.ne']
  let pull (ψ : Profile (FarGroup n)) : Profile (FarGroup n) := .ofFun (fun x => ψ (shift (g (shift.symm x)))) (by simp) (by fun_prop)
    (ψ.hasCompactSupport.comp_homeomorph (shift.symm.trans (g.toHomeomorph.trans shift)))
  have pulled (ψ) : (pull ψ).mass = k * ψ.mass := by simp only [mass_eq]; exact int (ψ <| shift ·)
  have supp : tsupport (α ∘ shift) ⊆ g ⁻¹' tsupport (α₀ ∘ shift) :=
    closure_minimal (fun x h => subset_tsupport _ (by simpa [e] using h)) ((isClosed_tsupport _).preimage g.continuous)
  have cQ : IsCompact (S.Q - S.Q) := by simpa only [sub_eq_add_neg] using S.compact.add S.compact.neg
  refine ⟨⟨⟨fun x => S.φ (g x), by fun_prop⟩, S.φ.2.comp_homeomorph g.toHomeomorph⟩, g ⁻¹' S.Q, pull S.γ, pull S.χ, g.toHomeomorph.isCompact_preimage.2 S.compact,
    by simpa using S.zero, fun _ => S.range _, fun _ => S.mem _, fun u => move u ▸ S.near _, fun u => move u ▸ S.one _,
    sub_subset_iff.2 fun x a y b => by simpa using S.poles (sub_mem_sub (supp a) (supp b)), ?_, ?_, Divisor.le_def.2 fun x => (Divisor.le_def.1 S.le _).trans (e (shift.symm x)).ge,
    by rw [mass, pulled]; linear_combination (k : ℝ) * S.most, fun u x a b => ?_, by rw [mass, pulled]; linear_combination (k : ℝ) * S.thick⟩
  · have v : volume (g ⁻¹' S.Q - g ⁻¹' S.Q) ≤ volume.map g (S.Q - S.Q) := by
      rw [emb.map_apply]; exact measure_mono (sub_subset_iff.2 fun x a y b => ⟨_, a, _, b, by simp⟩)
    rw [map] at v
    have w : volume.real _ ≤ (k • volume).real (S.Q - S.Q) := ENNReal.toReal_mono cQ.measure_ne_top v
    rw [measureReal_nnreal_smul_apply] at w
    rw [mass]; linear_combination w + (k : ℝ) * S.vol
  · change _ ≤ C * ∫ x, S.φ (g x)
    rw [int, mass]; linear_combination (k : ℝ) * S.bump
  exact (S.margin _ _ a b).trans ((e (shift.symm u + shift.symm x)).trans (by simp)).ge

theorem Shape.integral_le (S : Shape α δ C) : ∫ u, S.φ u ≤ C * α.mass := by
  have c : IsCompact (S.Q - S.Q) := by simpa only [sub_eq_add_neg] using S.compact.add S.compact.neg
  refine le_trans ((ENNReal.ofReal_le_iff_le_toReal c.measure_ne_top).1 (integral_le_measure (fun u _ => (S.range u).2) fun u h => ?_)) S.vol
  exact le_of_eq (by_contra fun k => h ⟨u, S.mem u k, 0, S.zero, by simp⟩)

theorem Shape.translateVolumeLe_of_separated (S : Shape α δ C) {B Z : Set (V n)} {M : ℝ} (p : 0 < α.mass) (q : 0 ≤ M)
    (h : ∀ w (s : Finset (V n)), (∀ a ∈ s, a ∈ B) → (∀ a ∈ s, w + a ∈ Z) → (s : Set (V n)).Pairwise (· - · ∉ S.Q - S.Q) → s.card * α.mass ≤ M) : TranslateVolumeLe B (C * M) Z := fun w => by
  have c : IsCompact (S.Q - S.Q) := by simpa only [sub_eq_add_neg] using S.compact.add S.compact.neg
  refine (volume_le_of_separated (Q := S.Q - S.Q) (r := M / α.mass) ⟨0, S.zero, 0, S.zero, by simp⟩ (by rintro _ ⟨a, i, b, j, rfl⟩; exact ⟨b, j, a, i, by simp⟩)
    fun s m k => (le_div_iff₀ p).2 (h w s (fun _ i => (m i).1) (fun _ i => (m i).2) k)).trans ?_
  rw [← ofReal_measureReal (μ := volume) c.measure_ne_top, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by grw [S.vol]; apply le_of_eq; field)

end FormsAsCovers.Blur.Curves
