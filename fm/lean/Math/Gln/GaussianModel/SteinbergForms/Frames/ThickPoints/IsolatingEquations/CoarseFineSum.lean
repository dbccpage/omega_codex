import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.IsolatingEquations.CoarseEquations
import Gln.GaussianModel.MaassForms.RichFields.Hall

namespace SteinbergForms.Variety.Var.Isolation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {T : Frame Ω G P} {ψ Ψ : Cell G} {N X Y Z A B A₁ A₂ : Ω.Sub Unit} {δ ε : ℝ} {U : Set Site}

theorem exists_const {k : SubField Ω} (r : k.Rich) (x : old k X) (c : U.Countable) (n : On U N) (z : On Uᶜ Z) (p : 0 < ε) :
    ∃ C, k C ∧ On Uᶜ C ∧ rk C = rk Z ∧ exc N (X ⊔ C ⊓ N) ≤ exc N (X ⊔ Z ⊓ N) + ε := by
  obtain ⟨V, s, cV, o⟩ := On.exists_countable z
  obtain ⟨Q, C, _, kC, e, d, H, J⟩ := exists_isHall (J := fun _ : Unit => X) r cV c k.top (by simp) (rk_nonneg Z) (rk_mono le_top)
    (half_pos p) fun _ => x
  obtain ⟨-, X', j, near⟩ := J ()
  have t : Disjoint (V ∪ Q) U := (Set.subset_compl_iff_disjoint_right.1 s).union_left d.symm
  have a := H.near (On.compl n t) j X
  have b := excess_le_hallRank (Q := ∅) (J := X) H.on_base (On.inl o) le_top (On.compl n (t.mono_left (by simp))) (by simp)
  have f (Z : Ω.Sub Unit) : exc N (X ⊔ Z ⊓ N) = exc N X - exc (N ⊓ Z.pow Unit) X := by rw [sup_comm, excess_sup_eq_sub₄]; simp [inf_comm]
  have : rk N ≤ 1 := by simpa using rk_mono (le_top (a := N))
  exact ⟨C, kC, On.compl H.on_sites t.symm, e, by rw [f, f]; rw [e] at a; nlinarith⟩

variable [IsRich Ω]

theorem exists_fills (a : v.field A) (s : Ψ.supp ⊆ S.nhd) (d : 0 < δ) (p : 0 < ε) :
    ∃ B, v.field B ∧ exc B A ≤ δ ∧ ∀ᶠ T in far v, exc (v.jets T Ψ A) (v.Γ T B ⊔ T.K v.pt Ψ) ≤ T.unit * ε := by
  obtain ⟨η, q, lt⟩ := exists_pos_mul_lt (half_pos p) Ψ.area
  obtain ⟨B, ⟨b, c, le⟩, near⟩ := v.exists_smallDeficitClass_dist_lt a (lt_min d q)
  obtain ⟨C, w, H⟩ := v.excess_jets_sections_le_deficit s
  rw [lt_min_iff] at near
  have least : Tendsto (·.width.least) (far v) atTop := tendsto_atTop.2 fun b =>
    (tendsto_width.eventually_ge_atTop fun _ => b).mono fun _ => Width.le_least.2
  have t : Tendsto (v.deficit · B) (far v) (𝓝 0) := squeeze_zero' (by filter_upwards [far_mem, far_off B] with T m o using v.deficit_nonneg m ⟨b, o⟩)
    (by filter_upwards [far_mem, far_off B] using le) (tendsto_const_nhds.div_atTop least)
  refine ⟨B, b, (excess_le_dist₂ ..).trans (dist_comm A B ▸ near.1.le), ?_⟩
  filter_upwards [far_mem, far_off A, far_off B, far_fits s, least.eventually_ge_atTop w,
    (t.const_mul C).eventually_le_const (u := ε / 2) (by simpa)] with T m oA oB f l small
  have x := H T m l ⟨b, oB⟩
  have y : Ψ.area * exc A B ≤ ε / 2 := by grw [excess_le_dist₂, near.2, lt]; all_goals simp
  grw [excess_triangle₄ _ (v.jets T Ψ B), v.excess_jets_eq_mul m f ⟨a, oA⟩ ⟨b, oB⟩]
  simp only [pow_unit] at x
  nlinarith [T.unit_pos]

theorem exists_isolates (a : v.field A) (y : v.field Y) (b : v.field B) (lt : ε < δ * exc ⊤ A)
    (h : ∀ᶠ T in far v, ∃ C, v.const C ∧ On T.sitesᶜ C ∧ exc (B ⊔ C) A ≤ ε ∧
      exc T.space (v.Γ T B ⊔ Y ⊓ T.space ⊔ C ⊓ T.space) ≤ (1 + δ) * exc ⊤ A * (T.unit * ψ.area)) :
    ∃ w, ∀ᶠ β in G.thin, v.Isolates δ w ψ β Y A := by
  obtain ⟨Q, q, k⟩ := v.rich.exists_isCompl (v.field_le_overfield_const a)
  obtain ⟨L, l, -⟩ := v.exists_frame Width.pos_one
  obtain ⟨w, U, c, H⟩ := h.and ((tendsto_width.eventually_ge_atTop L.width).and ((far_off A).and ((far_off Y).and ((far_off B).and (far_off Q)))))
  use w
  filter_upwards [S.thin_fits (v.subset l), (v.tendsto_acts_thin b).eventually_le_const (half_pos (sub_pos.2 lt))] with β f still
  refine isolates_of_witness c fun T m l d => ?_
  obtain ⟨⟨C, c, oC, near, cut⟩, l, oA, oY, oB, oQ⟩ := H T m l d
  replace f := f.of_width_le (v.subset m) l
  refine ⟨Q, v.Γ T B ⊔ C ⊓ T.space, Y, ⟨q, v.const.sup (v.const_Γ ..) (v.const.inf c (v.const_space m)), y⟩, ⟨oQ, oY⟩,
    sup_le (by simpa using v.Γ_le T B) inf_le_right, ?_, ?_, ?_, ?_, ?_⟩
  · have := rk_add_of_isCompl k; simp [exc] at this ⊢; linarith
  · rw [k.symm.sup_eq_top, excess_self₃]; linarith [exc_nonneg (B ⊔ C) A]
  · rw [excess_self₃]; linarith [exc_nonneg (B ⊔ C) A]
  · have x := S.excess_mark_eq_mul f v.pt ((On _).sup oB oC) oA
    have z : exc (v.Γ T B ⊔ C ⊓ T.space) (T.mark v.pt β (B ⊔ C)) ≤ dist (v.jets T β B) (T.mark v.pt β B) := by
      rw [T.mark_sup _ _ oB oC]
      exact (excess_mono₃ (sup_le_sup (v.Γ_le_jets m f ⟨b, oB⟩) (by simp [Frame.mark])) le_rfl).trans ((excess_sup_right_le ..).trans (excess_le_dist₂ ..))
    grw [show T.K v.pt β ⊔ A ⊓ T.space = T.mark v.pt β A by simp [Frame.mark], excess_triangle₄ _ (T.mark v.pt β (B ⊔ C)), x, z,
      v.dist_jets_mark m f ⟨b, oB⟩]
    nlinarith [mul_nonneg T.unit_pos.le β.area_nonneg]
  · rw [sup_right_comm]; exact (excess_mono₃ inf_le_right le_rfl).trans cut

theorem excess_jets_sup_le (e : v.IsEquation δ ψ Ψ Y A) (m : T ∈ v.frames) (f : S.Fits T Ψ) (a : v.dom T A) (y : On T.sitesᶜ Y) :
    exc T.space (Y ⊓ T.space ⊔ v.jets T Ψ A) ≤ T.unit * ((1 + δ) * exc ⊤ A * ψ.area) := by
  have x := v.excess_jets_eq_mul m f (A := ⊤) (Class.top _) a
  have z := v.excess_jets_eq_acts m f a y
  simp only [v.jets_top m f, pow_unit] at x z
  rw [excess_sup_eq_sub₄, sup_eq_left.2 inf_le_right, x, z]
  linarith [mul_le_mul_of_nonneg_left e.cuts T.unit_pos.le]

theorem isolates_sum (e : v.IsEquation δ ψ Ψ Y A₂) (h : ∃ Z, v.field Z ∧ rk Z ≤ δ * exc ⊤ A₁ ∧ Kills v Ψ ⊤ (A₁ ⊔ Z)) (s : Ψ.supp ⊆ S.nhd)
    (n : ψ ≠ 0) (d : 0 < δ) (p : 0 < exc ⊤ A₁) (a₁ : v.field A₁) (a₂ : v.field A₂) (y : v.field Y) (c : U.Countable) (o₁ : On Uᶜ A₁) (o₂ : On U A₂)
    (oY : On U Y) : ∃ w, ∀ᶠ β in G.thin, v.Isolates (4 * δ) w ψ β (A₁ ⊔ Y) (A₁ ⊔ A₂) := by
  obtain ⟨Z, z, oZ, r, k⟩ : ∃ Z, v.field Z ∧ On Uᶜ Z ∧ rk Z ≤ δ * exc ⊤ A₁ ∧ Kills v Ψ ⊤ (A₁ ⊔ Z) := by
    obtain ⟨Z, z, r, k⟩ := h
    obtain ⟨g, f, o⟩ := exists_perm_off c o₁ Z
    exact ⟨_, v.field.perm_mem g z, o, by simpa, by simpa [f] using k.perm g⟩
  have quot {X Z : Ω.Sub Unit} (x : On Uᶜ X) (z : On Uᶜ Z) : exc X (Z ⊔ A₂) = exc X Z * exc ⊤ A₂ :=
    excess_sup_of_indep₂ (On.indep_compl o₂ x).symm (On.indep_compl o₂ z).symm
  have eq := quot (Class.top _) o₁
  have pos : 0 < δ * exc ⊤ (A₁ ⊔ A₂) := eq ▸ mul_pos d (mul_pos p e.pos)
  have small {X : Ω.Sub Unit} (x : On Uᶜ X) (l : rk X = rk Z) : exc X (A₁ ⊔ A₂) ≤ δ * exc ⊤ (A₁ ⊔ A₂) := by
    rw [quot x o₁, eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ((excess_le_rk₂ ..).trans (l ▸ r)) e.pos.le
  obtain ⟨B, b, near, fills⟩ := exists_fills a₂ s pos (mul_pos pos (Cell.area_pos.2 n))
  refine exists_isolates (B := A₁ ⊔ Z ⊔ B) (ε := 3 * (δ * exc ⊤ (A₁ ⊔ A₂))) (by in_class) (by in_class) (by in_class) (by linarith) ?_
  filter_upwards [k, fills, far_mem, far_fits s, far_off A₁, far_off A₂, far_off Y, far_off Z] with T k fills m f t₁ t₂ tY tZ
  have off {X : Ω.Sub Unit} (t : On T.sitesᶜ X) (x : On Uᶜ X) : On (T.sites ∪ U)ᶜ X := Set.compl_union .. ▸ On.inter t x
  set X := v.Γ T (A₁ ⊔ Z ⊔ B) ⊔ (A₁ ⊔ Y) ⊓ T.space with hX
  obtain ⟨C, kC, oC, rC, le⟩ := exists_const (X := X) v.rich
    (v.field_le_overfield_const (v.field.sup (v.const_le (v.const_Γ ..)) (v.field.inf (v.field.sup a₁ y) (v.const_le (v.const_space m)))))
    (T.countable.union c) (On.inl T.on_space) (off tZ oZ) (mul_pos two_pos (mul_pos T.unit_pos (mul_pos pos (Cell.area_pos.2 n))))
  refine ⟨C, kC, On.mono oC (by simp), ?_, ?_⟩
  · grw [excess_sup_le₂, excess_sup_le₂, excess_sup_le₂, small oZ rfl, small (On.mono oC (by simp)) rC, excess_mono₃ (le_refl B) le_sup_right, near,
      excess_eq_zero₂.2 le_sup_left]
    linarith
  set E := Y ⊓ T.space ⊔ v.jets T Ψ A₂ with hE
  have first : exc T.space (E ⊔ A₁ ⊓ T.space) = exc T.space E * exc ⊤ A₁ := by
    rw [← sup_inf_assoc_of_le _ (sup_le inf_le_right (by simpa using v.jets_le T Ψ A₂)), excess_inf_of_le₅ le_rfl]
    exact excess_sup_of_indep₂ (T.off_indep_space t₁).symm
      (On.indep_compl ((On _).sup ((On _).inf (On.inr oY) (On.inl T.on_space)) (v.on_jets m f ⟨a₂, t₂⟩ o₂)) (off t₁ o₁))
  have second : exc (E ⊔ A₁ ⊓ T.space) (X ⊔ Z ⊓ T.space) ≤ exc (v.jets T Ψ A₂) (v.Γ T B ⊔ T.K v.pt Ψ) := by
    have x {N} (l : N ≤ A₁ ⊔ Y) : N ⊓ T.space ≤ X ⊔ Z ⊓ T.space := le_sup_of_le_left (le_sup_of_le_right (inf_le_inf_right _ l))
    have g {N} (l : N ≤ A₁ ⊔ Z ⊔ B) : v.Γ T N ≤ X ⊔ Z ⊓ T.space := le_sup_of_le_left (le_sup_of_le_left (v.Γ_mono T l))
    rw [top_inf_eq, Indep.sup_inf (T.off_indep_space t₁) (T.off_indep_space tZ)] at k
    grw [hE, excess_sup_le₂, excess_sup_le₂, excess_eq_zero₂.2 (x le_sup_left), excess_eq_zero₂.2 (x le_sup_right), zero_add, add_zero]
    exact excess_mono₃ le_rfl (sup_le (g le_sup_right) (k.trans (sup_le (g le_sup_left) (sup_le (x le_sup_left) le_sup_right))))
  have third := mul_le_mul_of_nonneg_right (excess_jets_sup_le e m f ⟨a₂, t₂⟩ tY) p.le
  rw [eq] at fills le ⊢
  linarith [excess_triangle₄ T.space (E ⊔ A₁ ⊓ T.space) (X ⊔ Z ⊓ T.space)]

theorem acts_sum (e : S.IsCell ψ) (a₁ : v.field A₁) (a₂ : v.field A₂) (o₁ : On Uᶜ A₁) (o₂ : On U A₂) (oY : On U Y) :
    v.acts ψ (A₁ ⊔ Y) (A₁ ⊔ A₂) ≤ v.acts ψ A₁ A₁ * exc ⊤ A₂ + v.acts ψ Y A₂ * exc ⊤ A₁ := by
  have x := v.acts_mul e a₁ v.const.top a₂ o₁ o₁ (by simp) (by simpa)
  have y := v.acts_mul e a₂ v.const.top a₁ oY o₂ (by simp) o₁
  simp only [pow_unit, inf_top_eq, sup_comm A₂] at x y
  exact x ▸ y ▸ v.acts_sup_le e (v.field.sup a₁ a₂) ..

end SteinbergForms.Variety.Var.Isolation
