import Gln.GaussianModel.SteinbergForms.Variety.Jets.ConstantJets
noncomputable section
namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Variety Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Cell G} {A B X Y Z : Ω.Sub ι} {ε : ℝ}

theorem dom_const (c : v.const X) (o : On T.sitesᶜ X) : v.dom T X := ⟨v.const_le c, o⟩

theorem dom_K (m : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (ψ) : v.dom T (T'.K v.pt ψ) := ⟨v.field_K m ψ, On.compl (T'.on_K ..) d⟩

theorem closed_dom (T) : (v.dom T).Closed := v.field.closed.inf (On.closed _)

theorem isSection_bot (T) (A : Ω.Sub ι) : v.IsSection T ⊥ A :=
  ⟨Class.bot _, bot_le, fun p => .of_forall fun α => by rw [excess_eq_zero₂.2 bot_le]; exact mul_nonneg p.le α.area_nonneg⟩

theorem isSection_const (m : T ∈ v.frames) (c : v.const X) : v.IsSection T (X ⊓ T.space.pow ι) X :=
  ⟨Class.inf _ c (Class.pow _ (v.const_space m)), inf_le_right,
    fun p => .of_forall fun α => (excess_eq_zero₂.2 le_sup_right).trans_le (mul_nonneg p.le α.area_nonneg)⟩

theorem isSection_D (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (f : S.Fits T ψ) (f' : S.Fits T' ψ) :
    v.IsSection T (T.D T' ψ) (T'.K v.pt ψ) := by
  refine ⟨v.const_D m m' d f f', by simp, fun {ε} p => ?_⟩
  obtain ⟨δ, q, h⟩ := (T'.eventually_K_lower ψ (div_pos p T.unit_pos)).exists_gt
  filter_upwards [thin_inGraphs ψ q, S.thin_fits f.mem] with α i e
  have l : T.D T' ψ ≤ T.mark v.pt α (T'.K v.pt (ψ.lower δ)) := (T.D_le_box T' v.pt i).trans <| by
    simpa [Frame.box, Frame.mark, -sup_le_iff] using sup_le_sup inf_le_left (inf_comm ..).le
  grw [l, S.excess_mark_eq_mul e _ (v.dom_K m' d _).2 (v.dom_K m' d _).2]
  have := (lt_div_iff₀ T.unit_pos).1 ((excess_le_dist₂ ..).trans_lt (h v.pt))
  nlinarith [α.area_nonneg]

namespace IsSection
variable {v}

theorem mono (h : v.IsSection T Y A) (l : A ≤ B) : v.IsSection T Y B :=
  ⟨h.const, h.le, fun p => (h.thin p).mono fun α k => by grw [← l, k]⟩

theorem sup (h : v.IsSection T X A) (k : v.IsSection T Y B) : v.IsSection T (X ⊔ Y) (A ⊔ B) := by
  refine ⟨Class.sup _ h.const k.const, sup_le h.le k.le, fun p => ?_⟩
  filter_upwards [(h.mono (le_sup_left (b := B))).thin (half_pos p), (k.mono (le_sup_right (a := A))).thin (half_pos p)] with α a b
  grw [excess_sup_le₂]; linarith

theorem inf (h : v.IsSection T X A) (k : v.IsSection T Y B) (a : On T.sitesᶜ A) (b : On T.sitesᶜ B) : v.IsSection T (X ⊓ Y) (A ⊓ B) := by
  refine ⟨Class.inf _ h.const k.const, inf_le_left.trans h.le, fun p => ?_⟩
  filter_upwards [h.thin (half_pos p), k.thin (half_pos p)] with α _ _
  grw [Frame.mark_inf _ _ a b, excess_inf_inf]; linarith

theorem map (h : v.IsSection T Y A) (f : Mat ι κ) : v.IsSection T (Y.map f) (A.map f) :=
  ⟨Class.map _ h.const, map_le_iff.2 (h.le.trans (pow_le_comap ..)), fun p => (h.thin p).mono fun α k => by
    grw [← T.map_mark_le, excess_map_le₃, k]⟩

theorem comap (h : v.IsSection T Y A) (m : T ∈ v.frames) (a : On T.sitesᶜ A) (f : Mat κ ι) :
    v.IsSection T (Y.comap f ⊓ T.space.pow κ) (A.comap f) :=
  ⟨Class.inf _ (Class.comap _ h.const) (Class.pow _ (v.const_space m)), inf_le_right, fun p => (h.thin p).mono fun α k => by
    grw [Frame.mark_comap _ _ a, excess_inf_right_le, excess_comap_le₄, k]⟩

theorem pow {Y A : Ω.Sub Unit} (h : v.IsSection T Y A) : v.IsSection T (Y.pow ι) (A.pow ι) := by
  refine ⟨Class.pow _ h.const, Lin.Sub.pow_mono (by simpa using h.le), fun {ε} p => ?_⟩
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p (Nat.card ι)
  filter_upwards [h.thin q] with α k
  simp only [Frame.mark, Lin.Sub.pow_unit] at k
  grw [Frame.mark, ← Lin.Sub.pow_inf, ← Lin.Sub.pow_sup, excess_pow, k]
  nlinarith [α.area_nonneg]

protected theorem perm (h : v.IsSection T Y A) (g) : v.IsSection (T.move g) (perm g Y) (perm g A) :=
  ⟨v.const.perm_mem g h.const, by simpa using (perm g).mono h.le, fun p => by simpa [← Frame.perm_mark] using h.thin p⟩

theorem eventually_thin_excess_le (h : v.IsSection T Y A) (m : T ∈ v.frames) (a : On T.sitesᶜ A) (p : 0 < ε) :
    ∀ᶠ α in G.thin, exc Y ((T.K v.pt α).pow ι) ≤ α.area * (T.unit * rk A + ε) := by
  filter_upwards [h.thin p, S.thin_fits (v.subset m)] with α k e
  grw [excess_triangle₄ _ (T.mark v.pt α A), S.excess_mark_kernel e _ a]; linarith

end IsSection

variable [IsRich Ω]

theorem excess_kernel_pow_le (m : T ∈ v.frames) (e : S.Fits T E) (c : v.const Y) (y : P) : exc Y ((T.K y E).pow ι) ≤ exc Y ((T.K v.pt E).pow ι) := by
  have h := v.rk_block_inf_le (T := fun _ : ι => T) (ψ := fun _ => E) (fun _ => m) (fun _ => e.toWide)
    (Class.reindex _ (e := (Equiv.prodPUnit ι).symm) c) y
  have k (y) : Frame.block (fun _ : ι => T) (fun _ => E) y = ((T.K y E).pow ι).reindex (Equiv.prodPUnit ι).symm := by
    ext; simp [Frame.block, Unique.forall_iff]
  simp only [k, ← reindex_inf, rk_reindex, inf_comm _ Y] at h
  simp only [excess_eq_rank_sub_rank_inf₂]; linarith

variable {v} in
theorem IsSection.rk_le (h : v.IsSection T Y A) (m : T ∈ v.frames) (a : On T.sitesᶜ A) : rk Y ≤ rk T.space * rk A := by
  rw [T.rk_space]
  refine le_of_small (f := fun _ => rk Y) (g := fun ε => Nat.card ι * ε + (G.vol T.width + ε) * (T.unit * rk A + ε)) fun ε p => ?_
  obtain ⟨n, x, α, k, s, r⟩ := S.exists_generic_list (v.subset m) univ_mem ((h.eventually_thin_excess_le m a p).and (S.thin_fits (v.subset m))) p
  have := T.unit_pos
  have := rk_nonneg A
  grw [rk_le_rk_add_excess Y ((T.space ⊓ Finset.univ.inf fun j => T.K (x j) (α j)).pow ι), rk_pow, r, ← s, Finset.sum_mul, inf_comm,
    Lin.Sub.pow_inf, excess_inf_of_le₅ h.le, pow_finsetInf, excess_finsetInf_le_sum₈]
  gcongr with j
  exact (v.excess_kernel_pow_le m (k j).2.2 h.const _).trans (k j).2.1

theorem exists_excess_le_grid (s : E.supp ⊆ S.nhd) : ∃ C > 0, ∃ w, ∀ T ∈ v.frames, w ≤ T.width.least → S.Fits T E ∧
    ∀ {ι : Type} [Finite ι] {Y : Ω.Sub ι}, v.const Y → Y ≤ T.space.pow ι →
      Nat.card ι * (T.unit * E.area) - exc Y ((T.K v.pt E).pow ι) ≤ C / G.vol T.width * exc (T.space.pow ι) Y := by
  obtain ⟨δ, p, w, h⟩ := S.exists_grid s
  refine ⟨δ⁻¹, by positivity, max w ‖S.bound • E.peak‖, fun T m l => ?_⟩
  have e : S.Fits T E := ⟨v.subset m, s, Width.le_of_norm_le (le_of_max_le_right l)⟩
  refine ⟨e, fun {ι} _ Y c y => ?_⟩
  obtain ⟨n, a, b⟩ := h T e.mem (le_of_max_le_left l)
  have t : Nat.card ι * (T.unit * (n * E.area)) ≤ exc (T.space.pow ι) Y + n * exc Y ((T.K v.pt E).pow ι) := by
    refine le_of_small (f := fun ε => Nat.card ι * (T.unit * (n * E.area) - ε)) (g := fun _ => exc (T.space.pow ι) Y + n * exc Y ((T.K v.pt E).pow ι)) fun ε p => ?_
    obtain ⟨x, b⟩ := b ε p
    have t := excess_triangle₄ (T.space.pow ι) Y ((Finset.univ.inf fun j => T.K (x j) E).pow ι)
    grw [excess_pow, ← sub_le_iff_le_add.2 b, pow_finsetInf, excess_finsetInf_le_sum₈, Finset.sum_le_sum fun j _ => v.excess_kernel_pow_le m e c (x j)] at t
    simpa using t
  have u := excess_mono₃ y (le_refl ((T.K v.pt E).pow ι))
  rw [excess_pow, S.exc_K e] at u
  have := G.vol_pos T.width_pos
  rw [div_eq_mul_inv, ← mul_inv, le_inv_mul_iff₀ (by positivity)]
  nlinarith

theorem exists_le_excess_grid (s : E.supp ⊆ S.nhd) : ∃ C > 0, ∃ w, ∀ T ∈ v.frames, w ≤ T.width.least → S.Fits T E ∧
    ∀ {ι : Type} [Finite ι] {Y A : Ω.Sub ι}, v.IsSection T Y A → v.dom T A →
      T.unit * (E.area * rk A - C * (rk A - rk Y / rk T.space)) ≤ exc Y ((T.K v.pt E).pow ι) := by
  obtain ⟨C, p, w, h⟩ := v.exists_excess_le_grid s
  refine ⟨C, p, w, fun T m l => ?_⟩
  obtain ⟨e, h⟩ := h T m l
  refine ⟨e, fun {ι} _ Y A y a => ?_⟩
  obtain ⟨X, c, o, i⟩ := v.rich.exists_isCompl_off (v.field_le_overfield_const a.1) T.countable a.2
  have x := v.isSection_const m c
  have z := (y.inf x a.2 o).rk_le m (Class.inf _ a.2 o)
  have r := rk_sup_add_inf A X
  have r' := rk_sup_add_inf Y (X ⊓ T.space.pow ι)
  simp only [i.inf_eq_bot, i.sup_eq_top, rk_bot, rk_top, mul_zero, add_zero] at z r
  rw [rk_inf_pow (Frame.off_indep_space o)] at r'
  have k : exc (T.space.pow ι) (Y ⊔ X ⊓ T.space.pow ι) ≤ rk A * rk T.space - rk Y := by rw [excess_of_ge₂ (y.sup x).le, rk_pow, r]; linarith
  have j := h (y.sup x).const (y.sup x).le
  have u : exc (X ⊓ T.space.pow ι) _ ≤ _ := (excess_mono₃ le_sup_right le_rfl).trans (S.excess_mark_kernel e v.pt o).le
  have := T.unit_pos
  have := G.vol_pos T.width_pos
  grw [k, excess_sup_le₂, u, r] at j
  have : C / G.vol T.width * (rk A * rk T.space - rk Y) = T.unit * C * (rk A - rk Y / rk T.space) := by rw [T.rk_space]; field_simp
  linarith

end SteinbergForms.Variety.Var
