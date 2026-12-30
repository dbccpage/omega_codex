import Gln.GaussianModel.SteinbergRankThree.Surface.Sections
import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Lagrange
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Finset
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {T T' : Frame Ω G P} {ψ : Profile G} {ι : Type} [Finite ι] {A : Ω.Sub ι} {ε : ℝ}

theorem bundle_wide (m : T ∈ v.frames) (w : S.Wide T ψ) : v.BoundedDeficitClass (T.K v.pt ψ) := by
  obtain ⟨n, g, φ, f, e⟩ := S.exists_fitting_pieces w
  rw [e _ (T.K_sup v.pt)]
  exact inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun i _ =>
    v.boundedDeficitClass_kernel (T := T.translate (g i)) (v.translate_mem m _) ((f i).translate _)

theorem Γ_wide_le (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T'.sites T.sites) (l : T.width ≤ T'.width) (w : S.Wide T ψ) :
    v.Γ T' (T.K v.pt ψ) ≤ T'.D T ψ := by
  obtain ⟨n, g, φ, f, e⟩ := S.exists_fitting_pieces w
  rw [e _ (T.K_sup v.pt), e _ (Frame.D_sup d)]
  refine Finset.le_inf fun i k => ?_
  rw [← Frame.D_translate_right, ← v.Γ_K m' (v.translate_mem m _) d ((f i).of_width_le (v.subset m') l) ((f i).translate _)]
  exact v.Γ_mono _ (inf_le k)

theorem excess_sub_mul_area_le_excess_sections (a : v.BoundedDeficitClass A) (p : 0 < ε) : ∀ᶠ T in v.fresh, ∀ᶠ β in Maass.thin G, ∀ B, On T.sitesᶜ B →
    (exc A B - ε) * (T.unit * β.area) ≤ exc (v.Γ T A) (T.mark v.pt β B) := by
  obtain ⟨a, D, k⟩ := a
  obtain ⟨E, s, o⟩ := ((thin_support S.nhd_mem).and thin_ne_zero).exists
  have o := area_pos.2 o
  obtain ⟨C, c, w, g⟩ := v.exists_le_excess_grid s
  filter_upwards [v.fresh_mem, v.fresh_wide w, v.fresh_dom a, v.fresh_wide (C * D / (ε / 3 * E.area))] with T m w a l
  have u := T.unit_pos
  obtain ⟨f, g⟩ := g T m w
  have s := v.isSection_Γ m a
  have h := v.excess_jets_le_excess_mark (U := ⊥) (A := (⊥ : Ω.Sub ι)) (ε := T.unit * ε / 3 * E.area) m f
    (mem_nhdsSet_iff_forall.2 fun g (e : g = 1) => e ▸ S.nhd_mem) Level.bot_fixes (Class.bot _) (Class.bot _) (by positivity)
  rw [Level.thin_bot] at h
  filter_upwards [h, thin_ne_zero, S.thin_fits f.mem, s.thin (ε := T.unit * ε / 3) (by positivity)] with β h z e t B b
  have h := h v (.refl _) rfl _ s.const s.le
  rw [v.jets_bot m f, T.mark_bot] at h
  have l : C * v.deficit T A ≤ ε / 3 * E.area := by grw [k T m a.2]; rwa [← mul_div_assoc, div_le_comm₀ T.width_pos (by positivity)]
  have q : T.unit * (rk A - 2 * ε / 3) ≤ exc (v.Γ T A) ((T.K v.pt β).pow ι) / β.area :=
    le_of_mul_le_mul_left (by unfold Surface.Var.deficit at l; linarith [g s a, mul_le_mul_of_nonneg_left l u.le]) o
  rw [le_div_iff₀ (area_pos.2 z), exc] at q
  have i (X : Ω.Sub ι) := excess_sup_le₂ (v.Γ T A) ((T.K v.pt β).pow ι) (T.mark v.pt β X)
  have n (X : Ω.Sub ι) := excess_eq_zero₂.2 (T.K_le_mark v.pt β (A := X))
  simp only [n] at i
  linarith [i A, i B, S.excess_mark₂ e v.pt a.2 b, S.rk_mark e v.pt a.2, excess_swap₂ (v.Γ T A ⊔ (T.K v.pt β).pow ι) (T.mark v.pt β A),
    excess_triangle₄ (T.mark v.pt β A) (v.Γ T A ⊔ (T.K v.pt β).pow ι) (T.mark v.pt β B)]

end SteinbergRankThree.Gauss.Count.Lagrange
