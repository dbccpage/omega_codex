import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.CellDependence
import Gln.GaussianModel.SteinbergRankThree.Surface.Sections

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets Finset
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {T T' : Frame Ω G P} {α E : Profile G} {M N Q X : Ω.Sub Unit} {R : Set Site}

theorem Rotations.excess_indep_sup (q : On R Q) (n : On Rᶜ N) (m : On Rᶜ M) : exc N (Q ⊔ M) = exc N M * (1 - rk Q) := by
  rw [exc, exc, sup_left_comm, Indep.rk_sup ⟨R, q, m⟩, Indep.rk_sup ⟨R, q, Class.sup _ n m⟩]; ring

variable [Complete Ω] {S : Surface Ω G P}

namespace Surface

theorem excess_D_sup_le (f : S.Fits T α) (f' : S.Fits T' α) (d : Disjoint T.sites T'.sites) (e : S.Fits T E) (o : On T'.sitesᶜ M) (g : G) (x) :
    exc T.space (T.D T' α ⊔ (M ⊔ T.K x (g • E))) ≤ exc T.space (M ⊔ T.K x (g • E)) * (1 - rk (T'.K x α)) := by
  refine le_of_small (f := fun _ => exc T.space (T.D T' α ⊔ (M ⊔ T.K x (g • E))))
    (g := fun ε => exc T.space (M ⊔ T.K x (g • E)) * (1 - rk (T'.K x α) + T'.unit * ε)) fun ε p => ?_
  obtain ⟨φ, i, -, -, a⟩ := α.exists_outside univ_mem p
  refine thin_layer_induction (A := 0) zero_le
    (p := fun E => exc T.space (T.D T' α ⊔ (M ⊔ T.K x E)) ≤ exc T.space (M ⊔ T.K x E) * (1 - rk (T'.K x α) + T'.unit * ε))
    (by rw [T.K_zero, excess_eq_zero₂.2 le_sup_right, excess_eq_zero₂.2 (le_sup_of_le_right le_sup_right), zero_mul]) ?_
  filter_upwards [i.margin_right] with γ h B u _ l ih
  have s := S.le_D_sup_of_cover f f' d (A := B) (C := B + γ.about u) {g}
    (fun y m => ⟨g, by simp, g⁻¹ * y, e.small ((E.tsupport_translate_eq g).le (Divisor.tsupport_subset l m)), by simp⟩)
    (by simpa using (mul_le_mul_of_nonneg_left (by simpa using Divisor.peak_mono l) S.bound_pos.le).trans e.wide) x
    (margin_mono (margin_about h u) le_rfl (tsub_le_iff_left.2 le_rfl) le_rfl)
  rw [← T'.K_smul] at s
  have k := T.K_anti x (le_self_add (a := B) (b := γ.about u))
  generalize B + γ.about u = C at *
  have step (X) : exc T.space (X ⊔ T.K x C) = exc T.space (X ⊔ T.K x B) + exc (T.K x B) (X ⊔ T.K x C) := by
    have := excess_sup_right_eq_sub₃ T.space (T.K x B) (X ⊔ T.K x C)
    rw [sup_left_comm, sup_eq_left.2 k, sup_eq_left.2 (T.K_le ..)] at this; linarith
  have r : rk (T'.K x α) - T'.unit * ε ≤ rk (T'.K (u • x) φ) := by
    have := rk_le_rk_add_excess (T'.K (u • x) α) (T'.K (u • x) φ)
    rw [S.rk_K f', ← S.rk_K f' x] at this
    nlinarith [T'.exc_le (u • x) i.le, T'.unit_pos]
  have t (B) := On.compl (T.on_K x B) d.symm
  have q := excess_inf_pow₃ (Frame.off_indep_K (u • x) φ (t B)) (Frame.off_indep_K (u • x) φ (Class.sup _ o (t C)))
  rw [excess_inf_of_le₈ inf_le_right, Lin.Sub.pow_unit] at q
  have w : exc (T.K x B) (T.D T' α ⊔ M ⊔ T.K x C) ≤ exc (T.K x B) (T.K x B ⊓ T'.K (u • x) φ ⊔ (M ⊔ T.K x C)) :=
    excess_mono₃ le_rfl (by grw [s, inf_le_left]; order)
  rw [excess_sup_right_eq_sub₃ _ (_ ⊓ _), sup_inf_self, q] at w
  rw [← sup_assoc] at ih ⊢
  rw [step, step]; nlinarith [exc_nonneg (T.K x B) (M ⊔ T.K x C)]

theorem excess_D_about_sup_le (f : S.Fits T α) (f' : S.Fits T' α) (d : Disjoint T.sites T'.sites) (e : S.Fits T E) (o : On T'.sitesᶜ M) (g : G) (x) :
    exc T.space (T.D T' (α.about g) ⊔ (M ⊔ T.K x E)) ≤ exc T.space (M ⊔ T.K x E) * (1 - rk (T'.K x α)) := by
  simpa [Frame.D_translate_left] using excess_D_sup_le (f.translate g⁻¹) f' d (e.translate g⁻¹) o g x

theorem sum_excess_sup_kernel_le {I : Type*} {s : Finset I} {F : I → Profile G} (d : (s : Set I).PairwiseDisjoint F) (f : S.Fits T (∑ i ∈ s, F i)) (M x) :
    ∑ i ∈ s, exc T.space (M ⊔ T.K x (F i)) ≤ exc T.space (M ⊔ T.K x (∑ i ∈ s, F i)) := by
  have h (s : Finset I) : exc (M ⊓ T.space) (T.K x (s.sup F)) ≤ ∑ i ∈ s, exc (M ⊓ T.space) (T.K x (F i)) := by
    induction s using Finset.cons_induction with
    | empty => exact (excess_eq_zero₂.2 (inf_le_right.trans (T.K_zero x).ge)).le
    | cons i s _ h => grw [sup_cons, sum_cons, T.K_sup, ← h, ← excess_inf_inf, inf_idem]
  have k {E} (e : S.Fits T E) : exc T.space (M ⊔ T.K x E) = T.unit * E.area - exc (M ⊓ T.space) (T.K x E) := by
    rw [← excess_inf_of_le₈ le_rfl, sup_comm, sup_inf_assoc_of_le _ (T.K_le ..), sup_comm, excess_sup_right_eq_sub₃, sup_eq_left.2 inf_le_right, S.exc_K e]
  rw [k f, sum_congr rfl fun i m => k (f.mono (single_le_sum (fun _ _ => zero_le) m)), sum_sub_distrib, ← mul_sum, Divisor.area_sum d,
    ← Divisor.finsetSup_eq_sum d]
  exact sub_le_sub_left (h s) _

namespace Var
variable [IsRich Ω] (v : S.Var)

theorem rk_finsetSup_K_le {ι : Type} [Fintype ι] (T : ι → Frame Ω G P) (ψ : ι → Profile G) (C : ι → Ω.Sub Unit) (u : ι → G)
    (h : ∀ i, T i ∈ v.frames ∧ S.Fits (T i) (ψ i) ∧ v.const (C i) ∧ On (T i).sitesᶜ (C i)) (c : v.const X) (x) :
    rk (univ.sup (fun i => C i ⊓ (T i).K (u i • x) (ψ i)) ⊔ X) ≤ rk (univ.sup (fun i => C i ⊓ (T i).K (u i • v.pt) (ψ i)) ⊔ X) := by
  have e (y) : exc (univ.sup fun i => C i ⊓ (T i).K (u i • y) (ψ i)) X = ∑ i, rk (C i) * rk ((T i).K x (ψ i)) -
      rk (Frame.block T (fun i => (ψ i).about (u i)) y ⊓ (Lin.Sub.pi C ⊓ X.comap (.sumFst ι))) := by
    rw [← map_sumFst_pi, ← excess_comap_eq, excess_eq_rank_sub_rank_inf₂, rk_pi]
    congr 2
    · ext i; rw [(Frame.off_indep_K _ _ (h i).2.2.2).rk_inf, S.rk_K (h i).2.1, S.rk_K (h i).2.1]
    · ext; simp only [Frame.block, Lin.Sub.mem_inf, Lin.Sub.mem_pi, forall_and, Frame.K_smul]; tauto
  have := v.rk_block_inf_le (ψ := fun i => (ψ i).about (u i)) (fun i => (h i).1) (fun i => ⟨(h i).2.1.mem, by simpa using (h i).2.1.wide⟩)
    (X := Lin.Sub.pi C ⊓ X.comap (.sumFst ι)) (Class.inf _ (Class.pi _ fun i => (h i).2.2.1) (Class.comap _ c)) x
  simp only [exc] at e; linarith [e x, e v.pt]

variable (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (f : S.Fits T α) (f' : S.Fits T' α)
include m m' d f f'

omit [IsRich Ω] in
theorem const_D_about (g : G) : v.const (T.D T' (α.about g)) := by
  simpa [Frame.D_translate_left] using v.const_D (v.translate_mem m g⁻¹) m' d (f.translate _) f'

theorem D_about_le_jets (e : S.Fits T E) (g : G) : T.D T' (α.about g) ≤ v.jets T E (T'.K (g • v.pt) α) := by
  rw [T'.K_smul]
  refine IsSection.le_jets ⟨v.const_D_about m m' d f f' g, by simp, fun {ε} p => ?_⟩ m e (v.dom_K m' d _)
  generalize α.about g = ψ
  obtain ⟨δ, q, h⟩ := (T'.eventually_K_lower ψ (div_pos p T.unit_pos)).exists_gt
  filter_upwards [thin_inGraphs ψ q, S.thin_fits f.mem] with γ i e
  have l : T.D T' ψ ≤ T.mark v.pt γ (T'.K v.pt (ψ.lower δ)) := (T.D_le_box T' v.pt i).trans <| by
    simpa [Frame.box, Frame.mark, -sup_le_iff] using sup_le_sup inf_le_left (inf_comm ..).le
  grw [l, S.excess_mark₂ e _ (v.dom_K m' d _).2 (v.dom_K m' d _).2]
  nlinarith [γ.area_nonneg, (lt_div_iff₀ T.unit_pos).1 ((excess_le_dist₂ ..).trans_lt (h v.pt))]

end Var
end Surface
end SteinbergRankThree
