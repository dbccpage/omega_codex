import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.UltraproductRanks
import Gln.GaussianModel.SteinbergForms.Minors.Modules.ForestSections
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Hypotheses
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.StarFrame

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Finset SteinbergForms.Frame SteinbergForms.Lam.Diag
open SteinbergRankThree (AdicField)

theorem push_inside {G H : DimGroup} (f : OpenHom H G) {ψ χ : Cell H} (h : ψ.Inside χ) : (f.push ψ).Inside (f.push χ) :=
  h.imp fun _ => .imp_right fun l => Cell.le_def.2 fun _ _ m => by obtain ⟨_, k, rfl⟩ := f.mem_push.1 m; simpa using l k

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P V ι : Type} [MulAction G P]
  [Fintype V] [Fintype ι]

variable (K) in
theorem eventually_roomy [HasLabels K] : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, Roomy ⟨Lam.frames K, b, V⟩ := by
  obtain ⟨X, e, -, -, s, l⟩ := Lam.exists_variety K (Q := fun S => Lam.Sparse Lam.graphSpread S.nhd ∧ Lam.rate * Lam.unitThicknessEdgeWidthCost < S.bound)
    ((Lam.eventually_sparse _).mono fun _ s => (eventually_gt_atTop _).mono fun _ => .intro s)
  exact (eventually_smallSets_subset.2 (interior_mem_nhds.2 X.nhd_mem)).mono fun _ a => (eventually_gt_atTop _).mono fun _ b => ⟨X, e, s, l, a, b⟩

theorem Roomy.upper {S : Variety K 𝔾 Lam.Point} (r : Roomy S.toFrames) (e : S.frames = Lam.frames K) (f : OpenHom G 𝔾) {T Z ψ} (a : S.Fits T (f.push ψ))
    (b : S.Fits Z (f.push ψ)) (d : Disjoint T.sites Z.sites) {ε} (p : 0 < ε) : ∃ χ, ψ.Inside χ ∧ exc (T.D Z (f.push ψ)) (T.D Z (f.push χ)) ≤ ε := by
  obtain ⟨X, all, sparse, cost, sub, lt⟩ := r
  have pos := one_pos.trans_le X.one_le_bound
  have h : Layered X.toFrames := ⟨pos, X.nhd_mem, fun {T T' ψ A B C} f f' d x l i => by
    obtain ⟨E, h⟩ := Cell.exists_le_on B.isCompact_supp (C.peak + B.peak)
    exact (inf_le_inf_right _ le_sup_left).trans (X.le_layer f f' d x (E := E) l i fun _ _ _ _ p _ q =>
      h _ (Cell.mem_supp q) _ ((Cell.pos p).add (Cell.pos q).le) (add_le_add (Cell.le_peak p) (Cell.le_peak q))),
    fun f f' d c x k => X.le_D_sup_of_cover f f' d {1} (by simpa using c.small) (by simpa using c.wide) x k⟩
  obtain ⟨C, z, c⟩ := (Cell.thin_ne_zero.and (h.thin_fits T.width_pos)).exists
  replace c := c 1 Width.pos_one T (all.ge (e.le a.mem)) (one_mul _).symm
  obtain ⟨N, y, list⟩ := listed_forest K (up := fun _ : Unit => (0 : Fin 2)) (tip := fun _ => 1) (a := 0) ⟨fun _ _ _ => rfl, Fin.val, by simp⟩ (by simp) z
    (T.width + Z.width) (ψ.peak + 1)
  have := T.unit_pos; have := Z.unit_pos
  have room {U} (a : S.Fits U (f.push ψ)) : ∀ᶠ η in 𝓝 0, ∀ j, X.bound * (ψ.peak j + η) < U.width j := eventually_all.2 fun j =>
    (Continuous.tendsto (by fun_prop) _).eventually_lt_const <| by
      have l := a.wide j
      simp only [f.peak_push, Pi.smul_apply, smul_eq_mul, add_zero] at l ⊢
      obtain q | q := (ψ.peak_nonneg j).eq_or_lt; exacts [by simpa [← q] using U.width_pos j, by nlinarith]
  obtain ⟨η, q, ⟨u, v⟩, one, small⟩ := (((room a).and (room b)).and ((eventually_le_nhds one_pos).and
    (((continuous_const_mul (N * (T.unit * C.area * (Z.unit * 2)))).tendsto 0).eventually_le_const (u := ε) (by simpa)))).exists_gt
  obtain ⟨δ, r, lo⟩ := ψ.exists_lower_area q
  obtain ⟨φ, out, supp, peak, hi⟩ := ψ.exists_outside ((isOpen_interior.preimage f.isOpenEmbedding.continuous).mem_nhdsSet.2
    (Set.image_subset_iff.1 (f.supp_push ψ ▸ a.small.trans sub))) q
  obtain ⟨δ', r', i⟩ := out.exists_between
  have fits {U} (a : S.Fits U (f.push ψ)) (u : ∀ j, X.bound * (ψ.peak j + η) < U.width j) := h.fits (T := U) (ψ := f.push φ)
    ⟨all.ge (e.le a.mem), by simpa using supp.trans (Set.preimage_mono interior_subset), fun j => by simp only [f.peak_push, Pi.smul_apply, smul_eq_mul]; grw [peak, u]⟩
    (f.push_mono (φ.lower_le_self δ'))
  have wide {U} (a : X.Fits U (f.push (φ.lower δ'))) (j) : Lam.rate * Lam.unitThicknessEdgeWidthCost * (φ.lower δ').peak j < U.width j := by
    have l := a.wide j
    simp only [f.peak_push, Pi.smul_apply, smul_eq_mul] at l
    obtain q | q := ((φ.lower δ').peak_nonneg j).eq_or_lt; exacts [by simpa [← q] using U.width_pos j, by nlinarith]
  have fam := Frames.IsFamily.pair a.mem b.mem d
  replace list := list 1 Width.pos_one ![T, Z] (fun v => e.le (fam.mem v)) fam.sites (by simp) (fun _ => f.push (φ.lower δ'))
    (fun _ => ⟨by rw [f.peak_push, one_mul]; exact (Cell.peak_mono (φ.lower_le_self _)).trans fun j => (peak j).trans (by simpa),
      sparse.mono le_rfl (fits a u).small⟩) (Fin.forall_fin_two.2 ⟨by simpa [Lam.Edge.deg] using wide (fits a u), by simpa [Lam.Edge.deg] using wide (fits b v)⟩)
  rw [Cell.one_scale] at c list
  rw [← joint, joint_pair] at list
  simp only [univ_unique, sup_singleton, Matrix.cons_val, inf_univ_eq_iInf] at list
  have l (j) : exc (T.D Z (f.push ψ)) (T.D Z (f.push (φ.lower δ')) ⊔ T.K (y j) C) ≤ T.unit * C.area * (Z.unit * (2 * η)) := by
    have := exc_nonneg T.space (T.K (y j) C)
    refine (excess_mono₃ le_rfl (sup_le_sup_left (inf_le_left (b := Z.space)) _)).trans ?_
    grw [h.excess_diagonal_le_area_sub (fits a u) (fits b v) d c (push_inside f (ψ.inside_lower r)) (f.push_mono i.le) (push_inside f (φ.inside_lower r')), f.area_push, f.area_push,
      show φ.area - (ψ.lower δ).area ≤ 2 * η by linarith, T.excess_space_le₂]
  refine ⟨_, i, (excess_mono₃ le_rfl list).trans ?_⟩
  grw [excess_inf_le₂, excess_eq_zero₂.2 (D_le ..), excess_iInf_le_sum l (hasSum_fintype _)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith

namespace Over
variable [IsRich Ω] {S : Variety Ω G P} [S.Smooth] (O : Over K S) {U : V → Frame Ω G P}

theorem exists_originals (h : S.IsFamily U) : ∃ B : V → _, O.X.IsFamily B ∧ (∀ v, (B v).width = (U v).width) ∧
    letI T v := O.ext.frame (O.f.frame (B v))
    AreCopies T U ∅ ∧ (∀ v x ψ, Same T U ∅ (O.ext.emb ((B v).K (O.f.pt x) (O.f.push ψ))) ((U v).K (O.ext.pt x) ψ)) ∧
      ∀ u v ψ, u ≠ v → Same T U ∅ (O.ext.emb ((B u).D (B v) (O.f.push ψ))) ((U u).D (U v) ψ) := by
  obtain ⟨B, b, d⟩ := O.X.exists_frames_off Set.countable_empty fun v => (U v).width_pos
  have mem (v) : O.f.frame (B v) ∈ (O.f.variety O.X O.subset).frames := ⟨_, (b v).1, rfl⟩
  refine ⟨B, ⟨(b · |>.1), d⟩, (b · |>.2.1), ⟨fun v => isCopy (O.ext.mem (mem v)) (h.mem v) ((O.ext.width_eq (mem v)).trans (b v).2.1).symm,
    fun _ _ n => (O.ext.disjoint (mem _) (mem _)).2 (d n), h.sites, Set.countable_empty, by simp⟩, fun v x ψ => ?_, fun u v ψ n => ?_⟩
  · rw [← O.f.frame_K, ← O.ext.K_eq (mem v)]; same_expr
  · rw [← O.f.frame_D, ← O.ext.D_eq (mem u) (mem v) (d n)]; same_expr

theorem listed [DecidableEq V] (h : S.IsFamily U) {up tip : ι → V} (forest : Lam.IsForest (joins up tip)) {a} (root : ∀ k, a ≠ tip k) {A : Cell G} (z : A ≠ 0)
    (w : Width) : ∃ (n : ℕ) (y : Fin n → P), ∀ ψ : ι → Cell G, (∀ k, (ψ k).peak ≤ w ∧ Lam.Sparse Lam.graphSpread (O.f '' (ψ k).supp)) →
      (∀ v j, Lam.rate * Lam.unitThicknessEdgeWidthCost * ∑ k, (joins up tip k).deg v * (ψ k).peak j < (U v).width j) →
        letI N := univ.sup fun k => (U (up k)).D (U (tip k)) (ψ k); joint U ⊓ (univ.inf fun i => N ⊔ (U a).K (y i) A) ≤ N := by
  obtain ⟨B, b, width, copies, ker, D⟩ := O.exists_originals h
  obtain ⟨n, y, list⟩ := listed_forest K forest root (mt O.f.push_eq_zero.1 z) (∑ v, (B v).width) w
  refine ⟨n, fun i => O.ext.pt (O.f.pt.symm (y i)), fun ψ small wide => ?_⟩
  have l := O.ext.emb.mono (list 1 Width.pos_one B (fun v => O.frames_eq.le (b.mem v)) b.sites (one_mul _).symm (O.f.push <| ψ ·) (by simpa using small)
    (by simpa only [width, O.f.peak_push] using wide))
  simp only [Cell.one_scale, O.ext.emb.map_inf, O.ext.emb.map_sup, O.ext.emb.map_finsetInf, O.ext.emb.map_finsetSup] at l
  have N := Same.finsetSup (s := univ) fun k _ => D (up k) (tip k) (ψ k) (by simpa using forest.ne k)
  exact copies.le (.inf (.finsetInf fun v _ => by simpa [K_zero] using ker v (O.f.pt.symm (Lam.point (Classical.arbitrary _))) 0)
    (.finsetInf fun i _ => N.sup (ker a (O.f.pt.symm (y i)) A))) N (by rw [Lin.Sub.pow_unit]; exact inf_le_left) l

include O in
theorem tight : Tight S := have _ := O; S.tight

end Over
end SteinbergForms.Minors.Modules
