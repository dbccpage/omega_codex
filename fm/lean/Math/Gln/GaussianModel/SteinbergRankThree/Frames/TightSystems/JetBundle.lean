import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle.Basic
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle.StackInclusions

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α β ψ : Profile G} {N A B C M Q : Ω.Sub Unit} {X Y Z Y' Z' : Sys Ω} {R : Set Site} {ε : ℝ}

omit [Complete Ω] [IsRich Ω] in
private theorem kernel_le (n : On R N) (a : On R A) (m : On Rᶜ M) (b : On Rᶜ B) : N ⊓ M ⊓ (A ⊔ B) ≤ N ⊓ A ⊓ M ⊔ B := by
  have h := inf_sup_pow (X := N) (X' := A) (Q := B) (by sites) (by sites)
  have k := inf_sup_pow (X := M) (X' := B) (Q := N ⊓ A) (by sites) (by sites)
  have l := sup_inf_assoc_of_le (N ⊓ A) (inf_le_left : M ⊓ B ≤ M)
  simp only [Lin.Sub.pow_unit] at h k
  order

private theorem jetVar_eq (e : S.IsCell E) (a : v.field A) : v.jetVar E (sys N A) = v.acts E (N ⊓ A) A / exc N A := by
  obtain ⟨g, s, k⟩ := Sys.exists_perm N A
  rw [jetVar, s, k, ← Hom.map_inf, v.acts_perm e a, Sys.rank_sys]

theorem into_mul_bundle (m : T ∈ v.frames) (f : S.Fits T E) (n : E ≠ 0) (x : X.Over v.const v.field) (z : Z.Over v.const v.field) :
    Into v.const (2 * v.jetVar E X) (X * v.bundle T E Z) (v.bundle T E (X * Z)) ∧
      Into v.const (2 * v.jetVar E X) (v.bundle T E (X * Z)) (X * v.bundle T E Z) := by
  have e := f.isCell n
  have r : (X * v.bundle T E Z).rank = T.unit * E.area * (X * Z).rank := by simp only [Sys.rank_mul, v.rank_bundle m f z]; ring
  have r' := v.rank_bundle m f (x.mul z)
  rw [Sys.rank_mul X Z] at r r'
  obtain ⟨M, B, U, u, d, oM, oB, k, b, -, rfl⟩ := z.exists_copy_off T.countable
  obtain ⟨N, A, V, -, d', oN, oA, n, a, p, rfl⟩ := x.exists_copy_off (T.countable.union u)
  have a : v.dom T A := ⟨a, by sites⟩
  have b : v.dom T B := ⟨b, by sites⟩
  have oT : On Vᶜ (M ⊓ T.space) := by sites [T.on_space]
  have oJ : On Vᶜ (v.jets T E B) := by sites [v.on_jets m f b oB]
  rw [v.bundle_sys m f (by sites) b, sys_mul oN oA oT oJ] at r ⊢
  rw [sys_mul oN oA (by sites) (by sites), v.bundle_sys m f (by sites) (Class.sup _ a b), inf_assoc] at r' ⊢
  simp only [Sys.rank_sys] at r r'
  refine into_and_into_of_excess (r.trans r'.symm) ?_
  have h := v.excess_jets_eq_acts m f (Class.sup _ a b) (Y := N ⊓ A ⊓ M) (by sites)
  have j := v.acts_mul e a.1 k b.1 (Class.inf _ oN oA) oA (by sites) (by sites)
  simp only [Lin.Sub.pow_unit] at h j
  grw [kernel_le oN oA oT oJ, excess_sup_le₂, ← inf_assoc, h, j, excess_eq_zero₂.2 (v.jets_mono m f b (Class.sup _ a b) le_sup_right), r, v.jetVar_eq e a.1]
  exact le_of_eq (by field_simp; ring)

theorem thin_mul_bundle (x : X.Over v.const v.field) (p : 0 < ε) : ∀ᶠ β in thin G, ∀ T ∈ v.frames, S.Fits T β → ∀ Z : Sys Ω,
    Z.Over v.const v.field → Into v.const ε (X * v.bundle T β Z) (v.bundle T β (X * Z)) := by
  have a : v.field (X.source ⊓ X.kernel) := Class.inf _ (v.const_le x.source) x.kernel
  filter_upwards [S.thin_isCell, (v.tendsto_acts_thin a).eventually_le_const (mul_pos (half_pos p) x.pos)] with β e l T m f Z z
  refine (v.into_mul_bundle m f e.ne_zero x z).1.mono ((le_div_iff₀' two_pos).1 ((div_le_iff₀ x.pos).2 ?_))
  exact (v.acts_mono e x.kernel a le_rfl inf_le_right).trans l

theorem bundle_move (m : T ∈ v.frames) (f : S.Fits T E) (z : Z.Over v.const v.field) (g) : v.bundle (T.move g) E Z = v.bundle T E Z := by
  obtain ⟨N, A, U, -, d, oN, oA, -, a, -, rfl⟩ := z.exists_copy_off T.countable
  have a : v.dom T A := ⟨a, On.compl oA d⟩
  rw [v.bundle_sys m f (On.compl oN d) a, ← sys_perm g N, ← sys_perm g (N ⊓ _), Hom.map_inf, ← v.jets_move m f a]
  exact v.bundle_sys (v.move_mem m g) (f.move g) (by rw [Frame.move_sites]; sites) ⟨v.field.perm_mem g a.1, by rw [Frame.move_sites]; sites⟩

theorem exists_into_bundle (m : T ∈ v.frames) (m' : T' ∈ v.frames) (f : S.Fits T E) (f' : S.Fits T' E) (n : E ≠ 0)
    (z : Z.Over v.const v.field) (p : 0 < ε) : ∃ Z' : Sys Ω, Z'.Over v.const v.field ∧ Into v.const ε (v.bundle T E Z) (v.bundle T' E Z') := by
  wlog d : Disjoint T'.sites T.sites generalizing T
  · obtain ⟨g, -, d⟩ := exists_copy Set.countable_empty T.countable T'.countable (by simp)
    exact v.bundle_move m f z g ▸ this (v.move_mem m g) (f.move g) d
  obtain ⟨δ, q, near⟩ := E.exists_lower_area (mul_pos (half_pos p) (f.isCell n).pos)
  have w := thin_ne_zero.and ((S.thin_fits f.mem).and (S.thin_fits f'.mem))
  obtain ⟨α, g, g', i⟩ := (w.and (tendsto_star_thin.eventually (w.and (E.inside_lower q).margin_left))).exists
  have y : (v.pad T' α.star).Over v.const v.field := v.bundle_one m' g'.2.2 ▸ v.over_bundle m' g'.2.2 g'.1 .one
  refine ⟨_, v.over_bundle m g.2.1 g.1 z, ((v.into_bundle_mul m f z y).trans (δ := 2 * (ε / 2)) ?_).mono (by linarith)⟩
  obtain ⟨N, A, U, -, d', oN, oA, n, a, pos, rfl⟩ := z.exists_copy_off (T.countable.union T'.countable)
  have oT := T.on_space
  have oT' := T'.on_space
  have oK := T'.on_K v.pt α.star
  have a : v.dom T A := ⟨a, by sites⟩
  have b := Class.sup _ a (v.dom_K m' d.symm α.star)
  have j := v.dom_jets m g.2.1 a d (by sites)
  have r {E} (f : S.Fits T E) : exc (N ⊓ T'.space ⊓ T.space) (v.jets T E (A ⊔ T'.K v.pt α.star)) = E.area * (T.unit * T'.unit * α.area * exc N A) := by
    rw [v.excess_inf_space_jets m f b (Class.inf _ n (v.const_space m')) (by sites), excess_inf_sup_of_on_compl₂ oN oA (by sites) (by sites), S.exc_K g'.2.2, α.area_star]
    ring
  have r' : exc (N ⊓ T'.space ⊓ T.space) (v.jets T' E (v.jets T α A)) = E.area * (T.unit * T'.unit * α.area * exc N A) := by
    rw [inf_right_comm, v.excess_inf_space_jets m' f' j (Class.inf _ n (v.const_space m)) (by sites), v.excess_inf_space_jets m g.2.1 a n (by sites)]
    ring
  have l := v.jets_jets_le m m' a (by sites) ⟨⟨f.lower δ, g.2.1, g'.2.1⟩, ⟨f', g.2.2, g'.2.2⟩, i, d⟩
  have l' := le_sup_left.trans (v.jets_of_le m f b (E.lower_le_self δ)).ge
  rw [pad, sys_mul oN oA (by sites) (by sites), v.bundle_sys m f (by sites) b, v.bundle_sys m g.2.1 (by sites) a, v.bundle_sys m' f' (by sites) j,
    inf_right_comm N T.space]
  refine (into_and_into_of_excess (r'.trans (r f).symm) ?_).2
  simp only [Lin.Sub.pow_unit] at l
  refine (excess_mono₃ (le_inf inf_le_left (le_trans (by order) l)) le_rfl).trans ?_
  have r₁ := r f
  have r₂ := r (f.lower δ)
  rw [excess_eq_rank_sub_rank_inf₂] at r₁ r₂
  rw [r', excess_eq_rank_sub_rank_inf₂, inf_assoc _ (v.jets ..), inf_eq_right.2 l']
  linarith [mul_le_mul_of_nonneg_right near (mul_nonneg (mul_nonneg (mul_pos T.unit_pos T'.unit_pos).le α.area_nonneg) pos.le)]

variable {v} in
theorem IsJetSys.exists_isJets (h : v.IsJetSys E (sys N A) Y) (e : S.IsCell E) (n : v.const N) (a : v.field A) :
    ∃ B, v.IsJets E (N ⊓ A) B ∧ sys N B = Y := by
  obtain ⟨M, C, B, s, j, rfl⟩ := h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 s.symm
  rw [← Hom.map_inf] at j
  refine ⟨perm g⁻¹ B, ?_, by rw [← sys_perm g N]; simp⟩
  simpa only [← perm_mul, inv_mul_cancel, perm_one] using j.perm e (v.field.perm_mem g (Class.inf _ (v.const_le n) a)) g⁻¹

theorem into_mul_quotient (q : v.const Q) (z : Q ≠ ⊤) (X : Sys Ω) : Into v.const 0 (X * sys ⊤ Q) X := by
  obtain ⟨C, c, i⟩ := v.rich.exists_isCompl (v.field_le_overfield_const (v.const_le q))
  refine (into_mul_const_right c fun h => z (by simpa [h] using i.sup_eq_top)).1 (Into.mul_left ?_ X)
  exact into_sys (hasMap_projAlong i.symm c q) (by simp [image_projAlong]) (by rw [← i.sup_eq_top, sup_comm, excess_sup_self₁₀, excess_eq_rank_sub_rank_inf₂, i.symm.inf_eq_bot]; simp)
    (by simp)

theorem into_jets_mul_pad (m : T ∈ v.frames) (f' : S.Fits T E') (g : S.Fits T α) (c : S.IsCell α.star) (e : S.IsCell E) (i : Margin α E E')
    (l : E ≤ E') (small : α.area ≤ E.area) (lt : 2 * (E'.area / E.area - 1) < ε) (z : Z.Over v.const v.field) (hZ : v.IsJetSys α.star Z Z')
    (hY : v.IsJetSys E (Z * v.pad T α) Y) : Into v.const ε Y (v.bundle T E Z') ∧ Into v.const ε (v.bundle T E Z') Y := by
  have f := f'.mono l
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt (sub_pos.2 lt) 2
  obtain ⟨N, A₀, U, cU, d, oN, o₀, n, a₀, pos, rfl⟩ := z.exists_copy_off T.countable
  obtain ⟨u, R, w, k, r, d', oU⟩ := IsEnergyMinimisingPair.exists_label v.rich (T.countable.union cU)
  have oT : On Uᶜ T.space := by sites [T.on_space]
  have oK : On Uᶜ (T.K v.pt α) := by sites [T.on_K v.pt α]
  have nT : v.const (N ⊓ T.space) := Class.inf _ n (v.const_space m)
  have fK : v.field (A₀ ⊔ T.K v.pt α) := Class.sup _ a₀ (v.field_K m α)
  have fM : v.field (N ⊓ T.space ⊓ (A₀ ⊔ T.K v.pt α)) := Class.inf _ (v.const_le nT) fK
  have a : v.field (N ⊓ A₀) := Class.inf _ (v.const_le n) a₀
  have off : u.Off (N ⊓ A₀) := oU.off (by sites)
  rw [pad, sys_mul oN o₀ oT oK] at hY
  obtain ⟨C', jC', rfl⟩ := hY.exists_isJets e nT fK
  obtain ⟨B', jB', rfl⟩ := hZ.exists_isJets c n a₀
  obtain ⟨C, Q, jC, q, oQ, rQ, le⟩ := v.exists_isJets_pad w k (r.union cU) oU d d' m f' g c e i small a n inf_le_left (by sites) oN
  have jB := v.isJets_stack c a w k off
  have oB : On (R ∪ U) _ := v.on_stack c a off (fun V => On.inl (oU V)) (by sites)
  generalize v.stack α.star u (N ⊓ A₀) = B at *
  simp only [Lin.Sub.pow_unit] at jC le
  rw [show N ⊓ T.space ⊓ (N ⊓ A₀ ⊔ T.K v.pt α) = N ⊓ T.space ⊓ (A₀ ⊔ T.K v.pt α) by have := kernel_le oN o₀ oT oK; order] at jC
  have rank {B} (j : v.IsJets α.star (N ⊓ A₀) B) : exc N B = exc N A₀ := by rw [j.excess_eq_of_const_of_le c a n inf_le_left, inf_comm, excess_inf_of_le₈ le_rfl]
  have ov {B} (j : v.IsJets α.star (N ⊓ A₀) B) : (sys N B).Over v.const v.field := Sys.over_sys.2 ⟨n, j.field c a, rank j ▸ pos⟩
  have eQ : exc ⊤ Q = α.area / E.area := by simp [excess_of_ge₂, rQ]
  have pQ : 0 < exc ⊤ Q := eQ ▸ div_pos (α.area_star ▸ c.pos) e.pos
  have ovQ : (sys ⊤ Q).Over v.const v.field := Sys.over_sys.2 ⟨Class.top _, v.const_le q, pQ⟩
  have b : v.dom T (B ⊔ Q) := ⟨Class.sup _ (jB.field c a) (v.const_le q), by sites⟩
  have mul : sys N B * sys ⊤ Q = sys N (B ⊔ Q) := by rw [sys_mul (On.inr oN) oB (Class.top _) (by sites), inf_top_eq]
  have rB {E₁} (f : S.Fits T E₁) : exc (N ⊓ T.space) (v.jets T E₁ (B ⊔ Q)) = E₁.area / E.area * exc (N ⊓ T.space) C := by
    rw [v.excess_inf_space_jets m f b n (by sites), ← Sys.rank_sys N, ← mul, Sys.rank_mul, Sys.rank_sys, Sys.rank_sys, eQ, rank jB,
      jC.excess_eq_of_const_of_le e fM nT inf_le_left, inf_comm _ (_ ⊔ _), excess_inf_of_le₈ le_rfl, excess_inf_sup_of_on_compl₂ oN o₀ oT oK, S.exc_K g]
    ring
  have h := into_and_into_of_excess (k := v.const) (N := N ⊓ T.space) (A := C) (B := v.jets T E (B ⊔ Q)) (ε := E'.area / E.area - 1)
    (by rw [rB f, div_self e.pos.ne', one_mul]) <| by
      have := le_sup_left.trans (v.jets_of_le m f' b l).ge
      have : rk (N ⊓ T.space ⊓ v.jets T E' (B ⊔ Q)) ≤ rk (N ⊓ T.space ⊓ C ⊓ v.jets T E (B ⊔ Q)) := rk_mono (by order)
      rw [sub_mul, ← rB f', excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
      linarith
  rw [← v.bundle_sys m f (by sites) b, ← mul] at h
  constructor
  · exact (((jC'.into e fM jC nT inf_le_left p).trans h.1).trans (((v.into_mul_quotient q (by rintro rfl; simp at pQ) _).trans
      (jB.into c a jB' n inf_le_left p)).bundle m f ((ov jB).mul ovQ) (ov jB'))).mono (by linarith)
  · exact (((((jB'.into c a jB n inf_le_left p).bundle m f (ov jB') (ov jB)).trans (v.into_bundle_mul m f (ov jB) ovQ)).trans h.2).trans
      (jC.into e fM jC' nT inf_le_left p)).mono (by linarith)

theorem thin_jets_mul_pad (u : S.nhd ∈ 𝓝ˢ (tsupport ψ)) (n : ψ ≠ 0) (p : 0 < ε) : ∀ᶠ β : Profile G in thin G, ∀ {s : ℝ} {T Z Z' Y}, 0 < s →
    T ∈ v.frames → S.bound * (2 * s * ψ.peak) ≤ T.width → Z.Over v.const v.field → v.IsJetSys (s • β).star Z Z' →
      v.IsJetSys (s • ψ) (Z * v.pad T (s • β)) Y → Into v.const ε Y (v.bundle T (s • ψ) Z') ∧ Into v.const ε (v.bundle T (s • ψ) Z') Y := by
  have e : S.IsCell ψ := ⟨subset_of_mem_nhdsSet u, n⟩
  have k := Divisor.peak_pos.2 n
  obtain ⟨φ, i, small, peak, area⟩ := ψ.exists_outside u (lt_min k (mul_pos (div_pos p three_pos) e.pos))
  grw [min_le_left] at peak
  grw [min_le_right] at area
  filter_upwards [i.margin_left, S.thin_isCell, tendsto_star_thin.eventually S.thin_isCell, (tendsto_peak_thin (G := G)).eventually_le_const k,
    (tendsto_area_thin (G := G)).eventually_le_const e.pos] with β g b b' low tiny s T Z Z' Y q m w
  have cell {E} (e : S.IsCell E) : S.IsCell (s • E) :=
    ⟨(Divisor.tsupport_smul_subset ..).trans e.small, Divisor.area_pos.1 (by have := e.pos; rw [Divisor.area_smul]; positivity)⟩
  have fits {E : Profile G} (e : tsupport E ⊆ S.nhd) (l : E.peak ≤ 2 * ψ.peak) : S.Fits T (s • E) :=
    ⟨v.subset m, (Divisor.tsupport_smul_subset ..).trans e, by
      rw [Divisor.peak_smul, max_eq_left q.le]; linarith [mul_le_mul_of_nonneg_left l (mul_pos S.bound_pos q).le]⟩
  refine v.into_jets_mul_pad m (fits small (by linarith)) (fits b.small (by linarith)) (cell b') (cell e) (fun x y h h' => ?_)
    (fun x => mul_le_mul_of_nonneg_left (i.le x) (le_max_right ..)) (by simp only [Divisor.area_smul]; gcongr _ * ?_) ?_
  · simp only [Divisor.smul_apply, max_eq_left q.le, mul_pos_iff_of_pos_left q, ← mul_add] at h h' ⊢
    exact mul_le_mul_of_nonneg_left (g x y h h') q.le
  · rw [Divisor.area_smul, Divisor.area_smul, mul_div_mul_left _ _ (by positivity)]
    linarith [(div_le_iff₀ e.pos (a := 1 + ε / 3) (b := φ.area)).2 (by linarith)]

variable {v} in
theorem IsJetSys.jetVar_le (h : v.IsJetSys E X Y) (x : X.Over v.const v.field) (e : S.IsCell E) (e' : S.IsCell E') (c : S.IsCell α)
    (i : Margin E α E') (l : E ≤ E') : v.jetVar α Y ≤ 2 * (E'.area / E.area - 1) := by
  obtain ⟨N, A, U, cU, -, oN, oA, n, a₀, pos, rfl⟩ := x.exists_copy_off Set.countable_empty
  obtain ⟨B, j, rfl⟩ := h.exists_isJets e n a₀
  obtain ⟨u, R, w, k, r, d, oU⟩ := IsEnergyMinimisingPair.exists_label v.rich cU
  have a : v.field (N ⊓ A) := Class.inf _ (v.const_le n) a₀
  have o : On Rᶜ (N ⊓ A) := by sites
  have rank : exc N (N ⊓ A) = exc N A := by rw [inf_comm, excess_inf_of_le₈ le_rfl]
  have j' := v.isJets_stack e a w k (oU.off o)
  rw [v.jetVar_eq c (j.field e a), inf_eq_right.2 (j.le_const e a n inf_le_left), j.excess_eq_of_const_of_le e a n inf_le_left, rank]
  refine le_of_forall_pos_le_add fun ε p => (div_le_iff₀ pos).2 ?_
  obtain ⟨f, g, -, -, near⟩ := j'.exists_auto e a j n inf_le_left (mul_pos (half_pos p) pos)
  have h := (v.acts_relImage_le c (j'.field e a) g _).trans
    (v.acts_stack_le w k r oU o e e' c i l a n inf_le_left (lt_add_of_pos_right _ (half_pos p)))
  rw [rank] at h
  rw [dist_eq_excess_add_excess, Lin.Map.image] at near
  have := v.acts_le_add c (j.field e a) (Class.relImage _ (v.const_le g) (j'.field e a)) B (f.graph.relImage (v.stack E u (N ⊓ A)))
  nlinarith [(one_le_div e.pos).2 (Divisor.area_mono l)]

end SteinbergRankThree.Surface.Var
