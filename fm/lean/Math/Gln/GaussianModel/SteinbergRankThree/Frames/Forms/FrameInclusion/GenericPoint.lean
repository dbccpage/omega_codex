import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.ApproximateIsomorphisms
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Ranks
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.GenericValue

noncomputable section

namespace SteinbergRankThree.Surface.Ext
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P₀ P : Type} [MulAction G P₀] [MulAction G P]
  {S₀ : Surface K G P₀} {S : Surface Ω G P} {v : S.Var} {T T' : Frame K G P₀} {α : Profile G} {δ ε : ℝ}

theorem Under.nearIso_of_matches {e : S₀.Ext S} (u : e.Under v) (m : T ∈ S₀.frames) (m' : T' ∈ S₀.frames) (h : T.Matches T' α ε) (p : 0 < δ)
    (l : ε ≤ δ * T.width ^ 2) (w : |T.width ^ 2 - T'.width ^ 2| ≤ ε) :
    NearIso v.const (100 * δ) (e.frame T).space (fun _ : Unit => (e.frame T).K v.pt α) (e.frame T').space fun _ => (e.frame T').K v.pt α := by
  obtain ⟨Q, Q', Δ, o, o', q, un, bot, h⟩ := h
  have const {ι : Type} [Finite ι] (X : K.Sub ι) : v.const (e.emb X) := u.const ⟨X, trivial, rfl⟩
  let A : Fin 3 → Frame.Key G P := ![.zero, .space, .K v.pt α]
  have pos := mul_pos T.unit_pos q
  have rank {T Q} (m : T ∈ S₀.frames) (o : On T.sitesᶜ Q) : rk ((e.frame T).space ⊓ e.emb Q) = T.width ^ 2 * (T.unit * rk Q) := by
    rw [e.space_eq m, ← e.emb.map_inf, e.emb.rk_eq, Frame.rk_space_inf o]
  have terms {T Q} (m : T ∈ S₀.frames) (o : On T.sitesᶜ (Q : K.Sub Unit)) (j) :
      (e.frame T).term (A j) ≤ (e.frame T).space ∧ Indep ((e.frame T).term (A j)) (e.emb Q) ∧ old v.const ((e.frame T).term (A j)) := by
    refine ⟨Frame.term_le .., On.indep_compl (Frame.on_term ..) (e.sites_eq m ▸ e.emb.on o), v.field_le_overfield_const ?_⟩
    fin_cases j
    exacts [v.field.bot, v.const_le (v.const_space (u.frames m)), v.field_K (u.frames m) _]
  have near (ψ) (c : ψ = 0 ∨ ψ = α) : dist ((e.emb Δ).relImage ((e.frame T).K v.pt ψ ⊓ e.emb Q)) ((e.frame T').K v.pt ψ ⊓ e.emb Q') ≤
      δ * rk ((e.frame T).space ⊓ e.emb Q) := by
    refine le_of_tendsto' ((v.tendsto_dist (v.values_relImage (const Δ) ((v.values_K (u.frames m) ψ).inf (v.values_const (const Q))))
      ((v.values_K (u.frames m') ψ).inf (v.values_const (const Q')))).comp e.tendsto_generic) fun x => ?_
    simp only [Function.comp, e.K_eq m, e.K_eq m']
    grw [← e.emb.map_inf, ← e.emb.map_inf, ← e.emb.map_relImage, e.emb.dist_eq, h ψ c, l, rank m o, mul_assoc]
  have top := near 0 (.inl rfl)
  rw [Frame.K_zero, Frame.K_zero] at top
  have bot : (e.emb Δ).relImage ⊥ = ⊥ := by simpa [bot] using (e.emb.map_relImage (R := Δ) (X := ⊥)).symm
  refine (NearIso.of_sends (X := fun j => (e.frame T).term (A j)) (X' := fun j => (e.frame T').term (A j)) v.rich 0 1 ⟨_, const Δ, fun j => ?_⟩
    ⟨v.const_space (u.frames m), v.const_space (u.frames m'), const Q, const Q'⟩ (terms m o) (terms m' o') ⟨rfl, rfl⟩
    (Copying.rk_pos.1 ((mul_pos (pow_pos T.width_pos 2) pos).trans_eq (rank m o).symm))
    (Copying.rk_pos.1 ((mul_pos (pow_pos T'.width_pos 2) (un ▸ pos)).trans_eq (rank m' o').symm)) p ?_).comp fun _ : Unit => 2
  · fin_cases j
    exacts [le_trans (by simp [A, bot]) top, top, near α (.inr rfl)]
  · change |rk ((e.frame T).space ⊓ _) - rk ((e.frame T').space ⊓ _)| ≤ _ * rk ((e.frame T).space ⊓ _)
    grw [rank m o, rank m' o', ← un, ← sub_mul, abs_mul, abs_of_pos pos, w, l, mul_assoc]

theorem Under.hasCopies [IsRich K] {e : S₀.full.Ext S} (u : e.Under v) (all : v.frames ⊆ e.frame '' S₀.full.frames)
    (h : ∀ T ∈ S₀.frames, ∀ T' ∈ S₀.frames, Disjoint T.sites T'.sites → T.width < T'.width → T.Feeds T') : v.HasCopies := by
  intro A B α a b fits z w ε p
  have := A.width_pos; have := A.unit_pos; have := Divisor.area_pos.2 z
  obtain ⟨δ, q, eq⟩ : ∃ δ > 0, 800 * A.width ^ 2 * δ = ε * α.area := ⟨ε * α.area / (800 * A.width ^ 2), by positivity, by field_simp⟩
  have wider : A.width < √(A.width ^ 2 + δ * A.width ^ 2 / 2) := Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (by positivity))
  obtain ⟨W, m, width⟩ := S₀.exists_frame (A.width_pos.trans wider)
  have sq : W.width ^ 2 = A.width ^ 2 + δ * A.width ^ 2 / 2 := by rw [width, Real.sq_sqrt (by positivity)]
  have pos : 0 < δ * A.width ^ 2 := by positivity
  have near {B} (b : B ∈ v.frames) (w : A.width = B.width) : NearIso v.const (200 * δ) B.space (fun _ : Unit => B.K v.pt α)
      (e.frame W).space fun _ => (e.frame W).K v.pt α := by
    obtain ⟨U, k, rfl⟩ := all b
    have ⟨T, n, c⟩ := k
    rw [e.width_eq k, c.width] at w
    obtain ⟨g, d⟩ := Site.exists_disjoint T.countable W.countable
    have n' := S₀.move_mem n g
    have f : S₀.Fits (T.move g) α := ⟨n', e.nhd_eq ▸ fits.small, by simpa [e.bound_eq, w] using fits.wide⟩
    have lt : (T.move g).width < W.width := by rwa [width, Frame.move_width, ← w]
    have h₁ := u.nearIso_of_matches (S₀.subset_full n') k (((Frame.IsCopy.move T g).symm.trans c).matches f pos) q (by simp [w])
      (by simpa [c.width] using pos.le)
    have h₂ := u.nearIso_of_matches (S₀.subset_full n') (S₀.subset_full m)
      ((h _ n' W m d.symm lt).matches f ⟨m, f.small, f.wide.trans lt.le⟩ (half_pos pos)) q (by rw [Frame.move_width, ← w]; linarith)
      (by rw [Frame.move_width, ← w, abs_le]; constructor <;> linarith)
    exact ((h₁.symm (by simp) (by simp)).trans h₂ (by simp)).mono (by linarith)
  have fits' : S.Fits B α := ⟨v.subset b, fits.small, w ▸ fits.wide⟩
  refine (into_of_nearIso (ε := ε / 2) v.rich ((near a rfl).trans ((near b w).symm (by simp) (by simp)) (by simp)) () (by simp) (by simp)
    (by rw [S.exc_K fits']; exact mul_pos B.unit_pos this) ?_).mono (by linarith)
  rw [S.exc_K fits, A.rk_space]; linear_combination A.unit / 2 * eq

end SteinbergRankThree.Surface.Ext
