import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Interior.KernelLimit

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Matrix
open Grand.Limit (Divisors IsConvex)
open Model.Over hiding Flat
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {F Ω C : Type} [OpField F] [OpField Ω] [OpField C]
  {E : Y.Sheaf H} {M : Y.Mod H} {L : Model.Over.Flat fun _ => E.M} {L' : Model.Over.Flat fun _ => M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω}
  {W : Plane S φ T.reserved} {G : Prime.Ground} {D : G.Tame tripleUltrafilter} {N : Sites T D} {k : Deg H → ℕ} {a o : Deg H} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)}
  {j : C →+* Up W.E} {f : E.M ⟶ M} {l : ℕ} {ε r : ℝ} {p : IsConvex a.1} {B : T.Frame L' N.order (a + o) l} {Z}

set_option maxHeartbeats 800000 in
theorem nears_comap (t : IsTaut E.M) (t' : IsTaut M) (mat : NearSectionPair.IsMatrix f (R a p).1.1 B Z) (holds : Sites.Holds W R j) (pos : 0 < ε) {U V V'}
    (near : W.Nears (fun _ : Unit => B) (Sites.family T L' a o U) V' ε) (bounded : Sites.IsBounded W R j p V) (le : xs (V.map (Mx.lin (onFrames W Z))) V' ≤ ε)
    (ker : Tendsto (fun n : ℕ => mass (across L L' f (a + o + T.deg (((n : ℝ), (n : ℝ)) + 1))).ker / n ^ 2) atTop (𝓝 r)) (large : r + mass V' ≤ mass V + ε) :
    W.Nears (fun _ => (R a p).1.1) (Sites.family T L a o fun b => (U b).comap (across L L' f b)) V (12 * ε) := by
  have := t.space; have := t'.space
  obtain ⟨⟨V₁, ⟨𝒵, x, y⟩, close⟩, 𝒵', V₂, z, close', late⟩ := And.intro (exists_isCarried t t' mat holds bounded pos) near
  have diag {g : ℝ × ℝ → ℝ} {r} (k : Tendsto (fun v => g v / area v) atTop (𝓝 r)) : Tendsto (fun n : ℕ => g (n, n) / n ^ 2) atTop (𝓝 r) :=
    (k.comp (tendsto_atTop_diagonal.comp tendsto_natCast_atTop_atTop)).congr (by simp [area, _root_.sq])
  have small : xs (V₁.map (Mx.lin (onFrames W Z))) V₂ ≤ ε + (ε + ε) := (relLength_triangle₂ _ (V.map (Mx.lin (onFrames W Z))) _).trans
    (add_le_add ((relLength_map_left ..).trans_le ((relLength_mono₂ le_rfl (V.le_comap_map _)).trans close.2)) ((relLength_triangle₂ _ V' _).trans (add_le_add le close'.1)))
  rw [relLength_eq_mass_sup_sub] at small
  refine ⟨𝒵, V₁, x, close.mono (by linarith), ?_⟩
  filter_upwards [((diag ((y.sup z).tendsto holds.clears)).sub (diag (z.tendsto holds.clears))).eventually_le_const (u := 4 * ε) (by linarith only [small, pos]),
    ((ker.add (diag (z.tendsto holds.clears))).sub (diag (x.tendsto holds.clears))).eventually_le_const (u := 4 * ε)
      (by linarith only [large, pos, le_of_abs_le close.abs_le, neg_le_of_abs_le close'.abs_le]), late, eventually_gt_atTop 0] with n l₁ l₂ late n0
  simp only [← add_div, ← sub_div, div_le_iff₀ (by positivity : (0 : ℝ) < n ^ 2), ← relLength_eq_mass_sup_sub] at l₁ l₂
  let g := LinearMap.piMap fun _ : Unit => across L L' f (a + o + T.deg (((n : ℝ), (n : ℝ)) + 1))
  have first := (relLength_map_left g (𝒵 (n, n)) (Sites.family T L' a o U (n, n))).ge.trans ((relLength_triangle₂ _ (𝒵' (n, n)) _).trans (add_le_add l₁ late.2))
  have second := (mass_map g ((Sites.family T L' a o U (n, n)).comap g)).ge.trans (add_le_add (mass_mono (Submodule.map_comap_le ..)) ((mass_mono inf_le_right).trans_eq
    ((mass_ker _).trans (Fintype.sum_unique _))))
  have area : 0 ≤ ε * n ^ 2 := by positivity
  change Prime.Yoneda.Close _ ((Sites.family T L' a o U (n, n)).comap g) _
  exact .of_mass (by linarith only [first, area]) (by linarith only [first, second, l₂, area, le_of_abs_le late.abs_le])

omit [NeZero d] in
theorem mass_across (t : IsTaut E.M) (t' : IsTaut M) {b} (onto : Function.Surjective (f.app b)) :
    Function.Surjective (across L L' f b) ∧ mass (across L L' f b).ker = Model.dim E.M b - Model.dim M b := by
  have := t.space; have := t'.space
  have all : Function.Surjective (across L L' f b) := fun v => by
    obtain ⟨x, rfl⟩ := L'.lim_surjective v
    choose y e using fun q => onto (x q)
    exact ⟨L.lim b y, (across_lim ..).trans (congrArg _ (funext e))⟩
  have row {M : Y.Mod H} (L : Model.Over.Flat fun _ => M) : mass (⊤ : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj b)) = Model.dim M b := tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds
  have := mass_map (across L L' f b) ⊤
  rw [Submodule.map_top, LinearMap.range_eq_top.2 all, top_inf_eq, row, row] at this
  exact ⟨all, eq_sub_of_add_eq' this⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
