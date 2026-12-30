import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField
import Gln.GaussianModel.SteinbergRankThree.Surface.GenericRank

namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P'] {I : Type*}
  {S : Surface Ω G P} {S' : Surface Ω' G P'} {j : SitedFieldEmbedding Ω Ω'} {x : I → P} {x' : I → P'} {f : Frame Ω G P → Frame Ω' G P'}
  (h : ∀ T ∈ S.frames, ∀ i ψ, j (T.K (x i) ψ) = (f T).K (x' i) ψ)
include h

theorem tendsto_generic_along (k : ∀ T ∈ S.frames, f T ∈ S'.frames ∧ (f T).width = T.width) : Tendsto x' (S.generic.comap x) S'.generic := by
  intro s g
  by_contra n
  obtain ⟨C, c⟩ := S'.excess_special_le g
  obtain ⟨α, c, z⟩ := (c.and thin_ne_zero).exists
  obtain ⟨T, m, w⟩ := S.exists_frame (w := |C| + 1) (by positivity)
  have b : ⨅ y ∉ s, (f T).K y α ≤ ⊥ := by
    rw [← j.map_bot, ← S.iInf_K_generic m (s := {y | ∃ i, x i = y ∧ x' i ∉ s}) (frequently_comap.1 (not_eventually.1 n)) z]
    simp only [Emb.map_iInf]
    exact le_iInf₂ fun _ ⟨i, e, n⟩ => e ▸ (iInf₂_le (f := fun y (_ : y ∉ s) => (f T).K y α) (x' i) n).trans (h T m i α).ge
  have l := (excess_mono₃ le_rfl b).trans (c _ (k T m).1)
  rw [excess_bot₂, le_mul_iff_one_le_left (Frame.rk_pos _), one_le_div (Frame.width_pos _), (k T m).2] at l
  linarith [le_abs_self C]

theorem exists_values_along [IsRich Ω] [IsRich Ω'] {v : S.Var} {v' : S'.Var} {ι : Type} [Finite ι] {A : Ω.Sub ι} {Y} (a : v.Values A Y)
    (c : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.const X → v'.const (j X)) (k : ∀ T ∈ S.frames, ∀ ψ, v'.Values (j (T.K v.pt ψ)) ((f T).K · ψ))
    (t : Tendsto x' (S.generic.comap x) S'.generic) :
    ∃ Y', v'.Values (j A) Y' ∧ Tendsto (fun i => dist (j (Y (x i))) (Y' (x' i))) (S.generic.comap x) (𝓝 0) := by
  have near (ε) (p : 0 < ε) : ∃ B Z, v'.Values B Z ∧ dist (j A) B < ε ∧ ∀ᶠ i in S.generic.comap x, dist (j (Y (x i))) (Z (x' i)) < ε := by
    obtain ⟨n, T, ψ, R, m, r, d, e⟩ := v.exists_expr_values a p
    refine ⟨_, _, v'.values_relImage (c r) (Generation.tracks_pi fun b => k _ (m b).2.mem (ψ b)), ?_, (e.comap x).mono fun i d => ?_⟩ <;> rw [← j.dist_eq] at d
    · simpa only [Hom.map_relImage, Frame.block, Lax.map_pi] using d
    · simpa only [Hom.map_relImage, Frame.block, Lax.map_pi, h _ (m _).2.mem] using d
  obtain ⟨Y', b, -⟩ := v'.exists_values ((v'.field.closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p =>
    have ⟨B, _, b, d, _⟩ := near ε p; ⟨B, v'.field_of_values b, d⟩)) (on_univ (j A))
  refine ⟨Y', b, Metric.tendsto_nhds.2 fun ε p => ?_⟩
  obtain ⟨B, Z, z, d, e⟩ := near _ (half_pos p)
  filter_upwards [e, t.eventually ((v'.tendsto_dist b z).eventually_lt_const d)] with i l l'
  simpa using (dist_triangle_right ..).trans_lt (add_lt_add l l')

end SteinbergRankThree.Surface
