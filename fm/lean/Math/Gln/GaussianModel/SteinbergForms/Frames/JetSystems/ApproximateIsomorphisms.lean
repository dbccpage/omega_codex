import Gln.GaussianModel.SteinbergForms.Variety.FunctionField
import Gln.GaussianModel.SteinbergForms.Variety.Frames
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.LeastDegree.ApproximateIsomorphisms
import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.RationalJets

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] {I J : Type} {N N' : Ω.Sub Unit} {X X' : J → Ω.Sub Unit} {δ : ℝ}

theorem nearIso_of_dist [Finite J] {k : SubField Ω} {Y : J → Ω.Sub Unit} {ε} (h : NearIso k δ N X N' X') (d : ∀ j, dist (Y j) (X j) ≤ ε * rk N) :
    NearIso k (ε + δ) N Y N' X' := nearIso_iff.2 fun R c => by
  obtain ⟨U, u, s, n, x, y⟩ := Site.exists_large ((Site.eventually_subset c).and <| (eventually_on N).and <|
    (eventually_all.2 fun j => eventually_on (X j)).and (eventually_all.2 fun j => eventually_on (Y j)))
  obtain ⟨Q, Q', Θ, q, q', w⟩ := nearIso_iff.1 h U u
  refine ⟨Q, Q', Θ, by sites, by sites, w.mem, w.ne, w.iso, fun j => ?_⟩
  have : dist (Θ.relImage (Y j ⊓ Q)) (Θ.relImage (X j ⊓ Q)) ≤ dist (Y j) (X j) * rk Q := by
    grw [dist_eq_excess_add_excess, dist_eq_excess_add_excess, GaussianFoundations.exc_relImage_le₂, GaussianFoundations.exc_relImage_le₂, excess_self₃, Jets.excess_inf_of_le₅ inf_le_right, Jets.excess_inf_of_le₅ inf_le_right,
      excess_inf_eq_mul_rk₂ (y j) (x j) q, excess_inf_eq_mul_rk₂ (x j) (y j) q]; linarith
  have := rk_nonneg Q
  grw [dist_triangle _ (Θ.relImage (X j ⊓ Q)), ‹dist _ _ ≤ _›, w.near j, d, (On.indep_compl n q).rk_inf]; linarith

variable [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}

theorem nearIso_act [IsRich Ω] (h : NearIso v.const δ N X N' X') (x : ∀ j, v.field (X j)) (x' : ∀ j, v.field (X' j)) (g : J → G) :
    NearIso v.const δ N (fun j => v.act (g j) (X j)) N' fun j => v.act (g j) (X' j) := nearIso_iff.2 fun R c => by
  obtain ⟨Q, Q', Θ, o, o', w⟩ := nearIso_iff.1 h R c
  obtain ⟨q, q', t⟩ := w.mem
  refine ⟨_, _, _, o, o', w.mem, w.ne, w.iso, fun j => (w.near j).trans_eq' ?_⟩
  have a := v.field.inf (x j) (v.const_le q)
  rw [← (v.act (g j)).dist_eq (Class.relImage _ (v.const_le t) a) (v.field.inf (x' j) (v.const_le q'))]
  simp [PHom.map_relImage, PHom.map_inf, v.act_const, x, x', q, q', t, a, v.const_le q, v.const_le q', v.const_le t]

theorem Cell.exists_blocks (ψ : Cell G) {V : Set G} (n : V ∈ 𝓝 1) (d : 0 < δ) : ∃ s : Finset (Cell G × G),
    (∀ p ∈ s, p.1.IsBlock ∧ p.1 ≠ 0 ∧ p.1.supp ⊆ V ∧ p.1.about p.2 ≤ ψ) ∧ ψ.lower δ ≤ s.sup fun p => p.1.about p.2 := by
  classical
  obtain ⟨U, u, sub, c⟩ := local_compact_nhds (interior_mem_nhds.2 (inter_mem n (ψ.inside_lower (half_pos d)).eventually_translate))
  obtain ⟨f, -, small, one, le⟩ := (⊥ : SteinbergRankThree.Level G).exists_cutoff c (by rintro g m _ ⟨⟩; simpa) (subset_interior_iff_mem_nhdsSet.1 sub)
  obtain ⟨s, cover, h⟩ := (ψ.lower (δ / 2)).exists_boxes u (half_pos d)
  have block (α : s) : ∃ p : Cell G × G, (p.1.IsBlock ∧ p.1 ≠ 0 ∧ p.1.supp ⊆ V ∧ p.1.about p.2 ≤ ψ) ∧ α ≤ p.1.about p.2 := by
    obtain ⟨g, a, m, near⟩ := h α α.2
    obtain ⟨η, e, m⟩ := exists_add_mem m
    have p := Cell.pos m
    refine ⟨((fun i => a i + η) • cube f, g), ⟨⟨_, _, rfl⟩, Cell.ne_zero.2 ⟨1, fun i => (a i + η) / 2, (mem_scale_cube p).2 ⟨fun i => half_pos (p i), fun i => ?_⟩⟩,
      fun _ x => (small (supp_cube_subset f (supp_scale_subset _ _ x))).1, fun ⟨x, b⟩ i => ?_⟩, fun ⟨x, b⟩ i => ?_⟩
    · rw [one 1 (mem_of_mem_nhds u), mul_one]; exact half_lt_self (p i)
    · have ⟨q, l⟩ := (mem_scale_cube p).1 (mem_about.1 i)
      exact (small (subset_tsupport _ (right_ne_zero_of_mul ((q 0).trans (l 0)).ne'))).2.le (mem_translate.2 <| by
        simpa only [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right] using mem_of_le m q fun i => (l i).le.trans (mul_le_of_le_one_right (p i).le (le _)))
    · exact mem_about.2 ((mem_scale_cube p).2 ⟨Cell.pos i, fun j => by rw [one _ (near x b i).1]; linarith [(near x b i).2 j]⟩)
  choose p good big using block
  rw [lower_lower _ (half_pos d).le (half_pos d).le, add_halves] at cover
  exact ⟨univ.image p, forall_mem_image.2 fun α _ => good α, cover.trans (Finset.sup_le fun α m => le_sup_of_le (mem_image_of_mem p (mem_univ _)) (big ⟨α, m⟩))⟩

end SteinbergForms
