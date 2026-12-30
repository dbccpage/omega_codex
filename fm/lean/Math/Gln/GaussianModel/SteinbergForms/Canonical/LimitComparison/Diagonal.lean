import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.SmallFibres

noncomputable section
namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree.Constants (Enlargement)
variable {L k E Ω : Lin} [World L] [Tensor k] [Complete k] [Tensor E] [Tensor Ω] [ValuedField Ω] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z}
  {𝓔 : Enlargement N k E} {ξ : PartialFieldEmb N.field k}

theorem IsDiagonal.both {x : SitedFieldEmbedding E Ω} (h : IsDiagonal 𝓔 ξ x) {g : SitedFieldEmbedding E E} {a : SitedFieldEmbedding k k} {z} (const : g.comp 𝓔.const = 𝓔.const.comp a)
    (old : ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, N.field A → g (𝓔.old A) = 𝓔.old (N.act z A) ∧ a (ξ A) = ξ (N.act z A)) : IsDiagonal 𝓔 ξ (x.comp g) := by
  have c {ι : Type} [Finite ι] (Y : k.Sub ι) : g (𝓔.const Y) = 𝓔.const (a Y) := congr($const Y)
  exact ⟨fun θ p _ _ _ _ f Y => by simpa only [SitedFieldEmbedding.comp_apply, c, ← Hom.map_map, Emb.rk_eq] using h.1 p f (a Y),
    fun m => by simpa only [SitedFieldEmbedding.comp_apply, c, old m] using h.2 (N.act.mem z m)⟩

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ}

theorem IsDiagonal.tendsto_one [Countable I] {W : ValuedProd 𝒰 K M} {b : ∀ i, SitedFieldEmbedding E (K i)} {w : I → Z} {x y : SitedFieldEmbedding E W.K} (h : IsDiagonal 𝓔 ξ x) (h' : IsDiagonal 𝓔 ξ y)
    (zero : ∀ i, Z.pos (w i) = 0) (e : ∀ {ι : Type} [Finite ι] (B : E.Sub ι), x B = W.lim (b · B) ∧ y B = W.lim fun i => b i (𝓔.act (w i) B)) : Tendsto w 𝒰 (𝓝 1) := by
  obtain ⟨z, m, t : Tendsto w 𝒰 _⟩ := (Z.isCompact_preimage_pos (isCompact_singleton (x := 0))).ultrafilter_le_nhds' (𝒰.map w) (Filter.univ_mem' (f := (𝒰 : Filter I)) zero)
  refine (N.faithful z m fun ι _ A a => ?_) ▸ t
  have lim (B : E.Sub ι) : y B = x (𝓔.act z B) := by
    rw [(e _).2, (e _).1]
    exact (W.lim_eq_of_tendsto (by simpa using tendsto_iff_dist_tendsto_zero.1 (((𝓔.act.continuous B).tendsto z).comp t)))
  obtain ⟨j, r⟩ := Valuations.exists_residue h.1
  have := h'.2 a
  rw [lim, lim, 𝓔.act_original _ a, 𝓔.act_const, h.2 (N.act.mem z a)] at this
  rw [← dist_eq_zero, ← ξ.dist_eq (N.act.mem z a) a, dist_eq_zero]
  exact j.eq_iff.1 ((r _).symm.trans (this.trans (r _)))

theorem exists_emb_lim {J : Type} [Countable I] [Countable J] {𝒲 : Ultrafilter J} {W : ValuedProd 𝒰 K M} {b : ∀ i, SitedFieldEmbedding E (K i)} {x : SitedFieldEmbedding E W.K}
    (e : ∀ {ι : Type} [Finite ι] (B : E.Sub ι), x B = W.lim (b · B)) {π : J → I} (t : Tendsto π 𝒲 𝒰) {c : ℝ} (p : 0 < c) (V : ValuedProd 𝒲 (K <| π ·) (fun i => c * M (π i))) :
    ∃ y : SitedFieldEmbedding E V.K, ∀ {ι : Type} [Finite ι] (B : E.Sub ι), y B = V.lim (fun i => b (π i) B) ∧
      ∀ {κ : Type} [Finite κ] (f : Mat ι κ), ∀ θ > 0, test θ f (y B) = test (θ * c) f (x B) := by
  let y := V.point.comp (SitedFieldEmbedding.ulim 𝒲 fun i => b (π i)).toPoint
  have lim {ι : Type} [Finite ι] (B : E.Sub ι) : y B = V.lim fun i => b (π i) B := by simp [y, ValuedLimit.lim]
  have same {ι κ : Type} [Finite ι] [Finite κ] (B) (f : Mat ι κ) (θ) (z : 0 < θ) : test θ f (y B) = test (θ * c) f (x B) := by
    rw [lim, e]; exact tendsto_nhds_unique (V.tendsto_test f _ z) (by simpa only [Function.comp_def, mul_assoc] using! (W.tendsto_test f (b · B) (mul_pos z p)).comp t)
  refine ⟨y.toSitedFieldEmbedding fun ι _ A B => ?_, fun B => ⟨lim B, same B⟩⟩
  have := tendsto_nhds_unique (((tendsto_test_atTop (.fst + .snd) (x (A.prod B))).comp (tendsto_id.atTop_mul_const p)).congr'
    ((eventually_gt_atTop 0).mono fun θ z => (same _ _ θ z).symm)) (tendsto_test_atTop ..)
  rw [← Hom.map_map, Emb.rk_eq] at this; simpa [← Lin.Sub.sup_eq_map] using this.le

end SteinbergForms.Sheets
