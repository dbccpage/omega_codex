import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Reduction

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass Frame)
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c]
  {ι κ : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι} {ψ φ χ : Z → ℝ} {ε : ℝ}

variable (c) in
structure Band extends Frame c where
  ψ : Z → ℝ
  profile : IsProfile ψ
  continuous : Continuous ψ
  mass_eq : mass ψ = k
  spare : ℕ ↪ Site
  spare_notMem_sites (n) : spare n ∉ toFrame.sites

namespace Band
variable (b : Band c) {J J' : L.Sub ι}

theorem indep_K (o : On b.sitesᶜ X) (φ) : Indep X (b.K φ) := (On.indep_compl (b.on_pack (c.on_K ..)) o).symm

theorem K_anti (p : IsProfile φ) (q : IsProfile χ) (l : φ ≤ χ) : b.K χ ≤ b.K φ := pack_mono (c.K_anti p q l _)

theorem rk_K (p : IsProfile φ) (l : φ ≤ b.ψ) : b.k * rk (b.K φ) = b.k - mass φ := rk_frame_K _ b.profile b.mass_eq p l

@[simp] theorem K_zero : b.K 0 = ⊤ := by simp [Frame.K, b.packing.packs.pack_top]

@[simp] theorem K_whole : b.K b.ψ = ⊥ :=
  rk_eq_zero.1 (mul_left_cancel₀ b.pos.ne' (by rw [b.rk_K b.profile le_rfl, b.mass_eq]; simp))

def Near (X J : L.Sub ι) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ ⦃σ φ χ⦄, Layer b.ψ δ σ φ χ →
  exc (J ⊓ (b.K φ).pow ι) (c.tr σ X ⊔ (b.K χ).pow ι) ≤ ε * mass (χ - φ)

variable {b}

theorem Near.inf (h : b.Near X J) (k : b.Near Y J') (x : Off b.toFrame X) (y : Off b.toFrame Y) : b.Near (X ⊓ Y) (J ⊓ J') := fun ε pos => by
  obtain ⟨δ, p, h⟩ := h _ (half_pos pos); obtain ⟨δ', p', k⟩ := k _ (half_pos pos)
  refine ⟨_, lt_min p p', fun σ φ χ l => ?_⟩
  rw [(c.tr σ).map_inf x.1 y.1, inf_sup_pow (b.indep_K (c.on_tr _ x.2) _) (b.indep_K (c.on_tr _ y.2) _), inf_inf_distrib_right]
  grw [excess_inf_inf, h (l.mono (by simp)), k (l.mono (by simp))]; linarith

theorem Near.comap (h : b.Near X J) (x : Off b.toFrame X) (g : Mat κ ι) : b.Near (X.comap g) (J.comap g) := fun ε pos =>
  (h ε pos).imp fun δ h => ⟨h.1, fun σ φ χ l => by
    rw [(c.tr σ).map_comap g x.1, ← comap_sup_pow (b.indep_K (c.on_tr _ x.2) _)]
    grw [pow_le_comap (Q := b.K φ) g, ← Lin.Sub.comap_inf, excess_comap_le₄, h.2 l]⟩

theorem Near.rk_inf_le (h : b.Near X J) (x : Off b.toFrame X) (p : IsProfile φ) (q : IsProfile χ) (l : φ ≤ χ) (k : χ ≤ b.ψ) :
    rk (J ⊓ (b.K φ).pow ι) - rk X * rk (b.K φ) ≤ rk (J ⊓ (b.K χ).pow ι) - rk X * rk (b.K χ) := by
  refine le_of_steps p q (.range_mono _ k (b.continuous.bddAbove_range_of_hasCompactSupport b.profile.3)) l
    (fun φ => rk (J ⊓ (b.K φ).pow ι) - rk X * rk (b.K φ)) fun ε pos => (h ε pos).imp fun δ h => ⟨h.1, fun σ α β s => ?_⟩
  have le := b.K_anti s.left s.right s.left_le
  have i := b.indep_K (c.on_tr σ x.2)
  have u := excess_inf_le₂ (J ⊓ (b.K α).pow ι) (c.tr σ X ⊔ (b.K β).pow ι) ((b.K α).pow ι)
  have v := excess_triangle₄ (J ⊓ (b.K α).pow ι) ((b.K β).pow ι ⊔ c.tr σ X ⊓ (b.K α).pow ι) ((b.K β).pow ι)
  grw [h.2 { s.toLayer with le := s.le.trans k }] at u
  rw [excess_eq_zero₂.2 (inf_le_right (a := J)), sup_comm, sup_inf_assoc_of_le _ (pow_mono le)] at u
  rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right (pow_mono (κ := ι) le), excess_of_ge₂ le_sup_left, rk_layer_pow (i _) (i _) le, rk_pow, (c.tr σ).rk_eq x.1] at v
  linarith

theorem Near.rk_le (h : b.Near X J) (x : Off b.toFrame X) : rk J ≤ rk X := by
  simpa using h.rk_inf_le x Rules.IsOpenProfile.zero.profile b.profile b.profile.1 le_rfl

variable (b)

theorem near_reduce (x : Good b.toFrame X) : b.Near X (reduce b.toFrame b.ψ X) := fun _ => reduce_layer _ b.profile b.mass_eq x

theorem rk_reduce (x : Good b.toFrame X) : rk (reduce b.toFrame b.ψ X) = rk X :=
  ((b.near_reduce x).rk_le x.1).antisymm (rk_le_reduce _ b.profile b.mass_eq x)

def reduction : PartialRankEmbedding (Good b.toFrame) L :=
  have eq {ι : Type} [Finite ι] {X J : L.Sub ι} (x : Good b.toFrame X) (n : b.Near X J) (l : reduce b.toFrame b.ψ X ≤ J) :=
    eq_of_le_of_rk_le l ((n.rk_le x.1).trans (b.rk_reduce x).ge)
  have inf {ι : Type} [Finite ι] {X Y : L.Sub ι} (x : Good b.toFrame X) (y : Good b.toFrame Y) :=
    have k := Class.inf _ x y
    eq k ((b.near_reduce x).inf (b.near_reduce y) x.1 y.1) (le_inf (by simpa using reduce_le_comap (ψ := b.ψ) (g := 1) _ k x)
      (by simpa using reduce_le_comap (ψ := b.ψ) (g := 1) _ k y))
  have comap {ι κ : Type} [Finite ι] [Finite κ] (g : Mat ι κ) {X} (x : Good b.toFrame X) :=
    eq (Class.comap _ x) ((b.near_reduce x).comap x.1 g) (reduce_le_comap _ (Class.comap _ x) x le_rfl)
  { toFun := reduce b.toFrame b.ψ
    map_inf := inf
    map_comap := comap
    rk_eq := b.rk_reduce
    map_map {ι κ} _ _ g X x := by
      have m := Class.map (f := g) _ x
      have z := (Good b.toFrame).bot (ι := κ)
      have k := b.rk_reduce (Class.inf _ x (Class.comap (f := g) _ z))
      rw [inf x (Class.comap _ z), comap g z, rk_eq_zero.1 ((b.rk_reduce z).trans rk_bot)] at k
      refine (eq_of_le_of_rk_le (Lin.Sub.map_le_iff.2 (reduce_le_comap _ x m (Lin.Sub.map_le_iff.1 le_rfl))) ?_).symm
      linarith [rk_exact g X, rk_exact g (reduce b.toFrame b.ψ X), b.rk_reduce x, b.rk_reduce m] }

def jets : PartialRankEmbedding (Good b.toFrame).closure L := b.reduction.closure

theorem jets_eq (x : Good b.toFrame X) : b.jets X = reduce b.toFrame b.ψ X := b.reduction.closure_apply x

theorem closure_good (x : Off b.toFrame X) : (Good b.toFrame).closure X := Class.closure_iff.2 fun ε pos => by
  let _ : MulAction Laurent.Sym (L.Sub ι) := { smul g X := perm g X, one_smul := perm_one, mul_smul := perm_mul }
  obtain ⟨Y, e, d⟩ := Class.closure_iff.1 x.1 ε pos
  obtain ⟨g, (f : perm g X = X), o⟩ := Laurent.Lies.exists_copy (x := X) (y := Y) x.2 (c.σ.countable.union b.countable) (on_univ Y)
  exact ⟨perm g Y, ⟨⟨Constants.ample_algebraic.1.perm g (c.alg_of_expr e), o⟩, Invariant.bdl_perm g (c.isBundle_of_expr e)⟩, by rwa [← f, Emb.dist_eq]⟩

theorem tendsto_jets {Y : ℕ → L.Sub ι} (y : ∀ n, Good b.toFrame (Y n)) (t : Tendsto Y atTop (𝓝 X)) :
    Tendsto (fun n => reduce b.toFrame b.ψ (Y n)) atTop (𝓝 (b.jets X)) := by
  have x := Class.closure_iff_seq.2 ⟨Y, y, t⟩
  rw [tendsto_iff_dist_tendsto_zero] at t ⊢
  exact t.congr fun n => by rw [← b.jets_eq (y n), b.jets.dist_eq (Class.le_closure _ (y n)) x]

theorem rk_jets_inf (x : Off b.toFrame X) (p : IsProfile φ) (l : φ ≤ b.ψ) : rk (b.jets X ⊓ (b.K φ).pow ι) = rk X * rk (b.K φ) := by
  obtain ⟨Y, y, t⟩ := Class.closure_iff_seq.1 (b.closure_good x)
  refine tendsto_nhds_unique ((continuous_rk.tendsto _).comp ((b.tendsto_jets y t).inf_nhds tendsto_const_nhds))
    ((((continuous_rk.tendsto _).comp t).mul_const _).congr fun n => ?_)
  have u := (b.near_reduce (y n)).rk_inf_le (y n).1 Rules.IsOpenProfile.zero.profile p p.1 l
  have v := (b.near_reduce (y n)).rk_inf_le (y n).1 p b.profile l le_rfl
  simp [b.rk_reduce (y n)] at u v ⊢; linarith

theorem perm_jets (x : Off b.toFrame X) {g : Equiv.Perm Site} (h : ∀ s ∈ b.sites, g s = s) : perm g (b.jets X) = b.jets (perm g X) := by
  obtain ⟨Y, y, t⟩ := Class.closure_iff_seq.1 (b.closure_good x)
  refine tendsto_nhds_unique (((perm g).continuous.tendsto _).comp (b.tendsto_jets y t))
    ((b.tendsto_jets (fun n => ?_) (((perm g).continuous.tendsto _).comp t)).congr fun n => (perm_reduce _ h).symm)
  refine ⟨⟨Constants.ample_algebraic.1.perm g (y n).1.1, ?_⟩, Invariant.bdl_perm g (y n).2⟩
  have := On.image (y n).1.2 g
  rwa [Set.image_compl_eq g.bijective, Site.image_of_fix h] at this

theorem jets_const (k : c.C X) (o : On b.sitesᶜ X) : b.jets X = X :=
  have x : Good b.toFrame X := ⟨⟨c.alg_of_const k, o⟩, c.C.bundle_of_constant k⟩
  (b.jets_eq x).trans (eq_of_le_of_rk_le (le_reduce _ k o) (b.rk_reduce x).le).symm

theorem near_jets (x : Off b.toFrame X) : b.Near X (b.jets X) := fun ε pos => by
  obtain ⟨Y, y, d⟩ := Class.closure_iff.1 (b.closure_good x) _ (mul_pos (half_pos pos) b.pos)
  refine (b.near_reduce y _ (half_pos pos)).imp fun δ h => ⟨h.1, fun σ φ χ l => ?_⟩
  have le := b.K_anti l.left l.right l.left_le
  have i := b.indep_K (c.on_tr σ x.2); have j := b.indep_K (c.on_tr σ y.1.2)
  have k := Class.inf _ x y.1
  have u : exc (b.jets X ⊓ (b.K φ).pow ι) ((b.K χ).pow ι ⊔ b.jets Y ⊓ (b.K φ).pow ι) ≤ exc X Y * (rk (b.K φ) - rk (b.K χ)) := by
    have e := b.jets.map_inf (b.closure_good x) (b.closure_good y.1)
    have r := rk_sup_add_inf (b.jets X ⊓ (b.K χ).pow ι) (b.jets (X ⊓ Y) ⊓ (b.K φ).pow ι)
    rw [inf_inf_inf_comm, inf_eq_right.2 (e.trans_le inf_le_left), inf_of_le_left (pow_mono (κ := ι) le), b.rk_jets_inf k l.right l.le,
      b.rk_jets_inf k l.left l.le', b.rk_jets_inf x l.right l.le] at r
    refine (excess_mono₃ le_rfl (sup_le_sup (inf_le_right (a := b.jets X)) (inf_le_inf_right _ (e.trans_le inf_le_right)))).trans ?_
    rw [excess_of_ge₂ (sup_le (inf_le_inf_left _ (pow_mono le)) (inf_le_inf_right _ (e.trans_le inf_le_left))), b.rk_jets_inf x l.left l.le', excess_eq_rank_sub_rank_inf₂]
    linarith
  have v : exc ((b.K χ).pow ι ⊔ b.jets Y ⊓ (b.K φ).pow ι) ((b.K χ).pow ι ⊔ c.tr σ Y ⊓ (b.K φ).pow ι) ≤ ε / 2 * mass (χ - φ) := by
    grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, ← sup_inf_assoc_of_le _ (pow_mono le), excess_inf_le₂, excess_eq_zero₂.2 (inf_le_right (a := b.jets Y))]
    simpa [sup_comm, b.jets_eq y] using h.2 l
  have w := exc_pow_sup_inf_pow (j φ) (j χ) (i φ) (i χ) le
  rw [(c.tr σ).exc_apply_apply y.1.1 x.1] at w
  refine (excess_mono₃ le_rfl (sup_le le_sup_right (le_sup_of_le_left (inf_le_left (b := (b.K φ).pow ι))))).trans <|
    ((excess_triangle₄ ..).trans (add_le_add u ((excess_triangle₄ ..).trans (add_le_add v w.le)))).trans ?_
  have := mul_le_mul_of_nonneg_right d.le (sub_nonneg.2 (rk_mono le))
  rw [mul_assoc, mul_sub (b.k : ℝ), b.rk_K l.left l.le', b.rk_K l.right l.le, dist_eq_excess_add_excess] at this
  rw [Rules.mass_sub l.right l.left]; linarith

end Band
end FormsAsCovers.Period.Pieces
