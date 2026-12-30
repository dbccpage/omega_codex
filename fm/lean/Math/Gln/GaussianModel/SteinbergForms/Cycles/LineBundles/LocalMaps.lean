import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.SectionsOnRoots
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.KernelSections
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.StarJets
import Gln.GaussianModel.SteinbergForms.Descent.Classes.CountableSplittings

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι : Type} [MulAction G P] [Fintype ι] [DecidableEq ι] {S : Variety Ω G P} {F : S.Ground} {X : Stage G ι}
  {T T' N : Frame Ω G P} {ψ φ χ : Cell G} {U Z : Set Site} {R : X.Roots}

theorem mul_eq_zero_iff_le {K : Lin} {f g : Op K} : g * f = 0 ↔ f.range ≤ g.ker := by
  simp [DFunLike.ext_iff, SetLike.le_def, (Equiv.funUnique Unit K.M).forall_congr_left]

theorem image_K_le {g : Ω.Map Unit Unit} {Q} (f : S.Fits N φ) (f' : S.Fits T φ) (d : Disjoint N.sites (T.sites ∪ T'.sites)) (o : On N.sitesᶜ g.graph)
    (q : On (N.sites ∪ T.sites)ᶜ Q) (i : χ.Inside φ) (j : φ.Inside ψ) (h : g.image (Q ⊓ N.D T φ) ≤ N.D T' φ) (x) : g.image (Q ⊓ T.K x ψ) ≤ T'.K x χ := by
  obtain ⟨c, k⟩ := exists_quotRank_image_le f f' d i j
  simpa [excess_eq_zero₂.2 h, (exc_nonneg ..).ge_iff_eq'] using k o q x

variable (S) in
theorem exists_cells : ∃ D : Set (Cell G), D.Countable ∧ ∀ {T T' : Frame Ω G P} {A : P → Cell G → Ω.Sub Unit}, (∀ x, Antitone (A x)) →
    (∀ x (g : G) ψ, A (g • x) ψ = A x (ψ.about g)) →
    (∀ φ ∈ D, S.Fits T φ → S.Fits T φ.star → ∀ x χ ψ, χ.Inside φ → φ.Inside ψ → S.Fits T ψ → A x ψ ≤ T'.K x χ) → ∀ x ψ, S.Fits T ψ → A x ψ ≤ T'.K x ψ := by
  obtain ⟨D, c, h⟩ := Cell.exists_countable (G := G)
  refine ⟨D, c, fun {T T' A} anti smul k x ψ f => ?_⟩
  obtain ⟨m, -, w⟩ := f
  induction ψ using about_induction (inter_mem S.nhd_mem (inv_mem_nhds_one _ S.nhd_mem)) with
  | sup ψ φ a b =>
    have := S.bound_pos
    exact (le_inf ((anti x le_sup_left).trans (a (by grw [← w, ← le_sup_left (a := ψ)])))
      ((anti x le_sup_right).trans (b (by grw [← w, ← le_sup_right (b := φ)])))).trans (T'.K_sup ..).ge
  | h ψ g s =>
    rw [← smul, ← T'.K_smul]
    refine ge_of_tendsto (x := 𝓝[>] 0) ((T'.tendsto_K_lower _ ψ).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun δ p => ?_)
    obtain ⟨η, p, i⟩ := (ψ.inside_lower p).exists_between
    obtain ⟨θ, q, j⟩ := (ψ.inside_lower p).exists_between
    obtain ⟨φ, n, lo, hi⟩ := h _ _ j
    have l := hi.trans (ψ.lower_le_self θ)
    have f : S.Fits T ψ := ⟨m, fun _ h => (s h).1, by simpa using w⟩
    replace s := (Cell.supp_subset l).trans s
    replace w : S.bound • φ.peak ≤ T.width := by have := S.bound_pos; grw [l, ← w, Cell.peak_about]
    exact k φ n ⟨m, fun _ h => (s h).1, w⟩ ⟨m, by rw [φ.supp_star_eq, Set.inv_subset]; exact fun _ h => (s h).2, by simpa⟩ _ _ _ (i.mono le_rfl lo)
      ((ψ.inside_lower q).mono hi le_rfl) f

theorem exists_spare (u : U.Countable) : ∃ Z : Set Site, Z.Countable ∧ Z.Infinite ∧ Disjoint U Z :=
  have ⟨Z, h, _⟩ := exists_spares (W := fun _ : Unit => ∅) (by simp) Subsingleton.pairwise u (by simp)
  ⟨Z (), (h ()).2.2.1, by simpa using (h ()).2.1, (h ()).2.2.2⟩

namespace Stage.Over
variable (O : X.Over F) (𝒜 : R.Forms)

theorem exists_test (n : N ∈ F.frames) (z : Z.Infinite) (d : Disjoint Z N.sites) (j ψ) :
    ∃ π : Op X.Big, X.field π.graph ∧ On (N.sites ∪ Z) π.graph ∧ π.ker = O.kernel j N ψ := by
  obtain ⟨C, c, i⟩ := X.rich_field.exists_isCompl (le_baseConstantPart (O.field_kernel n j ψ))
  obtain ⟨f, k, -, m⟩ := exists_mat_eq X.rich_field Set.countable_empty (O.field_kernel n j ψ) c (by simp) (by simp) (rk_add_of_isCompl i)
  obtain ⟨W, w, o⟩ := exists_on (f () ()).graph
  obtain ⟨g, e, l⟩ := exists_perm_into N.countable w (d.sdiff_eq_left.symm ▸ z)
  exact ⟨g • f () (), by simp [m], by simpa using On.mono (On.image o g) l, by rw [Op.ker_smul, ← ker_mat_unit, k, On.fixed (O.on_kernel n ..) e]⟩

@[simps toForms emb kernel] def formsOn : FormsOn X.Big ι F := ⟨𝒜.toForms, O.emb.toPartialFieldEmb _, 𝒜.const_eq.trans O.const.symm, O.kernel⟩

theorem nonempty_sections {a : Type} [Fintype a] (L : a → 𝒜.Line) (M : a → Tuple Ω G P ι) (u : U.Countable) (h : ∀ p, 𝒜.IsLine (L p) ∧ 𝒜.sites (L p) ⊆ U)
    (m : ∀ p i, (M p).frame i ∈ F.frames ∧ Disjoint U ((M p).frame i).sites ∧ ∀ s, ((M p).frame i).width s = 𝒜.width (L p) (i, s)) (tests : Set _)
    (c : tests.Countable) : Nonempty ((O.formsOn 𝒜).Sections U L M tests) := by
  have all := u.union (Set.countable_iUnion (M · |>.countable))
  obtain ⟨w, pos, le⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun p => eventually_all.2 fun j => eventually_all.2 fun k =>
    eventually_ge_atTop (((M p).frame j).width k))).exists
  obtain ⟨N, n, wn, dn⟩ := F.exists_frame_off all (Width.pos_const.2 pos)
  obtain ⟨Z, z, inf, dz⟩ := exists_spare (all.union N.countable)
  simp only [Set.disjoint_union_right, Set.disjoint_union_left, Set.disjoint_iUnion_right, Set.disjoint_iUnion_left] at dn dz
  obtain ⟨⟨dn, dn'⟩, ⟨dz, dz'⟩, dz''⟩ := And.intro dn dz
  obtain ⟨D, d, dense⟩ := exists_cells S
  let I := {t ∈ tests | t.1 ∈ F.frames ∧ t.1.sites ⊆ U} ∪ (fun φ => (N, φ.star)) '' D
  have : Countable I := ((c.mono (Set.sep_subset ..)).union (d.image _)).to_subtype
  have hI (t : I) : t.1.1 ∈ F.frames ∧ t.1.1.sites ⊆ U ∪ N.sites := by obtain ⟨_, h | ⟨_, _, rfl⟩⟩ := t; exacts [h.2.imp_right (·.trans (by simp)), ⟨n, by simp⟩]
  choose π field on ker using fun t : ι × I => O.exists_test (hI t.2).1 inf (by sites [(hI t.2).2]) t.1 t.2.1.2
  obtain ⟨s⟩ := 𝒜.nonempty_maps L (M := fun p => O.root (m p · |>.1)) ((u.union N.countable).union z) (fun p => ⟨(h p).1, by sites [(h p).2]⟩)
    (fun p => ((Set.disjoint_iUnion_right.2 (m p · |>.2.1)).union_left (dn' p)).union_left (dz' p).symm) (fun p j => (m p j).2.2)
    fun t => ⟨field t, On.mono (on t) (Set.union_subset_union_left _ (hI t.2).2)⟩
  have back {κ} [Finite κ] {A : X.Big.Sub κ} (h : X.const A) : ∃ B, F.const B ∧ O.emb B = A := by rwa [← O.const] at h
  choose coeff cc ec using fun p => back (s.const_coeff p).1
  choose map em using fun p q f => (exists_push _ (back (s.const p q f)).choose_spec.2).imp fun _ => And.right
  have up {p q f} (h : f ∈ (O.formsOn 𝒜).between U L p q) : f ∈ 𝒜.between (U ∪ N.sites ∪ Z) L p q := ⟨h.1, On.inl (On.inl h.2)⟩
  have oc (p) : On (U ∪ N.sites ∪ Z ∪ (M p).sites)ᶜ (coeff p) := (O.emb.on_iff ..).1 (ec p ▸ (s.const_coeff p).2)
  have off {p q V} (l : V ⊆ U ∪ N.sites) (d : Disjoint V (𝒜.sites (L p) ∪ 𝒜.sites (L q))) (f) (m : f ∈ (O.formsOn 𝒜).between U L p q)
      (o : On Vᶜ f.graph) : On Vᶜ (map p q f).graph := by
    simpa [← em] using s.off (l.trans Set.subset_union_left) d f (up m) o
  refine ⟨s.scale, coeff, map, s.scale_pos, fun p => ⟨cc p, by sites [oc p]⟩, fun p => by simpa [← ec] using s.rk_coeff p,
    fun p => O.emb.toEmb.eq_iff.1 (by simpa [← em, ← ec] using s.range_one p), fun f _ => O.const_iff.1 (by simpa [← em] using s.const _ _ f),
    fun l => off (l.trans Set.subset_union_left), fun f m g n => push_injective O.emb (by simpa [em] using s.map_add f (up m) g (up n)),
    fun f m g n => push_injective O.emb (by simpa [em] using s.map_mul f (up m) g (up n)), fun {p c f} k o e => ?_, fun p q f k => ?_,
    fun {p q} f k j x ψ fit y i => ?_, fun {p q} f k j ψ T t i l f₁ f₂ => ?_⟩
  · obtain rfl : push O.emb c = f := Op.graph_inj.1 (by simpa using e.symm)
    exact push_injective O.emb (by
      simpa [em] using s.map_const (c := push O.emb c) (by simpa [O.const_iff]) 
        (by rw [graph_push, SitedFieldEmbedding.on_iff]; exact On.mono o (Set.sdiff_subset_sdiff_left (by sites))))
  · rw [image_eq, ← marking₂, ← matrixRank_map_push O.emb]; refine .trans ?_ (s.rk_eq p q f fun i j => up (k i j)); congr 1; ext1; exact em ..
  · by_cases zero : f = 0
    · have := s.map_add f (up k) f (up k)
      rw [zero, add_zero, left_eq_add, ← em, map_eq_zero_iff _ (push_injective _)] at this
      rw [zero, this]; exact zero_mem _
    obtain ⟨Q, oq, eq, -⟩ := (M p).exists_rest j
    have wide : ((M p).frame j).width ≤ ((M q).frame j).width := fun r => by rw [(m p j).2.2, (m q j).2.2]; exact (𝒜.width_le k.1 zero).2.2 _
    have sp := (M p).subset_sites j; have sq := (M q).subset_sites j; have := dn' p; have := dn' q
    refine dense (T' := (M q).frame j) (A := fun x ψ => (mat (row fun _ : Unit => map p q f)).image (coeff p ⊓ Q ⊓ ((M p).frame j).K x ψ))
      (fun _ _ _ _ => by dsimp only; gcongr) (by simp [Frame.K_smul]) (fun φ d f₁ f₂ x χ ψ i₁ i₂ _ => ?_) x ψ fit
      (Lin.Map.mem_image.2 ⟨y, ⟨⟨i.1.1, (eq.le i.1.2).1⟩, i.2⟩, by simp [Function.comp_def]⟩)
    refine image_K_le (f₁.of_width_le (F.subset n) (wn ▸ le p j)) f₁ (by sites)
      (hasMap_mat (f := row fun _ : Unit => map p q f) fun _ _ => off (by simp) (by sites [(h p).2, (h q).2]) f k (On.compl k.2 dn)) (by sites [oc p]) i₁ i₂ ?_ x
    let t : ι × I := (j, ⟨_, .inr ⟨φ, d, rfl⟩⟩)
    have o : On (N.sites ∪ Z) (π t).graph := on t
    have := s.keeps (k := t) (by sites [(h p).2, (h q).2]) f (up k) (commute o (On.mono k.2 (by sites)))
    rw [ker, O.Γ_kernel _ n (dn' p).symm f₂ (f₂.of_width_le (F.subset n) (wn ▸ le p j)),
      O.Γ_kernel _ n (dn' q).symm (f₂.of_width_le (F.subset (m q j).1) wide) (f₂.of_width_le (F.subset n) (wn ▸ le p j)), ← em, ← ec, root_space] at this
    rw [← O.emb.toEmb.le_iff, Hom.map_image, onMap_mat]
    refine le_trans (Lin.Map.image_mono _ ?_) (this.trans (by simp))
    simp only [← Hom.map_inf, Frame.D_star, eq]; exact O.emb.mono (by have := N.D_le_right ((M p).frame j) φ; order)
  let r : ι × I := (j, ⟨_, .inl ⟨i, t, l.trans Set.sdiff_subset⟩⟩)
  have := s.test (k := r) (On.mono (on r) (by dsimp only [r]; sites [(h q).2, show T.sites ⊆ U \ 𝒜.sites (L q) from l])) f (up k)
  rw [mul_eq_zero_iff_le, ker, O.Γ_kernel _ t (Set.disjoint_iUnion_left.2 fun j => (m q j).2.1.symm.mono_right (l.trans Set.sdiff_subset)) f₂ f₁] at this
  have e := s.map_mul f (up k) 1 ⟨𝒜.const_mem (h q).1 op_one op_one, op_one⟩
  rw [one_mul] at e
  replace e := (congrArg Op.range e).trans_le (Op.range_mul_le.trans ((s.range_one q).trans_le inf_le_right))
  exact this.trans (by simp [← em] at e ⊢; exact fun _ => e)

theorem tied : (O.formsOn 𝒜).Tied where
  sections := O.nonempty_sections 𝒜
  spans {L T ψ M} j l t d m f f' ε p := by
    obtain ⟨Z, z, inf, dz⟩ := exists_spare (T.countable.union ((𝒜.countable L).union M.countable))
    obtain ⟨π, a, o, k⟩ := O.exists_test t inf (by sites) j ψ
    change Disjoint _ (𝒜.sites L ∪ _) at d
    have := 𝒜.exists_spans (M := O.root (m · |>.1)) l (T.countable.union z) (by rw [root_sites]; sites) (m · |>.2) a o p
    simpa only [mul_eq_zero_iff_le, k, O.Γ_kernel (m · |>.1) t (by sites) f' f, Emb.rk_eq] using! this
  on_kernel j _ ψ t := O.on_kernel t j ψ
  kernel_le j _ ψ t := O.kernel_le t j ψ
  excess_kernel j _ _ t := O.excess_kernel t j

end Stage.Over
end SteinbergForms.Twigs
