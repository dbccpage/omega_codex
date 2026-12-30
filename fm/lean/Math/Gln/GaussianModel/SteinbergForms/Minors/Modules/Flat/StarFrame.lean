import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.DiagonalSums
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles
import Gln.GaussianModel.SteinbergForms.Cycles.KernelPreservingMaps
import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.KernelDetermination

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Stars
open Variety (Below)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P J E : Type} [MulAction G P] [Fintype J] [Fintype E] {S : Variety Ω G P}
  {T T' M Z : Frame Ω G P} {L : J → Frame Ω G P} {α : J → Cell G} {ψ : Cell G} {ε : ℝ} {R : Set Site}

variable (S) in
class Tight : Prop where
  upper {T Z : Frame Ω G P} {ψ : Cell G} : S.Fits T ψ → S.Fits Z ψ → Disjoint T.sites Z.sites → (∀ a, S.bound * ψ.peak a < min (T.width a) (Z.width a)) →
    ∀ ε > 0, ∃ χ, ψ.Inside χ ∧ exc (T.D Z ψ) (T.D Z χ) ≤ ε
  tree {J : Type} [Fintype J] {T Z : Frame Ω G P} {L : J → Frame Ω G P} {ψ : Cell G} (j) : S.IsFamily (Option.elim' Z (Option.elim' T L)) → S.Small ψ →
    S.bound • ψ.peak ≤ (Option.elim' T L j).width → S.bound • ψ.peak ≤ Z.width → ∃ M ∈ S.frames, M.width = T.width + ∑ j, (L j).width ∧ Disjoint Z.sites M.sites ∧
      ∀ ε > 0, ∀ᶠ α in Filter.pi fun _ : J => G.thin, exc (Z.space ⊓ (T.space ⊓ spaces L)) ((Option.elim' T L j).D Z ψ ⊔ starRelations T L α) ≤
        (exc (Z.space ⊓ M.space) (M.D Z ψ) / M.unit + ε) * (T.unit * jets L α)

theorem same_D {I : Type} {U V : I → Frame Ω G P} (l : Z.sites ⊆ R) (i ψ) : Frame.Same U V R ((U i).D Z ψ) ((V i).D Z ψ) := by
  have a := On.mono Z.on_space l; have b (x ψ) := On.mono (Z.on_K x ψ) l
  unfold Frame.D Frame.box
  exact ((Frame.Same.term i .space).inf (.const a)).inf (.iInf fun x => .iInf fun A => .iInf fun _ => .iInf fun _ =>
    ((Frame.Same.term i (.K x A)).inf (.const a)).sup ((Frame.Same.term i .space).inf (.const (b ..))))

variable (S T L α) in
structure Inside (U : Frame Ω G P) (cells : Finset (Cell G)) (ε : ℝ) : Prop where
  le : U.space ≤ T.space ⊓ spaces L
  unit : U.unit = T.unit * jets L α
  rk_le : rk (U.space ⊓ starRelations T L α) ≤ ε * U.unit
  near (j x) : ∀ ψ ∈ cells, letI V := Option.elim' T L j; S.Fits V ψ →
    exc (U.K x ψ) (V.K x ψ ⊔ starRelations T L α) ≤ ε * U.unit ∧ exc (T.space ⊓ spaces L ⊓ V.K x ψ) (U.K x ψ ⊔ starRelations T L α) ≤ ε * U.unit

theorem on_star (h : ∀ j, (Option.elim' T L j).sites ⊆ R) (α) :
    On R (T.space ⊓ spaces L) ∧ On R (starRelations T L α) ∧ ∀ j x ψ, On R ((Option.elim' T L j).K x ψ) :=
  ⟨Class.inf _ (On.mono T.on_space (h none)) (Class.finsetInf _ fun j _ => On.mono (L j).on_space (h j)),
    Class.finsetSup _ fun j _ => on_D (h none) (h j), fun j _ _ => On.mono (Frame.on_K ..) (h j)⟩

theorem Inside.exists_move {U cells} (h : Inside S T L α U cells ε) {Q H} (r : Room R Q H) (sub : ∀ j, (Option.elim' T L j).sites ⊆ Q) :
    ∃ g, (U.move g).sites ⊆ H ∧ Inside S T L α (U.move g) cells ε := by
  obtain ⟨g, f, d⟩ := SteinbergRankThree.Near.exists_perm_into (r.countable.mono r.subset) U.countable r.infinite
  obtain ⟨t, z, k⟩ := on_star sub α
  refine ⟨g, d.trans (Set.union_subset r.subset le_rfl), ?_, h.unit, ?_, fun j x ψ => ?_⟩
  · exact On.fixed t f ▸ (perm g).mono h.le
  · rw [← On.fixed z f, Frame.move_space, ← Hom.map_inf, Emb.rk_eq]; exact h.rk_le
  rw [← On.fixed z f, ← On.fixed t f, ← On.fixed (k j x ψ) f]
  simpa only [Frame.move_K, ← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq, Frame.move_unit] using h.near j x ψ

variable [IsRich Ω]

theorem exists_pullback {θ : Ω.Map Unit Unit} {X} (e : θ.image X = M.space) :
    ∃ U, M.IsCopy U ∧ U.unit = M.unit ∧ U.space ≤ X ∧ θ.ker ⊓ U.space = ⊥ ∧ ∀ x ψ, θ.image (U.K x ψ) = M.K x ψ := by
  obtain ⟨N, -, le, bot, sup, -⟩ := (rich_top : (⊤ : SubField Ω).Rich).exists_compl_in (X := θ.ker) (N := X) auxiliaryOperator_top trivial
  rw [← sup, Lin.Map.image_sup, bot_unique (Lin.Map.image_le_iff.2 (inf_le_left (a := θ.ker))), bot_sup_eq] at e
  obtain ⟨Θ, rel⟩ : ∃ Θ : Ω.Sub (Unit ⊕ Unit), ∀ y x, Θ.Rel y x ↔ θ x = y ∧ x ∈ N := ⟨(θ.graph ⊓ N.comap .fst).relSymm, fun y x => by
    rw [rel_relSymm, ← Lin.Map.rel_graph]; simp [Lin.Sub.Rel]⟩
  obtain ⟨A, c, o⟩ := exists_on Θ
  obtain ⟨U, c, u, -, rfl, k⟩ := Frame.IsCopy.exists_image (T := M) (N := N) (Θ := Θ) ⟨by ext; rw [mem_map_fst, ← e]; simp [rel, and_comm],
    by ext; rw [mem_comap_inl]; simp [rel, eq_comm], by ext; rw [mem_map_snd]; simp [rel], by ext; rw [mem_comap_inr, ← bot]; simp [rel]⟩ c o
  refine ⟨U, c, u, le, bot, fun x ψ => ?_⟩
  rw [k, show Θ.relImage (M.K x ψ) = U.space ⊓ θ.preimage (M.K x ψ) by ext; simp [rel, and_comm], Lin.Map.image_inf_preimage, e]; simp

theorem exists_inside {F : S.Ground} {cells} (m : F.Merge T L α M cells (ε / 2)) (p : 0 < ε) : ∃ U, M.IsCopy U ∧ Inside S T L α U cells ε := by
  have pos := mul_pos m.pos M.unit_pos
  have c0 : 0 < rk m.C := (rk_nonneg _).lt_of_ne' (left_ne_zero_of_mul (m.rk_eq.trans_ne pos.ne'))
  obtain ⟨Q', l', c', o'⟩ := On.exists_countable m.off.2
  obtain ⟨Q, l, c, o⟩ := On.exists_countable m.off.1
  have n := Copying.rk_pos.1 m.pos; have d := (Set.subset_compl_iff_disjoint_left.1 l')
  obtain ⟨V, copy, unit, le, bot, K⟩ := exists_pullback (M := M.times m.C' n c' o' d) (m.onto.trans (inf_comm ..))
  obtain ⟨c, -, new⟩ := (rich_top : (⊤ : SubField Ω).Rich).exists_cancel auxiliaryOperator_top trivial (Copying.rk_pos.1 c0).bot_lt c (Class.bot _) o (V.countable.union (T.countable.union
    (Set.countable_iUnion fun j => (L j).countable)))
  obtain ⟨v, new⟩ := Set.disjoint_union_right.1 new
  rw [inf_assoc] at le
  obtain ⟨U, down, u, -, term⟩ := Frame.IsCopy.exists_down c ‹_› (le.trans inf_le_left) v
  obtain ⟨t, z, k⟩ := on_star (T := T) (L := L) (R := (Q ∪ c.new)ᶜ) (fun j => le_trans (by
    cases j; exacts [Set.subset_union_left, Set.subset_union_of_subset_right (Set.subset_iUnion (L · |>.sites) _) _])
      ((Set.subset_compl_iff_disjoint_right.1 l).union_left new).subset_compl_left) α
  have sub := Set.compl_subset_compl.2 (Set.subset_union_right (s := Q) (t := c.new))
  replace u : U.unit = rk m.C' * M.unit / rk m.C := by rw [u, unit, mul_comm]; rfl
  have key {A B} (a : A ≤ m.C ⊓ (T.space ⊓ spaces L)) (b : B ≤ m.C ⊓ (T.space ⊓ spaces L))
      (h : dist (m.θ.image A) (m.θ.image B) ≤ ε / 2 * (rk m.C' * M.unit)) : exc A (B ⊔ starRelations T L α) / rk m.C ≤ ε * U.unit := by
    have x : exc A (B ⊔ m.θ.ker) = exc (m.θ.image A) (m.θ.image B) := by rw [Cycle.excess_image_eq_rank_sub, Lin.Map.preimage_image, excess_eq_rank_sub_rank_inf₂]
    grw [excess_le_add_inf₂ a (B ⊔ m.θ.ker), x, excess_le_dist₂, h, inf_comm, sup_inf_assoc_of_le _ b, excess_sup_sup, inf_comm, ← inf_assoc, m.ker, u, excess_self₃]
    exact le_of_eq (by ring)
  have space : U.space = c.down V.space := term .space
  have o₁ := On.mono V.on_space v.subset_compl_left
  refine ⟨U, ((Frame.IsCopy.times ..).trans copy).trans down, ?_, by rw [u, ← m.rk_eq, mul_div_cancel_left₀ _ c0.ne'], ?_, fun j x ψ mem fit => ?_⟩
  · rw [space, ← c.down_off t]; exact c.down_mono (le.trans inf_le_right)
  · rw [space, ← c.down_off z, ← c.down_inf (by simp), c.rk_down_of_le (Class.inf _ o₁ (On.mono z sub)) (by simp)
      (by rw [Lin.Sub.pow_unit]; order), u, ← mul_div_assoc]
    simp only [rk_bot, mul_zero, sub_zero]; gcongr
    have := m.θ.rk_exact (V.space ⊓ starRelations T L α)
    rw [inf_right_comm, inf_comm _ m.θ.ker, bot, bot_inf_eq, rk_bot] at this
    linarith [m.ties, mul_pos p pos, rk_mono (m.θ.image_mono (inf_le_inf_right (starRelations T L α) (le.trans (inf_assoc ..).ge)))]
  have o₂ := On.mono (V.on_K x ψ) v.subset_compl_left; have l₂ := (V.K_le x ψ).trans le
  have near := m.kernels j x ψ mem fit
  rw [inf_comm m.C', ← Frame.times_K M m.C' n c' o' d, ← K, inf_assoc m.C] at near
  rw [show U.K x ψ = c.down (V.K x ψ) from term (.K x ψ)]
  constructor
  · rw [← c.down_off (Class.sup _ (k j x ψ) z), c.excess_down o₂ (On.mono (Class.sup _ (k ..) z) sub), rk_bot, sub_zero]
    exact (div_le_div_of_nonneg_right (excess_mono₃ inf_le_left (by order)) c0.le).trans (key l₂ inf_le_left ((dist_comm ..).trans_le near))
  have a := Class.inf _ t (k j x ψ)
  refine (excess_mono₃ (c.down_off a).ge (?_ : c.down (V.K x ψ ⊔ starRelations T L α) ≤ _)).trans ?_
  · rw [c.down_sup o₂ (On.mono z sub) (by rw [Lin.Sub.pow_unit]; order), c.down_off z]
  rw [c.excess_down (On.mono a sub) (Class.sup _ o₂ (On.mono z sub)), rk_bot, sub_zero]
  exact (div_le_div_of_nonneg_right (excess_mono₃ (by rw [Lin.Sub.pow_unit]; order) le_sup_left) c0.le).trans (key inf_le_left l₂ near)

theorem below_of_thin {I : Type} {l : Filter I} {U U' : I → Frame Ω G P} {u : ℝ} (pos : 0 < u) (m : T ∈ S.frames) (m' : T' ∈ S.frames)
    (c : ∀ j, T.IsCopy (U j) ∧ (U j).unit = u) (c' : ∀ j, T'.IsCopy (U' j) ∧ (U' j).unit = u) (sp : ∀ j, (U j).space = (U' j).space)
    (h : ∀ᶠ α in G.thin, Below l U U' α) (ψ) : Below l U U' ψ := by
  refine Below.of_small S.nhd_mem (fun ψ small ε e => ?_) ψ
  obtain ⟨W, f, -, d⟩ := S.exists_fits_off T'.countable small 0
  have w := W.unit_pos
  have e' : 0 < ε / 4 / u := by positivity
  obtain ⟨δ, p, low⟩ := ψ.exists_lower_area e'
  obtain ⟨χ, out, -, -, high⟩ := ψ.exists_outside univ_mem e'
  obtain ⟨α, boxes, a, b, ⟨a', b', margin'⟩, z, margin⟩ := ((Below.boxes sp h).and ((S.thin_fits m').and ((S.thin_fits f.mem).and
    ((Cell.tendsto_star_thin.eventually ((S.thin_fits m).and ((S.thin_fits f.mem).and out.margin_left))).and
      (Cell.thin_ne_zero.and (ψ.inside_lower p).margin_left))))).exists
  obtain ⟨η, q, large⟩ := α.exists_lower_area (half_pos (Cell.area_pos.2 z))
  have r : 0 < (α.lower η).area := by linarith [Cell.area_pos.2 z]
  obtain ⟨s, H⟩ := Variety.exists_boxes_copies d.symm α (mul_pos e' r)
  have t : 0 < ε / 4 * (W.unit * (α.lower η).area) := by positivity
  filter_upwards [(tendsto_finsetSum s fun p _ => boxes _ _ p.2.1 p.2.2 p.1.1).eventually (ge_mem_nhds (sum_const_zero.trans_lt t))] with j sum x
  obtain ⟨g, o, -⟩ := Frame.exists_moves ((U j).countable.union (U' j).countable) fun _ : Unit => W
  have ⟨o, o'⟩ := Set.disjoint_union_left.1 (o ()).symm
  have fits {T V φ} (f : S.Fits T φ) (c : T.IsCopy V) : S.full.Fits V φ := ⟨⟨T, f.mem, c⟩, f.small, f.wide.trans c.width.ge⟩
  have k := Frame.IsCopy.move W (g ())
  have h₁ := (Variety.excess_kernel_mul_le (fits f k) (fits a' (c j).1) (fits b' k) (fits a (c' j).1) (fits b k) o o' (sp j) (α.inside_lower q) margin' margin x).trans
    (H _ _ _ (c' j).1 k o' (sp j))
  have h₂ := (U j).exc_le x out.le; have h₃ := (U' j).exc_le x (ψ.inside_lower p).le
  rw [(c j).2] at h₂; rw [(c' j).2] at h₁ h₃
  have h₁ : exc ((U j).K x χ) ((U' j).K x (ψ.lower δ)) ≤ ε / 2 := le_of_mul_le_mul_right
    (h₁.trans ((add_le_add sum le_rfl).trans_eq (by rw [Frame.move_unit]; field_simp; ring))) (mul_pos w r)
  have h₂ := h₂.trans ((le_div_iff₀' (b := ε / 4) pos).1 (by linarith))
  have h₃ := h₃.trans ((le_div_iff₀' (b := ε / 4) pos).1 (by linarith))
  linarith [excess_triangle₄ ((U j).K x ψ) ((U j).K x χ) ((U' j).K x ψ), excess_triangle₄ ((U j).K x χ) ((U' j).K x (ψ.lower δ)) ((U' j).K x ψ)]

variable [S.Smooth]

theorem thin_inside (f : S.IsFamily (Option.elim' T L)) (m : M ∈ S.frames) (w : M.width = T.width + ∑ j, (L j).width) (cells) (p : 0 < ε) :
    ∀ᶠ α in Filter.pi fun _ : J => G.thin, ∃ U, M.IsCopy U ∧ Inside S T L α U cells ε :=
  (S.ground.thin_merge f f.mem m w cells (half_pos p)).mono fun _ h => exists_inside h.some p

theorem isCopy (m : M ∈ S.frames) (n : T ∈ S.frames) (w : T.width = M.width) : M.IsCopy T := by
  classical
  have (p : Finset (Cell G) × ℕ) := (thin_inside (T := T) (L := (Empty.elim ·)) ⟨Option.rec n nofun, Subsingleton.pairwise⟩ m (by simp [w]) p.1
    (Nat.one_div_pos_of_nat (n := p.2))).exists
  choose α U c h using this
  have unit (p) : (U p).unit = T.unit := by simpa [jets] using (h p).unit
  have space (p) := eq_of_le_of_rk_le ((h p).le.trans inf_le_left) (by simp [Frame.rk_space, unit, (c p).width, w])
  have near : ∀ᶠ α in G.thin, ∀ ε > 0, ∀ᶠ p in atTop, ∀ x, exc ((U p).K x α) (T.K x α) ≤ ε ∧ exc (T.K x α) ((U p).K x α) ≤ ε :=
    (S.thin_fits n).mono fun α f ε e => by
      obtain ⟨n, l⟩ := exists_nat_one_div_lt (div_pos e T.unit_pos)
      filter_upwards [eventually_ge_atTop ({α}, n)] with p k x
      have l := ((lt_div_iff₀ T.unit_pos).1 ((Nat.one_div_le_one_div k.2).trans_lt l)).le
      simpa [starRelations, spaces] using ((h p).near none x α (k.1 (by simp)) f).imp (le_trans · (unit p ▸ l)) (le_trans · (unit p ▸ l))
  have a := below_of_thin (U' := fun _ => T) T.unit_pos m n (fun p => ⟨c p, unit p⟩) (fun _ => ⟨.refl T, rfl⟩) space
    (near.mono fun _ h ε e => (h ε e).mono fun _ h x => (h x).1)
  have b := below_of_thin (U := fun _ => T) T.unit_pos n m (fun _ => ⟨.refl T, rfl⟩) (fun p => ⟨c p, unit p⟩) (space · |>.symm)
    (near.mono fun _ h ε e => (h ε e).mono fun _ h x => (h x).2)
  refine .of_near w fun s δ p => Exists.imp' U (fun p => And.intro (c p)) (Eventually.exists (f := atTop) (s.eventually_all.2 fun k _ => ?_))
  obtain ⟨x, ψ⟩ | _ | _ := k
  · exact ((a ψ _ (half_pos p)).and (b ψ _ (half_pos p))).mono fun _ h => (add_le_add (h.1 x) (h.2 x)).trans_eq (add_halves δ)
  all_goals simp [space, p.le]

end SteinbergForms.Minors.Modules
