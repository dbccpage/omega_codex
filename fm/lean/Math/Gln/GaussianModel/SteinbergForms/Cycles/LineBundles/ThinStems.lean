import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.GenericSectionLengths

noncomputable section
namespace SteinbergForms.Twigs.Stage
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {G : DimGroup} {ι α a b : Type} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b] {X : Stage G ι} {M T : X.Root} {β : ℕ → ι → Cell G}
  {U V : Set Site}

set_option linter.unusedSectionVars false

theorem rich_const (X : Stage G ι) : X.const.Rich := .uprod (X.vars · |>.rich)

theorem rich_field (X : Stage G ι) : X.field.Rich := .uprod (X.vars · |>.rich_field)

theorem exists_ranks (X : Stage G ι) [Countable α] {r : α → ℝ} (u : U.Countable) (p : ∀ k, r k ∈ Set.Icc 0 1) :
    ∃ W : Set Site, W.Countable ∧ Disjoint W U ∧ ∃ c : α → X.Big.Sub Unit, ∀ k, (X.const (c k) ∧ On W (c k)) ∧ rk (c k) = r k := by
  choose c m o e using fun k => exists_rk_off (a := Unit) X.rich_const u (p k).1 (by simpa using (p k).2)
  obtain ⟨W, l, w, o⟩ := On.exists_countable_family o
  exact ⟨W, w, by sites, c, fun k => ⟨⟨m k, o k⟩, e k⟩⟩

theorem exists_reps [Countable α] {f : α → Matrix a b (Op X.Big)} (m : ∀ k p q, X.field (f k p q).graph) (o : ∀ k p q, On Vᶜ (f k p q).graph) (v : V.Countable) :
    ∃ U : Set Site, U.Countable ∧ Disjoint V U ∧ ∃ g : α → ∀ i, Matrix a b (Op (X.E i)), (limMat X.𝒰 <| g ·) = f ∧
      ∀ k i p q, (X.vars i).field (g k i p q).graph ∧ On U (g k i p q).graph := by
  choose y e h using fun k p q => exists_limOp (X.vars · |>.rich_field) (m k p q) v (o k p q)
  choose U l u o using fun k p q i => On.exists_countable (h k p q i).2
  exact ⟨⋃ (k) (p) (q) (i), U k p q i, by simp [u], by simpa [Set.subset_compl_iff_disjoint_left] using l, fun k i => .of (y k · · i), by ext : 2; exact e ..,
    fun k i p q => ⟨(h k p q i).1, On.mono (o k p q i) fun s m => by simp only [Set.mem_iUnion]; exact ⟨k, p, q, i, m⟩⟩⟩

theorem Root.eventually_off (M : X.Root) {A : X.Seq b} (u : U.Countable) (d : Disjoint M.sites U) (o : ∀ i, On U (A i)) : ∀ᶠ β in X.thin,
    ∀ V : Set Site, V.Countable → Disjoint V (M.sites ∪ U) → ∃ B, M.Jets β B A ∧ ulim X.𝒰 B = M.Γ (ulim X.𝒰 A) ∧ ∀ i, On Vᶜ (B i) := by
  have q := on_ultralimit (𝒰 := X.𝒰) (.of_forall o)
  obtain ⟨z, _, c, e⟩ := SubField.uprod_apply.1 (M.const_Γ (On.compl q d))
  filter_upwards [M.eventually_jets (fun i => On.compl (o i) d) c e.le] with β ⟨B, _, j, l⟩ V v k
  obtain ⟨Z, z, n⟩ := Site.exists_large (eventually_countable_forall.2 fun i => eventually_on (B i))
  obtain ⟨g, f, k⟩ := exists_perm_disjoint (M.countable.union u) z v k
  have m (i) : (M.tuple i).move g = M.tuple i := congr($(M.move_eq fun s m => f s (.inl m)).tuple i)
  exact ⟨fun i => perm g (B i), ⟨by simp [j.const], fun i => by rw [← m]; simpa only [Lax.map_pow, Tuple.move_space] using (perm g).mono (j.le i),
    j.tendsto.congr fun i => by rw [← Vars.share_move _ _ g, m, On.fixed (On.inr (o i)) f]⟩, by simpa [l, e] using On.fixed (M.on_Γ q) f,
    fun i => On.compl (On.image (n i) g) k⟩

theorem Pad.Gives.mono {P : X.Pad} {ξ} {x : Matrix a b _} (h : P.Gives U ξ x) (l : V ⊆ U) : P.Gives V ξ x :=
  ⟨h.const, fun _ _ _ => On.mono (h.off ..) (by simpa), h.le, h.eq⟩

theorem Pad.sum_mem_ker (P : X.Pad) {i} {f : Matrix a b (Op (X.E i))} (o : ∀ p q, On P.sitesᶜ (f p q).graph) {z : b → Fin (P.n i) → (X.E i).M}
    (m : ∀ q r, (fun _ => z q r) ∈ P.space i) :
    (fun q => ∑ r, (P.chart i).exists_index.choose r (z q r)) ∈ (mat f).ker ↔ ∀ r, (z · r) ∈ (mat f).ker ⊔ (P.ker i).pow b := by
  obtain ⟨e, h⟩ := (P.chart i).exists_index.choose_spec
  have k {Z : (X.E i).Sub Unit} (z : On P.sites Z) := (On.indep_compl z (hasMap_mat o)).symm
  replace h (p) := h (fun r => mat f (z · r) p) (mem_pow.2 fun r =>
    mem_pow.1 (image_pow_le (k (P.on_space i)) (Lin.Map.mem_image.2 ⟨_, mem_pow.2 (m · r), rfl⟩)) p)
  have c (r p q t) := congr($((commute (On.mono ((P.ev i).on (e.le ⟨r, rfl⟩)) (P.subset i)) (o p q)).eq) t)
  simp only [Op.mul_apply] at c
  rw [← preimage_sup_pow (k (P.on_ker i)) .bot_left]
  simpa [funext_iff, c, sum_comm (s := univ (α := b)), forall_comm (α := a)] using forall_congr' h

theorem Pad.Gives.mul_eq_zero {κ : Type} [Fintype κ] {P : X.Pad} {ξ} {x : Matrix b κ (Op X.Big)} {f : ∀ i, Matrix a b (Op (X.E i))} (h : P.Gives U ξ x)
    (o : ∀ i p q, On P.sitesᶜ (f i p q).graph) (t : Tendsto (fun i => exc (mat (ξ i)).range (((mat (f i)).ker ⊔ (P.ker i).pow b).left _)) X.𝒰 (𝓝 0)) :
    limMat X.𝒰 f * x = 0 := by
  have e (i) : (mat (f i * P.read (ξ i))).ker = (mat (ξ i)).preimage (((mat (f i)).ker ⊔ (P.ker i).pow b).left _) := by
    ext v
    have := P.sum_mem_ker (o i) (z := fun q r => mat (ξ i) v (q, r)) fun q r => mem_pow.1 (h.le i (Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩)) _
    simpa [mat_mul, Pad.read, sum_comm (s := univ (α := κ))] using this
  rw [← matrixRank_eq_zero_iff, ← h.eq, ← limMat_mul]
  exact tendsto_nhds_unique (tendsto_matrixRank_limMat _) (by simpa only [marking₂, Lin.Map.rk_image, e, excess_preimage₃] using t)

namespace Star

structure IsThinStemStar (t : X.Star ι) (M : X.Root) (β : ℕ → ι → Cell G) : Prop where
  factor (j) : (t.leaf j).factor = j
  wide (j) : (t.leaf j).width = M.width j
  frame (j i) : ((t.leaf j).twig i).frame = (M.tuple i).frame j
  cell (j i) : ((t.leaf j).twig i).cell = β i j

theorem exists_of (M : X.Root) {p : _ → Prop} (h : ∀ᶠ β in X.thin, p β) (u : U.Countable) (d : Disjoint U M.sites) :
    ∃ β, p β ∧ ∃ t : X.Star ι, t.IsThinStemStar M β ∧ Disjoint U t.pad.sites := by
  obtain ⟨β, f, h⟩ := ((X.frequently_thin fun i => (eventually_pi fun j => X.eventually_fine i ((M.tuple i).frame j).width_pos).frequently).and_eventually h).exists
  obtain ⟨t, k, o⟩ := exists_leaves id (w := M.width) (W := fun j => ⋃ i, ((M.tuple i).frame j).sites) (fun j i => M.mem i j) (fun j i => f i j)
    (by simp [M.width_eq]) (fun _ i => Set.subset_iUnion_of_subset i le_rfl) (fun _ => Set.countable_iUnion fun _ => Frame.countable _)
    (fun _ _ n => by simpa using fun i k => M.apart k i n) u fun j => d.mono_right (Set.iUnion_subset fun i => (Tuple.subset_sites ..).trans (M.subset i))
  exact ⟨β, h, ⟨t, k⟩, ⟨fun j => (o j).2.1, fun j => (o j).2.2.1, fun j i => ((o j).2.2.2 i).1, fun j i => ((o j).2.2.2 i).2⟩, by simp [o]⟩

namespace IsThinStemStar
variable {t : X.Star ι} (h : t.IsThinStemStar M β)
include h

theorem space (i) : t.pad.space i = (M.tuple i).space := by simp only [Pad.prod_space, Leaf.space_eq, h.frame]; rfl

theorem ker (i) : t.pad.ker i = (X.vars i).K (M.tuple i) (β i) := by simp only [Pad.prod_ker, Leaf.ker_eq, h.frame, h.cell, h.factor]; rfl

theorem relations_eq_thinStems (i) : t.starSequenceRelations T i = knots (M.tuple i) (T.tuple i).frame (β i · |>.star) id := by
  simp only [Star.starSequenceRelations, starSequenceFrame, h.frame, h.cell, h.factor]; exact sup_congr rfl fun _ _ => (Frame.D_star ..).symm

theorem width : t.width = M.width := by simp only [Star.width, h.factor, h.wide, univ_sum_single]

theorem size (i) : ∏ j, (t.starSequenceFrame i j).size = (M.tuple i).unit * areas (β i) := by simp only [FrameWithGenericSections.size, starSequenceFrame, h.frame, h.cell, prod_mul_distrib]; rfl

theorem pos (i) : 0 < areas (β i) := prod_pos fun j _ => h.cell j i ▸ Cell.area_pos.2 (Leaf.ne_zero _ _)

theorem tendsto : Tendsto (fun i => t.pad.n i * areas (β i)) X.𝒰 (𝓝 (1 / M.unit)) :=
  (t.tendsto_size.div M.tendsto_unit M.unit_pos.ne').congr fun i => by have := (M.tuple i).unit_pos; rw [Pi.div_apply, h.size]; field_simp

theorem tendsto_excess₂ {A B : X.Seq b} (j : M.Jets β B A) : Tendsto (fun i => t.pad.n i * exc (B i) (A i ⊔ (t.pad.ker i).pow b)) X.𝒰 (𝓝 0) :=
  (mul_zero (1 / M.unit) ▸ h.tendsto.mul j.tendsto).congr fun i => by have := h.pos i; rw [Vars.share, h.ker]; field_simp

end IsThinStemStar
end Star
end SteinbergForms.Twigs.Stage
