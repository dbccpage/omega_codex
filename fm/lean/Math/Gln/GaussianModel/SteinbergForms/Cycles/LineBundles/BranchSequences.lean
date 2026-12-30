import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.SmallQuotientSections

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {G : DimGroup} {ι α : Type} [Fintype ι] {X : Stage G ι} {U : Set Site}

set_option linter.unusedSectionVars false

namespace Stage

variable (X) in
structure Leaf extends X.Pad where
  factor : ι
  width : Width
  twig (i : ℕ) : FrameWithGenericSections (X.E i) G (X.Z i)
  good (i : ℕ) : twig i ∈ X.good i
  fits (i : ℕ) : (X.V i).Fits (twig i).frame (twig i).cell
  ne_zero (i : ℕ) : (twig i).cell ≠ 0
  subset_ev (i : ℕ) : (twig i).sites ⊆ (ev i).sites
  space_eq (i : ℕ) : space i = (twig i).frame.space
  ker_eq (i : ℕ) : ker i = (twig i).frame.K ((X.vars i).var factor).pt (twig i).cell
  le_one (i : ℕ) : n i * (twig i).size ≤ 1
  spans (r i : ℕ) : ∃ y : Fin r → Op (X.E i), (∀ q, y q ∈ sec (X.vars i).const (ev i) ((twig i).gen r) ∧ On (ev i).sites (y q).graph) ∧
    (r ≤ i + 1 → Spans (X.vars i).const (ev i) ((twig i).gen r) y)
  tendsto_width : Tendsto (fun i => (twig i).frame.width) X.𝒰 (𝓝 width)
  tendsto_peak : Tendsto (fun i => (X.V i).bound • (twig i).cell.peak) X.𝒰 (𝓝 0)

variable (X) in
theorem tendsto_inv : Tendsto (fun i : ℕ => (1 / (i + 1) : ℝ)) X.𝒰 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left X.free

variable (X) in
theorem eventually_le (r : ℕ) : ∀ᶠ i in X.𝒰, r ≤ i + 1 := X.free ((eventually_ge_atTop r).mono fun _ => Nat.le_succ_of_le)

namespace Leaf
variable (t : X.Leaf)

@[simps toPad factor width twig] def move (g : Equiv.Perm Site) : X.Leaf where
  toPad := t.toPad.move g
  factor := t.factor
  width := t.width
  twig i := (t.twig i).move g
  good i := (X.areGood i).move (t.good i) g
  fits i := (t.fits i).move g
  ne_zero := t.ne_zero
  subset_ev i := Set.image_mono (t.subset_ev i)
  space_eq i := by simp [t.space_eq]
  ker_eq i := by simp [t.ker_eq]
  le_one := t.le_one
  spans r i := have ⟨y, m, h⟩ := t.spans r i; ⟨(g • y ·), fun q => ⟨smul_mem_sec g (m q).1, by simpa using (m q).2⟩, fun l => (h l).smul g⟩
  tendsto_width := t.tendsto_width
  tendsto_peak := t.tendsto_peak

theorem mem (i) : (t.twig i).frame ∈ (X.vars i).frames := (X.areGood i).mem (t.good i)

theorem subset_sites (i) : (t.twig i).sites ⊆ t.sites := (t.subset_ev i).trans (t.subset i)

theorem frame_subset (i) : (t.twig i).frame.sites ⊆ t.sites := (t.twig i).subset.trans (t.subset_sites i)

theorem size_pos (i) : 0 < (t.twig i).size := mul_pos (Frame.unit_pos _) (Cell.area_pos.2 (t.ne_zero i))

theorem exc_space_ker_eq_size (i) : exc (t.space i) (t.ker i) = (t.twig i).size := by rw [space_eq, ker_eq, (X.V i).exc_K (t.fits i)]; rfl

theorem tendsto_size : Tendsto (fun i => t.n i * (t.twig i).size) X.𝒰 (𝓝 1) := by simpa only [t.exc_space_ker_eq_size] using t.tendsto

theorem width_nonneg : 0 ≤ t.width := ge_of_tendsto' t.tendsto_width fun _ => (Frame.width_pos _).le

theorem const_gen (r i) : (X.vars i).const ((t.twig i).gen r) := (X.areGood i).const (t.good i) r

theorem on_gen (r i) : On t.sites ((t.twig i).gen r) := On.mono (FrameWithGenericSections.on_gen ..) (t.subset_sites i)

theorem gen_le (r i) : (t.twig i).gen r ≤ t.space i := t.space_eq i ▸ FrameWithGenericSections.gen_le ..

theorem rk_gen (r) : ∀ᶠ i in X.𝒰, rk ((t.twig i).gen r) = r * (t.twig i).size := (X.eventually_le r).mono fun i => (X.areGood i).rk_gen (t.good i) r

@[simps] def gen : Gen X.Big := ⟨t.sites, {x | x ∈ forms t.ev t.space ∧ On t.sites x.graph}, t.countable, And.right⟩

def Gens {r} (x : Fin r → Op X.Big) : Prop := ∃ y : Fin r → ∀ i, Op (X.E i), (∀ q, limOp X.𝒰 (y q) = x q) ∧
  (∀ q i, y q i ∈ sec (X.vars i).const (t.ev i) ((t.twig i).gen r) ∧ On (t.ev i).sites (y q i).graph) ∧
    ∀ᶠ i in X.𝒰, Spans (X.vars i).const (t.ev i) ((t.twig i).gen r) (y · i)

theorem exists_gens (r) : ∃ x : Fin r → _, t.Gens x := by
  choose y m h using t.spans r
  exact ⟨_, fun q i => y i q, fun _ => rfl, fun q i => m i q, (X.eventually_le r).mono h⟩

variable {t} {r : ℕ} {x : Fin r → Op X.Big}

theorem Gens.mem_forms (h : t.Gens x) (q) : x q ∈ forms t.ev fun i => (t.twig i).gen r :=
  have ⟨_, e, m, _⟩ := h; Stage.mem_forms.2 ⟨_, fun i => (m q i).1, e q⟩

theorem Gens.mem (h : t.Gens x) (q) : x q ∈ t.gen.ops := ⟨forms_mono (t.gen_le r) (h.mem_forms q),
  have ⟨_, e, m, _⟩ := h; e q ▸ on_limOp (.of_forall fun i => On.mono (m q i).2 (t.subset i))⟩

theorem Gens.move (h : t.Gens x) (g) : (t.move g).Gens (g • x ·) :=
  have ⟨y, e, m, h⟩ := h
  ⟨fun q i => g • y q i, fun q => Op.graph_inj.1 (by simp [← e, graph_limOp]), fun q i => ⟨smul_mem_sec g (m q i).1, by simpa using (m q i).2⟩,
    h.mono fun _ h => h.smul g⟩

theorem gen_move (t : X.Leaf) (g) : (t.move g).gen = g • t.gen := by
  refine Gen.ext (t.sites_move g) (Set.Subset.antisymm (fun x m => ⟨g⁻¹ • x, ⟨by simpa [Pad.move] using Pad.smul_mem g⁻¹ m.1, ?_⟩, by simp⟩)
    (Set.image_subset_iff.2 fun x m => ⟨Pad.smul_mem g m.1, by simpa using m.2⟩))
  rw [← on_image_perm (g := g)]; simpa using m.2

end Leaf

variable (X) in
structure Fine (i : ℕ) (w : Width) (ψ : Cell G) : Prop where
  ne_zero : ψ ≠ 0
  peak : ‖(X.V i).bound • ψ.peak‖ ≤ 1 / (i + 1)
  area : ψ.area ≤ G.vol w * (1 / (i + 1))
  fits : ∀ T ∈ (X.vars i).frames, T.width = w → (X.V i).Fits T ψ
  good : ∀ T ∈ (X.vars i).frames, T.width = w → ∃ t ∈ X.good i, t.frame = T ∧ t.cell = ψ

variable (X) in
theorem thin_fine (i : ℕ) {w : Width} (p : w.Pos) (w') : ∀ᶠ ψ in G.thin, ∀ u ∈ Set.Icc w w', X.Fine i u ψ := by
  obtain ⟨T, m, rfl⟩ := (X.V i).exists_frame p
  have := G.vol_pos p
  filter_upwards [Cell.thin_ne_zero, (Cell.tendsto_peak_thin.const_smul (X.V i).bound).norm.eventually_le_const (u := (1 / (i + 1) : ℝ))
    (by rw [smul_zero, norm_zero]; positivity), Cell.tendsto_area_thin.eventually_le_const (u := G.vol T.width * (1 / (i + 1))) (by positivity),
    (X.V i).thin_fits m, (X.areGood i).thin w' p] with ψ a b c f g u h
  exact ⟨a, b, by grw [c, G.vol_mono p.le h.1], fun _ m e => f.of_width_le ((X.vars i).subset m) (e ▸ h.1), fun _ m e => g _ m (e ▸ h)⟩

variable (X) in
theorem eventually_fine (i : ℕ) {w : Width} (p : w.Pos) : ∀ᶠ ψ in G.thin, X.Fine i w ψ := by simpa using X.thin_fine i p w

theorem _root_.SteinbergForms.Twigs.exists_floor {l : Filter ℕ} {s : ℕ → ℝ} (z : ∀ i, 0 ≤ s i) (p : ∀ᶠ i in l, 0 < s i) (t : Tendsto s l (𝓝 0)) :
    ∃ n : ℕ → ℕ, (∀ i, n i * s i ≤ 1) ∧ Tendsto (fun i => n i * s i) l (𝓝 1) :=
  ⟨fun i => ⌊(s i)⁻¹⌋₊, fun i => by have := z i; grw [Nat.floor_le (by positivity), inv_mul_le_one],
    by simpa [Function.comp_def] using tendsto_nat_floor_div_atTop.comp (tendsto_nhdsWithin_iff.2 ⟨t, p⟩).inv_tendsto_nhdsGT_zero⟩

section
variable (j : ι) {T : ∀ i, Frame (X.E i) G (X.Z i)} {ψ : ℕ → Cell G} {w : Width} (m : ∀ i, T i ∈ (X.vars i).frames) (f : ∀ i, X.Fine i (T i).width (ψ i))
  (l : Tendsto (fun i => (T i).width) X.𝒰 (𝓝 w))
include m f l

theorem exists_of_charts {E : ∀ i, Gen (X.E i)} {n : ℕ → ℕ} (c : ∀ i, IsChart (X.vars i).field (E i) (T i).space ((T i).K ((X.vars i).var j).pt (ψ i)) (n i))
    (le : ∀ i, n i * ((T i).unit * (ψ i).area) ≤ 1) (lim : Tendsto (fun i => n i * ((T i).unit * (ψ i).area)) X.𝒰 (𝓝 1)) :
    ∃ t : X.Leaf, (t.factor = j ∧ t.width = w ∧ ∀ i, (t.twig i).frame = T i ∧ (t.twig i).cell = ψ i) ∧ ∀ i, (t.ev i).ops = (E i).ops ∧ (E i).sites ⊆ (t.ev i).sites := by
  choose t g a b using fun i => (f i).good _ (m i) rfl
  obtain rfl := funext a; obtain rfl := funext b
  have fit (i) := (f i).fits _ (m i) rfl
  have (i r : ℕ) : ∃ y : Fin r → _, (∀ q, y q ∈ sec (X.vars i).const (E i) ((t i).gen r)) ∧ (r ≤ i + 1 → Spans (X.vars i).const (E i) ((t i).gen r) y) := by
    by_cases k : r ≤ i + 1
    · simpa only [k, forall_const] using (c i).exists_spans (X.vars i).rich ((X.areGood i).const (g i) r) (m := r)
        (by grw [(X.areGood i).rk_gen (g i) r k, mul_left_comm, FrameWithGenericSections.size, le, mul_one])
    exact ⟨0, by simp [k]⟩
  choose y h k using this
  choose W cw o s s' using fun i => Site.exists_large ((eventually_countable_forall.2 fun q : Σ r, Fin r => eventually_on (y i q.1 q.2).graph).and
    ((Site.eventually_subset (E i).countable).and (Site.eventually_subset (t i).countable)))
  exact ⟨⟨⟨fun i => ⟨W i, (E i).ops, cw i, fun m => On.mono ((E i).on m) (s i)⟩, _, _, n,
      fun i => ⟨(c i).on.imp (On.mono · (s i)) (On.mono · (s i)), (c i).field, (c i).kills, (c i).out⟩, fun i => (X.vars i).const_space (m i),
      fun i => (X.vars i).field_K j (m i) _, lim.congr fun i => by rw [(X.V i).exc_K (fit i)]⟩,
    j, w, t, g, fit, fun i => (f i).ne_zero, s', fun _ => rfl, fun _ => rfl, le, fun r i => ⟨y i r, fun q => ⟨h i r q, o i ⟨r, q⟩⟩, k i r⟩, l,
    squeeze_zero_norm (fun i => (f i).peak) X.tendsto_inv⟩, ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, fun i => ⟨rfl, s i⟩⟩

theorem exists_leaf : ∃ t : X.Leaf, t.factor = j ∧ t.width = w ∧ ∀ i, (t.twig i).frame = T i ∧ (t.twig i).cell = ψ i := by
  have p (i) := mul_pos (T i).unit_pos (Cell.area_pos.2 (f i).ne_zero)
  obtain ⟨n, le, lim⟩ := exists_floor (fun i => (p i).le) (.of_forall p) (squeeze_zero (fun i => (p i).le) (fun i => by
    have := (T i).unit_pos
    grw [(f i).area, ← mul_assoc, ← Frame.rk_space, rk_le_one, one_mul]) X.tendsto_inv)
  choose E c _ using fun i => exists_isChart (n := n i) (X.vars i).rich_field ((X.vars i).const_le ((X.vars i).const_space (m i))) ((X.vars i).field_K j (m i) (ψ i))
    Set.countable_empty (T i).countable (by simp) (Frame.on_space _) (Frame.on_K ..) (by rw [(X.V i).exc_K ((f i).fits _ (m i) rfl)]; exact le i)
  exact (exists_of_charts j m f l c le lim).imp fun _ => And.left

end

theorem exists_leaves [Countable α] (j : α → ι) {T : α → ∀ i, Frame (X.E i) G (X.Z i)} {ψ : α → ℕ → Cell G} {w : α → Width} {W : α → Set Site}
    (m : ∀ a i, T a i ∈ (X.vars i).frames) (f : ∀ a i, X.Fine i (T a i).width (ψ a i)) (l : ∀ a, Tendsto (fun i => (T a i).width) X.𝒰 (𝓝 (w a)))
    (s : ∀ a i, (T a i).sites ⊆ W a) (c : ∀ a, (W a).Countable) (d : Pairwise fun a b => Disjoint (W a) (W b)) (u : U.Countable) (o : ∀ a, Disjoint U (W a)) :
    ∃ t : α → X.Leaf, Pairwise (fun a b => Disjoint (t a).sites (t b).sites) ∧
      ∀ a, Disjoint U (t a).sites ∧ (t a).factor = j a ∧ (t a).width = w a ∧ ∀ i, ((t a).twig i).frame = T a i ∧ ((t a).twig i).cell = ψ a i := by
  choose t x y z using fun a => exists_leaf (j a) (m a) (f a) (l a)
  obtain ⟨Z, h, k⟩ := exists_spares c d u o
  choose g e n using fun a => exists_perm_into (c a) (t a).countable (h a).2.1
  replace n (a) : ((t a).move (g a)).sites ⊆ Z a := ((t a).sites_move _).trans_subset ((n a).trans (Set.union_subset (h a).1 le_rfl))
  exact ⟨_, fun a b q => (k q).mono (n a) (n b), fun a => ⟨(h a).2.2.2.mono_right (n a), x a, y a, fun i =>
    ⟨by simpa [z] using Frame.move_eq_self _ fun _ m => e a _ (s a i m), (z a i).2⟩⟩⟩

theorem exists_width (X : Stage G ι) (j : ι) {w : Width} (p : 0 ≤ w) : ∃ t : X.Leaf, t.factor = j ∧ t.width = w := by
  choose T m e using fun i : ℕ => (X.vars i).exists_frame ((Width.pos_const.2 (Nat.one_div_pos_of_nat (n := i))).add p)
  choose ψ f using fun i => (X.eventually_fine i (T i).width_pos).exists
  exact (exists_leaf j m f (w := w) (tendsto_pi_nhds.2 fun a => by simpa [e] using X.tendsto_inv.add_const (w a))).imp fun _ h => ⟨h.1, h.2.1⟩

end Stage
end SteinbergForms.Twigs
