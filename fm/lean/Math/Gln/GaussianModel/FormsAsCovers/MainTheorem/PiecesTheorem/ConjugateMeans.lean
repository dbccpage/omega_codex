import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.SingleStepProportion

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding Action SubField)

variable {B : Ground} {J : Type} [Countable J] {𝒮 : Ultrafilter J} {C r : ℝ} {A : B.Tame 𝒮} {V : Tuple A} {T : Set Site} {X Y : A.L.Sub Unit} {γ : J → B.G} {Δ : Set (J → B.G)}

namespace Ground.Tame
variable (A)

class IsNormal : Prop where
  out : A.Contains A

variable [A.IsNormal]

def conj (γ : J → B.G) : SitedFieldEmbedding A.L A.L := (Contains.hom (A := A) IsNormal.out 𝒮.map_id γ).toSitedFieldEmbedding

theorem ι_conj (γ x) : A.ι (up (A.conj γ) x) = B.move 𝒮.map_id γ (A.ι x) :=
  (congrArg _ (Op.graph_inj.1 ((Op.graph_map ..).trans (OpHom.toFEmb_graph ..)))).trans (Contains.ι_hom ..)

theorem conj_ker (γ) (x : Op A.L) : A.conj γ x.ker = (up (A.conj γ) x).ker := (Op.ker_map _).symm

theorem conj_conj {a b c : J → B.G} (h : a * b =ᶠ[𝒮] c) (Y : A.L.Sub Unit) : A.conj a (A.conj b Y) = A.conj c Y := by
  obtain ⟨x, rfl⟩ := ker_surjective Y
  obtain ⟨y, e⟩ := UltraPower.mk_surjective 𝒮 (A.ι x)
  simp only [conj_ker]
  exact congrArg _ (A.ι.injective (by simpa [ι_conj, ← e] using UltraPower.mk_congr 𝒮 (h.mono fun i e => e ▸ (B.act_mul _ _ (y i)).symm)))

@[simp] theorem conj_one (Y : A.L.Sub Unit) : A.conj 1 Y = Y := by
  obtain ⟨x, rfl⟩ := ker_surjective Y
  obtain ⟨y, e⟩ := UltraPower.mk_surjective 𝒮 (A.ι x)
  exact (A.conj_ker ..).trans (congrArg _ (A.ι.injective (by simp [ι_conj, ← e, B.act_one])))

def Fixes (U : Subgroup B.G) (Y : A.L.Sub Unit) : Prop := ∀ γ : J → B.G, (∀ j, γ j ∈ U) → A.conj γ Y = Y

def IsMean (Δ : Set (J → B.G)) (S : Set Site) (Y X : A.L.Sub Unit) : Prop := ∃ (Γ : Type) (γ : Γ → Δ) (s : ℕ → Finset Γ) (e : ℕ → Γ → Op A.L),
  (∀ n, IsWeights S (s n) (e n)) ∧ Tendsto (fun n => mean (s n) (e n) fun g => A.conj (γ g) Y) atTop (𝓝 X)

end Ground.Tame

variable [A.IsNormal]

namespace Tuple

theorem img_conj (g : ∀ j, γ j ∈ V.group) {a} (m : a ∈ V.ops) (Y) : img a (A.conj γ Y) = A.conj γ (img a Y) := by
  rw [← img_map]; exact congrArg (img · _) (A.ι.injective ((A.ι_conj ..).trans (by obtain ⟨b, e, k⟩ := V.fixed m; simp [e, k _ _ (g _)]))).symm

theorem IsSubOn.conj (y : V.IsSubOn T Y) (g : ∀ j, γ j ∈ V.group) : V.IsSubOn T (A.conj γ Y) :=
  ⟨y.1, y.2, (A.conj γ).on y.3, fun a m l => (img_conj g m Y).trans_le ((A.conj γ).mono (y.4 a m l))⟩

variable (V) in
def Alike (X Y : A.L.Sub Unit) : Prop := ∀ x ∈ insert 1 {a ∈ V.ops | Lies B.sites a}, rk (img x X) = rk (img x Y)

omit [A.IsNormal] in
theorem Alike.irr (h : V.Alike X Y) : V.irr X = V.irr Y := by
  simpa [irregularity, h _ (.inr ⟨V.d_mem, V.d_lies⟩)] using h 1 (.inl rfl)

theorem alike_conj (g : ∀ j, γ j ∈ V.group) (Y) : V.Alike (A.conj γ Y) Y := by rintro _ (rfl | m); exacts [by simp, by simp [img_conj g m.1]]

variable (t : V.Test C) (s : B.SplitsAt 𝒮) (pos : 0 ≤ C) (c : B.Cell 𝒮)
include s pos

omit [A.IsNormal] in
theorem Test.val_mean {Γ : Type} {S : Finset Γ} {e} {Y : Γ → _} {f} (w : IsWeights (B.sites ∪ T) S e) (y : ∀ g, V.IsSubOn T (Y g) ∧ V.irr (Y g) = f ∧ t.val c (Y g) ≤ r) :
    t.val c (mean S e Y) ≤ r + 3 * C * (f ⊔ V.irr ⊤) := by
  classical
  obtain ⟨u, -, h⟩ := t.on_upper c
  have on g := On.mono (y g).1.lies (Set.union_subset_union_left T (Set.subset_union_left (t := B.shared)))
  suffices ∀ S : Finset Γ, V.IsLimit c (c.emb A (mean S e Y)) ∧ u ⊥ (c.emb A (mean S e Y)) ≤ (∑ g ∈ S, ‖e g‖) * (r + 3 * C * (f ⊔ V.irr ⊤)) by
    obtain ⟨l, k⟩ := this S
    rw [← Finset.sum_coe_sort, ← norm_sum_orth (p := fun g : S => e g) (w.orth.embedding (.subtype _)), Finset.sum_coe_sort, w.sum, norm_one, one_mul] at k
    exact (sub_nonneg.1 (h .bot l bot_le).1.1).trans k
  intro S
  induction S using Finset.induction with
  | empty =>
    have := (h .bot .bot le_rfl).1.2
    grw [irregularity_le_rk] at this
    simpa [mean, IsLimit.bot] using show u ⊥ ⊥ ≤ 0 by linarith [abs_le.1 (t.abs_on (c := c) .bot .bot le_rfl)]
  | insert g S new ih =>
    obtain ⟨l, k⟩ := ih
    have o : On _ (e g).range := Class.map _ (Op.lies_iff.1 (w.lies g))
    obtain ⟨z, near⟩ := t.val_spectator c s (y g).1 o
    have apart : (e g).range ⊓ mean S e Y = ⊥ := bot_unique fun v m => mem_bot.2 <| funext fun _ => ((Op.mem_range_idem (w.orth.idem g)).1 m.1).symm.trans <| Op.mem_ker.1 <|
      (Finset.sup_le fun j n => by rw [← pre_bot, ← img_le_iff, ← img_mul, w.orth.ortho (ne_of_mem_of_not_mem n new).symm]; simp : mean S e Y ≤ (e g).ker) m.2
    rw [show mean (insert g S) e Y = Y g ⊓ (e g).range ⊔ mean S e Y by
      rw [mean, Finset.sup_insert, ← top_inf_eq (Y g), Stable.img_inf (w.lies g) (Class.top _) (by rw [compl_compl]; exact on g)]; simp [inf_comm, mean], Finset.sum_insert new]
    have irr := ((y g).1.irr_inf o).2
    replace apart : Y g ⊓ (e g).range ⊓ mean S e Y = ⊥ := by simp [inf_assoc, apart]
    generalize Y g ⊓ (e g).range = X, mean S e Y = M at *
    have x := z.isLimit (c := c) s
    have flaw : irregularity (c.lim A V.d) (c.emb A M) (c.emb A X ⊔ c.emb A M) ≤ V.irr X := by
      obtain ⟨_, z⟩ := z
      have := excess_eq_rank_sub_rank_inf₂ X M
      rw [← Hom.map_sup, irregularity_emb, irregularity]; grw [← excess_mono₃ (img_mono (le_sup_left (a := X))) (le_refl M)]
      rw [excess_eq_rank_sub_rank_inf₂, bot_unique ((inf_le_inf_right M (z.keeps _ V.d_mem (V.d_lies.mono z.2.subset_compl_right))).trans apart.le)]
      rw [apart, exc] at this; simp [irregularity, this]
    have iso := (abs_le.1 (t.on_iso x l)).1; have up := (h l (x.sup l) le_sup_right).1.2
    grw [← Hom.map_inf, apart, emb_bot, flaw] at iso; grw [flaw] at up
    rw [irr] at iso up; simp only [V.err_eq, (y g).2.1, Op.rk_range] at iso up near
    rw [Hom.map_sup]
    exact ⟨x.sup l, by linear_combination (h .bot l bot_le).2 _ (x.sup l) le_sup_right + k + up + iso + (abs_le.1 near).2 + ‖e g‖ * ((y g).2.2 + 2 * C * le_max_left f (V.irr ⊤)) - Test.val.eq_1 c t X⟩

theorem Test.isMean (y : V.IsSubOn T Y) (mem : ∀ γ ∈ Δ, ∀ j, γ j ∈ V.group) :
    A.IsMean Δ (B.sites ∪ T) Y X → V.IsSub X ∧ V.Alike X Y ∧ ((∀ γ ∈ Δ, t.val c (A.conj γ Y) ≤ r) → t.val c X ≤ r + 4 * C * V.err Y) := by
  rintro ⟨Γ, γ, S, e, w, lim⟩
  replace mem g := mem _ (γ g).2
  have on g := On.mono (y.conj (mem g)).lies (Set.union_subset_union_left T (Set.subset_union_left (t := B.shared)))
  have far : Lies (B.sites ∪ T)ᶜ fun p : Σ n, S n => e p.1 p.2 := by rw [lies_pi]; exact fun p => (w _).lies _
  obtain ⟨U, out, k, l⟩ := far.exists_countable
  have d : Disjoint B.sites U := Set.disjoint_right.2 fun _ m n => out m (.inl n)
  replace l n g := lies_pi.1 l ⟨n, g⟩
  have sub n : V.IsSubOn (T ∪ U) (mean (S n) (e n) fun g => A.conj (γ g) Y) := by
    refine Finset.sup_induction ⟨y.1.union k, y.2.union_right d, by in_class, by simp [Keeps]⟩
      (fun _ ⟨a, b, _, p⟩ _ ⟨_, _, _, q⟩ => ⟨a, b, by in_class, fun a m l => (p a m l).sup (q a m l)⟩) fun g m => ?_
    obtain ⟨a, b, _, p⟩ := (y.conj (mem g)).mono k d
    have := Op.lies_iff.1 (show Lies (B.rows ∪ (T ∪ U)) (e n g) from (l n ⟨g, m⟩).mono fun _ m => .inr (.inr m))
    refine ⟨a, b, by unfold img; in_class, fun x i o => ?_⟩
    rw [Keeps, ← img_mul, ← show e n g * x = x * e n g from Apart.commute ⟨U, l n ⟨g, m⟩, (o.mono fun _ a b => a (.inr b))⟩, img_mul]
    exact img_mono (p x i o)
  have image a := (tendsto_img (tendsto_const_nhds (x := a)) lim).1
  have x : V.IsSub X := ⟨_, (sub 0).1, (sub 0).2, ⟨_, le_rfl, (B.countable.mono Set.subset_union_left).union (sub 0).1, fun g f =>
    tendsto_nhds_unique (((perm g).continuous.tendsto _).comp lim) (lim.congr fun n => (On.fixed (sub n).3 f).symm)⟩,
    fun a m l => le_of_tendsto_of_tendsto' (image _) lim fun n => (sub n).4 a m l⟩
  have same : V.Alike X Y := fun a m => by
    have l : Lies (B.sites ∪ T) a := by obtain rfl | m := m; exacts [(lying _ _).one_mem, m.2.mono Set.subset_union_left]
    refine tendsto_nhds_unique ((continuous_rk.tendsto _).comp (image a)) (tendsto_const_nhds.congr fun n => ?_)
    have := (w n).img_mean (X := fun g => A.conj (γ g) Y) fun _ => l
    rw [← Finset.sum_mul, (w n).sum, one_mul] at this
    exact ((congrArg rk this).trans ((w n).rk_mean (fun g => by have := on g; have := Op.lies_iff.1 l; unfold img; in_class) fun g => alike_conj (mem g) Y a m)).symm
  refine ⟨x, same, fun low => ge_of_tendsto' (x := atTop) (f := fun n => r + 4 * C * V.err Y + (1 + 2 * C) * dist X (mean (S n) (e n) fun g => A.conj (γ g) Y))
    (by simpa using (((tendsto_const_nhds (x := X)).dist lim).const_mul (1 + 2 * C)).const_add (r + 4 * C * V.err Y)) fun n => ?_⟩
  linear_combination t.val_near c s pos x ⟨_, sub n⟩ + C * (same.irr + V.le_err Y - 3 * V.err_eq Y) + t.val_mean s pos c (w n) fun g => ⟨y.conj (mem g), (alike_conj (mem g) Y).irr, low _ (γ g).2⟩

end Tuple

structure Frame.Galois (F : Frame V) where
  Γ : Type
  [group : Group Γ]
  [topology : TopologicalSpace Γ]
  [topGroup : IsTopologicalGroup Γ]
  [compact : CompactSpace Γ]
  closed : IsClosed (V.group : Set B.G)
  ρ : Action Γ F.L
  a : (J → V.group) → Γ
  dense : DenseRange a
  eq (γ x) : A.ι (up F.j (up (ρ (a γ)) x)) = B.move 𝒮.map_id (γ ·) (A.ι (up F.j x))
  products (k : SubField F.L) : ρ.fixed ≤ k → Products k.lin

namespace Frame.Galois
attribute [instance] group topology topGroup compact
variable {F : Frame V} (G : F.Galois)

theorem conj (γ) (Y : F.L.Sub Unit) : F.j (G.ρ (G.a γ) Y) = A.conj (γ ·) (F.j Y) := by
  obtain ⟨x, rfl⟩ := ker_surjective Y
  simp only [← Op.ker_map]; exact congrArg _ (A.ι.injective ((G.eq γ x).trans (A.ι_conj ..).symm))

include G

omit [A.IsNormal] in
theorem hasOrbits : F.HasOrbits := fun x => by
  have k : Continuous fun g => up (G.ρ g) x := Metric.continuous_iff'.2 fun a ε p => (Metric.continuous_iff'.1 (G.ρ.continuous x.graph) a _ (mul_pos two_pos p)).mono fun g l => by
    rw [← Op.graph_map, ← Op.graph_map, Op.dist_graph_eq] at l; exact lt_of_mul_lt_mul_left l zero_le_two
  refine (isCompact_range (A.ι.continuous.comp ((up F.j).continuous.comp k))).totallyBounded.subset ?_
  rintro _ ⟨g, m, rfl⟩; exact ⟨_, G.eq (fun _ => ⟨g, m⟩) x⟩

theorem exists_mean (Δ : Subgroup (J → B.G)) (mem : ∀ γ ∈ Δ, ∀ j, γ j ∈ V.group) (c : T.Countable) (Y : F.L.Sub Unit) :
    ∃ X, A.IsMean Δ T (F.j Y) (F.j X) ∧ ∀ γ ∈ Δ, A.conj γ (F.j X) = F.j X := by
  classical
  let D : Subgroup G.Γ := ⟨⟨⟨{g | ∃ γ : Δ, ∀ Y : F.L.Sub Unit, F.j (G.ρ g Y) = A.conj γ (F.j Y)}, fun ⟨a, x⟩ ⟨b, y⟩ =>
    ⟨b * a, fun Y => by rw [G.ρ.mul_apply, y, x]; exact A.conj_conj .rfl _⟩⟩, 1, by simp [G.ρ.one_apply]⟩, fun {g} ⟨a, x⟩ => ⟨a⁻¹, fun Y => by
      conv_rhs => rw [← G.ρ.one_apply Y, ← inv_mul_cancel g, G.ρ.mul_apply, x, A.conj_conj (c := 1) (by simp), A.conj_one]⟩⟩
  let K := D.topologicalClosure
  have : CompactSpace K := isCompact_iff_compactSpace.1 D.isClosed_topologicalClosure.isCompact
  let ρ : Action K F.L := ⟨(G.ρ ·), G.ρ.one_apply, fun _ _ => G.ρ.mul_apply _ _, fun X => (G.ρ.continuous X).comp continuous_subtype_val⟩
  have := G.products ρ.fixed fun _ _ _ h => ρ.fixed_apply.2 fun g => G.ρ.fixed_apply.1 h g.1
  let M : Kron ρ.fixed.lin Empty := ⟨⟨∅, by simp, ⊤, fun _ => trivial⟩, ∅, by simp, by simp, nofun, nofun, nofun, 0, 0, zero_mem _, zero_mem _, by simp, by simp, 0, by simp⟩
  obtain ⟨U, X, s, e, sub, -, w, lim, -⟩ := Kron.exists_means (Δ := {g : K | g.1 ∈ D}) ρ ρ.fixed.incl M Y Set.countable_empty (by simp) (by simp)
    (Subtype.dense_iff.2 (closure_mono fun g m => ⟨⟨g, subset_closure m⟩, m, rfl⟩)) c
  choose! γ eq using fun (g : K) (m : g.1 ∈ D) => show ∃ _, _ from m
  refine ⟨_, ⟨K, γ, s, fun n g => up F.j (e n g), fun n => ⟨(w n).2.orth.map (up F.j).toRingHom, by rw [← map_sum, (w n).2.sum, _root_.map_one],
    fun g => (up F.j).lies_iff.2 (((w n).2.lies g).mono fun _ a b => a (sub (.inl (.inl b))))⟩, ((F.j.continuous.tendsto _).comp lim).congr fun n => ?_⟩, fun γ m => ?_⟩
  · simp only [Function.comp, mean, Hom.map_finsetSup]
    exact Finset.sup_congr rfl fun g m => by rw [← img_map, eq g ((w n).1 m)]; rfl
  have k := G.conj fun j => ⟨γ j, mem γ m j⟩
  exact (k _).symm.trans (congrArg _ (ρ.fixed_apply.1 (ρ.fixed.incl_mem X) ⟨_, subset_closure ⟨⟨γ, m⟩, k⟩⟩))

theorem exists_high (t : V.Test C) (s : B.SplitsAt 𝒮) (pos : 0 ≤ C) (c : B.Cell 𝒮) {U : Subgroup B.G} (closed : IsClosed (U : Set B.G)) (le : U ≤ V.group)
    {W} {e : ℝ} (near : ∀ u ∈ U, W ∈ 𝓝 u)
    (inv : ∀ Y : F.L.Sub Unit, letI X := F.j Y; V.IsSub X → A.Fixes U X → ∀ g ∈ V.group, t.val c (A.conj (fun _ => g) X) ≤ t.val c X + 3 * C * V.irr X + e) {Y} (y : F.IsWild Y)
    (high : ∀ X, V.IsSub (F.j X) → A.Fixes V.group (F.j X) → V.Alike (F.j X) (F.j Y) → r + 13 * C * V.err (F.j Y) + e < t.val c (F.j X)) :
    ∃ γ : J → B.G, (∀ j, γ j ∈ W ∧ γ j ∈ V.group) ∧ r ≤ t.val (c.twist γ) (F.j Y) := by
  classical
  by_contra! low
  obtain ⟨T, y⟩ := y.isSub
  let Δ : Subgroup (J → B.G) := ⟨⟨⟨{γ | (∀ j, γ j ∈ V.group) ∧ ∃ u ∈ U, Tendsto γ 𝒮 (𝓝 u)}, fun ⟨a, _, m, p⟩ ⟨b, _, n, q⟩ => ⟨fun j => mul_mem (a j) (b j), _, mul_mem m n, p.mul q⟩⟩,
    fun _ => one_mem _, 1, one_mem _, tendsto_const_nhds⟩, fun ⟨a, _, m, p⟩ => ⟨fun j => inv_mem (a j), _, inv_mem m, p.inv⟩⟩
  obtain ⟨X, mean, fixed⟩ := G.exists_mean Δ (fun _ m => m.1) (B.countable.union y.1) Y
  obtain ⟨⟨S, x⟩, same, first⟩ := t.isMean (r := r + 2 * C * V.irr (F.j Y)) s pos c y (fun _ m => m.1) mean
  have all γ (m : γ ∈ Subgroup.pi .univ fun _ : J => V.group) j := m j trivial
  obtain ⟨Z, mean, rational⟩ := G.exists_mean _ all (B.countable.union x.1) X
  obtain ⟨z, same', second⟩ := t.isMean (r := t.val c (F.j X) + 3 * C * V.irr (F.j X) + e) s pos c x all mean
  replace high := high _ z (fun γ m => rational γ fun j _ => m j) fun a m => (same' a m).trans (same a m)
  replace first := first fun γ ⟨m, u, n, lim⟩ => by
    let δ j := if γ j ∈ W then γ j else 1
    have good j : δ j ∈ W ∧ δ j ∈ V.group := by by_cases c : γ j ∈ W <;> simp [δ, c, m, mem_of_mem_nhds (near 1 U.one_mem)]
    obtain ⟨_, a, e, k, -⟩ := y.exists_kernel Set.countable_empty (by simp)
    have := t.val_twist s pos (Ground.Tame.IsNormal.out (A := A)) s 𝒮.map_id c (good · |>.2) k (x' := up (A.conj δ) a) ⟨_, A.conj_ker .. ▸ k.isSubOn.conj (good · |>.2)⟩
    obtain ⟨b, rep⟩ := UltraPower.mk_surjective 𝒮 (A.ι a)
    simp only [← A.conj_ker, e, (Tuple.alike_conj (good · |>.2) _).irr, A.ι_conj, ← rep, Ground.move_mk, Pi.one_apply, B.act_one, id, sub_self, norm_zero] at this
    rw [← A.conj_conj (a := 1) (b := δ) (c := γ) ((lim.eventually_mem (near u n)).mono fun j c => by simp [δ, c]), A.conj_one]
    change t.val c _ ≤ t.val (c.twist δ) _ + _ + _ at this
    linarith [low δ good]
  replace second := second fun γ m => by
    obtain ⟨g, n, (lim : Tendsto γ 𝒮 (𝓝 g))⟩ := G.closed.isCompact.ultrafilter_le_nhds' (𝒮.map γ) (mem_map.2 (univ_mem' (all γ m)))
    rw [← A.conj_conj (a := fun _ => g) (b := fun j => g⁻¹ * γ j) (c := γ) (.of_forall (by simp)),
      fixed _ ⟨fun j => mul_mem (inv_mem n) (all γ m j), 1, one_mem _, by simpa using lim.const_mul g⁻¹⟩]
    refine inv _ ⟨S, x⟩ (fun γ m => fixed γ ⟨fun j => le (m j), closed.isCompact.ultrafilter_le_nhds' (𝒮.map γ) (mem_map.2 (univ_mem' m))⟩) g n
  rw [V.err_eq, same.irr, ← V.err_eq] at second; linarith [mul_le_mul_of_nonneg_left (V.le_err (F.j Y)) pos]

end Frame.Galois
end FormsAsCovers.Summit.Prime
