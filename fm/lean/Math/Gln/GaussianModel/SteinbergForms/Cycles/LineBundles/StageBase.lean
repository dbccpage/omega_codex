import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.StarExchange
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.SectionEmbedding
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.DiagonalLimits

noncomputable section
namespace SteinbergForms.Twigs.Stage
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open GaussianFoundations.Laurent (Op)
open scoped Pointwise

variable {G : DimGroup} {ι α a b : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype a] [Fintype b] (X : Stage G ι) {U : Set Site}

set_option linter.unusedSectionVars false

theorem const_le : X.const ≤ X.field := SubField.uprod_mono (.of_forall (X.vars · |>.const_le))

abbrev K : Lin := X.field.lin

instance : IsRich X.K := X.rich_field.isRich_lin

def up : Op X.K →+* Op X.Big := Op.mapHom X.field.incl.toHom

def const' : SubField X.K := .preimage X.field.incl X.const

theorem image_const : X.const'.image X.field.incl = X.const := le_antisymm (fun _ _ _ ⟨_, m, e⟩ => e ▸ m) fun _ _ _ c =>
  have e := X.field.incl_toLin (X.const_le c); ⟨_, show X.const _ from e.symm ▸ c, e⟩

theorem rich_stageConstants : X.const'.Rich := X.rich_const.preimage (X.const_le.trans X.field.range_incl.ge)

variable {X} {x y : Op X.K}

@[simp] theorem graph_up : (X.up x).graph = X.field.incl x.graph := by simp [up]

@[simp] theorem norm_up : ‖X.up x‖ = ‖x‖ := by simp [up, ← Op.rk_range]

@[simp] theorem up_smul (g : Equiv.Perm Site) : X.up (g • x) = g • X.up x := Op.graph_inj.1 (by simp)

theorem up_injective : Function.Injective X.up := fun _ _ h => by simpa using congr(($h).graph)

theorem field_up (x) : X.field (X.up x).graph := by rw [graph_up]; exact X.field.incl_mem _

theorem exists_up {z : Op X.Big} (h : X.field z.graph) : ∃ x, X.up x = z := by
  have e := X.field.incl_toLin h
  refine ((Op.exists_graph (Γ := X.field.toLin z.graph)).2 ?_).imp fun x k => Op.graph_inj.1 (by rwa [graph_up, k])
  constructor <;> apply X.field.incl.toEmb.eq_iff.1 <;> simp only [Hom.map_map, Hom.map_comap, e] <;> simp

variable (X) in
@[simps] def upGen : Gen X.K →* Gen X.Big where
  toFun Y := ⟨Y.sites, X.up '' Y.ops, Y.countable, fun ⟨_, m, e⟩ => by simpa [← e] using Y.on m⟩
  map_one' := Gen.ext rfl (by simp)
  map_mul' Y Z := Gen.ext rfl (by ext; simp only [Gen.mem_mul, Set.mem_image]; grind)

structure Leaf.IsLeafOfStem (t : X.Leaf) (s : Stem X.K ι) : Prop where
  factor : t.factor = s.factor
  width : t.width = s.width
  gen : t.gen = X.upGen s.gen
  unit : t.Gens fun _ : Fin 1 => X.up s.unit

theorem Leaf.exists_stem (t : X.Leaf) : ∃ s, t.IsLeafOfStem s := by
  obtain ⟨z, g⟩ := t.exists_gens 1
  obtain ⟨x, e⟩ := exists_up (Pad.field_of_mem (g.mem 0).1)
  exact ⟨⟨t.factor, t.width, ⟨t.sites, X.up ⁻¹' t.gen.ops, t.countable, fun m => by simpa using m.2⟩, x⟩, rfl, rfl,
    Gen.ext rfl (Set.image_preimage_eq_of_subset fun _ m => exists_up (Pad.field_of_mem m.1)).symm, by convert g with q; rw [e, Fin.eq_zero q]⟩

variable (X) in
def twigs : Set (Stem X.K ι) := {s | ∃ t : X.Leaf, t.IsLeafOfStem s}

theorem exists_of_family {s : α → Stem X.K ι} (h : Family X.twigs s) :
    ∃ t : X.Star α, (∀ a, (t.leaf a).IsLeafOfStem (s a)) ∧ t.gen = X.upGen (∏ a, (s a).gen) ∧ t.width = ∑ a, (s a).wide := by
  choose t k using h.mem
  have e (a) : (t a).sites = (s a).gen.sites := congr($((k a).gen).sites)
  exact ⟨⟨t, by simpa only [e] using h.disjoint⟩, k, by simp only [Star.gen, (k _).gen, map_prod], by simp only [Star.width, (k _).factor, (k _).width, Stem.wide]⟩

theorem Star.exists_isStar (t : X.Star α) : ∃ Y, IsStar X.twigs Y t.width ∧ t.gen = X.upGen Y := by
  choose s k using (t.leaf · |>.exists_stem)
  have e (a) : (t.leaf a).sites = (s a).gen.sites := congr($((k a).gen).sites)
  exact ⟨_, ⟨α, ‹_›, s, ⟨fun a => ⟨_, k a⟩, by simpa only [e] using t.disjoint⟩, rfl, by simp only [Star.width, (k _).factor, (k _).width, Stem.wide]⟩,
    by simp only [Star.gen, (k _).gen, map_prod]⟩

namespace Star
variable {t : X.Star α} {Y : Gen X.K} (e : t.gen = X.upGen Y)
include e

theorem sites_eq : t.pad.sites = Y.sites := by classical rw [← sites_gen, e]; rfl

theorem up_mem (m : x ∈ Y.ops) : X.up x ∈ t.gen.ops := e ▸ ⟨x, m, rfl⟩

theorem exists_up_comp_eq {z : a → Op X.Big} (m : ∀ q, z q ∈ t.gen.ops) : ∃ y : a → Op X.K, (∀ q, y q ∈ Y.ops) ∧ X.up ∘ y = z := by
  rw [e] at m; choose y m e using m; exact ⟨y, m, funext e⟩

end Star

def Root.length' (R : X.Root) : Length X.const' where
  toFun f := R.len (f.map X.up)
  zero := (congrArg R.len (Matrix.map_zero _ (map_zero _))).trans R.length.zero
  mul_le f _ c := by rw [Matrix.map_mul]; exact R.length.mul_le _ (by simpa using! c)
  submodular f g _ _ _ l k := by simp only [← Matrix.submatrix_map, Matrix.map_mul]; exact R.length.submodular _ _ l k
  smul g f := (congrArg R.len (by ext1; simp)).trans (R.len_smul g _)
  const {_ _ _ _ f c U} k q o := (congrArg R.len (by ext1; simp)).trans
    ((R.length.const (f := f.map X.up) (c := X.up c) (U := U) (by simpa) (by simpa) (by simpa)).trans (by rw [norm_up]; rfl))

variable (X) in
def rep (x : Op X.K) : ∀ i, Op (X.E i) := (exists_limOp (X.vars · |>.rich_field) (field_up x) Set.countable_empty (by simp)).choose

theorem rep_spec (x) : limOp X.𝒰 (X.rep x) = X.up x ∧ ∀ i, (X.vars i).field (X.rep x i).graph :=
  (exists_limOp (X.vars · |>.rich_field) (field_up x) Set.countable_empty (by simp)).choose_spec.imp_right fun h i => (h i).1

variable (X) in
def diag (k : ℕ → ℕ) (x : ℕ → Op X.K) : Op X.K := (exists_up (mem_limOp fun i => (rep_spec (x (k i))).2 i)).choose

theorem up_diag (k x) : X.up (X.diag k x) = limOp X.𝒰 fun i => X.rep (x (k i)) i := (exists_up (mem_limOp fun i => (rep_spec (x (k i))).2 i)).choose_spec

theorem slow_diag {x : ℕ → Op X.K} {z : ℕ → ∀ i, Op (X.E i)} (h : ∀ n, limOp X.𝒰 (z n) = X.up (x n)) :
    ∀ᶠ k in X.slow, X.up (X.diag k x) = limOp X.𝒰 fun i => z (k i) i := by
  simpa only [up_diag] using X.slow_eq fun n => (rep_spec (x n)).1.trans (h n).symm

variable (X) in
structure Roots where
  toFun : ℕ → X.Root
  width (n : ℕ) : (toFun n).width = root n

instance : CoeFun X.Roots fun _ => ℕ → X.Root := ⟨Roots.toFun⟩

variable [X.Rooted]

instance : Nonempty X.Roots := ⟨_, fun n => (Rooted.out (root_pos n)).choose_spec⟩

set_option maxHeartbeats 800000 in
open Classical in
def Roots.base (R : X.Roots) : Base X.K G ι where
  const := X.const'
  rich := X.rich_stageConstants
  le_old _ _ A _ := (X.rich_stageConstants.exchangeable_image_iff X.field.incl).1 (X.image_const ▸ X.rich_const.swaps_iff_le_exchangeable.1
    (.uprod fun i => (X.vars i).rich.swaps_iff_le_exchangeable.2 (X.vars i).le_old) (X.field.incl_mem A))
  len n := (R n).length'
  twigs := X.twigs
  slow := X.slow.map X.diag
  slow_const x := (slow_diag fun _ => (rep_spec x).1).mono fun _ h => up_injective (h.trans (rep_spec x).1)
  slow_add x y := (slow_diag (x := x + y) (z := fun n => X.rep (x n) + X.rep (y n)) (by simp [rep_spec])).mono fun _ h =>
    up_injective (by rw [h, map_add, up_diag, up_diag, ← map_add]; rfl)
  slow_mul x y := (slow_diag (x := x * y) (z := fun n => X.rep (x n) * X.rep (y n)) (by simp [rep_spec])).mono fun _ h =>
    up_injective (by rw [h, map_mul, up_diag, up_diag, ← map_mul]; rfl)
  slow_norm {x r} h := by simpa only [← up_diag, norm_up] using! X.slow_norm (y := (X.rep <| x ·)) (r := r) (by simpa [rep_spec])
  slow_on {x U} h := by
    simpa only [← up_diag, graph_up, SitedFieldEmbedding.on_iff] using! X.slow_on (y := (X.rep <| x ·)) (U := U) (by simpa only [rep_spec, graph_up, SitedFieldEmbedding.on_iff])
  slow_len {κ _ x c} m h := (X.slow_len (R m) (f := fun n i => row fun q => X.rep (x q n) i) (h.mono fun n h =>
    h.trans_eq' (congrArg (R m).len (Matrix.ext fun _ _ => (rep_spec _).1.symm)))).mono fun k h => h.trans_eq' (congrArg (R m).len (Matrix.ext fun _ _ => (up_diag ..).symm))
  existsMemFactorWidthEq j _ p := have ⟨t, f, w⟩ := X.exists_width j p; t.exists_stem.imp fun _ h => ⟨⟨t, h⟩, h.factor ▸ f, h.width ▸ w⟩
  twig := fun ⟨t, h⟩ => ⟨h.width ▸ t.width_nonneg, up_injective.mem_set_image.1 (h.gen ▸ h.unit.mem 0 :), norm_up.symm.trans h.unit.norm_eq⟩
  smul_mem g := fun ⟨t, h⟩ => ⟨t.move g, h.factor, h.width, by rw [t.gen_move, h.gen]; exact Gen.ext rfl (by simp [Gen.ops_smul, Set.image_image, -Set.image_smul]),
    by simpa using h.unit.move g⟩
  len_le {_ _ _ _ _ _ _ _ x} n f := by
    rintro ⟨α, _, s, h, rfl, rfl⟩ m
    obtain ⟨t, -, e, w⟩ := exists_of_family h
    have := t.len_le (R n) (x := x.map X.up) (fun p q => (m p q).elim (by simp +contextual) fun m => t.mem_forms (Star.up_mem e m)) (f.map X.up)
    rwa [← Matrix.map_mul, w, R.width, up, matrixRank_map, matrixRank_map] at this
  vols_le n := by
    rintro ⟨α, _, s, h, rfl, rfl⟩
    obtain ⟨t, -, e, w⟩ := exists_of_family h
    obtain ⟨κ, _, z, m, l⟩ := t.exists_widthVolume_le_len_row (R n)
    obtain ⟨y, k, rfl⟩ := Star.exists_up_comp_eq e m
    exact ⟨κ, ‹_›, y, k, by rwa [w, R.width] at l⟩
  regular {α _ _ s} n v u h l := by
    obtain ⟨t, k, -, w⟩ := exists_of_family (s := fun a : u => s a) ⟨fun _ => h.mem _, h.disjoint.comp_of_injective Subtype.val_injective⟩
    obtain ⟨κ, _, z, m, b⟩ := t.regular (R n) (k · |>.unit) (v.subtype _)
    simp only [(k _).gen, ← map_prod, upGen_apply_ops, Set.exists_mem_image, ← map_mul] at m
    choose a i y m e using m
    obtain rfl := funext e
    refine ⟨κ, _, fun q => (s (a q)).unit * y q, fun q => ⟨a q, mem_subtype.1 (i q), _, ?_, rfl⟩, b.trans_eq' ?_⟩
    · convert m q
      rw [← prod_subtype_of_mem (p := (· ∈ u)) _ fun _ => mem_of_mem_erase]; congr; ext; simp
    rw [w, R.width, sum_coe_sort u (s · |>.wide), ← subtype_map_of_mem (p := (· ∈ u)) l, diff_map, subtype_map_of_mem l]
    simp only [(k _).factor, (k _).width]; rfl
  near {α β _ _ s s' j ε} n h f w p := by
    obtain ⟨t, k, e, wt⟩ := exists_of_family (s := s) ⟨(h.mem <| .inl ·), h.disjoint.comp_of_injective Sum.inl_injective⟩
    obtain ⟨t', k', e', -⟩ := exists_of_family (s := s') ⟨(h.mem <| .inr ·), h.disjoint.comp_of_injective Sum.inr_injective⟩
    obtain ⟨u, u', m, o, o', r, r', l⟩ := Star.near (t := t) (s := t') (fun m : Set.Iic n => R m) (fun a => (k a).factor.trans (f (.inl a)))
      (fun a => (k' a).factor.trans (f (.inr a))) (by
        rw [Star.sites_eq e, Star.sites_eq e']; simpa [Gen.sites_prod] using fun b a => h.disjoint (Sum.inl_ne_inr (a := a) (b := b)))
      (by simp only [Star.total, (k _).width, (k' _).width, w]) p
    obtain ⟨⟨u, rfl⟩, u', rfl⟩ := m.imp exists_up exists_up
    rw [Star.sites_eq e', graph_up, SitedFieldEmbedding.on_iff] at o; rw [Star.sites_eq e, graph_up, SitedFieldEmbedding.on_iff] at o'
    refine ⟨u, u', o, o', by simpa using r, by simpa using r', fun m i κ _ y h => (l ⟨m, i⟩ (y := X.up ∘ y) fun q => (h q).imp ?_ ?_).trans_eq (by rw [wt, R.width])⟩
    exacts [fun ⟨_, m, h⟩ => ⟨_, Star.up_mem e' m, by simp [← h]⟩, fun ⟨_, m, h⟩ => ⟨_, Star.up_mem e m, by simp [← h]⟩]
  transfer f n m := by
    obtain ⟨t, w, o, κ, _, z, i, l⟩ := (R n).len_le_twist (R m) (f := f.map X.up) fun _ _ => field_up _
    obtain ⟨Y, s, e⟩ := t.exists_isStar
    obtain ⟨y, k, rfl⟩ := Star.exists_up_comp_eq e i
    rw [Star.sites_eq e] at o
    rw [w, R.width] at s
    rw [show twist (f.map X.up) (X.up ∘ y) = (twist f y).map X.up by ext1; simp [twist]] at l
    exact ⟨Y, s, by simpa using o, κ, inferInstance, y, k, l⟩
  spans f n m := by
    obtain ⟨t, w, o, r, z, eq, i, l⟩ := (R n).spans (R m) (f := f.map X.up) fun _ _ => field_up _
    obtain ⟨Y, s, e⟩ := t.exists_isStar
    choose h k using fun p q => exists_up (Pad.field_of_mem (i p q))
    obtain rfl : (Matrix.of h).map X.up = z := Matrix.ext k
    rw [Star.sites_eq e] at o; rw [R.width] at w
    refine ⟨Y, w ▸ s, by simpa using o, r, .of h, Matrix.map_injective up_injective (by simpa), fun p q l κ _ y j => ?_, ?_⟩
    · exact (t.len_row_le_volumes_width_add (R l) (y := X.up ∘ y) fun a => (j a).elim (fun e => by simpa [e] using i p q) fun m => t.mem_forms (Star.up_mem e m)).trans_eq (by rw [w, R.width])
    change _ ≤ _ - _ + (R m).len _
    rw [R.width]; linarith

end SteinbergForms.Twigs.Stage
