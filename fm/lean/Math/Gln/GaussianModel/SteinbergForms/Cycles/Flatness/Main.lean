import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.LeafCube
import Gln.GaussianModel.SteinbergForms.Cycles.DistributiveDiagonals

noncomputable section
namespace SteinbergForms.Cycle.Flat
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function SteinbergForms.Minors.Modules
open SteinbergForms.Cycle.Split (cut Regular Leaves)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P V V' E B I κ : Type} {ι : B → Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth]
  [Fintype V] [Fintype E] [Fintype I] [Fintype B] [∀ b, Fintype (ι b)] [Fintype κ] [DecidableEq V] [DecidableEq I] [DecidableEq κ] [DecidableEq B] [DecidableEq E]
set_option linter.unusedSectionVars false

variable (S V E ι) in
structure Scene extends Forest G V E where
  Y : ∀ b, Sheaf Ω G P (ι b)
  π : ∀ b, ι b → V
  g : ∀ b, ι b → G
  U : B → Set Site
  w : ℝ
  pos : 0 < w
  nonempty : ∀ b, Nonempty (ι b)
  countable : ∀ b, (U b).Countable
  apart : Pairwise fun a b => Disjoint (U a) (U b)
  lies : ∀ b, (Y b).LiesOn (U b)
  splits : ∀ b, SplitsAt S (Y b) w

namespace Scene
variable (X : Scene V E ι S)

def sites : Set Site := ⋃ b, X.U b
def space : Ω.Sub Unit := univ.inf (X.Y · |>.space)
def rel (A : V → Frame Ω G P) : E ⊕ B → Ω.Sub Unit := Sum.elim (fun e => X.diag A e (X.cell e)) fun b => marked (X.Y b) (X.g b) (A ∘ X.π b)
def corank (A : Tuple Ω G P V) (t : Finset (Finset (E ⊕ B))) : ℝ := exc (X.space ⊓ A.space) (t.inf (·.sup (X.rel A.frame))) / A.unit

theorem lies' (b) : (X.Y b).LiesOn X.sites := (X.lies b).mono (Set.subset_iUnion ..)
theorem on_space : On X.sites X.space := Class.finsetInf _ fun b _ => (X.lies' b).space
theorem countable' : X.sites.Countable := Set.countable_iUnion X.countable

theorem expr_marked {C} {w : V' → Width} {π : V' → C} {p} (b) {f : ι b → V'} (h : ∀ i, f i ∈ p ∧ (fun _ => X.w) ≤ w (f i)) :
    Expr S X.sites w π p fun A => marked (X.Y b) (X.g b) (A ∘ f) :=
  (Expr.const (Class.inf _ (X.lies' b).space (X.lies' b).rel)).sup <| .finsetSup fun i _ => have ⟨a, l⟩ := (X.splits b).fits i
    .outer (h i).1 ⟨a.mem, (X.lies' b).frame i⟩ (small_about a.small _) (by simpa using l.trans (h i).2) (by simpa using a.wide)

structure Fits (A : Tuple Ω G P V) : Prop where
  wide : X.Wide S.toFrames A.frame
  off : Disjoint X.sites A.sites
  mark (b i) : (fun _ => X.w) ≤ (A.frame (X.π b i)).width

variable {X} {A : Tuple Ω G P V}

theorem Fits.expr (f : X.Fits A) {w : V' → Width} {π : V' → V} {p} (i : V → V') (h : ∀ v, i v ∈ p ∧ w (i v) = (A.frame v).width ∧ π (i v) = v) (s : Finset (E ⊕ B)) :
    Expr S X.sites w π p fun A => s.sup (X.rel (A ∘ i)) := .finsetSup fun
  | .inr b, _ => X.expr_marked b (f := i ∘ X.π b) fun k => ⟨(h _).1, (f.mark b k).trans (h _).2.1.ge⟩
  | .inl e, _ =>
    have k {v} (m : X.src e = v ∨ X.tip e = v) : S.bound • (X.cell e).peak ≤ w (i v) := (h v).2.1 ▸ (f.wide.wide v).trans'
      (smul_le_smul_of_nonneg_left (single_le_sum (f := (X.cell · |>.peak)) (fun _ _ => Cell.peak_nonneg _) (by simpa)) S.bound_pos.le)
    .inner (h _).1 (h _).1 (by rw [(h _).2.2, (h _).2.2]; exact fun z => (X.depth.choose_spec e).ne (congrArg _ z)) (f.wide.small e) (k (.inl rfl)) (k (.inr rfl))

theorem Fits.corank_eq (f : X.Fits A) {N N' w} (a : Fresh S X.sites N w) (b : Fresh S X.sites N' w) : X.corank N' = X.corank N := funext fun t => by
  simpa [corank] using excess_pow_div_unit_eq (areCopies X.countable' a.off b.off fun v => ⟨a.mem v, ⟨_, b.mem v, .refl _⟩, (b.width v).trans (a.width v).symm⟩) (.const X.on_space)
    (.finsetInf (s := t) fun s _ => (f.expr (w := (A.frame · |>.width)) (π := id) (p := .univ) id (by simp) s).same _ _ id)

variable (X) in
theorem exists_factors [Fintype V'] {A : Tuple Ω G P V'} (d : Disjoint X.sites A.sites) : ∃ T : Factors Ω ((Σ b, ι b) ⊕ V'), Cuts T X.space ∧
    (∀ v, Cuts T (A.frame v).space ∧ ∀ u ψ, Plain T ((A.frame v).D (A.frame u) ψ)) ∧ ∀ f e, Plain T (X.rel (A.frame ∘ f) e) := by
  let Z : Tuple Ω G P (Σ b, ι b) := ⟨fun k => (X.Y k.1).frame k.2, fun ⟨a, i⟩ ⟨b, j⟩ n => by
    obtain rfl | e := eq_or_ne a b; exacts [(X.Y a).disjoint (by simpa using n), (X.apart e).mono ((X.lies a).frame i) ((X.lies b).frame j)]⟩
  let T := Z.sum A (d.mono_left (Set.iUnion_subset fun k => (X.lies' _).frame _))
  have p (v u ψ) := Plain.D (T := T) (.inl ⟨v, rfl⟩) (.inl ⟨u, rfl⟩) ψ
  refine ⟨factors T, .finsetInf fun b _ => .finsetInf fun i _ => .frame (factors T) (.inl ⟨b, i⟩), fun v => ⟨.frame (factors T) (.inr v), fun u => p (.inr v) (.inr u)⟩, ?_⟩
  rintro f (e | b); exact p (.inr _) (.inr _) _
  have o := Class.inf _ (X.lies b).space (X.lies b).rel
  refine .sup (.of ?_) (.finsetSup fun i _ => p (.inr _) (.inl ⟨b, i⟩) _)
  rintro (⟨a, i⟩ | v)
  · obtain rfl | e := eq_or_ne b a
    exacts [.inl (inf_le_of_left_le ((X.Y b).space_le i)), .inr (On.mono o ((X.apart e).mono_right ((X.lies a).frame i)).subset_compl_right)]
  · exact .inr (On.mono o (d.mono (Set.subset_iUnion _ b) (A.subset_sites v)).subset_compl_right)

theorem modular_iff (d : Disjoint X.sites A.sites) {𝒢} : letI σ (a : Finset _) := X.space ⊓ A.space ⊓ a.sup (X.rel A.frame)
    (∀ a b, σ (a ∪ b) = σ a ⊔ σ b) ∧ (Modular (X.corank A) 𝒢 ↔ Dist σ 𝒢) := by
  obtain ⟨T, c, n, r⟩ := X.exists_factors d
  refine (and_iff_left_of_imp fun h => ?_).2 fun a b => by
    simp only [sup_union]; exact (c.inf (.finsetInf fun v _ => (n v).1) (.finsetSup fun e _ => r id e)).2 (.finsetSup fun e _ => r id e)
  rw [dist_iff_modular (σ := (·.sup (X.rel A.frame))) h]
  simp only [Modular, corank, ← add_div, ← sub_div, div_eq_zero_iff, A.unit_pos.ne', or_false]

theorem Fits.modular (f : X.Fits A) {N w} (n : Fresh S X.sites N w) (l : ∀ v, (A.frame v).width ≤ w v) : Modular (X.corank N) (univ.map .inl) := by
  obtain ⟨hom, e⟩ := modular_iff (𝒢 := univ.map .inl) n.off
  have w : X.Wide S.toFrames N.frame := ⟨⟨n.mem, N.disjoint⟩, f.wide.small, fun v => (f.wide.wide v).trans (n.width v ▸ l v)⟩
  obtain ⟨L, m, d⟩ := w.distributes.inf (U := N.sites) (by
    rintro _ (rfl | rfl | ⟨e, rfl⟩); exacts [Class.bot _, N.on_space, Class.inf _ N.on_space (on_D (N.subset_sites _) (N.subset_sites _))]) (On.mono X.on_space n.off.subset_compl_right)
  refine e.2 (dist_of_distributes hom ⟨L, Set.image_subset_iff.2 fun a k => ?_, d⟩)
  obtain ⟨a, -, rfl⟩ := subset_map_iff.1 k; clear k
  induction a using Finset.induction with
  | empty => exact m ⟨⊥, .inl rfl, by simp⟩
  | insert i a _ h => dsimp only at hom; rw [Set.mem_preimage, map_insert, insert_eq, hom]; exact L.sup_mem (m ⟨_, .inr (.inr ⟨i, rfl⟩), by simp [inf_assoc]; rfl⟩) h

section
variable (X A) (L : Leaves Ω G P I κ) (M : κ → V) (α : I → κ → Cell G) (s : Finset I)

def top : Ω.Sub Unit := X.space ⊓ s.inf L.space ⊓ A.space

variable {X A L M α s} (f : X.Fits A) (o : L.Off S.ground (X.sites ∪ A.sites)) {c d : I} {b : B} {R : Set Site}

theorem on_leaf (l : L.sites c ⊆ R) : On R (L.space c) := Class.finsetInf _ fun _ m => On.mono (Frame.on_space _) fun _ x => l (Set.mem_biUnion m x)

theorem on_forest_relations (a : A.sites ⊆ R) (l : ∀ c ∈ s, L.sites c ⊆ R) : On R (s.sup (L.thinLeafRelation (A.frame ∘ M) α)) :=
  Class.finsetSup _ fun c k => Class.finsetSup _ fun _ m => on_D ((A.subset_sites _).trans a) fun _ x => l c k (Set.mem_biUnion m x)

theorem on_rel {e} (a : A.sites ⊆ R) (l : ∀ b, e = .inr b → X.U b ⊆ R) : On R (X.rel A.frame e) := by
  cases e; exacts [on_D ((A.subset_sites _).trans a) ((A.subset_sites _).trans a), on_marked ((X.lies _).mono (l _ rfl)) fun _ => (A.subset_sites _).trans a]

theorem on_top (a : X.sites ∪ A.sites ⊆ R) (l : ∀ c ∈ s, L.sites c ⊆ R) : On R (X.top A L s) ∧ On R (s.sup (L.thinLeafRelation (A.frame ∘ M) α)) ∧ ∀ e, On R (X.rel A.frame e) :=
  have ⟨x, a⟩ := Set.union_subset_iff.1 a
  ⟨Class.inf _ (Class.inf _ (On.mono X.on_space x) (Class.finsetInf _ fun c m => on_leaf (l c m))) (On.mono A.on_space a), on_forest_relations a l,
    fun _ => on_rel a fun b _ => (Set.subset_iUnion _ b).trans x⟩

theorem top_insert : X.top A L (insert c s) = L.space c ⊓ X.top A L s := by simp only [top, inf_insert]; ac_rfl

include o

theorem far (c) : Disjoint (X.sites ∪ A.sites) (L.sites c) := Set.disjoint_iUnion₂_right.2 fun _ _ => o.off _ _

theorem disjoint (n : c ≠ d) : Disjoint (L.sites c) (L.sites d) :=
  Set.disjoint_iUnion₂_left.2 fun a _ => Set.disjoint_iUnion₂_right.2 fun b _ => o.apart (i := (c, a)) (j := (d, b)) (by simp [n])

include f in
theorem Fits.top_inf (a b : Finset (E ⊕ B)) : letI Z (a : Finset _) := a.sup (X.rel A.frame) ⊔ s.sup (L.thinLeafRelation (A.frame ∘ M) α)
    X.top A L s ⊓ (Z a ⊔ Z b) = X.top A L s ⊓ Z a ⊔ X.top A L s ⊓ Z b := by
  let N := A.sum ⟨uncurry L.frame, o.apart⟩ (Set.disjoint_iUnion_right.2 fun _ => (o.off _ _).mono_left Set.subset_union_right)
  obtain ⟨T, c, n, r⟩ := X.exists_factors (A := N) (Set.disjoint_iUnion_right.2 (Sum.forall.2
    ⟨fun v => f.off.mono_right (A.subset_sites v), fun p => (o.off p.1 p.2).mono_left Set.subset_union_left⟩))
  have p (a : Finset _) : Plain T (a.sup (X.rel A.frame) ⊔ s.sup (L.thinLeafRelation (A.frame ∘ M) α)) :=
    .sup (.finsetSup fun e _ => r .inl e) (.finsetSup fun i _ => .finsetSup fun k _ => (n (.inl (M k))).2 (.inr (i, k)) _)
  exact ((c.inf (.finsetInf fun i _ => .finsetInf fun k _ => (n (.inr (i, k))).1)).inf (.finsetInf fun v _ => (n (.inl v)).1) (p a)).2 (p b)

variable {j : ι b ↪ κ} (root : ∀ i, M (j i) = X.π b i)
include f root

theorem Fits.slide (m : L.marks c = univ.map j) (w : ∀ k, (fun _ => X.w) ≤ (L.frame c k).width) (k : c ∈ s) (x y : Bool) :
    letI N (x) := cond x (marked (X.Y b) (X.g b) (L.frame c <| j ·)) (X.rel A.frame (.inr b))
    Tendsto (fun α => exc (X.top A L s ⊓ (N x ⊔ s.sup (L.thinLeafRelation (A.frame ∘ M) α))) (N y ⊔ s.sup (L.thinLeafRelation (A.frame ∘ M) α)) / (A.unit * s.prod (L.jets α)))
      (stems G I κ) (𝓝 0) := by
  obtain ⟨N, n⟩ := exists_fresh S X.countable' (w := widths L A M s) fun _ => (Frame.width_pos _).add (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Frame.width_pos _).le)
  have e (x : Bool) := X.expr_marked (w := (Sum.elim A.frame (uncurry L.frame) · |>.width)) (π := Sum.elim id (M ·.2))
    (p := {v | ∀ j, v = .inr j → j.1 ∈ s ∧ j.2 ∈ L.marks j.1}) b (f := fun i => cond x (.inr (c, j i)) (.inl (X.π b i))) (by cases x <;> simp [f.mark, w, k, m])
  have t (x y) := tendsto_leaves o f.wide.mem X.countable' f.off n {()} (fun _ => (e x).sup (e y)) X.on_space
  have z := (t y y).sub (t x y)
  rw [sub_eq_zero.2 (by cases x <;> cases y <;> simp [comp_def, root])] at z
  have p (α) : 0 ≤ A.unit * s.prod (L.jets α) := mul_nonneg A.unit_pos.le (prod_nonneg fun _ _ => prod_nonneg fun _ _ => mul_nonneg (Frame.unit_pos _).le (Cell.area_nonneg _))
  have le (T a b c : Ω.Sub Unit) : exc (T ⊓ (a ⊔ c)) (b ⊔ c) ≤ exc T (b ⊔ c) - exc T (a ⊔ b ⊔ c) := by
    rw [← Split.excess_inf_eq_sub₃ (by order)]; gcongr; exact le_sup_left
  refine squeeze_zero (fun α => div_nonneg (exc_nonneg ..) (p α)) (fun α => ?_) z
  rw [← sub_div, inf_singleton, inf_singleton, sup_idem]; refine div_le_div_of_nonneg_right ?_ (p α)
  cases x <;> cases y <;> exact le ..

set_option maxHeartbeats 600000 in
theorem Fits.lift (m : L.marks c = univ.map j) (w : ∀ k, (L.frame c k).width = fun _ => X.w + X.w) {ε} (e : 0 < ε) : ∀ᶠ α in stems G I κ, (∀ c, 0 < L.jets α c) →
    letI Z (s : Finset I) := s.sup (L.thinLeafRelation (A.frame ∘ M) α); ∃ q : Ω.Map Unit Unit, On (⋃ i ≠ c, L.sites i)ᶜ q.graph ∧ ∀ s, c ∉ s →
      (1 - q).image (X.top A L (insert c s)) ≤ X.top A L (insert c s) ∧
      exc ((1 - q).image (X.top A L (insert c s))) (X.rel A.frame (.inr b) ⊔ Z (insert c s)) ≤ ε * (A.unit * (insert c s).prod (L.jets α)) ∧
      exc (q.image (L.space c ⊓ (X.top A L s ⊓ (X.rel A.frame (.inr b) ⊔ Z s)))) (Z (insert c s)) ≤ ε * (A.unit * (insert c s).prod (L.jets α)) ∧
      ∀ t : Finset _, .inr b ∉ t → q.image (t.sup (X.rel A.frame) ⊔ Z s) ≤ t.sup (X.rel A.frame) ⊔ Z s := by
  have count (i) : (L.sites i).Countable := (L.marks i).countable_toSet.biUnion fun _ _ => Frame.countable _
  obtain ⟨N, n⟩ := exists_fresh S ((X.countable'.union A.countable).union (Set.countable_iUnion fun p : I × κ => (L.frame p.1 p.2).countable))
    (w := fun (_ : κ) _ => X.w) fun _ _ => X.pos
  obtain ⟨n₁, n₂⟩ := (Set.disjoint_union_left.1 n.off).imp_right Set.disjoint_iUnion_left.1
  let L' : Leaves Ω G P I κ := ⟨L.marks, update L.frame c N.frame, fun i => (L.marks i).inf (update L.frame c N.frame i · |>.space)⟩
  have apart : Pairwise fun p q : I × κ => Disjoint (L'.frame p.1 p.2).sites (L'.frame q.1 q.2).sites := fun p q n => by
    simp only [L', update_apply]; split_ifs with x y
    exacts [N.disjoint fun e => n (Prod.ext (x.trans y.symm) e), (n₂ q).symm.mono_left (N.subset_sites _), (n₂ p).mono_right (N.subset_sites _), o.apart n]
  have o' : L'.Off S.ground (X.sites ∪ A.sites) := off_of rfl (fun i k => by simp only [L', update_apply]; split; exacts [n.mem k, o.mem i k])
    (fun i k => by simp only [L', update_apply]; split; exacts [n₁.mono_right (N.subset_sites _), o.off i k]) apart o.nonempty
  let Z (L : Leaves Ω G P I κ) (o : L.Off S.ground (X.sites ∪ A.sites)) : Tuple Ω G P (ι b) :=
    ⟨(L.frame c <| j ·), fun x y n => o.apart (i := (c, j x)) (j := (c, j y)) (by simpa)⟩
  have eq {L o} (m : Leaves.marks L c = univ.map j) : (Z L o).space = L.space c ∧
      ∀ α : I → κ → Cell G, (univ.sup fun i => (A.frame (X.π b i)).D ((Z L o).frame i) (α c (j i))) = L.thinLeafRelation (A.frame ∘ M) α c := by
    simp [Z, Tuple.space, Leaves.space, Leaves.thinLeafRelation, m, comp_def, root]
  let R := A.sites ∪ ((⋃ a ≠ b, X.U a) ∪ ⋃ i ≠ c, L.sites i)
  have sub (a) : X.U a ⊆ X.sites := Set.subset_iUnion ..
  have fresh {H} (x : Disjoint (X.sites ∪ A.sites) H) (h : ∀ i ≠ c, Disjoint (L.sites i) H) : Disjoint (R ∪ X.U b) H :=
    have ⟨x, y⟩ := Set.disjoint_union_left.1 x
    (y.union_left (.union_left (Set.disjoint_iUnion₂_left.2 fun a _ => x.mono_left (sub a)) (Set.disjoint_iUnion₂_left.2 h))).union_left (x.mono_left (sub b))
  have offR : Disjoint R (X.U b) := (f.off.symm.mono_right (sub b)).union_left (.union_left (Set.disjoint_iUnion₂_left.2 fun _ n => X.apart n)
    (Set.disjoint_iUnion₂_left.2 fun i _ => (far o i).symm.mono_right ((sub b).trans Set.subset_union_left)))
  obtain ⟨C, h⟩ := (X.splits b).exists_lift (R := R) (M := Z L' o') (N := Z L o) (X.lies b) (X.countable b)
    (A.countable.union (.union (Set.countable_iUnion fun a => Set.countable_iUnion fun _ => X.countable a) (Set.countable_iUnion fun i => Set.countable_iUnion fun _ => count i))) offR
    ⟨(fresh n₁ fun i _ => Set.disjoint_iUnion₂_left.2 fun k _ => n₂ (i, k)).mono_right (Set.iUnion_subset fun i => by simpa [Z, L'] using N.subset_sites _),
      fun _ => o'.mem .., by simp [Z, L', n.width]⟩
    ⟨(fresh (far o c) fun _ => disjoint o).mono_right (by simp [Z, Tuple.sites, Leaves.sites, m, -Set.iUnion_subset_iff]), fun _ => o.mem .., fun _ => w _⟩
    (Set.disjoint_iUnion_left.2 fun i => Set.disjoint_iUnion_right.2 fun k => by simpa [Z, L'] using (n₂ (c, j k)).symm.mono_left (N.subset_sites _))
    (X.g b) (T := (A.frame <| X.π b ·)) fun _ => (A.subset_sites _).trans Set.subset_union_left
  have ratio (α) : L'.jets α c = (Z L' o').unit / (Z L o).unit * L.jets α c := by
    rw [div_mul_eq_mul_div, eq_div_iff (Tuple.unit_pos _).ne']; simp only [Leaves.jets, L', m, Finset.prod_map, prod_mul_distrib, Tuple.unit, Z]; ring
  have r := div_pos (Z L' o').unit_pos (Z L o).unit_pos
  generalize (Z L' o').unit / (Z L o).unit = ρ at r ratio
  filter_upwards [(Filter.tendsto_pi.2 fun i => tendsto_stems c (j i)).eventually h, eventually_all.2 fun s : Finset I =>
    (f.slide o root m (fun k _ => by simp [w, X.pos.le]) (mem_insert_self c s) true false).eventually_le_const e, eventually_all.2 fun s : Finset I =>
    ((f.slide o' root (c := c) m (by simp [L', n.width]) (mem_insert_self c s) false true).const_mul (C * ρ)).eventually_le_const (u := ε / 2) (by simpa)] with α h s₁ s₂ pos
  have u (s : Finset I) : 0 < A.unit * s.prod (L.jets α) := mul_pos A.unit_pos (prod_pos fun i _ => pos i)
  obtain ⟨δ, d, small⟩ := (eventually_all.2 fun s => eventually_le_nhds (mul_pos (half_pos e) (u s))).exists_gt
  obtain ⟨q, oq, maps, kills⟩ := h δ d
  simp only [(eq m).1, (eq m).2, (eq (L := L') m).1, (eq (L := L') m).2] at maps kills
  refine ⟨q, On.mono oq fun _ a k => a (.inr (.inr k)), fun s n => ?_⟩
  have inR (d) (m : d ∈ s) : L.sites d ⊆ R := fun _ x => .inr (.inr (Set.mem_biUnion (ne_of_mem_of_not_mem m n) x))
  have inR' {a} (n : a ≠ b) : X.U a ⊆ R := fun _ m => .inr (.inl (Set.mem_biUnion n m))
  have oz := on_forest_relations (M := M) (α := α) Set.subset_union_left inR
  obtain ⟨Q, oQ, eQ⟩ : ∃ Q, On R Q ∧ X.top A L s = (X.Y b).space ⊓ Q := ⟨(univ.erase b).inf (X.Y · |>.space) ⊓ s.inf L.space ⊓ A.space,
    Class.inf _ (Class.inf _ (Class.finsetInf _ fun a m => On.mono (X.lies a).space (inR' (ne_of_mem_erase m))) (Class.finsetInf _ fun d m => on_leaf (inR d m))) (On.inl A.on_space),
    by simp only [← inf_assoc]; rw [← inf_insert (f := (X.Y · |>.space)), insert_erase (mem_univ b)]; rfl⟩
  have le : (1 - q).image (X.top A L (insert c s)) ≤ X.top A L (insert c s) ⊓ marked (X.Y b) (X.g b) (Z L o).frame := by
    rw [top_insert, eQ, ← inf_assoc, inf_right_comm _ Q]
    exact Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ⟨maps (Lin.Map.mem_image.2 ⟨x, m.1, rfl⟩),
      Split.apply_mem (On.indep_compl oQ (Class.HasMap.sub .one oq)).symm m.2⟩
  refine ⟨le.trans inf_le_left, (excess_mono₃ (le.trans (inf_le_inf_left _ le_sup_left)) le_rfl).trans ((div_le_iff₀ (u _)).1 (s₁ s)), ?_, fun t k => Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 <|
    Split.apply_mem (On.indep_compl (Class.sup _ (Class.finsetSup _ fun e m => on_rel Set.subset_union_left fun a h => inR' fun z => k (z ▸ h ▸ m)) oz) oq).symm m⟩
  have same (d) (m : d ∈ s) : L'.space d = L.space d ∧ L'.thinLeafRelation (A.frame ∘ M) α d = L.thinLeafRelation (A.frame ∘ M) α d ∧ L'.jets α d = L.jets α d := by
    simp [L', Leaves.space, Leaves.thinLeafRelation, Leaves.jets, ne_of_mem_of_not_mem m n]
  have k := s₂ s
  rw [top_insert, top, inf_congr rfl (same · · |>.1), sup_insert, sup_congr rfl (same · · |>.2.1), prod_insert n, prod_congr rfl (same · · |>.2.2), ratio, mul_assoc ρ,
    mul_left_comm _ ρ, ← prod_insert n, mul_assoc (C : ℝ), ← mul_div_assoc, mul_div_mul_left _ _ r.ne', ← mul_div_assoc, div_le_iff₀ (u _), sup_comm (L'.thinLeafRelation ..)] at k
  rw [sup_insert, sup_comm (L.thinLeafRelation ..)]
  refine (kills _ (inf_le_of_left_le (eQ.trans_le inf_le_left)) (Class.inf _ (eQ ▸ Class.inf _ (On.inr (X.lies b).space) (On.inl oQ))
    (Class.sup _ (on_rel (Set.subset_union_left.trans Set.subset_union_left) (by simp)) (On.inl oz))) _ oz).trans ?_
  rw [← add_halves ε, add_mul]; refine add_le_add (k.trans' (mul_le_mul_of_nonneg_left (excess_mono₃ ?_ le_rfl) C.2)) (small _)
  rw [inf_assoc (L'.space c)]; exact inf_le_inf_left _ (inf_le_inf_left _ (sup_le_sup_left le_sup_left _))

omit root in
set_option maxHeartbeats 600000 in
theorem Fits.model (range : L.range = L.space) (spare : ∀ k a, S.bound * X.load (M k) a < (A.frame (M k)).width a) (j : ∀ b, ι b ↪ κ)
    (root : ∀ b i, M (j b i) = X.π b i) (K : I → Option B) (tgt : ∀ c b, K c = some b → L.marks c = univ.map (j b) ∧ ∀ k, (L.frame c k).width = fun _ => X.w + X.w)
    {N : Finset I → Tuple Ω G P V} (n : ∀ s, Fresh S X.sites (N s) (widths L A M s)) {ε} (e : 0 < ε) :
    Nonempty (Model Ω (X.corank <| N ·) (univ.map .inl) (fun n => {c | (K c).map Sum.inr = some n}) ε) := by
  have pos : ∀ᶠ α in stems G I κ, ∀ c, 0 < L.jets α c := eventually_all.2 fun c => (eventually_all.2 fun k =>
    (tendsto_stems c k).eventually Cell.thin_ne_zero).mono fun α h => prod_pos fun k _ => mul_pos (Frame.unit_pos _) (Cell.area_pos.2 (h k))
  have rank (s) (t : Finset (Finset (E ⊕ B))) := Metric.tendsto_nhds.1 (tendsto_leaves o f.wide.mem X.countable' f.off (n s) t (f.expr Sum.inl (by simp)) X.on_space) ε e
  have lift (p : {p : I × B // K p.1 = some p.2}) := f.lift o (root _) (tgt _ _ p.2).1 (tgt _ _ p.2).2 e
  obtain ⟨α, pos, rank, lift, reg⟩ := (pos.and ((eventually_all.2 fun s => eventually_all.2 (rank s)).and ((eventually_all.2 lift).and
    ((Filter.tendsto_pi.2 fun c => Filter.tendsto_pi.2 (tendsto_stems c)).eventually (thin_sections o f.wide spare range (mul_pos e A.unit_pos)))))).exists
  choose q avoid lift using (lift · pos)
  obtain ⟨U, u, oq⟩ := exists_on_family (q · |>.graph)
  obtain ⟨x, d, reg⟩ := reg _ ((X.countable'.union A.countable).union u)
  replace d (i) := Set.disjoint_union_left.1 (d i)
  let R (s : Finset I) := (⋃ i ∉ s, L.sites i ∪ x.spare i)ᶜ
  have r₁ (s) : X.sites ∪ A.sites ⊆ R s := (Set.disjoint_iUnion₂_right.2 fun i _ => (far o i).union_right (d i).1).subset_compl_right
  have r₂ (s : Finset I) (c) (m : c ∈ s) : L.sites c ⊆ R s :=
    (Set.disjoint_iUnion₂_right.2 fun i n => (disjoint o (ne_of_mem_of_not_mem m n)).union_right (x.fresh ..)).subset_compl_right
  have ons (s) := on_top (X := X) (M := M) (α := α) (r₁ s) (r₂ s)
  have sections (s : Finset I) : On (R s)ᶜ (sᶜ.inf x.sub) :=
    Class.finsetInf _ fun i m => On.mono (x.on_sub i) fun _ k => not_not.2 (Set.mem_biUnion (mem_compl.1 m) k)
  have scale {s Y Z} (y : On (R s) Y) (z : On (R s) Z) : exc (Y ⊓ sᶜ.inf x.sub) Z = exc Y Z * sᶜ.prod (L.jets α) := by
    rw [Cycle.excess_inf_eq_mul_rank y z (sections s),
      rk_finsetInf_of_on x.on_sub fun i j n => ((disjoint o n).union_right (x.fresh ..)).union_left ((x.fresh ..).symm.union_right (x.disjoint n))]
    simp only [x.rk_sub]
  have unit (s : Finset I) : A.unit * L.weight α = A.unit * s.prod (L.jets α) * sᶜ.prod (L.jets α) := by rw [mul_assoc, prod_mul_prod_compl]; rfl
  have p (s : Finset I) : 0 < s.prod (L.jets α) := prod_pos fun i _ => pos i
  have scale' {s Y Z} (y : On (R s) Y) (z : On (R s) Z) (h : exc Y Z ≤ ε * (A.unit * s.prod (L.jets α))) : exc (Y ⊓ sᶜ.inf x.sub) Z ≤ ε * (A.unit * L.weight α) := by
    rw [scale y z, unit s, ← mul_assoc ε]; exact mul_le_mul_of_nonneg_right h (p _).le
  have top (s) : A.space ⊓ L.corner x.sub s ⊓ X.space = X.top A L s ⊓ sᶜ.inf x.sub := by
    rw [Leaves.corner, inf_ite, Scene.top, show ({i | i ∈ s} : Finset I) = s by simp, show ({i | i ∉ s} : Finset I) = sᶜ by ext; simp]; ac_rfl
  have le (i) : x.sub i ≤ L.space i := (x.le i).trans (congrFun range i).le
  let Q (c : I) : Ω.Map Unit Unit := if h : ∃ b, K c = some b then q ⟨(c, h.choose), h.choose_spec⟩ else 0
  have pick {n : E ⊕ B} {c} (m : c ∈ ({c | (K c).map Sum.inr = some n} : Finset I)) : ∃ b h, n = .inr b ∧ Q c = q ⟨(c, b), h⟩ := by
    obtain ⟨b, h, rfl⟩ := Option.map_eq_some_iff.1 (mem_filter.1 m).2
    have k : ∃ b, K c = some b := ⟨b, h⟩
    exact ⟨_, k.choose_spec, congrArg _ (Option.some_injective _ (h.symm.trans k.choose_spec)), dite_eq_left k⟩
  have far' (p : {p : I × B // K p.1 = some p.2}) (s : Finset I) (m : p.1.1 ∈ s) : (On (R s)).HasMap (q p) := On.mono (On.inter (oq p) (avoid p)) fun _ a k =>
    have ⟨i, n, k⟩ := Set.mem_iUnion₂.1 k; k.elim (fun k => a.2 (Set.mem_biUnion (ne_of_mem_of_not_mem m n).symm k)) (Set.disjoint_left.1 (d i).2 a.1)
  have indep (p : {p : I × B // K p.1 = some p.2}) (s : Finset I) (m : p.1.1 ∈ s) : (Apart (sᶜ.inf x.sub)).HasMap (q p) := On.indep_compl (far' p s m) (sections s)
  refine ⟨⟨A.unit * L.weight α, (mul_pos A.unit_pos (p _)).le⟩, (A.space ⊓ L.corner x.sub · ⊓ X.space), fun t s => t.sup (X.rel A.frame) ⊔ s.sup (L.thinLeafRelation (A.frame ∘ M) α), Q,
    fun s t l => inf_le_inf_right _ (inf_le_inf_left _ (inf_mono_fun fun i _ => by split_ifs with a b; exacts [le_rfl, (b (l a)).elim, le i, le_rfl])),
    fun _ _ _ l => sup_le_sup_left (sup_mono l) _, fun s a b => ?_, fun s t => ?_, fun t l => ?_, fun n _ c m s k => ?_, fun n _ c m s k => ?_, fun n _ c m s k => ?_⟩
  · have i (a : Finset _) := On.indep_compl (Class.inf _ (ons s).1 (Class.sup _ (Class.finsetSup (s := a) _ fun e _ => (ons s).2.2 e) (ons s).2.1)) (sections s)
    rw [top]; simp only [inf_right_comm _ (sᶜ.inf x.sub)]; rw [← (i a).sup_inf (i b), sup_union, sup_sup_distrib_right, f.top_inf o]
  · rw [top, scale (ons s).1 (Class.finsetInf _ fun _ _ => Class.sup _ (Class.finsetSup _ fun e _ => (ons s).2.2 e) (ons s).2.1)]
    change |_ / (A.unit * L.weight α) - _| ≤ _; rw [unit s, mul_div_mul_right _ _ (p _).ne']; exact (rank s t).le
  · obtain ⟨t, -, rfl⟩ := subset_map_iff.1 l
    have a := f.off.subset_compl_left; have b (i) := ((far o i).mono_left Set.subset_union_left).subset_compl_left
    rw [sup_map]; change Regular _ _ (ε * (A.unit * L.weight α)); rw [← mul_assoc]
    exact regular_inf (reg t) X.on_space (fun s => Class.inf _ (On.mono A.on_space a) (Class.finsetInf _ fun i _ => by
      split; exacts [on_leaf (b i), On.mono (x.on_sub i) (Set.union_subset (b i) ((d i).1.mono_left Set.subset_union_left).subset_compl_left)]))
      fun s => Class.sup _ (Class.finsetSup _ fun e _ => on_rel (X := X) (e := .inl e) a (by simp)) (on_forest_relations a fun i _ => b i)
  all_goals obtain ⟨b, h, rfl, e⟩ := pick m; rw [e]
  · obtain ⟨l, k', -⟩ := insert_erase k ▸ lift ⟨(c, b), h⟩ (s.erase c) (by simp)
    rw [top, Cycle.image_inf (Class.HasMap.one.sub (indep _ s k)) (On.indep_compl (ons s).1 (sections s)), sup_singleton]
    exact ⟨inf_le_inf_right _ l, scale' (Class.HasMap.image (.sub .one (far' _ s k)) (ons s).1) (Class.sup _ ((ons s).2.2 _) (ons s).2.1) k'⟩
  · have z := on_top (X := X) (M := M) (α := α) (s := s) (r₁ (insert c s)) fun i m => r₂ _ i (mem_insert_of_mem m)
    have y := Class.inf _ (on_leaf (r₂ _ c (mem_insert_self c s))) (Class.inf _ z.1 (Class.sup _ (z.2.2 (.inr b)) z.2.1))
    refine (scale' (Class.HasMap.image (far' ⟨(c, b), h⟩ _ (mem_insert_self c s)) y) (ons _).2.1 (lift ⟨(c, b), h⟩ s k).2.2.1).trans' (excess_mono₃ ?_ le_sup_right)
    rw [← Cycle.image_inf (indep ⟨(c, b), h⟩ _ (mem_insert_self c s)) (On.indep_compl y (sections _)), top, sup_singleton, ← insert_compl_insert k, inf_insert]
    exact Lin.Map.image_mono _ fun _ m => ⟨⟨le c m.1.2.1, m.1.1, m.2⟩, m.1.2.2⟩
  · exact (lift ⟨(c, b), h⟩ s k).2.2.2

end

variable (X) in
open Classical in
def hilbert (w : V → Width) : Finset (Finset (E ⊕ B)) → ℝ := if h : ∃ N, Fresh S X.sites N w then X.corank h.choose else 0

theorem Fits.hilbert_eq (f : X.Fits A) {N w} (n : Fresh S X.sites N w) : X.hilbert w = X.corank N :=
  have h : ∃ N, Fresh S X.sites N w := ⟨N, n⟩; (dite_eq_left h).trans (f.corank_eq n h.choose_spec)

theorem Fits.hilbert_empty (f : X.Fits A) {w : V → Width} (p : ∀ v, (w v).Pos) : X.hilbert w {∅} = rk X.space * ∏ v, G.vol (w v) := by
  obtain ⟨N, n⟩ := exists_fresh S X.countable' p
  simp [f.hilbert_eq n, corank, (On.indep X.on_space N.on_space n.off).rk_inf, N.rk_space, n.width, mul_div_assoc, N.unit_pos.ne']

variable (X) in
def margin (v : V) : ℝ := (2 * G.m * Fintype.card V + 1) * #{k : Σ b, ι b | X.π k.1 k.2 = v} * (X.w + X.w)

set_option maxHeartbeats 600000 in
theorem Fits.flat (f : X.Fits A) (z : I → V) {h : I → Width} (p : ∀ i, (h i).Pos)
    (spare : ∀ k a, letI v := Sum.elim (fun k : Σ b, ι b => X.π k.1 k.2) z k; S.bound * X.load v a < (A.frame v).width a) :
    letI r (t) (s : Finset I) := X.hilbert (fun v => (A.frame v).width + ((fun _ => X.margin v) + ∑ i ∈ s with z i = v, h i)) t
    Modular (r · univ) univ ∧ ∀ a, delta (r {a}) univ univ ∈ Set.Icc 0 (delta (r {∅}) univ univ) := by
  classical
  let D := Fin (2 * G.m * Fintype.card V + 1); let M := Sum.elim (fun k : Σ b, ι b => X.π k.1 k.2) z
  obtain ⟨T, t⟩ := exists_fresh S (X.countable'.union A.countable) (w := fun c : (B × Option D ⊕ I) × ((Σ b, ι b) ⊕ I) => c.1.elim (fun _ _ => X.w + X.w) h)
    (by rintro ⟨_ | i, _⟩; exacts [fun _ => add_pos X.pos X.pos, p i])
  let j (b) : ι b ↪ (Σ b, ι b) ⊕ I := (Embedding.sigmaMk b).trans .inl
  let L : Leaves Ω G P (B × Option D ⊕ I) _ := { marks := Sum.elim (univ.map <| j ·.1) ({.inr ·}), frame := curry T.frame }
  have o : L.Off S.ground (X.sites ∪ A.sites) := off_of rfl (fun _ _ => t.mem _) (fun _ _ => t.off.mono_right (T.subset_sites _)) T.disjoint
    (by rintro (c | i) <;> simp [L, univ_nonempty_iff, X.nonempty])
  have pos (s v) : (widths L A M s v).Pos := (Frame.width_pos _).add (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Frame.width_pos _).le)
  choose N n using fun s => exists_fresh S X.countable' (pos s)
  let K : B × Option D ⊕ I → Option B := Sum.elim (·.1) fun _ => none
  let s₀ : Finset (B × Option D) := univ ×ˢ univ.map .some
  have right {n : E ⊕ B} (k : n ∉ univ.map .inl) : n.isRight := by cases n <;> simp at k ⊢
  have erase (b : B) : ({c | (K c).map (Sum.inr (α := E)) = some (.inr b)} : Finset _).erase (.inl (b, none)) = ({b} ×ˢ univ.map .some).map .inl := by
    ext (⟨a, _ | _⟩ | _) <;> simp [K, @eq_comm _ b]
  have key := of_models (s := s₀.disjSum univ) (t := univ.map .inr) (fun n k => .inl (n.getRight (right k), none))
    (fun _ => f.model o rfl spare j (fun _ _ => rfl) K (by rintro (c | _) _ ⟨⟩; exact ⟨rfl, fun _ => t.width _⟩) n)
    (by rintro (_ | _) k <;> simp [K] at k ⊢) (fun a b n => disjoint_filter.2 fun _ _ e => by simpa [e] using n) (fun a k s l => by
      obtain _ | b := a; simp at k
      convert delta_prod (univ : Finset (V × Fin 2 × Fin G.m)) (rk X.space) (fun x => (A.frame x.1).width x.2.1)
        (fun x c => ∑ k ∈ L.marks c with M k = x.1, (L.frame c k).width x.2.1) l (by rw [Sum.getRight_inr, erase]; simp [D, mul_comm]) using 2
      simp only [← f.hilbert_eq (n _), f.hilbert_empty (pos _), Fintype.prod_prod_type, prod_const, card_univ, Fintype.card_fin, Fin.prod_univ_two]
      simp [DimGroup.vol, widths, mul_pow]; all_goals rfl) (by rintro (_ | b) k; simp at k; rw [Sum.getRight_inr, erase]; simp [subset_iff, s₀]) (by simp [s₀]) (by simp [subset_iff])
      (base := fun s => f.modular (n s) fun v => le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Frame.width_pos _).le))
  have w (s : Finset I) : widths L A M (s₀.disjSum s) = fun v => (A.frame v).width + ((fun _ => X.margin v) + ∑ i ∈ s with z i = v, h i) := by
    ext1 v; simp only [widths, sum_disjSum, sum_filter]; congr 2
    · ext a; simp only [margin, card_filter, Fintype.sum_sigma, Nat.cast_sum, mul_sum, sum_mul, s₀, sum_product, Finset.sum_apply]
      refine sum_congr rfl fun b _ => ?_; rw [sum_comm' (t' := univ.map (j b)) (s' := fun _ => univ.map .some) (by simp [L]), sum_map]
      refine sum_congr rfl fun i _ => ?_; by_cases e : X.π b i = v <;> simp [L, t.width, M, j, e, D]; ring
    · simp [L, t.width, M]; congr!
  have d (F : Finset (B × Option D ⊕ I) → ℝ) : delta F (s₀.disjSum univ) (univ.map .inr) = delta (F <| s₀.disjSum ·) univ univ := by
    suffices ∀ t s : Finset I, delta F (s₀.disjSum s) (t.map .inr) = delta (F <| s₀.disjSum ·) s t from this ..
    intro t; induction t using Finset.induction with
    | empty => simp
    | insert i t n h => intro s; rw [map_insert, delta_insert _ (by simpa), delta_insert _ n, ← h, ← h]; congr 2; ext (_ | _) <;> simp
  simpa only [d, ← f.hilbert_eq (n _), w] using key

end Scene
end SteinbergForms.Cycle.Flat
