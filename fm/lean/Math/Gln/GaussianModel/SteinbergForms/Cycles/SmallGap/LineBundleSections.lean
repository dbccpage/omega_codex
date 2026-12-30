import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.OperatorMatrices
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.FormAxioms
import Gln.GaussianModel.SteinbergForms.Cycles.BundleApproximation.Cone

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι a b c : Type} [MulAction G P] [Fintype ι] [Fintype a] [Fintype b]
  [Fintype c] {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U : Set Site} {E E' E'' : 𝒜.Line} {x y : Op K} {L : a → 𝒜.Line} {L' : b → 𝒜.Line}
  {L'' : c → 𝒜.Line} {f f' : Matrix b a (Op K)} {g : Matrix c b (Op K)}
set_option linter.unusedSectionVars false

theorem mem_ker {N : Lin} {f : N.Map a b} {v} : v ∈ f.ker ↔ f v = 0 := by simp

def directSumSub₄ (X : a → Ω.Sub Unit) : Ω.Sub a := inter fun i => (X i).comap (.pull fun _ => i)

@[simp] theorem mem_piSubspace {X : a → Ω.Sub Unit} {v} : v ∈ directSumSub₄ X ↔ ∀ i, (fun _ => v i) ∈ X i := by simp [directSumSub₄]
theorem piSubspace_mono {X Y : a → Ω.Sub Unit} (l : ∀ i, X i ≤ Y i) : directSumSub₄ X ≤ directSumSub₄ Y := fun _ m => mem_piSubspace.2 fun i => l i (mem_piSubspace.1 m i)
theorem piSubspace_inf (X Y : a → Ω.Sub Unit) : directSumSub₄ X ⊓ directSumSub₄ Y = directSumSub₄ fun i => X i ⊓ Y i := by ext; simp [forall_and]
theorem pow_eq_piSubspace_const (Q : Ω.Sub Unit) : Q.pow a = directSumSub₄ fun _ => Q := by ext; simp

theorem piSubspace_sup (X Y : a → Ω.Sub Unit) : directSumSub₄ X ⊔ directSumSub₄ Y = directSumSub₄ fun i => X i ⊔ Y i := by
  ext x; simp only [Lin.Sub.mem_sup, mem_piSubspace]
  refine ⟨fun ⟨_, a, _, b, e⟩ i => ⟨_, a i, _, b i, e ▸ rfl⟩, fun h => ?_⟩
  choose y a z b e using h; exact ⟨(y · ()), a, (z · ()), b, funext fun i => congrFun (e i) ()⟩

theorem forms_image (f : Matrix b a (Op Ω)) : Forms.image f = (mat f).range := by
  classical
  have m (j) (v : b → Ω.M) : v ∈ (inter fun i => (f i j).graph.comap (.pull (Sum.map id fun _ => i)) : Ω.Sub (Unit ⊕ b)).map .snd ↔ ∃ u, (f · j u) = v := by
    have k (x : Op Ω) (w) : w ∈ x.graph ↔ x (w (.inl ())) = w (.inr ()) := by rw [← Sum.elim_comp_inl_inr w]; exact Op.rel_graph
    simpa [k, funext_iff] using ⟨fun ⟨w, h, e⟩ => ⟨_, fun i => (h i).trans (e i)⟩, fun ⟨u, h⟩ => ⟨Sum.elim (fun _ => u) v, h, fun _ => rfl⟩⟩
  refine le_antisymm (Finset.sup_le fun j _ v h => ?_) (Lin.Map.image_le_iff.2 fun v _ => Lin.Map.mem_preimage.2 ?_)
  · obtain ⟨u, rfl⟩ := (m j v).1 h; exact Lin.Map.mem_image.2 ⟨Pi.single j u, trivial, funext (Twigs.mat_single f j u)⟩
  · rw [mat_apply, ← Finset.sum_fn]; exact sum_mem fun j h => Finset.le_sup (α := Ω.Sub b) h ((m j _).2 ⟨_, rfl⟩)

structure Real (𝒜 : FormsOn K ι F) where
  lines : Finset 𝒜.Line
  U : Set Site
  M : 𝒜.Line → Tuple Ω G P ι
  tests : Finset (Frame Ω G P × Cell G)
  sec : 𝒜.Sections U (a := lines) (·.1) (M ·.1) tests
  isLine : ∀ L ∈ lines, 𝒜.IsLine L
  frame : ∀ L ∈ lines, ∀ i, (M L).frame i ∈ F.frames ∧ Disjoint U ((M L).frame i).sites ∧ ∀ s, ((M L).frame i).width s = 𝒜.width L (i, s)

structure Ample (A : Set Site) (E : 𝒜.Line) : Prop where
  isLine : 𝒜.IsLine E
  pos : ∀ s, 0 < 𝒜.width E s
  off : Disjoint A (𝒜.sites E)

variable (𝒜 A) in
def large : Filter (Real 𝒜) where
  sets := {p | ∃ (s : Finset 𝒜.Line) (V : Set Site) (t : _), (∀ L ∈ s, Ample A L) ∧ V.Countable ∧ Disjoint A V ∧ ∀ R : Real 𝒜, s ⊆ R.lines → V ⊆ R.U → t ⊆ R.tests → R ∈ p}
  univ_sets := ⟨∅, ∅, ∅, by simp⟩
  sets_of_superset | ⟨s, V, t, a, b, c, h⟩, l => ⟨s, V, t, a, b, c, fun R x y z => l (h R x y z)⟩
  inter_sets := by
    classical
    rintro _ _ ⟨s, V, t, a, b, c, h⟩ ⟨s', V', t', a', b', c', h'⟩
    refine ⟨s ∪ s', V ∪ V', t ∪ t', Finset.forall_mem_union.2 ⟨a, a'⟩, b.union b', c.union_right c', ?_⟩
    simp +contextual [Finset.union_subset_iff, h, h']

theorem exists_real [Fact 𝒜.Tied] {p : Real 𝒜 → Prop} (h : ∀ᶠ R in large 𝒜 A, p R) (E : 𝒜.Line) (N : Option (Tuple Ω G P ι))
    (n : ∀ M ∈ N, M.sites ⊆ A ∧ ∀ i, M.frame i ∈ F.frames ∧ ∀ s, (M.frame i).width s = 𝒜.width E (i, s)) : ∃ R, p R ∧ ∀ M ∈ N, R.M E = M := by
  obtain ⟨s, V, t, a, c, d, h⟩ := h
  have u := c.union (s.countable_toSet.biUnion fun L _ => 𝒜.countable L)
  have (L : 𝒜.Line) : ∃ M : Tuple Ω G P ι, (L = E → ∀ M' ∈ N, M = M') ∧ (L ∈ s → ∀ i, M.frame i ∈ F.frames ∧
      Disjoint (V ∪ ⋃ L ∈ s, 𝒜.sites L) (M.frame i).sites ∧ ∀ s, (M.frame i).width s = 𝒜.width L (i, s)) := by
    by_cases k : L = E ∧ ∃ M, M ∈ N
    · obtain ⟨rfl, M, m⟩ := k
      exact ⟨M, fun _ _ => Option.mem_unique m, fun _ i => ((n M m).2 i).imp_right
        (.intro ((d.union_right (Set.disjoint_iUnion₂_right.2 (a · · |>.off))).symm.mono_right ((M.subset_sites i).trans (n M m).1)))⟩
    classical
    obtain ⟨M, m, w, o⟩ := F.exists_tuple u (w := fun i j => if L ∈ s then 𝒜.width L (i, j) else 1) fun i j => by dsimp; split; exacts [(a L ‹_›).pos _, one_pos]
    exact ⟨M, fun e M m => (k ⟨e, M, m⟩).elim, fun l i => ⟨m i, o.mono_right (M.subset_sites i), by simp [w, l]⟩⟩
  choose M e m using this
  obtain ⟨sec⟩ := (Fact.out : 𝒜.Tied).sections (a := s) (·.1) (M ·.1) u (fun L => ⟨(a _ L.2).isLine, fun _ m => .inr (Set.mem_biUnion L.2 m)⟩) (fun L => m _ L.2) t
    t.countable_toSet
  exact ⟨⟨s, _, M, t, sec, (a · · |>.isLine), m⟩, h _ le_rfl Set.subset_union_left le_rfl, e E rfl⟩

instance [Fact 𝒜.Tied] : (large 𝒜 A).NeBot := ⟨fun e => (exists_real (p := fun _ => False) (e ▸ eventually_bot) 1 none (by simp)).elim fun _ => And.left⟩

theorem Ample.large (h : Ample A E) : ∀ᶠ R in large 𝒜 A, E ∈ R.lines := ⟨{E}, ∅, ∅, by simpa⟩
theorem large_subset (c : U.Countable) (d : Disjoint A U) : ∀ᶠ R in large 𝒜 A, U ⊆ R.U := ⟨∅, U, ∅, by simp [c, d]⟩
theorem large_test (t) : ∀ᶠ R in large 𝒜 A, t ∈ R.tests := ⟨∅, ∅, {t}, by simp⟩

namespace Real
variable (R : Real 𝒜)

structure Form (E E' : 𝒜.Line) (x : Op K) : Prop where
  source : E ∈ R.lines
  target : E' ∈ R.lines
  mem : x ∈ 𝒜.Hom E E'
  on : On R.U x.graph

def Mat (L : a → 𝒜.Line) (L' : b → 𝒜.Line) (f : Matrix b a (Op K)) : Prop := (∀ j, L j ∈ R.lines) ∧ (∀ i, L' i ∈ R.lines) ∧ ∀ i j, R.Form (L j) (L' i) (f i j)

open Classical in
def op (E E' : 𝒜.Line) (x : Op K) : Op Ω := if h : E ∈ R.lines ∧ E' ∈ R.lines then R.sec.map ⟨E, h.1⟩ ⟨E', h.2⟩ x else 0
def map (L : a → 𝒜.Line) (L' : b → 𝒜.Line) (f : Matrix b a (Op K)) : Ω.Map a b := mat (.of fun i j => R.op (L j) (L' i) (f i j))
def space (L : a → 𝒜.Line) : Ω.Sub a := directSumSub₄ fun i => (R.op (L i) (L i) 1).range

variable {R}

theorem form_one (h : E ∈ R.lines) : R.Form E E 1 := ⟨h, h, 𝒜.one_mem_iff.2 (R.isLine _ h), op_one⟩
theorem form_zero (h : E ∈ R.lines) (k : E' ∈ R.lines) : R.Form E E' 0 := ⟨h, k, zero_mem _, op_zero⟩

namespace Form
variable (h : R.Form E E' x)
include h

theorem eq : R.op E E' x = R.sec.map ⟨E, h.1⟩ ⟨E', h.2⟩ x := by simp [op, h.1, h.2]
theorem add (k : R.Form E E' y) : R.Form E E' (x + y) := ⟨h.1, h.2, add_mem h.3 k.3, op_add h.4 k.4⟩
theorem sub (k : R.Form E E' y) : R.Form E E' (x - y) := ⟨h.1, h.2, sub_mem h.3 k.3, op_sub h.4 k.4⟩
theorem mul (k : R.Form E'' E y) : R.Form E'' E' (x * y) := ⟨k.1, h.2, 𝒜.comp_mem h.3 k.3, op_mul h.4 k.4⟩
theorem op_add (k : R.Form E E' y) : R.op E E' (x + y) = R.op E E' x + R.op E E' y := by
  rw [h.eq, k.eq, (h.add k).eq]; exact R.sec.map_add _ ⟨h.3, h.4⟩ _ ⟨k.3, k.4⟩
theorem op_sub (k : R.Form E E' y) : R.op E E' (x - y) = R.op E E' x - R.op E E' y := eq_sub_of_add_eq (by rw [← (h.sub k).op_add k, sub_add_cancel])
theorem op_mul (k : R.Form E'' E y) : R.op E'' E' (x * y) = R.op E E' x * R.op E'' E y := by
  rw [h.eq, k.eq, (h.mul k).eq]; exact R.sec.map_mul (q := ⟨E, h.1⟩) _ ⟨k.3, k.4⟩ _ ⟨h.3, h.4⟩

end Form

@[simp] theorem op_zero' : R.op E E' 0 = 0 := by
  by_cases h : E ∈ R.lines ∧ E' ∈ R.lines
  exacts [by simpa using (form_zero h.1 h.2).op_sub (form_zero h.1 h.2), by simp only [op, h, dite_false]]

theorem form_sum {x : a → Op K} (h : E ∈ R.lines) (k : E' ∈ R.lines) (m : ∀ i, R.Form E E' (x i)) (s : Finset a) :
    R.Form E E' (∑ i ∈ s, x i) ∧ R.op E E' (∑ i ∈ s, x i) = ∑ i ∈ s, R.op E E' (x i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using form_zero h k
  | cons i s _ r => simp only [Finset.sum_cons]; exact ⟨(m i).add r.1, by rw [(m i).op_add r.1, r.2]⟩

theorem mem_space (h : ∀ j, L j ∈ R.lines) {v} : v ∈ R.space L ↔ ∀ i, R.op (L i) (L i) 1 (v i) = v i :=
  mem_piSubspace.trans (forall_congr' fun i => Op.mem_range_idem (by rw [← (form_one (h i)).op_mul (form_one (h i)), mul_one]))

@[simp] theorem map_zero : R.map L L' 0 = 0 := by ext; simp [map]

theorem map_diagonal [DecidableEq a] {L' : a → 𝒜.Line} (x : a → Op K) (v) : R.map L L' (.diagonal x) v = fun i => R.op (L i) (L' i) (x i) (v i) :=
  funext fun i => (Fintype.sum_eq_single i fun j n => by simp [n.symm]).trans (by simp)

theorem mat_diagonal [DecidableEq a] {L' : a → 𝒜.Line} {x : a → Op K} (h : ∀ i, R.Form (L i) (L' i) (x i)) : R.Mat L L' (.diagonal x) :=
  ⟨(h · |>.1), (h · |>.2), fun i j => by obtain rfl | n := eq_or_ne i j; simpa using h i; simpa [n] using form_zero (h j).1 (h i).2⟩

namespace Mat
variable (h : R.Mat L L' f)
include h

theorem mul (k : R.Mat L' L'' g) : R.Mat L L'' (g * f) := ⟨h.1, k.2.1, fun i j => (form_sum (h.1 j) (k.2.1 i) (fun l => (k.2.2 i l).mul (h.2.2 l j)) _).1⟩
theorem sub (k : R.Mat L L' f') : R.Mat L L' (f - f') := ⟨h.1, h.2.1, fun i j => (h.2.2 i j).sub (k.2.2 i j)⟩

theorem map_mul (k : R.Mat L' L'' g) (v) : R.map L' L'' g (R.map L L' f v) = R.map L L'' (g * f) v := by
  rw [← Lin.Map.comp_apply, map, map, ← mat_mul, map]; congr 2; ext1 i j
  exact ((form_sum (h.1 j) (k.2.1 i) (fun l => (k.2.2 i l).mul (h.2.2 l j)) _).2.trans (Finset.sum_congr rfl fun l _ => (k.2.2 i l).op_mul (h.2.2 l j))).symm

theorem map_sub (k : R.Mat L L' f') (v) : R.map L L' (f - f') v = R.map L L' f v - R.map L L' f' v := by ext; simp [map, (h.2.2 _ _).op_sub (k.2.2 _ _)]

theorem mem (v) : R.map L L' f v ∈ R.space L' := by
  classical
  exact (mem_space h.2.1).2 fun i => by
    have := h.map_mul (mat_diagonal fun i => form_one (h.2.1 i)) v; rw [map_diagonal] at this; simpa using congrFun this i

theorem image : (R.map L L' f).image (R.space L) = (R.map L L' f).range := by
  classical
  have k := mat_diagonal fun i => form_one (h.1 i)
  exact le_antisymm (Lin.Map.image_mono _ le_top) (Lin.Map.image_le_iff.2 fun v _ => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, k.mem v, by rw [k.map_mul h]; simp⟩))

theorem rk_range : rk (R.map L L' f).range = R.sec.scale * 𝒜.len L f := by
  simp only [map, ← forms_image, (h.2.2 _ _).eq]
  exact R.sec.rk_eq (fun j => ⟨_, h.1 j⟩) (fun i => ⟨_, h.2.1 i⟩) f fun i j => ⟨(h.2.2 i j).3, (h.2.2 i j).4⟩

theorem exc_ker_eq_scale_mul_len : exc (R.space L) (R.map L L' f).ker = R.sec.scale * 𝒜.len L f := by rw [← Lin.Map.rk_image, h.image, h.rk_range]

theorem excess_range_ker (k : R.Mat L' L'' g) : exc (R.map L L' f).range (R.map L' L'' g).ker = R.sec.scale * 𝒜.len L (g * f) := by
  rw [← Lin.Map.rk_image, ← (h.mul k).rk_range, ← Lin.Map.image_comp]; congr; exact Lin.Map.ext (h.map_mul k)

end Mat
end Real

theorem large_form (h : Ample A E) (k : Ample A E') (m : x ∈ 𝒜.Hom E E') (o : On Aᶜ x.graph) : ∀ᶠ R in large 𝒜 A, R.Form E E' x := by
  obtain ⟨V, l, c, o⟩ := On.exists_countable o
  filter_upwards [h.large, k.large, large_subset c (Set.subset_compl_iff_disjoint_left.1 l)] with R a b s using ⟨a, b, m, On.mono o s⟩

theorem large_mat (h : ∀ j, Ample A (L j)) (k : ∀ i, Ample A (L' i)) (m : 𝒜.IsMap L L' f) (o : ∀ i j, On Aᶜ (f i j).graph) : ∀ᶠ R in large 𝒜 A, R.Mat L L' f :=
  (eventually_all.2 (h · |>.large)).and ((eventually_all.2 (k · |>.large)).and (eventually_all.2 fun i => eventually_all.2 fun j => large_form (h j) (k i) (m i j) (o i j)))

theorem on_all {N : Lin} [Tensor N] {n : Type} [Finite n] (X : N.Sub n) : On ∅ᶜ X := have ⟨_, _, o⟩ := exists_on X; On.mono o (by simp)

theorem Real.ample {R : Real 𝒜} (h : E ∈ R.lines) : Ample ∅ E :=
  ⟨R.isLine _ h, fun s => (R.frame _ h s.1).2.2 s.2 ▸ Frame.width_pos .., by simp⟩

theorem rk_piSubspace (X : a → Ω.Sub Unit) : rk (directSumSub₄ X) = ∑ i, rk (X i) := by
  rw [← rk_pi, ← rk_reindex (X := Lin.Sub.pi X) (.prodPUnit a)]; congr 1; ext; simp

theorem Real.rk_space (R : Real 𝒜) (h : ∀ j, L j ∈ R.lines) : rk (R.space L) = R.sec.scale * ∑ j, Forms.vol G.m (𝒜.width (L j)) := by
  rw [space, rk_piSubspace, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  simpa [map, 𝒜.len_line (form_one (h j)).3] using (mat_diagonal fun _ : Unit => form_one (h j)).rk_range

theorem len_le_zero {h : Matrix a c (Op K)} (m : 𝒜.IsMap (fun _ => E) L h) (l : 𝒜.IsLine E) (n : ¬Ample ∅ E) : 𝒜.len (fun _ => E) h ≤ 0 := by
  classical
  obtain ⟨s, z⟩ : ∃ s, 𝒜.width E s ≤ 0 := by by_contra! z; exact n ⟨l, z, by simp⟩
  have one : 𝒜.IsMap (fun _ : c => E) (fun _ => E) 1 := fun i j => by rw [Matrix.one_apply]; split; exacts [𝒜.one_mem_iff.2 l, zero_mem _]
  refine le_trans (by simpa using 𝒜.len_left (g := h) one (by simpa)) ((𝒜.len_le one fun _ => le_rfl).trans_eq (mul_eq_zero_of_left ?_ _))
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [z, G.m_pos.ne'])

theorem Real.Mat.ker_le [Fact 𝒜.Tied] {R : Real 𝒜} {g : Matrix c a (Op K)} (h : R.Mat L L' f) (k : R.Mat L L'' g) (l : (mat f).ker ≤ (mat g).ker) {v}
    (m : v ∈ R.space L) (z : R.map L L' f v = 0) : R.map L L'' g v = 0 := by
  have both : R.Mat L (Sum.elim L' L'') (f.fromRows g) := ⟨h.1, Sum.forall.2 ⟨h.2.1, k.2.1⟩, Sum.forall.2 ⟨h.2.2, k.2.2⟩⟩
  have le : 𝒜.len L (f.fromRows g) ≤ 𝒜.len L f := le_of_forall_pos_le_add fun ε p => by
    obtain ⟨n, E, u, line, mu, zero, span⟩ := 𝒜.exists_kernel (fun j => R.isLine _ (h.1 j)) (fun i j => (h.2.2 i j).3) ε p
    have big := large_mat (ample <| both.1 ·) (ample <| both.2.1 ·) (fun i j => (both.2.2 i j).3) fun _ _ => on_all _
    have total {R : Real 𝒜} (h : ∀ j, L j ∈ R.lines) := R.rk_space h
    by_cases e : Ample ∅ E; swap
    · obtain ⟨R, r⟩ := big.exists
      linarith [len_le_zero mu line e, le_of_mul_le_mul_left (r.exc_ker_eq_scale_mul_len.ge.trans ((excess_le_rk₂ ..).trans (total r.1).le)) R.sec.scale_pos]
    obtain ⟨R, r, s⟩ := (big.and (large_mat (fun _ => e) (ample <| h.1 ·) mu fun _ _ => on_all _)).exists
    have gu : g * u = 0 := Twigs.mat_injective (Lin.Map.ext fun w => by
      rw [mat_mul, Twigs.mat_zero]; exact (Small.mem_ker (f := mat g)).1 (l ((Small.mem_ker (v := mat u w)).2 (by rw [← Lin.Map.comp_apply, ← mat_mul, zero, Twigs.mat_zero]; rfl))))
    have i := rk_mono (show (R.map _ L u).range ≤ R.space L ⊓ (R.map L _ (f.fromRows g)).ker from Lin.Map.image_le_iff.2 fun w _ =>
      Lin.Map.mem_preimage.2 ⟨s.mem w, Small.mem_ker.2 (by rw [s.map_mul r]; simp [zero, gu])⟩)
    have j := r.exc_ker_eq_scale_mul_len; rw [excess_eq_rank_sub_rank_inf₂, total r.1] at j; rw [s.rk_range] at i
    exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left span R.sec.scale_pos.le]) R.sec.scale_pos
  have i := mul_le_mul_of_nonneg_left le R.sec.scale_pos.le
  rw [← both.exc_ker_eq_scale_mul_len, ← h.exc_ker_eq_scale_mul_len, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sub_le_sub_iff_left] at i
  have e := eq_of_le_of_rk_le (inf_le_inf_left _ fun w m => Small.mem_ker.2 (funext fun i => congrFun (Small.mem_ker.1 m) (.inl i))) i
  exact funext fun i => congrFun (Small.mem_ker.1 (e.ge ⟨m, Small.mem_ker.2 z⟩).2) (.inr i)

variable [DecidableEq a] {R : Real 𝒜} {g : Matrix c a (Op K)} {z : Op K}
open Matrix (diagonal)

@[simp] theorem mat_diagonal (x : a → Op K) (v) : mat (diagonal x) v = fun i => x i (v i) :=
  funext fun i => (Fintype.sum_eq_single i fun j n => by simp [n.symm]).trans (by simp)

theorem Real.Mat.ker_le' [Fact 𝒜.Tied] (h : R.Mat L L' f) (k : R.Mat L L'' g) (l : (mat f).ker ≤ (mat g).ker) {v} (z : R.map L L' f v = 0) : R.map L L'' g v = 0 := by
  have one := Real.mat_diagonal fun i => Real.form_one (h.1 i)
  have := h.ker_le k l (one.mem v) (by rw [one.map_mul h]; simpa)
  rw [one.map_mul k] at this; simpa

theorem Real.Mat.injOn [Fact 𝒜.Tied] {L' : a → 𝒜.Line} (h : R.Mat L L' (diagonal fun _ => z)) (u : IsUnit z) {x y} (p : x ∈ R.space L) (q : y ∈ R.space L)
    (e : R.map L L' (diagonal fun _ => z) x = R.map L L' (diagonal fun _ => z) y) : x = y := by
  have := h.ker_le' (Real.mat_diagonal fun i => Real.form_one (h.1 i)) (fun w m => by
    simp only [Small.mem_ker, Small.mat_diagonal] at m ⊢; ext j; simpa [← Op.mul_apply] using congrArg u.unit⁻¹.1 (congrFun m j)) (v := x - y) (by simp [e])
  rwa [Real.map_diagonal, funext ((Real.mem_space h.1).1 (sub_mem p q)), sub_eq_zero] at this

end SteinbergForms.Cycle.Small
