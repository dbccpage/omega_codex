import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.CountableEmbeddings
import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.Compression

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois Maass SteinbergForms.Cycle
open RankTwoForms (ValuedField)

variable {G : DimGroup}

set_option maxHeartbeats 800000 in
open Flat Minors.Modules Function in
variable (G) in
theorem exists_distributes (u : ℝ) (L : ℕ) : ∃ w : ℝ, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth]
    {F : S.Ground} {Y : Sheaf Ω G P Unit} {U v M l} {N : Tuple Ω G P Unit}, Y.IsBundle F u → Y.LiesOn U → U.Countable → IsPath F v (U ∪ N.sites) (M :: l) →
      l.length ≤ L → Disjoint U N.sites → N.frame () ∈ F.frames → (∀ a, w ≤ (N.frame ()).width a) →
        ∀ g, Distributes ((spaces (M :: l) ⊓ (N.space ⊓ Y.space) ⊓ ·) '' {x | x ∈ Y.null N id g :: links M l N 1}) := by
  classical
  obtain ⟨w, one, split⟩ := exists_splitsAt G Unit u
  let m : ℝ := (2 * G.m * (L + 1 + 1) + 1) * (w + w)
  refine ⟨w + (L + 1) + m, ?_⟩
  intro Ω _ _ _ P _ S _ F Y U v M l N b o count p len off mem big g
  let T (j : Fin (l.length + 1)) := (M :: l).get j
  have slim j : (T j).IsSlim F v ∧ Disjoint (U ∪ N.sites) (T j).sites := p.pairwise.1 _ (List.get_mem ..)
  let Z : Tuple Ω G P (Fin (l.length + 1)) := ⟨fun e => (T e).frame (), fun j k e =>
    (e.lt_or_gt.elim (List.pairwise_iff_get.1 p.pairwise.2 _ _) fun h => (List.pairwise_iff_get.1 p.pairwise.2 _ _ h).symm).mono (Tuple.subset_sites ..) (Tuple.subset_sites ..)⟩
  have d : Disjoint Z.sites N.sites := Set.disjoint_iUnion_left.2 fun e => ((slim e).2.mono Set.subset_union_right ((T e).subset_sites ())).symm
  let A := Z.sum N d
  let X : Scene (Fin (l.length + 1) ⊕ Unit) (Fin (l.length + 1)) (fun _ : Unit => Unit) S := ⟨⟨fun e => e.lastCases (.inr ()) fun j => .inl j.succ, .inl, fun e => (T e).cell (), Sum.inl_injective,
    Sum.elim (fun e => l.length + 1 - e) 0, fun j => by cases j using Fin.lastCases <;> simp; omega⟩, fun _ => Y, fun _ _ => .inr (), fun _ => g, fun _ => U, w, by positivity,
      inferInstance, fun _ => count, Subsingleton.pairwise, fun _ => o, fun _ => split b⟩
  have far : Disjoint X.sites A.sites := Set.disjoint_iUnion_left.2 fun _ => Set.disjoint_iUnion_right.2 <| Sum.forall.2
    ⟨fun j => (slim j).2.mono Set.subset_union_left ((T j).subset_sites ()), fun k => off.mono_right (N.subset_sites k)⟩
  have margin x : X.margin x ≤ m := by
    rw [Scene.margin, show m = (2 * G.m * (L + 1 + 1) + 1) * (1 : ℕ) * (w + w) by simp [m]]; gcongr
    exacts [by simpa, card_le_univ _]
  have load x a : S.bound * X.load x a ≤ #{e | X.src e = x ∨ X.tip e = x} / 2 := by
    simp only [Forest.load, Finset.sum_apply, mul_sum]
    exact (sum_le_card_nsmul _ _ (1 / 2) fun e _ => by simp only [X]; linarith [(slim e).1.peak () a]).trans (le_of_eq (by simp [div_eq_mul_inv]; congr))
  have spare a : w + S.bound * X.load (.inr ()) a ≤ (A.frame (.inr ())).width a - X.margin (.inr ()) := by
    have : (#{e | X.src e = .inr () ∨ X.tip e = .inr ()} : ℝ) ≤ L + 1 := mod_cast (card_le_univ _).trans (by simpa)
    linarith [load (.inr ()) a, margin (.inr ()), L.cast_nonneg (α := ℝ), show _ ≤ (A.frame (.inr ())).width a from big a]
  have nonneg x a : 0 ≤ S.bound * X.load x a := mul_nonneg S.bound_pos.le ((sum_nonneg fun _ _ => Cell.peak_nonneg _ : 0 ≤ X.load x) a)
  have all x a : max 1 (S.bound * X.load x a) ≤ (A.frame x).width a - X.margin x := by
    obtain j | _ := x; swap; exact (spare a).trans' (max_le (le_add_of_le_of_nonneg one (nonneg ..)) (le_add_of_nonneg_left (by positivity)))
    rw [show X.margin (.inl j) = 0 by simp [Scene.margin, X], sub_zero]
    refine (max_le le_rfl ((load ..).trans ((div_le_one two_pos).2 (Nat.cast_le_ofNat.2 ((card_le_card (t := {⟨j - 1, by omega⟩, j}) fun k h => ?_).trans card_le_two))))).trans
      ((slim j).1.width () a).1
    obtain h | h := (mem_filter.1 h).2; swap; simp [Sum.inl.inj h]
    cases k using Fin.lastCases <;> simp [X] at h; subst h; exact mem_insert_self ..
  obtain ⟨A₀, f⟩ := exists_fresh S X.countable' (w := fun x a => (A.frame x).width a - X.margin x) fun x a => one_pos.trans_le (le_of_max_le_left (all x a))
  have fits : X.Fits A₀ := ⟨⟨⟨f.mem, A₀.disjoint⟩, fun e => by simpa using! small_about ((slim e).1.small ()) 1, fun x a => f.width x ▸ le_of_max_le_right (all x a)⟩, f.off,
    fun _ _ a => f.width _ ▸ (le_add_of_nonneg_right (nonneg ..)).trans (spare a)⟩
  have key := (fits.flat (I := Empty) Empty.elim (h := 1) (·.elim) (Sum.forall.2 ⟨fun k a => f.width _ ▸ (lt_add_of_pos_left _ X.pos).trans_le (spare a), (·.elim)⟩)).1
  dsimp only at key
  rw [fits.hilbert_eq (N := A) ⟨far, Sum.forall.2 ⟨fun _ => F.subset ((slim _).1.mem _), fun _ => F.subset mem⟩, fun x => by ext; simp [f.width]⟩] at key
  obtain ⟨hom, e⟩ := Scene.modular_iff (𝒢 := univ) far
  refine ((e.1 key).distributes hom).mono ?_
  dsimp only at hom; clear e key fits f all spare load nonneg margin
  have whole : spaces (M :: l) ⊓ (N.space ⊓ Y.space) = X.space ⊓ A.space := eq_of_forall_le_iff fun _ => by
    simp only [A, Tuple.sum_space, Scene.space, _root_.le_inf_iff, Finset.le_inf_iff, mem_univ, true_imp_iff, le_spaces, List.forall_mem_iff_get]
    simp only [Tuple.le_space]
    exact ⟨fun h => ⟨fun _ => h.2.2, (h.1 · ()), h.2.1⟩, fun h => ⟨fun j _ => h.2.1 j, h.2.2, h.1 ()⟩⟩
  have mem {x} e (l : x ≤ X.rel A.frame e) (h : X.space ⊓ A.space ⊓ X.rel A.frame e ≤ x) :
      X.space ⊓ A.space ⊓ x ∈ Set.range fun a : Finset _ => X.space ⊓ A.space ⊓ a.sup (X.rel A.frame) :=
    ⟨{e}, by simpa only [sup_singleton] using (inf_le_inf_left _ l).antisymm' (le_inf inf_le_left h)⟩
  have le j : X.space ⊓ A.space ≤ (T j).space := inf_le_of_right_le (Finset.le_inf fun _ _ => A.space_le (.inl j))
  have root : X.space ⊓ A.space ≤ N.space := by simp [A, inf_le_of_right_le]
  have tie {C : Tuple Ω G P Unit} j (l : X.space ⊓ A.space ≤ C.space) (e : X.rel A.frame (.inl j) = ((C.frame ()).translate 1⁻¹).D ((T j).frame ()) ((T j).cell ())) :=
    mem (x := (T j).edgeDiagonal C id 1) (.inl j) (Finset.sup_le fun _ _ => inf_le_of_right_le e.ge) (le_sup_of_le (mem_univ ()) (inf_le_inf (le_inf (le j) l) e.le))
  rintro _ ⟨x, m, rfl⟩; rw [whole]
  obtain rfl | m := List.mem_cons.1 m
  · exact mem (.inr ()) (null_le_marked Y N id g)
      ((inf_le_inf_right _ (le_inf (inf_le_of_left_le (inf_le (mem_univ ()))) root)).trans (inf_marked_le (o.mono off.subset_compl_right) id g))
  obtain rfl | ⟨j, rfl⟩ := exists_of_mem_marks m
  exacts [tie (.last _) root (by simp [Scene.rel, Forest.diag, X, A, Z]), tie j.castSucc (le j.succ) (by simp [Scene.rel, Forest.diag, X, A, Z]; rfl)]

open scoped Classical
variable {Ω K N : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P I κ : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground} {U V : Set Site} {v v' : ℝ}
  {M : Tuple Ω G P Unit}

theorem distributes_one {T l} (p : IsPath F v M.sites (T :: l)) (m : M.frame () ∈ F.frames) (w : ∀ a, 1 ≤ (M.frame ()).width a) :
    Distributes ((spaces (T :: l) ⊓ M.space ⊓ ·) '' {D | D ∈ ⊥ :: links T l M 1}) := by
  have e (N : Stop Ω G P Unit) T l : edges T (l ++ [N]) = links T l N.toTuple 1 := by
    induction l generalizing T; rfl; simp [links, -List.getLastD_eq_getLast?, List.getLastD_cons, *]
  have := IsPath.distributes (T := T) (l := l ++ [⟨M, T.cell⟩]) ((isPath_append (l := T :: l) (l' := [⟨M, T.cell⟩])).2 ⟨(p.anti (Set.empty_subset _)).mono (le_max_left v ‖(M.frame ()).width‖),
    ⟨fun _ => m, fun _ a => ⟨w a, le_max_of_le_right ((le_abs_self _).trans (norm_le_pi_norm (M.frame ()).width a))⟩, p.1.small, p.1.peak⟩,
      by simpa only [Set.empty_union] using p.disjoint.symm, trivial⟩)
  simpa only [e, spaces_cons, spaces_append, spaces_nil, inf_top_eq, inf_assoc] using this

theorem distributes_pi {α : Type} {W : α → K.Sub Unit} {s : Set (α → K.Sub Unit)} (h : ∀ d, Distributes ((W d ⊓ ·) '' ((· d) '' s))) : Distributes ((W ⊓ ·) '' s) := by
  choose L le k using h
  exact ⟨.pi .univ L, Set.image_subset_iff.2 fun Y m d _ => le d ⟨_, ⟨Y, m, rfl⟩, rfl⟩,
    fun _ a _ b _ c => funext fun d => k d _ (a d trivial) _ (b d trivial) _ (c d trivial)⟩

theorem distributes_comap [Ranked K] [Ranked N] (f : Emb K N) {X : K.Sub Unit} {s t} (l : ∀ Y ∈ s, f Y ∈ t) :
    Distributes ((f X ⊓ ·) '' t) → Distributes ((X ⊓ ·) '' s) := fun ⟨L, le, k⟩ =>
  ⟨L.comap ⟨⟨(f ·), f.map_sup⟩, f.map_inf⟩, Set.image_subset_iff.2 fun Y m => le ⟨_, l Y m, (f.map_inf ..).symm⟩,
    fun _ a _ b _ c => f.eq_iff.1 (by simpa only [Hom.map_inf, Hom.map_sup] using! k _ a _ b _ c)⟩

theorem distributes_swap [Tensor K] [Complete K] {X Y X' Y' Z : K.Sub Unit} {s : Set _} {c} (l : Y ≤ X) (l' : Y' ≤ X') (x : On Uᶜ X) (x' : On Uᶜ X') (z : On U Z) (o : ∀ A ∈ s, On U A)
    (h : ∀ A B, On U A → On U B → rk (X ⊓ A ⊔ Y ⊓ B) = c * rk (X' ⊓ A ⊔ Y' ⊓ B)) (d : Distributes ((X' ⊓ Z ⊓ ·) '' insert Y' s)) :
    Distributes ((X ⊓ Z ⊓ ·) '' insert Y s) := by
  obtain ⟨L, le, bot, top, d⟩ : ∃ L : Sublattice (K.Sub Unit), (∀ A ∈ insert Y' s, X' ⊓ Z ⊓ A ∈ L) ∧ ⊥ ∈ L ∧ X' ⊓ Z ∈ L ∧
      ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := by
    obtain ⟨L, le, d⟩ := d.insert_bot
    generalize X' ⊓ Z = T at le
    refine ⟨⟨{A | A = T ∨ A ∈ L ∧ A ≤ T}, ?_, ?_⟩, fun A m => .inr ⟨le (.inr ⟨A, m, rfl⟩), inf_le_left⟩, .inr ⟨le (.inl rfl), bot_le⟩, .inl rfl, ?_⟩ <;>
      rintro a (rfl | ⟨m, p⟩) b (e | ⟨n, q⟩) <;> try rintro c (f | ⟨u, r⟩)
    all_goals clear h le o; simp_all [L.sup_mem, L.inf_mem, inf_le_of_left_le, inf_le_of_right_le, inf_of_le_left, inf_of_le_right]
  have split {X A B : K.Sub Unit} (x : On Uᶜ X) (a : On U A) (b : On U B) : X ⊓ (A ⊔ B) = X ⊓ A ⊔ X ⊓ B := by
    simpa only [inf_comm X] using Indep.sup_inf (On.indep a x disjoint_compl_right) (On.indep b x disjoint_compl_right)
  let M : Sublattice (K.Sub Unit) := ⟨{A | On U A ∧ A ≤ Z ∧ X' ⊓ A ∈ L}, fun _ a _ b => ⟨Class.sup _ a.1 b.1, sup_le a.2.1 b.2.1, split x' a.1 b.1 ▸ L.sup_mem a.2.2 b.2.2⟩,
    fun A a B b => ⟨Class.inf _ a.1 b.1, inf_le_of_left_le a.2.1, inf_inf_distrib_left X' A B ▸ L.inf_mem a.2.2 b.2.2⟩⟩
  have y := le Y' (.inl rfl)
  have cut {A} (m : A ∈ M) : Y' ⊓ A = X' ⊓ Z ⊓ Y' ⊓ (X' ⊓ A) := by have := m.2.1; clear * - this l'; order
  have mem {A} (m : A ∈ M) : Y' ⊓ A ∈ L := cut m ▸ L.inf_mem y m.2.2
  have join' {A B} (a : A ∈ M) (b : B ∈ M) : Y' ⊓ (A ⊔ B) = Y' ⊓ A ⊔ Y' ⊓ B := by rw [cut (M.sup_mem a b), cut a, cut b, split x' a.1 b.1, d _ y _ a.2.2 _ b.2.2]
  have join {A B} (a : A ∈ M) (b : B ∈ M) : Y ⊓ (A ⊔ B) = Y ⊓ A ⊔ Y ⊓ B := by
    have k {B} (m : B ∈ M) : rk (Y ⊓ B) = c * rk (Y' ⊓ B) := by simpa using h ⊥ B (Class.bot _) m.1
    have e (Y : K.Sub Unit) := inf_inf_distrib_left Y A B ▸ rk_sup_add_inf (Y ⊓ A) (Y ⊓ B)
    refine (eq_of_le_of_rk_le le_inf_sup (le_of_eq ?_)).symm
    rw [k (M.sup_mem a b), join' a b]; linear_combination c * e Y' - e Y + k (M.inf_mem a b) - k a - k b
  let Q : Sublattice (K.Sub Unit × K.Sub Unit) := ⟨{p | p.1 ∈ M ∧ p.2 ∈ M ∧ p.1 ≤ p.2}, fun _ a _ b => ⟨M.sup_mem a.1 b.1, M.sup_mem a.2.1 b.2.1, sup_le_sup a.2.2 b.2.2⟩,
    fun _ a _ b => ⟨M.inf_mem a.1 b.1, M.inf_mem a.2.1 b.2.1, inf_le_inf a.2.2 b.2.2⟩⟩
  let f (p : K.Sub Unit × K.Sub Unit) := X ⊓ p.1 ⊔ Y ⊓ p.2
  let g (p : K.Sub Unit × K.Sub Unit) := X' ⊓ p.1 ⊔ Y' ⊓ p.2
  have mono : Monotone f := fun _ _ l => sup_le_sup (inf_le_inf_left _ l.1) (inf_le_inf_left _ l.2)
  have r {p} (m : p ∈ Q) : rk (f p) = c * rk (g p) := h _ _ m.1.1 m.2.1.1
  have inside {p} (m : p ∈ Q) : g p ∈ L := L.sup_mem m.1.2.2 (mem m.2.1)
  have sup {p q} (a : p ∈ Q) (b : q ∈ Q) : f (p ⊔ q) = f p ⊔ f q ∧ g (p ⊔ q) = g p ⊔ g q :=
    ⟨congr($(split x a.1.1 b.1.1) ⊔ $(join a.2.1 b.2.1)).trans (sup_sup_sup_comm ..), congr($(split x' a.1.1 b.1.1) ⊔ $(join' a.2.1 b.2.1)).trans (sup_sup_sup_comm ..)⟩
  have inf' {p q} (a : p ∈ Q) (b : q ∈ Q) : g (p ⊓ q) = g p ⊓ g q := by
    rw [d _ (inside a) _ b.1.2.2 _ (mem b.2.1), inf_comm (g p), inf_comm (g p), d _ b.1.2.2 _ a.1.2.2 _ (mem a.2.1), d _ (mem b.2.1) _ a.1.2.2 _ (mem a.2.1)]
    refine le_antisymm (sup_le_sup (le_sup_of_le_left fun _ m => ⟨⟨m.1, m.2.2⟩, m.1, m.2.1⟩) (le_sup_of_le_right fun _ m => ⟨⟨m.1, m.2.2⟩, m.1, m.2.1⟩)) ?_
    exact sup_le (sup_le_sup (fun _ m => ⟨m.1.1, m.2.2, m.1.2⟩) fun _ m => ⟨m.2.1, m.2.2, b.2.2 m.1.2⟩)
      (le_sup_of_le_right (sup_le (fun _ m => ⟨m.1.1, a.2.2 m.2.2, m.1.2⟩) fun _ m => ⟨m.1.1, m.2.2, m.1.2⟩))
  have inf {p q} (a : p ∈ Q) (b : q ∈ Q) : f (p ⊓ q) = f p ⊓ f q := eq_of_le_of_rk_le (mono.map_inf_le ..) <| le_of_eq <| by
    have u := r (Q.sup_mem a b)
    rw [(sup a b).1, (sup a b).2] at u
    rw [r (Q.inf_mem a b), inf' a b]; linear_combination rk_sup_add_inf (f p) (f q) - c * rk_sup_add_inf (g p) (g q) - u + r a + r b
  refine ⟨⟨f '' Q, ?_, ?_⟩, Set.image_subset_iff.2 (Set.forall_mem_insert.2 ⟨⟨(⊥, Z), ⟨⟨Class.bot _, bot_le, by simpa⟩, ⟨z, le_rfl, top⟩, bot_le⟩, ?_⟩, fun A m =>
    have k : Z ⊓ A ∈ M := ⟨Class.inf _ z (o A m), inf_le_left, inf_assoc X' Z A ▸ le A (.inr m)⟩; ⟨(Z ⊓ A, Z ⊓ A), ⟨k, k, le_rfl⟩, ?_⟩⟩), ?_⟩
  · rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩; exact ⟨_, Q.sup_mem a b, (sup a b).1⟩
  · rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩; exact ⟨_, Q.inf_mem a b, inf a b⟩
  · simp [f, inf_right_comm X Z, inf_eq_right.2 l]
  · exact (sup_eq_left.2 (inf_le_inf_right _ l)).trans (inf_assoc ..).symm
  rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩ _ ⟨t, e, rfl⟩
  have u := Q.sup_mem b e; have v := Q.inf_mem a b; have w := Q.inf_mem a e
  rw [← (sup b e).1, ← inf a u, ← inf a b, ← inf a e, ← (sup v w).1]
  refine (eq_of_le_of_rk_le (mono le_inf_sup) ?_).symm
  rw [r (Q.inf_mem a u), r (Q.sup_mem v w), inf' a u, (sup b e).2, (sup v w).2, inf' a b, inf' a e, d _ (inside a) _ (inside b) _ (inside e)]

variable (S) in
def threshold (v : ℝ) (L : ℕ) (u : ℝ) : ℝ := max (exists_distributes G u (L + 1)).choose (Cyc.width G (max (partSize S v L) u))

variable (S) in
def threshold₂ (v : ℝ) (L L' : ℕ) : ℝ := Cyc.width G (max (partSize S v L) (partSize S v L'))

namespace Arm
open Factors
variable [Tensor K] [ValuedField K] [Countable I] {𝒰 : Ultrafilter I} {j : PartialFieldEmb F.const K} {a b : Arm Ω G P (I → Family K κ)}

variable (a 𝒰 j) in
abbrev IsFlat : Prop := ∀ᶠ M in wide F 1, (a.map (limit 𝒰)).Flat M (fun X => limit 𝒰 (steady j X)) ⊤ ⊥

variable (a 𝒰 j) in
abbrev IsFlatOn (big : ℝ) (y : Cyc (FieldUltrapower 𝒰 K) F) : Prop := ∀ᶠ M in wide F (max big ‖y.frame.width‖), ∀ g : G, (a.map (limit 𝒰)).Flat M (fun X => limit 𝒰 (steady j X))
  (fun _ => udiag 𝒰 K (j y.frame.space)) fun _ => (y.term ((udiag 𝒰 K).compPartialFieldEmb j)).null ((udiag 𝒰 K).compPartialFieldEmb j) ((M.frame ()).translate g⁻¹)

variable (a b 𝒰 j) in
abbrev IsFlat₂ : Prop := ∀ big, ∀ᶠ M in wide F big, ∀ g, (a.map (limit 𝒰)).Flat₂ (b.map (limit 𝒰)) M g fun X => limit 𝒰 (steady j X)

structure IsTwig (a : Arm Ω G P (I → Family K κ)) (j : PartialFieldEmb F.const K) (U : Set Site) (v : ℝ) : Prop where
  countable : U.Countable
  path : IsPath F v U (a.stop :: a.path)
  source (i d) : On U (a.source i d)
  rel (i d) : On (U ∪ a.stop.sites) (a.rel i d)
  le : a.rel ≤ a.source
  ranks (d) : ∃ (T : Stop Ω G P Unit) (v c : ℝ), T.IsSlim F v ∧ T.sites ⊆ U ∧ ∀ i A B, On Uᶜ A → On Uᶜ B →
    rk (a.source i d ⊓ A ⊔ a.rel i d ⊓ B) = c * rk (j T.space ⊓ A ⊔ j (T.edgeDiagonal a.stop.toTuple id 1) ⊓ B)

namespace IsTwig
variable (h : a.IsTwig j U v)
include h

theorem swap (O : F.Over ((udiag 𝒰 K).compPartialFieldEmb j)) (m : Cyc.Wide F (M.frame ()) 1 (U ∪ a.sites)) (d g) :
    letI top := (a.map (limit 𝒰)).top (fun X => limit 𝒰 (steady j X)) d
    letI marks := (· d) '' ((a.map (limit 𝒰)).marks M g fun X => limit 𝒰 (steady j X) : Set (Family (FieldUltrapower 𝒰 K) κ))
    ∃ x T l X t, IsPath O.ground x ∅ (T :: l) ∧ sitesOf (T :: l) ⊆ U ∪ a.sites ∧ l.length = a.path.length + 1 ∧ spaces (T :: l) = O.emb X ∧
      (∀ Y ∈ t, O.emb Y ∈ links T l (O.tuple (M.frame ())) g) ∧ (∀ Y ∈ insert X t ∪ insert top marks, On (U ∪ a.sites ∪ M.sites) Y) ∧
      ∀ {E s}, (∀ Y ∈ insert E s, On Uᶜ Y) → Distributes ((X ⊓ E ⊓ ·) '' (t ∪ s)) → Distributes ((top ⊓ E ⊓ ·) '' (marks ∪ s)) := by
  obtain ⟨T, v', c, s, sub, r⟩ := h.ranks d
  have p : IsPath F (max v v') ∅ (T :: a.stop :: a.path) := ⟨s.mono (le_max_right ..), by simp, (h.path.anti (by simpa)).mono (le_max_left ..)⟩
  have l : sitesOf (T :: a.stop :: a.path) ⊆ U ∪ a.sites := Set.union_subset_union_left _ sub
  obtain ⟨q, e, k⟩ := over_path O p
  let J := (udiag 𝒰 K).compPartialFieldEmb j
  have c₁ := T.const_space s.mem
  have c₂ := const_spaces h.path
  have c₃ := T.const_starRelations _ id 1 s.mem h.path.1.mem (h.path.2.1.mono_left sub) (s.fits s) (s.fits h.path.1)
  have o : ∀ Y ∈ (J ·) '' {X | X ∈ a.pathDiagonals M g}, On (a.sites ∪ M.sites) Y := Set.forall_mem_image.2 fun X x => J.on (a.const_starRelations M g
    (h.path.off (sites_unit M ▸ m.off.symm.mono_right le_sup_right)) (fun _ => m.mem) (fun _ => m.le) X x) ((a.take_eq_edges_and_drop_on_sites M g (k := 0) (by simp)).2 X x)
  have off : Disjoint U (a.sites ∪ M.sites) := h.path.disjoint.union_right (sites_unit M ▸ m.off.mono_left le_sup_left)
  have source : On U (limit 𝒰 a.source d) := on_ultralimit (.of_forall (h.source · d))
  have stop {W} (l : W ⊆ U) : W ∪ a.stop.sites ⊆ U ∪ a.sites ∪ M.sites := (Set.union_subset_union l le_sup_left).trans le_sup_left
  rw [show (· d) '' ((a.map (limit 𝒰)).marks M g fun X => limit 𝒰 (steady j X) : Set (Family (FieldUltrapower 𝒰 K) κ)) = insert (limit 𝒰 a.rel d) ((J ·) '' {X | X ∈ a.pathDiagonals M g}) by
    rw [marks, List.toFinset_cons, coe_insert, Set.image_insert_eq]; congr 1; ext; simp; rfl]
  refine ⟨_, _, _, _, insert (J (T.edgeDiagonal a.stop.toTuple id 1)) ((J ·) '' {X | X ∈ a.pathDiagonals M g}), q, e.trans_le l, by simp, k, ?_, ?_, fun {E t} z f => ?_⟩
  · rw [over_links O p ⟨m.1, m.2, m.3.mono_left l⟩, show links T _ M g = T.edgeDiagonal a.stop.toTuple id 1 :: a.pathDiagonals M g by rw [links, List.getLastD_cons]; rfl]
    exact Set.forall_mem_insert.2 ⟨List.mem_cons_self, Set.forall_mem_image.2 fun _ x => List.mem_map_of_mem (f := (O.emb ·)) (List.mem_map_of_mem (List.mem_cons_of_mem _ x))⟩
  · replace o Y y := On.mono (o Y y) (Set.union_subset_union_left _ (le_sup_right (a := U)))
    rintro Y ((rfl | rfl | y) | rfl | rfl | y)
    exacts [On.inl (J.on (const_spaces p) (On.mono (on_spaces _) l)), J.on c₃ (On.mono (T.on_path_relations ..) (stop sub)), o Y y,
      On.inl (Class.inf _ (On.inl source) (On.inr (J.on c₂ (on_spaces _)))), On.mono (on_ultralimit (.of_forall (h.rel · d))) (stop le_rfl), o Y y]
  rw [spaces_cons, J.map_inf c₁ c₂, inf_assoc, Set.insert_union] at f
  rw [top, Pi.inf_apply, inf_assoc, Set.insert_union]
  refine distributes_swap (U := Uᶜ) (c := c) (ultralimit_mono₄ (.of_forall (h.le · d))) (J.mono c₃ c₁ (Finset.sup_le fun _ _ => inf_le_of_left_le inf_le_left))
    (by rwa [compl_compl]) (J.on c₁ (On.mono T.on_space (by simpa))) (Class.inf _ (On.compl (J.on c₂ (on_spaces _)) h.path.disjoint) (z _ (.inl rfl)))
    (fun Y y => y.elim (fun y => On.compl (o Y y) off) (z Y ∘ .inr)) (fun A B x y => ?_) f
  obtain ⟨⟨A, _, u, rfl⟩, B, _, w, rfl⟩ := And.intro (exists_ultralimit_on x) (exists_ultralimit_on y)
  simpa only [ultralimit_sup, ultralimit_inf] using! tendsto_nhds_unique ((tendsto_rk_ultralimit 𝒰 _).congr fun i => r i _ _ (u i) (w i)) ((tendsto_rk_ultralimit 𝒰 _).const_mul c)

variable (𝒰)

theorem eventually_flat : a.IsFlat 𝒰 j := by
  obtain ⟨O⟩ : Nonempty (F.Over ((udiag 𝒰 K).compPartialFieldEmb j)) := inferInstance
  refine (eventually_wide 1 (h.countable.union (countable_sitesOf (a.stop :: a.path)))).mono fun M m => distributes_pi fun d => ?_
  obtain ⟨_, T, l, X, t, p, le, -, e, mem, -, swap⟩ := h.swap O m d 1
  have := distributes_one (M := O.tuple (M.frame ())) (p.off (O.tuple_sites m.mem ▸ m.off.symm.mono_right le)) (O.hom.mem m.mem) (by simpa [O.hom.width_eq m.mem] using m.le)
  rw [e, O.tuple_space m.mem, ← Hom.map_inf, ← space_unit] at this
  simpa only [inf_top_eq, coe_insert, Set.image_insert_eq, Set.union_singleton] using! swap (s := {⊥})
    (by simpa [space_unit] using On.compl (Cyc.on_space (j := j) m.mem) (m.off.mono_left le_sup_left)) (distributes_comap O.emb.toEmb (by simp +contextual [mem]) this)

theorem eventually_flat₂ (k : b.IsTwig j V v') (apart : Disjoint (U ∪ a.sites) (V ∪ b.sites)) : a.IsFlat₂ 𝒰 j b := fun _ => by
  obtain ⟨O⟩ : Nonempty (F.Over ((udiag 𝒰 K).compPartialFieldEmb j)) := inferInstance
  filter_upwards [eventually_wide 1 (h.countable.union (countable_sitesOf (a.stop :: a.path))),
    eventually_wide 1 (k.countable.union (countable_sitesOf (b.stop :: b.path)))] with M m m' g
  refine distributes_pi fun d => ?_
  obtain ⟨x, T, l, X, t, p, le, -, e, mem, o, swap⟩ := h.swap O m d 1
  obtain ⟨x', T', l', X', t', p', le', -, e', mem', o', swap'⟩ := k.swap O m' d g
  have := Joint.distributes_links (N := O.tuple (M.frame ())) (T := (cond · T T')) (l := (cond · l l')) (Bool.forall_bool.2
    ⟨(p'.mono (le_max_right x _)).off (O.tuple_sites m.mem ▸ m'.off.symm.mono_right le'), (p.mono (le_max_left ..)).off (O.tuple_sites m.mem ▸ m.off.symm.mono_right le)⟩)
      (apart.mono le le') (O.ground.subset (O.hom.mem m.mem)) (by simpa [O.hom.width_eq m.mem] using m.le) (cond · 1 g)
  dsimp only [cond] at this
  rw [e, e', O.tuple_space m.mem, ← Hom.map_inf, ← Hom.map_inf, inf_assoc] at this
  replace := swap (s := t') (Set.forall_mem_insert.2 ⟨Class.inf _ (On.compl (Cyc.on_space m.mem) (m.off.mono_left le_sup_left))
    (On.compl (o' _ (.inl (.inl rfl))) ((apart.union_right (sites_unit M ▸ m.off)).mono_left le_sup_left)),
      fun Y y => On.compl (o' _ (.inl (.inr y))) ((apart.union_right (sites_unit M ▸ m.off)).mono_left le_sup_left)⟩)
        (distributes_comap O.emb.toEmb (fun Y y => List.mem_cons_of_mem _ (List.mem_append.2 (y.imp (mem Y) (mem' Y)))) this)
  rw [← inf_assoc, inf_comm _ X', Set.union_comm] at this
  replace := swap' (Set.forall_mem_insert.2 ⟨Class.inf _ (On.compl (o _ (.inr (.inl rfl))) ((apart.symm.union_right (sites_unit M ▸ m'.off)).mono_left le_sup_left))
    (On.compl (Cyc.on_space m.mem) (m'.off.mono_left le_sup_left)),
      fun Y y => On.compl (o _ (.inr (.inr y))) ((apart.symm.union_right (sites_unit M ▸ m'.off)).mono_left le_sup_left)⟩) this
  rw [inf_comm, Set.union_comm, ← Set.image_union, ← space_unit] at this
  simpa only [both, coe_union] using! this

theorem eventually_flat_bundle [GaussianFoundations.Unbounded (𝒰 : Filter I)] {y : Cyc (FieldUltrapower 𝒰 K) F} (k : y.IsBundle ((udiag 𝒰 K).compPartialFieldEmb j) v') (valid : y.Valid V)
    (c : V.Countable) (apart : Disjoint (U ∪ a.sites) V) : a.IsFlatOn 𝒰 j (threshold S v a.path.length v') y := by
  have key := @(exists_distributes G v' (a.path.length + 1)).choose_spec
  filter_upwards [eventually_wide 1 (h.countable.union (countable_sitesOf (a.stop :: a.path))),
    eventually_wide _ c (le_max_of_le_right (le_max_of_le_left (le_max_left ..))), eventually_root y valid.fits c] with M m far root g
  obtain ⟨O, k⟩ := k
  refine distributes_pi fun d => ?_
  obtain ⟨_, T, l, X, t, p, le, len, e, mem, -, swap⟩ := h.swap O m d 1
  have := key (N := O.tuple (M.frame ())) k (O.liesOn valid) c (p.off (O.tuple_sites m.mem ▸ (apart.union_right m.off).symm.mono_right le)) len.le
    (O.tuple_sites m.mem ▸ far.off) (O.hom.mem m.mem) (by simpa [O.hom.width_eq m.mem] using far.le) fun _ => g
  erw [e, O.tuple_space m.mem, O.tuple_space y.mem] at this
  rw [← Hom.map_inf, ← Hom.map_inf, ← Sheaf.term_null, O.sheaf_term, O.term_null valid.term root] at this
  replace := swap (s := {(y.term ((udiag 𝒰 K).compPartialFieldEmb j)).null ((udiag 𝒰 K).compPartialFieldEmb j) ((M.frame ()).translate g⁻¹)})
    (Set.forall_mem_insert.2 ⟨Class.inf _ (On.compl (Cyc.on_space m.mem) (m.off.mono_left le_sup_left))
    (On.compl (Cyc.on_space y.mem) (apart.mono le_sup_left valid.sites)), fun _ e => Set.mem_singleton_iff.1 e ▸
      On.compl ((valid.term (j := (udiag 𝒰 K).compPartialFieldEmb j)).on_null (root.translate g⁻¹)) ((apart.union_right m.off).mono_left le_sup_left)⟩)
    (distributes_comap O.emb.toEmb (fun Y y => y.elim (List.mem_cons_of_mem _ <| mem Y ·) fun e => List.mem_cons.2 (.inl (congrArg (O.emb ·) e))) this)
  simpa only [coe_insert, Set.image_insert_eq, Set.union_singleton, space_unit M] using! this

end IsTwig
end Arm
end SteinbergForms.Lifting.Field
