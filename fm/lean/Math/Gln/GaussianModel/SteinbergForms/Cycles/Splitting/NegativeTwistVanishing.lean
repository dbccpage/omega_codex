import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.PathRetract

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Frame
open Minors.Modules (hang on_hang)
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι n I : Type} [MulAction G P] [Fintype ι] [Finite n] [Fintype I] [DecidableEq I]
  {S : Variety Ω G P} [S.Smooth] {F : S.Ground} {U V : Set Site} {v c w : ℝ} {m k : ℕ} {M : Tuple Ω G P ι} {T : Stop Ω G P ι}
set_option linter.unusedSectionVars false

structure NegativeTwistData (F : S.Ground) (U : Set Site) (M : Tuple Ω G P ι) (c w : ℝ) (m : ℕ) (I : Type) where
  L : ι → Leaves Ω G P I (Fin 2)
  e : ι → Fin m ↪ I
  u : ι → Finset I
  X : Pattern Ω (Fin m) (univ : Finset ι)
  off (i) : (L i).Off F (U ∪ M.sites)
  apart : Pairwise fun i j => ∀ a b, Disjoint ((L i).frame a 0).sites ((L j).frame b 0).sites
  zero (i a) : 0 ∈ (L i).marks a ∧ ∃ q : ℚ, ∀ b, ((L i).frame a 0).width b = q
  whole (i) : #(u i) ≤ 2 * G.m ∧ ∀ a ∈ u i, ∀ b, ((L i).frame a 0).width b ≤ w
  fan (i j) : e i j ∉ u i ∧ (L i).range (e i j) = (L i).space (e i j) ∧ (L i).marks (e i j) = {0} ∧ ∀ b, ((L i).frame (e i j) 0).width b = c / m * w

namespace NegativeTwistData
variable (π : NegativeTwistData F U M c w m I) (p : ι → Pick Ω G I (Fin 2)) (i : ι) (r : Finset (Fin m))

def on : Finset I := π.u i ∪ r.map (π.e i)
abbrev leaf (a : I) : Frame Ω G P := (π.L i).frame a 0
def top : Ω.Sub Unit := (M.frame i).space ⊓ (π.on i r).inf (π.leaf i · |>.space) ⊓ rᶜ.inf ((p i).two <| π.e i ·)
def bot : Ω.Sub Unit := (π.on i r).sup fun a => (M.frame i).D (π.leaf i a) ((p i).cell a 0)
def weight : ℝ := ∏ a ∈ π.on i univ, (π.leaf i a).unit * ((p i).cell a 0).area
def sites (a : I) : Set Site := (π.L i).sites a ∪ (p i).spare a
def stage : Stage Ω := ⟨_, π.X.cx, fun x => univ.inf fun i => π.top p i (π.X.face x i), fun x => univ.sup fun i => π.bot p i (π.X.face x i)⟩

structure Apart : Prop where
  valid (j : ι) : (p j).Valid (π.L j) F.const (U ∪ M.sites)
  apart : Pairwise fun i j => ∀ a b, Disjoint (π.sites p i a) (π.sites p j b)

theorem weight_nonneg : 0 ≤ π.weight p i := prod_nonneg fun _ _ => mul_nonneg (unit_pos _).le (by simp)
theorem sub (a) : (π.leaf i a).sites ⊆ π.sites p i a := le_sup_of_le_left (Leaves.subset_sites (π.zero i a).1)
theorem dis : Disjoint (π.u i) (r.map (π.e i)) := Finset.disjoint_right.2 (forall_mem_map.2 fun j _ => (π.fan i j).1)

theorem grove {N} (v : V.Countable) (l : V ⊆ U) (t : T.sites ⊆ V) (d : Disjoint U M.sites)
    (f : ∀ i, S.Fits (T.frame i) (T.cell i) ∧ S.Fits (M.frame i) (T.cell i)) (a : ι → Finset (Fin m))
    (h : Minors.Modules.Fresh S V N fun i => (M.frame i).width + ∑ j : π.on i (a i), (π.leaf i j).width) :
    Grove V S M N T.toTuple (fun i (j : π.on i (a i)) => π.leaf i j) T.cell fun i => (M.frame i).sites ∪ ⋃ j : π.on i (a i), (π.leaf i j).sites := by
  have far (i j a) := ((π.off j).off a 0).mono_left (le_sup_of_le_right (M.subset_sites i))
  refine ⟨fun i => .cons ⟨fun _ => F.subset ((π.off i).mem ..), fun a b n => (π.off i).apart (i := (_, _)) (j := (_, _)) (by simpa using n)⟩ (f i).2.mem fun _ => far ..,
    fun i => Option.forall.2 ⟨le_sup_left, fun j => le_sup_of_le_right (Set.subset_iUnion_of_subset j le_rfl)⟩, fun i j n => ?_,
    fun i => ⟨(Frame.countable _).union (Set.countable_iUnion fun _ => Frame.countable _), ?_⟩, ⟨v, t⟩, fun i => (f i).imp_right (·.wide), h⟩
  · simp [M.disjoint n, far, (far ..).symm, π.apart n]
  · simpa using ⟨d.mono l (M.subset_sites i), fun _ _ => ((π.off i).off ..).mono_left (le_sup_of_le_left l)⟩

theorem stage_eq (x) : letI L := fun i (j : π.on i (π.X.face x i)) => π.leaf i j
    (π.stage p).top x = groveTop M L ⊓ (univ.inf fun i => (π.X.face x i)ᶜ.inf ((p i).two <| π.e i ·)) ∧ (π.stage p).bot x = starFamilyRelations M L fun i j => (p i).cell j 0 :=
  ⟨by ext; simp [stage, top, groveTop, Stars.spaces, forall_and], eq_of_forall_ge_iff (by simp [stage, bot, starFamilyRelations, Stars.starRelations])⟩

namespace Apart
variable {π p} (h : π.Apart p)
include h

theorem far (a) : Disjoint (U ∪ M.sites) (π.sites p i a) := ((π.off i).disjoint a).union_right ((h.valid i).off a)

theorem top_eq : π.top p i r = (M.frame i).space ⊓ (π.on i univ).inf (π.leaf i · |>.space) ⊓ rᶜ.inf ((p i).two <| π.e i ·) := by
  have l (j) : (p i).two (π.e i j) ≤ (π.leaf i (π.e i j)).space := by simpa [π.fan, Leaves.space] using ((h.valid i).two (π.e i j)).2.1
  simp only [top, on, inf_union, inf_map, inf_assoc, Function.comp_def]
  rw [← union_compl r, inf_union, inf_assoc, inf_eq_right.2 (inf_mono_fun (s := rᶜ) fun j _ => l j)]

theorem mono : Monotone (π.top p i) ∧ Monotone (π.bot p i) := ⟨fun _ _ l => by
  rw [h.top_eq, h.top_eq]; exact inf_le_inf_left _ (inf_mono (compl_subset_compl.2 l)), fun _ _ l => sup_mono (union_subset_union_right (map_subset_map.2 l))⟩

theorem on_top (l : (M.frame i).sites ⊆ V) (k : ∀ a, π.sites p i a ⊆ V) : On V (π.top p i r) ∧ On V (π.bot p i r) :=
  ⟨Class.inf _ (Class.inf _ (On.mono (Frame.on_space _) l) (Class.finsetInf _ fun a _ => On.mono (Frame.on_space _) ((π.sub p i a).trans (k a))))
    (Class.finsetInf _ fun _ _ => On.mono ((h.valid i).two _).1.2 (k _)), Class.finsetSup _ fun a _ => Minors.Modules.on_D l ((π.sub p i a).trans (k a))⟩

theorem exists_coeff (a : ι → Finset (Fin m)) : letI C := univ.inf fun i => (a i)ᶜ.inf ((p i).two <| π.e i ·)
    (∃ K : Set Site, K.Countable ∧ On K C ∧ Disjoint K U ∧ ∀ i, Disjoint K ((M.frame i).sites ∪ ⋃ j : π.on i (a i), (π.leaf i j).sites)) ∧
      rk C * ∏ i, Stars.jets (fun j : π.on i (a i) => π.leaf i j) ((p i).cell · 0) = (∏ i, 2 ^ #(a i)ᶜ) * ∏ i, π.weight p i := by
  let Φ (i) := ((h.valid i).flags (π.off i)).comap (π.e i)
  have o (i) := (Φ i).on_inf (s := (a i)ᶜ) (Φ i).on_two
  replace o (i) : On (⋃ j ∈ (a i)ᶜ, π.sites p i (π.e i j)) ((a i)ᶜ.inf ((p i).two <| π.e i ·)) := On.mono (o i) (compl_compl _).le
  refine ⟨?_, ?_⟩
  · obtain ⟨K, l, k, on⟩ := On.exists_countable (Class.finsetInf (s := univ) _ fun i _ => On.mono (o i) (Set.subset_iUnion (fun i => ⋃ j ∈ (a i)ᶜ, π.sites p i (π.e i j)) i))
    have far : Disjoint K (U ∪ M.sites) := .mono_left l (by simp only [Set.disjoint_iUnion_left]; exact fun i _ _ => (h.far i _).symm)
    refine ⟨K, k, on, far.mono_right le_sup_left, fun i => (far.mono_right (le_sup_of_le_right (M.subset_sites i))).union_right (.mono_left l ?_)⟩
    simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
    refine fun x j y m => .mono_right (π.sub p i x) ?_
    obtain rfl | n := eq_or_ne j i; swap; · exact h.apart n ..
    exact ((h.valid j).flags (π.off j)).apart fun e => mem_compl.1 m (by simpa [← e, NegativeTwistData.on, π.fan] using x.2)
  rw [rk_finset (fun i j n => by simp [h.apart n]) o, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [show rk ((a i)ᶜ.inf ((p i).two <| π.e i ·)) = _ from rk_finset (Φ i).apart (Φ i).on_two _, Stars.jets,
    prod_coe_sort _ fun a => (π.leaf i a).unit * ((p i).cell a 0).area, weight, on, on, prod_union (π.dis ..), prod_union (π.dis ..), Finset.prod_map, Finset.prod_map,
    ← prod_mul_prod_compl (a i), prod_congr rfl fun j _ => (Φ i).rk_two j, prod_mul_distrib]
  simp [Φ, Leaves.jets, π.fan]; ring

end Apart
end NegativeTwistData

variable (F v c w) in
def Slight (f : Tuple Ω G P ι → Stage Ω → ℝ) : Prop := ∃ V : Set Site, V.Countable ∧ ∀ U ⊇ V, U.Countable → ∀ M : Tuple Ω G P ι, Disjoint U M.sites →
  (∀ i, M.frame i ∈ F.frames ∧ ∃ q : ℚ, (q : ℝ) ∈ Set.Icc v w ∧ ∀ a, (M.frame i).width a = q) → ∀ ε > 0, ∀ᶠ m in atTop,
    ∀ {I : Type} [Fintype I] [DecidableEq I] (π : NegativeTwistData F U M c w m I), ∀ᶠ p in Filter.pi fun i => (π.L i).picks F.const,
      π.Apart p → f M (π.stage p) ≤ ε * ∏ i, π.weight p i

theorem fits_cell_of_isSlim (s : T.IsSlim F v) {i} {A : Frame Ω G P} (m : A ∈ F.frames) (l : ∀ a, 1 ≤ A.width a) : S.Fits A (T.cell i) :=
  ⟨F.subset m, s.small i, fun a => by simp only [Pi.smul_apply, smul_eq_mul]; linarith [s.peak i a, l a]⟩

namespace Slight
variable {f g : Tuple Ω G P ι → Stage Ω → ℝ}

theorem add : Slight F v c w f → Slight F v c w g → Slight F v c w (f + g)
  | ⟨_, a, x⟩, ⟨_, b, y⟩ => ⟨_, a.union b, fun U l u M d m ε p => ((x U (le_sup_left.trans l) u M d m _ (half_pos p)).and
    (y U (le_sup_right.trans l) u M d m _ (half_pos p))).mono fun _ h _ _ _ π => ((h.1 π).and (h.2 π)).mono fun _ h k => (add_le_add (h.1 k) (h.2 k)).trans_eq (by ring)⟩

theorem zero : Slight F v c w (0 : Tuple Ω G P ι → _) := ⟨∅, by simp, fun _ _ _ _ _ _ _ e => .of_forall fun _ _ _ _ π => .of_forall fun p _ =>
  mul_nonneg e.le (prod_nonneg fun i _ => π.weight_nonneg p i)⟩

theorem nsmul (h : Slight F v c w f) : ∀ n : ℕ, Slight F v c w (n • f)
  | 0 => zero_nsmul f ▸ zero
  | n + 1 => succ_nsmul f n ▸ (h.nsmul n).add h

theorem mono (h : Slight F v c w f) (one : 1 ≤ v) (u : U.Countable) (l : ∀ M (σ : Stage Ω), Disjoint U M.sites → (∀ x, On Uᶜ (σ.top x) ∧ On Uᶜ (σ.bot x)) →
    (Along σ.cx.d fun x y => σ.top x ≤ σ.top y ∧ σ.bot x ≤ σ.bot y) → (∀ T : Stop Ω G P ι, T.IsSlim F v → T.sites ⊆ U → ∀ x, ∃ e : Ω.Map Unit Unit, On Uᶜ e.graph ∧
      (∀ y, e y ∈ σ.top x) ∧ (∀ y ∈ σ.top x, e y = y) ∧ ∀ y ∈ hang M T.toTuple T.cell ⊔ σ.bot x, e y ∈ hang M T.toTuple T.cell ⊔ σ.bot x) → g M σ ≤ f M σ) :
    Slight F v c w g := by
  obtain ⟨V, cv, h⟩ := h
  refine ⟨_, u.union cv, fun R big r M d m ε pos => (h R (le_sup_right.trans big) r M d m ε pos).mono fun _ h _ _ _ π => (h π).mono fun p h k => ?_⟩
  replace big : U ⊆ R := le_sup_left.trans big
  have o (i r) := k.on_top i r (d.mono big (M.subset_sites i)).subset_compl_left fun a => ((k.far i a).mono_left (le_sup_of_le_left big)).subset_compl_left
  refine (l M _ (d.mono_left big) (fun x => ⟨Class.finsetInf _ fun i _ => (o ..).1, Class.finsetSup _ fun i _ => (o ..).2⟩)
    (fun H a y z => π.X.along H a y fun x l => z x ⟨inf_mono_fun fun i _ => (k.mono i).1 (l i), sup_mono_fun fun i _ => (k.mono i).2 (l i)⟩) fun T s t x => ?_).trans (h k)
  obtain ⟨N, n⟩ := Minors.Modules.exists_fresh S u fun i => (M.frame i).width_pos.add (sum_nonneg fun (j : π.on i (π.X.face x i)) (_ : j ∈ univ) => (π.leaf i j).width_pos.le)
  have g := π.grove u big t d (fun i => ⟨fits_cell_of_isSlim s (s.mem i) (s.width i · |>.1), have ⟨a, _, b, e⟩ := m i; fits_cell_of_isSlim s a (e · ▸ one.trans b.1)⟩) _ n
  obtain ⟨K, ck, on, a, b⟩ := (k.exists_coeff (π.X.face x)).1
  obtain ⟨e, oe, into, fix, keep⟩ := g.exists_proj (u.union ck) le_sup_left (fun i => (g.off i).2.union_left (b i)) fun i j => (p i).cell j 0
  obtain ⟨q, oq, range, same⟩ := (roomy_on (not_countable_compl (u.union (Set.countable_iUnion (g.off · |>.1))))).exists_proj
    (On.compl on ((a.mono_right big).union_right (Set.disjoint_iUnion_right.2 b)).symm)
  rw [(π.stage_eq p x).1, (π.stage_eq p x).2]
  exact ⟨q * e, Class.HasMap.comp (On.mono oq (by simp)) (On.mono oe (by simp)), fun y => ⟨apply_mem (On.indep_compl (g.on_all 0).1 oq).symm (into y), range _⟩,
    fun y m => by simp [fix y m.1, same y m.2], fun y m => apply_mem (On.indep_compl (g.on_all _).2 oq).symm (keep y m)⟩

end Slight

theorem pow_inf_sup_le {e : Ω.Map Unit Unit} {T B : Ω.Sub Unit} {R X : Ω.Sub n} (r : On U R) (x : On U X) (t : On Uᶜ T) (o : On Uᶜ e.graph) (into : ∀ x, e x ∈ T)
    (fix : ∀ x ∈ T, e x = x) (keep : ∀ x ∈ B, e x ∈ B) : T.pow n ⊓ (R ⊔ X ⊔ B.pow n) ≤ R ⊔ B.pow n ⊔ X ⊓ T.pow n :=
  (pow_inf_le (by sites) into fix keep).trans (by rw [sup_inf_pow (by sites) (by sites)]; order)

theorem kernel_inf {f : Ω.Map n n} {X R R' T B C} (o : On U f.graph) (x : On U X) (r : On U R) (r' : On U R') (t : On U T) (b : On U B) (c : On Uᶜ C) :
    kernel f X R R' (T ⊓ C) B = kernel f X R R' T B * rk C := by
  rw [kernel, kernel, ← excess_bot₂, ← excess_mul_pow (by sites) (by sites) c (Class.bot _), pow_inf', ← inf_assoc, inf_right_comm]; simp

section
variable {Y : Complex Ω G P ι n} (y : Y.Valid F U) (a : ℕ)
include y

theorem image_top : (Y.d a).image (Y.top (a + 1)) ≤ Y.top a := (image_pow_le (by sites [y.on_d a, Y.on_space]) _).trans (inf_le_inf_right _ (y.source a))
theorem image_bounds : (Y.d a).image (Y.bounds (a + 1)) ≤ Y.rel a := (Lin.Map.image_sup ..).trans_le (sup_le (y.rel a) (y.square a))

theorem exists_sites : ∃ V ⊆ U, V.Countable ∧ Y.sites ⊆ V ∧ On (V \ Y.sites) (Y.d a).graph ∧ On V (Y.top a) ∧ On V (Y.top (a + 1)) ∧ On V (Y.rel a) ∧
    On V (Y.bounds (a + 1)) := by
  obtain ⟨V, v, s, d, o₀, o₁, r₀, r₁⟩ := Site.exists_large ((Site.eventually_subset Y.countable).and <| (eventually_on (Y.d a).graph).and <| (eventually_on (Y.top a)).and <|
    (eventually_on (Y.top (a + 1))).and <| (eventually_on (Y.rel a)).and (eventually_on (Y.bounds (a + 1))))
  have top (a) : On U (Y.top a) := Class.inf _ (On.mono (y.term a).on_source Set.sdiff_subset) (Class.pow _ (On.mono Y.on_space (y.term a).sites))
  exact ⟨U ∩ V, inf_le_left, v.mono inf_le_right, le_inf (y.term a).sites s, On.mono (On.inter (y.on_d a) d) fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩,
    On.inter (top _) o₀, On.inter (top _) o₁, On.inter (y.term a).on_rel r₀,
    On.inter (Class.sup _ (y.term _).on_rel (Class.HasMap.image (On.mono (y.on_d _) Set.sdiff_subset) (top _))) r₁⟩

end

variable (one : 1 ≤ v)
include one

set_option maxHeartbeats 400000 in
theorem slight_kernel {Y : Complex Ω G P ι n} {a} (y : Y.Valid F U) (s : Y.IsSlim F v) (exact : Y.IsExact F U v (a + 1)) : Slight F v c w fun M σ =>
    ∑ x, kernel (Y.d a) (Y.top (a + 1)) (Y.bounds (a + 1)) (Y.rel a) (σ.top x) (hang M Y.toTuple Y.cell ⊔ σ.bot x) := by
  obtain ⟨V, sub, cv, t, od, o₀, o₁, r₀, r₁⟩ := exists_sites y a
  refine ⟨V, cv, fun R big r M d mem ε pos => .of_forall fun m I _ _ π => ?_⟩
  obtain ⟨δ, pd, small⟩ := exists_pos_mul_lt pos (∑ x, 3 * M.unit * ∏ i, 2 ^ #(π.X.face x i)ᶜ)
  suffices ∀ x, ∀ᶠ p in Filter.pi fun i => (π.L i).picks F.const, π.Apart p → kernel (Y.d a) (Y.top (a + 1)) (Y.bounds (a + 1)) (Y.rel a) ((π.stage p).top x)
      (hang M Y.toTuple Y.cell ⊔ (π.stage p).bot x) ≤ (3 * M.unit * ∏ i, 2 ^ #(π.X.face x i)ᶜ) * δ * ∏ i, π.weight p i from
    (eventually_all.2 this).mono fun p h k => (sum_le_sum fun x _ => h x k).trans <| (sum_mul ..).ge.trans <|
      mul_le_mul_of_nonneg_right ((sum_mul ..).ge.trans small.le) (prod_nonneg fun i _ => π.weight_nonneg p i)
  intro x
  choose mem q range width using mem; choose q' width' using fun i a => (π.zero i a).2
  obtain ⟨N, dn, wn, gap⟩ := exact (fun i => q i + ∑ j : π.on i (π.X.face x i), q' i j) fun i => by
    push_cast; exact le_add_of_le_of_nonneg (range i).1 (sum_nonneg fun j _ => width' i j 0 ▸ (width_pos _ 0).le)
  have g := π.grove (N := N) cv big t d (fun i => ⟨fits_cell_of_isSlim s (s.mem i) (s.width i · |>.1), fits_cell_of_isSlim s (mem i) (width i · ▸ one.trans (range i).1)⟩) (π.X.face x)
    ⟨dn.mono_left sub, fun i => F.subset (wn i).1, fun i => by ext; simp [wn, width, width']⟩
  have eq {T B : Ω.Sub Unit} (t : On Vᶜ T) (b : Indep (Y.d a).graph B) := kernel_eq (T := T) (by sites) (by sites) b (image_top y a) (image_bounds y a)
  have ind {M : Tuple Ω G P ι} (d : Disjoint V M.sites) : Indep (Y.d a).graph (hang M Y.toTuple Y.cell) := by
    sites [on_hang (T := M) (Z := Y.toTuple) (ψ := Y.cell) Set.subset_union_left Set.subset_union_right]
  have zero := (eq (On.compl N.on_space g.fresh.off) (ind g.fresh.off)).symm.trans <| excess_eq_zero₂.2 fun z h => by
    have k := inf_le_null (y.term a) dn ⟨⟨image_top y a (Lin.Map.mem_image.2 ⟨z, h.1.1, rfl⟩), apply_mem_pow (by sites [N.on_space, g.fresh.off]) h.1.2⟩, Lin.Map.mem_preimage.1 h.2⟩
    refine mem_of (excess_eq_zero₂.1 ((div_eq_zero_iff.1 gap).resolve_right N.unit_pos.ne') ⟨h.1, Lin.Map.mem_preimage.2 k⟩) ?_
    exact sup_le (sup_le_sup (inf_le_left.trans le_sup_left) (inf_le_right.trans (pow_mono' (sup_mono_fun fun i _ => by simp [Complex.term]))))
      (le_sup_of_le_left (le_sup_of_le_right (Lin.Map.image_mono _ inf_le_left)))
  have low := excess_mono₃ (le_refl (Y.top a ⊓ N.space.pow n)) (show Y.rel a ⊔ (hang N Y.toTuple Y.cell).pow n ⊔ (Y.d a).image (Y.top (a + 1)) ⊓ N.space.pow n ≤
    Y.bounds a ⊔ (hang N Y.toTuple Y.cell).pow n from (sup_right_comm ..).trans_le (sup_le_sup_right (sup_le_sup_left inf_le_left _) _))
  have img : On V ((Y.d a).image (Y.top (a + 1))) := by sites
  have cells : Tendsto (fun (p : ι → Pick Ω G I _) i (j : π.on i (π.X.face x i)) => (p i).cell j 0) (.pi fun i => (π.L i).picks F.const) (.pi fun _ => .pi fun _ => G.thin) :=
    tendsto_pi.2 fun i => tendsto_pi.2 fun j => ((tendsto_thins j.1 (0 : Fin 2)).comp (Leaves.tendsto_cell (L := π.L i))).comp
      (tendsto_eval_pi (fun i => (π.L i).picks F.const) i)
  filter_upwards [cells.eventually (g.eventually_mem o₁ r₁ pd), cells.eventually (g.eventually_mem o₀ (Class.sup _ r₀ img) pd),
    cells.eventually (g.eventually_mem o₀ r₀ pd)] with p h₁ h₂ h₃ k
  obtain ⟨⟨K, -, on, ka, kb⟩, rank⟩ := k.exists_coeff (π.X.face x)
  let α (i) (j : π.on i (π.X.face x i)) := (p i).cell j 0
  obtain ⟨e, oe, into, fix, keep⟩ := g.exists_proj cv le_rfl (g.off · |>.2) α
  have plain := excess_le_of_inf (le_refl (Y.top a ⊓ _)) ((inf_le_inf_right _ inf_le_right).trans (pow_inf_sup_le r₀ img g.on_top oe into fix keep))
  simp only [π.stage_eq]
  rw [kernel_inf (On.inl (On.mono od Set.sdiff_subset)) (On.inl o₁) (On.inl r₁) (On.inl r₀) (g.on_all α).1 (g.on_all α).2
    (On.compl on ((ka.mono_right big).union_right (Set.disjoint_iUnion_right.2 kb)).symm), eq g.on_top ((ind (d.mono_left big)).sup_right (by sites [g.on_compl_starFamilyRelations α]))]
  have := rk_nonneg (univ.inf fun i => (π.X.face x i)ᶜ.inf ((p i).two <| π.e i ·))
  grw [plain, h₁.2, h₂.2, ← h₃.1]
  have w := prod_nonneg (s := univ) fun i _ => mul_nonneg (M.frame i).unit_pos.le (Stars.jets_nonneg (fun j : π.on i (π.X.face x i) => π.leaf i j) (α i))
  rw [← add_mul, ← sub_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (b := _) (c := 3 * δ) ?_ w) this).trans_eq ?_
  · have := N.unit_pos; unfold Complex.bounds at low zero ⊢; field_simp; linarith
  rw [prod_mul_distrib, ← Tuple.unit]; linear_combination 3 * δ * M.unit * rank

variable (le : v ≤ w) (far : G.far S.bound (⌈v⌉₊ + 1 + 2 * G.m) ≤ c)
include le far

set_option maxHeartbeats 400000 in
theorem slight_forest {V E : Type} [Fintype V] [Fintype E] {W : ι → Forest G V E} {A : Tuple Ω G P (ι × V)} {o u} (s : T.IsSlim F u)
    (r : ∀ i, Rooted F u (W i) (A.frame ⟨i, ·⟩) o) (size : Fintype.card V * u ≤ v) : Slight F v c w fun M σ =>
      σ.coh (univ.sup fun i => (M.frame i).D (A.frame (i, o)) (T.cell i)) A.space
        (univ.sup fun c : ι × E => (W c.1).diag (A.frame ⟨c.1, ·⟩) c.2 ((W c.1).cell c.2)) (2 * G.m * Fintype.card ι) := by
  refine ⟨_, A.countable, fun U sub cu M d mem ε pos => ?_⟩
  have card : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨o⟩)
  have big (i) := (s.width i 0).1.trans (s.width i 0).2
  replace r (i) : Rooted F w (W i) (A.frame ⟨i, ·⟩) o := { r i with frame x := ((r i).frame x).imp_right fun h a => (h a).trans (by nlinarith [big i]) }
  have root (i) := (r i).cons (T.cell i) (mem i).1 (fun a => have ⟨q, l, e⟩ := (mem i).2; e a ▸ ⟨one.trans l.1, l.2⟩)
    (fun x => d.symm.mono (M.subset_sites i) ((A.subset_sites _).trans sub)) (s.small i) (s.peak i)
  choose C neg using fun i => Leaves.negative (W := (r i).forest (T.cell i)) F far (by linarith : 0 < w) (Option.elim' (M.frame i) (A.frame ⟨i, ·⟩))
  let K (i) := (2 * G.m * Fintype.card ι : ℕ) * max 1 (C i) + 2 * G.m
  obtain ⟨δ, pd, lt, small⟩ : ∃ δ > 0, δ ≤ 1 ∧ Fintype.card ι * δ * ∏ i, K i ≤ ε := ((eventually_le_nhds one_pos).and
    ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const pos)).exists_gt
  filter_upwards [eventually_all.2 (neg · δ pd)] with m neg I _ _ π
  replace neg (i) := neg i (L := π.L i) (o := none) (π.e i) ((π.u i).map (.sectL I 0)) ⟨π.off i, cu.union M.countable, (root i).wide,
    fun x => ⟨((root i).frame x).1, by cases x; exacts [le_sup_of_le_right (M.subset_sites i), le_sup_of_le_left ((A.subset_sites _).trans sub)]⟩,
    fun _ a => by linarith [(root i).load a]⟩ (root i).root (forall_mem_map.2 fun a l j => (ne_of_mem_of_not_mem l (π.fan i j).1).symm)
    (by simpa using add_le_add (add_le_add_left (Nat.cast_le (α := ℝ) |>.1 (le_trans (by nlinarith [big i]) (Nat.le_ceil v))) 1) (π.whole i).1)
    ((root i).frame · |>.2) (forall_mem_map.2 (π.whole i).2) fun j => ⟨(π.fan i j).2.1, 0, (π.fan i j).2.2⟩
  filter_upwards [eventually_pi fun i => (eventually_all_finset (range (2 * G.m * Fintype.card ι + 2 * G.m))).2 fun k _ => neg i k] with p neg h
  let X (i s) := joint (A.frame ⟨i, ·⟩) ⊓ π.top p i s
  let B (i s) := (univ.sup fun c => (W i).diag (A.frame ⟨i, ·⟩) c ((W i).cell c)) ⊔ ((M.frame i).D (A.frame (i, o)) (T.cell i) ⊔ π.bot p i s)
  have mono (i) : Monotone (X i) ∧ Monotone (B i) := ⟨monotone_const.inf (h.mono i).1, monotone_const.sup (monotone_const.sup (h.mono i).2)⟩
  have each (i k) (l : k < 2 * G.m * Fintype.card ι + 2 * G.m) :
      (cube _).coh (Cube.sum (X i)) (Cube.sum (B i)) (· = k) ≤ (if k < 2 * G.m then δ else C i) * π.weight p i := by
    refine (coh_cube ..).trans_le (le_of_eq_of_le ?_ ((neg i k (mem_range.2 l)).trans_eq (congrArg _ ?_)))
    · refine congrArg₂ (Cube.coh · · k) (funext fun s => ?_) (funext fun s => eq_of_forall_ge_iff fun _ => ?_)
      · simp only [X, h.top_eq, Leaves.colouredForest_joint, NegativeTwistData.on, inf_union, inf_map]; ext; simpa [joint, Option.forall, Leaves.space, π.fan, and_assoc] using and_left_comm
      simp only [B, Leaves.colouredForest_rel, NegativeTwistData.bot, NegativeTwistData.on, sup_union, sup_map]; simpa [Option.forall, Forest.diag, Leaves.thinLeafRelation, π.fan, and_assoc] using and_left_comm
    simp [NegativeTwistData.weight, NegativeTwistData.on, prod_union (π.dis ..), Leaves.jets, π.fan, mul_comm]
  have sum (i k) {c} (l : ∀ j < k, (cube _).coh (Cube.sum (X i)) (Cube.sum (B i)) (· = j) ≤ c) : (cube _).coh (Cube.sum (X i)) (Cube.sum (B i)) (· < k) ≤ k * c := by
    simpa using ((cube _).coh_le_sum (isSub_cube (mono i).1) (isSub_cube (mono i).2) (range k)).trans (sum_le_card_nsmul _ _ _ fun j m => l j (mem_range.1 m))
  let Z (i) := (⋃ x, (A.frame (i, x)).sites) ∪ (M.frame i).sites ∪ ⋃ a, π.sites p i a
  have za (i x) : (A.frame (i, x)).sites ⊆ Z i := fun _ m => .inl (.inl (Set.mem_iUnion.2 ⟨x, m⟩))
  have zm (i) : (M.frame i).sites ⊆ Z i := fun _ m => .inl (.inr m)
  have on (i s) := h.on_top i s (zm i) fun a => le_sup_of_le_right (Set.subset_iUnion _ a)
  have main := (π.X.coh_le (Z := Z) (A := X) (B := B) (c := fun i => K i * π.weight p i) (ε := δ) (d := 2 * G.m) le_rfl
    (fun i => by simp [Z, NegativeTwistData.sites, Leaves.sites, Frame.countable, (h.valid i).countable]) (fun i j n => by
      have a (x i) := d.mono ((A.subset_sites x).trans sub) (M.subset_sites i)
      have b (x i a) := (h.far i a).mono_left (le_sup_of_le_left ((A.subset_sites x).trans sub))
      have c (x i a) := (h.far i a).mono_left (le_sup_of_le_right (M.subset_sites x))
      simp [Z, a, b, c, (a ..).symm, (b ..).symm, (c ..).symm, h.apart n, M.disjoint n, fun x y => A.disjoint (i := (i, x)) (j := (j, y)) (by simp [n])])
    (fun i s => ⟨Class.inf _ (Class.finsetInf _ fun x _ => On.mono (Frame.on_space _) (za i x)) (on i s).1, Class.sup _
      (Class.finsetSup _ fun _ _ => Minors.Modules.on_D (za ..) (za ..)) (Class.sup _ (Minors.Modules.on_D (zm i) (za ..)) (on i s).2)⟩) mono fun i => by
    have w := π.weight_nonneg p i
    refine ⟨(sum i _ fun j l => (each i j (l.trans_le le_self_add)).trans (mul_le_mul_of_nonneg_right ((ite_le_sup ..).trans (sup_le_sup_right lt _)) w)).trans ?_,
      (sum i _ fun j l => (each i j (l.trans_le le_add_self)).trans_eq (congrArg (· * _) (ite_eq_left l))).trans ?_⟩
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) w
    rw [mul_left_comm]; gcongr; simp only [K]; push_cast; exact le_add_of_nonneg_left (by positivity)).2
  rw [prod_mul_distrib, ← mul_assoc] at main
  refine Stage.coh_unit.trans_le (le_of_eq_of_le ?_ (main.trans (mul_le_mul_of_nonneg_right small (prod_nonneg fun i _ => π.weight_nonneg p i))))
  refine congrArg₂ (fun a b => π.X.cx.coh (Cube.sum a) (Cube.sum b) _) (funext fun x => ?_) (funext fun x => eq_of_forall_ge_iff fun _ => ?_)
  · ext; simp [X, NegativeTwistData.stage, Tuple.space, joint, forall_and]
  · simp [B, NegativeTwistData.stage, forall_and]

theorem Resolved.slight {Y : Term Ω G P ι n} (h : Resolved F v Y k) (l : k ≤ 2 * G.m * Fintype.card ι) :
    Slight F v c w fun M σ => σ.coh (hang M Y.toTuple Y.cell) Y.top Y.rel k := by
  suffices ∀ j ≤ k, j ≤ 2 * G.m * Fintype.card ι → Slight F v c w fun M σ => σ.coh (hang M Y.toTuple Y.cell) Y.top Y.rel j from this k le_rfl l
  have zero {n : Type} [Finite n] (Y : Term Ω G P ι n) : Slight F v c w fun M σ => σ.coh (hang M Y.toTuple Y.cell) Y.top Y.rel 0 :=
    Slight.zero.mono one Set.countable_empty fun M σ _ _ _ _ => (excess_eq_zero₂.2 fun x h =>
      mem_of_eq (zero_mem _) (((Cx.mem_only _).1 h.1.2).symm.trans (by ext; simp [Cx.degreeProjection_app]))).le
  clear l
  induction h with intro j a b
  | zero Y => exact Nat.le_zero.1 a ▸ zero Y
  | le _ l ih => exact ih j (a.trans l) b
  | @path n _ Y _ _ l _ y s e p size =>
    obtain ⟨U, ⟨V, E, _, _, W, T, o, X, card, -, x, r, top, hi, lo⟩, s⟩ := (chain_one y s e).along s p
    obtain ⟨K, sub, ck, x⟩ := On.exists_countable x
    refine ((slight_forest one le far s (r · |>.2) (by simpa [card, add_comm] using size)).nsmul (Nat.card n)).mono one (ck.union T.countable) fun M σ d off _ _ => ?_
    simp only [top, hang, ← (r _).1, Pi.smul_apply, nsmul_eq_mul] at lo ⊢
    exact (Cx.coh_mono _ fun _ l => l.trans_le b).trans (σ.coh_le_forest (ck.union T.countable) le_sup_right (by sites) off d hi lo _)
  | @prod _ _ _ _ Y X _ _ _ _ x y =>
    refine ((x j a b).add (y j a b)).mono one Set.countable_empty fun M σ _ _ _ _ => le_of_eq_of_le (congrArg (σ.coh _ · _ j) ?_) Stage.coh_prod
    ext; simpa [Term.top] using and_and_and_comm
  | @coker _ _ Y _ i _ y s e _ _ p q =>
    obtain _ | j := j; · exact zero _
    obtain ⟨V, -, cv, t, od, o₀, o₁, r₀, r₁⟩ := exists_sites y i
    refine (((p _ a b).add (q j (by omega) (by omega))).add (slight_kernel one y s e)).mono one cv fun M σ d off mono proj => Stage.coh_succ_le' mono
      (.of off (On.mono od Set.sdiff_subset) (show Indep _ (hang M Y.toTuple Y.cell) by
        sites [on_hang (T := M) (Z := Y.toTuple) (ψ := Y.cell) Set.subset_union_left Set.subset_union_right])
        (fun x h => image_top y i (Lin.Map.mem_image.2 ⟨x, h, rfl⟩)) fun x h => image_bounds y i (Lin.Map.mem_image.2 ⟨x, h, rfl⟩)) fun x => ?_
    obtain ⟨e, oe, into, fix, keep⟩ := proj _ s t x
    exact (pow_inf_sup_le r₀ (Class.HasMap.image (On.mono od Set.sdiff_subset) o₁) (off x).1 oe into fix keep).trans
      (sup_le_sup_left (image_inf_pow (On.indep_compl (On.mono od Set.sdiff_subset) (off x).1) (On.indep_compl o₁ (off x).1)).ge _)

end SteinbergForms.Cycle.Split
