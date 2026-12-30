import Gln.GaussianModel.SteinbergForms.Minors.Modules.Hypotheses
import Gln.GaussianModel.SteinbergForms.Minors.Modules.MatchingSections
import Gln.GaussianModel.SteinbergForms.Minors.Modules.TorsionQuotient
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.Defs
import Gln.GaussianModel.SteinbergForms.Minors.Nets.ForestKoszulComplexes
import Gln.GaussianModel.SteinbergForms.Minors.Nets.IntegralOperators

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Filter Topology Finset SteinbergRankThree.Half SteinbergRankThree.Lam
open SteinbergRankThree (AdicField)
open Cell (simplex)

theorem exists_apart {α : Type*} {p : α → Prop} {s : α → Set Site} (c : ∀ a, (s a).Countable) (h : ∀ Q : Set Site, Q.Countable → ∃ a, p a ∧ Disjoint (s a) Q)
    {Q : Set Site} (q : Q.Countable) (n) : ∃ a : Fin n → α, (∀ j, p (a j) ∧ Disjoint (s (a j)) Q) ∧ Pairwise fun i j => Disjoint (s (a i)) (s (a j)) := by
  induction n with
  | zero => exact ⟨![], nofun, nofun⟩
  | succ n k =>
    obtain ⟨a, k, d⟩ := k
    obtain ⟨b, e⟩ := h _ (q.union (Set.countable_iUnion (c <| a ·)))
    simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at e
    exact ⟨Fin.cons b a, Fin.cases ⟨e.1, e.2.1⟩ k, pairwise_fin_succ_iff.2 ⟨(e.2.2 · |>.symm), e.2.2, d⟩⟩

theorem neBot_thin (G : DimGroup) : (Maass.thin G).NeBot := inferInstance

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι : Type} [MulAction G P]
  [Fintype ι] [DecidableEq ι] {S : Variety Ω G P} {R R' : Roots K ι} {b : Profile 𝔾} {l J : ℕ} {Q : Set Site}

set_option linter.unusedSectionVars false

abbrev room : ι → Width := fun _ _ => rate⁻¹

def Tree.Exact (X : Tree S ι l J) (α : Cell G) (n : ℕ) (T : Tuple Ω G P ι) (β : ι → Cell G) (N Z : Ω.Sub Unit) : Prop :=
  ∀ (k : Fin J → ℕ) c, (∀ c, k c ≤ n) → Modules.Exact (fun d => (X.twig c).op (k c + d)) (fun d => N ⊓ X.top (k + Pi.single c d))
    (fun d => Z ⊔ hang X.M T β ⊔ X.treeDiagonals (k + Pi.single c d) α) 0

namespace Over
variable (O : Over K S) (A B : R.At) (M : R'.At)

abbrev emb : SitedFieldEmbedding K Ω := O.ext.emb

theorem sparse : Lam.Sparse Lam.graphSpread O.X.nhd := have ⟨_, _, s, _, l, _⟩ := O.roomy; s.mono le_rfl (l.trans interior_subset)
theorem cost_rate_mul_unitThicknessGraphWidth_lt : rate * Lam.unitThicknessEdgeWidthCost < O.X.bound := have ⟨_, _, _, a, _, b⟩ := O.roomy; a.trans b

include O in
theorem label : Nonempty (Label K Hs₂ Γ LeafGroup) := have ⟨_, m, _⟩ := O.X.exists_frame Width.pos_one; ⟨(O.frames_eq.le m).choose.label⟩

theorem mem (i) : O.f.frame (A.frame i) ∈ (O.f.variety O.X O.subset).frames := ⟨_, O.frames_eq.ge (Lam.Framing.frame_mem _), rfl⟩

def tuple : Tuple Ω G P ι := ⟨fun i => O.ext.frame (O.f.frame (A.frame i)), fun _ _ n => (O.ext.disjoint (O.mem ..) (O.mem ..)).2 (A.framings.disjoint n)⟩

theorem tuple_mem (i) : (O.tuple A).frame i ∈ S.frames := O.ext.mem (O.mem A i)
theorem width_eq (i) : ((O.tuple A).frame i).width = rate • A.w i := O.ext.width_eq (O.mem A i)
theorem sites_eq (i) : ((O.tuple A).frame i).sites = (A.frame i).sites := O.ext.sites_eq (O.mem A i)
theorem sites_subset : (O.tuple A).sites ⊆ ⋃ i, R.sites i := Set.iUnion_mono fun i => (O.sites_eq A i).le.trans (A.subset i)
theorem frame_space (i) : ((O.tuple A).frame i).space = O.emb (A.frame i).space := O.ext.space_eq (O.mem A i)
theorem space_eq : (O.tuple A).space = O.emb A.source.space := by simp [← tuple_space, Tuple.space, frame_space]
theorem unit_eq : (O.tuple A).unit = (Modules.tuple A).unit := prod_congr rfl fun i _ => O.ext.unit_eq (O.mem A i)
theorem unit_congr : (O.tuple A).unit = (O.tuple B).unit := by
  simp only [unit_eq]; simp only [Tuple.unit, tuple_frame, Roots.At.frame, Lam.Framing.frame_unit, Roots.At.framings]

theorem D_eq {κ : Type} [Fintype κ] [DecidableEq κ] {R' : Roots K κ} (M : R'.At) {i j} (d : Disjoint (R.sites i) (R'.sites j)) (ψ) :
    ((O.tuple A).frame i).D ((O.tuple M).frame j) ψ = O.emb ((A.frame i).D (M.frame j) (O.f.push ψ)) :=
  (O.ext.D_eq (O.mem ..) (O.mem ..) (d.mono (A.subset i) (M.subset j)) ψ).trans (congrArg _ (O.f.frame_D ..))

theorem hang_eq (d : Disjoint (⋃ i, R.sites i) (⋃ i, R'.sites i)) (ψ) :
    hang (O.tuple M) (O.tuple A) ψ = O.emb (univ.sup fun i => (M.frame i).D (A.frame i) (O.f.push (ψ i))) := by
  simp [hang, fun i => O.D_eq M A (d.symm.mono (Set.subset_iUnion _ i) (Set.subset_iUnion _ i))]

variable {A B} in
theorem image_hang {f} (h : A.Maps B f) (d : Disjoint (⋃ i, R.sites i) (⋃ i, R'.sites i)) (ψ) :
    (ring O.emb (A.op B f)).image (hang (O.tuple M) (O.tuple A) ψ) ≤ hang (O.tuple M) (O.tuple B) ψ := by
  rw [O.hang_eq _ _ d, O.hang_eq _ _ d, image_ring]
  exact O.emb.mono (image_finsetSup_le fun i _ => h.image_D_le (d.mono_right ((M.subset i).trans (Set.subset_iUnion _ i))) ..)

theorem exact {t : ℕ → Fin l → K.Map Unit Unit} {N Z} (x : Exact t N Z 0) : Exact (O.emb.onMap <| t · ·) (O.emb <| N ·) (O.emb <| Z ·) 0 :=
  exact_iff.2 (le_of_eq_of_le (by
    have : O.emb.onMap (koszulMap t) = koszulMap (O.emb.onMap <| t · ·) := O.emb.onMap_matrix.trans
      (congrArg _ (funext₂ (SteinbergRankThree.Picard.Modules.Flat.map_kosMatrix t (O.emb.onEnd Unit))))
    rw [defect, defect, ← O.emb.excess_hom_eq]; simp [chains, this]) x.defect_le)

def net (A : ℕ → R.At) (t : ℕ → Fin l → K.Map Unit Unit) (o : ∀ a j, On (⋃ i, R.sites i) (t a j).graph)
    (c : ∀ a i j, t (a + 1) i * t a j = t (a + 1) j * t a i) : Net S ι l :=
  ⟨(O.tuple <| A ·), (O.emb.onMap <| t · ·), _, Set.countable_iUnion R.countable, (O.tuple_mem <| A ·), (O.sites_subset <| A ·),
    fun a j => O.emb.map_graph (f := t a j) ▸ O.emb.on (o a j), fun a i j => by simpa [Lin.Map.mul_eq_comp] using congr(O.emb.onMap $(c a i j))⟩

theorem push_pull {ψ : Cell 𝔾} (l : ψ.supp ⊆ O.X.nhd) : O.f.push (O.f.pull ψ) = ψ := O.f.push_pull fun _ _ m => O.subset (l (Cell.mem_supp m))

theorem tendsto_pull : Tendsto O.f.pull 𝔾.thin G.thin :=
  O.f.comap_thin ▸ tendsto_comap_iff.2 (tendsto_id.congr' ((Cell.thin_support O.X.nhd_mem).mono fun _ l => (O.push_pull l).symm))

variable (b) in
structure IsThinSimplex : Prop where
  small : (simplex b).supp ⊆ O.X.nhd
  star : (simplex b).star.supp ⊆ O.X.nhd
  thin : O.X.bound * b.peak ≤ 1

variable (b) in
abbrev cell (_ : ι) : Cell G := O.f.pull (simplex b).star

variable {O} in
theorem IsThinSimplex.peak (s : O.IsThinSimplex b) (i : ι) : S.bound • (O.cell b i).peak ≤ 1 := fun j => by
  rw [← O.f.peak_push, O.push_pull s.star, O.ext.bound_eq]; simpa [Lam.Nets.peak_simplex] using s.thin

variable {O} in
theorem IsThinSimplex.fits (s : O.IsThinSimplex b) {T} (m : T ∈ S.frames) (l : 1 ≤ T.width) (i : ι) : S.Fits T (O.cell b i) :=
  ⟨m, O.ext.nhd_eq ▸ Set.image_subset_iff.1 (by rw [← O.f.supp_push, O.push_pull s.star]; exact s.star), (s.peak i).trans l⟩

theorem one_le_width (l : room ≤ A.w) (i) : 1 ≤ ((O.tuple A).frame i).width := O.width_eq A i ▸ fun j => (inv_le_iff_one_le_mul₀' rate_pos).1 (l i j)

variable (R b) in
structure Good (X : Tree S ι l J) (α : Cell G) (n : ℕ) : Prop where
  off : Disjoint (⋃ i, R.sites i) X.M.sites ∧ ∀ c, Disjoint (⋃ i, R.sites i) (X.twig c).sites
  diag {A B : R.At} {f} : A.Maps B f → (ring O.emb (A.op B f)).image (hang X.M (O.tuple A) (O.cell b)) ≤ hang X.M (O.tuple B) (O.cell b)
  net {k : Fin J → ℕ} {μ ν : PiLine ι} {w h} {q : Fin h → σ → _} {A : ℕ → R.At} {d : ℕ → PiLine ι} : (∀ c, k c ≤ n) → SteinbergRankThree.Picard.IsNet μ w q → 0 < w →
    (∀ a ≤ h, d a = ν + (a + 1) • μ) → (∀ a ≤ h, (A a).Holds room w (d a)) → Exact (fun a c => ring O.emb ((A a).op (A (a + 1)) (q c)))
      (fun a => O.emb ((A a).line room w (d a)) ⊓ X.top k) (fun a => ⊥ ⊔ hang X.M (O.tuple (A a)) (O.cell b) ⊔ X.treeDiagonals k α) 0
  twig {A : R.At} {w μ} : A.Holds room w μ → X.Exact α n (O.tuple A) (O.cell b) (O.emb (A.line room w μ)) ⊥

variable (ι J b) in
@[simps] def hanging (a : Profile 𝔾) : Hanging ι (Option (Fin J) × ι) :=
  ⟨fun p => p.1.elim (.inl p.2) fun _ => .inr (none, p.2), (·.1.elim 0 1), by rintro ⟨_ | _, _⟩ _ ⟨⟩; simp, (·.1.elim b fun _ => a)⟩

section
variable {ρ : ι → Fin 2 → ℕ+} (B : Fin J → FrameNet K ρ) (far : ∀ c, Disjoint (B c).sites (⋃ i, R'.sites i)) (disjoint : Pairwise fun b c => Disjoint (B b).sites (B c).sites)

def tree : Tree S ι (netSize σ ρ) J where
  M := O.tuple M
  twig c := O.net (B c).A (B c).op (B c).on_op (B c).op_comm
  mem := O.tuple_mem M
  apart c := (far c).symm.mono_left (O.sites_subset M)
  disjoint := disjoint
  unit c a := O.unit_congr ((B c).A a) ((B c).A 0)
  space c a j _ := (Lin.Map.image_mono _ le_top).trans ((Tuple.le_space _).2 fun i => by
    simpa [net, frame_space] using O.emb.mono ((B c).image_le a j ⊤ i))
  diag c a j α := by
    simp only [net, FrameNet.op]; split_ifs with l
    exacts [O.image_hang M ((B c).net_maps l j) (far c) α, by simp]

def vertices (k : Fin J → ℕ) (p : Option (Fin J) × ι) := p.1.elim (M.frame p.2) fun c => (B c).frame (k c) p.2

theorem top_eq (k N) : O.emb N ⊓ (O.tree M B far disjoint).top k = O.emb (N ⊓ univ.inf fun p => (vertices M B k p).space) := eq_of_forall_le_iff fun _ => by
  simp [StarFamily.top, Tree.toStarFamily, StarFamily.of, tree, net, Tuple.le_space, frame_space, Option.forall, vertices]

variable {a : Profile 𝔾} (s : O.IsThinSimplex b) (small : (simplex a).supp ⊆ O.X.nhd) (off : Disjoint (⋃ i, R.sites i) (⋃ i, R'.sites i))
include s small off

theorem sup_treeDiagonals_eq (k) : ⊥ ⊔ hang (O.tree M B far disjoint).M (O.tuple A) (O.cell b) ⊔ (O.tree M B far disjoint).treeDiagonals k (O.f.pull (simplex a)) =
    O.emb ((hanging ι b J a).netDiagonalSum A.frame (vertices M B k)) := eq_of_forall_ge_iff fun _ => by
  simp [StarFamily.starDiagonals, Tree.toStarFamily, StarFamily.of, tree, net, O.hang_eq _ M off, O.hang_eq _ M (far _), O.push_pull s.star, O.push_pull small,
    Hanging.netDiagonalSum, Option.forall, vertices, Frame.D_star (G := 𝔾)]

variable (apart : ∀ c, Disjoint (⋃ i, R.sites i) (B c).sites) {n : ℕ} (cost : rate * (Lam.unitThicknessEdgeWidthCost * b.peak) < 1)
  (root : ∀ i j, rate * (Lam.unitThicknessEdgeWidthCost * (b.peak + J * a.peak)) < (M.frame i).width j)
  (leaf : ∀ c, ∀ k ≤ n, ∀ i j, rate * (Lam.unitThicknessEdgeWidthCost * a.peak) < ((B c).frame k i).width j)
include far disjoint apart cost root leaf

theorem fits (k : Fin J → ℕ) (le : ∀ c, k c ≤ n) :
      (hanging ι b J a).Fits R room (fun p => p.1.elim (R'.sites p.2) fun c => (B c).R.sites p.2) (vertices M B k) := by
    have u {R : Roots K ι} {i} := Set.subset_iUnion R.sites i
    refine ⟨?_, ?_, ?_, fun i => ?_, ?_, ?_, fun i j => ?_, ?_⟩
    · rintro ⟨_ | _, _⟩ <;> dsimp only [vertices, Option.elim] <;> exact Lam.Framing.frame_mem _
    · rintro ⟨_ | c, i⟩ <;> dsimp only [vertices, Option.elim]; exacts [M.subset i, ((B c).A _).subset i]
    · rintro ⟨_ | _, _⟩ <;> exact Roots.countable ..
    · rintro ⟨_ | c, _⟩; exacts [off.mono u u, (apart c).mono u u]
    · rintro ⟨_ | b, i⟩ ⟨_ | c, j⟩ n
      exacts [R'.disjoint (by simpa using n), (far c).symm.mono u u, (far b).mono u u,
        (eq_or_ne b c).elim (fun e => e ▸ (B b).R.disjoint (by simpa [e] using n)) (disjoint · |>.mono u u)]
    · rintro ⟨_ | _, _⟩; exacts [O.sparse.mono le_rfl s.small, O.sparse.mono le_rfl small]
    · simpa [Hanging.load, sum_filter, Fintype.sum_prod_type] using (lt_inv_mul_iff₀ rate_pos).2 cost
    rintro ⟨_ | c, i⟩ j
    exacts [lt_of_eq_of_lt (by simp [Hanging.load, sum_filter, Fintype.sum_prod_type]) (root i j),
      lt_of_eq_of_lt (by simp [Hanging.load, sum_filter, Fintype.sum_prod_type]) (leaf c _ (le c) i j)]

attribute [local irreducible] vertices in
theorem good (long : ∀ c, (B c).length = n + netSize σ ρ) : O.Good R b (O.tree M B far disjoint) (O.f.pull (simplex a)) n := by
  have fits := O.fits M B far disjoint s small off apart cost root leaf
  have eq : (O.tree M B far disjoint).M = O.tuple M := by rw [tree]
  refine ⟨⟨?_, apart⟩, ?_, ?_, ?_⟩
  · rw [eq]; exact off.mono_right (O.sites_subset M)
  · intro A A' f m; rw [eq]; exact O.image_hang M m off _
  on_goal 1 => intro k μ ν w h q A d le net p e holds
  on_goal 2 => intro A w μ holds k c le
  all_goals simp only [top_eq, O.sup_treeDiagonals_eq _ M B far disjoint s small off]
  · have := O.exact ((fits _ le).exact_net net p e holds)
    simpa only [ring_apply] using this
  obtain ⟨L, e⟩ : ∃ L : ℕ → Option (Fin J) × ι → Frame K 𝔾 Lam.Point, ∀ d : ℕ, vertices M B (k + Pi.single c d) = L d :=
    ⟨fun d : ℕ => vertices M B (k + Pi.single c d), fun _ => rfl⟩
  have f := fits (k + Pi.single c 0) (by simpa using le)
  simp only [e] at f ⊢
  have x := f.exact_leaves (k := k c) (L := L) holds (B c) (Function.Embedding.sectR (some c) ι)
  have := O.exact (x (by simp [← e, vertices]) (by
    rintro d ⟨_ | b, i⟩ n; exacts [by simp [← e, vertices], by simp [← e, vertices, show b ≠ c by simpa [eq_comm] using n]]) (by simp) (by simp [long, le]))
  exact this

end

include O in
theorem exists_at {w : ι → Width} (p : ∀ i, (w i).Pos) (c : Q.Countable) : ∃ (R : Roots K ι) (A : R.At), Disjoint Q (⋃ i, R.sites i) ∧ A.w = w :=
  (exists_roots O.label.some ι (Set.finite_range w) c).imp fun _ h => (h.2 w p Set.mem_range_self).imp fun _ => .intro (Set.disjoint_iUnion_right.2 h.1)

theorem exists_tree (s : O.IsThinSimplex b) (J n) {w : ι → Width} {ε : ℝ} (big : 1 ≤ w) (e0 : 0 < ε) (ρ : ι → Fin 2 → ℕ+) (sub : ⋃ i, R.sites i ⊆ Q) (c : Q.Countable) :
    ∃ X : Tree S ι (netSize σ ρ) J, X.Shape Q w ε (ρ · ·) n ∧ ∃ᶠ α in G.thin, O.Good R b X α n := by
  have r := rate_pos; have := neBot_thin 𝔾
  obtain ⟨R', M, off, e⟩ := O.exists_at (w := (w · · / rate)) (fun i j => div_pos (one_pos.trans_le (big i j)) r) c
  replace e (i) : rate • M.w i = w i := by ext; simp [e, mul_div_cancel₀ _ r.ne']
  obtain ⟨B, h, disjoint⟩ := exists_apart (FrameNet.countable (K := K) (ρ := ρ)) (fun _ c =>
    (exists_frameNet_disjoint O.label.some (w := fun _ _ => ε) (n + netSize σ ρ) (fun _ _ => e0) one_pos c).imp fun _ h => and_assoc.2 (and_assoc.2 h))
      (c.union (Set.countable_iUnion R'.countable)) J
  have far (c) := Set.disjoint_union_right.1 (h c).2
  have width (c a) (l : a ≤ n) (i j) : ((B c).frame a i).width j = ε + a * ρ i j := by
    rw [(B c).width_eq ((h c).1.2 ▸ le_add_right l), (h c).1.1.1, (h c).1.1.2, mul_one]
  refine ⟨O.tree M B (far · |>.2) disjoint, ⟨⟨off.mono_right (O.sites_subset M), O.tuple_mem M, fun i => (O.width_eq ..).trans (e i)⟩, (far · |>.1.symm),
    fun c a l i => (O.width_eq ..).trans (funext (width c a l i))⟩, (O.tendsto_pull.comp Cell.tendsto_simplex_thin).frequently (Eventually.frequently ?_)⟩
  have cost : rate * (Lam.unitThicknessEdgeWidthCost * b.peak) < 1 := b.peak_nonneg.eq_or_lt.elim (by simp [← ·]) fun p => by
    linarith [s.thin, mul_lt_mul_of_pos_right O.cost_rate_mul_unitThicknessGraphWidth_lt p]
  have near {f : ℝ → ℝ} {b} (c : Continuous f) (l : f 0 < b) : ∀ᶠ a : Profile 𝔾 in Maass.thin _, f a.peak < b :=
    ((c.tendsto 0).comp SteinbergRankThree.tendsto_peak_thin).eventually_lt_const l
  filter_upwards [Cell.tendsto_simplex_thin.eventually (Cell.thin_support O.X.nhd_mem),
    near (f := fun x => rate * (Lam.unitThicknessEdgeWidthCost * x)) (b := ε) (by fun_prop) (by simpa),
    eventually_all.2 fun i => eventually_all.2 fun j =>
      near (f := fun x => rate * (Lam.unitThicknessEdgeWidthCost * (b.peak + J * x))) (b := w i j) (by fun_prop) (by simpa using cost.trans_le (big i j))] with a small leaf root
  exact O.good M B _ _ s small (off.mono_left sub) (far · |>.1.symm.mono_left sub) cost (fun i j => (root i j).trans_eq (congrFun (e i) j).symm)
    (fun c a l i j => width c a l i j ▸ lt_add_of_lt_of_nonneg leaf (by positivity)) (h · |>.1.2)

end Over
end SteinbergForms.Minors.Modules
