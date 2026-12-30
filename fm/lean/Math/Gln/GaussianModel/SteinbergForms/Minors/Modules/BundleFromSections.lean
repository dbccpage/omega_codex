import Gln.GaussianModel.SteinbergForms.Minors.Modules.LaminationTrees
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.TorsionFree

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Filter Topology Finset
open SteinbergRankThree (AdicField)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι : Type} [MulAction G P] [Fintype ι] {S : Variety Ω G P} {h l J n : ℕ}

set_option linter.unusedSectionVars false

section
variable {t : ℕ → Fin h → Ω.Map Unit Unit} {N N' Z Z' : ℕ → Ω.Sub Unit}

theorem exact_zero : Exact t N Z 0 ↔ ∀ x ∈ chains h N, koszulMap t x ∈ chains h Z → ∃ y ∈ chains h N, x - koszulMap t y ∈ chains h Z := by
  rw [exact_iff, defect, (exc_nonneg ..).ge_iff_eq', excess_eq_zero₂]
  refine ⟨fun l x a b => ?_, fun l x m => ?_⟩
  · obtain ⟨_, m, z, k, rfl⟩ := Lin.Sub.mem_sup.1 (l ⟨a, Lin.Map.mem_preimage.2 b⟩)
    obtain ⟨y, n, rfl⟩ := Lin.Map.mem_image.1 m
    exact ⟨y, n, by simpa⟩
  obtain ⟨y, a, b⟩ := l x m.1 (Lin.Map.mem_preimage.1 m.2)
  exact Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨y, a, rfl⟩, _, b, by simp⟩

theorem exact_of_tendsto {X : ℕ → Ω.Sub Unit} {A} (l : Tendsto X atTop (𝓝 A)) (x : ∀ᶠ i in atTop, Exact t (X i ⊓ N ·) Z 0) : Exact t (A ⊓ N ·) Z 0 :=
  have c : Tendsto (fun i => chains h (X i ⊓ N ·)) atTop (𝓝 (chains h (A ⊓ N ·))) :=
    (Continuous.tendsto (f := fun A => chains h (A ⊓ N ·)) (by unfold chains; fun_prop) _).comp l
  exact_iff.2 <| le_of_tendsto ((Continuous.tendsto (f := fun A => exc (A ⊓ (koszulMap t).preimage (chains h Z)) ((koszulMap t).image A ⊔ chains h Z))
    (by fun_prop) _).comp c) (x.mono fun _ x => x.defect_le)

theorem chains_mono (l : N ≤ N') : chains h N ≤ chains h N' := by unfold chains; gcongr; exact l _

theorem exact_quot (x : Exact t N Z 0) (y : Exact t N' Z 0) (comm : ∀ a i j, t (a + 1) i * t a j = t (a + 1) j * t a i)
    (maps : ∀ a i, (t a i).image (N a) ≤ N (a + 1) ∧ (t a i).image (Z a) ≤ Z (a + 1)) (l : N' ≤ N) (lo : N' ⊔ Z ≤ Z') (hi : N ⊓ Z' ≤ N' ⊔ Z) :
    Exact t N Z' 0 := exact_zero.2 fun f m z => by
  have : chains h N ⊓ chains h Z' ≤ chains h N' ⊔ chains h Z := by simpa only [chains, Pi.inf_apply, Pi.sup_apply, pi_inf, pi_sup] using chains_mono (h := h) hi
  obtain ⟨a, p, b, q, e⟩ := Lin.Sub.mem_sup.1 (this ⟨image_chains (fun a _ i => (maps a i).1) (Lin.Map.mem_image.2 ⟨f, m, rfl⟩), z⟩)
  obtain rfl := eq_sub_of_add_eq e
  obtain ⟨u, p, k⟩ := exact_zero.1 y _ p (by simpa [koszul_koszul comm] using image_chains (fun a _ i => (maps a i).2) (Lin.Map.mem_image.2 ⟨b, q, rfl⟩))
  obtain ⟨v, m, k⟩ := exact_zero.1 x _ (sub_mem m (chains_mono l p)) (by convert add_mem k q using 1; rw [map_sub]; abel)
  exact ⟨v, m, by convert add_mem (chains_mono (le_sup_right.trans lo) k) (chains_mono (le_sup_left.trans lo) p) using 1; abel⟩

theorem exact_one {A : Ω.Sub Unit} : Exact (h := 1) (fun _ _ => 1) (fun _ => A) Z 0 ↔ A ⊓ Z 1 ≤ Z 0 := by
  have all {p : Finset (Fin 1) → Prop} : (∀ I, p I) ↔ p ∅ ∧ p {0} := ⟨fun h => ⟨h _, h _⟩, fun h I => by fin_cases I; exacts [h.1, h.2]⟩
  have sub (x y : Finset (Fin 1) × Unit → Ω.M) (I) : (fun i => (x - y) (I, i)) = (fun i => x (I, i)) - fun i => y (I, i) := rfl
  simp only [exact_zero, chains, Lin.Sub.mem_pi, all, sub, SteinbergRankThree.Picard.Modules.koszulMap_apply]
  simp only [SteinbergRankThree.Picard.Modules.koszul, sum_empty, sum_singleton, card_empty, card_singleton, filter_singleton, lt_self_iff_false, ite_false, pow_zero, one_smul,
    erase_singleton, sub_zero]
  refine ⟨fun h x m => ?_, fun h x m z => ⟨fun p => x ({0}, p.2), ⟨m.2, m.2⟩, h ⟨m.1, z.2⟩, by simp⟩⟩
  exact (h (x ·.2) ⟨m.1, m.1⟩ ⟨zero_mem _, m.2⟩).elim fun _ h => h.2.1

end

variable {N N' Z Z' : Ω.Sub Unit}

theorem Tree.Exact.quot {X : Tree S ι l J} {α T β Q} (x : X.Exact α n T β N Z) (y : X.Exact α n T β N' Z)
    (off : Disjoint Q X.M.sites ∧ ∀ c, Disjoint Q (X.twig c).sites) (t : T.sites ⊆ Q) (o : On Q N ∧ On Q N' ∧ On Q Z) (l : N' ≤ N) (lo : N' ⊔ Z ≤ Z')
    (hi : ∀ k, N ⊓ (Z' ⊔ hang X.M T β ⊔ X.treeDiagonals k α) ≤ N' ⊔ (Z ⊔ hang X.M T β ⊔ X.treeDiagonals k α)) : X.Exact α n T β N Z' := fun k c le => by
  have far (k) : ∀ j, Disjoint Q ((X.toStarFamily k).T j).sites := Option.rec off.1 fun c => (off.2 c).mono_right (Net.subset ..)
  refine exact_quot (x k c le) (y k c le) (fun _ => Net.comm _ _) (fun a i => ?_) (fun _ => inf_le_inf_right _ l) (fun _ => by dsimp; order only [lo]) fun a => ?_
  · have keep {Z} (o : On (Q ∪ X.rest c) Z) := image_le_of_off ((X.twig c).on_op (k c + a) i) o ((off.2 c).union_left (X.rest_off c)).symm
    simp only [(X.parts α k c _).1, (X.parts α k c _).2.1]
    exact ⟨image_inf_le (keep (On.inl o.1)) (image_inf_le (X.space ..) (keep (On.inr (X.on_rest α k c).1))), (Lin.Map.image_sup ..).trans_le <|
      sup_le_sup (keep (Class.sup _ (On.inl o.2.2) (on_hang (Set.subset_union_left.trans Set.subset_union_right) (t.trans Set.subset_union_left))))
        ((Lin.Map.image_sup ..).trans_le (sup_le_sup (X.diag ..) (keep (On.inr (X.on_rest α k c).2))))⟩
  dsimp only [Pi.inf_apply, Pi.sup_apply]
  generalize k + Pi.single c a = k
  have : X.top k ⊓ (N' ⊔ (Z ⊔ hang X.M T β ⊔ X.treeDiagonals k α)) = X.top k ⊓ N' ⊔ X.top k ⊓ (Z ⊔ hang X.M T β ⊔ X.treeDiagonals k α) :=
    (StarFamily.cuts _ _ (StarFamily.plain_off _ (far k) o.2.1)).2 (((StarFamily.plain_off _ (far k) o.2.2).sup (StarFamily.plain_hang _ (far k) t none β)).sup (StarFamily.plain_starDiagonals ..))
  order only [this, hi k]

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [DecidableEq ι] {O : Over K S} {R : Roots K ι} {A : R.At} {b : Profile 𝔾}

variable (O A b N Z) in
structure Stable : Prop where
  top : On (⋃ i, R.sites i) N
  bot : On (⋃ i, R.sites i) Z
  exact {l J n : ℕ} {X : Tree S ι l J} {α} : O.Good R b X α n → X.Exact α n (O.tuple A) (O.cell b) N Z

theorem stable_line {w μ} (h : A.Holds room w μ) : Stable (O.emb (A.line room w μ)) ⊥ O A b := ⟨O.emb.on (A.on_sub _), Class.bot _, (·.twig h)⟩

theorem Stable.of_tendsto {X : ℕ → Ω.Sub Unit} (h : ∀ᶠ i in atTop, Stable (X i) ⊥ O A b) (t : Tendsto X atTop (𝓝 N)) (o : On (⋃ i, R.sites i) N) :
    Stable N ⊥ O A b := ⟨o, Class.bot _, fun g k c le => exact_of_tendsto t (h.mono fun _ h => h.exact g k c le)⟩

variable (O ι) in
structure BundleWithWideSections where
  Y : Sheaf Ω G P ι
  U : Set Site
  R : Roots K ι
  M : R.At
  b : Profile 𝔾
  d : ι → Fin 2 → ℕ+
  w : ι → Width
  lies : Y.LiesOn U
  countable : U.Countable
  apart : Disjoint U (⋃ i, R.sites i)
  slim : O.IsThinSimplex b
  splits : Splits S Y fun i a => d i a / 2
  big (i a) : d i a < w i a
  width (i) : rate • M.w i = fun a => w i a + (2 * G.m * Fintype.card ι + 1 : ℕ) * d i a

namespace BundleWithWideSections
variable (H : BundleWithWideSections ι O)

def sites : Set Site := H.U ∪ ⋃ i, H.R.sites i
def source : Ω.Sub Unit := H.Y.space ⊓ (O.tuple H.M).space
def tupleDiagonals (T : Tuple Ω G P ι) (Z : Ω.Sub Unit) : Ω.Sub Unit := rels H.Y (O.tuple H.M) ⊔ (Z ⊔ hang (O.tuple H.M) T (O.cell H.b))

def rank (T : Tuple Ω G P ι) (N Z : Ω.Sub Unit) : ℝ := exc (N ⊓ H.source) (H.tupleDiagonals T Z) / T.unit

theorem countable_sites : H.sites.Countable := H.countable.union (Set.countable_iUnion H.R.countable)
theorem subset : (O.tuple H.M).sites ⊆ H.sites := (O.sites_subset _).trans Set.subset_union_right
theorem on_source : On H.sites H.source := Class.inf _ (On.inl H.lies.space) (On.mono (Tuple.on_space _) H.subset)
theorem on_rels : On H.sites (rels H.Y (O.tuple H.M)) := Modules.on_rels (H.lies.mono Set.subset_union_left) H.subset

variable [S.Smooth] [Tight S] (off : Disjoint H.sites (⋃ i, R.sites i))
include off

theorem flat {A : ℕ → R.At} (wide : ∀ a, room ≤ (A a).w) {t : ℕ → Fin h → Ω.Map Unit Unit} (o : ∀ a < h, ∀ j, On (⋃ i, R.sites i) (t a j).graph)
    (comm : ∀ a, a + 1 < h → ∀ i j, t (a + 1) i * t a j = t (a + 1) j * t a i) {N Z : ℕ → Ω.Sub Unit} (s : ∀ a ≤ h, Stable (N a) (Z a) O (A a) H.b)
    (on : ∀ a, On (⋃ i, R.sites i) (N a) ∧ On (⋃ i, R.sites i) (Z a))
    (maps : ∀ a < h, ∀ i, (t a i).image (N a) ≤ N (a + 1) ∧ (t a i).image (Z a) ≤ Z (a + 1))
    (diag : ∀ a < h, ∀ i, (t a i).image (hang (O.tuple H.M) (O.tuple (A a)) (O.cell H.b)) ≤ hang (O.tuple H.M) (O.tuple (A (a + 1))) (O.cell H.b))
    (own : ∀ {l J n} {X : Tree S ι l J} {α}, O.Good R H.b X α n →
      (∀ a < h, ∀ i, (t a i).image (hang X.M (O.tuple (A a)) (O.cell H.b)) ≤ hang X.M (O.tuple (A (a + 1))) (O.cell H.b)) ∧
      ∀ k : Fin J → ℕ, (∀ c, k c ≤ n) → Exact t (N · ⊓ X.top k) (fun a => Z a ⊔ hang X.M (O.tuple (A a)) (O.cell H.b) ⊔ X.treeDiagonals k α) 0) :
    Exact t (N · ⊓ H.source) (fun a => H.tupleDiagonals (O.tuple (A a)) (Z a)) 0 := by
  have := SteinbergRankThree.Picard.Modules.torsionFree_of_adic K
  have := SteinbergRankThree.Picard.Modules.torsionFree_of_emb O.emb
  let T : Test S ι h := ⟨⟨(O.tuple <| A ·), fun a => if a < h then t a else 0, _, Set.countable_iUnion R.countable, (O.tuple_mem <| A ·),
    (O.sites_subset <| A ·), fun a j => by split_ifs with l; exacts [o a l j, Class.HasMap.zero], fun a i j => by
      by_cases l : a + 1 < h <;> simp [l, Nat.lt_of_succ_lt, comm a]⟩, N, Z, (on · |>.1), (on · |>.2), fun i l => by simpa [l] using maps _ l i⟩
  have e (a) (l : a < h) : T.op a = t a := ite_eq_left l
  obtain ⟨u, m⟩ := Set.disjoint_union_left.1 off
  refine (exact_iff.2 (Modules.flat (t := T) (M := O.tuple H.M) (d := (H.d · ·)) H.splits H.lies H.countable u.symm
    ⟨fun a i => H.slim.fits (O.tuple_mem ..) (O.one_le_width _ (wide a) i) i, H.slim.peak, _, fun J n w big ε p Q sub c =>
      (O.exists_tree H.slim J n big p H.d sub c).imp fun X => .imp_right (·.mono fun α g => ⟨fun i l => e _ l ▸ (own g).1 _ l i,
        fun l => ((own g).2 _ l).of_eq le_rfl (e · · |>.symm) (fun _ _ => rfl) fun _ _ => rfl, fun c l => (s _ l).exact g _ c⟩)⟩
    ⟨(m.symm.union_left H.apart).mono_right (O.sites_subset _), O.tuple_mem _, fun i => (O.width_eq ..).trans (H.width i)⟩ H.big
    fun a l => e a l ▸ diag a l)).of_eq le_rfl e (fun _ _ => inf_assoc ..) fun _ _ => rfl

theorem rank_sub (wide : room ≤ A.w) (x : Stable N Z O A H.b) (y : Stable N' Z O A H.b) (o : On (⋃ i, R.sites i) Z') (le : N' ≤ N) (lo : N' ⊔ Z ≤ Z')
    (hi : ∀ {J} (B : StarFamily ι (Fin J) S) α, (∀ j, Disjoint (⋃ i, R.sites i) (B.T j).sites) → letI D := hang (B.T none) (O.tuple A) (O.cell H.b)
      N ⊓ (Z' ⊔ D ⊔ B.starDiagonals univ α) ≤ N' ⊔ (Z ⊔ D ⊔ B.starDiagonals univ α)) :
    Stable N Z' O A H.b ∧ H.rank (O.tuple A) N Z' = H.rank (O.tuple A) N Z - H.rank (O.tuple A) N' Z := by
  replace hi {l J n} {X : Tree S ι l J} {α} (g : O.Good R H.b X α n) (k) : N ⊓ (Z' ⊔ hang X.M _ _ ⊔ X.treeDiagonals k α) ≤ N' ⊔ (Z ⊔ hang X.M _ _ ⊔ X.treeDiagonals k α) :=
    hi (X.toStarFamily k) _ (Option.rec g.off.1 fun c => (g.off.2 c).mono_right (Net.subset ..))
  have stable {W} (o) (a : N' ⊔ Z ≤ W) (b : W ≤ Z') : Stable N W O A H.b := ⟨x.top, o, fun g =>
    (x.exact g).quot (y.exact g) g.off (O.sites_subset A) ⟨x.top, y.top, x.bot⟩ le a fun k => le_trans (by gcongr) (hi g k)⟩
  have all (a : ℕ) : Stable N (a.rec (N' ⊔ Z) fun _ _ => Z') O A H.b := by cases a; exacts [stable (Class.sup _ y.top x.bot) le_rfl lo, stable o lo le_rfl]
  have e := exact_one.1 (H.flat off (A := fun _ => A) (N := fun _ => N) (Z := fun a => a.rec (N' ⊔ Z) fun _ _ => Z') (fun _ => wide)
    (fun _ _ _ => Class.HasMap.one) (by simp) (fun a _ => all a) (fun a => ⟨x.top, (all a).bot⟩)
    (by simpa using lo) (by simp) fun g => ⟨by simp, fun k _ => exact_one.2 (by change _ ⊓ (Z' ⊔ _ ⊔ _) ≤ N' ⊔ Z ⊔ _ ⊔ _; order only [hi g k])⟩)
  refine ⟨stable o lo le_rfl, ?_⟩
  have cut : H.source ⊓ (N' ⊔ H.tupleDiagonals (O.tuple A) Z) = H.source ⊓ N' ⊔ H.source ⊓ H.tupleDiagonals (O.tuple A) Z := by
    let F := H.Y.sum (O.tuple H.M) (H.apart.mono H.lies.sites (O.sites_subset _))
    have d : Disjoint (⋃ i, R.sites i) F.sites := off.symm.mono_right (by simpa [F] using ⟨H.lies.sites.trans Set.subset_union_left, H.subset⟩)
    have c : Cuts (factors F) H.source := .inf (.finsetInf fun i _ => .frame (factors F) (.inl i)) (.finsetInf fun i _ => .frame (factors F) (.inr i))
    have far {X} (o) : Plain (factors F) X := .off o (d.mono_right <| F.subset_sites ·)
    exact (c (far y.top)).2 <| .sup (.sup (.of <| Sum.rec (fun i => .inl (inf_le_of_left_le (H.Y.space_le i))) fun i => .inr <|
        On.mono (Class.inf _ H.lies.space H.lies.rel) (H.apart.mono_right ((Tuple.subset_sites _ i).trans (O.sites_subset _))).subset_compl_right)
      (.finsetSup fun i _ => .D (A := F.frame (.inr i)) (B := F.frame (.inl i)) (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) _))
      (.sup (far x.bot) (.finsetSup fun i _ => .D (A := F.frame (.inr i)) (.inl ⟨_, rfl⟩)
        (.inr (d.mono_left ((Tuple.subset_sites _ i).trans (O.sites_subset _)))) _))
  have add := excess_add_excess₂ (N ⊓ H.source) (N' ⊓ H.source) (H.tupleDiagonals (O.tuple A) Z)
  rw [sup_of_le_left (inf_le_inf_right _ le)] at add
  rw [rank, rank, rank, ← sub_div, ← add, add_sub_cancel_right, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  congr 3
  change _ ⊓ H.tupleDiagonals _ Z' ≤ H.tupleDiagonals _ (N' ⊔ Z) at e
  dsimp only [tupleDiagonals] at e cut ⊢; order only [e, cut, lo]

end BundleWithWideSections
end SteinbergForms.Minors.Modules
