import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.ForestKoszulComplex
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.Basic
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.RootExistence

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations Maass RankTwoForms Half Lam Function Filter Finset

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

namespace FrameChainWithNet

variable (B : FrameChainWithNet K) {a : ℕ}

theorem frame_mem (a) : B.frame a ∈ frames K := Framing.frame_mem _

theorem countable : B.sites.Countable := B.R.countable ()

theorem width_eq (l : a ≤ B.length) : (B.frame a).width = (B.frame 0).width + a * (rate * B.w) := by
  simp only [Framing.frame_width, B.w_eq l]; ring

theorem unit_eq (a) : (B.frame a).unit = (B.frame 0).unit := rfl

theorem sites_le (a) : (B.frame a).sites ⊆ B.sites := (B.A a).subset ()

theorem net_maps (l : a < B.length) (c) : (B.A a).Maps (B.A (a + 1)) (B.net c) := .of_isSect (B.isNet.power c).1 fun γ => by
  have e : (B.A (a + 1)).w () = (B.A a).w () + B.w := by rw [B.w_eq l, B.w_eq l.le]; push_cast; ring
  filter_upwards [scaledExponent_add ((B.A a).pos ()).le B.pos.le] with i h
  ext z; simp [canonical, e, h, pow_mul, pow_add, -inv_pow]

theorem on_op (a c) : On B.sites (B.op a c).graph := by
  unfold op; split
  · exact (Roots.At.on_op (B.isNet.power c).1.1).mono (Set.iUnion_subset fun _ => le_rfl)
  · exact show (0 : Bop K).On B.sites from .zero

theorem image_le (a c X) : (B.op a c).image X ≤ (B.frame (a + 1)).space := by
  unfold op; split; exacts [(B.net_maps ‹_› c).image_le X (), by simp]

theorem image_K_le (a c x ψ) : (B.op a c).image ((B.frame a).K x ψ) ≤ (B.frame (a + 1)).K x ψ := by
  unfold op; split; exacts [(B.net_maps ‹_› c).image_K_le () x ψ, by simp]

theorem op_comm (a c d) : (B.op (a + 1) c).comp (B.op a d) = (B.op (a + 1) d).comp (B.op a c) := by
  by_cases l : a + 1 < B.length
  · have k := Nat.lt_of_succ_lt l
    simp only [op, l, k, ite_true]
    change Bop.val (_ * _) = Bop.val (_ * _)
    rw [(B.net_maps k d).op_mul (B.isNet.power c).1.1, (B.net_maps k c).op_mul (B.isNet.power d).1.1, mul_comm]
  · simp [op, l]

end FrameChainWithNet

theorem exists_frameChainWithNet (L : Label K Hs Γ G) {w d : ℝ} {S : Set Site} (n) (p : 0 < w) (q : 0 < d) (c : S.Countable) :
    ∃ B : FrameChainWithNet K, (B.frame 0).width = w ∧ rate * B.w = d ∧ B.length = n ∧ Disjoint B.sites S := by
  have r := rate_pos
  have f := (Set.finite_Iic n).image fun a : ℕ => (w + a * d) / rate
  obtain ⟨R, s, h⟩ := exists_roots L Unit f.countable f.bddAbove c
  choose A e using fun a : ℕ => h (fun _ => (w + (a ⊓ n : ℕ) * d) / rate) (fun _ => by positivity) fun _ => ⟨_, min_le_right a n, rfl⟩
  exact ⟨⟨R, A, n, d / rate, by positivity, fun l => by simp only [e, inf_eq_left.2 l]; simp; ring⟩, by simp [e]; field, mul_div_cancel₀ _ r.ne', rfl, (s ()).symm⟩

variable (K) in
structure Bough (J : ℕ) where
  root : Frame K 𝔾 Lam.Point
  leaf : Fin J → FrameChainWithNet K
  α : Fin J → Profile 𝔾
  root_mem : root ∈ frames K
  apart (j) : Disjoint root.sites (leaf j).sites
  disjoint : Pairwise fun i j => Disjoint (leaf i).sites (leaf j).sites

namespace Bough

section

variable {J : ℕ} (b : Bough K J) (k : Fin J → ℕ)

def sites : Set Site := b.root.sites ∪ ⋃ j, (b.leaf j).sites

def space : K.Sub Unit := b.root.space ⊓ univ.inf fun j => ((b.leaf j).frame (k j)).space

def valuedBranchRelations (T : Frame K 𝔾 Lam.Point) (β : Profile 𝔾) : K.Sub Unit := b.root.D T β ⊔ univ.sup fun j => b.root.D ((b.leaf j).frame (k j)) (b.α j)

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : ι → ℕ} (R : Roots K ι) (W : ι → ℝ) (β : Profile 𝔾) (b : ∀ i, Bough K (J i)) (k : ∀ i, Fin (J i) → ℕ)

structure Suits : Prop where
  apart (i j) : Disjoint (R.sites i) (b j).sites
  disjoint : Pairwise fun i j => Disjoint (b i).sites (b j).sites
  sparse_root : Sparse graphSpread (support β.star)
  sparse (i j) : Sparse graphSpread (support ((b i).α j))
  spare (i) : graphCostWidth * β.peak < W i
  root (i) : rate * (graphCostWidth * (β.peak + ∑ j, ((b i).α j).peak)) < (b i).root.width
  wide (i j) : rate * (graphCostWidth * ((b i).α j).peak) < (((b i).leaf j).frame 0).width

variable (J) in
abbrev Node : Type := ι ⊕ Σ i, Fin (J i)

@[simps] def hanging : Hanging ι (Node J) where
  up := Sum.map id (.inl ·.1)
  depth := Sum.elim 0 1
  depth_lt := by rintro (_ | _) (_ | _) <;> simp
  α := Sum.elim (fun _ => β.star) fun x => (b x.1).α x.2

def nodeFrame : Node J → Frame K 𝔾 Lam.Point := Sum.elim (fun i => (b i).root) fun x => ((b x.1).leaf x.2).frame (k x.1 x.2)

def nodeSites : Node J → Set Site := Sum.elim (fun i => (b i).root.sites) fun x => ((b x.1).leaf x.2).sites

theorem inf_space : (univ.inf fun x => (nodeFrame b k x).space) = ⨅ i, (b i).space (k i) :=
  eq_of_forall_le_iff fun _ => by simp [nodeFrame, space, forall_and, Sigma.forall]

theorem hanging_relations_eq_iSup (T) : (hanging β b).diagonalSum₂ T (nodeFrame b k) = ⨆ i, (b i).valuedBranchRelations (k i) (T i) β :=
  eq_of_forall_ge_iff fun _ => by simp [nodeFrame, valuedBranchRelations, Hanging.diagonalSum₂, forall_and, Sigma.forall]

theorem update_nodeFrame (i j e) :
    update (nodeFrame b k) (.inr ⟨i, j⟩) (((b i).leaf j).frame (k i j + e)) = nodeFrame b (update k i (k i + Pi.single j e)) := by
  funext x
  obtain _ | ⟨c, d⟩ := x; simp [nodeFrame]
  obtain rfl | n := eq_or_ne c i
  · obtain rfl | n := eq_or_ne d j <;> simp [nodeFrame, *]
  · simp [nodeFrame, n]

variable {R W β b k} (s : Suits R W β b) {w : ℝ} {μ ν : PiLine ι}
include s

theorem Suits.fits (l : ∀ i j, k i j ≤ ((b i).leaf j).length) : (hanging β b).Fits R W (nodeSites b) (nodeFrame b k) := by
  have sub : ∀ x, nodeSites b x ⊆ (b (x.elim id (·.1))).sites :=
    Sum.rec (fun _ => Set.subset_union_left) fun x _ m => .inr (Set.mem_iUnion.2 ⟨x.2, m⟩)
  refine ⟨Sum.rec (fun i => (b i).root_mem) fun _ => FrameChainWithNet.frame_mem _ _, Sum.rec (fun _ => le_rfl) fun _ => FrameChainWithNet.sites_le _ _,
    Sum.rec (fun i => (b i).root.countable) fun _ => FrameChainWithNet.countable _, fun i x => (s.apart i _).mono_right (sub x), fun x y n => ?_,
    Sum.rec (fun _ => s.sparse_root) fun _ => s.sparse _ _, fun i => by simpa [Hanging.load, sum_filter] using s.spare i, Sum.rec (fun i => ?_) fun ⟨i, j⟩ => ?_⟩
  · refine (eq_or_ne (x.elim id (·.1)) (y.elim id (·.1))).elim ?_ fun n => (s.disjoint n).mono (sub x) (sub y)
    obtain i | ⟨i, j⟩ := x <;> obtain c | ⟨c, d⟩ := y <;> rintro (rfl : i = c)
    exacts [(n rfl).elim, (b i).apart d, ((b i).apart j).symm, (b i).disjoint (by simpa using n)]
  · simpa [Hanging.load, sum_filter, nodeFrame, Fintype.sum_sigma] using s.root i
  · refine lt_of_lt_of_eq (lt_add_of_lt_of_nonneg ?_ (mul_nonneg (by simp) (mul_pos rate_pos (FrameChainWithNet.pos _)).le)) (FrameChainWithNet.width_eq _ (l i j)).symm
    simpa [Hanging.load, sum_filter] using s.wide i j

variable [Nonempty ι] (l : ∀ i j, k i j + netSize σ ≤ ((b i).leaf j).length)
include l

theorem Suits.exact_net {h} {q : Fin h → σ → _} (net : IsNet μ w q) (pos : 0 < w) {A : ℕ → R.At} {d : ℕ → PiLine ι}
    (e : ∀ a ≤ h, d a = ν + (a + 1) • μ) (holds : ∀ a ≤ h, (A a).Holds W w (d a)) :
    Modules.Exact (fun a c => ((A a).op (A (a + 1)) (q c)).val) (fun a => (A a).line W w (d a) ⊓ ⨅ i, (b i).space (k i))
      (fun a => ⨆ i, (b i).valuedBranchRelations (k i) ((A a).frame i) β) 0 := by
  simpa only [inf_space, hanging_relations_eq_iSup] using (s.fits fun i j => le_of_add_le_left (l i j)).exact_net net pos e holds

theorem Suits.exact_leaf {A : R.At} (holds : A.Holds W w μ) (i j) :
    Modules.Exact (fun e => ((b i).leaf j).op (k i j + e)) (fun e => A.line W w μ ⊓ ⨅ c, (b c).space (update k i (k i + Pi.single j e) c))
      (fun e => ⨆ c, (b c).valuedBranchRelations (update k i (k i + Pi.single j e) c) (A.frame c) β) 0 := by
  simpa only [update_nodeFrame, inf_space, hanging_relations_eq_iSup] using
    (s.fits fun i j => le_of_add_le_left (l i j)).exact_update_frame holds ((b i).leaf j) (b := .inr ⟨i, j⟩) rfl le_rfl (l i j)

end Bough

end SteinbergRankThree.Picard
