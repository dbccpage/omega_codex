import Gln.GaussianModel.RationalPoints.Isotropic.NeutralLimit
import Gln.GaussianModel.RationalPoints.Isotropic.ChartProduct
import Gln.GaussianModel.RationalPoints.Isotropic.ChartExistence
import Gln.GaussianModel.RationalPoints.ProfileCalculus.SlopeAdditivityPrice

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Filter Topology
variable {L : Lin} [World L] {ι α : Type} [Finite ι] {C K : Class L} {g : Equiv.Perm Site} {R S T : Set Site}

structure Move (K : Class L) (g : Equiv.Perm Site) (r : ℝ) extends PartialRankEmbedding K L where
  pos : 0 < r
  mem {ι : Type} [Finite ι] {X : L.Sub ι} : K X → K (toFun X)
  on {ι : Type} [Finite ι] {X : L.Sub ι} {S : Set Site} : On S X → On (g '' S) (toFun X)
  isBundleAndHeightEq {ι : Type} [Finite ι] {X : L.Sub ι} : K X → Bdl X → Bdl (toFun X) ∧ ht (toFun X) = r * ht X
  h0_eq {X Y : L.Sub Unit} : K X → K Y → IsSubbundlePair X Y → ∀ w, h0 (toFun X) (toFun Y) (r * w) = r * h0 X Y w

@[reducible] def Move.copy (h : K.IsCopyClosedClass) (g) : Move K g 1 :=
  ⟨(perm g).toPartialRankEmbedding K, one_pos, h.perm g, fun o => On.image o g, fun _ b => by simp [b, ht_perm], fun _ _ s => by simp [h0_perm g s]⟩

@[reducible] def Move.tr [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z) (u : Z) : Move c.Alg 1 (Z.exp u) :=
  ⟨c.tr u, Real.exp_pos _, c.alg_tr u, by simp, fun a b => c.bundle_translate_and_height a b u, fun x y s => c.h0_translate_of_subquotient x y s u⟩

section
variable {J : Type} {r ε : ℝ} (φ : Move K g r) {X : J → L.Sub ι}

theorem Move.isSubbundlePair_toFun {X Y : L.Sub ι} (x : K X) (y : K Y) (h : IsSubbundlePair X Y) : IsSubbundlePair (φ.toFun X) (φ.toFun Y) := ⟨(φ.isBundleAndHeightEq x h.1).1, (φ.isBundleAndHeightEq y h.2).1, φ.mono x y h.3⟩

namespace Pieces
variable (W : Pieces L J) (h : W.StageInClass K)

@[simps] def move : Pieces L J :=
  ⟨fun j => φ.toFun (W.lo j), fun j => φ.toFun (W.hi j), W.weight, fun j => r * W.shift j, fun j => φ.isSubbundlePair_toFun (h j).1 (h j).2 (W.subq j), W.nonneg⟩

theorem bot_move (j) : (W.move φ h).bot j = φ.toFun (W.bot j : L.Sub ι) := (φ.map_pow (h j).1).symm
theorem top_move (j) : (W.move φ h).top j = φ.toFun (W.top j : L.Sub ι) := (φ.map_pow (h j).2).symm

variable {W} in
theorem Has.move (x : W.Has (On S) X) (k : ∀ j, K (X j)) : (W.move φ h).Has (On (g '' S)) fun j => φ.toFun (X j) :=
  ⟨fun j => (W.bot_move φ h j).trans_le (φ.mono (h.has_bot.3 j) (k j) (x.1 j)),
    fun j => (φ.mono (k j) (h.has_top.3 j) (x.2 j)).trans (W.top_move φ h j).ge, fun j => φ.on (x.3 j)⟩

variable [Fintype J]

@[simp] theorem size_move : (W.move φ h).size = W.size := by simp [size, Pieces.exc, h _]

@[simp] theorem defect_move : (W.move φ h).defect = r * W.defect := by
  simp only [defect, Pieces.h0, Pieces.h1, ← Finset.sum_add_distrib, Finset.mul_sum, move, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := GaussianFoundations.h0_sub_h1 (φ.toFun (W.lo j)) (φ.toFun (W.hi j)) (r * W.shift j)
  rw [(φ.isBundleAndHeightEq (h j).1 (W.subq j).1).2, (φ.isBundleAndHeightEq (h j).2 (W.subq j).2).2, φ.rk_eq (h j).1, φ.rk_eq (h j).2] at this
  linear_combination W.weight j * (2 * φ.h0_eq (h j).1 (h j).2 (W.subq j) (W.shift j) - this + r * GaussianFoundations.h0_sub_h1 (W.lo j) (W.hi j) (W.shift j))

end Pieces

namespace Chart
variable (τ : Chart L J) (h : τ.ChartInClasses K K)

@[reducible] def move (S T : Set Site) (l : S ⊆ T) (a : g '' τ.aux ⊆ S) (s : g '' τ.sites ⊆ T) : Chart L J where
  P := τ.P
  piece := τ.piece
  f p := φ.onMap (τ.f p)
  lo p := φ.toFun (τ.lo p)
  hi p := φ.toFun (τ.hi p)
  aux := S
  sites := T
  subset := l
  subq p := φ.isSubbundlePair_toFun (h p).2.1 (h p).2.2 (τ.subq p)
  on_lo p := On.mono (φ.on (τ.on_lo p)) a
  on_hi p := On.mono (φ.on (τ.on_hi p)) a
  on_f p := by rw [Class.HasMap, φ.graph_onMap (h p).1]; exact On.mono (φ.on (τ.on_f p)) s
  neutral p := by simpa [Class.HasMap, φ.graph_onMap (h p).1, neutral_iff, (τ.neutral p).2] using φ.isBundleAndHeightEq (h p).1 (τ.neutral p).1

variable {l : S ⊆ T} {a : g '' τ.aux ⊆ S} {s : g '' τ.sites ⊆ T}

theorem pull_move (x : ∀ j, K (X j)) : (τ.move φ h S T l a s).pull (fun j => φ.toFun (X j)) = φ.toFun (τ.pull X) := by
  have y p := K.sup (x (τ.piece p)) (K.pow (h p).2.1)
  rw [pull, pull, φ.map_inter fun p => (hasMap_along (h p).1).preimage (y p)]
  congr! 2 with p
  rw [φ.map_preimage (hasMap_along (h p).1) (y p), φ.map_sup (x _) (K.pow (h p).2.1)]
  simp [along, x, h p, (h p).1.right, (h p).1.right.comp]

variable {τ}

theorem ChartInClasses.move (k : τ.ChartInClasses C K) (c : ∀ X : L.Sub (Unit ⊕ Unit), C X → C (φ.toFun X)) : (τ.move φ h S T l a s).ChartInClasses C K := fun p =>
  ⟨by rw [Class.HasMap, φ.graph_onMap (h p).1]; exact c _ (k p).1, φ.mem (h p).2.1, φ.mem (h p).2.2⟩

theorem ChartInClasses.mono {C' K'} (k : τ.ChartInClasses C K) (c : C ≤ C') (l : K ≤ K') : τ.ChartInClasses C' K' := fun p => ⟨c (k p).1, l (k p).2.1, l (k p).2.2⟩

theorem Fits.move [Fintype J] {W : Pieces L J} (f : τ.Fits K W ε) (w : W.StageInClass K) (o : (W.move φ w).StageInClass (On (T \ S))) :
    (τ.move φ h S T l a s).Fits K (W.move φ w) ((1 + r) * ε) := by
  have p := φ.pos; have e := f.nonneg
  obtain ⟨D, ⟨k, b⟩, t, x, u, v⟩ := f.dom
  refine ⟨o, by simpa [h _] using f.weight, fun q => ?_, ?_, φ.toFun D, ⟨φ.mem k, (φ.isBundleAndHeightEq k b).1⟩, by rw [(φ.isBundleAndHeightEq k b).2]; nlinarith, ?_, ?_, fun q => ?_⟩
  · simp only [Pieces.move, ← mul_neg, φ.h0_eq (h q).2.1 (h q).2.2 (τ.subq q), φ.rk_eq (h q).2.1, φ.rk_eq (h q).2.2]
    nlinarith [f.slopes q, rk_mono (τ.subq q).3]
  · simp only [Pieces.move]; rw [τ.pull_move φ h fun j => (w j).1, φ.rk_eq (τ.pull_mem h fun j => (w j).1)]; nlinarith [f.ker]
  · rw [← φ.map_top, φ.exc_apply_apply K.top k]; nlinarith
  · exact (φ.mono k (τ.pull_mem h fun j => (w j).2) u).trans (τ.pull_move φ h fun j => (w j).2).ge
  · simpa [h q, w _, K.sup] using φ.mono k ((h q).1.preimage (K.sup (w _).1 (h q).2.2)) (v q)

theorem Fits.of_le [Fintype J] {W : Pieces L J} (f : τ.Fits C W ε) (l : C ≤ K) : τ.Fits K W ε :=
  { f with dom := f.dom.imp fun _ h => ⟨⟨l h.1.1, h.1.2⟩, h.2⟩ }

end Chart

theorem Pieces.size_pi [Fintype J] [Fintype α] [DecidableEq α] {W : α → Pieces L J} {S : α → Set Site} (d : Pairwise fun a b => Disjoint (S a) (S b))
    (o : ∀ a, (W a).StageInClass (On (S a))) :
    (pi W).size = ∏ a, (W a).size ∧ (pi W).defect ≤ ∑ b, ∏ a, if a = b then (W a).defect else (W a).size := by
  let δ (X Y : L.Sub Unit) t := h0 X Y t + h1 X Y t
  have key (j : α → J) (s : Finset α) : let Y := s.inf fun a => (W a).hi (j a); let X := Y ⊓ s.sup fun a => (W a).lo (j a)
      exc Y X = ∏ a ∈ s, exc ((W a).hi (j a)) ((W a).lo (j a)) ∧ δ X Y (∑ a ∈ s, (W a).shift (j a)) ≤
        ∑ b ∈ s, ∏ a ∈ s, if a = b then δ ((W a).lo (j a)) ((W a).hi (j a)) ((W a).shift (j a)) else exc ((W a).hi (j a)) ((W a).lo (j a)) := by
    induction s using Finset.cons_induction with
    | empty => simpa [δ, h0_top] using (h1_le_ht (isSubbundlePair_bot (Bdl.top (L := L) (ι := Unit))) le_rfl)
    | cons a s n ih =>
      have q := adds_cons (Y' := fun a => (W a).lo (j a)) (Y := fun a => (W a).hi (j a)) n ((W a).subq _) (fun b _ => (W b).subq _) fun b m =>
        On.indep ((On _).prod (o b _).1 (o b _).2) ((On _).prod (o a _).1 (o a _).2) (d (ne_of_mem_of_not_mem m n))
      have ne b (m : b ∈ s) : b ≠ a ∧ a ≠ b := by grind
      simp only [Finset.prod_cons, Finset.sum_cons, ite_true]
      rw [Finset.prod_ite_of_false fun b m => (ne b m).1, Finset.sum_congr rfl (f := fun _ => _ * _) fun b m => by rw [ite_eq_right (ne b m).2],
        ← Finset.mul_sum, ← ih.1]
      grw [← ih.2, excess_of_ge₂ inf_le_left, excess_of_ge₂ inf_le_left, excess_of_ge₂ q.left.3]
      refine ⟨q.rk_eq, ?_⟩
      generalize ∑ a ∈ s, (W a).shift (j a) = t
      have := q.h0_le_add (-(W a).shift (j a)) ((W a).shift (j a) + t)
      have e (X Y : L.Sub Unit) t : δ X Y t = 2 * h0 X Y t - (ht X - ht Y + t * (rk Y - rk X)) := by rw [← GaussianFoundations.h0_sub_h1]; ring
      rw [neg_add_cancel_left, neg_neg] at this
      rw [e, e, e, q.rk_eq, q.ht_eq]; linarith
      simp
  have e (W : Pieces L J) (p) [Decidable p] : (if p then W.defect else W.size) =
      ∑ j, W.weight j * if p then δ (W.lo j) (W.hi j) (W.shift j) else exc (W.hi j) (W.lo j) := by
    split; simp [defect, Pieces.h0, Pieces.h1, δ, mul_add, Finset.sum_add_distrib]; rfl
  constructor
  · simp only [size, Pieces.exc, Fintype.prod_sum, Finset.prod_mul_distrib, ← (key _ _).1]; rfl
  simp only [e, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, defect, Pieces.h0, Pieces.h1, ← Finset.sum_add_distrib, ← mul_add, add_zero]
  exact (pi W).sum_le fun j => (key j _).2

theorem Pieces.h1_le_defect [Fintype J] (W : Pieces L J) : 0 ≤ W.h1 W.lo W.hi 0 ∧ W.h1 W.lo W.hi 0 ≤ W.defect :=
  ⟨W.sum_nonneg fun j => h1_nonneg (W.subq j) _, le_add_of_nonneg_left (W.sum_nonneg fun j => h0_nonneg (W.subq j) _)⟩

end

variable {I : Type} {J : I → Type} {𝒰 : Ultrafilter I}

namespace Atlas
variable {r : I → ℝ}

def AtlasInClasses (A : Atlas L J) (C K : Class L) : Prop := ∀ n, (A.chart n).ChartInClasses C K

@[reducible] def move (A : Atlas L J) (φ : ∀ n, Move K g (r n)) (h : A.AtlasInClasses K K) : Atlas L J :=
  ⟨fun n => (A.chart n).move (φ n) (h n) (g '' A.aux) (g '' A.sites) (Set.image_mono (A.aux_eq n ▸ A.sites_eq n ▸ (A.chart n).subset))
    (by rw [A.aux_eq]) (by rw [A.sites_eq]), _, _, A.countable.image g, fun _ => rfl, fun _ => rfl⟩

@[reducible] def pi [Fintype α] (A : α → Atlas L J) (d : Pairwise fun a b => Disjoint (A a).sites (A b).sites) : Atlas L fun n => α → J n :=
  ⟨fun n => .pi (fun a => (A a).chart n) (by simpa only [sites_eq]), ⋃ a, (A a).aux, ⋃ a, (A a).sites, Set.countable_iUnion fun a => (A a).countable,
    by simp [aux_eq], by simp [sites_eq]⟩

variable [∀ n, Fintype (J n)]

theorem Fits.move {A : Atlas L J} {W} (f : A.Fits 𝒰 K W) (φ : ∀ n, Move K g (r n)) (h : A.AtlasInClasses K K) (w : ∀ n, (W n).StageInClass K) {a} (t : Tendsto r 𝒰 (𝓝 a)) :
    (A.move φ h).Fits 𝒰 K fun n => (W n).move (φ n) (w n) :=
  let ⟨_, e, k⟩ := f.fits
  ⟨⟨by simpa using f.size, by simpa using t.mul f.defect⟩, _, by simpa using (t.const_add 1).mul e, fun n =>
    (k n).move (φ n) (h n) (a := by rw [A.aux_eq]) (s := by rw [A.sites_eq]) (S := g '' A.aux) (T := g '' A.sites) (w n) fun j =>
      Set.image_sdiff g.injective .. ▸ ⟨(φ n).on (f.on n j).1, (φ n).on (f.on n j).2⟩⟩

theorem Fits.pi [Fintype α] [DecidableEq α] {A : α → Atlas L J} {W : α → ∀ n, Pieces L (J n)} (d) (f : ∀ a, (A a).Fits 𝒰 K (W a)) :
    (pi A d).Fits 𝒰 K fun n => .pi (W · n) := by
  choose ε e k using fun a => (f a).fits
  have s n := Pieces.size_pi (W := (W · n)) (d.mono fun _ _ => .mono Set.sdiff_subset Set.sdiff_subset) fun a => (f a).on n
  refine ⟨⟨by simpa [(s _).1] using tendsto_finsetProd .univ fun a _ => (f a).size,
    squeeze_zero (fun n => (Pieces.h1_le_defect _).elim le_trans) (fun n => (s n).2) ?_⟩, _, by simpa using tendsto_finsetSum .univ fun a _ => e a,
    fun n => .pi _ fun a => k a n⟩
  simpa using tendsto_finsetSum .univ fun b _ => tendsto_finsetProd (f := fun a n => if a = b then (W a n).defect else (W a n).size) (x := 𝒰)
    (a := fun a => if a = b then 0 else 1) .univ fun a _ => by split; exacts [(f a).defect, (f a).size]

end Atlas

variable [∀ n, Fintype (J n)] [Unbounded (𝒰 : Filter I)] {W : ∀ n, Pieces L (J n)} (h : NeutralLimit 𝒰 W) (o : ∀ n, (W n).StageInClass (On R))
  (r : R.Countable) (s : S.Countable) (i : S.Infinite) (d : Disjoint R S)
include h o r s i d

theorem NeutralLimit.exists_atlas_of (c : C.IsCopyClosedClass) (k : K.IsCopyClosedClass) (l : C ≤ K) (w : ∀ n, (W n).StageInClass K)
    (e : ∀ n, ∀ η > 0, 1 - (W n).size < η → (W n).defect ≤ η ^ 2 →
      ∀ᶠ T in Site.large, ∃ τ : Chart L (J n), τ.sites = T ∧ τ.aux = T \ R ∧ τ.ChartInClasses C K ∧ τ.Fits K (W n) (3 * η)) :
    ∃ A : Atlas L J, A.aux = S ∧ A.sites = R ∪ S ∧ A.AtlasInClasses C K ∧ A.Fits 𝒰 K W := by
  obtain ⟨η, p, t, -⟩ := exists_slow_pos (l := (𝒰 : Filter I)) (p := fun _ _ => True) (by simp)
  suffices ∀ n, ∃ τ : Chart L (J n), τ.aux = S ∧ τ.sites = R ∪ S ∧ τ.ChartInClasses C K ∧ τ.Fits K (W n) ((1 + 1) * (3 * (η n + |1 - (W n).size| + √(W n).defect))) by
    choose τ a b m f using this
    exact ⟨⟨τ, _, _, r.union s, a, b⟩, rfl, rfl, m, h, _, by simpa using (((t.add (h.size.const_sub 1).abs).add h.defect.sqrt).const_mul 3).const_mul (1 + 1), f⟩
  intro n
  have := p n
  obtain ⟨_, t, τ, rfl, a, m, f⟩ := Site.exists_large <| e n (η n + |1 - (W n).size| + √(W n).defect) (by positivity)
    (by linarith [le_abs_self (1 - (W n).size), Real.sqrt_nonneg (W n).defect]) (Real.sqrt_le_iff.1 (le_add_of_nonneg_left (by positivity))).2
  obtain ⟨g, fix, u⟩ := Limit.exists_into r t (F := S) (by rwa [d.sdiff_eq_right])
  have q : (W n).move (.copy k g) (w n) = W n := by simp [Pieces.move, On.fixed (o n _).1 fix, On.fixed (o n _).2 fix]
  have v : g '' τ.aux ⊆ S := by
    rw [a]; rintro _ ⟨x, m, rfl⟩
    exact (u ⟨x, m.1, rfl⟩).resolve_left fun k => m.2 (g.injective (fix _ k.2) ▸ k.2)
  refine ⟨τ.move (.copy k g) (m.mono l le_rfl) S (R ∪ S) (by simp) v (u.trans (by gcongr; simp)), rfl, rfl, .move _ _ m fun _ => c.perm g, ?_⟩
  convert f.move (.copy k g) (m.mono l le_rfl) (S := S) (T := R ∪ S) (w n) (by simpa [q, d.sdiff_eq_left] using o n)
  exact q.symm

variable [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z) (sw : c.C.HasSwaps)
include sw

theorem NeutralLimit.exists_atlas [c.Spectral] [c.spectrum.Growth] (w : ∀ n, (W n).StageInClass c.Alg) :
    ∃ A : Atlas L J, A.aux = S ∧ A.sites = R ∪ S ∧ A.AtlasInClasses c.C.toClass c.Alg ∧ A.Fits 𝒰 c.Alg W :=
  h.exists_atlas_of o r s i d c.C.ample.1 ⟨c.closed_alg, fun _ _ => c.alg_perm.2⟩ (fun _ _ _ => c.alg_of_const) w fun n _ p x y =>
    eventually_chart_alg c r sw (o n) (w n) p x ((W n).h1_le_defect.2.trans y)

theorem NeutralLimit.exists_atlas_const (w : ∀ n, (W n).StageInClass c.C.toClass) (z : ∀ n, (W n).shift = 0) :
    ∃ A : Atlas L J, A.aux = S ∧ A.sites = R ∪ S ∧ A.AtlasInClasses c.C.toClass c.C.toClass ∧ A.Fits 𝒰 c.Alg W :=
  (h.exists_atlas_of o r s i d c.C.ample.1 c.C.ample.1 le_rfl w fun n _ p x _ =>
    eventually_chart_const r sw (o n) (w n) (z n) (by linarith) (by linarith)).imp fun _ ⟨a, b, m, f⟩ =>
      ⟨a, b, m, h, f.fits.imp fun _ k => ⟨k.1, fun n => (k.2 n).of_le fun _ _ _ => c.alg_of_const⟩⟩

end GaussianFoundations.Points.Isotropic
