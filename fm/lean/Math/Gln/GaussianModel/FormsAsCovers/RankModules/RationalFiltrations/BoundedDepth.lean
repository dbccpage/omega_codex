import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.Semistable
import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.InvariantSubspaces
import Gln.GaussianModel.FormsAsCovers.RankModules.Ultraproducts.Limit

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)
open Filter Topology
open Maass (FieldUltraproduct ulim tendsto_rk_ultralimit tendsto_dist_ultralimit)
local notation "𝒰" => hyperfilter ℕ

section
variable {L L' : Lin} {A B : Set (Op L)} {X : L.Sub Unit} {m n : ℕ}

def formula : ℕ → (List (Fin 3) → Fin 3 → Op L) → L.Sub Unit
  | 0, _ => ⊤
  | n + 1, a => img (a [] 0) (formula n fun w => a (0 :: w)) ⊔
      img (a [] 1) (formula n (fun w => a (1 :: w)) ⊓ pre (a [] 2) (formula n fun w => a (2 :: w)))

def Built (A : Set (Op L)) (n : ℕ) (X : L.Sub Unit) : Prop := ∃ a : List (Fin 3) → Fin 3 → Op L, (∀ w i, a w i ∈ A) ∧ formula n a = X

theorem formula_map (φ : Hom L L') (a) : φ (formula n a) = formula n fun w i => (a w i).map φ := by
  induction n generalizing a <;> simp [formula, ← img_map, ← pre_map, *]

theorem formula_definable [Ranked L] {a : List (Fin 3) → Fin 3 → Op L} (k : ∀ w i, a w i ∈ A) : Definable A (formula n a) := by
  induction n generalizing a with
  | zero => exact .top
  | succ _ h => exact ((h fun _ => k _).img (k ..)).sup (((h fun _ => k _).inf ((h fun _ => k _).pre (k ..))).img (k ..))

namespace Built

theorem mono (l : A ⊆ B) : Built A n X → Built B n X := .imp fun _ h => ⟨fun w i => l (h.1 w i), h.2⟩

theorem map {B : Set (Op L')} (φ : Hom L L') (l : ∀ a ∈ A, a.map φ ∈ B) : Built A n X → Built B n (φ X) :=
  fun ⟨a, m, e⟩ => ⟨_, fun w i => l _ (m w i), e ▸ (formula_map φ a).symm⟩

theorem step {a b c : Op L} {Y Z} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) : Built A n X → Built A n Y → Built A n Z →
    Built A (n + 1) (img a X ⊔ img b (Y ⊓ pre c Z)) := by
  rintro ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
  refine ⟨fun w => w.casesOn ![a, b, c] ![x, y, z], ?_, by rw [formula]; simp⟩
  rintro (_ | ⟨k, w⟩) i
  exacts [by fin_cases i <;> simp [ha, hb, hc], by fin_cases k <;> simp [hx, hy, hz]]

variable (z : 0 ∈ A) (o : 1 ∈ A)
include z o

theorem deeper (h : Built A m X) (l : m ≤ n) : Built A n X := l.rec h fun _ h => by simpa using step o z z h h h

theorem top : Built A n ⊤ := deeper z o ⟨fun _ _ => 0, fun _ _ => z, rfl⟩ n.zero_le

theorem dense [Ranked L] (d : Definable A X) : X ∈ closure {X | ∃ n, Built A n X} := by
  have two {X Y} : (∃ n, Built A n X) → (∃ n, Built A n Y) → ∃ n, Built A n X ∧ Built A n Y :=
    fun ⟨m, x⟩ ⟨n, y⟩ => ⟨_, x.deeper z o (le_max_left m n), y.deeper z o (le_max_right m n)⟩
  induction d with
  | bot => exact subset_closure ⟨0 + 1, by simpa using step z z z (top z o) (top z o) (top z o)⟩
  | top => exact subset_closure ⟨0, top z o⟩
  | img m _ h => exact map_mem_closure (lipschitz_img _).continuous h fun _ ⟨n, h⟩ => ⟨n + 1, by simpa using step m z z h h h⟩
  | @pre a _ m _ h =>
    exact map_mem_closure (f := pre a) (by unfold pre; fun_prop) h fun _ ⟨n, h⟩ => ⟨n + 1, by simpa using step z o m h (top z o) h⟩
  | sup _ _ x y =>
    exact map_mem_closure₂ (f := (· ⊔ ·)) continuous_sup x y fun _ x _ y => let ⟨n, x, y⟩ := two x y; ⟨n + 1, by
      simpa [top_unique (img_le_iff.1 (img_zero.trans_le bot_le))] using step o o z x y y⟩
  | inf _ _ x y =>
    exact map_mem_closure₂ (f := (· ⊓ ·)) continuous_inf x y fun _ x Y y => let ⟨n, x, y⟩ := two x y; ⟨n + 1, by
      simpa [show pre 1 Y = Y from eq_of_forall_le_iff (by simp [← img_le_iff])] using step z o o x x y⟩
  | lim _ t h => exact isClosed_closure.mem_of_tendsto t (.of_forall h)

end Built
end

namespace Kron
variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {ι : Type} (M : Kron k ι) (j : SitedFieldEmbedding k L)

def Shallow (c : ℕ) (ζ : ℝ) (Y : k.Sub Unit) : Prop := ∃ X, Built M.ring c X ∧ dist Y X ≤ ζ

def Twin (c : ℕ) (ζ : ℝ) (Y : k.Sub Unit) : Prop := (ζ = 0 → M.Rational Y) ∧ (0 < ζ → M.Shallow c ζ Y)

structure NearShadow (W : Set Site) (m : ℕ) (e : ℝ) (P : L.Sub Unit) (Y : k.Sub Unit) : Prop where
  keeps : ∀ a ∈ off M.ring W, Keeps a Y
  rank : dist (rk P) (rk Y) ≤ e
  tilt : dist (M.tilt j P) (M.tilt j (j Y)) ≤ e
  le (C) : Built (off M.ring W) m C → rk (P ⊓ j C) ≤ rk (Y ⊓ C) + e

theorem off_zero_one (W) : 0 ∈ off (L := k) M.ring W ∧ 1 ∈ off (L := k) M.ring W :=
  ⟨(M.ring ⊓ lying (Op k) Wᶜ).zero_mem, (M.ring ⊓ lying (Op k) Wᶜ).one_mem⟩

end Kron

variable {ι : Type} {S T W : Set Site}

section
variable {k L : ℕ → Lin} [∀ n, Tensor (k n)] [∀ n, Complete (k n)] [∀ n, Products (k n)] [∀ n, Tensor (L n)] [∀ n, Complete (L n)] [∀ n, Products (L n)]

omit [∀ n, Complete (k n)] [∀ n, Products (k n)] in
theorem formula_ultralimitOperator (m) (a : ∀ n, List (Fin 3) → Fin 3 → Op (k n)) : formula m (fun w i => ultralimitOperator (a · w i)) = ulim 𝒰 fun n => formula m (a n) := by
  induction m generalizing a with
  | zero => exact Maass.ultralimit_top₂.symm
  | succ m h => simp only [formula, h fun n w => a n (_ :: w), pre_ultralimitOperator, ← Maass.ultralimit_inf, img_ultralimitOperator, ← Maass.ultralimit_sup]

theorem exists_kroneckerSequence (M : ∀ n, Kron (k n) ι) : ∃ l, Tendsto (fun n => (M n).l) 𝒰 (𝓝 l) :=
  (isCompact_Icc.ultrafilter_le_nhds' (Ultrafilter.map (fun n => (M n).l) 𝒰)
    (mem_map.2 (univ_mem' (s := (fun n => (M n).l) ⁻¹' .Icc 0 4) fun n => (M n).l_mem))).imp fun _ => And.right

theorem KroneckerSequence.shadows_of_near {M : KroneckerSequence k ι} {j : ∀ n, SitedFieldEmbedding (k n) (L n)} {P : ∀ n, (L n).Sub Unit} {Y : ∀ n, (k n).Sub Unit} {e : ℕ → ℝ}
    (c : W.Countable) (d : Disjoint (M.sites ∪ M.spare) W) (t : Tendsto e 𝒰 (𝓝 0)) (h : ∀ n, (M.term n).NearShadow (j n) W n (e n) (P n) (Y n)) :
    M.lim.Shadows (.uprod 𝒰 j) W (ulim 𝒰 P) (ulim 𝒰 Y) where
  countable := c
  apart := d
  lies := Maass.on_ultralimit (.of_forall fun n => On.mono (Steps.on_of_keeps c (h n).keeps) (Set.union_subset_union_left _ (M.sites_le n)))
  rk_eq := Maass.rk_ultralimit_eq ((tendsto_rk_ultralimit 𝒰 P).congr_dist (squeeze_zero (fun _ => dist_nonneg) (h · |>.rank) t))
  tilt_eq := by
    rw [SitedFieldEmbedding.uprod_ultralimit]
    exact tendsto_nhds_unique (M.tendsto_tilt j _) ((M.tendsto_tilt j P).congr_dist (squeeze_zero (fun _ => dist_nonneg) (h · |>.tilt) t))
  le f := by
    refine closure_minimal (t := {C | rk (ulim 𝒰 P ⊓ SitedFieldEmbedding.uprod 𝒰 j C) ≤ rk (ulim 𝒰 Y ⊓ C)}) ?_
      (isClosed_le (continuous_rk.comp (continuous_const.inf (SitedFieldEmbedding.uprod 𝒰 j).continuous)) (by fun_prop))
      (Built.dense (M.lim.off_zero_one W).1 (M.lim.off_zero_one W).2 f)
    rintro _ ⟨m, a, mem, rfl⟩
    choose x mem eq using fun w i => KroneckerSequence.exists_ring_off (mem w i) c (d.mono_left Set.subset_union_left)
    rw [← funext₂ eq, formula_ultralimitOperator m fun n w i => x w i n, Set.mem_ofPred, SitedFieldEmbedding.uprod_ultralimit, ← Maass.ultralimit_inf, ← Maass.ultralimit_inf]
    refine (le_of_tendsto_of_tendsto (tendsto_rk_ultralimit ..) ((tendsto_rk_ultralimit ..).add t) ?_).trans_eq (add_zero _)
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop m)] with n l
    exact (h n).le _ (.deeper (Kron.off_zero_one ..).1 (Kron.off_zero_one ..).2 ⟨_, fun w i => mem w i n, rfl⟩ l)

end

variable (ι) in
theorem exists_nearShadow (cS : S.Countable) (cT : T.Countable) (cW : W.Countable) (inf : W.Infinite) (d : Disjoint S T) (dW : Disjoint (S ∪ T) W) (m : ℕ)
    {e : ℝ} (pos : 0 < e) : ∃ c, ∀ {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] (j : SitedFieldEmbedding k L) (M : Kron k ι) (P),
      M.sites ⊆ S → M.spare ⊆ T → M.IsSub j P → ∃ Y, M.NearShadow j W m e P Y ∧ M.Shallow c e Y := by
  by_contra! H
  choose k L _ _ _ _ _ _ j M P a b sub bad using H
  obtain ⟨l, t⟩ := exists_kroneckerSequence M
  let N : KroneckerSequence k ι := ⟨M, S, T, cS, cT, d, a, b, l, t⟩
  obtain ⟨Y, s⟩ := Kron.exists_shadow (N.isSub j sub) cW inf dW
  obtain ⟨Y, keeps, rfl⟩ := Steps.exists_invariant_terms cW fun _ => s.keeps_off (N.isSub j sub)
  obtain ⟨_, ⟨c, a, mem, rfl⟩, near⟩ := Metric.mem_closure_iff.1 (Built.dense N.lim.ring.zero_mem N.lim.ring.one_mem (s.definable.mono off_subset)) e pos
  choose x mem eq using fun w i => KroneckerSequence.mem_ring.1 (mem w i)
  rw [← funext₂ eq, formula_ultralimitOperator c fun n w i => x w i n] at near
  have le : ∀ᶠ n in 𝒰, ∀ C, Built (off (M n).ring W) m C → rk (P n ⊓ j n C) ≤ rk (Y n ⊓ C) + e := by
    have worst n : ∃ a : List (Fin 3) → Fin 3 → Op (k n), (∀ w i, a w i ∈ off (M n).ring W) ∧ (rk (P n ⊓ j n (formula m a)) < rk (Y n ⊓ formula m a) + e →
        ∀ C, Built (off (M n).ring W) m C → rk (P n ⊓ j n C) ≤ rk (Y n ⊓ C) + e) := by
      by_contra! h
      obtain ⟨-, _, ⟨a, m, rfl⟩, l⟩ := h (fun _ _ => 0) fun _ _ => (Kron.off_zero_one ..).1
      exact (h a m).1.not_gt l
    choose a mem all using worst
    have := s.le (C := formula m fun w i => ultralimitOperator (a · w i)) <|
      formula_definable fun w i => ⟨KroneckerSequence.mem_ring.2 ⟨_, fun n => (mem n w i).1, rfl⟩, lies_ultralimitOperator fun n => (mem n w i).2⟩
    rw [formula_ultralimitOperator, SitedFieldEmbedding.uprod_ultralimit, ← Maass.ultralimit_inf, ← Maass.ultralimit_inf] at this
    exact ((tendsto_rk_ultralimit ..).eventually_lt ((tendsto_rk_ultralimit ..).add_const e) (this.trans_lt (lt_add_of_pos_right _ pos))).mono all
  refine (Eventually.exists (f := ↑𝒰) (p := fun _ : ℕ => False) ?_).choose_spec
  filter_upwards [le, (tendsto_dist_ultralimit ..).eventually_le_const near, Nat.hyperfilter_le_atTop (eventually_ge_atTop c),
    ((tendsto_rk_ultralimit 𝒰 P).dist (tendsto_rk_ultralimit 𝒰 Y)).eventually_le_const (u := e) (by simpa only [s.rk_eq, dist_self]),
    ((N.tendsto_tilt j P).dist (N.tendsto_tilt j fun n => j n (Y n))).eventually_le_const (u := e)
      (by rwa [← s.tilt_eq, SitedFieldEmbedding.uprod_ultralimit, dist_self])] with n le near big r t
  exact bad n _ ⟨keeps n, r, t, le⟩ ⟨_, .deeper (M n).ring.zero_mem (M n).ring.one_mem ⟨_, fun w i => mem w i n, rfl⟩ big, near⟩

variable (ι) in
theorem exists_twinShadow (cS : S.Countable) (cT : T.Countable) (cW : W.Countable) (inf : W.Infinite) (d : Disjoint S T) (dW : Disjoint (S ∪ T) W) (m : ℕ)
    {e ζ : ℝ} (pos : 0 < e) (zp : 0 ≤ ζ) : ∃ c, ∀ {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] (j : SitedFieldEmbedding k L)
      (M : Kron k ι) (P), M.sites ⊆ S → M.spare ⊆ T → M.IsSub j P → ∃ Y, M.NearShadow j W m e P Y ∧ M.Twin c ζ Y ∧ M.tilt j (j Y) ≤ M.tilt j P + ζ := by
  obtain rfl | zp := zp.eq_or_lt
  · refine ⟨0, fun j M P a b h => (Kron.exists_shadow h cW inf (dW.mono_left (Set.union_subset_union a b))).imp fun Y s =>
      ⟨⟨fun _ => s.keeps_off h, by simp [s.rk_eq, pos.le], by simp [s.tilt_eq, pos.le], ?_⟩, ⟨fun _ => s.toRational, by simp⟩, by simp [s.tilt_eq]⟩⟩
    rintro _ ⟨a, k, rfl⟩
    exact le_add_of_le_of_nonneg (s.le (formula_definable k)) pos.le
  refine (exists_nearShadow ι cS cT cW inf d dW m (lt_min pos zp)).imp fun c H _ _ _ _ _ _ _ _ j M P a b h => (H j M P a b h).imp fun Y ⟨s, x⟩ => ?_
  exact ⟨⟨s.keeps, s.rank.trans inf_le_left, s.tilt.trans inf_le_left, fun C h => by grw [s.le C h, min_le_left]⟩,
    ⟨fun z => absurd z zp.ne', fun _ => x.imp fun _ h => ⟨h.1, h.2.trans inf_le_right⟩⟩, by linarith [(abs_le.1 (s.tilt.trans inf_le_right)).1]⟩

end FormsAsCovers.Labels
