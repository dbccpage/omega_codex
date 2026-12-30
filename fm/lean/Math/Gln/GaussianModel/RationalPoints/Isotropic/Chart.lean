import Gln.GaussianModel.RationalPoints.Isotropic.NeutralLimitStage
import Gln.GaussianModel.RationalPoints.Scalars.Defs

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub
variable {L : Lin} {J ι κ : Type} [Finite ι] [Finite κ]

variable (ι) in
def along (f : L.Map Unit Unit) : L.Map ι ι := (Lin.Map.ofMat (.pull (·, ()))).comp ((f.right ι).comp (.ofMat (.pull Prod.fst)))

@[simp] theorem along_apply (f : L.Map Unit Unit) (x) : along ι f x = fun i => f (fun _ => x i) () := by simp [along]
@[simp] theorem along_unit (f : L.Map Unit Unit) : along Unit f = f := Lin.Map.ext (along_apply f)

theorem hasMap_along {P : Class L} {f} (h : P.HasMap f) : P.HasMap (along ι f) := .comp (.ofMat _) (h.right.comp (.ofMat _))

variable [World L]

theorem le_preimage_along {f : L.Map Unit Unit} {X : L.Sub ι} (i : Indep f.graph X) : X ≤ (along ι f).preimage X := fun _ m => by
  simpa using IsGraph.mem_of_indep (f := fun v => f (fun _ => v) ()) (fun _ => by simp [Lin.Map.mem_graph, funext_iff, Unique.forall_iff, eq_comm]) i m

theorem adds_stair {X' X : L.Sub ι} {B' B : L.Sub Unit} (h : IsSubbundlePair X' X) (k : IsSubbundlePair B' B) (i : Indep (X'.prod X) (B'.prod B)) :
    Adds X' X B' B (X' ⊔ B'.pow ι) (X' ⊔ B'.pow ι ⊔ X ⊓ B.pow ι) := by
  obtain ⟨_, _⟩ := i.of_prod.1.symm.of_prod; obtain ⟨_, _⟩ := i.of_prod.2.symm.of_prod
  have a := adds_pow h k i
  obtain ⟨x', x, l⟩ := id h; obtain ⟨b', b, -⟩ := id k
  have l' : B'.pow ι ≤ B.pow ι := (alike_pow ι k).target.3
  have s : Bdl (X' ⊔ B'.pow ι ⊔ X ⊓ B.pow ι) := by in_class
  refine a.alike (alike_of_sup_inf a.isSubbundlePair_tensor ⟨by in_class, s, le_sup_left⟩ (sup_comm ..) ?_ ?_)
  · rw [inf_comm, ← inf_assoc, sup_inf_assoc_of_le _ l, sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans l'), sup_comm, inf_comm X]
  have := ht_sup_add_inf s x
  rw [show X' ⊔ B'.pow ι ⊔ X ⊓ B.pow ι ⊔ X = X ⊔ B'.pow ι by order, show (X' ⊔ B'.pow ι ⊔ X ⊓ B.pow ι) ⊓ X = X' ⊔ X ⊓ B.pow ι by
    rw [sup_right_comm, sup_inf_assoc_of_le _ (sup_le l inf_le_left)]; order, ht_sup_pow x b'] at this
  have q := (adds_pow_quot h b).ht_eq
  simp only [rk_top, ht_top, Nat.card_unique, Nat.cast_one] at q
  rw [a.ht_eq, ht_sup_pow x' b']; linarith

structure Chart (L : Lin) [World L] (J : Type) where
  P : Type
  [fintype : Fintype P]
  piece : P → J
  f : P → L.Map Unit Unit
  (lo hi : P → L.Sub Unit)
  (aux sites : Set Site)
  subset : aux ⊆ sites
  subq (p) : IsSubbundlePair (lo p) (hi p)
  on_lo (p) : On aux (lo p)
  on_hi (p) : On aux (hi p)
  on_f (p) : (On sites).HasMap (f p)
  neutral (p) : Neutral.HasMap (f p)

attribute [instance] Chart.fintype

namespace Chart
variable (τ : Chart L J) {X Y : J → L.Sub ι}

def pull (X : J → L.Sub ι) : L.Sub ι := inter fun p => (along ι (τ.f p)).preimage (X (τ.piece p) ⊔ (τ.lo p).pow ι)

def ChartInClasses (C K : Class L) : Prop := ∀ p, C.HasMap (τ.f p) ∧ K (τ.lo p) ∧ K (τ.hi p)

theorem pull_mono (l : X ≤ Y) : τ.pull X ≤ τ.pull Y := Finset.inf_mono_fun fun _ _ => by gcongr; exact l _

theorem pull_mem {P : Class L} (h : τ.ChartInClasses P P) (x : ∀ j, P (X j)) : P (τ.pull X) :=
  P.inter fun p => (hasMap_along (h p).1).preimage (P.sup (x _) (P.pow (h p).2.1))

theorem in_on {S} (l : τ.sites ⊆ S) : τ.ChartInClasses (On S) (On S) := fun p =>
  ⟨On.mono (τ.on_f p) l, On.mono (τ.on_lo p) (τ.subset.trans l), On.mono (τ.on_hi p) (τ.subset.trans l)⟩

theorem pull_pow (X : J → L.Sub Unit) : τ.pull (fun j => (X j).pow ι) = (τ.pull X).pow ι := by
  ext; simpa [pull, ← Lin.Sub.pow_sup] using forall_comm

theorem pull_inf (x : ∀ j, On τ.auxᶜ (X j)) (y : ∀ j, On τ.auxᶜ (Y j)) : τ.pull (X ⊓ Y) = τ.pull X ⊓ τ.pull Y := by
  ext; simp [pull, inf_sup_pow (On.indep_compl (τ.on_lo _) (x _)).symm (On.indep_compl (τ.on_lo _) (y _)).symm, forall_and]

theorem pull_comap (x : ∀ j, On τ.auxᶜ (X j)) (f : Mat κ ι) : τ.pull (fun j => (X j).comap f) = (τ.pull X).comap f := by
  have (p) (v : κ → L.M) : f.app (along κ (τ.f p) v) = along ι (τ.f p) (f.app v) := by
    simp only [along_apply]
    exact funext (f.app_natural (.mk' (fun x => τ.f p (fun _ => x) ()) fun x y => congrFun (map_add (τ.f p) (fun _ => x) fun _ => y) ()) v)
  ext; simp only [pull, ← comap_sup_pow (On.indep_compl (τ.on_lo _) (x _)).symm, mem_inter, mem_comap, Lin.Map.mem_preimage, this]

variable [Fintype J]

structure Fits (K : Class L) (W : Pieces L J) (ε : ℝ) : Prop where
  on : W.StageInClass (On (τ.sites \ τ.aux))
  weight (g : J → ℝ) : ∑ p, (rk (τ.hi p) - rk (τ.lo p)) * g (τ.piece p) = ∑ j, W.weight j * g j
  slopes (p) : h0 (τ.lo p) (τ.hi p) (-W.shift (τ.piece p)) ≤ (rk (τ.hi p) - rk (τ.lo p)) * ε
  ker : rk (τ.pull W.lo) ≤ ε
  dom : ∃ D, (K ⊓ Bdl) D ∧ ht D ≤ ε ∧ exc ⊤ D ≤ ε ∧ D ≤ τ.pull W.hi ∧ ∀ p, D ≤ (τ.f p).preimage (W.lo (τ.piece p) ⊔ τ.hi p)

namespace Fits
variable {τ} {K : Class L} {W : Pieces L J} {ε : ℝ} (h : τ.Fits K W ε)
include h

theorem nonneg : 0 ≤ ε := (rk_nonneg _).trans h.ker
theorem off_bot (j) : On τ.auxᶜ (W.bot j : L.Sub ι) := (On _).pow (On.mono (h.on j).1 fun _ h => h.2)
theorem off_top (j) : On τ.auxᶜ (W.top j : L.Sub ι) := (On _).pow (On.mono (h.on j).2 fun _ h => h.2)

theorem mono {δ} (l : ε ≤ δ) : τ.Fits K W δ :=
  ⟨h.on, h.weight, fun p => (h.slopes p).trans (mul_le_mul_of_nonneg_left l (sub_nonneg.2 (rk_mono (τ.subq p).3))), h.ker.trans l,
    h.dom.imp fun _ ⟨a, b, c, d⟩ => ⟨a, b.trans l, c.trans l, d⟩⟩

theorem rk_bot : rk (τ.pull W.bot : L.Sub ι) ≤ Nat.card ι * ε := by unfold Pieces.bot; rw [pull_pow, rk_pow]; gcongr; exact h.ker

variable (ι) in
theorem exists_dom : ∃ D : L.Sub ι, (K ⊓ Bdl) D ∧ ht D ≤ Nat.card ι * ε ∧ exc ⊤ D ≤ Nat.card ι * ε ∧ D ≤ τ.pull W.top ∧
    ∀ {X Y}, (∀ j, On τ.auxᶜ (X j)) → (∀ j, On τ.auxᶜ (Y j)) → W.bot ≤ X → X ≤ Y → exc (D ⊓ τ.pull Y) (τ.pull X) ≤ W.exc Y X ∧
      ∀ {Z} w, Bdl Z → Z ≤ D → (∀ j, IsSubbundlePair (X j) (Y j)) → IsSubbundlePair (τ.pull X ⊓ Z) (τ.pull Y ⊓ Z) ∧
        h0 (τ.pull X ⊓ Z) (τ.pull Y ⊓ Z) w ≤ W.h0 X Y w + ε * W.exc Y X := by
  obtain ⟨D, b, t, r, l, k⟩ := h.dom
  refine ⟨D.pow ι, Class.pow _ b, by rw [ht_pow b.2]; gcongr, ?_, (τ.pull_pow W.hi).ge.trans' (by gcongr), fun {X Y} x y l₀ l => ?_⟩
  · grw [← r]; simp [excess_of_ge₂, mul_sub]
  let A p := X (τ.piece p) ⊔ (τ.lo p).pow ι; let B p := A p ⊔ Y (τ.piece p) ⊓ (τ.hi p).pow ι
  let pre (A : τ.P → L.Sub ι) (s : Finset τ.P) := s.inf fun p => (along ι (τ.f p)).preimage (A p)
  have eX : τ.pull X = pre A .univ := by ext; simp [pull, pre, A]
  have eY {Z} (z : Z ≤ D.pow ι) : τ.pull Y ⊓ Z = pre B .univ ⊓ Z := by
    have this p : B p = (Y (τ.piece p) ⊔ (τ.lo p).pow ι) ⊓ (X (τ.piece p) ⊔ (τ.hi p).pow ι) := by
      rw [sup_comm (Y _), sup_inf_assoc_of_le _ (le_sup_of_le_right (alike_pow ι (τ.subq p)).target.3), inf_comm (Y _), sup_inf_assoc_of_le _ (l _)]
      simp only [A, B]; ac_rfl
    ext v; simp only [pull, pre, this, mem_inf, mem_inter, mem_finsetInf, Finset.mem_univ, true_imp_iff, Lin.Map.mem_preimage]
    refine and_congr_left fun m => forall_congr' fun p => (and_iff_left (sup_le_sup_right (l₀ _) _ ?_)).symm
    simpa [Pieces.bot, ← Lin.Sub.pow_sup] using fun i => k p (mem_pow.1 (z m) i)
  have ol := τ.on_lo; have oh := τ.on_hi
  refine ⟨?_, fun {Z} w z lz s => ?_⟩
  · rw [inf_comm, eY le_rfl, eX, Pieces.exc, ← h.weight]
    grw [inf_le_left]
    induction Finset.univ (α := τ.P) using Finset.cons_induction with
    | empty => simp [pre]
    | cons p s n ih =>
      simp only [pre, Finset.inf_cons, Finset.sum_cons] at ih ⊢
      grw [excess_inf_inf, ih, Lin.Map.excess_preimage_le₄, mul_comm, ← exc_pow_sup_inf_pow (by indep) (by indep) (by indep) (by indep) (τ.subq p).3]
      simp only [B, A]; grw [excess_sup_le₂, excess_self₃, zero_add]
      exact add_le_add_left (excess_mono₃ le_sup_right (by order)) _
  have : IsSubbundlePair (pre A .univ) (pre B .univ) ∧ h0 (pre A .univ) (pre B .univ) w ≤ W.h0 X Y w + ε * W.exc Y X := by
    rw [Pieces.exc, Pieces.h0, ← h.weight, ← h.weight]
    induction Finset.univ (α := τ.P) using Finset.cons_induction with
    | empty => simpa [pre] using isSubbundlePair_top Bdl.top
    | cons p u n ih =>
      simp only [pre, Finset.inf_cons, Finset.sum_cons] at ih ⊢
      have a := adds_stair (s (τ.piece p)) (τ.subq p) (by indep)
      have m := Lin.Map.mor_zero_iff.2 (hasMap_along (ι := ι) (τ.neutral p))
      have q : IsSubbundlePair ((along ι (τ.f p)).preimage (A p)) ((along ι (τ.f p)).preimage (B p)) :=
        ⟨m.bundle_preimage₂ a.isSubbundlePair_tensor.1, m.bundle_preimage₂ a.isSubbundlePair_tensor.2, Lin.Map.preimage_mono _ a.isSubbundlePair_tensor.3⟩
      refine ⟨⟨Bdl.inf q.1 ih.1.1, Bdl.inf q.2 ih.1.2, inf_le_inf q.3 ih.1.3⟩, (h0_inf_inf q ih.1 w).trans ?_⟩
      have e : h0 _ _ w ≤ h0 _ _ w := m.hn.h0_le q a.isSubbundlePair_tensor (Lin.Map.image_le_iff.2 le_rfl) (inf_eq_right.2 q.3) w
      rw [excess_of_ge₂ (l _)]
      linarith [ih.2, a.symm.h0_le_add (W.shift (τ.piece p)) w, mul_le_mul_of_nonneg_right (h.slopes p) (sub_nonneg.2 (rk_mono (l (τ.piece p))))]
  rw [eY lz, eX]
  exact ⟨⟨Bdl.inf this.1.1 z, Bdl.inf this.1.2 z, inf_le_inf_right _ this.1.3⟩, (h0_inf_le this.1 z w).trans this.2⟩

theorem exc_top_pull_le : exc ⊤ (τ.pull W.top : L.Sub ι) ≤ Nat.card ι * ε := let ⟨_, _, _, r, l, _⟩ := h.exists_dom ι; (excess_mono₃ le_rfl l).trans r

theorem exc_pull_le₂ (x : ∀ j, On τ.auxᶜ (X j)) (y : ∀ j, On τ.auxᶜ (Y j)) (l : W.bot ≤ X) :
    exc (τ.pull Y) (τ.pull X) ≤ W.exc Y X + Nat.card ι * ε := by
  obtain ⟨D, -, -, r, -, k⟩ := h.exists_dom ι
  have := (excess_mono₃ (inf_le_inf_left D (τ.pull_mono le_sup_left)) le_rfl).trans (k (Y := Y ⊔ X) x (fun j => (On _).sup (y j) (x j)) l le_sup_right).1
  rw [show W.exc (Y ⊔ X) X = W.exc Y X by simp [Pieces.exc, exc]] at this
  grw [excess_triangle₄ _ (D ⊓ τ.pull Y), excess_inf_le₂, excess_self₃, this, excess_mono₃ le_top le_rfl]; linarith

variable (x : ∀ j, On τ.auxᶜ (X j)) (l : W.bot ≤ X) (l' : X ≤ W.top)
include x l l'

theorem abs_rk_le : |rk (τ.pull X) - W.exc X W.bot| ≤ Nat.card ι * (2 * ε + |W.size - 1|) := by
  have a := excess_triangle₄ ⊤ (τ.pull W.top) (τ.pull X)
  rw [excess_of_ge₂ (le_top (a := τ.pull X)), rk_top] at a
  have c : (0 : ℝ) ≤ Nat.card ι := by simp
  refine abs_le.2 ⟨?_, ?_⟩
  · nlinarith [h.exc_top_pull_le (ι := ι), h.exc_pull_le₂ x h.off_top l, W.excess_add₂ l l', W.excess_top_bot (ι := ι), le_abs_self (W.size - 1)]
  · nlinarith [rk_le_rk_add_excess (τ.pull X) (τ.pull W.bot), h.rk_bot (ι := ι), h.exc_pull_le₂ h.off_bot x le_rfl, abs_nonneg (W.size - 1)]

variable (b : ∀ j, Bdl (X j))
include b

theorem le_ht {Z : L.Sub ι} (z : Bdl Z) {w : ℝ} (p : 0 ≤ w) :
    w * (rk Z - 2 * exc Z (τ.pull X)) - W.h0 W.bot X w - W.h0 X W.top (-w) ≤ ht Z + Nat.card ι * ε * (1 + W.size + 2 * w) := by
  obtain ⟨D, ⟨-, d⟩, t, r, u, k⟩ := h.exists_dom ι
  obtain ⟨s₁, k₁⟩ := (k h.off_bot x le_rfl l).2 w (Bdl.inf z d) inf_le_right fun j => ⟨(W.isSubbundlePair_bot_top₂ j).1, b j, l j⟩
  obtain ⟨s₂, k₂⟩ := (k x h.off_top l l').2 (-w) (Bdl.inf z d) inf_le_right fun j => ⟨b j, (W.isSubbundlePair_bot_top₂ j).2, l' j⟩
  rw [inf_eq_right.2 (inf_le_right.trans u)] at s₂ k₂
  have a := excess_mono₃ (inf_le_left (a := Z) (b := D)) (le_refl (τ.pull X))
  have a' := (excess_mono₃ (le_top (a := Z)) le_rfl).trans r
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm _ (τ.pull X)] at a; rw [excess_eq_rank_sub_rank_inf₂] at a'
  have a'' := (rk_mono (inf_le_left (b := Z ⊓ D))).trans h.rk_bot
  linarith [le_h0 s₁ s₁.2 s₁.3 le_rfl w, le_h0 s₂ s₂.2 s₂.3 le_rfl (-w), congr(ε * $((W.excess_add₂ l l').trans W.excess_top_bot)), ht_inf_le z d,
    ht_nonneg s₁.1, mul_le_mul_of_nonneg_left a p, mul_le_mul_of_nonneg_left a' p, mul_le_mul_of_nonneg_left a'' p]

end Fits
end Chart
end GaussianFoundations.Points.Isotropic
