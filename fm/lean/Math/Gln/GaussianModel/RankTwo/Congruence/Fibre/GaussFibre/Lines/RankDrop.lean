import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Product
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HallLemma

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Lines
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset
variable {K : Lin} [Tensor K] {ρ ι : Type} [Finite ι] {S : Set Site}

theorem coker_le {N X : K.Sub ι} {E D : ρ → K.Sub ι} (s : Finset ρ) (n : N ≤ X) (l : ∀ r, E r ≤ D r) :
    ∑ r ∈ s, exc X (D r) - exc N (s.inf D) ≤ ∑ r ∈ s, exc X (E r) - exc N (s.inf E) := by
  have split (X : K.Sub ι) {E D} (l : E ≤ D) : exc (X ⊓ D) E = exc X E - exc X D := by simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 l]; ring
  have sum (Z) : exc Z (s.inf E) ≤ ∑ r ∈ s, exc Z (E r) := by
    induction s using Finset.cons_induction with
    | empty => simp [excess_eq_rank_sub_rank_inf₂]
    | cons r s m ih =>
      have := (excess_mono₃ (inf_le_left (b := E r)) le_rfl).trans ih
      rw [excess_eq_rank_sub_rank_inf₂, inf_assoc] at this; rw [inf_cons, sum_cons, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith
  have := (sum (N ⊓ s.inf D)).trans (sum_le_sum fun r m => excess_mono₃ (inf_le_inf n (inf_le m)) le_rfl)
  simp only [split _ (l _), split _ (inf_mono_fun fun r _ => l r), sum_sub_distrib] at this; linarith

theorem step {N : K.Sub ι} {W E D : ρ → K.Sub ι} {g Y Y' : K.Sub Unit} (s : Finset ρ) (n : On S N) (e : ∀ r, On S (E r)) (o : On Sᶜ g) (i : g ≤ Y)
    (j : Y' ≤ Y) (hw : ∀ r, W r ≤ D r) (he : ∀ r, E r ≤ D r) (hy : ∀ r, Y'.pow ι ≤ D r) :
    ∑ r ∈ s, exc (g.pow ι) (D r) - rk g * (∑ r ∈ s, exc ⊤ (E r) - exc N (s.inf E)) ≤ exc (N ⊓ Y.pow ι) (s.inf W) - exc (N ⊓ Y'.pow ι) (s.inf W) := by
  have h := coker_le s (inf_le_right (a := N) (b := g.pow ι)) he
  have one (r) : exc (g.pow ι) (E r) = exc ⊤ (E r) * rk g := by simpa using excess_inf_pow_left (Class.top _) (e r) o
  simp only [one, ← sum_mul] at h; rw [excess_inf_pow_left n (show On S (s.inf E) by sites) o] at h
  have w : s.inf W ≤ s.inf D := inf_mono_fun fun r _ => hw r
  have y : N ⊓ Y'.pow ι ≤ N ⊓ Y.pow ι ⊓ s.inf D := le_inf (by gcongr) (inf_le_of_right_le (Finset.le_inf fun r _ => hy r))
  have a : exc (N ⊓ g.pow ι) (s.inf D) ≤ exc (N ⊓ Y.pow ι) (s.inf D) := by gcongr
  have b := excess_mono₃ y (le_refl (s.inf W))
  rw [excess_eq_rank_sub_rank_inf₂ (_ ⊓ s.inf D), inf_assoc _ (s.inf D), inf_eq_right.2 w] at b
  linarith [excess_eq_rank_sub_rank_inf₂ (N ⊓ Y.pow ι) (s.inf D), excess_eq_rank_sub_rank_inf₂ (N ⊓ Y.pow ι) (s.inf W)]

structure Jets (K : Lin) [Tensor K] (Ω ρ ι : Type) [Finite ι] (S R : Set Site) (c : ℝ) where
  N : K.Sub ι
  ev : Ω → ρ → K.Map ι ι
  subset : R ⊆ S
  on_N : On S N
  on_ev (ω r) : (On S).HasMap (ev ω r)
  excessPreimageEval (ω r) {Y : K.Sub Unit} {W} : On Sᶜ Y → On Rᶜ W → exc (Y.pow ι) ((ev ω r).preimage W) = exc (Y.pow ι) W * c

variable {Ω : Type} [Fintype ρ] {R T : Set Site} {c : ℝ} (J : Jets K Ω ρ ι S R c) (w : Weight Ω)

def Jets.rank (W : Ω → ρ → K.Sub ι) (Y : K.Sub Unit) : ℝ := w fun ω => exc (J.N ⊓ Y.pow ι) (univ.inf fun r => (J.ev ω r).preimage (W ω r))

theorem Jets.step {W U D : Ω → ρ → K.Sub ι} {g Y Y' : K.Sub Unit} {x y : ℝ} (p : 0 ≤ c) (hw : W ≤ D) (hu : U ≤ D) (u : ∀ ω r, On (S ∪ T) (U ω r))
    (u' : ∀ ω r, On Rᶜ (U ω r)) (d : ∀ ω r, On Rᶜ (D ω r)) (o : On (S ∪ T)ᶜ g) (o' : On Sᶜ Y') (i : g ≤ Y) (j : Y' ≤ Y)
    (gain : ∀ r, x ≤ (w fun ω => exc ((g ⊔ Y').pow ι) (D ω r)) - w fun ω => exc (Y'.pow ι) (D ω r)) (block : ∀ r, (w fun ω => exc ⊤ (U ω r)) ≤ y) :
    Fintype.card ρ * x * c - rk g * (Fintype.card ρ * y * c - J.rank w U ⊤) ≤ J.rank w W Y - J.rank w W Y' := by
  have og : On Sᶜ g := by sites
  have oy : On Rᶜ Y' := On.mono o' (Set.compl_subset_compl.2 J.subset)
  have h := w.mono fun ω => Lines.step (S := S ∪ T) (W := fun r => (J.ev ω r).preimage (W ω r)) (E := fun r => (J.ev ω r).preimage (U ω r))
    (D := fun r => (J.ev ω r).preimage (D ω r ⊔ Y'.pow ι)) univ (On.mono J.on_N (by simp))
    (fun r => Class.HasMap.preimage (On.mono (J.on_ev ω r) (by simp)) (u ω r)) o i j (fun r => by gcongr; exact le_sup_of_le_left (hw ω r))
    (fun r => by gcongr; exact le_sup_of_le_left (hu ω r)) fun r => excess_eq_zero₂.1 (by rw [J.excessPreimageEval ω r o' (by sites), excess_eq_zero₂.2 le_sup_right, zero_mul])
  have e (ω r) : exc (g.pow ι) ((J.ev ω r).preimage (D ω r ⊔ Y'.pow ι)) = (exc ((g ⊔ Y').pow ι) (D ω r) - exc (Y'.pow ι) (D ω r)) * c := by
    rw [J.excessPreimageEval ω r og (by sites), pow_sup]; simp only [exc, sup_assoc, sup_comm (D ω r)]; ring
  have e' (ω r) : exc ⊤ ((J.ev ω r).preimage (U ω r)) = exc ⊤ (U ω r) * c := by simpa using J.excessPreimageEval ω r (Class.top _) (u' ω r)
  simp only [e, e', ← sum_mul, Weight.map_sub, Weight.const_mul, Weight.mul_const, Weight.map_sum] at h
  refine le_trans ?_ h; simp only [Jets.rank, pow_top, inf_top_eq, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  have := rk_nonneg g; gcongr with r _ r; exacts [gain r, block r]

theorem exists_section [Complete K] [IsRich K] {A B : Ω → K.Sub Unit} [w.IsMeanExchangeable A] {Y Y'} {σ v ε : ℝ} (s : S.Countable) (t : T.Countable) (d : Disjoint S T)
    (a : ∀ z, On S (A z)) (b : ∀ z, On T (B z)) (y : On Tᶜ Y) (i : Y' ≤ Y) (ra : ∀ᶠ z in w.ae, rk (A z) = 1 - σ) (rb : ∀ z, rk (B z) = 1 - v) (p : 0 ≤ σ)
    (q : 0 ≤ v) (e : 0 < ε) : ∃ g ≤ Y, rk g ≤ σ ∧ On Tᶜ g ∧
      (w fun z => exc Y (Y' ⊔ (A z ⊔ B z))) - ε * v ≤ w.share (fun z => A z ⊔ B z) (g ⊔ Y') - w.share (fun z => A z ⊔ B z) Y' := by
  obtain ⟨U, u, c, o⟩ := id y
  obtain ⟨l, h⟩ := exists_isGeneral (s.union c) t (d.union_left (Set.subset_compl_iff_disjoint_right.1 u)) (N := Y) ⟨U, by simp, c, o⟩
    (le_min p (rk_nonneg Y)) (min_le_right ..)
  have := h.neBot
  obtain ⟨g, m, k⟩ := (h.mem.and (h.generates w A (fun z => On.inl (a z)) e)).exists
  refine ⟨g, m.1, by simp [m.2.1], m.2.2, ?_⟩
  have near : w.share A Y - w.share A g ≤ ε := by
    rw [Weight.share, Weight.share, ← Weight.map_sub]
    refine (w.mono_ae (ra.mono fun z r => le_trans (sub_le_sub_right ?_ _) (le_abs_self _))).trans k.le
    exact le_min (le_min ((excess_mono₃ le_top le_rfl).trans (by simp [excess_eq_rank_sub_rank_inf₂, r])) (by simp [excess_eq_rank_sub_rank_inf₂, rk_nonneg])) le_rfl
  have times {Z} (o : On Tᶜ Z) : w.share (fun z => A z ⊔ B z) Z = w.share A Z * v := by
    rw [Weight.share, Weight.share, ← Weight.mul_const]; refine w.congr fun z => ?_
    simpa [excess_eq_rank_sub_rank_inf₂ ⊤, rb] using excess_inf_sup_pow (M' := B z) o (On.compl (a z) d.symm) (Class.top _) (by simpa using b z)
  have gain : (w fun z => exc Y (Y' ⊔ (A z ⊔ B z))) = w.share (fun z => A z ⊔ B z) Y - w.share (fun z => A z ⊔ B z) Y' := by
    rw [Weight.share, Weight.share, ← Weight.map_sub]; refine w.congr fun z => ?_
    simp only [exc, ← sup_assoc, sup_eq_left.2 i]; ring
  have := w.share_mono (A := fun z => A z ⊔ B z) (fun _ => le_rfl) (le_sup_left (a := g) (b := Y'))
  rw [times m.2.2] at this; rw [gain, times y]; nlinarith

end RankTwoForms.Congruence.Fibre.Lines
