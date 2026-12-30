import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.ThickKernels
import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {I : Type}
  {T T' : Frame Ω G P} {ψ E : I → Profile G} {N A Q D N' A' Q' D' : Ω.Sub Unit} {Θ : Ω.Sub (Unit ⊕ Unit)} {ε Λ u : ℝ}

structure Fills (T : Frame Ω G P) (ψ E : I → Profile G) (ε Λ u : ℝ) (N A Q D : Ω.Sub Unit) : Prop where
  mem : T ∈ v.frames
  fits (i) : S.Fits T (ψ i)
  const_Q : v.const Q
  const_D : v.const D
  field : v.field A
  off : On T.sitesᶜ Q
  le : T.space ⊓ Q ≤ N
  relations : D ≤ A
  disjoint : T.space ⊓ Q ⊓ D = ⊥
  rank : rk (T.space ⊓ Q) = u
  upper : exc N D ≤ u + 3 * (ε * u)
  vanishes (i) : v.Vanishes (E i) (T.K v.pt (ψ i)) A
  detects (i) {Y B} : Y ≤ T.space ⊓ Q → v.Vanishes (E i) Y B → exc Y (T.K v.pt (ψ i)) ≤ 2 * Λ * exc B A + ε * u

namespace Fills
variable {v} (h : v.Fills T ψ E ε Λ u N A Q D) (h' : v.Fills T' ψ E ε Λ u N' A' Q' D')
include h

theorem excess_le_three_mul : exc N (T.space ⊓ Q ⊔ D) ≤ 3 * (ε * u) := by
  rw [sup_comm, exc_sup_eq_sub_of_le h.le, excess_eq_rank_sub_rank_inf₂ (_ ⊓ Q), h.disjoint, h.rank, rk_bot]
  linarith [h.upper]

theorem rk_K (i) : rk (T.K v.pt (ψ i) ⊓ Q) = (1 - (ψ i).area / T.width ^ 2) * u := by
  rw [← h.rank, (On.indep_compl T.on_space h.off).rk_inf, (On.indep_compl (T.on_K ..) h.off).rk_inf, S.rk_K (h.fits i), T.rk_space]
  field_simp [T.width_pos.ne']

include h'
variable (w : T'.width = T.width) (l : 0 ≤ Λ) (c : v.const Θ) (t : Θ.relImage ⊤ ≤ N') (a : Λ * exc (Θ.relImage A) A' ≤ ε * u)
  (b : u - ε * u ≤ rawHull v.const Λ (Θ.relImage N) A')
include w l c t a b

theorem exists_relation : ∃ Δ : Ω.Sub (Unit ⊕ Unit), v.const Δ ∧ rk (Δ.relImage ⊥) ≤ 5 * (ε * u) ∧
    dist (Δ.relImage (T.space ⊓ Q)) (T'.space ⊓ Q') ≤ 7 * (ε * u) ∧
      ∀ i, dist (Δ.relImage (T.K v.pt (ψ i) ⊓ Q)) (T'.K v.pt (ψ i) ⊓ Q') ≤ 13 * (ε * u) := by
  obtain ⟨Δ, k, e⟩ : ∃ Δ : Ω.Sub (Unit ⊕ Unit), v.const Δ ∧ ∀ X, Δ.relImage X = (Θ.relImage (X ⊔ D) ⊔ D') ⊓ (T'.space ⊓ Q') := by
    have p (D X : Ω.Sub Unit) : (D.comap (.snd - .fst)).relImage X = X ⊔ D := by
      ext y; rw [mem_relImage, Lin.Sub.mem_sup]
      exact exists_congr fun x => and_congr_right' (by simp [Lin.Sub.Rel, ← eq_sub_iff_add_eq'])
    have q (R : Ω.Sub (Unit ⊕ Unit)) (M X) : (R ⊓ comap .snd M).relImage X = R.relImage X ⊓ M := by ext; simp; grind
    exact ⟨(D'.comap (.snd - .fst)).relComp (Θ.relComp (D.comap (.snd - .fst))) ⊓ (T'.space ⊓ Q').comap .snd,
      Class.inf _ (Class.relComp _ (Class.comap _ h'.const_D) (Class.relComp _ c (Class.comap _ h.const_D)))
        (Class.comap _ (Class.inf _ (v.const_space h'.mem) h'.const_Q)), fun X => by rw [q, relImage_relComp, relImage_relComp, p, p]⟩
  have le (X) : Δ.relImage X ≤ T'.space ⊓ Q' := e X ▸ inf_le_right
  have tg (X) : Θ.relImage X ≤ N' := (relImage_mono le_rfl le_top).trans t
  have onto : exc (T'.space ⊓ Q') (Δ.relImage (T.space ⊓ Q)) ≤ 7 * (ε * u) := by
    have x := rawHull_le (N := Θ.relImage N) (A := A') l h'.const_D
    rw [excess_eq_zero₂.2 h'.relations] at x
    grw [e, excess_inf_self₂, h'.le, excess_triangle₄ _ (Θ.relImage N ⊔ D'), excess_sup_right_le, exc_relImage_le₂, h.excess_le_three_mul, sup_comm, exc_sup_eq_sub_of_le (tg N), excess_self₃]
    linarith [h'.upper]
  refine ⟨Δ, k, ?_, by rwa [dist_eq_excess_add_excess, excess_eq_zero₂.2 (le _), zero_add], fun i => ?_⟩
  · have x := b.trans (rawHull_le l (Class.sup _ h'.const_D (Class.relImage _ c h.const_D)))
    grw [tg N, exc_sup_eq_sub_of_le (tg D), excess_sup_le₂, excess_eq_zero₂.2 h'.relations, zero_add] at x
    have y : Λ * exc (Θ.relImage D) A' ≤ ε * u := by grw [h.relations, a]
    have z : rk (Δ.relImage ⊥) = exc (Δ.relImage ⊥) D' := by
      rw [excess_eq_rank_sub_rank_inf₂, le_bot_iff.1 ((inf_le_inf_right D' (le ⊥)).trans h'.disjoint.le), rk_bot, sub_zero]
    grw [z, e, inf_le_left, bot_sup_eq, excess_sup_le₂, excess_self₃]
    linarith [h'.upper]
  · have x := h'.detects i (le (T.K v.pt (ψ i) ⊓ Q)) (((h.vanishes i).mono le_rfl inf_le_left le_rfl h.field).const_image k)
    have y : Λ * exc (Δ.relImage A) A' ≤ ε * u := by
      grw [e, inf_le_left, sup_eq_left.2 h.relations, excess_sup_le₂, excess_eq_zero₂.2 h'.relations, add_zero, a]
    have z := rk_le_rk_add_excess (Δ.relImage (T.space ⊓ Q)) (Δ.relImage (T.K v.pt (ψ i) ⊓ Q))
    grw [exc_relImage_le₂, excess_self₃, excess_of_ge₂ (inf_le_inf_right Q (T.K_le ..)), h.rank, h.rk_K] at z
    rw [excess_of_ge₂ (le _), h'.rank] at onto
    rw [dist_eq_two_mul_excess, h'.rk_K, w, inf_comm _ Q', excess_inf_right_of_le₂ ((le _).trans inf_le_right)]
    linarith

theorem nearIso [Finite I] (e : 0 < ε) (p : 0 < u) :
    NearIso v.const (1300 * ε) T.space (fun i => T.K v.pt (ψ i)) T'.space fun i => T'.K v.pt (ψ i) := by
  obtain ⟨Δ, k, x, y, z⟩ := h.exists_relation h' w l c t a b
  let X (T : Frame Ω G P) : I ⊕ Bool → Ω.Sub Unit := Sum.elim (fun i => T.K v.pt (ψ i)) (cond · T.space ⊥)
  have good {T N A Q D} (h : v.Fills T ψ E ε Λ u N A Q D) (j) :
      X T j ≤ T.space ∧ Indep (X T j) Q ∧ old v.const (X T j) := by
    have x (ψ) := And.intro (T.K_le v.pt ψ) (And.intro (On.indep_compl (T.on_K v.pt ψ) h.off) (v.field_le_overfield_const (v.field_K h.mem ψ)))
    obtain i | _ | _ := j
    exacts [x _, ⟨bot_le, On.indep_compl (Class.bot _) h.off, Class.bot _⟩, by simpa only [T.K_zero] using! x 0]
  have := mul_pos e p
  refine ((NearIso.of_sends (δ := 13 * ε) (X := X T) (X' := X T') v.rich (.inr false) (.inr true) ⟨Δ, k, fun j => ?_⟩
    ⟨v.const_space h.mem, v.const_space h'.mem, h.const_Q, h'.const_Q⟩ (good h) (good h') ⟨rfl, rfl⟩ (Copying.rk_pos.1 (p.trans_eq h.rank.symm))
    (Copying.rk_pos.1 (p.trans_eq h'.rank.symm)) (by positivity) ?_).comp Sum.inl).mono (by linarith)
  · obtain i | _ | _ := j <;> simp only [X, Sum.elim_inr, Sum.elim_inl, cond, h.rank]
    · linarith [z i]
    · rw [bot_inf_eq, bot_inf_eq, dist_eq_excess_add_excess, excess_bot₂, excess_eq_zero₂.2 bot_le]; linarith
    · linarith
  · simp only [X, Sum.elim_inr, cond, h.rank, h'.rank, sub_self, abs_zero]; positivity

end Fills
end SteinbergRankThree.Surface.Var
