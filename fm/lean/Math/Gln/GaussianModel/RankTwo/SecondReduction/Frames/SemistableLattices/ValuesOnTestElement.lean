import Gln.GaussianModel.RankTwo.SecondReduction.Frames.SemistableLattices.SemistableSubbundle
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Uniform
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.SemistableLattices.Basic

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {ι ν : Type} [Finite ι] [Finite ν] {S T : Set Site} {X Y : K.Mod ι}

variable (π : K.Map ν Unit)

def read (Y : K.Mod ι) : K.Mod ι := (along π ι).act (Y.left ν)

@[gcongr] theorem read_mono (l : X ≤ Y) : read π X ≤ read π Y := by unfold read; gcongr

private theorem sup_left (X Y : K.Mod ι) : (X ⊔ Y).left ν = X.left ν ⊔ Y.left ν := by simpa using sup_product (Y := X) (Y' := Y) (Z := (ball 0 : K.Mod ν))

theorem read_sup (X Y : K.Mod ι) : read π (X ⊔ Y) = read π X ⊔ read π Y := by simp [read, sup_left, act_sup]

theorem len_read_le (X Y : K.Mod ι) (w : X ≲ Y := by within) : len (read π X) (read π Y) ≤ Nat.card ν * len X Y :=
  (len_act_le _ _ _ w.left).trans (len_left X Y).le

variable {π}

theorem lies_read (o : On S π.graph) (y : Lies S Y) : Lies S (read π Y) := Lies.act (Class.left _ y) (hasMap_along o)

theorem read_eq (h : π.act (ball 0) = ball 0) (a : Apart Y (sub π.graph) := by sites) : read π Y = Y := by
  simpa [h, read] using act_along π Y (ball 0)

variable {L : Lin} [World L] {E N Z : L.Sub ι} {k m r δ ε : ℝ}

variable (π) in
structure EvaluatesOnProbe (e : SitedFieldEmbedding L K) (T : Set Site) : Prop where
  countable : T.Countable
  off : On Tᶜ π.graph
  onto : π.act (ball 0) = ball 0
  red_sup : Hall.Neutral ⊤ e

namespace EvaluatesOnProbe
variable {e : SitedFieldEmbedding L K} (h : EvaluatesOnProbe π e T)
include h

theorem le_ball (X : L.Sub ι) : read π (lat (e X)) ≤ ball 0 := (read_mono π (lat_le_ball _)).trans (read_eq h.onto).le

theorem sup (X Y : L.Sub ι) : read π (lat (e (X ⊔ Y))) = read π (lat (e X)) ⊔ read π (lat (e Y)) := by
  rw [Hom.map_sup, lat_sup (h.red_sup trivial trivial), read_sup]

theorem inf_le (X : L.Sub ι) {G : L.Sub Unit} (i : Indep (e G) π.graph) : read π (lat (e (X ⊓ G.pow ι))) ≤ read π (lat (e X)) ⊓ lat ((e G).pow ι) :=
  le_inf (read_mono π (by simp)) ((read_mono π (by simp [-lat_pow])).trans (read_eq (Y := lat ((e G).pow ι)) h.onto).le)

theorem len_eq {C : K.Sub Unit} (c : π.ker = C.pow ν) (X : L.Sub ι) (l : ball k ≤ Y) (a : Apart Y (sub π.graph) := by sites) :
    len (read π (lat (e X))) Y = Nat.card ν * len (lat (e X)) (Y ⊔ sub (C.pow ι)) := by
  have : (along π ι).ker = (C.pow ι).left ν := by
    ext x
    rw [mem_left]
    simpa [along, funext_iff, Unique.forall_iff, forall_comm (α := ν)] using forall_congr' fun i : ι => SetLike.ext_iff.1 c fun j => x (i, j)
  conv_lhs => rw [← read_eq h.onto a]
  rw [read, read, len_act_act _ _ _, this, Lax.map_left, ← sup_left, len_left _ _]

theorem len_le (U Z : L.Sub ι) {G : L.Sub Unit} (i : Indep (e G) π.graph) (p : 0 ≤ k) :
    len (read π (lat (e U))) (read π (lat (e U)) ⊓ lat ((e G).pow ι) ⊔ read π (lat (e Z)) ⊔ ball k) ≤ Nat.card ν * k * exc U (U ⊓ G.pow ι ⊔ Z) := by
  have := h.le_ball U
  have a := len_read_le π (lat (e U)) (lat (e (U ⊓ G.pow ι ⊔ Z)) ⊔ ball k)
  have b := len_le_mul_gens (Y := lat (e U)) (Z := lat (e (U ⊓ G.pow ι ⊔ Z)) ⊔ ball k) p (le_sup_of_le_right (by simp [twist_lat]))
  have c : gens (lat (e U)) (lat (e (U ⊓ G.pow ι ⊔ Z)) ⊔ ball k) ≤ exc U (U ⊓ G.pow ι ⊔ Z) := (gens_anti _ le_sup_left).trans <| by
    rw [gens_lat, lat_inf_sub, fib_lat, red.rk_eq, ← Hom.map_inf, e.rk_eq, e.rk_eq, inf_comm, ← excess_eq_rank_sub_rank_inf₂]
  rw [read_sup, h.sup, read_eq (Y := ball k) h.onto] at a
  refine le_trans (len_mono_right _ ?_) (a.trans ?_)
  · gcongr; exact h.inf_le U i
  · linear_combination (Nat.card ν : ℝ) * (b + k * c)

variable [HasCopies L]

theorem exists_general (Z : L.Sub ι) (c : S.Countable) (lo : 0 ≤ r) (hi : r ≤ 1) (p : 0 ≤ k) (pos : 0 < ε) :
    ∃ (H : L.Sub Unit) (Q : Set Site), Q.Countable ∧ Disjoint S Q ∧ Neutral H ∧ On (T ∪ Q) H ∧ On Qᶜ π.graph ∧ rk H = r ∧
      hallLen T (ball 0) r (ball 0) (read π (lat (e Z)) ⊔ ball k) ≤ len (lat ((e H).pow ι)) (read π (lat (e Z)) ⊔ ball k) + ε * k := by
  obtain ⟨R, cR, o⟩ := Site.exists_large (eventually_on π.graph)
  obtain ⟨H, Q, q, d, n, s, -, rk, hall⟩ := exists_hall_uniform (K := K) (N := ⊤) (GaussianFoundations.Integers.rich (L := L) le_rfl)
    (fun _ _ _ _ => exchangeable_of_constants_le le_rfl _) (Class.top _) (Class.top _) h.countable (c.union cR) lo (by simpa) pos
    fun _ : Unit => ((Z.left ν).comap (Mat.fst.comp .fst) ⊓ ker (Mat.snd.comp .fst - .snd) : L.Sub ((ι × ν ⊕ ι) ⊕ ι))
  have a : (On (T ∪ Q)ᶜ).HasMap (along π ι) := hasMap_along (show On _ π.graph by sites [h.off])
  refine ⟨H, Q, q, by sites, n, s, by sites, rk, ?_⟩
  simpa using hall e () (ball 0) ((ball 0).comap .fst ⊓ (Lin.Map.ofMat .snd - (along π ι).comp (.ofMat .fst)).submodulePreimage (ball k)) (read π (lat (e Z)) ⊔ ball k) k
    (fun _ _ _ _ _ _ => h.red_sup trivial trivial) (lies_ball ..)
    (Class.inf _ (Class.comap _ (lies_ball ..)) (Lies.lies_submodulePreimage (lies_ball ..) (.sub (.ofMat _) (a.comp (.ofMat _))))) (by
      ext y
      have b (x) : x ∈ (ball 0 : K.Mod (ι × ν)) ↔ ∀ j, (fun i => x (i, j)) ∈ (ball 0 : K.Mod ι) := by rw [← ball_left, mem_left]
      simp [b, read, lat, mem_sup, mem_act, mem_preact, Lin.Sub.Rel, (Equiv.sumArrowEquivProdArrow (ι × ν) ι _).symm.surjective.exists, sub_eq_zero, ← eq_sub_iff_add_eq', forall_and]
      exact exists_congr fun _ => by tauto) p (by simp)

theorem exists_onto {J : K.Mod ι} (oE : On Tᶜ E) (oN : On Tᶜ N) (lo : N ≤ Z) (hi : Z ≤ E) (j : ball k ≤ J)
    (jets : exc E N = m * Nat.card ι) (far : ∀ X ≤ E, k * exc X N ≤ m * (len (read π (lat (e X))) (ball k) + ε * k))
    (into : len (read π (lat (e Z))) J ≤ ε * k) (full : k * exc E Z ≤ m * (len (ball 0) J + ε * k))
    (hall : len (ball 0) J ≤ hallLen T (ball 0) r (ball 0) J + δ * k) (r0 : 0 ≤ r) (r1 : r ≤ 1) (k0 : 0 < k) (m0 : 0 ≤ m) (e0 : 0 < ε) :
    ∃ (H : L.Sub Unit) (Q : Set Site), Q.Countable ∧ Neutral H ∧ On (T ∪ Q) H ∧ On Qᶜ E ∧ On Qᶜ Z ∧ rk H = r ∧
      exc E (E ⊓ H.pow ι ⊔ Z) ≤ m * (δ + 4 * ε) := by
  obtain ⟨S, s, sE, sN, sZ⟩ := Site.exists_large ((eventually_on E).and ((eventually_on N).and (eventually_on Z)))
  obtain ⟨H, Q, q, d, nH, oH, oπ, rfl, gen⟩ := h.exists_general Z s r0 r1 k0.le e0
  refine ⟨H, Q, q, nH, oH, by sites, by sites, rfl, ?_⟩
  have bZ := h.le_ball Z
  have a := IsPencil.hallLen_le_add_kernel (T := T) (S := ball 0) (X := ball 0) (J := J) (J' := read π (lat (e Z)) ⊔ ball k)
    ⟨h.countable, by simp only [ball_smul]; within, by simp, by simp⟩ (rk H) (by simp only [ball_smul]; within)
  rw [ball_smul, twist_zero, inf_of_le_right (sup_le bZ (ball_le_ball k0.le)), len_sup_of_le j] at a
  have b := far (Z ⊓ H.pow ι) (inf_le_left.trans hi)
  have c := len_eq_of_le_right (lat ((e H).pow ι)) (le_sup_right : ball k ≤ read π (lat (e Z)) ⊔ ball k)
  have i := len_mono_left ((h.inf_le Z (G := H) (by sites [h.off, show On (T ∪ Q) (e H) by simpa])).trans ((inf_comm ..).trans_le (inf_le_inf_left _ (le_sup_left (b := ball k))))) (ball k)
  rw [len_lat_ball _ k0.le, rk_pow, e.rk_eq] at c
  rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, inf_of_le_right lo, rk_inf_pow (X := N) (by sites)] at b
  have t := rk_sup_add_inf (E ⊓ H.pow ι) Z
  rw [inf_right_comm, inf_of_le_right hi, rk_inf_pow (X := E) (by sites)] at t
  rw [excess_of_ge₂ (lo.trans hi)] at jets
  rw [excess_of_ge₂ hi] at full
  rw [excess_of_ge₂ (sup_le inf_le_left hi)]
  refine le_of_mul_le_mul_left ?_ k0
  linear_combination full + b - k * t - k * rk H * jets + m * (hall + a + into + gen + i - c)

end EvaluatesOnProbe
end RankTwoForms.Integers.Frames
