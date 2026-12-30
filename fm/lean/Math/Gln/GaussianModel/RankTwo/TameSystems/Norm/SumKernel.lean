import Gln.GaussianModel.RankTwo.TameSystems.Norm.Variances

namespace Maass.Norms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {L : Lin} {N A G N' A' G' : L.Sub Unit} {S : Set Site}

section
variable [Tensor L]

structure Trivial (N A G : L.Sub Unit) : Prop where
  le : G ≤ N
  rk_eq : rk G = exc N A
  exc_eq : exc G A = exc N A

theorem Trivial.inf_eq (t : Trivial N A G) : G ⊓ A = ⊥ := rk_eq_zero.1 (by linarith [GaussianFoundations.excess_eq_rank_sub_rank_inf₂ G A, t.rk_eq, t.exc_eq])

theorem Trivial.sup_eq (t : Trivial N A G) : G ⊔ N ⊓ A = N := le_antisymm (sup_le t.le inf_le_left) <| excess_eq_zero₂.1 <| by
  have := rk_sup_add_inf G (N ⊓ A)
  rw [inf_left_comm, t.inf_eq, inf_bot_eq, rk_bot] at this
  linarith [excess_of_ge₂ (sup_le t.le (inf_le_left (b := A))), GaussianFoundations.excess_eq_rank_sub_rank_inf₂ N A, t.rk_eq]

theorem Trivial.emb {k F : SubField L} (t : Trivial N A G) (h : Height k F) (n : F N) (a : F A) (g : F G) : Trivial (h.emb N) (h.emb A) (h.emb G) :=
  ⟨PHom.mono _ g n t.le, by rw [h.emb.rk_eq g, h.emb.exc_apply_apply n a, t.rk_eq], by rw [h.emb.exc_apply_apply g a, h.emb.exc_apply_apply n a, t.exc_eq]⟩

variable (t : Trivial N A G) (t' : Trivial N' A' G') (o : On S N ∧ On S A ∧ On S G) (o' : On Sᶜ N' ∧ On Sᶜ A' ∧ On Sᶜ G')
include t t' o o'

theorem Trivial.exc_inf_sup_inf_eq_mul : exc (G ⊓ N' ⊔ N ⊓ G') (A ⊔ A') = exc N A * exc N' A' :=
  le_antisymm ((excess_mono₃ (sup_le (inf_le_inf_right _ t.le) (inf_le_inf_left _ t'.le)) le_rfl).trans_eq (excess_inf_sup_of_on_compl₂ o.1 o.2.1 o'.1 o'.2.1)) (by
    rw [← t.exc_eq, ← t'.exc_eq, ← excess_inf_sup_of_on_compl₂ o.2.2 o.2.1 o'.2.2 o'.2.1]
    exact excess_mono₃ (le_sup_of_le_left (inf_le_inf_left _ t'.le)) le_rfl)

theorem Trivial.kernel_join : (G ⊓ N' ⊔ N ⊓ G') ⊓ (A ⊔ A') = N ⊓ A ⊓ G' ⊔ N' ⊓ A' ⊓ G := by
  have e : G ⊓ N' ⊔ N ⊓ G' = N ⊓ A ⊓ G' ⊔ N' ⊓ A' ⊓ G ⊔ G ⊓ G' := by
    conv_lhs => rw [← t.sup_eq, ← t'.sup_eq, (On.indep_compl o.2.2 o'.2.2).inf_sup (On.indep_compl o.2.2 (Class.inf _ o'.1 o'.2.1)),
      (On.indep_compl o.2.2 o'.2.2).sup_inf (On.indep_compl (Class.inf _ o.1 o.2.1) o'.2.2)]
    ac_rfl
  rw [e, sup_inf_assoc_of_le _ (sup_le_sup (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_right)), Degree.kernel_mul o.2.2 o.2.1 o'.2.2 o'.2.1, t.inf_eq, t'.inf_eq]
  simp

end

theorem Trivial.move_join [World L] {B B' : L.Sub Unit} (t : Trivial N A G) (t' : Trivial N' A' G') (o : On S N ∧ On S A ∧ On S G)
    (o' : On Sᶜ N' ∧ On Sᶜ A' ∧ On Sᶜ G') (g : Neutral G) (g' : Neutral G') (b : IsSubbundlePair B N) (b' : IsSubbundlePair B' N') (p : On S B) (p' : On Sᶜ B') :
    letI D := B ⊓ G' ⊔ B' ⊓ G; letI K := G ⊓ N' ⊔ N ⊓ G'
    IsSubbundlePair D K ∧ dist D (K ⊓ (A ⊔ A')) ≤ exc N' A' * dist B (N ⊓ A) + exc N A * dist B' (N' ⊓ A') ∧ ∀ u, h1 ⊥ D u ≤ exc N' A' * h1 ⊥ B u + exc N A * h1 ⊥ B' u := by
  have i := On.indep_compl p o'.2.2
  have j := (On.indep_compl o.2.2 p').symm
  have c := Bdl.inf b.1 g'.1
  have d := Bdl.inf b'.1 g.1
  refine ⟨⟨Bdl.sup c d, Bdl.sup (Bdl.inf g.1 b'.2) (Bdl.inf b.2 g'.1), by rw [sup_comm, inf_comm B']; gcongr; exacts [b'.3, b.3]⟩, ?_, fun u => ?_⟩
  · have x := dist_inf_pow i (On.indep_compl (Class.inf _ o.1 o.2.1) o'.2.2)
    have y := dist_inf_pow j (On.indep_compl o.2.2 (Class.inf _ o'.1 o'.2.1)).symm
    simp only [Cut.pow_unit, t.rk_eq, t'.rk_eq] at x y
    grw [t.kernel_join t' o o', dist_sup_sup]
    linarith
  · have x := (alike_inf_pow (isSubbundlePair_bot b.1) g').h1_eq u
    have y := (alike_inf_pow (isSubbundlePair_bot b'.1) g).h1_eq u
    simp only [Cut.pow_unit, t.rk_eq, t'.rk_eq, bot_inf_eq] at x y
    simpa [x, y] using h1_sup_sup (isSubbundlePair_bot c) (isSubbundlePair_bot d) u

end Maass.Norms

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Norms

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {N A G N' A' G' : ∀ n, (Ω n).Sub Unit} {b c : ℝ}

theorem LowerLe.join (x : 𝓕.LowerLe (fun n => sys (N n) (A n)) b) (y : 𝓕.LowerLe (fun n => sys (N' n) (A' n)) c)
    (t : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (G n) ∧ Trivial (N n) (A n) (G n)) (t' : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (G' n) ∧ Trivial (N' n) (A' n) (G' n))
    (o : ∀ᶠ n in 𝓕.𝒰, ∃ S, (On S (N n) ∧ On S (A n) ∧ On S (G n)) ∧ On Sᶜ (N' n) ∧ On Sᶜ (A' n) ∧ On Sᶜ (G' n)) :
    𝓕.LowerLe (fun n => sys (G n ⊓ N' n ⊔ N n ⊓ G' n) (A n ⊔ A' n)) √(b ^ 2 + c ^ 2) := by
  have z : 𝓕.Rational fun n => sys (G n ⊓ N' n ⊔ N n ⊓ G' n) (A n ⊔ A' n) := ((x.1.mul y.1).of_share one_pos (by
    filter_upwards [t, t', o, x.1.over, y.1.over] with n ⟨g, t⟩ ⟨g', t'⟩ ⟨S, o, o'⟩ x y
    exact ⟨⟨_, _, _, Class.sup _ (Class.inf _ g (Sys.over_sys.1 y).1) (Class.inf _ (Sys.over_sys.1 x).1 g'),
      sup_le (inf_le_inf_right _ t.le) (inf_le_inf_left _ t'.le), rfl, (sys_mul o.1 o.2.1 o'.1 o'.2.1).symm⟩, by simp [t.exc_inf_sup_inf_eq_mul t' o o']⟩)).1
  obtain ⟨p, h, l⟩ := x.split
  obtain ⟨q, k, l'⟩ := y.split
  refine ⟨z, by positivity, (z.squaresLe_iff false).2 ⟨_, fun i => ((h i).add (k i)).of_le le_rfl fun u u0 => ?_, by rw [Real.sq_sqrt (by positivity)]; linarith⟩⟩
  obtain ⟨B, b⟩ := x.1.exists_isBest i
  obtain ⟨B', b'⟩ := y.1.exists_isBest i
  refine IsMove.sideTail_le (B := fun n => B n ⊓ ((𝓕.term n).height i).emb (G' n) ⊔ B' n ⊓ ((𝓕.term n).height i).emb (G n))
    ⟨?_, squeeze_zero' (.of_forall fun _ => div_nonneg dist_nonneg (exc_nonneg ..)) ?_ (by simpa using b.near.add b'.near)⟩ z false u0
    ((b.tails false u0).add (b'.tails false u0)) ?_
  all_goals
    filter_upwards [t, t', o, x.1.over, y.1.over, b.subq, b'.subq, b.sites, b'.sites] with n ⟨g, t⟩ ⟨g', t'⟩ ⟨S, o, o'⟩ x y s s' p p'
    obtain ⟨c, a, r⟩ := Sys.over_sys.1 x
    obtain ⟨c', a', r'⟩ := Sys.over_sys.1 y
    have z := 𝓕.unit_pos n
    replace c := (𝓕.term n).le c; replace c' := (𝓕.term n).le c'
    have f := (𝓕.term n).le g; have f' := (𝓕.term n).le g'
    have m := (t.emb _ c a f).move_join (t'.emb _ c' a' f') ⟨Height.on _ c o.1, Height.on _ a o.2.1, Height.on _ f o.2.2⟩
      ⟨Height.on _ c' o'.1, Height.on _ a' o'.2.1, Height.on _ f' o'.2.2⟩ (Height.neutral _ g) (Height.neutral _ g') s s' (p _ o.1 o.2.1) (p' _ o'.1 o'.2.1)
    rw [PartialRankEmbedding.exc_apply_apply _ c a, PartialRankEmbedding.exc_apply_apply _ c' a', ← PHom.map_inf _ f c', ← PHom.map_inf _ c f', ← PHom.map_sup _ a a',
      ← PHom.map_sup _ (Class.inf _ f c') (Class.inf _ c f')] at m
  · exact m.1
  · grw [t.exc_inf_sup_inf_eq_mul t' o o', m.2.1]
    apply le_of_eq; field_simp
  · simp only [tailHt, cond]
    grw [t.exc_inf_sup_inf_eq_mul t' o o', m.2.2]
    apply le_of_eq; field_simp

end Maass.Varieties
