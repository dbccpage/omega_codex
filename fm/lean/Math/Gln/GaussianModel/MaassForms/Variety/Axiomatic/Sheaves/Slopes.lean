import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Counting.ExtremeSlopes
import Gln.GaussianModel.MaassForms.Variety.Hull.Product

namespace Maass.Varieties.Printed.Sheaves
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Counting

variable {L : Lin} [World L] {B B' C C' Y Z : L.Sub Unit} {t : ℝ} {S : Set Site}

structure Gentle (t : ℝ) (B : L.Sub Unit) : Prop where
  bdl : Bdl B
  ge : SlopesGe 0 ⊥ B (-t)
  le : SlopesLe 0 B ⊤ t

theorem gentle_move (l : 0 ≤ t) (Y : L.Sub Unit) : Gentle t (move t Y) := ⟨bdl_move_slope .., slopesGe_move l _, slopesLe_move l _ _⟩

theorem dist_tensor (b : On S B) (y : On S Y) (c : On Sᶜ C) (z : On Sᶜ Z) : dist (B ⊓ C) (Y ⊓ Z) ≤ dist B Y * rk C + dist C Z * rk Y := by
  have key {S} {B Y C : L.Sub Unit} (b : On S B) (y : On S Y) (c : On Sᶜ C) : dist (C ⊓ B) (C ⊓ Y) = dist B Y * rk C := by
    simpa using dist_kernel_inf_sup (Class.top _) b y c (Class.bot _)
  rw [← key b y c, ← key c z (by rwa [compl_compl]), inf_comm C, inf_comm C]
  exact dist_triangle ..

namespace Gentle
variable (b : Gentle t B)
include b

theorem double (l : 0 ≤ t) : Gentle (2 * t) B := ⟨b.bdl, b.ge.mono (by linarith), b.le.mono (by linarith)⟩

theorem ht_le (c : Bdl C) : ht B ≤ ht C + t * dist B C := by
  have p := slopesLe_zero.1 b.le _ (Bdl.sup b.bdl c) le_sup_left le_top
  have q := slopesGe_zero.1 b.ge _ (Bdl.inf b.bdl c) bot_le inf_le_left
  rw [show dist B C = rk (B ⊔ C) - rk (B ⊓ C) by linarith [dist_eq_two_mul_excess B C, excess_eq_rank_sub_rank_inf₂ B C, rk_sup_add_inf B C]]
  linarith [ht_sup_add_inf b.bdl c]

theorem abs_ht_sub (c : Gentle t C) : |ht B - ht C| ≤ t * dist B C :=
  abs_sub_le_iff.2 ⟨by linarith [b.ht_le c.bdl], by linarith [dist_comm B C ▸ c.ht_le b.bdl]⟩

theorem h0_inf (c : Gentle t C) : h0 (B ⊓ C) ⊤ (-t) ≤ 0 := by
  have p : IsSubbundlePair B ⊤ := ⟨b.bdl, Class.top _, le_top⟩
  have q : IsSubbundlePair C ⊤ := ⟨c.bdl, Class.top _, le_top⟩
  simpa using (h0_inf_inf p q _).trans (add_nonpos ((slopesLe_iff p).1 b.le) ((slopesLe_iff q).1 c.le))

theorem tensor (c : Gentle t C) (l : 0 ≤ t) (i : Indep B C) : Gentle (2 * t) (B ⊓ C) :=
  ⟨Bdl.inf b.bdl c.bdl, ((adds_sub_sub b.bdl c.bdl).ge b.ge c.ge).mono (by linarith),
    (slopesLe_iff ⟨Bdl.inf b.bdl c.bdl, Class.top _, le_top⟩).2 ((b.double l).h0_inf (c.double l))⟩

theorem sum (b' : Gentle t B') (c : Gentle t C) (c' : Gentle t C') (l : 0 ≤ t) (p : B' ≤ B) (q : C' ≤ C) (o₁ : On S B) (o₂ : On S B') (o₃ : On Sᶜ C)
    (o₄ : On Sᶜ C') : Gentle (2 * t) (B' ⊓ C ⊔ B ⊓ C') ∧ ht (B' ⊓ C ⊔ B ⊓ C') = ht (B' ⊓ C) + ht (B ⊓ C') - ht (B' ⊓ C') := by
  have a := adds_inf ⟨b'.bdl, b.bdl, p⟩ ⟨c'.bdl, c.bdl, q⟩ (On.indep_compl (Class.prod _ o₂ o₁) (Class.prod _ o₄ o₃))
  have x := b'.tensor c l (On.indep_compl o₂ o₃)
  have y := b.tensor c' l (On.indep_compl o₁ o₄)
  have top {X : L.Sub Unit} (x : Bdl X) : IsSubbundlePair X ⊤ := ⟨x, Class.top _, le_top⟩
  have bot {X : L.Sub Unit} (x : Bdl X) : IsSubbundlePair ⊥ X := ⟨Class.bot _, x, bot_le⟩
  have sub {X : L.Sub Unit} (x : Gentle t X) (Y) : SlopesLe 0 X Y t := slopesLe_zero.2 fun Z z l _ => slopesLe_zero.1 x.le Z z l le_top
  refine ⟨⟨a.isSubbundlePair_tensor.1, (slopesGe_iff (bot a.isSubbundlePair_tensor.1)).2 ?_, (slopesLe_iff (top a.isSubbundlePair_tensor.1)).2 ?_⟩, ?_⟩
  · simpa using (h1_sup_sup (bot x.bdl) (bot y.bdl) _).trans (add_nonpos ((slopesGe_iff (bot x.bdl)).1 x.ge) ((slopesGe_iff (bot y.bdl)).1 y.ge))
  · exact (h0_subadd a.isSubbundlePair_tensor (top a.isSubbundlePair_tensor.2) _).trans
      (add_nonpos ((slopesLe_iff a.isSubbundlePair_tensor).1 (two_mul t ▸ a.le (sub b' B) (sub c' C))) ((b.double l).h0_inf (c.double l)))
  · linarith [a.ht_eq, (On.indep_compl o₁ o₃).ht_inf b.bdl c.bdl, (On.indep_compl o₂ o₃).ht_inf b'.bdl c.bdl,
      (On.indep_compl o₁ o₄).ht_inf b.bdl c'.bdl, (On.indep_compl o₂ o₄).ht_inf b'.bdl c'.bdl]

end Gentle
end Maass.Varieties.Printed.Sheaves
