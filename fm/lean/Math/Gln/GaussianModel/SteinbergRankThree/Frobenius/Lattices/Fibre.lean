import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.Reduction
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.ConstantRelations
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {ι κ : Type} [Finite ι] [Finite κ] {e : ℝ}

theorem gens_eq_excess_red_fib {M : K.Mod ι} {E : K.Sub κ} (b : Basis M E) (Y : K.Mod ι) : gens M Y = exc (red E) (fib (b.down Y)) := by
  rw [excess_of_ge₂ (fib_le_red (b.down_le Y))]; simp [rkLead, b.rk_eq]

theorem excess_fib_relPreimage_red_le {R : K.Mod (ι ⊕ κ)} {A A'} (l : R ≤ ball 0)
    (h : ∀ᶠ t in 𝓝[>] 0, lack (R.relPreimage (sub A' ⊔ ball t)) (sub A ⊔ ball t) ≤ e) : exc ((fib R).relPreimage (red A')) (red A) ≤ e := by
  rw [excess_relPreimage_eq_sub]
  refine le_trans (le_of_eq (by simp only [fib_sub]; simp)) <|
    le_of_tendsto ((tendsto_len_sup_div l (sub (A.prod A'))).sub (tendsto_len_sup_div l (sub (.prod ⊤ A')))) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t h (p : 0 < t)
  have s (A : K.Sub ι) : sub (A.prod A') ⊔ ball t = (sub A' ⊔ ball t).comap .snd ⊓ (sub A ⊔ ball t).comap .fst := by
    rw [inf_comm, ← Lin.Sub.prod, Lin.Sub.prod_sup]; simp
  have b : twist t (R.relPreimage (sub A' ⊔ ball t)) ≤ sub A ⊔ ball t :=
    le_sup_of_le_right (twist_le_iff.2 (by simpa using! map_le_ball .fst (inf_le_right.trans l)))
  have w := len_le_mul_gens p.le b
  rw [relPreimage, len_map _ _ _ ⟨t, b⟩, ← relPreimage, inf_comm] at w
  rw [s, s, ← sub_div, div_le_iff₀' p, len_inf_eq R _ ((sub A ⊔ ball t).comap .fst) (by rw [← s]; within)]
  grw [w, gens_le_lack le_rfl, h]; simp

theorem exists_fibre {σ : SitedFieldEmbedding K K'} {s : ℝ} (h : IsScalingEmbedding σ s) {M M' : K.Mod ι} {E E' : K.Sub κ} (b : Basis M E) (c : Basis M' E') {R : K.Mod (ι ⊕ ι)} {A A'}
    (near : ∀ᶠ t in 𝓝[>] 0, lack ((h.mod R).relPreimage (twist t (h.mod M') ⊔ sub A')) (twist t (h.mod M) ⊔ sub A) ≤ e) :
    ∃ Q, h.res.range Q ∧ Q ≤ (red (σ E)).prod (red (σ E')) ∧ exc (red (σ E)) (Q.map .fst) ≤ gens M (R.relPreimage M') ∧
      exc (Q.relPreimage (red ((σ c.rel).relPreimage A'))) (red ((σ b.rel).relPreimage A)) ≤ e := by
  obtain ⟨Q, q⟩ : ∃ Q, Q = (sub c.rel).relSymm.relComp (R.relComp (sub b.rel)) := ⟨_, rfl⟩
  refine ⟨h.res (fib (Q ⊓ ball 0)), SitedFieldEmbedding.range_self _ _, ?_, ?_, ?_⟩
  · have : Q ⊓ ball 0 ≤ sub (E.prod E') := inf_le_left.trans <| rel_le_iff.2 fun u v r => by
      simp only [q, rel_relComp, rel_relSymm] at r
      obtain ⟨_, ⟨_, r, -⟩, r'⟩ := r
      simpa using And.intro (b.sub_iso.mem_source.2 ⟨_, r⟩) (c.sub_iso.mem_source.2 ⟨_, r'⟩)
    grw [fib_le_red this, h.res_red]; simp
  · rw [← h.res_red, ← Hom.map_map, Emb.excess_hom_eq, gens_eq_excess_red_fib b, ← fib_map _ inf_le_right, ← fib_inf_ball (b.down _)]
    gcongr exc _ (fib ?_)
    rintro u ⟨m, n⟩
    obtain ⟨y, m, r⟩ := mem_relPreimage.1 m
    obtain ⟨z, m, r'⟩ := mem_relPreimage.1 m
    obtain ⟨v, m, r''⟩ := mem_relImage.1 (c.image.ge m)
    exact mem_map_fst.2 ⟨v, rel_inf.2 ⟨q ▸ rel_relComp.2 ⟨z, rel_relComp.2 ⟨y, r, r'⟩, rel_relSymm.2 r''⟩, by rw [← ball_prod]; exact rel_prod.2 ⟨n, m⟩⟩⟩
  · rw [← h.fib_mod]
    refine excess_fib_relPreimage_red_le (by simp) (near.mono fun t n => le_trans (lack_mono ?_ ?_) ((lack_relPreimage_le (sub (σ b.rel)) _ _).trans n))
    · grw [inf_le_left, q]
      simp only [Hom.map_relComp, Hom.map_relSymm, relPreimage_relComp, relPreimage_relSymm, h.mod_sub]
      gcongr Lin.Sub.relPreimage _ (.relPreimage _ ?_)
      rw [Hom.map_relPreimage]
      show (h.basis c).up ((h.basis c).down _ ⊔ _) ≤ _
      rw [ValuedField.Basis.up_sup _ (ValuedField.Basis.down_le _ _), ValuedField.Basis.up_down, ValuedField.Basis.up_ball]
      have : sub (core (h.mod M')) ≤ twist t (h.mod M') := sub_le_twist.2 (sub_core_le _)
      order
    · show (h.basis b).down _ ≤ _
      rw [sup_comm, ValuedField.Basis.down_sup_twist, ValuedField.Basis.down_sub, twist_lat]
      exact sup_le_sup_left inf_le_right _

end SteinbergRankThree.Frobenius
