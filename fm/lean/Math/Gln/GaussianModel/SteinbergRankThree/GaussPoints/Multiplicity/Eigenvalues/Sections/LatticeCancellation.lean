import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Monoid
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.LatticeBasis
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.RankContraction
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.LatticeRigidity
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

noncomputable section
namespace SteinbergRankThree.Gauss.Sections
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {E : Lin} [Tensor E] [ValuedField E] {S T : Set Site} {M Y Z : E.Mod Unit} {N R : E.Sub Unit} {t : ℝ}

theorem len_sub_sup_twist (R : E.Sub Unit) (w : M ≲ ball 0) (p : 0 ≤ t) : len M (sub R ⊔ twist t M) = t * exc (span M) R := by
  rw [← len_sup_sup_twist _ _ p, ← freeRk_sup_sub M R, ← len_twist_eq_freeRk _ p]
  congr 1; simp

theorem gens_sub (R : E.Sub Unit) (w : M ≲ ball 0) : gens M (sub R) = exc (span M) R :=
  tendsto_nhds_unique (tendsto_gens ..) <| tendsto_const_nhds.congr' <| eventually_mem_nhdsWithin.mono fun t (p : 0 < t) => by
    simp [len_sub_sup_twist R w p.le, p.ne']

theorem len_sup_sub_le (X X' : E.Sub Unit) (w : Y ≲ ball 0) (p : 0 ≤ t) (lo : twist t Y ≤ Z) (hi : Z ≤ Y) :
    len Y (Z ⊔ sub X) ≤ len Y (Z ⊔ sub X') + t * exc (span Y ⊓ X') X := by
  have v : Y ≲ Z := ⟨t, lo⟩
  rw [len_eq_of_le_left (inf_le_left : Y ⊓ sub X' ≤ Y) (Z ⊔ sub X)]
  refine add_le_add ?_ ?_
  · rw [← len_inf' Y (Z ⊔ sub X'), sup_inf_assoc_of_le _ hi]; exact len_mono_right _ (by order)
  · grw [← show span (Y ⊓ sub X') ≤ span Y ⊓ X' by simp, ← len_sub_sup_twist X (by within) p]
    exact len_mono_right _ (sup_le le_sup_right (le_sup_of_le_left (le_trans (by gcongr; exact inf_le_left) lo)))

theorem gens_sup_sub_le (X X' : E.Sub Unit) (w : Y ≲ ball 0) (hi : Z ≤ Y) : gens Y (Z ⊔ sub X) ≤ gens Y (Z ⊔ sub X') + exc X' X :=
  le_of_tendsto_of_tendsto (tendsto_gens ..) ((tendsto_gens ..).add_const _) <| eventually_mem_nhdsWithin.mono fun t (p : 0 < t) => by
    have := len_sup_sub_le X X' w p.le le_sup_right (sup_le hi (by simpa using twist_le_twist p.le (le_refl Y)))
    grw [inf_le_right] at this
    simpa [sup_right_comm Z (sub _), div_le_iff₀' p, mul_add, mul_div_cancel₀ _ p.ne'] using this

def Straight (c : Cancel S R N) (M : E.Mod Unit) : Prop := ∀ ⦃Y Z : E.Mod Unit⦄ ⦃X⦄, Lies (S ∪ c.new)ᶜ Y → Lies (S ∪ c.new)ᶜ Z → Y ≲ Z →
  On c.newᶜ X → R ≤ X → len (M * Y) (M * Z ⊔ sub X) = (rk N - rk R) * len Y (Z ⊔ sub (c.down X))

theorem exists_straight (cS : S.Countable) (w : M ≲ ball 0) (m : Lies S M) (o : On S R) (l : R < span M) :
    ∃ c : Cancel S R (span M), Straight c M := by
  obtain ⟨G, le, ge, r⟩ := exists_generators M (sub R)
  rw [gens_sub R w, excess_of_ge₂ l.le] at r
  have wG : G ≲ ball 0 := le.within.trans w
  have sp : span M = R ⊔ span G := le_antisymm (by simpa using span.mono ge) (sup_le l.le (span.mono le))
  have dis : R ⊓ span G = ⊥ := rk_eq_zero.1 (by linarith [rk_sup_add_inf R (span G), congr(rk $sp)])
  obtain ⟨U, u, dU, oG⟩ := exists_lies_union S G
  obtain ⟨c, dc⟩ := exists_cancel l cS o (Lies.span m) u
  have oQ := c.on_Q; have dS := c.disjoint
  have ap : Apart G (sub c.Q) := by sites
  let H : E.Mod (Fin c.n) := G • lat (c.Q.pow _)
  have wH : H ≲ ball 0 := (smul_within wG).trans (by within)
  obtain ⟨b⟩ := nonempty_basis (M := H) (E := (⊤ : E.Sub Unit)) (by
    rw [fibreRank_smul _ _, fibreRank_eq₂ G, r, fibreRank_lat]; simp; linarith [c.scale])
  obtain ⟨ψ, e⟩ := exists_graph_of_rk b.source (by
    have z : b.rel ⊓ ker .fst = ⊥ := by
      have := b.relImage_bot; rw [core_eq_bot wH] at this
      refine bot_unique fun v m => ?_
      have h := this.le (Lin.Sub.mem_map.2 ⟨v, mem_inf.2 (mem_inf.1 m).symm, rfl⟩); have m := (mem_inf.1 m).2
      simp [funext_iff] at h m ⊢; exact ⟨m, h⟩
    simpa [z, b.source] using (rk_exact .fst b.rel).ge)
  have pre (X : E.Sub (Fin c.n)) : ψ.preimage X = b.rel.relPreimage X := by rw [← e]; rfl
  have range : ψ.range = (span G ⊓ c.Q).pow _ := by
    rw [show ψ.range = b.rel.relImage ⊤ by rw [← e]; rfl, b.relImage_source]; simp [H, inf_comm, pow_inf]
  obtain ⟨U', u', dU', oψ⟩ := exists_on_union S ψ.graph
  refine ⟨⟨c.n, ψ, c.Q, U ∪ c.new ∪ U', (u.union c.countable).union u', (dU.union_right dS).union_right dU', l.le, o, Lies.span m, by sites, by sites, ?_, ?_⟩,
    fun Y Z X (y : Lies (S ∪ (U ∪ c.new ∪ U'))ᶜ Y) (z : Lies (S ∪ (U ∪ c.new ∪ U'))ᶜ Z) v (x : On (U ∪ c.new ∪ U')ᶜ X) lX => ?_⟩
  · rw [← b.relPreimage_core, core_eq_bot wH, ← pre, ← show R.pow (Fin c.n) ⊓ ψ.range = ⊥ by rw [range, ← pow_inf, ← inf_assoc, dis]; simp]
    ext; simp
  · rw [range, ← pow_sup, congrArg (· ⊓ c.Q) sp, inf_comm (R ⊔ _), Indep.inf_sup (by sites) (by sites)]; congr 1; order
  rw [e] at oψ
  have up {Y : E.Mod Unit} (y : Lies (S ∪ (U ∪ c.new ∪ U'))ᶜ Y) : (G * Y) • lat (c.Q.pow (Fin c.n)) = b.up Y := by
    rw [mul_comm, mul_smul]; change Y • H = _
    conv_lhs => rw [← b.image]
    rw [smul_relImage, smul_ball_eq, twist_zero, pow_unit]
    refine inf_eq_left.2 ((b.up_mono (le_sub_span Y)).trans ?_)
    rw [b.up_sub, ← Lax.map_pow, ← e]
    exact sub.mono (Lin.Map.image_le_iff.2 (by simpa using Eigen.pow_le_of_preserves (Eigen.preserves_of_indep (a := ψ) (Z := span Y) (by rw [e]; sites))))
  have eq {Y : E.Mod Unit} (y : Lies (S ∪ (U ∪ c.new ∪ U'))ᶜ Y) : M * Y ⊔ sub X = G * Y ⊔ sub X := by
    refine le_antisymm (sup_le ?_ le_sup_right) (by gcongr)
    grw [mul_le_mul_of_apart ge (le_refl Y), sup_mul_eq, sub_mul_eq, inf_le_left, lX, sup_comm]
  have h := len_smul_left (G * Y) (G * Z ⊔ sub X) (lat (c.Q.pow (Fin c.n))) ((Within.mul .rfl v).trans (by within))
  rw [sup_smul_eq, up y, up z, ← b.len_down (span_le_iff.2 (b.up_le Y)) (by simp [core_eq_bot wH]) ((b.up_within v).trans (by within)),
    b.down_sup (b.up_le Z)] at h
  have k : b.down (sub X • lat (c.Q.pow (Fin c.n))) = sub (ψ.preimage (X.pow _)) := by
    rw [sub_smul_eq, b.down_sub, ← pre]; congr 1; ext v
    have := range.le (Lin.Map.mem_image.2 ⟨v, mem_top, rfl⟩); simp at this ⊢; grind
  simp only [b.down_up, Lax.map_top, inf_top_eq, k, fibreRank_lat] at h
  rw [eq z, len_congr_left (Y := G * Y) (by rw [sup_comm _ (sub X), ← sup_assoc, eq y, sup_assoc])]
  convert_to _ = (rk (span M) - rk R) * len Y (Z ⊔ sub (ψ.preimage (X.pow _))) using 5
  · ext; simp [Cancel.mem_down, lX]
  rw [h]; simp; linear_combination -len (G * Y) (G * Z ⊔ sub X) * c.scale

theorem exists_straight_in (cS : S.Countable) (w : M ≲ ball 0) (m : Lies S M) (o : On S R) (e : span M = N) (l : R < N) (inf : T.Infinite)
    (d : Disjoint S T) : ∃ c : Cancel S R N, Straight c M ∧ c.new ⊆ T := by
  subst e
  obtain ⟨c, h⟩ := exists_straight cS w m o l
  obtain ⟨g, f, i⟩ := Eigen.exists_perm_into cS c.countable inf d
  refine ⟨c.copy g (Site.image_of_fix f) (On.fixed o f) (On.fixed c.on_top f), fun Y Z X y z v x lX => ?_, by
    have := c.disjoint; simp only [Cancel.copy_new]; grind⟩
  obtain ⟨Y, rfl⟩ : ∃ Y', move g Y' = Y := ⟨move g⁻¹ Y, by simp⟩
  obtain ⟨Z, rfl⟩ : ∃ Z', move g Z' = Z := ⟨move g⁻¹ Z, by simp⟩
  obtain ⟨X, rfl⟩ : ∃ X', perm g X' = X := ⟨perm g⁻¹ X, by simp⟩
  rw [Cancel.copy_new, show S ∪ g '' c.new = g '' (S ∪ c.new) by rw [Set.image_union, Site.image_of_fix f], ← g.image_compl, lies_image_move] at y z
  rw [Cancel.copy_new, ← g.image_compl, on_perm, g.preimage_image] at x
  have v : Y ≲ Z := by simpa using v
  have w : M * Y ≲ M * Z := by gcongr
  rw [Cancel.copy_down]
  convert h y z v x ((perm g).le_iff.1 (by rwa [On.fixed o f])) using 1
  · rw [← len_move g (M * Y)]; simp [Lies.fixed m f]
  · rw [← len_move g Y]; simp

end SteinbergRankThree.Gauss.Sections
