import Gln.GaussianModel.Foundations.Nullstellensatz.RoughLabels.Cocycle
import Gln.GaussianModel.Foundations.Nullstellensatz.Symmetry.CompactLieGroups
import Gln.GaussianModel.Foundations.Galois.CompactGaloisGroups.Main

namespace GaussianFoundations.Nullstellensatz.Hensel
open Galois Set Metric

theorem noSmallSubgroups_unitary {n : ℕ} (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) : NoSmallSubgroups G :=
  (MatrixGroup.ofUnitary G.subtype continuous_subtype_val Subtype.val_injective).noSmallSubgroups

open scoped Matrix.Norms.Frobenius in
example (B : TheoremB) {n : ℕ} (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) [CompactSpace G] (x y : G) : dist x y = ‖x.1.1 - y.1.1‖ := by
  borelize ↥G
  have := @B G _ _ (inferInstanceAs (IsTopologicalGroup G)) ‹_› _ ‹_› (noSmallSubgroups_unitary G)
  exact dist_eq_norm x.1.1 y.1.1

theorem exists_inexact (G : Type) [Group G] [Nontrivial G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {δ : ℝ} (p : 0 < δ) : ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (r : Rough K G) (S g : _), Rich K ∧ r.IsCocycle δ S g ∧
      ¬r.ErrorLe 0 ∧ ∃ (c : Label K G) (E : Extension K) (ρ : Action G E.Ω) (u : Label E.Ω G), Within δ r c ∧ ρ.Faithful ∧ ρ.fixed = E.j.range ∧
        ρ.Normal u ∧ u.Solves (c.image E.j.toEmb) S g := by
  classical
  obtain ⟨L, _, _, ρ, faithful, rich⟩ := every_group_occurs (G := G)
  have r : Rich ρ.fixed.lin := .of_image ρ.fixed.incl (by rwa [← SitedFieldEmbedding.range, SubField.range_incl])
  obtain ⟨F, scale, -, T, t, -, oF⟩ := Class.Ample.exists_scale (P := (⊤ : SubField ρ.fixed.lin).toClass)
    ⟨⟨SubField.closed _, SubField.perm_mem _⟩, r.packings⟩ countable_empty
  obtain ⟨u, normal⟩ := ρ.exists_normal faithful rich
  obtain ⟨S, s, o⟩ := u.exists_on
  obtain ⟨g, d⟩ := Site.exists_disjoint (s.union t) (s.union t)
  have sol := (Label.solves_iff d).2 ⟨o.subset subset_union_left, rfl⟩
  obtain ⟨c, e⟩ := Label.exists_image ρ.fixed.incl.toEmb fun V => ρ.fixed.exists_incl (normal.cocycle_fixed sol d V)
  rw [← e] at sol
  have x := (sol.isCocycle (s.union t) d).of_image _
  obtain ⟨η, q, k⟩ := Rough.isCocycle_ofLabel x p
  obtain ⟨f, near⟩ := exists_rounding G (lt_min q (half_pos p))
  simp only [le_min_iff, forall_and] at near
  obtain ⟨a, ne⟩ := exists_ne (1 : G)
  obtain ⟨A, sub, m₁, m₂⟩ : ∃ A, f.range ⊆ A ∧ 1 ∈ A ∧ a ∈ A := ⟨f.range ∪ {1, a}, Finset.subset_union_left, by simp⟩
  have card : (1 : ℝ) ≤ A.card := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨_, m₁⟩)
  obtain ⟨Z, oZ, pos, small⟩ : ∃ Z : ρ.fixed.lin.Sub Unit, On T Z ∧ 0 < rk Z ∧ rk Z ≤ δ / 2 / A.card :=
    ⟨_, oF (min 1 (δ / 2 / A.card)), by rw [scale.rk_eq (by positivity) (min_le_left ..)]; exact ⟨by positivity, min_le_right ..⟩⟩
  let w := Rough.ofLabel c f
  let v : Rough _ G := ⟨A, (w.part · ⊔ Z)⟩
  have zero t (m : t ∉ f.range) : w.part t = ⊥ := (congrArg c ((f.preimage_eq_empty_iff t).2 m)).trans c.empty
  have le V : w V ≤ v V := w.le_iff.2 fun t m h => le_sup_left.trans (v.le (sub m) h)
  have ge V : v V ≤ w V ⊔ Z := v.le_iff.2 fun t _ h => sup_le_sup_right ((em _).elim (w.le · h) fun m => (zero t m).trans_le bot_le) _
  refine ⟨_, _, inferInstance, v, _, g, r, ⟨x.countable, d, fun _ _ => Class.sup _ (x.on _) (On.inl (On.inr oZ)), ⟨?_, ?_⟩, fun h k' third => ?_⟩,
    fun e => ?_, c, ⟨L, ρ.fixed.incl⟩, ρ, u, ?_, faithful, by simp, normal, sol⟩
  · refine (Finset.sum_le_sum fun t _ => rk_sup_le (w.part t) Z).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_subset sub fun t _ m => by simp [zero t m], Finset.sum_const, nsmul_eq_mul]
    exact add_le_add ((Rough.errorLe_ofLabel c f).1.trans_eq (add_zero _)) (((le_div_iff₀' (by positivity)).1 small).trans (half_le_self p.le))
  · exact v.event_univ ▸ le_trans (by simp [w, p.le]) (rk_mono (le univ))
  · refine ((k f near.1).mul h k' third).trans (rk_mono ((Rough.le_iff _).2 fun t m y => le_trans ?_
      (Rough.le _ (t := t) (by exact Finset.product_subset_product (Finset.product_subset_product sub sub) sub m) y)))
    exact inf_le_inf (inf_le_inf le_sup_left ((perm h).mono le_sup_left)) ((perm k').mono le_sup_left)
  · linarith [e.rk_inf {1}, rk_mono (le_inf (le_sup_right.trans (v.le (V := {1}) m₁ rfl)) (le_sup_right.trans (v.le (V := {1}ᶜ) m₂ ne)))]
  refine add_halves δ ▸ Within.trans (fun V k => ?_) (within_round c f.measurable near.2) v.unions (unions_label _)
  rw [c.map_apply k.measurableSet, c.map_apply isClosed_cthickening.measurableSet, ← Rough.ofLabel_apply, ← Rough.ofLabel_apply]
  refine ⟨(excess_mono₃ (ge V) (w.mono (self_subset_cthickening V))).trans ?_,
    (excess_eq_zero₂.2 ((le V).trans (v.mono (self_subset_cthickening V)))).trans_le (half_pos p).le⟩
  linarith [excess_sup_le₂ (w V) Z (w V), excess_self₃ (w V), excess_le_rk₂ Z (w V), div_le_self (half_pos p).le card]

end GaussianFoundations.Nullstellensatz.Hensel
