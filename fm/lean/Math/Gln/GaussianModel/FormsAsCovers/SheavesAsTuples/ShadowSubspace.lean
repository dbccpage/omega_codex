import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Basic
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz

variable {k L : Lin} [Tensor k] [Tensor L] {j : SitedFieldEmbedding k L} {S W W' : Set Site} {X : L.Sub Unit} {Y : k.Sub Unit}

theorem Dominates.mono (h : Dominates j W X Y) (l : W ⊆ W') : Dominates j W' X Y := ⟨h.rk_eq, fun o => h.le (On.mono o (Set.compl_subset_compl.2 l))⟩

theorem Dominates.copy (h : Dominates j W X Y) (g : Laurent.Sym) : Dominates j (g '' W) (perm g X) (perm g Y) := by
  refine ⟨by simpa using h.rk_eq, fun {C} o => ?_⟩
  have := h.le (On.mono (On.image o g⁻¹) (by rintro _ ⟨s, n, rfl⟩ m; exact n ⟨_, m, by simp⟩))
  rw [← (perm g).rk_eq, ← (perm g).rk_eq (Y ⊓ _), Hom.map_inf, Hom.map_inf, j.map_perm] at this
  simpa only [← perm_mul, mul_inv_cancel, perm_one] using this

variable [Complete k] [Complete L]

theorem dominates_shadow (j : SitedFieldEmbedding k L) (o : On Wᶜ X) {u : Galois.Label k ℝ} (w : u.IsUniform) (i : u.In (On W)) :
    Dominates j W X (u.integral (shadowOver j (Flag.ind X))) := by
  have s := Shadow.lawSupportedIn_ind X
  have h := u.hasIntegral_flag fun t => i.off (shadowOver_on j s (U := Wᶜ) (by intro t; rw [Flag.ind_apply]; split_ifs <;> in_class) t)
  refine ⟨by rw [w.rk_eq_mean h (lawSupportedIn_shadowOver j s), mean_shadowOver j s, Flag.mean_ind], fun {C} c => ?_⟩
  rw [w.rk_inf_eq_meanOn h (lawSupportedIn_shadowOver j s) (i.off c)]
  simpa [Flag.pair_ind, Flag.meanOn_ind] using pair_le_shadowOver j s (Flag.ind C)

theorem exists_dominates (r : (⊤ : Galois.SubField k).HasPackings) (j : SitedFieldEmbedding k L) (o : On S X) (c : S.Countable) (inf : W.Infinite) (d : Disjoint S W) :
    ∃ Y, On (S ∪ W) Y ∧ Dominates j W X Y := by
  obtain ⟨u, T, w, -, t, st, i⟩ := r.exists_isUniform c
  obtain ⟨U, v, su, y⟩ := exists_on_union S (u.integral (shadowOver j (Flag.ind X)))
  obtain ⟨g, f, l⟩ : ∃ g : Laurent.Sym, (∀ s ∈ S, g s = s) ∧ g '' (T ∪ U) ⊆ W := by
    obtain ⟨n, n1⟩ := Set.countable_iff_exists_injOn.1 (t.union v)
    obtain ⟨h, e⟩ := Site.exists_extend (t.union v) ((Subtype.val_injective.comp (inf.natEmbedding _).injective).comp_injOn n1)
    have l : h '' (T ∪ U) ⊆ W := Set.image_subset_iff.2 fun s m => by simp [e s m]
    obtain ⟨g, a, b⟩ := Site.exists_glue₂ c (t.union v) 1 h (st.union_right su) (by simpa using d.mono_right l)
    exact ⟨g, a, Set.image_congr b ▸ l⟩
  rw [Set.image_union, Set.union_subset_iff] at l
  exact ⟨_, On.mono (On.copy y f) (Set.union_subset_union_right _ l.2), by
    simpa only [On.fixed o f] using ((dominates_shadow j (On.compl o st.symm) w i).copy g).mono l.1⟩

end FormsAsCovers.Tuples
