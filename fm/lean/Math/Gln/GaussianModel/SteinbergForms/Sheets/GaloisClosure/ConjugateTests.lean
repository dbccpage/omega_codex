import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.CompositumDirectImages
import Gln.GaussianModel.SteinbergForms.Theta.Types
import Gln.GaussianModel.SteinbergForms.Theta.Limit

noncomputable section

namespace SteinbergForms.Sheets.Closure
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology Lin.Sub MeasureTheory Set
open SteinbergForms.Theta (Test Family Config HaveSameType)

theorem exists_of_moments {G I : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (f : I → C(G, ℝ) × C(G, ℝ)) (mul : ∀ i j, ∃ k, f k = f i * f j) (mean : ∀ i, ∫ g, (f i).1 g ∂μ = ∫ g, (f i).2 g ∂μ) (y : G) :
    ∃ g, ∀ i, (f i).1 g = (f i).2 y := by
  have int (P : C(G, ℝ)) := P.continuous.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have all (P) (m : P ∈ Algebra.adjoin ℝ (range f)) : ∫ g, P.1 g ∂μ = ∫ g, P.2 g ∂μ := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at m
    induction m using Submodule.span_induction with
    | mem P m =>
      obtain rfl | ⟨i, rfl⟩ : P = 1 ∨ P ∈ range f := Submonoid.closure_induction (fun _ => .inr) (.inl rfl)
        (by rintro _ _ _ _ (rfl | ⟨i, rfl⟩) (rfl | ⟨j, rfl⟩) <;> simp [mul]) m
      exacts [rfl, mean i]
    | zero => rfl
    | add P Q _ _ p q => simp [integral_add (int _) (int _), p, q]
    | smul a P _ p => simp [integral_const_mul, p]
  by_contra! no
  obtain ⟨s, cover⟩ := isCompact_univ.elim_finite_subcover (fun i => {g | (f i).1 g ≠ (f i).2 y}) (fun i => isOpen_ne_fun (by fun_prop) (by fun_prop))
    fun g _ => mem_iUnion.2 (no g)
  obtain ⟨P, m, pos, zero⟩ : ∃ P ∈ Algebra.adjoin ℝ (range f), (∀ g, 0 < P.1 g) ∧ P.2 y = 0 := by
    refine ⟨∑ i ∈ s, (f i - algebraMap ℝ _ ((f i).2 y)) ^ 2, sum_mem fun i _ => pow_mem (sub_mem (Algebra.subset_adjoin (by simp)) (algebraMap_mem ..)) _,
      fun g => ?_, by simp [Prod.snd_sum]⟩
    obtain ⟨i, m, n⟩ := mem_iUnion₂.1 (cover (mem_univ g))
    simpa [Prod.fst_sum] using Finset.sum_pos' (f := fun i => ((f i).1 g - (f i).2 y) ^ 2) (fun _ _ => sq_nonneg _) ⟨i, m, sq_pos_iff.2 (sub_ne_zero.2 n)⟩
  obtain ⟨δ, d, low⟩ := isCompact_univ.exists_forall_le' P.1.continuous.continuousOn fun g _ => pos g
  have b₁ (g) := (P.1.apply_le_norm g).trans (norm_fst_le P)
  have b₂ (g) := (P.2.apply_le_norm g).trans (norm_snd_le P)
  have b := (low y trivial).trans (b₁ y)
  obtain ⟨n, lt⟩ := exists_pow_lt_of_lt_one (ENNReal.toReal_pos ((isOpen_lt P.2.continuous (continuous_const (y := δ / 2))).measure_ne_zero μ ⟨y, by simpa [zero]⟩)
    (measure_ne_top _ _)) ((div_lt_one (a := ‖P‖ - δ) (b := ‖P‖ - δ / 2) (by linarith)).2 (by linarith))
  rw [div_pow, div_lt_iff₀' (pow_pos (by linarith) _)] at lt
  refine lt.not_ge (le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun g => by simpa using pow_nonneg (sub_nonneg.2 (b₂ g)) n) (int _) ((‖P‖ - δ / 2) ^ n)).trans
    ((all _ (pow_mem (sub_mem (algebraMap_mem _ ‖P‖) m) n)).ge.trans ((integral_mono (int _) (integrable_const ((‖P‖ - δ) ^ n)) fun g => ?_).trans (by simp)))))
  · exact mul_le_mul_of_nonneg_left (measureReal_mono fun g (l : P.2 g < δ / 2) =>
      by simpa using pow_le_pow_left₀ (by linarith) (sub_le_sub_left l.le ‖P‖) n) (pow_nonneg (by linarith) _)
  · simpa using pow_le_pow_left₀ (sub_nonneg.2 (b₁ g)) (sub_le_sub_left (low g trivial) _) n

variable {E : Lin} [Tensor E] {Λ A : Type}

theorem exists_product (T : Bool → Test E Λ A) : ∃ U : Test E Λ A, ∀ {K : Lin} [Tensor K] (j : SitedFieldEmbedding E K) x, U.count j x = (T false).count j x * (T true).count j x := by
  obtain ⟨S, s, o⟩ := exists_on_family fun a : Σ i, Fin (T i).m => (T a.1).mark a.2
  obtain ⟨u, d, -⟩ := Config.exists_apart (fun _ : Bool => ⟨S, s, _, o⟩) countable_empty
  obtain ⟨U, e⟩ := Test.exists_of_finite (fun b : Σ i, Fin (T i).n => (T b.1).label b.2) (fun b => (T b.1).degree_pos b.2)
    (fun a : Σ i, Fin (T i).m => (⟨a.1, (T a.1).factor a.2⟩, (T a.1).site a.2, (T a.1).order a.2)) fun a => perm (u a.1) ((T a.1).mark a.2)
  refine ⟨U, fun {K} _ j x => ?_⟩
  obtain ⟨g, ap, off⟩ := Config.exists_apart (fun b : Σ i, Fin (T i).n => x ((T b.1).label b.2) ((T b.1).degree b.2)) (countable_iUnion fun i => s.image (u i))
  let C (i) := (Config.join fun b => (x ((T i).label b) ((T i).degree b)).move (g ⟨i, b⟩)).comap fun a => ((T i).factor a, (T i).site a, (T i).order a)
  let Y (i a) := j (perm (u i) ((T i).mark a))
  have on (i a) : On (u i '' S) (Y i a) := j.on (On.image (o ⟨i, a⟩) _)
  have D (i i') : Disjoint (C i).sites (u i' '' S) := disjoint_iUnion_left.2 fun b => disjoint_iUnion_right.1 (off ⟨i, b⟩) i'
  have R (i) : rk ((C i).sol (Y i)) = (T i).count j x := by
    rw [← Config.count_eq (Config.off_of_disjoint (D i i) (on i)), Config.Apart.equiv_tensor (g := fun b => g ⟨i, b⟩) fun a b h => @ap ⟨i, a⟩ ⟨i, b⟩ (by simpa)]
    simp only [Y, SitedFieldEmbedding.map_perm, Config.count_perm]; rfl
  rw [e, ← ap.equiv_tensor, Config.count_eq (Config.off_of_disjoint (by exact disjoint_iUnion_left.2 off) fun a : Σ i, Fin (T i).m =>
    On.mono (on a.1 a.2) (subset_iUnion (u · '' S) a.1)), ← R, ← R, ← Indep.rk_inf (On.indep ((C false).on_sol (on false)) ((C true).on_sol (on true)) ?_)]
  · congr 1; exact eq_of_forall_le_iff fun X => by simp only [le_inf_iff, Config.le_sol, Sigma.forall, Bool.forall_bool]; rfl
  · exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨disjoint_iUnion_left.2 fun a => disjoint_iUnion_right.2 fun b => @ap ⟨false, a⟩ ⟨true, b⟩ (by simp), D ..⟩,
      disjoint_union_right.2 ⟨(D ..).symm, d (by simp)⟩⟩

variable {L Ω Ω' : Lin} [World L] [HasCopies L] [Complete E] [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow}
  {M : GaussianFoundations.Integers.Cover Θ Z} {y : PartialFieldEmb M.field E} {k : SubField E} {j : SitedFieldEmbedding E Ω} {j' : SitedFieldEmbedding E Ω'} {x : Λ → Family Ω A} {x' : Λ → Family Ω' A}

theorem exists_conjugate_sameTests_of_galois {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [SecondCountableTopology H]
    {F : SubField E} (G : GalExt k F H) (rich : k.Rich) (mem : ∀ ⦃ι : Type⦄ [Finite ι] (X : E.Sub ι), F X)
    (h : ∀ T : Test E Λ A, (∀ a, k (T.mark a)) → T.count j x = T.count j' x') : ∃ g, HaveSameType (j.comp ((G g).after (.id E) mem)) j' x x' := by
  borelize H
  let σ (g) := (G g).after (.id E) mem
  let f {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding E Ω) (x) (T : Test E Λ A) : C(H, ℝ) :=
    ⟨fun g => T.count (j.comp (σ g)) x, (T.config x).continuous_count.comp (continuous_pi fun _ => j.continuous.comp (G.continuous (mem _)))⟩
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts H)
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have : IsProbabilityMeasure μ.inv := ⟨by simp⟩
  have : μ.inv.IsOpenPosMeasure := continuous_inv.isOpenPosMeasure_map inv_surjective
  refine (exists_of_moments μ.inv (fun T => (f j x T, f j' x' T)) (fun S T => (exists_product (cond · T S)).imp fun U e => by ext <;> exact e ..) (fun T => ?_) 1).elim
    fun g e => ⟨g, fun T => (e T).trans (congrArg (T.config x').count (funext fun _ => congrArg (j' ·) (G.one_apply (mem _))))⟩
  obtain ⟨R, r, o⟩ := exists_on_family T.mark
  obtain ⟨u, S, d, b⟩ := (Theory.out E).exists_normal G rich r
  have on (g a) : On R (G g (T.mark a)) := (G g).toPPoint.on (mem _) (o a)
  have := u.prob
  have : u.law.IsMulRightInvariant := ⟨fun g => Measure.ext fun V v => by
    rw [Measure.map_apply (by fun_prop) v, ← measureReal_eq_measureReal_iff, ← u.rk_eq v, ← (G g⁻¹).rk_eq (b.mem V), b.normal _ v, inv_inv,
      u.rk_eq (v.preimage (by fun_prop))]⟩
  have law : μ.inv = u.law := by rw [← u.law.inv_inv, Measure.haarMeasure_unique u.law.inv ⊤]; simp [μ]
  let U : Test E Λ A := { T with mark a := u.integral fun g => G g (T.mark a) }
  have mean {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding E Ω) (x) : U.count j x = ∫ g, f j x T g ∂u.law := by
    have I (a) := (u.hasIntegral (G.continuous (mem (T.mark a))).stronglyMeasurable b.on fun g => On.mono (on g a) d.subset_compl_right).of_emb j.toEmb
      fun g V => On.indep (j.on (on g a)) (j.on (b.on V)) d
    obtain ⟨W, w, oW⟩ := exists_on_family fun a : Fin T.m => j (u.integral fun g => G g (T.mark a))
    obtain ⟨p, l⟩ := (T.config x).exists_disjoint (r.union (w.union b.countable))
    simp only [disjoint_union_right] at l
    refine (Config.count_eq_move (c := T.config x) (Config.off_of_disjoint l.2.1 oW)).trans ((Label.HasIntegral.inter fun a =>
      (Label.hasIntegral_const fun V => On.indep (((T.config x).move p).on a) (j.on (b.on V)) l.2.2).sup (I a)).rk_eq.trans (integral_congr_ae (.of_forall fun g => ?_)))
    exact (Config.count_eq_move (Config.off_of_disjoint l.1 fun a => j.on (on g a))).symm
  rw [law]
  exact (mean j x).symm.trans ((h U fun a => ((Theory.out E).normalFacts rich b).direct_image (mem _) (On.mono (o a) d.subset_compl_right)).trans (mean j' x'))

theorem exists_sameTests (base : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Θ.field X → k (y X)) (rich : k.Rich) (top : k ⊔ y.range = ⊤)
    (h : ∀ T : Test E Λ A, (∀ a, k (T.mark a)) → T.count j x = T.count j' x') :
    ∃ σ : SitedFieldEmbedding E E, (∀ {ι : Type} [Finite ι] {X : E.Sub ι}, k X → σ X = X) ∧ HaveSameType (j.comp σ) j' x x' :=
  let ⟨_, _, _, _, _, _, _, _, _, G, _⟩ := exists_galois base
  let ⟨g, same⟩ := exists_conjugate_sameTests_of_galois G rich (fun _ _ _ => top ▸ trivial) h
  ⟨_, by exact G.fixes g, same⟩

theorem exists_sameTests_of_stable_subfield {Z' : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z'} {f} (r : Maass.Legs.Restricts M N f) {i : SitedFieldEmbedding E (LegField M)}
    {ρ : Galois.Action (Z × Z) E} (eq : ∀ {ι : Type} [Finite ι] (u) (X : E.Sub ι), i (ρ u X) = (legs M).act u (i X))
    (rich : (((legs M).fst.range ⊔ ((legs M).snd.restrict r.le).range).preimage i).Rich)
    (h : ∀ T : Test E Λ A, (∀ a, ((legs M).fst.range ⊔ ((legs M).snd.restrict r.le).range) (i (T.mark a))) → T.count j x = T.count j' x') :
    ∃ g, f g = 1 ∧ HaveSameType (j.comp (ρ (1, g))) j' x x' := by
  set l := (legs M).fst.range ⊔ ((legs M).snd.restrict r.le).range
  have : CompactSpace f.ker := isCompact_iff_compactSpace.1 ((isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace Z.ker))).of_isClosed_subset
    (isClosed_singleton.preimage f.continuous) fun g (e : f g = 1) => show Z.pos g = 0 by simp [← r.pos_eq, e])
  obtain ⟨H, _, _, _, _, _, π, α, c, onto, faithful, act⟩ := (ρ.comp ((MonoidHom.inr Z Z).comp f.ker.subtype) (continuous_const.prodMk continuous_subtype_val)).exists_faithful
  replace act (g) : α (π g) = ρ (1, g.1) := act g
  have q := c.isClosedMap.isQuotientMap c onto
  have : SecondCountableTopology f.ker := Topology.IsInducing.subtypeVal.secondCountableTopology
  have := (MonoidHom.isOpenQuotientMap_of_isQuotientMap q).secondCountableTopology
  have low (ι : Type) [Finite ι] (X : L.Sub ι) (m : N.field X) : l ((legs M).snd X) := SubField.sup_right ⟨X, m, rfl⟩
  have fixed : α.fixed = l.preimage i := by
    ext ι _ X
    simp only [Galois.Action.fixed_apply, SubField.preimage_apply]
    simp only [onto.forall, act, ← i.eq_iff, eq]
    refine ⟨fun fix => ?_, fun m g => ((show l ≤ agree ((legs M).act (1, g.1)) (.refl ⊤) from sup_le ((PartialFieldEmb.range_le _).2 fun _ _ Y m => by simp [m])
      ((PartialFieldEmb.range_le _).2 fun _ _ Y m => by simp [r.le m, ← r.act_eq _ m, show f g = 1 from g.2, m])) m).2⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, G, fixes, -⟩ := exists_galois fun ι _ X m => low ι X (N.le m)
    have top : (legs M).field ≤ l ⊔ (legs M).snd.range := sup_le_sup_right le_sup_left _
    refine G.fixed_iff.2 ⟨top (by simp), fun g => (fixes g).elim fun τ k => Eq.trans ?_ (fix ⟨τ, k.eq_one r low⟩)⟩
    exact (legs M).ext _ _ top le_rfl (fun _ _ Y m => by simp [m, k.act m, k.fix (SubField.sup_left ⟨Y, m, rfl⟩)]) (by simp)
  obtain ⟨G, e⟩ := faithful.galExt
  obtain ⟨g, same⟩ := exists_conjugate_sameTests_of_galois G (fixed ▸ rich) (fun _ _ _ => trivial) fun T m => h T fun a => fixed.le (m a)
  obtain ⟨g, rfl⟩ := onto g
  exact ⟨g, g.2, by rwa [show (G (π g)).after _ _ = ρ (1, g.1) from SitedFieldEmbedding.ext fun _ _ X => act g ▸ e _ X] at same⟩

end SteinbergForms.Sheets.Closure
