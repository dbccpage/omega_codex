import Gln.Reciprocity.FontaineMazur.FineMarks.Limit.DeepBarycentres
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.Separation
import Gln.Reciprocity.FontaineMazur.Marks.FrobeniusLaw

noncomputable section

open Finset Filter Topology Real MeasureTheory CatZeroCone EuclideanCone FontaineMazurTheory.Boxes FontaineMazurTheory.Registers FontaineMazurTheory.Character FontaineMazurTheory.Monodromy
open FontaineMazurTheory.Traces.Galois (restrict restrict_surjective)

namespace FontaineMazurTheory.Fine

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {bad : Finset ℕ} {Λ : DepthSpace} {G : Ground Λ} [Registers G]
  {V : Places Λ} {K A : Type} [Group K] [CompactGroup K] [Finite A] [Nonempty A] {F : Frobenius V.primes K} {𝓠 q : Filter ℕ}
  {y : K → ℝ → RealFiltration G.Sub} {U : Subgroup Gal(Ω/ℚ)} {ε : ℝ}

theorem isSteady_cover (h : F.Generates 𝓠) :
    IsSteady {z | ∃ y : K → ℝ → RealFiltration G.Sub, F.IsCoverFilt y ∧ (fun k => y k⁻¹ 0) = z} where
  coneAdd := by rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩; exact ⟨_, hy.coneAdd h hz, rfl⟩
  smul := by rintro _ a ⟨y, hy, rfl⟩; exact ⟨_, hy.smul a, rfl⟩
  perm := by rintro _ g ⟨y, hy, rfl⟩; exact ⟨_, hy.map (G.perm g), rfl⟩
  rename := by rintro _ f ⟨y, hy, rfl⟩; exact ⟨_, hy.map (G.rename f), rfl⟩
  const zero := ⟨_, Frobenius.isCoverFilt_const (htLE_zero_iff_step.2 zero), rfl⟩
  translate := by rintro _ κ ⟨y, hy, rfl⟩; exact ⟨_, hy.mul_right κ⁻¹, by simp⟩
  dist_eq := by rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ k; exact (hy.dist_eq h hz _ _).trans (hy.dist_eq h hz _ _).symm

theorem exists_cover_near (h : F.Generates 𝓠) (hy : F.IsCoverFilt y) (e : Equiv.Perm A) {x : ℝ → Point G A}
    (near : ∀ u, dist (y 1 u) (G.tensor.inl ((x u).relabel e).filt) ≤ ε) :
    ∃ z : K → ℝ → RealFiltration G.Sub, F.IsCoverFilt z ∧ ∀ u, dist (z 1 u) (x u ∔ G.points.neg A).filt ≤ ε := by
  obtain ⟨g, hg⟩ : ∃ g : Discrete.LocalPerm, ∀ x : Point G A, (x.relabel e).filt = g • x.filt := ⟨_, fun _ => rfl⟩
  refine ⟨_, (hy.map (G.perm g⁻¹)).coneAdd h (Frobenius.isCoverFilt_const (x := Point.filt (G.points.neg A)) (htLE_point _)),
    fun u => (dist_coneAdd_right_le _ (x u).filt _).trans (le_trans (le_of_eq ?_) (near u))⟩
  have : G.tensor.inl ((x u).relabel e).filt = g • (x u).filt := by
    rw [Ground.inl_eq_rename_even, Point.rename_filt, ← hg]
    exact Point.read_std _
  rw [this, ← dist_smul g⁻¹ (y 1 u), inv_smul_smul]; rfl

theorem congruentFor_defect (h : F.FiltCongruent q y) : F.CongruentFor (fun δ a b => defect δ a b) q y := by
  intro ε pos
  peel h ε pos with ρ _ η _ θ _ p u g x t ht d hd le
  exact (le_add_of_nonneg_right (defect_nonneg (smul_nonneg ht.1 hd.1) _ _)).trans le

include G in
theorem usually_over (level : IsLevel bad U) {f : K → Gal(fieldOf U/ℚ)} (cont : Continuous f)
    (h : ∀ᶠ p in q, ∑ γ, ‖F.above p (f ⁻¹' {γ}) - V.galoisIn Ω (fieldOf U) p γ‖ / log p ≤ ε) :
    Usually bad F q ε fun _ k φ => f k = restrict Ω (fieldOf U) φ := by
  classical
  have m (γ) : MeasurableSet (f ⁻¹' {γ}) := (isClosed_singleton.preimage cont).measurableSet
  filter_upwards [h] with p h hp good
  filter_upwards [eventually_le_level level] with U' ⟨l, le⟩
  rw [← sum_div, div_le_iff₀ (log_pos (mod_cast hp.one_lt))] at h
  refine ⟨fun v => (f ⁻¹' {restrict Ω _ (spotFrob v)})ᶜ, fun _ => (m _).compl, le_trans ?_ h, fun _ _ => not_not.1⟩
  rw [← sum_fiberwise univ fun v : Spot U' p => restrict Ω (fieldOf U) (spotFrob v)]
  refine sum_le_sum fun γ _ => ?_
  have nonneg := F.above_nonneg p (m γ).compl
  have div := (divides_spot V l hp good).inf nonneg (F.above_le p (m γ).compl)
  have total := l.sum_depth G V (le.trans level.ker.ge) hp good γ
  rw [sum_congr rfl (g := fun v => size (F.above p (f ⁻¹' {γ})ᶜ ⊓ spotDepth V v)) fun v hv => by
    simp only [(mem_filter.1 hv).2], ← size_sum, norm_eq_size_abs]
  refine size_mono ?_
  calc _ ≤ F.above p (f ⁻¹' {γ})ᶜ ⊓ V.galoisIn Ω (fieldOf U) p γ :=
        le_inf ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v h _ => div.apart.nonneg v h).trans div.sum_eq.le)
          (le_trans (sum_le_sum fun v _ => inf_le_right.trans (if_neg (l.notMem_ramified good)).ge) total.le)
    _ ≤ F.above p (f ⁻¹' {γ})ᶜ ⊓ (F.above p (f ⁻¹' {γ}) + |F.above p (f ⁻¹' {γ}) - V.galoisIn Ω (fieldOf U) p γ|) :=
        inf_le_inf_left _ (sub_le_iff_le_add'.1 ((le_abs_self _).trans (abs_sub_comm _ _).le))
    _ ≤ _ := (Depth.inf_add_le nonneg (F.above_nonneg p (m γ)) (abs_nonneg _)).trans (by
        rw [F.above_inf_eq_zero p (m γ).compl (m γ) disjoint_compl_left, zero_add]; exact inf_le_right)

theorem mem_of_usually (h : F.Generates 𝓠) {Z : Subgroup K} (isOpen : IsOpen (Z : Set K))
    (most : ∀ ε > 0, Usually bad F atTop ε fun _ k (_ : Gal(Ω/ℚ)) => k ∈ Z) (k : K) : k ∈ Z := by
  have closed := Z.isClosed_of_isOpen isOpen
  refine closure_minimal ((Subgroup.closure_le (k := F.support) Z).2 fun g hg => by_contra fun out =>
    hg _ (closed.compl_mem_nhds out) ?_) closed (h.dense k)
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_
  filter_upwards [(most ε pos).law_le, eventually_notMem bad] with p le good
  rw [mem_closedBall_zero_iff, norm_of_nonneg measureReal_nonneg]
  by_cases hp : p.Prime
  · refine le_trans (measureReal_mono (Set.compl_subset_compl.2 ?_)) (le hp good)
    exact fun k ⟨_, _, h⟩ => h
  · simp [F.law_eq_zero hp, pos.le]

variable (bad G F) in
structure IsOverLevel [U.Normal] (proj : K →* Gal(Ω/ℚ) ⧸ U) : Prop where
  onto : Function.Surjective proj
  isOpen : IsOpen (proj.ker : Set K)
  large : ∀ ε > 0, Usually bad F atTop ε fun _ k (φ : Gal(Ω/ℚ)) => proj k = φ
  separates : ∀ {p : ℕ}, p.Prime → p ∉ bad → F.Separates G p {k | proj k ≠ 1}
  fixed : ∀ {p : ℕ}, p.Prime → p ∉ bad → F.Separates G p {1}ᶜ →
    ∀ ε > 0, Usually bad F (pure p) ε fun _ k (φ : Gal(Ω/ℚ)) => proj k = φ

theorem exists_isOverLevel [U.Normal] (level : IsLevel bad U) {f} (h : F.IsOver G (V.galoisIn Ω (fieldOf U)).toPlaces f) :
    ∃ proj : K →* Gal(Ω/ℚ) ⧸ U, IsOverLevel bad G F proj := by
  obtain ⟨proj, iff⟩ : ∃ proj : K →* Gal(Ω/ℚ) ⧸ U, ∀ k (φ : Gal(Ω/ℚ)), proj k = φ ↔ f k = restrict Ω _ φ :=
    ⟨(QuotientGroup.liftEquiv U (restrict_surjective Ω (fieldOf U)) level.ker.symm).symm.toMonoidHom.comp f,
      fun k φ => by rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq]; rfl⟩
  have one (k) : proj k = 1 ↔ f k = 1 := by simpa using iff k 1
  refine ⟨proj, QuotientGroup.forall_mk.2 fun φ => (h.onto _).imp fun k => (iff k φ).2, ?_, fun ε pos => ?_, fun hp good => ?_,
    fun hp good sep ε pos => ?_⟩
  · convert (isOpen_discrete {1}).preimage h.continuous; ext k; exact one k
  · simp only [iff]
    exact usually_over (G := G) level h.continuous (by
      simpa using (tendsto_finset_sum univ fun γ _ => h.tendsto γ).eventually_le_const (u := ε) (by simpa))
  · simpa only [Ne, one] using h.separates _ ⟨hp, level.notMem_ramified good⟩
  · simp only [iff]
    exact usually_over (G := G) level h.continuous (by simp [h.above_eq _ ⟨hp, level.notMem_ramified good⟩ sep, pos.le])

theorem exists_isSteadyCoverFamily_of_isOver (base : G.HasBaseCurve V.primes) (cover : F.IsExactCover G 𝓠)
    (galois : ∀ U : Subgroup Gal(Ω/ℚ), IsLevel bad U → ∃ f, F.IsOver G (V.galoisIn Ω (fieldOf U)).toPlaces f) :
    ∃ proj, IsSteadyCoverFamily (G := G) bad {y | F.IsCoverFilt y} F proj ∧
      (∀ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup → Function.Surjective (proj U) ∧
        ∀ U', U ≤ U' → ∀ k (γ : Gal(Ω/ℚ)), proj U k = γ → proj U' k = γ) ∧
      ∀ p, p.Prime → p ∉ bad →
        F.Separates G p {k | ∃ U : OpenNormalSubgroup _, inertiaOutside Ω bad ≤ U.toSubgroup ∧ proj U k ≠ 1} := by
  have gen := cover.toGenerates
  have (U : OpenNormalSubgroup Gal(Ω/ℚ)) (le : inertiaOutside Ω bad ≤ U.toSubgroup) :=
    have level : IsLevel bad U.toSubgroup := ⟨inferInstance, U.isOpen, le⟩
    exists_isOverLevel level (galois _ level).choose_spec
  choose! proj h using this
  refine ⟨proj, ?_, fun U le => ⟨(h U le).onto, fun U' sub k γ eq => ?_⟩, fun p hp good => ?_⟩
  · exact {
      steady := ⟨_, isSteady_cover gen, fun y hy u => ⟨fun κ v => y κ (v + u), fun a => (hy a).shift u, by simp⟩⟩
      continuous := fun y hy u => (Metric.uniformContinuous_iff_le.2 fun ε pos =>
        let ⟨r, hr, near⟩ := Frobenius.IsCoverFilt.exists_dist_le gen hy pos
        ⟨r, hr, fun _ _ le => near _ _ u u le (by simpa using hr.le)⟩).continuous
      isOpen := fun U le => (h U le).isOpen
      large := ⟨fun y hy => congruentFor_defect (Frobenius.IsCoverFilt.congruent gen hy), fun U le => (h U le).large⟩
      fixed := fun hp good sep => ⟨fun y hy => congruentFor_defect (Frobenius.IsCoverFilt.congruent_at base cover hy hp sep),
        fun U le => (h U le).fixed hp good sep⟩
      separates := separates_of_pairing_le_imp_le_defect gen }
  · have h' := h U' (le.trans sub)
    let m := QuotientGroup.map U.toSubgroup U'.toSubgroup (.id _) sub
    refine Eq.trans (mem_of_usually (Ω := Ω) (bad := bad) gen (Z := (proj U').eqLocus (m.comp (proj U))) ?_ (fun ε pos => ?_) k)
      (congrArg m eq)
    · exact Subgroup.isOpen_mono (H₁ := (proj U).ker ⊓ (proj U').ker) (fun k hk => Eq.trans hk.2 (congrArg m hk.1).symm)
        ((h U le).isOpen.inter h'.isOpen)
    · exact (((h U le).large _ (half_pos pos)).and (h'.large _ (half_pos pos))).mono (add_halves ε).le
        fun _ _ _ _ e => e.2.trans (congrArg m e.1).symm
  have : Countable (OpenNormalSubgroup Gal(Ω/ℚ)) := Function.Injective.countable
    (f := fun U => (⟨U.toSubgroup, inferInstance, U.isOpen⟩ : {U : Subgroup Gal(Ω/ℚ) // U.Normal ∧ IsOpen (U : Set Gal(Ω/ℚ))}))
    fun _ _ e => OpenNormalSubgroup.toSubgroup_injective (congrArg Subtype.val e)
  exact (Frobenius.Separates.iUnion hp fun U : {U : OpenNormalSubgroup _ // inertiaOutside Ω bad ≤ U.toSubgroup} =>
    (h U.1 U.2).separates hp good).mono fun k ⟨U, le, ne⟩ => Set.mem_iUnion.2 ⟨⟨U, le⟩, ne⟩

end FontaineMazurTheory.Fine
