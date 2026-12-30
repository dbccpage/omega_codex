import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Cocycle
import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Complements
import Gln.GaussianModel.Foundations.Nullstellensatz.CavityMethod.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.RoughLabels.UltraproductLimits

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois MeasureTheory Filter Topology Set Equiv Label Correction

theorem Prop84.prop86 [Spectral] (h : Prop84) : Prop86 := by
  intro G _ _ _ _ _ _ lie I 𝒰 _ K _ _ rich L _ _ Λ _ r c S g coc tends ε pos
  obtain ⟨M⟩ := MatrixGroup.nonempty lie
  obtain ⟨E, Ω, _, _, Λ', _, u, flat, compl, sol⟩ : ∃ (E : ∀ i, Extension (K i)) (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω)
      (Λ' : SitedUltraproduct 𝒰 (fun i => (E i).Ω) Ω) (_ : Λ'.Termwise) (u : Label Ω G), (∀ i, FlatExt (E i).j) ∧ (∀ i (X : (E i).Ω.Sub Unit), ∃ C, IsCompl X C) ∧
        u.Solves (c.image (Λ.fEmb Λ' fun i => (E i).j).toEmb) S g := by
    obtain ⟨E, Ω, _, _, Λ', _, u, flat, sol⟩ := h lie rich Λ coc
    choose F f k using fun i => exists_complements (rich i) (flat i)
    obtain ⟨N, _, _, Γ, _⟩ := exists_fUltra 𝒰 fun i => (F i).Ω
    refine ⟨fun i => ⟨_, (F i).j.comp (E i).j⟩, N, _, ‹_›, Γ, ‹_›, u.image (Λ'.fEmb Γ fun i => (F i).j).toEmb, f, k, ?_⟩
    convert sol.image (Λ'.fEmb Γ fun i => (F i).j) using 1
    ext1 V _; obtain ⟨X, p, e⟩ := Λ.surjective (c V)
    simp only [image_apply, ← e, Λ.fEmb_lim Λ' _ p, Λ'.fEmb_lim Γ _ (supported_fEmb _ p)]
    exact Λ.fEmb_lim Γ _ p
  obtain ⟨η, η0, small, hη⟩ : ∃ η > 0, (18 + 54 * M.κ) * (6 * η) ≤ 1 ∧ ∀ a b, ‖M a - M b‖ ≤ 28 * η → dist a b ≤ ε / 3 := by
    obtain ⟨θ, p, k⟩ := (isClosed_le (continuous_const (y := ε / 3)) (continuous_dist (α := G))).isCompact.exists_forall_le'
      (f := fun p => ‖M p.1 - M p.2‖) (a := 0) (Continuous.continuousOn (by fun_prop)) fun p (m : _ ≤ dist p.1 p.2) =>
        norm_sub_pos_iff.2 (M.injective.ne (dist_pos.1 (by linarith)))
    have := M.κ_pos
    refine ⟨min (θ / 29) (6 * (18 + 54 * M.κ))⁻¹, by positivity, by grw [min_le_right]; field_simp; rfl, fun a b l => le_of_not_ge fun m => ?_⟩
    grw [min_le_left] at l; linarith [k (a, b) m]
  obtain ⟨A, _, _, _, _, f, x, m, near⟩ : ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (_ : MeasurableSpace A) (_ : DiscreteMeasurableSpace A)
      (f : G → A) (x : A → G), Measurable f ∧ ∀ t, ‖M (x (f t)) - M t‖ ≤ η := by
    obtain ⟨θ, p, k⟩ := Metric.uniformContinuous_iff_le.1 (CompactSpace.uniformContinuous_of_continuous M.continuous) η η0
    obtain ⟨f, l⟩ := exists_rounding G p
    exact ⟨f.range, inferInstance, ⟨⟨_, f.mem_range_self 1⟩⟩, inferInstance, inferInstance, fun t => ⟨_, f.mem_range_self t⟩, Subtype.val,
      f.measurable.subtype_mk, fun t => dist_eq_norm (M _) (M t) ▸ k (l t)⟩
  obtain ⟨v, T, n, d, o, lim⟩ := Λ'.exists_true_labels compl (u.map f m) coc.countable sol.1.map (coc.countable.union (coc.countable.image g))
  simp only [u.map_apply (MeasurableSet.of_discrete (α := A))] at lim
  obtain ⟨g₁, eg, dg⟩ : ∃ g₁ : Perm Site, (∀ s ∈ S, g₁ s = g s) ∧ Disjoint (S ∪ T) (g₁ '' (S ∪ T)) := by
    obtain ⟨k, z⟩ := Site.exists_disjoint n ((coc.countable.union n).union (coc.countable.image g))
    rw [disjoint_union_left] at z d
    obtain ⟨π, a, b⟩ := Site.exists_glue₂ coc.countable n g k d.1 z.2
    exact ⟨π, a, by rw [image_union, image_congr a, image_congr b]; exact (coc.disjoint.union_left d.2.symm).union_right z.1⟩
  replace n := coc.countable.union n
  have d₁ : Disjoint S (g₁ '' S) := image_congr eg ▸ coc.disjoint
  replace sol : u.Solves _ S g₁ := ⟨sol.1, (sol.1.congr eg).symm ▸ sol.2⟩
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, Fintype.card A * (δ + Fintype.card A * δ) ≤ ε / 3 :=
    ⟨ε / 3 / (Fintype.card A * (1 + Fintype.card A)), by positivity, by field_simp; rfl⟩
  have ta : Λ'.Tends (fun i => (v i).map x) (u.map fun t => x (f t)) := by
    refine ⟨fun V => ⟨_, n, fun i => (o i).map V⟩, fun _ => unions_label _, by simp, fun k => ?_⟩
    simp only [Label.map_apply _ k.measurableSet, lim]; rfl
  have o₁ i : ((v i).map x).In (On (S ∪ T ∪ g₁ '' (S ∪ T))) := (o i).map.subset subset_union_left
  have o₂ i : (((v i).map x).image (perm g₁))⁻¹.In (On (S ∪ T ∪ g₁ '' (S ∪ T))) := (((o i).map.copy g₁).subset subset_union_right).inv
  obtain ⟨w, tw⟩ := Λ'.exists_tends _ (n.union (n.image g₁)) fun i => (o₁ i).mul (o₂ i) (On.closed _)
  have mul := ta.isMul ((ta.copy g₁).map (v := fun i => ((v i).map x).image (perm g₁)) continuous_inv) tw (n.union (n.image g₁)) o₁ o₂
    fun i => isMul_iff.2 ⟨((o i).map.commute ((o i).map.copy g₁) dg).inv_right, rfl⟩
  have close : Within (ε / 3) w (c.image (Λ.fEmb Λ' fun i => (E i).j).toEmb) := by
    obtain ⟨y, y₁, y₂⟩ := (sol.1.commute (sol.1.copy g₁) d₁).exists_joint
    rw [← (isMul_iff.1 mul).2, ← ((solves_iff d₁).1 sol).2, Label.image_map, ← y₂, ← y₁]
    simp only [Label.map_map, inv_map, map_mul_map]
    refine within_map _ _ _ ((measureReal_mono (s₂ := ∅) fun p (l : _ < _) => l.not_ge (hη _ _ ?_)).trans (by simp; positivity))
    grw [norm_sub_le_norm_sub_add_norm_sub _ (M (p.1 * (x (f p.2))⁻¹)), M.norm_sub_right, M.norm_sub_left, M.norm_sub_inv, near, near]; linarith
  filter_upwards [tw.eventually_within (tends.fEmb (Λ' := Λ') fun i => (E i).j) close (ε := 2 * ε / 3) (by linarith),
    eventually_rigid Λ Λ' M sol coc.countable d₁ m near δ0 (fun V => ⟨_, n, fun i => o i V⟩) lim] with i close rigid
  obtain ⟨U, nU, oU, lU⟩ := Site.exists_large (((r i).values.eventually_all.2 fun t _ => eventually_on ((r i).part t)).and
    (Site.eventually_subset (n.union (n.image g₁))))
  obtain ⟨new, inj, off⟩ := Site.exists_new (ℕ × ℕ) nU
  let P : Spins := ⟨ℕ, new, inj⟩
  obtain ⟨J, 𝒱, _, K', _, _, Γ, _, ⟨e⟩⟩ := FlatTheory.imitation (flat i) (P.countable_sites {0})
    (infinite_of_injective_forall_mem (inj.comp (Prod.mk_right_injective 0)) fun q => ⟨(0, q), rfl, rfl⟩)
  obtain ⟨φ, c', S', g', const, eq, coc', near⟩ := rigid.exists_cocycle (rich i).packings e (o i) dg lU nU
    (disjoint_right.2 (forall_mem_image.2 fun q _ => off q)) η0.le small hη hδ
  refine ⟨J, 𝒱, ‹_›, K', _, ‹_›, Γ, ‹_›, c', S', g', fun s m => eg s m ▸ eq s (.inl m), coc', ?_⟩
  convert ((within_emb φ).2 close.symm).trans near (((r i).unions.emb _).emb φ) (unions_label _) using 1
  · ring
  ext1 V
  rw [const (r i V) (Class.finsetSup _ fun t m => oU t (by simp_all))]; simp [Rough.event]; rfl

end GaussianFoundations.Nullstellensatz
