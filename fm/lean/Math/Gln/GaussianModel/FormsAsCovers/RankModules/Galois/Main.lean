import Gln.GaussianModel.FormsAsCovers.RankModules.Galois.RiemannSums
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Basic
import Gln.GaussianModel.Foundations.Galois.NormalBasis.Main
import Gln.GaussianModel.Foundations.Galois.Quotient
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Label

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Finset MeasureTheory Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding Action)

variable {k Ω : Lin} [Tensor k] [Complete k] [Products k] [Tensor Ω] [Complete Ω] [Products Ω]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (ρ : Action G Ω) {I : Type} [Countable I] {S : Set Site} {Δ : Set G}

theorem exists_normal_label (rich : ρ.fixed.Rich) (a : I → Op Ω) (cS : S.Countable) :
    ∃ (H : Type) (_ : Group H) (_ : MetricSpace H) (_ : IsTopologicalGroup H) (_ : CompactSpace H) (_ : MeasurableSpace H) (_ : BorelSpace H)
      (π : G →* H) (u : Label (Op Ω) H), Continuous π ∧ Surjective π ∧ (∀ i g, π g = 1 → up (ρ g) (a i) = a i) ∧ (∀ V, Lies Sᶜ (u V)) ∧
      ∀ g V, MeasurableSet V → up (ρ g) (u V) = u ((· * (π g)⁻¹) ⁻¹' V) := by
  let F := ρ.fixedBy {n | ∀ i g, ρ n (ρ g (a i).graph) = ρ g (a i).graph}
  have m i g : F (ρ g (a i).graph) := ρ.fixedBy_apply.2 fun _ h => h i g
  obtain ⟨ρ₁, e₁⟩ := ρ.exists_induced F.incl fun g κ _ Y => by
    rw [F.range_incl, Action.fixedBy_apply]; intro n h
    have := ρ.fixedBy_apply.1 (F.incl_mem Y) (g * n * g⁻¹) fun i k => by
      rw [Action.mul_apply, Action.mul_apply, ← Action.mul_apply _ k, h, Action.mul_apply, Action.inv_apply_apply]
    simpa [Action.mul_apply] using congrArg (ρ g ·) this
  obtain ⟨H, _, _, _, _, _, π, ρ', c, s, f, e⟩ := ρ₁.exists_faithful
  simp only [← e] at e₁
  obtain ⟨D, l, n, d⟩ := (TopologicalSpace.IsSeparable.iUnion fun i => (isCompact_range (ρ.continuous (a i).graph)).isSeparable).exists_countable_dense_subset
  have := n.to_subtype
  choose Y y using fun Z : D => F.exists_incl (X := Z.1) (let ⟨i, g, e⟩ := Set.mem_iUnion.1 (l Z.2); e ▸ m i g)
  have emb := (continuous_pi fun Z => ρ'.continuous (Y Z)).isClosedEmbedding fun a b h => by
    obtain ⟨n, q⟩ := s (a * b⁻¹)
    refine mul_inv_eq_one.1 (f _ fun κ _ Z => F.incl.eq_iff.1 ?_)
    rw [← q, e₁]
    refine ρ.fixedBy_apply.1 (F.incl_mem Z) n fun i g =>
      closure_minimal (fun Z z => ?_) (isClosed_eq (ρ n).continuous continuous_id) (d (Set.mem_iUnion.2 ⟨i, g, rfl⟩))
    rw [← show _ = Z from y ⟨Z, z⟩]
    simp [← e₁, q, Action.mul_apply, show ρ' a _ = _ from congrFun h ⟨Z, z⟩]
  have := emb.metrizableSpace
  borelize H
  have fix : ρ'.fixed = ρ.fixed.preimage F.incl := by ext; simp [s.forall, ← e₁]
  obtain ⟨v, T, normal, -, apart, o⟩ := ρ'.exists_normal_on f
    (fix ▸ rich.preimage (by rw [F.range_incl]; exact fun _ _ _ h => ρ.fixedBy_apply.2 fun g _ => ρ.fixed_apply.1 h g)) cS
  obtain ⟨u, ev⟩ := Label.events_surjective (v.image F.incl.toEmb)
  refine ⟨H, _, TopologicalSpace.metrizableSpaceMetric H, ‹_›, ‹_›, _, ‹_›, π, u, c, s, fun i g h => ?_,
    fun V => (Label.lies_iff.1 (Label.events_on.1 (ev ▸ o.emb F.incl)) V).mono apart.subset_compl_left, fun g V m => ?_⟩
  · obtain ⟨Y, y⟩ := F.exists_incl (m i 1)
    rw [Action.one_apply] at y
    rw [← Op.graph_inj, graph_ofFEmb, ← y, ← e₁, h, Action.one_apply]
  · have : u.image (up (ρ g)) = u.map (· * (π g)⁻¹) := Label.events_inj.1 <| Galois.Label.ext fun V m => by
      rw [Label.events_map, Galois.Label.map_apply _ m, ev, Galois.Label.image_apply, ← normal _ V m]
      exact (range_ofFEmb ..).trans ((congrArg (ρ g ·) congr($ev V)).trans (e₁ ..).symm)
    simpa [m] using congr($this V)

theorem exists_direct_image (j : SitedFieldEmbedding k Ω) (fixed : ρ.fixed = j.range) (dense : Dense Δ) {a : I → Op Ω} (cS : S.Countable) (l : ∀ i, Lies S (a i)) :
    ∃ (B : Subring (Op Ω)) (φ : B →+* Op k) (s : ℕ → Finset G) (e : ℕ → G → Op Ω), (∀ i, a i ∈ B) ∧
      (∀ b, Lies S b → ∃ m : up j b ∈ B, φ ⟨_, m⟩ = b) ∧ (∀ n, ↑(s n) ⊆ Δ ∧ IsWeights S (s n) (e n)) ∧
      ∀ b : B, Tendsto (fun n => ∑ g ∈ s n, e n g * up (ρ g) b) atTop (𝓝 (up j (φ b))) := by
  obtain ⟨H, _, _, _, _, _, _, π, u, cont, onto, ker, off, normal⟩ := exists_normal_label ρ (fixed ▸ Products.out.rich.image j) a cS
  choose s c sub cells near using fun n : ℕ => exists_cells (onto.denseRange.dense_image cont dense) (Nat.one_div_pos_of_nat (n := n))
  have w n := (cells n).isWeights off
  have mul g h b : up (ρ (g * h)) b = up (ρ h) (up (ρ g) b) := Op.graph_inj.1 (by simp [Action.mul_apply])
  let B : Subring (Op Ω) := lying (Op Ω) S ⊓ ⨅ g ∈ π.ker, (up (ρ g)).toRingHom.eqLocus (.id _)
  have mem {b} : b ∈ B ↔ Lies S b ∧ ∀ g, π g = 1 → up (ρ g) b = b := by simp [B, Subring.mem_iInf]
  have key (b : B) : ∃ y, Tendsto (fun n => ∑ g ∈ s n, u (c n ⁻¹' {g}) * up (ρ g) b) atTop (𝓝 (up j y)) := by
    obtain ⟨o, fix⟩ := mem.1 b.2
    have o g := (up (ρ g)).lies_iff.2 o
    obtain ⟨F, f⟩ : ∃ F : H → Op Ω, ∀ g, F (π g) = up (ρ g) b := ⟨fun t => up (ρ (surjInv onto t)) b, fun g => by
      dsimp only; rw [← inv_mul_cancel_right (surjInv onto (π g)) g, mul, fix _ (by simp [surjInv_eq])]⟩
    have fc : Continuous F := (cont.isClosedMap.isQuotientMap cont onto).continuous_iff.2 <| continuous_iff_continuous_dist.2 <| by
      have := (continuous_iff_continuous_dist.1 (ρ.continuous b.1.graph)).div_const 2
      simp only [← graph_ofFEmb, Op.dist_graph_eq] at this
      simpa [f] using this
    have close {ε} (p : 0 < ε) : ∀ᶠ n in atTop, ∀ t, ‖up (ρ (c n t)) b - F t‖ ≤ ε := by
      obtain ⟨δ, q, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous fc) ε p
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const q).mono fun n l t => by
        rw [← f, ← dist_eq_norm]; exact (h ((near n t).trans l)).le
    obtain ⟨y, lim⟩ := cauchySeq_tendsto_of_complete (u := fun n => ∑ g ∈ s n, u (c n ⁻¹' {g}) * up (ρ g) b) <| Metric.cauchySeq_iff.2 fun ε p =>
      (eventually_atTop.1 (close (ε := ε / 4) (by positivity))).imp fun N h m x n y => (dist_eq_norm ..).trans_lt <|
        ((cells m).norm_sub_le (cells n) off o o fun t => by
          grw [norm_sub_le_norm_sub_add_norm_sub _ (F t), h m x, norm_sub_rev, h n y]; linarith).trans_lt (half_lt_self p)
    have inv g : up (ρ g) y = y := eq_of_forall_dist_le fun ε p =>
      le_of_tendsto ((((up (ρ g)).continuous.tendsto y).comp lim).dist lim) <| (close (half_pos p)).mono fun n h => by
        simp only [comp, dist_eq_norm, map_sum, map_mul, normal _ _ ((cells n).2 _), ← mul]
        refine IsCells.norm_sub_le (c := fun t => c n (t * (π g)⁻¹)) ⟨fun _ => (cells n).1 _, fun i => measurable_mul_const _ ((cells n).2 i)⟩
          (cells n) off (fun _ => o _) o (onto.forall.2 fun t => ?_)
        have : F (π t) = up (ρ g) (F (π t * (π g)⁻¹)) := by rw [← map_inv, ← map_mul, f, f, ← mul, inv_mul_cancel_right]
        grw [norm_sub_le_norm_sub_add_norm_sub _ (F (π t)), norm_sub_rev (F _), h (π t), this, mul, ← map_sub, OpHom.rank_map, h]; linarith
    obtain ⟨y, rfl⟩ := (range_graph_iff j).1 (fixed ▸ ρ.fixed_apply.2 fun g => by simpa using congrArg Op.graph (inv g))
    exact ⟨y, lim⟩
  choose φ lim using key
  have inj : Injective (up j) := (up j).injective
  have rat b (m : up j b ∈ B) (h : ∀ g, up (ρ g) (up j b) = up j b) : φ ⟨_, m⟩ = b :=
    inj (tendsto_nhds_unique (lim _) (by simp [h, ← sum_mul, (w _).sum]))
  have fix b g : up (ρ g) (up j b) = up j b := Op.graph_inj.1 (by
    simpa using ρ.fixed_apply.1 (show ρ.fixed (up j b).graph from fixed ▸ (range_graph_iff j).2 ⟨b, rfl⟩) g)
  refine ⟨B, .mk' ⟨⟨φ, inj (tendsto_nhds_unique (lim _) (by simp [(w _).sum]))⟩, fun x y => inj (tendsto_nhds_unique (lim _) ?_)⟩
    fun x y => inj (tendsto_nhds_unique (lim _) (by simpa [mul_add, sum_add_distrib] using (lim x).add (lim y))), s, _,
    fun i => mem.2 ⟨l i, ker i⟩, fun b o => ⟨mem.2 ⟨(up j).lies_iff.2 o, fun g _ => fix b g⟩, rat _ _ (fix b)⟩, fun n => ⟨sub n, w n⟩, lim⟩
  simpa [(w _).mul fun g => (up (ρ g)).lies_iff.2 (mem.1 x.2).1] using (lim x).mul (lim y)

theorem exists_rational_value (j : SitedFieldEmbedding k Ω) (fixed : ρ.fixed = j.range) (dense : Dense Δ) {a : I → Op Ω} (cS : S.Countable)
    (l : ∀ i, Lies S (a i)) {Z : Set (I → Op Ω)} (closed : IsClosed Z)
    (means : ∀ (s : Finset G) e, ↑s ⊆ Δ → IsWeights S s e → (fun i => ∑ g ∈ s, e g * up (ρ g) (a i)) ∈ Z) :
    ∃ b : I → Op k, (fun i => up j (b i)) ∈ Z := by
  obtain ⟨B, φ, s, e, m, -, w, lim⟩ := exists_direct_image ρ j fixed dense cS l
  exact ⟨fun i => φ ⟨_, m i⟩, closed.mem_of_tendsto (tendsto_pi_nhds.2 fun i => lim ⟨_, m i⟩) (.of_forall fun n => means _ _ (w n).1 (w n).2)⟩

end FormsAsCovers.Labels
