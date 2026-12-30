import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.RoundBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.Twists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.UniformFamilyLetters
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.FixedMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.BaseEnlargement

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Diagonal.Seeds Diagonal.True
open Grand.Variety (emb late iteratedPairUltrafilter)
open scoped Grand.Volume

variable {P P₀ : Type} [Divisors P] [Divisors P₀] {d d₀ n : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull : (P₀ → ℝ) → P → ℝ}

abbrev termsIn (S : Subring X.F) : Set X.self.Fn := mk₂ '' {z | ∀ p, z p ∈ S}

theorem up_mem_termsIn (f : X₀.Hom X pull) {S : Set X.F} (const : ∀ a, emb X.k X.F a ∈ field S)
    (pads : ∀ m, ∀ᶠ i in late, ∀ D, f.change.hom '' (X₀.chart m).variety.pad D i ⊆ field S) {u s} (c : IsConvex u) (m : s ∈ Diagonal.secs X₀ u) : f.up s ∈ termsIn (field S) := by
  obtain ⟨z, rfl⟩ := mk₂_surjective s
  replace c : IsConvex (u ⊔ 0) := Divisors.sup_mem c (Divisors.unit_mem (zero_mem _))
  have lim := Summit.Model.systems_union ((Diagonal.mk_mem_secs_iff_tendsto (X := X₀) (z := 1) c).1 (by rw [map_one]; exact Diagonal.one_mem_secs_of_nonneg le_sup_right)) ((Diagonal.mk_mem_secs_iff_tendsto c).1 (Diagonal.sections_mono₂ le_sup_left m))
  obtain ⟨⟨Q, q⟩, T, t⟩ := And.intro (X₀.exists_near c) (X₀.exists_near X₀.isConvex_first)
  obtain ⟨a, near⟩ := Diagonal.LatticeTranslates.exists_diagonal (p := fun ε p (a : field S) => ‖f.change.hom (z p) - a‖ ≤ ε) (fun l _ _ => l.trans') fun ε pos =>
    (lim.eventually (Far.Halves.eventually_under q t X₀.vol_first (div_pos pos three_pos))).mono fun p h => by
      obtain ⟨i, h, sub⟩ := (h.and (show ∀ᶠ i : ℕ × ℕ in iteratedPairUltrafilter, ∀ D, f.change.hom '' (X₀.chart i.1).variety.pad D i.2 ⊆ field S from Eventually.of_forall (f := late.1) pads)).exists
      replace h := (h.map (K := X.k) f.change.hom.toRingHom fun a => ⟨_, (f.change.const a).symm⟩).right (under_of_span ((sub _).trans Submodule.subset_span))
      obtain ⟨y, small, k⟩ := Under.exists_near (N := {f.change.hom (z p)}) const (by simpa only [singleton_union, image_insert_eq, image_singleton, Pi.one_apply, map_one] using! h)
      obtain ⟨b, m, dvd⟩ := k _ rfl
      exact ⟨⟨b, m⟩, (norm_le_of_dvd dvd).trans (by linarith)⟩
  exact ⟨(a ·), (a · |>.2), .symm ((twice_mk ..).trans (mk₂_eq_iff.2 (Metric.nhds_basis_closedBall.tendsto_right_iff.2 (by simpa using near))))⟩

namespace Data
variable {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n} (D : Data X c)

abbrev lower : Subring D.slow.F := field (D.outline.low ∪ range (emb D.footed.ready.B.Ω D.slower.model.F))

def exact (E : P → ℝ) : Set D.slow.self.Fn := D.slow.self.secs E ∩ termsIn D.lower

theorem const_mem (a) : emb D.slow.k D.slow.F a ∈ D.lower := subset_field _ (.inr (D.footed.ready.B.const ⟨a, rfl⟩))

theorem up_mem {u s E} (cv : IsConvex u) (m : s ∈ D.footed.model.self.secs u) (le : D.footed.pull u ≤ E) : D.footed.map.up s ∈ D.exact E :=
  ⟨Summit.Model.Over.IsCleared.sections_le_of_le le (D.footed.map.up_exact m), up_mem_termsIn D.footed.map D.const_mem D.pads cv (let ⟨_, i, e⟩ := m; e ▸ Diagonal.PartialClassEmbedding.fn_mem i)⟩

theorem label_exact (g) {E} : ∀ s ∈ D.exact E, twice (D.label g) s = s := by
  rintro _ ⟨-, z, m, rfl⟩; exact (twice_mk ..).trans (congrArg _ (funext fun p => D.label_base g _ (D.lower_le (m p))))

theorem isBase {ι : Type} {E : ι → P → ℝ} {h : ι → (convex P).Convex} (mem : ∀ i, E i ∈ Icc 0 (h i).1) : Compare.IsBase E h D.exact where
  const a := ⟨Summit.Model.Over.emb_const_mem_sections a, by obtain ⟨z, rfl⟩ := mk₂_surjective a; exact ⟨_, (D.const_mem <| z ·), (twice_mk ..).symm⟩⟩
  copy γ E := by
    rintro _ ⟨k, z, m, rfl⟩
    refine ⟨let ⟨s, i, e⟩ := k; ⟨γ • s, D.slow.self.hasSwaps.copy γ i, e ▸ (UltraPower.smul_mk ..).symm⟩, (γ • z ·), fun p => copy_mem_field ?_ γ (m p), by simp only [mk₂_apply, UltraPower.smul_mk]⟩
    rintro g a (m | ⟨a, rfl⟩); exacts [.inl (((D.outline.light a m).1 g).symm ▸ m), .inr ⟨g • a, map_smul ..⟩]
  mul := by
    rintro _ _ _ _ ⟨⟨s, i, e⟩, z, m, rfl⟩ ⟨⟨t, j, f⟩, w, k, rfl⟩
    exact ⟨⟨s * t, D.slow.self.all.mul i j, e ▸ f ▸ map_mul D.slow.self.fn ..⟩, z * w, fun p => mul_mem (m p) (k p), map_mul ..⟩
  mono _ _ l := inter_subset_inter_left _ (Summit.Model.Over.IsCleared.sections_le_of_le l)
  le m := m.1
  mem := mem

variable [NeZero d] {z : D.footed.Q → ℝ}

theorem isToric (cv : IsConvex z) : Compare.IsToric D.exact (D.footed.pull z) :=
  Compare.isToric D.footed.map cv fun e p _ m => D.up_mem (Divisors.smul_mem p.le cv) m (D.footed.map.pull_linear z z e).2.le

theorem areCleared (cv : IsConvex z) (m : D.footed.pull z ∈ D.bases) :
    Compare.AreCleared D.exact (D.footed.pull z) fun e => .map D.footed.map.change.hom ((D.footed.model.self.nearby (e • z)).comap D.footed.model.self.embed) := fun e e0 ε pos => by
  obtain ⟨t, le, t0⟩ := ((eventually_le m ⟨_, D.footed.model.isConvex_first, rfl⟩).and (eventually_ge_atTop 2)).exists
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt pos t
  have first := Divisors.smul_mem p.le D.footed.model.isConvex_first
  replace le : D.footed.pull (δ • D.footed.model.first) ≤ ε • D.footed.pull z := (D.footed.map.pull_linear _ z δ).2.trans_le
    ((smul_le_smul_of_nonneg_left le p.le).trans ((mul_smul ..).ge.trans (smul_le_smul_of_nonneg_right (by linarith) (nonneg m))))
  refine eventually_map.2 (Eventually.mono (tendsto_comap ((Summit.Model.Over.hasBasis_nearby _).mem_of_mem p)) fun s ⟨τ, a, b, i, large, near⟩ => ?_)
  obtain ⟨k, tiny, σ, eq⟩ := Summit.Free.exists_unit τ
  refine ⟨_, D.up_mem first ⟨σ, eq ▸ add_mem a (D.footed.model.self.sec_le (smul_nonneg p.le D.footed.model.first_nonneg) (Summit.Free.const_mem _ k)), rfl⟩ le,
    _, D.up_mem (Divisors.add_mem (Divisors.smul_mem e0 cv) first) ⟨b, i, rfl⟩ ?_, (σ.isUnit.map D.footed.model.self.fn).map _, ?_⟩
  · rw [(D.footed.map.pull_linear _ _ 0).1, add_smul]; exact add_le_add (D.footed.map.pull_linear z z e).2.le le
  rw [← show D.footed.map.up (D.footed.model.self.embed s) = D.slow.self.embed (D.footed.map.change.hom s) from twice_mk D.footed.map.change.hom fun _ => s, ← map_mul, ← map_sub, OpHom.rank_map]
  change ‖_ * D.footed.model.self.fn σ - D.footed.model.self.fn b‖ < _
  grw [eq, map_add, mul_add, add_sub_right_comm, norm_add_le, near, OpField.rank_mul_le_right, Summit.Model.Over.fn_const, OpHom.rank_map, tiny]; nlinarith

omit [NeZero d] in
theorem hasVertices {U} (L : Compare.Level D.slow D.footed.pull U) (m : L.Z.1 ∈ D.bases) (inner : D.footed.IsInner L.Z) : Robustness.Exact.HasVertices D.footed.map L := by
  refine ⟨nonneg m, m.1.convex, fun ε pos => ?_⟩
  obtain ⟨⟨a, large, one⟩, M, M0, top⟩ := And.intro ((eventually_le m D.footed.comes_size).and (eventually_ge_atTop 1)).exists (IsConvex.isDivisor m.1.convex).exists_le
  obtain ⟨δ, z, small⟩ := exists_pos_mul_lt (lt_min pos one_pos) (a * M + a)
  obtain ⟨l₁, l₂⟩ := lt_min_iff.1 small
  obtain ⟨v, charted, near⟩ := (inner.smul (t := 1 - a * δ) (by linarith [show 0 ≤ a * M * δ by positivity])).near δ z
  simp only [Pi.smul_apply, smul_eq_mul] at near
  obtain ⟨k, _, ⟨s, ne, rfl⟩, e⟩ := charted.exists
  refine ⟨k, s, ne, fun ψ i q => ?_, fun p => ?_⟩
  · obtain ⟨p, lies⟩ := D.footed.onto q
    have : D.footed.model.val k q ψ ≤ v p := ((congrFun (D.footed.map.val k ψ) p).trans (lies _)).ge.trans ((Finset.le_sup' ((D.slow.val k p).comp (D.footed.map.exp k)) i).trans (e p).le)
    rw [← lies L.z, ← L.base]; linarith [(near p).1, mul_le_mul_of_nonneg_left (show D.footed.size p ≤ a * L.Z.1 p from large p) z.le]
  obtain ⟨ψ, i, max⟩ := s.exists_mem_eq_sup' ne ((D.slow.val k p).comp (D.footed.map.exp k))
  refine ⟨ψ, i, (congrArg (_ - ·) (max.symm.trans (e p))).trans_le ?_⟩
  have w := D.slow.weak_pos p
  have : a * δ * L.Z.1 p ≤ a * δ * (M * D.slow.weak p) := by grw [le_of_abs_le (top p), D.slow.le_weak p]
  linarith [(near p).2, mul_le_mul_of_nonneg_right l₁.le w.le, mul_le_mul_of_nonneg_right one (mul_pos z w).le]

theorem lower_rest : D.lower ≤ field (D.outline.gens ()) := field_le (isSub_field _) <| by
  rintro b (m | m)
  · obtain ⟨_, z, _, i, rfl⟩ := (D.outline.light b m).2
    exact Subring.mul_mem _ (subset_field _ (.inr ⟨_, z _, rfl⟩)) (subset_field _ (.inl (.inl i)))
  exact subset_field _ (.inl (.inl (D.footed.ready.B.le m)))

theorem turns : ∃ S, Nonempty (Compare.Turns (X := D.slow) S (D.outline.shape.rest ())) ∧ ∀ E, D.exact E ⊆ S :=
  ⟨_, D.outline.nonempty_turns D.footed.ready.plain (), fun _ _ ⟨_, z, h, e⟩ => ⟨z, (D.lower_rest <| h ·), e⟩⟩

end Data
end FormsAsCovers.Summit.Robustness.Whole
