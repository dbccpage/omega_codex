import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.CompositumCharts

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Powers
open Grand.Variety (late ev od emb HasPoints Consts)
open scoped Pointwise Grand.Volume

section
variable {K F K' F' E : Type} [OpField K] [OpField F] [Consts K F] [HasPoints K F] [OpField K'] [OpField F'] [Consts K' F'] [HasPoints K' F'] [AddCommGroup E]
  [Module ℚ E] {d : ℕ} (A : Chart K F E d) (c : Change K F K' F') {Q : Val E → ℝ} {δ : ℝ}

theorem Chart.isNarrow_map {N} (h : IsNarrow (A.pads K) Q δ N) : IsNarrow ((A.map c).pads K') Q δ (c.hom '' N) := Eventually.mono h fun i => le_trans <| by
  rw [A.vol_map, A.pad_map (K := K), A.pad_map (K := K)]
  convert Variety.excess_image_le c.j.toRingHom c.hom.toRingHom c.const _ _ using 2
  exacts [(Variety.image_tens ..).symm, by simp only [Set.image_image]; exact Set.image_congr fun _ _ => (Variety.map_oddEmbedding c.hom _).symm]

theorem Chart.hasGrowth_map {n e C} (h : HasGrowth (A.pads K) Q n δ e C) : HasGrowth ((A.map c).pads K') Q n δ e C := Eventually.mono h fun i ⟨μ, o, R, m, l⟩ => by
  obtain ⟨R', e⟩ := exists_ray_image R c.hom (by positivity) c.excess
  refine ⟨μ, o, R', e ▸ A.isNarrow_map c m, le_trans ?_ l⟩
  rw [e, A.pad_map (K := K), ← Variety.image_tens]
  simpa using Variety.excess_image_le c.j.toRingHom c.hom.toRingHom c.const _ ∅

theorem exists_chart_of_receives {F₀ : Type} [OpField F₀] [Consts K F₀] [Consts F₀ F] {x : AddChar E F} (adjoins : Variety.Adjoins K F₀ x) {X : Variety K E d}
    [Consts F₀ X.F] {u : E → ℕ → F₀} (covers : X.Covers late u) (same : Receives F₀ x X.x) (even : IsEven X.toPads) : ∃ A : Chart K F E d, (∀ ψ, A.x ψ = x ψ) ∧
      A.numbers = X.numbers ∧ A.H = X.H ∧ (∀ {Q n δ e C}, HasGrowth X.toPads Q n δ e C → HasGrowth (A.pads K) Q n δ e C) ∧
      (∀ ψ, Tendsto (fun i => {x (-ψ) * emb F₀ F (u ψ i)}) late (A.variety.sections 0)) ∧
      (∀ {P : Set (E × F₀) → Prop} {i}, Shaped X.x P (X.base i) → Shaped x P (A.base i)) ∧
      ∀ {Q δ} {t : Set (E × F₀)}, IsNarrow X.toPads Q δ (term X.x '' t) → IsNarrow (A.pads K) Q δ (term x '' t) := by
  obtain ⟨h, onto, unit, old⟩ := same
  obtain ⟨i, back⟩ := Laurent.Generates.exists_factor (generates_of_dense denseRange_id) (.id _) h onto
  replace back (s) : i (h s) = s := h.injective (DFunLike.congr_fun back _)
  replace unit (ψ) : i (X.x ψ) = x ψ := by rw [← unit, back]
  replace old (s) : i (emb F₀ _ s) = emb _ _ s := by rw [← old, back]
  have terms (t : Set (E × F₀)) : i '' (term X.x '' t) = term x '' t := by simp [Set.image_image, term, unit, old]
  let c : Change K X.F K F := .same i fun a => by rw [← covers.adjoins.tower, old, adjoins.tower]
  refine ⟨(Chart.of X even).map c, unit, rfl, rfl, Chart.hasGrowth_map (.of X even) c, fun ψ => ?_, fun ⟨g, t, p, sub⟩ => ⟨g, t, p, ?_⟩,
    fun h => terms _ ▸ Chart.isNarrow_map (.of X even) c h⟩
  · refine ((((Chart.of X even).change c).tendsto_sections 0).comp (covers.quot ψ)).congr fun n => Set.image_singleton.trans (congrArg _ ?_)
    exact (map_mul i ..).trans (congrArg₂ _ (unit _) (old _))
  rw [← terms]
  rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
  exact ⟨_, sub ⟨s, m, rfl⟩, map_smul i g s⟩

theorem exists_le_sum_abs {ι : Type} [Fintype ι] (b : ι → E) (c : ι → ℚ) : ∃ r > 0, ∀ G : Val E, G (∑ i, c i • b i) ≤ r * ∑ i, |G (b i)| :=
  ⟨‖c‖ + 1, by positivity, fun G => by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    grw [Val.map_rat, le_abs_self (_ * G _), abs_mul, ← norm_le_pi_norm c i, ← Rat.norm_cast_real, Real.norm_eq_abs]; simp [add_mul]⟩

end

namespace Source
variable {d : ℕ} {W : Source d} {S : Set (Set W.Term)} {δ : ℝ}

theorem units_subtype (V : Submodule ℚ W.E) (ψ : V) : W.𝓚.units V.subtype.toAddMonoidHom ψ = W.𝓚.units (.id _) ψ.1 := by
  by_cases z : ψ = 0 <;> simp [Compositum.units, z]

theorem thinFor_zero {𝓣 : Smallness W.φ} {N} (h : 𝓣.TinySet δ N) : W.ThinFor 𝓣 δ ((0, ·) '' N) := ⟨h.finite.image _, .of_forall (W.𝓚.tinySet_zero _ h)⟩

@[simp] theorem term_zero (N : Set (Op W.Ω)) : term W.x '' ((0, ·) '' N) = emb _ W.F '' N := by simp [Set.image_image, term]

theorem thinFor_image (V : Submodule ℚ W.E) (𝓣 δ) (t : Set (V × Op W.Ω)) : W.ThinFor 𝓣 δ (Prod.map Subtype.val id '' t) ↔
    t.Finite ∧ ∀ᶠ n in late, 𝓣.TinySet δ ((fun p => ev (W.𝓚.units V.subtype.toAddMonoidHom p.1 n) * od p.2) '' t) := by
  simp only [ThinFor, Set.finite_image_iff (Subtype.val_injective.prodMap Function.injective_id).injOn, Set.image_image, units_subtype, Prod.map_fst, Prod.map_snd, id]

theorem adjoins (V : Submodule ℚ W.E) : Variety.Adjoins W.K (Op W.Ω) (W.x.compAddMonoidHom V.subtype.toAddMonoidHom) := ⟨W.scalars.adjoins.tower,
  Cover.Model.isFree_iff.2 fun _ _ _ inj => Cover.Model.isFree_iff.1 W.scalars.adjoins.free (Subtype.val_injective.comp inj)⟩

theorem eventually_thin [NeZero d] (V : Submodule ℚ W.E) [Module.Finite ℚ V] (pos : 0 < δ) (s : Finset V) : ∀ᶠ n in late, ∀ R, W.𝓚.smallness.TinySet (δ / 3) R →
    W.Thin δ (Prod.map Subtype.val id '' Set.image2 (fun ψ r => (ψ, ev (W.𝓚.units V.subtype.toAddMonoidHom (-ψ) n) * od r)) s R) := by
  obtain ⟨c, units, -, -, σ⟩ := W.𝓚.exists_sizes W.𝓢 W.dim (NeZero.pos d) V.subtype.toAddMonoidHom (W.scalars.scalar · ·.1) (adjoins V)
  obtain ⟨σ, tiny⟩ := σ _ (fun δ p => ⟨δ, p, fun _ => id⟩) fun δ p => ⟨δ, p, fun _ => id⟩
  obtain ⟨γ, assoc⟩ := Variety.exists_assoc
  refine (σ.cauchy (s.finite_toSet.image fun ψ => (ψ, c.u (-ψ))) (Set.forall_mem_image.2 fun _ _ => c.mono _) (div_pos pos three_pos)).mono fun i h R r =>
    (thinFor_image ..).2 ⟨s.finite_toSet.image2 _ r.finite, h.mono fun n h => ?_⟩
  rw [← tiny] at r ⊢
  rw [← units]
  refine σ.mono γ (σ.tens h r) ?_
  rintro _ ⟨_, ⟨ψ, a, z, b, rfl⟩, rfl⟩
  exact ⟨_, Variety.mul_mem_tens ⟨_, ⟨ψ, a, rfl⟩, rfl⟩ b, by simp [assoc, mul_assoc]⟩

theorem exists_piece_on [NeZero d] {V : Submodule ℚ W.E} [Module.Finite ℚ V] {H : W.J → Val V → ℝ} (poly : ∀ j, IsPolytope (H j)) (z : ∀ j, 0 ≤ H j)
    (absorbs : ∀ ψ, ∃ c > 0, ∀ G : Val V, G ψ ≤ c * (∑ j, H j) G) {P : ∀ j, Val (W.𝓕 j).E → ℝ} (p : ∀ j, IsPolytope (P j))
    (big : ∀ j, 0 < Volume.vol (W.𝓕 j).numbers (P j)) (push : ∀ j (G : Val _), H j (G.comp V.subtype.toAddMonoidHom) = lift j (P j) G)
    (pos : 0 < Volume.vol W.numbers (∑ j, lift j (P j))) (count : S.Countable) : ∃ A : W.Piece, A.V = V ∧ A.Narrows S := by
  have nonneg (j) : 0 ≤ P j := fun G => ((z j _).trans_eq (push j (G.comp (Pi.evalAddMonoidHom _ j)))).trans_eq 
    (congrArg (P j) (AddMonoidHom.ext fun _ => by simp))
  choose Y y bd using fun j => (W.𝓕 j).isUnits.exists_fills (W.𝓕 j).stable (p j) (nonneg j)
  have main := W.𝓚.exists_variety_on W.𝓢 W.dim (fun j => ⟨P j, p j, nonneg j, big j, Y j, y j, bd j⟩) (NeZero.pos d) V.subtype.toAddMonoidHom poly z
    absorbs push pos (x := W.x.compAddMonoidHom V.subtype.toAddMonoidHom) (W.scalars.scalar · ·.1) (adjoins V)
    (count.preimage (Set.image_injective.2 (Subtype.val_injective.prodMap Function.injective_id)))
    (good := fun m t => W.Thin (1 / (m + 1)) (Prod.map Subtype.val id '' t)) fun m => ⟨1 / (m + 1) / 3, by positivity, eventually_thin V (by positivity)⟩
  obtain ⟨X, num, sum, _, ⟨covers, same, even, shaped⟩, growth, narrow⟩ := main
  obtain ⟨A, unit, num', sum', growth', quot, shaped', narrow'⟩ := exists_chart_of_receives (adjoins V) covers same even
  refine ⟨⟨V, A, unit, num'.trans num, H, poly, z, sum'.trans sum, fun j => ⟨_, p j, big j, push j⟩,
    fun n _ q => (growth n _ q).imp fun _ => .imp fun _ h a z => growth' (h a z), fun m => quot ⟨_, m⟩, fun δ q => ?_⟩, rfl, fun ε q => ?_⟩
  · obtain ⟨m, l⟩ := exists_nat_one_div_lt q
    refine (shaped m).mono fun n h => ?_
    obtain ⟨g, t, ⟨f, k⟩, sub⟩ := shaped' h
    exact ⟨g, _, ⟨⟨f, k.mono fun _ => .mono l.le⟩, Set.forall_mem_image.2 fun p _ => p.1.2⟩, by rw [Set.image_image]; exact sub⟩
  refine (narrow ε q).imp fun δ => .imp_right fun h t m le a pos k => ?_
  obtain ⟨t, rfl⟩ : ∃ u : Set (V × Op W.Ω), Prod.map Subtype.val id '' u = t := Set.subset_range_iff_exists_image_eq.1 fun p m => ⟨(⟨_, le p m⟩, p.2), rfl⟩
  rw [Set.image_image]
  exact narrow' (h t m ((thinFor_image ..).1 k).1 a pos ((thinFor_image ..).1 k).2 (∑ j, (a j : ℝ) • H j)
    (.sum fun j _ => (poly j).ratCast_smul (pos j).le) (by simp only [weighted, Finset.sum_apply, Pi.smul_apply, push, implies_true]) (Compositum.exists_smul_le z pos))

theorem exists_piece [NeZero d] (s : Finset W.E) (count : S.Countable) : ∃ A : W.Piece, (∀ ψ ∈ s, ψ ∈ A.V) ∧ A.Narrows S := by
  classical
  choose t _ vertex using fun j => isPolytope_iff.1 (W.R j).polytope
  let T j := s.image (· j) ∪ t j
  obtain ⟨V, span⟩ : ∃ V : Submodule ℚ W.E, V = .span ℚ (.range fun i : Σ j, T j => Pi.single i.1 i.2.1) := ⟨_, rfl⟩
  have : Module.Finite ℚ V := span ▸ .span_of_finite _ (Set.finite_range _)
  let b (i : Σ j, T j) : V := ⟨Pi.single i.1 i.2.1, span ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  let P j (G : Val (W.𝓕 j).E) := ∑ ψ : T j, |G ψ|
  let H j (G : Val V) := ∑ ψ : T j, |G (b ⟨j, ψ⟩)|
  have p j : IsPolytope (P j) := by fun_prop
  have poly j : IsPolytope (H j) := by fun_prop
  have z j : 0 ≤ H j := fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have push j (G : Val _) : H j (G.comp V.subtype.toAddMonoidHom) = lift j (P j) G := rfl
  have le j : (W.R j).Q ≤ P j := fun G => by
    obtain ⟨ψ, m, e⟩ := vertex j G
    exact le_trans (e ▸ le_abs_self _) (Finset.single_le_sum (f := fun ψ : T j => |G ψ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨ψ, Finset.mem_union_right _ m⟩))
  have big j := (W.R j).big.trans_le (Volume.vol_mono _ (W.R j).polytope (p j) (le j))
  have absorbs (ψ) : ∃ c > 0, ∀ G : Val V, G ψ ≤ c * (∑ j, H j) G := by
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (span.le ψ.2)
    rw [← show ∑ i, c i • b i = ψ from Subtype.ext ((Submodule.coe_sum ..).trans e)]
    exact (exists_le_sum_abs b c).imp fun _ => .imp_right fun h G => (h G).trans_eq (by rw [Finset.sum_apply, Fintype.sum_sigma])
  have pos : 0 < Volume.vol W.numbers (∑ j, lift j (P j)) := (one_pos.trans_eq (W.𝓚.vol_ruler W.𝓢 W.dim).symm).trans_le
    (Volume.vol_mono _ (.sum fun j _ => isPolytope_lift (W.R j).polytope) (.sum fun j _ => isPolytope_lift (p j)) (Finset.sum_le_sum fun j _ _ => le j _))
  obtain ⟨A, e, h⟩ := exists_piece_on poly z absorbs p big push pos count
  exact ⟨A, fun ψ m => e.ge (Finset.univ_sum_single ψ ▸ sum_mem fun j _ => (b ⟨j, ψ j, Finset.mem_union_left _ (Finset.mem_image_of_mem (· j) m)⟩).2), h⟩

theorem Piece.exists_same [NeZero d] (A : W.Piece) (count : S.Countable) : ∃ B : W.Piece, B.V = A.V ∧ B.Narrows S := by
  choose P p big push using A.big
  have := A.chart.finite
  refine exists_piece_on A.polytope A.nonneg (A.sum ▸ A.chart.absorbs) p big push ?_ count
  have : 0 < Volume.vol A.chart.numbers A.chart.H := A.chart.variety.vol_pos.trans_eq (A.chart.vol_eq A.chart.polytope)
  rw [A.numbers, Vol.vol_comap _ _ A.chart.polytope] at this
  simpa only [A.sum, Finset.sum_apply, push, ← Finset.sum_fn] using this

namespace Piece.Narrows
variable {A : W.Piece} (h : A.Narrows S)
include h

theorem isNarrow {r : ℚ} (p : 0 < r) {ε : ℝ} (q : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ S, (∀ p ∈ t, p.1 ∈ A.V) → W.Thin δ t → IsNarrow (A.chart.pads W.K) ((r : ℝ) • A.chart.H) ε (term W.x '' t) := by
  obtain ⟨s, z, h⟩ := h ε q
  refine ((W.𝓚.finer_weigh (a := fun _ => r) fun _ => p).2.sets z).imp fun δ => .imp_right fun k t m l ⟨f, e⟩ => ?_
  rw [A.sum, Finset.smul_sum]
  exact h t m l (fun _ => r) (fun _ => p) ⟨f, e.mono fun _ => k⟩

theorem sections {U} (u : U ∈ A.chart.variety.sections 0) : ∃ δ > 0, ∀ t ∈ S, (∀ p ∈ t, p.1 ∈ A.V) → W.Thin δ t → term W.x '' t ∈ U := by
  by_contra! no
  choose t m l thin out using fun n : ℕ => no (1 / (n + 1)) (by positivity)
  refine ((tendsto_of_isNarrow (X := A.chart.pads W.K) (N := (term W.x '' t ·)) (fun n => (thin n).1.image _) fun r p ε q => ?_).eventually_mem u).exists.elim out
  obtain ⟨δ, z, k⟩ := h.isNarrow p q
  exact ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z).filter_mono Nat.hyperfilter_le_atTop).mono fun n e =>
    k _ (m n) (l n) ⟨(thin n).1, (thin n).2.mono fun _ => .mono e⟩

theorem of_factor {j} {N : Finset (Op (W.𝓕 j).F)} (m : (0, ·) '' (W.𝓚.op j '' N) ∈ S) {ε : ℝ} (q : 0 < ε) :
    ∃ b, ∀ a : W.J → ℚ, (∀ j, 0 < a j) → b ≤ a j → IsNarrow (A.chart.pads W.K) (∑ j, (a j : ℝ) • A.H j) ε (emb _ W.F '' (W.𝓚.op j '' N)) :=
  let ⟨_, z, h⟩ := h ε q
  (W.𝓚.eventually_tinySet j N z).imp fun _ k a p l => term_zero (W := W) _ ▸ h _ m (Set.forall_mem_image.2 fun _ _ => zero_mem _) a p (thinFor_zero (k p l))

theorem isRatio {j} {N : Finset (Op (W.𝓕 j).F)} (m : (0, ·) '' (W.𝓚.op j '' N) ∈ S) : IsRatio (A.chart.pads W.K) (emb _ W.F '' (W.𝓚.op j '' N)) :=
  isRatio_of_narrow A.chart.variety (Set.toFinite _) fun _ q => let ⟨b, h⟩ := h.of_factor m q
    ⟨max b 1, by positivity, by simpa only [A.sum, Finset.smul_sum] using h (fun _ => max b 1) (fun _ => by positivity) (le_max_left ..)⟩

end Piece.Narrows
end Source
end FormsAsCovers.Summit
