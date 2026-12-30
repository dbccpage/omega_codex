import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.GradedLayers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.CellOfPiece

noncomputable section

namespace FormsAsCovers.Summit.Prime.Banded
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Residues Lin.Sub MeasureTheory Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
open scoped NNReal

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor L] [Complete L] [Products L] {k : SubField Ω} [Exact k] {Z G : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [Group G] [TopologicalSpace G] [MulAction G Z] {B : Banded k Z G} {r ε : ℝ} {m : ℕ}
variable {ρ : B.ring →+* Op L} {X Y W : L.Sub Unit} {ℓ ℓ' : Measure Z}

def head (ρ : B.ring →+* Op L) (t : ℝ≥0) : L.Sub Unit := limUnder (B.eqs t) (ρ · |>.ker)

theorem excess_ker_mul_le (a b : Op L) : exc (a * b).ker b.ker ≤ 1 - ‖a‖ := by
  rw [← pre_bot (a := b), ← Stable.exc_img_eq_exc_pre, excess_bot₂, ← Op.rk_ker]; exact rk_mono (img_le_iff.2 fun _ => by simp)

theorem excess_img_img (a : Op L) : exc (img a X) (img a Y) = exc X (a.ker ⊔ Y) := by
  rw [Stable.exc_img_eq_exc_pre]
  refine congrArg _ (le_antisymm (fun v m => ?_) (sup_le (img_le_iff.1 ((img_le_iff.2 pre_bot.ge).trans bot_le)) (img_le_iff.1 le_rfl)))
  obtain ⟨w, n, e⟩ := mem_img.1 (mem_pre.1 m)
  exact Lin.Sub.mem_sup.2 ⟨_, by simp [e], _, n, sub_add_cancel ..⟩

theorem frequently_commute₃ (t) (x y z : B.ring) : ∃ᶠ u in B.eqs t, Commute u x ∧ Commute u y ∧ Commute u z := by
  choose g h using fun u : B.ring => exists_apart_copy u.1 (x.1, y.1, z.1)
  simp only [apart_prod] at h
  exact (tendsto_smul_localEquations g).frequently (.of_forall fun u => ⟨Subtype.ext (h u).1.commute, Subtype.ext (h u).2.1.commute, Subtype.ext (h u).2.2.commute⟩)

namespace Below
variable (h : B.Below r m (‖ρ ·‖))
include h

theorem excess_ker_le_mul_integral {a u : B.ring} (unit : IsUnit u.1) (c : Commute a u) : exc (ρ u).ker (ρ a).ker ≤ r * integral B.μ (B.miss a u) := by
  obtain ⟨j, e, -⟩ := exists_solution a unit
  obtain ⟨d, q⟩ := (isColon a unit).dvd ⟨a, c⟩
  have : a = j * d := Subtype.ext (unit.mul_left_cancel congr($(show u * a = u * (j * d) by rw [← mul_assoc, ← e, mul_assoc, ← q, c.eq]).1))
  refine le_trans (excess_mono₃ ?_ fun v => ?_) ((excess_ker_mul_le _ (ρ d)).trans (h.corank_le (colon a u)))
  exacts [by rw [← map_mul, ← q], by simp +contextual [this]]

theorem eventually_ker (t) (p : 0 < ε) : ∀ᶠ u in B.eqs t ×ˢ B.eqs t, ∀ a, exc (img (ρ a) (ρ u.1).ker) (ρ u.2).ker ≤ ε := by
  have r0 := zero_le_one.trans h.one_le
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (6 * r)
  lift δ to ℝ≥0 using q.le
  obtain ⟨P, thin, Q, late, near⟩ := eventually_prod_iff.1 <| ((tendsto_localEquations_mul tendsto_fst (tendsto_fst.comp tendsto_snd)).prodMk (tendsto_snd.comp tendsto_snd)).eventually
    (add_comm t δ ▸ eventually_miss (B := B) (δ := δ) t q q)
  obtain ⟨S, late, sub⟩ := eventually_prod_self_iff'.1 late
  have key {u v} (x : u ∈ S) (y : v ∈ S) (c : Commute u v) (unit : IsUnit v.1) : exc (ρ v).ker (ρ u).ker ≤ 3 * r * δ := by
    obtain ⟨w, ⟨d, -⟩, i, gen⟩ := ((frequently_commute₃ δ v v v).and_eventually (thin.and (eventually_generates m q))).exists
    have a : _ ≤ r * (2 * δ) := (h w).2.trans (by gcongr; linarith [(Box.generates_one.1 gen).2, div_le_self δ.coe_nonneg (show 1 ≤ (m + 1 : ℝ) by simp)])
    grw [excess_triangle₄ _ (ρ (w * u)).ker, h.excess_ker_le_mul_integral unit (d.mul_left c), show integral B.μ (B.miss (w * u) v) ≤ δ by simpa using near i (sub u x v y) 1, map_mul, excess_ker_mul_le]
    linarith
  filter_upwards [(eventually_unit.and late).prod_mk late] with ⟨u, v⟩ ⟨⟨unit, x⟩, y⟩ a
  obtain ⟨w, ⟨c, d, e⟩, inv, z⟩ := ((frequently_commute₃ t u v a).and_eventually (eventually_unit.and late)).exists
  grw [excess_triangle₄ _ (img (ρ a) (ρ w).ker), Stable.exc_img_img_le, key z x c unit, show img (ρ a) (ρ w).ker ≤ _ from keeps_ker.2 ⟨_, e.map ρ⟩, key y z d.symm inv]; linarith

theorem tendsto_head (t) : Tendsto (ρ · |>.ker) (B.eqs t) (𝓝 (head ρ t)) := tendsto_nhds_limUnder <| cauchy_map_iff_exists_tendsto.1 <| cauchy_map_iff'.2 <|
  Metric.uniformity_basis_dist_le.tendsto_right_iff.2 fun ε p => by
    have := h.eventually_ker t (half_pos p)
    filter_upwards [this, tendsto_prod_swap.eventually this] with u a b
    simpa [dist_eq_excess_add_excess] using add_le_add (a 1) (b 1)

theorem keeps_head (a t) : Keeps (ρ a) (head ρ t) := excess_eq_zero₂.1 <| (exc_nonneg ..).antisymm' <| le_of_forall_gt_imp_ge_of_dense fun _ p =>
  le_of_tendsto (tendsto_excess₂ (((LipschitzWith.mk_one (dist_img_le (ρ a))).continuous.tendsto _).comp ((h.tendsto_head t).comp tendsto_fst)) ((h.tendsto_head t).comp tendsto_snd)) <|
    (h.eventually_ker t p).mono fun _ l => l a

theorem head_le (s t) : head ρ t ≤ head ρ (t + s) := le_of_tendsto_of_tendsto' ((h.tendsto_head t).comp (tendsto_snd (f := B.eqs s)))
  (add_comm s t ▸ (h.tendsto_head _).comp (tendsto_localEquations_mul tendsto_fst tendsto_snd)) fun _ _ => by simp +contextual

theorem excess_img_top_eq_rankAt (z s t) : exc (img (ρ z) ⊤) (head ρ t ⊔ tail ρ s) = rankAt ρ t s z := by
  rw [rankAt, add_comm]
  refine tendsto_nhds_unique_of_frequently_eq (tendsto_excess₂ tendsto_const_nhds ((h.tendsto_head t).sup_nhds tendsto_const_nhds))
    (tendsto_excess₂ (h.tendsto_img _ t) (h.tendsto_shift s t)) ((frequently_commute z).mono fun u c => ?_)
  rw [← excess_img_img, ← img_mul, (c.map ρ).eq, img_mul, img_top]

end Below

variable (B) in
structure IsPart (N : B.ring → ℝ) (ℓ : Measure Z) : Prop where
  finite : IsFiniteMeasure ℓ
  mass : ℓ.real .univ = N 1
  le (x) : integral ℓ (‖B.res · x‖) ≤ N x

open Classical in
variable (B) in
def part (N : B.ring → ℝ) : Measure Z := if h : ∃ ℓ, B.IsPart N ℓ then h.choose else 0

instance (N) : IsFiniteMeasure (B.part N) := by unfold part; split_ifs with h; exacts [h.choose_spec.1, inferInstance]

namespace Rep
variable (M : B.Rep L)

def IsSub (X : L.Sub Unit) : Prop := On (.range odd) X ∧ ∀ a, Keeps (M.ρ a) X

abbrev between (X Y : L.Sub Unit) : Measure Z := B.part fun x => exc (img (M.ρ x) Y) X

abbrev layer (t δ : ℝ≥0) : Measure Z := M.between (tail M.ρ (t + δ)) (tail M.ρ t)

variable {M}

theorem IsSub.bot : M.IsSub ⊥ := ⟨by in_class, by simp [Keeps]⟩
theorem IsSub.top : M.IsSub ⊤ := ⟨by in_class, by simp [Keeps]⟩
theorem IsSub.sup : M.IsSub X → M.IsSub Y → M.IsSub (X ⊔ Y) | ⟨_, p⟩, ⟨_, q⟩ => ⟨by in_class, fun a => (p a).sup (q a)⟩

theorem IsSub.exists_rep (x : M.IsSub X) (y : M.IsSub Y) (le : X ≤ Y) (pos : 0 < exc Y X) : ∃ N : B.Rep L, ∀ a, exc (img (M.ρ a) Y) X = exc Y X * ‖N.ρ a‖ := by
  obtain ⟨U, u, -, h⟩ := exists_rescaled (by simpa using x.1) (by simpa using y.1) Set.countable_empty le pos
  obtain ⟨J, K, off, -, turn⟩ := exists_hiding u
  have copy (a : Op Ω) : ∃ g : Laurent.Sym, shift J a = g • a :=
    let ⟨_, _, c, l⟩ := (Nominal.lies a).exists_countable; (exists_extension c J.injective.injOn).imp fun _ => shift_eq l
  let φ : B.ring →+* B.ring := (shift J).restrict _ _ fun a m => let ⟨g, e⟩ := copy a; Set.mem_of_eq_of_mem e (g • (⟨a, m⟩ : B.ring)).2
  obtain ⟨ρ, rank, -, -, smul⟩ := h (M.ρ.comp φ) fun a =>
    ⟨(M.lies (x := φ a) (lies_coe.1 (lies_shift (Nominal.lies a.1)))).mono (by rintro _ (⟨s, rfl⟩ | ⟨_, ⟨s, -, rfl⟩, rfl⟩) <;> simp [off]), x.2 _, y.2 _⟩
  refine ⟨⟨(shift K).comp ρ, fun g a => (congrArg _ (smul _ a _ (fun s m => g.viaEmbedding_apply_of_notMem J s fun ⟨t, e⟩ => off t (e ▸ m))
    (.trans (congrArg M.ρ (show φ (g • a) = g.viaEmbedding J • φ a from Subtype.ext (smul_shift (g.viaEmbedding_apply J)).symm)) (M.smul _ (φ a))))).trans (smul_shift (turn g)).symm⟩, fun a => ?_⟩
  obtain ⟨g, e⟩ := copy a
  have fix {X} (x : M.IsSub X) : perm (spare g) X = X := On.fixed x.1 (by simp)
  rw [← (perm (spare g)).excess_hom_eq, ← img_smul, fix x, fix y, ← M.smul, ← show φ a = g • a from Subtype.ext e]; simpa using rank a

end Rep

namespace Below
variable {M : B.Rep L} (h : B.Below r m (‖M.ρ ·‖))
include h

theorem isSub_tail (t) : M.IsSub (tail M.ρ t) := ⟨h.lies_tail t, (h.keeps · t)⟩

theorem isSub_head (t) : M.IsSub (head M.ρ t) := ⟨by
  simpa using (on_even_iff (X := head M.ρ t) Set.countable_empty).2 fun g _ => tendsto_nhds_unique
    ((((perm (spare g)).isometry.continuous.tendsto _).comp (h.tendsto_head t)).congr fun u => by simp [M.smul]) ((h.tendsto_head t).comp (tendsto_smul_localEquations fun _ => g)), (h.keeps_head · t)⟩

theorem isPart_iff (x : M.IsSub X) (y : M.IsSub Y) (le : X ≤ Y) : B.IsPart (fun a => exc (img (M.ρ a) Y) X) ℓ ↔ ℓ = M.between X Y := by
  suffices k : ∃! ℓ, B.IsPart (fun a => exc (img (M.ρ a) Y) X) ℓ by rw [Rep.between, part, dite_eq_left k.exists]; exact ⟨(k.unique · k.exists.choose_spec), (· ▸ k.exists.choose_spec)⟩
  obtain z | pos := (exc_nonneg Y X).eq_or_lt
  · exact ⟨0, ⟨inferInstance, by simpa, by simp [exc_nonneg]⟩, fun ℓ ⟨_, e, _⟩ => by simpa [← z, measureReal_eq_zero_iff] using e⟩
  obtain ⟨N, e⟩ := x.exists_rep y le pos
  have low : B.Below ((exc Y X)⁻¹ * r) m (‖N.ρ ·‖) := fun a => by
    simp only [mul_assoc, le_inv_mul_iff₀ pos]; rw [mul_one_sub (exc Y X), ← e, excess_of_ge₂ le]
    exact ⟨((excess_le_rk₂ ..).trans (rk_mono img_le_range)).trans (h a).1, by
      linarith [(h a).2, rk_le_rk_add_excess (img (M.ρ a) Y) X, Stable.rk_img (M.ρ a) Y, rk_mono (inf_le_right (a := Y) (b := (M.ρ a).ker)), Op.rk_ker (x := M.ρ a)]⟩
  simp only [e]; clear e
  lift exc Y X to ℝ≥0 using pos.le with c
  refine ⟨c • B.length (‖N.ρ ·‖), ⟨inferInstance, by simp, fun a => by simpa [NNReal.smul_def] using mul_le_mul_of_nonneg_left (low.isLength.le a) pos.le⟩, fun ℓ ⟨_, e, l⟩ => ?_⟩
  have ne : c ≠ 0 := (NNReal.coe_pos.1 pos).ne'
  rw [low.isLength.unique low (ℓ' := c⁻¹ • ℓ) ⟨isProbabilityMeasure_iff_real.2 (by simp [e, ne]), fun a => by simpa [NNReal.smul_def, inv_mul_le_iff₀ pos] using l a⟩, smul_inv_smul₀ ne]

theorem isPart (x : M.IsSub X) (y : M.IsSub Y) (le : X ≤ Y) : B.IsPart (fun a => exc (img (M.ρ a) Y) X) (M.between X Y) := (h.isPart_iff x y le).2 rfl

theorem between_add (x : M.IsSub X) (y : M.IsSub Y) (w : M.IsSub W) (p : X ≤ Y) (q : Y ≤ W) : M.between X Y + M.between Y W = M.between X W :=
  (h.isPart_iff x w (p.trans q)).1 ⟨inferInstance, by simp [measureReal_add_apply, (h.isPart x y p).2, (h.isPart y w q).2, excess_of_ge₂, p, q, p.trans q], fun a => by
    rw [integral_add_measure (by fun_prop) (by fun_prop)]; linarith [(h.isPart x y p).3 a, (h.isPart y w q).3 a, excess_img_add_le (y.2 a) p q]⟩

theorem isPart_layer (t δ) : B.IsPart (rankAt M.ρ t δ) (M.layer t δ) := h.isPart (h.isSub_tail _) (h.isSub_tail _) (h.anti le_self_add)

theorem layer_eq (t δ) : M.between (head M.ρ t ⊔ tail M.ρ δ) ⊤ = M.layer t δ := by simp only [Rep.layer, Rep.between, h.excess_img_top_eq_rankAt, rankAt]

theorem exists_drop (t s δ) : ∃ ν : Measure Z, IsFiniteMeasure ν ∧ ν + M.layer (t + s) δ = M.layer t δ := by
  simp only [← h.layer_eq]
  exact ⟨_, inferInstance, h.between_add ((h.isSub_head _).sup (h.isSub_tail _)) ((h.isSub_head _).sup (h.isSub_tail _)) .top (sup_le_sup_right (h.head_le s t) _) le_top⟩

theorem between_top : M.between ⊥ ⊤ = B.length (‖M.ρ ·‖) := ((h.isPart_iff .bot .top bot_le).1 ⟨inferInstance, by simp, by simpa using h.isLength.le⟩).symm

theorem layer_le (t δ) : M.layer t δ ≤ r.toNNReal • B.μ := by
  refine le_trans ?_ (h.isLength.le_smul h)
  rw [← h.between_top, ← h.between_add .bot (h.isSub_tail t) .top bot_le le_top, ← h.between_add .bot (h.isSub_tail (t + δ)) (h.isSub_tail t) bot_le (h.anti le_self_add)]
  exact Measure.le_add_right (Measure.le_add_left le_rfl)

theorem between_head (t δ) : M.between (head M.ρ t) (head M.ρ (t + δ)) = M.layer t δ := by
  have e t : M.between (head M.ρ t) ⊤ = M.between ⊥ (tail M.ρ t) := by simpa only [Rep.layer, h.tail_last le_rfl, h.tail_last le_add_self, sup_bot_eq] using h.layer_eq t (m + 1)
  have := h.between_add (h.isSub_head _) (h.isSub_head _) .top (h.head_le δ t) le_top
  rwa [e, e, ← h.between_add .bot (h.isSub_tail (t + δ)) (h.isSub_tail t) bot_le (h.anti le_self_add), add_comm, Measure.add_right_inj] at this

end Below
end FormsAsCovers.Summit.Prime.Banded
