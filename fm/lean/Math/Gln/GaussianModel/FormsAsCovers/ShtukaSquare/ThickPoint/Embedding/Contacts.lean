import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Embedding.ContactLimits
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Embedding.CountableBounds

noncomputable section

namespace FormsAsCovers.Blur.Thick.Embed
open Grand GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology
open GaussianFoundations hiding red
open QuaternionForms hiding red ulim
open FormsAsCovers.Blur.Contact (red value)
open FormsAsCovers.Blur.True (ground)
open FormsAsCovers.Blur.Dense (SquareField)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {β : Set (Diagonal.Label n)} {μ : Law L n} {𝓖 : Setting L n} {δ : ℝ}

local notation "𝕊" => Sht (matrices L) n
local notation "𝔽" => Op (Sht (matrices L) n)

theorem bdd_rks (θ) (f : ∀ z : Touch L n, z.E) : Bdd fun z => rks θ (f z) := .of_mem fun _ => ⟨rks_nonneg .., rks_le_one ..⟩

variable (sharp : μ.IsSharp 𝓖)
include sharp

theorem exists_le_mean (a c : 𝔽) (p : 0 < δ) :
    ∃ θ > 0, ‖OpHom.ofFEmb (SquareField.fst L n) a * OpHom.ofFEmb (SquareField.snd L n) c‖ - δ ≤ μ.mean fun z => rks θ (value z.y a * value z.x c) := by
  let _ : Variety.Consts (Op (ground 𝓖).k.lin) (Op (SquareField L n)) := ⟨(OpHom.ofFEmb (SquareField.snd L n)).comp (Variety.emb _ 𝔽)⟩
  have : Variety.Serves (Op (ground 𝓖).k.lin) (Op (SquareField L n)) := FormsAsCovers.Blur.True.serves_sq
  obtain ⟨k, small, unit⟩ := Variety.exists_isUnit_add (Op (ground 𝓖).k.lin) (OpHom.ofFEmb (SquareField.fst L n) a * OpHom.ofFEmb (SquareField.snd L n) c)
  obtain ⟨η, q, h⟩ := sharp δ p
  obtain ⟨θ, pos, X, A, r, o, sub, tiny⟩ := ((eventually_gt_atTop 0).and
    (tendsto_inv_atTop_nhdsGT_zero.eventually (FormsAsCovers.Blur.True.eventually_tinySet_flow ((ground 𝓖).fibre 𝓖) () a q))).exists
  have low := h θ pos (Fin 2) ![a, 1] ![c, Variety.emb _ _ k] ⟨X, A, r, o, Set.image_subset_iff.2 (Set.range_subset_iff.2 (Fin.forall_fin_two.2 ⟨sub (by
    exact congrArg (flow θ⁻¹) (Op.graph_inj.1 (graph_ofFEmb (.id 𝕊) a)).symm), by simpa⟩)), tiny⟩ <| by
      refine (sub_le_self _ q.le).trans ((isUnit_iff_rank.1 unit).symm.trans_le (le_of_eq (congrArg _ ?_)))
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul]; rfl
  have := low.trans <| (isMean μ).mono (bdd_rks ..) ((bdd_rks θ fun z => value z.y a * value z.x c).add (.const ‖k‖)) fun z => by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul]
    exact (rks_add_le ..).trans (add_le_add le_rfl ((rks_le_rank ..).trans ((OpHom.rank_map (values z.x) _).trans (OpHom.rank_map ..)).le))
  rw [(isMean μ).add (bdd_rks ..) (.const _), (isMean μ).const] at this
  exact ⟨θ, pos, by linarith⟩

theorem eventually_le_mean (A C : Lin.Sub 𝕊 Unit) (p : 0 < δ) :
    ∀ᶠ θ : ℕ in atTop, exc (SquareField.snd L n C) (SquareField.fst L n A) - δ ≤ μ.mean fun z => exc (red ⟨θ + 1, θ.cast_add_one_pos⟩ (z.x C)) (red _ (z.y A)) := by
  obtain ⟨a, c, e, k⟩ := exists_product C A
  obtain ⟨s, q, l⟩ := exists_le_mean sharp a c (half_pos p)
  filter_upwards [(eventually_ge_atTop s).natCast_atTop, (eventually_ge_atTop (s / (δ / 2))).natCast_atTop] with θ l₁ l₂
  have b : Bdd fun z : Touch L n => exc (red ⟨θ + 1, θ.cast_add_one_pos⟩ (z.x C)) (red _ (z.y A)) := .of_mem fun _ => excess_mem_Icc ..
  have := l.trans <| (isMean μ).mono (bdd_rks ..) (b.add (.const (δ / 2))) fun z => by
    rw [k]; generalize value z.y a * value z.x c = f
    suffices lenTo (θ + 1) f / (θ + 1) ≤ 1 - rks s f + δ / 2 by linarith
    rw [div_le_iff₀ (by positivity)] at l₂ ⊢
    linarith [lenTo_sub_le q.le (show s ≤ θ + 1 by linarith) f, lenTo_le_mul q.le f, mul_nonneg q.le (rks_nonneg 0 f), mul_le_of_le_one_right q.le (rks_le_one s f)]
  rw [(isMean μ).add b (.const _), (isMean μ).const] at this; linarith

set_option maxHeartbeats 400000 in
theorem exists_embeds (within : μ.Within β) (compact : IsCompact β) {ι : Type} [Fintype ι] {a b : ι → 𝔽} {θ} (big : 7 / 8 ≤ μ.mean fun z => rks θ (∑ j, value z.y (a j) * value z.x (b j))) :
    ∃ z : Touch L n, z.label ∈ β ∧ 1 / 2 ≤ rks θ (∑ j, value z.y (a j) * value z.x (b j)) ∧ ∃ φ : SitedFieldEmbedding (SquareField L n) (lin z.E), φ.comp (SquareField.fst L n) = z.y ∧ φ.comp (SquareField.snd L n) = z.x := by
  classical
  obtain ⟨S, q, _, embeds⟩ : ∃ (S : Type) (q : S → Lin.Sub 𝕊 Unit × Far.Pos), Countable S ∧ ∀ z : Touch L n, (∀ s, Meets z.y z.x (q s).1 (q s).2) →
      ∃ φ : SitedFieldEmbedding (SquareField L n) (lin z.E), φ.comp (SquareField.fst L n) = z.y ∧ φ.comp (SquareField.snd L n) = z.x := by
    obtain ⟨S, sub, count, embeds⟩ := mem_countableGenerate_iff.1 <| eventually_embeds (y := Touch.y (L := L) (n := n)) (x := Touch.x)
      (l := countableGenerate (.range fun q : Lin.Sub 𝕊 Unit × Far.Pos => {z : Touch L n | Meets z.y z.x q.1 q.2})) (fun A Λ p => CountableGenerateSets.basic ⟨(A, ⟨Λ, p⟩), rfl⟩) Touch.same
    have := count.to_subtype
    choose q eq using fun s : S => sub s.2
    exact ⟨Set.range q, (↑), (Set.countable_range q).to_subtype, fun z h => embeds fun s k => (eq ⟨s, k⟩).le (h ⟨_, _, rfl⟩)⟩
  obtain ⟨w, pos, small⟩ := (Set.countable_univ (α := S × ℕ)).exists_pos_forall_sum_le one_half_pos
  choose depth φ bφ φ0 mφ near using fun d : S × ℕ => exists_depth (isMean μ) (isShare (q d.1).1) (q d.1).2.2.le (div_pos (pos d) d.2.cast_add_one_pos)
    (fun _ z C => (Spec.excess_spec_le ..).trans (SquareField.isSquare.excess_le_excess_generic z.same C _)) fun C _ => eventually_le_mean sharp _ C
  have (i : Finset (S × ℕ) × Finset (Lin.Sub 𝕊 Unit)) : ∃ z : Touch L n, z.label ∈ β ∧ 1 / 2 ≤ rks θ (∑ j, value z.y (a j) * value z.x (b j)) ∧ ∀ d ∈ i.1, φ d i.2 z ≤ 1 / (d.2 + 1) := by
    obtain ⟨D, 𝒞⟩ := i
    have sum : (Bdd fun z => ∑ d ∈ D, (d.2 + 1) * φ d 𝒞 z) ∧ (μ.mean fun z => ∑ d ∈ D, (d.2 + 1) * φ d 𝒞 z) ≤ ∑ d ∈ D, w d := by
      induction D using Finset.induction with
      | empty => exact ⟨.const 0, ((isMean μ).const 0).le⟩
      | insert d D n ih =>
        simp only [Finset.sum_insert n]
        rw [(isMean μ).add ((bφ ..).mul _) ih.1, (isMean μ).mul _ (bφ ..)]
        exact ⟨((bφ ..).mul _).add ih.1, add_le_add ((le_div_iff₀' (by positivity)).1 (mφ ..)) ih.2⟩
    obtain ⟨z, m, l⟩ := exists_within within (c := -1) (sum.1.add ((bdd_rks θ fun z => ∑ j, value z.y (a j) * value z.x (b j)).mul (-2))) <| by
      rw [(isMean μ).add sum.1 ((bdd_rks ..).mul _), (isMean μ).mul _ (bdd_rks ..)]; linarith [sum.2, small D (by simp)]
    have p (d) (_ : d ∈ D) : 0 ≤ (d.2 + 1) * φ d 𝒞 z := mul_nonneg (by positivity) (φ0 d 𝒞 z)
    exact ⟨z, m, by linarith [Finset.sum_nonneg p], fun d k => (le_div_iff₀' (by positivity)).2 (by
      linarith [Finset.single_le_sum p k, rks_le_one θ (∑ j, value z.y (a j) * value z.x (b j))])⟩
  choose z mem good slight using this
  obtain ⟨U, le⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (S × ℕ) × Finset (Lin.Sub 𝕊 Unit)))
  obtain ⟨o, m, share, law⟩ := exists_limit compact U z mem
  refine ⟨o, m, (law ι a b).le_rks (.of_forall good), embeds o fun s => meets_of_le (q _).2.2 (fun C => le_of_forall_pos_le_add fun ε p => ?_) o.same⟩
  obtain ⟨j, l⟩ := exists_nat_one_div_lt p
  grw [← l]
  refine le_trans (ge_of_tendsto ((((share ⟨_, (depth (s, j)).cast_add_one_pos⟩ C (q s).1).const_mul (q s).2.1).const_add (exc ⊤ C)).add_const (1 / (j + 1 : ℝ)))
    (((eventually_ge_atTop ({(s, j)}, {C})).filter_mono le).mono fun i h => ?_)) ?_
  · exact (near (s, j) i.2 (z i) C (h.2 (by simp))).trans (add_le_add le_rfl (slight i (s, j) (h.1 (by simp))))
  · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Spec.excess_spec_le ..) (q _).2.2.le)) le_rfl

end FormsAsCovers.Blur.Thick.Embed
