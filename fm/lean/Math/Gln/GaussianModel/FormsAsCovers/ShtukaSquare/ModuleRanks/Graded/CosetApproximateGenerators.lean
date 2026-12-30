import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.Layers

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Steady Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open Gens (all)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground termwise termwise_const)
open scoped ENNReal NNReal FormsAsCovers.Blur.True
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {I J J' H ℒ 𝔎 α : Type} [Group H] [Group 𝔎] [Fintype J] [Fintype J']
  [Fintype α] [LinearOrder J] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ} {C C₀ : ℝ}

section
variable {S : Square L n} (act : 𝓒.Action S H) (𝔪 : J → Gens S.R) (c : H)

def conjs (g : H) (j : J) : Gens S.R := (𝔪 j).map (act.act ((c, 1) * (g, g)))

abbrev conjRel (l : ℒ) (g : H) (j : J) : Gens S.R := .after (conjs act 𝔪 c g) j ∪ S.rels (𝓒.box (act.shift (c, 1) l) .univ)

theorem map_rel {l l' g} (h : ∀ h, (act.incl g)⁻¹ * h * act.incl g ∈ 𝓒.cell l' ↔ h ∈ 𝓒.cell l) (j) :
    (Gens.after 𝔪 j ∪ S.rels (𝓒.set l') : Gens _).map (act.act ((c, 1) * (g, g))) = conjRel act 𝔪 c l g j := by
  rw [Gens.map_union, act.map_rels]
  refine congrArg₂ _ (Set.image_iUnion₂ ..) ?_
  congr 2; ext; simp [Cells.shift, ← h, mul_assoc]

end

variable {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M} [NeZero (2 * frank n - 2)] {γ : ℕ → V}
  {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 600000
variable (act : 𝓒.Action (Q.square mem) H) {ι : H →* 𝔾} (same : ∀ g, act.act g = turn Q mem (ι g.1, ι g.2))
  (hom : letI := Formula.sequences M ι; M.X.geometry.Uniform (ℕ → H) C) (pure : (Q.square mem).IsPure) (small : 𝓒.IsSmall (Q.square mem) C₀) {𝔪 : J → Gens (Q.square mem).R}
  {D₀ E : ℝ × ℝ} (chain : act.levels.IsChain 𝔪 D₀) (made : ∀ j, IsMade (𝔪 j)) (a : DirectImageDegrees Q mem) {w₀ T₀ : ℚ} (pw : 0 ≤ w₀) (lt : w₀ < a.w) (lt₀ : a.w < T₀)
  (room : ∀ T ∈ a.𝓣, a.w < T ∧ C * (T₀ - a.w) < T - a.w) {r : ℝ} (pr : 0 < r) {ε : ℝ≥0∞} (pε : 0 < ε)
include same hom pure small chain made pw lt lt₀ room pr pε

theorem exists_often_of_sum_excess_layers_le (low : cond a.y D₀.2 D₀.1 ≤ w₀) (φ : J' → J) {l₁ : ℒ}
    (count : ∀ l ≥ l₁, 𝓒.index l * ∑ j, (𝕊).space₂.excess (𝔪 (φ j)) (.after 𝔪 (φ j) ∪ (𝕊).rels (𝓒.set l)) (a.D T₀) ≤ .ofReal (r * (T₀ - a.w) ^ (𝕊).d)) :
    ∃ P, Often (H := H) P ∧ ∀ (I : Type) [Fintype I] [Nonempty I] g, P I g → ∀ᶠ l in atTop, ∀ c, let F (x : I × J') := conjs act 𝔪 c (g x.1) (φ x.2)
      a.CopiesNearlyGenerated F (fun x => conjRel act 𝔪 c l (g x.1) (φ x.2)) F (𝓒.index l) (Fintype.card I * .ofReal (r * a.ν / (𝕊).vol)) (Fintype.card I * ε) := by
  obtain ⟨δ, pδ, tiny⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 6 * a.c) (by finiteness) pε.ne'
  choose B bound using fun D => (act.isRing pure small D).finite
  obtain ⟨N, many⟩ := ENNReal.exists_nat_mul_gt (ENNReal.coe_pos.2 pδ).ne' (ENNReal.coe_ne_top (r := ∑ D ∈ a.𝓣.image a.D, ∑ _ : J', B D))
  obtain ⟨P, often, l₀, h⟩ := exists_translates_at_deep_levels act same hom a pw lt lt₀ room pr (tsub_pos_of_lt tiny) pure small (fun j => isLayer_one act pure small chain made a low (φ j)) (N := N) (ν := 1) pδ
    (fun l => by
      refine le_trans ?_ (many.le.trans (mul_le_mul_left le_self_add _))
      simp only [Finset.mul_sum, ENNReal.ofNNReal_finsetSum]
      exact Finset.sum_le_sum fun D _ => Finset.sum_le_sum fun j _ =>
        (mul_le_mul_right ((𝕊).G.mono ((𝕊).space₂.isSub_Γ.ideal_le ((chain.isLocal _).subset l)) ((𝕊).space₂.ideal_mono Set.subset_union_right)) _).trans (bound D l))
    (l₁ := l₁) fun l le F f => (mul_le_mul_right (Finset.sum_le_sum fun j _ =>
      (𝕊).space₂.excess_mono ((Gens.mul_mono subset_rfl (f j).1).trans (Gens.mul_one _).le) subset_rfl) _).trans (count l le)
  refine ⟨P, often, fun I _ _ g p => (eventually_all.2 fun i => 𝓒.conj (act.incl (g i)) l₀).mono fun l conj c => ?_⟩
  choose l' deep index conj using conj
  have := h I g p (c, 1) l' _ (fun _ j => 𝔪 (φ j)) (fun i => ⟨deep i, index i⟩) fun i j =>
    ⟨(chain.isLocal _).subset l, fun F _ _ => ⟨_, subset_rfl, by simp, fun D => by rw [Gens.mul_one]⟩⟩
  rw [mul_comm _ (δ : ℝ≥0∞), add_tsub_cancel_of_le tiny.le] at this
  simpa only [map_rel act 𝔪 c (conj _)] using! this

theorem exists_often_of_sum_excess_mul_le (low : cond a.y (D₀ + E).2 (D₀ + E).1 ≤ w₀) {U : J → Set (Label n)} {θ ε' : ℝ} {N : ℕ} {δ : ℝ≥0} (pδ : 0 < δ)
    (total : ∀ l, 𝓒.index l * ∑ D ∈ a.𝓣.image a.D, (𝕊).colength (𝓒.set l) D ≤ (N + 1) * δ)
    (count : ∀ l F, MultipliersCardLe (fun j => 𝓒.near' 𝕊 (U j) θ ε' E) (2 ^ N * Fintype.card α) l F →
      𝓒.index l * ∑ j, (𝕊).space₂.excess ((𝔪 j).mul (F j)) (.after 𝔪 j ∪ (𝕊).rels (𝓒.set l)) (a.D T₀) ≤ .ofReal (r * (T₀ - a.w) ^ (𝕊).d)) :
    ∃ P, Often (H := H) P ∧ ∀ (I : Type) [Fintype I] [Nonempty I] g, P I g → ∀ᶠ l in atTop, ∀ c (d : α → ℝ × ℝ) (β : J → α → (𝕊).R),
      (∀ j k, d k ∈ Set.Icc 0 E ∧ β j k ∈ (𝕊).sec (d k) ∧ (𝕊).Nearly (𝓒.box (act.shift (c, 1) l) (U j)) θ ε' (β j k)) → let F (x : I × J) := conjs act 𝔪 c (g x.1) x.2
      a.CopiesNearlyGenerated (fun x => (F x).mul (.range fun k => (d k, od (od (od (β x.2 k)))))) (fun x => conjRel act 𝔪 c l (g x.1) x.2) F (𝓒.index l)
        (Fintype.card I * .ofReal (r * a.ν / (𝕊).vol)) (Fintype.card I * (6 * a.c * δ + ε)) := by
  obtain ⟨P, often, l₀, h⟩ := exists_translates_at_deep_levels act same hom a pw lt lt₀ room pr pε pure small (fun j => isLayer_near act pure small chain made a low (U j) θ ε' j) (N := N) pδ
    (by simpa only [sum_layers act chain] using total) (l₁ := ⊥) fun l _ => count l
  refine ⟨P, often, fun I _ _ g p => (eventually_all.2 fun i => 𝓒.conj (act.incl (g i)) l₀).mono fun l conj c d β near => ?_⟩
  choose l' deep index conj using conj
  have := h I g p (c, 1) l' _ (fun i j => (𝔪 j).mul (.range fun k => (d k, od (od (od (act.act ((c, 1) * (g i, g i))⁻¹ (β j k))))))) (fun i => ⟨deep i, index i⟩) fun i j =>
    ⟨Gens.mul_subset (𝕊).mul_mem ((chain.isLocal _).subset l) (Set.range_subset_iff.2 fun k => move_mem' _ (move_mem' _ (move_mem' _ (act.mem _ (near j k).2.1)))), fun F sub fin =>
      exists_copies (algebra Q mem) (fun p m => m.elim ((made j).comm p) fun m => let ⟨i, _, m⟩ := Set.mem_iUnion₂.1 m; (made i).comm p m) (fun k =>
        ⟨(near j k).1, act.mem _ (near j k).2.1, act.box _ (near j k).2.2 fun h m => by simpa [Cells.shift, ← conj i, mul_assoc] using m⟩) sub fin⟩
  have e (x j) : Gens.map (act.act x) (.range fun k => (d k, od (od (od (act.act x⁻¹ (β j k)))))) = .range fun k => (d k, od (od (od (β j k)))) := by
    rw [Gens.map, ← Set.range_comp]; congr 1; ext1 k
    simp only [Function.comp, Prod.map, od, moveHom_apply, act.move, map_inv, id]; erw [RingEquiv.apply_symm_apply]
  simpa only [map_rel act 𝔪 c (conj _), Gens.map_mul, e] using! this

end FormsAsCovers.Blur.ModuleRanks.Layer
