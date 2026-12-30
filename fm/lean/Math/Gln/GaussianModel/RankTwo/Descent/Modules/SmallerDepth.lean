import Gln.GaussianModel.RankTwo.Descent.Modules.ThinLayers
import Gln.GaussianModel.RankTwo.Descent.Modules.ValuedFields

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Equiv
variable {Ω k k' : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Tensor k'] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {f' : SitedFieldEmbedding S.const.lin k'} {I : Type}
  {P : I → Type} {w : ∀ i, Weight (P i)} [∀ i, (w i).IsMean] {ι : Type} [Finite ι] {θ s δ ε : ℝ} {T : Set Site}

theorem Stages.Takes.of_near {l : Filter I} [Unbounded l] {L : I → Lin} [∀ i, Sited (L i)] {𝒮 : Stages S f l L w} {τ : Target L P T} {J : k.Sub ι} {A j}
    (o : On Tᶜ A) (r : 𝒮.const.Rep J j) (h : ∀ ε > 0, ∃ B b, 𝒮.value.Rep B b ∧ (∀ x, On Tᶜ (b x)) ∧ exc B A ≤ ε ∧
      ∀ᶠ i in l, ∃ Z ≤ (τ.N i).pow ι, exc (j i) Z ≤ ε ∧ τ.share w b i Z ≤ δ + ε) : 𝒮.Takes τ J A δ := by
  obtain ⟨a, v, oa⟩ := 𝒮.exists_value τ o
  have (i : I) : Nonempty {Z // Z ≤ (τ.N i).pow ι} := ⟨⊥, bot_le⟩
  obtain ⟨Z, h⟩ := exists_diagonal_pos (l := l) (p := fun ε i (Z : {Z // Z ≤ (τ.N i).pow ι}) => exc (j i) Z.1 < ε ∧ τ.share w a i Z.1 ≤ δ + ε) (fun ε e => by
    obtain ⟨B, b, v', ob, near, h⟩ := h (ε / 3) (by simpa)
    filter_upwards [h, (𝒮.value.tendsto_mean_excess v' v).atMost (ε / 3) (by simpa)] with i ⟨Z, n, _, _⟩ _
    exact ⟨⟨Z, n⟩, by linarith, by linarith [τ.share_le_share_add_rankModulo (w := w) n ob oa]⟩) fun _ _ _ => by grind
  refine intro (Z := fun i => j i ⊓ (Z i).1) o (𝒮.const.congr r (Metric.tendsto_nhds.2 fun ε e => (h ε e).mono fun i h => ?_)) (fun i => inf_le_of_right_le (Z i).2) v oa
    fun ε e => (h ε e).mono fun _ h => (τ.share_mono inf_le_right).trans h.2
  simpa [dist_comm (j i), dist_of_le inf_le_left, ← excess_eq_rank_sub_rank_inf₂, abs_of_nonneg] using h.1

section
variable {K : Lin} [Tensor K] [ValuedField K] {t : ℝ} (s0 : 0 < s) (t0 : 0 < t) (l : t + s ≤ θ) (Y Z : (K.Red θ).Sub ι)
include s0 t0 l

theorem rk_le_layerAt : rk Y ≤ rk (layerAt Y s t) + Nat.card ι * (1 - t / θ) := by
  have p : 0 < θ := by linarith
  have a := mul_rkMod_sub (θ' := θ) (raiseMod Y) (by linarith) t0
  have b := (rkMod_le_rk_lead (raiseMod Y) t0).trans ((rk_fib_le_rkMod _ s0).trans_eq (rk_fibMod _ s0).symm)
  have c := (len_mono (inf_le_right (a := raiseMod Y) (b := ball t)) (le_refl (ball θ))).trans_eq (len_ball_ball (by linarith))
  rw [← rk_fibMod _ p, fibMod_raiseMod] at a
  rw [← layerAt] at b
  field_simp; nlinarith [rk_nonneg (layerAt Y s t)]

theorem rk_layerAt_le (Y : (K.Red θ).Sub Unit) (C : K.Sub Unit) (ε0 : 0 < ε) (ht : t = (1 - ε) * θ) (thin : 2 * s ≤ ε ^ 2 * θ) :
    rk (layerAt Y s t) ≤ rk (Y ⊓ redMod θ C) / ε + (1 - rk C) + ε := by
  have p : 0 < θ := by linarith
  have a := rankModulo_layerAt_le_div (t' := θ - s) (c := ε * (1 - ε)) (redMod θ ⊥) (Y ⊓ fibMod θ (ball t)) s0 t0.le (by simp) (mul_pos ε0 (by nlinarith)) p (by linarith)
  rw [layerAt_redMod s0 (by linarith) (by simp), show layerAt (Y ⊓ _) s t = layerAt Y s t by simp [layerAt, raiseMod_ball p t0.le (by linarith)]] at a
  simp only [Lax.map_bot, excess_bot₂] at a
  have b := (flat_redMod θ C).rankModulo_sup_flat_eq_mul_corank (X := fibMod θ (ball t)) (J := ⊥) ⟨∅, Lies.fibMod (by sites), by simp⟩ (by simp)
  rw [bot_sup_eq, excess_bot₂, rk_eq_len (fibMod _ _) p, raiseMod_ball p t0.le (by linarith), len_ball_ball (by linarith), (redMod θ).rk_eq] at b
  have c := (excess_mono₃ (inf_le_right (a := Y)) le_rfl).trans b.le
  grw [excess_eq_rank_sub_rank_inf₂, rk_mono (inf_le_inf_right (redMod θ C) inf_le_left)] at c
  rw [le_div_iff₀ (mul_pos ε0 (by nlinarith))] at a
  rw [show θ - t = ε * θ by linarith] at c
  simp [p.ne'] at c
  field_simp; nlinarith [rk_le_one (layerAt Y s t), sq_nonneg ε]

theorem layerAt_relImage (B : K.Sub ι) (R : K.Sub (ι ⊕ Unit)) (C : K.Sub Unit) (ε0 : 0 < ε) (ht : t = (1 - ε) * θ) (thin : 2 * s ≤ ε ^ 2 * θ) :
    exc (layerAt ((redMod θ R).relImage (redMod θ B)) s t) ((redMod s R).relImage (redMod s B)) ≤
      (rk ((redMod s B).comap .fst ⊓ redMod s R) - rk ((redMod s R).relImage (redMod s B)) - rk (redMod s C)) +
      (rk ((redMod θ R).relImage (redMod θ B) ⊓ redMod θ C) / ε - rk ((redMod θ B).comap .fst ⊓ redMod θ R)) + (1 + (Nat.card (ι ⊕ Unit) + 1) * ε) := by
  have e θ : (redMod θ B).comap (.fst : Mat (_ ⊕ Unit) _) = redMod θ (B.comap .fst) := by simpa [Lin.Sub.prod] using ((redMod θ).map_prod B (⊤ : K.Sub Unit)).symm
  have le : layerAt ((redMod θ B).comap .fst ⊓ redMod θ R) s t ≤ (redMod s B).comap .fst ⊓ redMod s R := by
    rw [e, e, ← layerAt_redMod s0 t0.le l, ← layerAt_redMod s0 t0.le l R]; exact le_inf (layerAt_mono inf_le_left le_rfl) (layerAt_mono inf_le_right le_rfl)
  grw [excess_swap₂, rk_layerAt_le s0 t0 l _ C ε0 ht thin, (redMod s).rk_eq]
  unfold relImage
  generalize (redMod θ B).comap .fst ⊓ redMod θ R = X at *
  have m : (layerAt X s t).map .snd ≤ layerAt (X.map .snd) s t := by
    unfold layerAt; grw [Lax.map_le, ← Hom.map_map, Red.raise_map, ← le_sup_left]
  have r := rk_le_layerAt s0 t0 l X
  rw [show 1 - t / θ = ε by rw [ht, mul_div_cancel_right₀ _ (by linarith), sub_sub_cancel]] at r
  grw [← m, excess_map_le₃, excess_of_ge₂ le]; linarith

end

variable [Complete k] [IsRich k] [Complete k'] [IsRich k'] {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]

set_option maxHeartbeats 400000 in
theorem Valued.takes_of_deeper {𝒱 : Valued S f 𝒰 K w} {𝒲 : Valued S f' 𝒰 K w} (x : Galois.Point k k') (comm : x.comp f.toPoint = f'.toPoint)
    (point : x.comp 𝒱.point = 𝒲.point) (value : 𝒲.value = 𝒱.value) (deeper : ∀ u ∈ 𝒱.l, ∀ c : ℝ, ∀ᶠ j in 𝒲.l, ∃ θ, c * j.1 ≤ θ ∧ (θ, j.2) ∈ u)
    {τ : Target K P T} {J : k.Sub Unit} {A} (t : 𝒱.stages.Takes τ.reduce J A δ) : 𝒲.stages.Takes τ.reduce (x J) A δ := by
  have rep {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X] : 𝒲.stages.const.Rep (x (𝒱.lim X)) fun j => redMod j.1 (X j.2) := by
    have := 𝒲.rep X; rwa [lim, ← point] at this
  have const {ι : Type} [Finite ι] {C : S.const.lin.Sub ι} {c} [HasLim c] (e : 𝒱.lim c = f C) :=
    And.intro (𝒱.stages.value_const (e ▸ 𝒱.rep c)) (𝒲.stages.value_const (((congrArg (x ·) e).trans congr($comm C) : x (𝒱.lim c) = f' C) ▸ rep c : 𝒲.stages.const.Rep (f' C) _))
  obtain ⟨j, _, rfl, -⟩ := 𝒱.exists_lim (X := J) Set.countable_empty (by simp)
  refine .of_near t.off (rep j) fun ε₀ pos => ?_
  obtain ⟨α, _, p, m, E, op, oE, near⟩ := exists_normal S τ.countable t.off (half_pos pos)
  obtain ⟨ε, ε0, small, ε1, ε2⟩ := ((ContinuousAt.eventually_lt (x₀ := 0) (f := fun ε : ℝ => (δ + ε₀ / 2 + ε) / (1 - 5 * ε) + (Nat.card ((Σ _ : α, Unit) ⊕ Unit) + 3) * ε)
    (by fun_prop (disch := simp)) (continuousAt_const (y := δ + ε₀)) (by simpa)).and ((eventually_lt_nhds (show (0 : ℝ) < 1 / 5 by simp)).and (eventually_lt_nhds pos))).exists_gt
  obtain ⟨_, c, compl⟩ := S.rich.exists_isCompl (X := (S.const.incl E).relImage (blockOf S.member p m)) (le_baseConstants_of_swaps S.swaps trivial)
  obtain ⟨C, rfl⟩ := S.const.exists_incl c
  obtain ⟨c, _, hc, -⟩ := 𝒱.exists_lim (X := f C) Set.countable_empty (by simp)
  obtain ⟨e, _, he, oe⟩ := 𝒱.exists_lim τ.countable (f.on oE)
  have off θ i z : On Tᶜ ((redMod θ (e i)).relImage (redMod θ (blockOf (𝒱.value i z) p m))) :=
    Class.relImage _ (Galois.Point.on _ (oe _)) (Galois.Point.on _ (Class.sigma _ fun a => On.compl (On.image (𝒱.on_value ..) _) (op a)))
  have b := 𝒱.values_block p m
  have b' := value ▸ 𝒲.values_block p m
  have r := Prelimit.relImage _ (const he).1 b
  have r' := Prelimit.relImage _ (const he).2 b'
  obtain ⟨Z, rZ, nZ, sZ⟩ := (t.mono le_rfl (Class.relImage _ (S.const.incl.on oE) (Class.sigma _ fun a => On.compl (On.image (S.on_member (m a)) _) (op a)))
    (add_le_add_right ((excess_le_dist₂ ..).trans near) δ)).out
  have h₁ := (𝒱.stages.const.exc (𝒱.rep j) rZ).atMost _ (pow_pos ε0 2)
  have h₂ := sZ _ r (fun _ => off ..) ε ε0
  have h₃ := (tendsto_mean (((Prelimit.rk _ (Prelimit.inf _ r (const hc).1)).div_const ε).sub (Prelimit.rk _ (Prelimit.inf _ (Prelimit.comap _ .fst b) (const he).1)))
    (((bdd_rk _).div_const ε).sub (bdd_rk _))).atMost ε ε0
  have h₄ := (tendsto_mean (((Prelimit.rk _ (Prelimit.inf _ (Prelimit.comap _ .fst b') (const he).2)).sub (Prelimit.rk _ r')).sub (Prelimit.rk _ (const hc).2))
    (((bdd_rk _).sub (bdd_rk _)).sub (bdd_rk _))).atMost ε ε0
  refine ⟨_, _, r', fun _ => off .., by grw [excess_le_dist₂, dist_comm, near]; linarith, ?_⟩
  filter_upwards [deeper _ (𝒱.pos.and (h₁.and (h₂.and h₃))) (2 / ε ^ 2), h₄, 𝒲.pos] with ⟨s, i⟩ ⟨θ, thin, θ0, h₁, h₂, h₃⟩ h₄ s0
  dsimp only at thin θ0 h₁ h₂ h₃ h₄ s0 ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)] at thin
  have εθ := mul_pos ε0 θ0
  have εθ' := mul_lt_mul_of_pos_right ε1 θ0
  have le : s ≤ ε * θ := by nlinarith only [thin, εθ, ε1]
  have q : 0 < 1 - 5 * ε := by linarith only [ε1]
  have n := (layerAt_mono (pow_unit (τ.reduce.N (θ, i)) ▸ nZ (θ, i)) (le_refl (2 * (ε * θ)))).trans_eq (layerAt_redMod s0 (by linarith) (by linarith) (τ.N i))
  refine ⟨_, by simpa using n, ?_, ?_⟩
  · grw [← layerAt_redMod (θ := θ) s0 le_rfl (by linarith), rankModulo_layerAt_le_div _ _ s0 le_rfl (by linarith) ε0 θ0 (by linarith), h₁]
    simp [sq, ε2.le]
  have r0 := τ.pos i
  have all z := τ.reduce.excess_ker_pow_sup_le (i := (s, i)) (by simpa using n) (on_layerAt (t := (1 - ε) * θ) (off θ i z)) (off s i z) z
  simp only [Target.share, pow_unit, Target.reduce_ker, Target.reduce_r, div_le_iff₀ r0] at h₂ all ⊢
  replace all z := (all z).trans (add_le_add ((excess_mono₃ le_rfl (layerAt_sup s0 (by linarith) (by linarith) _ (τ.on_ker i z) (off θ i z))).trans
    (rankModulo_layerAt_le_div _ _ s0 (by linarith) (by linarith) q θ0 (by linarith)))
    (mul_le_mul_of_nonneg_left (layerAt_relImage s0 (by linarith) (by linarith) _ _ (c i) ε0 rfl thin) r0.le))
  grw [(w i).mono all, Weight.map_add, Weight.div_const, h₂, Weight.const_mul, Weight.map_add, Weight.map_add, h₃, h₄, ← small, compl.inf_eq_bot, rk_bot,
    eq_sub_of_add_eq (rk_add_of_isCompl compl)]
  simp; apply le_of_eq; ring

end RankTwoForms.Descent
