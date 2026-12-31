import Gln.GaussianModel.RankTwo.Heights.Sections.Square.GeneratingConstants
import Gln.GaussianModel.RankTwo.Heights.Sections.SquareHypotheses
import Gln.GaussianModel.RankTwo.Heights.Sizes.Defs
import Gln.GaussianModel.RankTwo.Heights.PositionBoxes
import Gln.GaussianModel.RankTwo.Square.FarImages.PrimePowerScalar
import Gln.GaussianModel.RankTwo.Square.Margins.Main
import Gln.GaussianModel.RankTwo.Square.Reciprocity.Basic

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Square Filter Topology ValuedField Real

variable {s₀ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields s₀ L} {Θ : Integers.Theta L} {Q : Square Θ}
  [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}
  {A Z : Posn → L.Sub Unit} {Γ : L.Sub Unit} {T : Set Site} {ρ ε H M unit : ℝ}

namespace OfSquare

theorem rk_germ (𝒢 : Germs E Q) (f : Q.IsFn₂ A) : rk (𝒢.germ A) = grk A := tendsto_nhds_unique (𝒢.tendsto_rk f) f.tendsto_rk

theorem germ_sup (𝒢 : Germs E Q) (a : Q.IsFn₂ A) (z : Q.IsFn₂ Z) : (𝒢.germ fun t => A t ⊔ Z t) = 𝒢.germ A ⊔ 𝒢.germ Z := by
  refine (eq_of_le_of_rk_le (sup_le (by simpa using 𝒢.germ_inf a (a.sup z)) (by simpa using 𝒢.germ_inf z (a.sup z))) ?_).symm
  have := tendsto_nhds_unique (((𝒢.tendsto_rk (a.sup z)).add (𝒢.tendsto_rk (a.inf z))).congr fun _ => rk_sup_add_inf ..)
    ((𝒢.tendsto_rk a).add (𝒢.tendsto_rk z))
  linarith [𝒢.germ_inf a z ▸ this, rk_sup_add_inf (𝒢.germ A) (𝒢.germ Z)]

variable [Complete E] [IsRich E] (𝒢 : Ground Q R j)

theorem scalar (c : T.Countable) (z : Q.IsFn₂ Z) (o : ∀ t, On T (Z t)) (l : grk Z < 1) (h : BoundedAtBothEndsCost Θ.field ((1 - grk Z) * H) ((1 - grk Z) * H) Z) :
    𝒢.Scalar T H (𝒢.germ Z) := by
  rw [← rk_germ 𝒢.toGerms z] at l h
  exact ⟨c, ⟨T, subset_rfl, c, fun g k => by simp only [← 𝒢.germ_perm g z, fun t => On.fixed (o t) k]⟩, l,
    Fin.forall_fin_two.2 ⟨(𝒢.cost₁ z).2 h.fst, (𝒢.cost₂ z).2 h.snd⟩⟩

theorem obeys (c : T.Countable) (a : Q.IsFn₂ A) (z : Q.IsFn₂ Z) (n : Neutral Γ) (p : 0 < ρ) (r : grk Z = 1 - ρ) (m : 0 < M)
    (h : ∀ᶠ t in Posn.atTop, ∀ B, Bdl B → On Tᶜ B → exc Γ (B ⊔ Z t) ≤ ρ * (2 * exc (A t) B + ht B / (M * exp t.1) + ε)) :
    𝒢.Obeys T (𝒢.germ Z) M ε (𝒢.germ fun _ => Γ) (𝒢.germ A) := fun X b o s => by
  have g : Q.IsFn₂ fun _ => Γ := .const (Θ.neutral_mem n)
  rw [rk_germ _ z, r, Lin.Sub.pow_unit]
  refine le_of_forall_pos_le_add fun δ d => ?_
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt d (2 + ρ * (2 + M⁻¹))
  obtain ⟨t, ⟨B, off, bdl, low, -, near⟩, h⟩ := ((𝒢.exists_low (A := ![A, Z, fun t => Γ ⊔ Z t]) s
    (by simp [Fin.forall_fin_succ, a, z, g.sup z]) e c o).and_eventually h).exists
  specialize h B bdl off
  grw [low, mul_div_mul_right _ _ (exp_ne_zero t.1)] at h
  have x := (abs_le.1 (near 0)).2; have y := (abs_le.1 (near 1)).2; have w := (abs_le.1 (near 2)).1
  simp only [side, Matrix.cons_val, germ_sup _ g z, PHom.map_sup, Hom.map_sup, exc, sup_assoc, sup_comm B, sup_comm X] at x y w h ⊢
  linear_combination h + y + w + 2 * ρ * x + small.le

end OfSquare

variable [Complete E] [IsRich E] [HasCopies L] [Q.Crossings] [Q.Reciprocity]

open OfSquare in
theorem Ground.rawSections (𝒢 : Ground Q R j) (pos : 0 < unit) (𝓛 : Legs S j) (lo : 𝓛.lo = 0) (hi : 𝓛.hi = 1) (same : 𝓛.toSizes = 𝒢.toSizes)
    (emb : ∀ u θ (A B : Posn → L.Sub Unit), Q.IsFn₂ A → Q.IsFn₂ B → 0 < θ →
      excMod (θ * unit) (𝓛.emb u (𝒢.germ A)) (𝓛.emb u (𝒢.germ B)) = Q.taylor θ (principalPosition u) (mirror Θ A) (mirror Θ B)) : ∃ C, 𝓛.RawSections C := by
  obtain ⟨c, c₀, small⟩ := Narrow.exists_small (fun c => max c (2 * c * exp 1 * unit)) 1 (by simp)
  obtain ⟨C, C₀, power⟩ := Q.exists_power 0 1
  rw [max_lt_iff] at small
  obtain ⟨D, D₁, D₂⟩ := exists_ge_ge (16 * rayNum / c) (C / unit)
  have room := small.1.le
  have big : 16 ≤ D := by grw [← D₁, room, ← one_le_rayNum, div_one, mul_one]
  have neutral {Γ : L.Sub Unit} (n : Neutral Γ) := 𝒢.neutral_iff.2 ⟨Γ, n, rfl⟩
  replace emb u {θ} {Γ : L.Sub Unit} {Z} (n : Neutral Γ) (z : Q.IsFn₂ Z) (p : 0 < θ) := emb u _ _ _ (.const (Θ.neutral_mem n)) z (div_pos p pos)
  simp only [div_mul_cancel₀ _ pos.ne'] at emb
  have bdd {θ} {Γ : L.Sub Unit} {Z} (n : Neutral Γ) (z : Q.IsFn₂ Z) (p : 0 < θ) :
      Bdd fun u => excMod θ (𝓛.emb u (𝒢.germ fun _ => Γ)) (𝓛.emb u (𝒢.germ Z)) :=
    have g := (IsFn₂.const (Q := Q) (Θ.neutral_mem n)).mirror
    .of_mem (a := 0) (b := Nat.card Unit) fun u => by
      rw [emb u n z p]; exact ⟨g.taylor_nonneg z.mirror.1 (div_pos p pos), g.taylor_le_card z.mirror.1 (div_pos p pos)⟩
  refine ⟨D, by linarith, fun {A U h θ v M ε} cost _ cU h₀ θ₀ l₁ l₂ e => ?_, fun {τ ε} p e => ?_⟩
  · rw [same] at cost ⊢
    obtain ⟨A, a, rfl⟩ := 𝒢.exists_germ A
    have v₀ := θ₀.trans_le l₁; have M₀ := v₀.trans_le l₂
    obtain ⟨T, ρ, Z, Γ, d, ⟨cT, z, on, p, rank, costs⟩, n, obey, fills⟩ := Narrow.exists_fills (v := 2 * v) (M := 2 * M) (θ := c * (θ / v))
      (v' := 8 * rayNum / c * (M * v / θ)) a (.mk ((𝒢.cost₁ a).1 (cost 0)) ((𝒢.cost₂ a).1 (cost 1))) cU (-corner 1 - (1, 0)) h₀ (by positivity) (by positivity)
      (by linarith) (by positivity) (by grw [room, one_mul, l₁, div_self_le_one]) e
    have hρ : 1 - grk Z = ρ := by simp [rank]
    replace costs := costs.mono (H₁' := ρ * (D * (M * v / θ))) (H₂' := ρ * (D * v)) (by grw [← D₁]; apply le_of_eq; ring) (by gcongr _ * ?_; nlinarith)
    refine ⟨T, _, _, d, scalar 𝒢 cT z on (by linarith) (hρ ▸ costs.mono le_rfl (by gcongr; rw [le_div_iff₀ θ₀]; nlinarith)),
      (𝒢.cost₂ z).2 (by rw [rk_germ _ z, hρ]; exact costs.snd), neutral n, obeys 𝒢 cT a z n p rank M₀ (obey.mono fun t h B b o => ?_), fun mean m => ?_⟩
    · grw [h B b o]; gcongr; exacts [ht_nonneg b, by linarith]
    have g : Q.IsFn₂ fun _ => Γ := .const (Θ.neutral_mem n)
    have cont := g.mirror.continuous_taylor z.mirror.toIsFn (div_pos θ₀ pos)
    rw [m.eq (by simpa only [emb _ n z θ₀] using cont.comp' continuous_principalPosition) (bdd n z θ₀), lo, hi, rk_germ _ z, rk_germ _ a, hρ]
    simp only [emb _ n z θ₀]
    rw [integral_principalPosition one_pos le_rfl cont.measurable, sub_zero, one_pow, div_one]
    specialize fills (θ / unit / exp 1) (by simp; field_simp; linarith [small.2])
    rw [← (MeasureTheory.Measure.measurePreserving_neg _).setIntegral_preimage_emb measurableEmbedding_neg,
      show Neg.neg ⁻¹' classBox (-corner 1 - (1, 0)) = classBox (corner 1) by ext; simp only [classBox_eq]; simp [neg_mem_boxAt]] at fills
    rw [← corner_cls (a := 1)]
    have sub : classBox (corner 1) ⊆ boxAt (corner 1) 1 := classBox_eq _ ▸ Set.inter_subset_left
    refine (le_of_eq (by field_simp; ring)).trans (fills.trans (mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_on
      (((g.continuous_taylor z.toIsFn (by positivity)).comp continuous_neg).integrableOn_boxAt.mono_set sub) (cont.integrableOn_boxAt.mono_set sub)
      isOpen_positionBoxOfClasses.measurableSet fun u k => ?_) rayNum.cast_nonneg))
    conv_rhs => rw [← mul_div_cancel₀ (θ / unit) (exp_ne_zero u.1), Reciprocity.taylor_mirror u g z (by positivity)]
    exact g.taylor_mono_depth z.toIsFn (by positivity) (by grw [k.1.2]; simp)
  obtain ⟨T, Z, Γ, -, h⟩ := power (τ / unit) (by positivity) ε e ∅ Set.countable_empty
  have z := h.isFn.mirror; have ρ := sub_pos.2 h.genericRank_lt_one
  have rank : grk (mirror Θ Z) = grk Z := tendsto_nhds_unique (z.tendsto_rk.mono_left Posn.atTop_le_cocompact)
    ((h.isFn.tendsto_rk.comp (Posn.tendsto_neg_atTop.mono_right Posn.atBot_le_cocompact)).congr fun t => ((Θ.tr t).rk_eq (h.isFn.mem _)).symm)
  have le : (1 - grk Z) * (C * (τ / unit)) ≤ (1 - grk (mirror Θ Z)) * (D * τ) := by grw [rank, ← D₂]; apply le_of_eq; ring
  rw [same]
  refine ⟨T, _, _, scalar 𝒢 h.countable z (fun t => Θ.on_tr t (h.isFn.mem _) (h.on_Z _)) (rank ▸ h.genericRank_lt_one) ((h.powerBoundedAtBothEndsCost.mirror h.isFn.mem).mono le le),
    neutral h.neutral, fun mean m => ?_⟩
  have := m.isMean
  have near θ (p : 0 < θ) : (mean fun u => excMod θ (𝓛.emb u (𝒢.germ fun _ => Γ)) (𝓛.emb u (𝒢.germ (mirror Θ Z)))) ∈
      Set.Icc ((1 - grk Z) * (max (1 - τ / θ) 0 - ε)) ((1 - grk Z) * (max (1 - τ / θ) 0 + ε)) := by
    have k := m.ae.mono fun u k => h.taylor (principalPosition u) (by simpa only [lo, hi] using! fst_mem_of_legBox k) _ (div_pos p pos)
    have e u := emb u h.neutral z p
    simp only [mirror_mirror h.isFn.mem, show (mirror Θ fun _ => Γ) = fun _ => Γ from funext fun t => Θ.tr_neutral t h.neutral] at e
    simp only [← e, abs_le, div_div_div_cancel_right₀ pos.ne'] at k
    have b := bdd h.neutral z p
    have c (x : ℝ) : (mean fun _ => x) = x := by simp
    exact ⟨(c _).ge.trans (mean.mono_ae (k.mono fun _ k => by linarith [k.1]) (.const _) b), (c _).le.trans' (mean.mono_ae (k.mono fun _ k => by linarith [k.2]) b)⟩
  rw [rk_germ _ z, rank]
  exact ⟨by simpa [p.ne'] using (near τ p).2, le_trans (by rw [div_mul_cancel_right₀ p.ne']; norm_num) (near (2 * τ) (by positivity)).1⟩

end RankTwoForms.Heights
