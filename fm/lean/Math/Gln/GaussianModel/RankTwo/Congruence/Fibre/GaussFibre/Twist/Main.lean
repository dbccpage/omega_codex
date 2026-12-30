import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Twist.PieceLift
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Twist.EventualFrames

noncomputable section
namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Heights.Complete Filter Topology MeasureTheory Twist
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P}

theorem Twist.exists_copy {N : Frame K P} {C : K.Mod Unit} {U : Set Site} {k : ℝ} (w) (n : N.Valid) (i : C ≤ N.lat) (j : twist k N.lat ≤ C) (d : Chart C)
    (u : U.Countable) : ∃ (N' : Frame K P) (C' : _) (d' : Chart C'), N'.Valid ∧ N'.pair = N.pair ∧ N'.rank = N.rank ∧ Disjoint U N'.sites ∧ d'.Sits N'.sites ∧
      Covers w N'.toSpace k 0 C' ∧ d'.fibre N'.kernel C' = d.fibre N.kernel C := by
  obtain ⟨S, s, o⟩ := d.exists_sits
  obtain ⟨g, off⟩ := Site.exists_disjoint (n.countable.union s) u
  let N' : Frame K P := ⟨⟨g '' (N.sites ∪ S), perm g N.source, fun z => perm g (N.kernel z), N.rank⟩, N.κ⟩
  have v : N'.Valid := ⟨⟨(n.countable.union s).image g, On.image (On.inl n.source_on) g, fun z => On.image (On.inl (n.kernel_on z)) g,
    by simpa [N'] using n.rank_eq, n.rank_pos⟩, n.κ_pos⟩
  have := n.hasLim
  have o : (d.copy g).Sits N'.sites := (o.mono Set.subset_union_right).copy g
  refine ⟨N', _, d.copy g, v, by simp [N', Frame.pair, Space.toSample₂], rfl, off, o,
    .of_le w v.toValid (by simpa [-move_le_move_iff] using (move g).mono i) o.lies (by simpa [-move_le_move_iff] using (move g).mono j), ?_⟩
  rw [d.fibre_self, ← d.plain_copy _ g, ← Chart.fibre_self]

theorem twoStep [Counted 𝓢] (𝓕 : Frames 𝓢) : TwoStep 𝓕 := fun ε pε => by
  obtain ⟨θ, pθ, rfl⟩ : ∃ θ > 0, ε = 4 * θ := ⟨ε / 4, by positivity, by ring⟩
  have small : ∀ᶠ ζ in 𝓝 0, (θ + 3 * ζ) * (1 + 5 * ζ + θ) < θ * (1 + 2 * θ) := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by nlinarith)
  filter_upwards [nhdsWithin_le_nhds small, self_mem_nhdsWithin] with ζ small (pζ : 0 < ζ) n ⟨n0, n1⟩ a b m pa pb hm
  obtain ⟨s, ps, ms, θs⟩ := exists_height (m 0 ⊔ m 1) θ
  obtain ⟨b', eb⟩ : ∃ b', b' = s - b + n + 2 * ζ := ⟨_, rfl⟩
  have pos (j) : 0 ≤ s - m j := fun Λ => sub_nonneg.2 ((Fin.forall_fin_two (p := (m · ≤ s))).2 (sup_le_iff.1 ms) j Λ)
  have mean (j) : ∫ Λ, (s - m j : Level) Λ < b' := by
    simp [integral_sub (integrable_const s) (m j).integrable_of_isFiniteMeasure]; linarith [(hm j).2]
  have pb' : 0 < b' := (integral_nonneg (pos 0)).trans_lt (mean 0)
  obtain ⟨a', pa', sections⟩ := ((eventually_gt_atTop 0).and (Filter.eventually_all.2 fun j => exists_exactly 𝓕 (pos j) (mean j))).exists
  filter_upwards [eventually_gt_atTop 0, hull_le_ruling 𝓕 (b := b + b' + ζ) (θ := θ + 3 * ζ) (k := b + b') (u := θ * (n + 2 * θ)) (add_pos pa pa')
    (by positivity) (by linarith) ps.le (by linarith) (by linarith) (by subst eb; nlinarith)] with A pA top Λ pΛ
  obtain ⟨η, pη, top⟩ := top (Λ * A) (by positivity)
  obtain ⟨δ, pδ, δη, δθ⟩ : ∃ δ > 0, δ < η / 4 ∧ Λ * (δ / θ + 8 * δ) < 2 * θ :=
    ((gt_mem_nhds (by positivity)).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  refine ⟨δ, pδ, ?_⟩
  filter_upwards [eventually_valid, 𝓕.eventually_mul pa pb pa' pb' (𝓕.eventually_mul (add_pos pa pa') (add_pos pb pb') pA pζ top)]
    with X x late steady M hM c J hJ
  have := x.hasLim
  have steady : 𝓢.g.Steady (c.ker X.kernel) := (c.sample_steadyUnderRelations_ker_of_steady (sup_le (hM 0).le (hM 1).le) steady).steady
  obtain ⟨J, j, rfl⟩ := exists_lift hJ
  obtain ⟨R, r, eR⟩ := exists_lift (le_refl (c.leads (M 1)))
  rw [le_inf_iff, lat_le_lat_iff, ← act_le_iff] at j r
  obtain ⟨τ, ⟨pτ, τθ⟩, l₀, l₁⟩ := (Eventually.and (Ioo_mem_nhdsGT (lt_min pθ one_pos))
    ((eventually_smallExponentMeanLeak_le steady ⊥ (mul_pos pδ x.rank_pos)).and (eventually_smallExponentMeanLeak_le steady J (mul_pos pδ x.rank_pos)))).exists
  rw [lt_min_iff] at τθ
  obtain ⟨S, cS, oc, oJ, oR⟩ : ∃ S : Set Site, S.Countable ∧ c.Sits (X.sites ∪ S) ∧ On (X.sites ∪ S) J ∧ On (X.sites ∪ S) R :=
    have ⟨_, p, _, _⟩ := c.exists_sits; have ⟨_, q, _⟩ := exists_on J; have ⟨_, r, _⟩ := exists_on R
    ⟨_, p.union (q.union r), ⟨by sites, by sites⟩, by sites, by sites⟩
  let X' : Frame K P := { X with sites := X.sites ∪ S }
  have x' : X'.Valid := ⟨⟨x.countable.union cS, On.inl x.source_on, fun z => On.inl (x.kernel_on z), x.rank_eq, x.rank_pos⟩, x.κ_pos⟩
  have cM : Covers 𝓢.g X'.toSpace (b + ζ) δ (M 0 ⊔ M 1) := ⟨x'.toValid, sup_le (hM 0).le (hM 1).le, (hM 0).within.trans_le le_sup_left, oc.lies,
    (𝓢.g.lenShare_mono (fun _ => sup_le_sup_right le_sup_left _) le_rfl (.sup_left (.const (twist_within_iff.2 (hM 0).within)))).trans (hM 0).gauss⟩
  have := 𝓕.neBot_frames pa' pb'
  obtain ⟨H, h, xh, late, G⟩ := exists_off (late.and (Filter.eventually_all.2 fun j => sections j τ pτ.le _ (mul_pos pτ pδ))) x'.countable
  choose G g using G
  filter_upwards [eventually_valid, Complete.eventually_all (late (xh.mono_left Set.subset_union_left))] with N₀ v late C₀ hi lo d₀
  obtain ⟨N, C, d, v, eN, er, off, od, cC, ef⟩ := Twist.exists_copy 𝓢.g v hi lo d₀ (x'.countable.union h.countable)
  obtain ⟨xn, hn⟩ := Set.disjoint_union_left.1 off
  have top := late N eN v (Set.disjoint_union_left.2 ⟨xn.mono_left Set.subset_union_left, hn⟩)
  rw [toSpace_smul (X := H), mul_comm X.toSpace, mul_smul, show b + b' + (θ + 3 * ζ) = θ + (b + ζ + 2 * ζ + b') by ring] at top
  have := v.hasLim; have := v.κ_pos; have := v.rank_pos; have := x.rank_pos
  have up {i J} (j : c.φ.act (lat J) ≤ M i) (k : M i ≤ M 0 ⊔ M 1) (o : On X'.sites J) := cM.mul_le x' v xn cC (j.trans k) (Lies.act (lies_lat.2 o) oc.φ)
    ((x.defect_mono 𝓢 j le_rfl le_rfl (hM i).le.within).trans (hM i).defect)
  obtain ⟨j₁, j₂, j₃⟩ := up j.2 le_sup_left oJ
  obtain ⟨r₁, r₂, r₃⟩ := up r.2 le_sup_right oR
  have sum := pieces_le (v.smul x'.toValid xn) h (Set.disjoint_union_left.2 ⟨xh, hn.symm⟩) (add_zero δ ▸ cM.mul cC xn) j₁ r₁ j₂ r₂ j₃ r₃ (g 0) (g 1) pb'.le pτ τθ.1.le
    (by positivity) fun Z z k => top Z z (k.trans (by nlinarith))
  have piece {R J} (r j i i') := hull_piece_le 𝓢.g (R := R) (J := J) (Λ := Λ * A * N.κ) oc (od.mono xn.subset_compl_left) x'.kernel_on
    (fun z => On.compl (v.kernel_on z) xn) r j i i' cC.excess_span_kernel_eq_rank pτ.le (by positivity)
  have u₀ := piece (J := ⊥) oJ (by sites) j.1 bot_le
  have u₁ := piece oR oJ r.1 j.1
  simp only [X', toSpace_smul, κ_smul, Space.mul_rank, funext (Space.mul_kernel _ _), Lax.map_bot, lat_bot, act_bot, bot_mul_eq, sup_bot_eq] at u₀ u₁ sum
  grw [l₀] at u₀; grw [l₁] at u₁
  rw [← eR, ← ef, ← er, ← show N.κ = N₀.κ from congrArg Prod.snd eN, ← mul_assoc Λ]
  have := mul_le_mul_of_nonneg_left δθ.le (show 0 ≤ τ * A * N.κ * X.rank * N.rank by positivity)
  rw [add_div, mul_assoc θ, mul_div_cancel_left₀ _ pθ.ne', mul_div_assoc] at sum
  exact le_of_mul_le_mul_left (by linarith) pτ

end RankTwoForms.Congruence.Fibre
