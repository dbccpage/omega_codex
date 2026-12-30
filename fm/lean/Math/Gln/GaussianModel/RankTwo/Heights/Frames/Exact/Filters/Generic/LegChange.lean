import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.BoxCovers
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.LangtonLattices
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Absorption

namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Bases Cuts

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {X : Sys Ω} {a : Fin 2 → ℝ} {ε Λ : ℝ}

theorem hull_act_le (m : Member) (x : X.Over S.const ⊤) (a0 : ∀ i, 0 < a i) (l : 0 ≤ Λ) :
    S.hull ((S.act m).sysMap X) (fun i => m.scale i * a i) (m.scale 0 * m.scale 1 * Λ) ≤ m.scale 0 * m.scale 1 * S.hull X (2 * a ·) Λ := by
  obtain ⟨s, -, box⟩ := exists_boxes S fun i => (a0 i).le
  obtain ⟨B, b⟩ := S.variety.family.exists_box (a := 1) (by simp)
  let φ := (S.act m).sysMap.compLeft ℕ
  obtain ⟨V, v, v'⟩ : ∃ V, S.variety.family.Box V a ∧ S.variety.family.Box (φ V) fun i => m.scale i * a i :=
    ⟨fun n => S.prod (s n), by simpa using box 1 id Nat.hyperfilter_le_atTop, box m id Nat.hyperfilter_le_atTop⟩
  have y := S.variety.modest x; have w := v.even.over; have s0 := mul_pos (m.pos 0) (m.pos 1); have pos (i) := mul_pos (m.pos i) (a0 i)
  obtain ⟨L⟩ := S.nonempty_layerBase (𝓕 := S.variety.family) (fun _ => rfl) (X := Sum.elim (V ^ · : ℕ → _) fun j : ℕ => V ^ 2 * ((fun _ => X) * B ^ j))
    (Sum.rec w.pow fun j => (w.pow 2).mul (y.over.mul (b.even.over.pow j)))
  have t (j : ℕ) : S.variety.family.IsPad (L.O * V ^ (j + 1)) L.κ _ := L.isPad (j := .inl _) (Stable.box_pow v _) fun i => mul_pos (by positivity) (a0 i)
  have o {Z} (z : S.variety.family.Over Z) : S.variety.family.Over (φ Z) := z.mono fun _ => S.over_act.2
  have base := L.box.even.over
  generalize hσ : m.scale 0 * m.scale 1 = σ at s0 ⊢
  have e {Z} (z : S.variety.family.Over Z) {Λ} (l : 0 ≤ Λ) : S.variety.family.hullIn (φ Z) (L.κ · * σ⁻¹) Λ = σ * S.variety.family.hullIn Z L.κ (Λ / σ) := by
    rw [hullIn_unit (o z) L.pos (inv_pos.2 s0) l, div_inv_eq_mul, mul_comm]
    exact congrArg (σ * limUnder _ ·) (funext fun _ => congrArg (· / _) S.hull_act)
  have r := (o base).rational (a := 0) fun i Λ => le_of_forall_gt_imp_ge_of_dense fun ε e =>
    (o base).tilt_le Λ.cast_nonneg <| ((L.small _ (div_pos e (m.pos i))).and base).mono fun n ⟨h, z⟩ => by
      have k := Diagonals.Scale.tilt_layer S (m := m) (Λ := Λ * 1) (L.s n) (L.prices n).1.le ((L.prices n).1.trans (L.prices n).2).le (by positivity) i
      rw [← show L.O n = layerOf S.const _ _ _ from L.eq n] at k
      exact k.trans (by rw [← le_div_iff₀' (m.pos i), div_le_iff₀ z.pos]; simpa using h.2)
  have flat (j : ℕ) (Λ) (l : 0 ≤ Λ) : S.variety.family.hullIn (φ (L.O * V) * φ V ^ j) (L.κ · * σ⁻¹) Λ =
      min ((j + 1) ^ 2 * (m.scale 0 * a 0 * (m.scale 1 * a 1))) Λ := by
    rw [← map_pow, ← map_mul, mul_assoc L.O, ← pow_succ', e (base.mul (w.pow _)) l, (t j).hullIn_eq (by positivity), mul_min_of_nonneg _ _ s0.le,
      mul_div_cancel₀ _ s0.ne', Fin.prod_univ_two, ← hσ]
    congr 1; push_cast; ring
  have κ0 (n) := mul_pos (L.pos n) (inv_pos.2 s0)
  have pad : S.variety.family.IsPad (φ (L.O * V)) (L.κ · * σ⁻¹) fun i => m.scale i * a i := ⟨pos, κ0,
    by simpa using ((r.1.even_zero fun i => (r.2 i).antisymm (Varieties.deg_nonneg ..)).box (i := 0) (by simp)).mul v',
    by simpa using flat 0 _ (mul_pos (pos 0) (pos 1)).le, absorbed_of_pows v' pos (o (base.mul w)) κ0 flat⟩
  have q := mul_nonneg s0.le l
  refine (hull_eq_family (V := S.variety) (S.over_act.2 x) v' pos q).trans_le ((pad.hull_le ((o w).mul (o y.over)) q).trans_eq ?_)
  rw [← map_mul, ← map_mul, e ((base.mul w).mul (w.mul y.over)) q, mul_div_cancel_left₀ _ s0.ne', ← mul_assoc, mul_assoc L.O, ← sq,
    (t 1).hullIn_eq_hullAt b (y.fits (t 1) b fun j => by rw [mul_assoc L.O]; exact L.absorbed (.inr j)) y l]
  simp

theorem covers_of_near {k : SubField Ω} {N N' A A' : Ω.Sub Unit} (r : k.Rich) (n : k N) (n' : k N') (e : exc N' A' = exc N A) (p : 0 < exc N A)
    (h : dist N N' + dist A A' ≤ ε * exc N A) : Sys.Covers k ε (sys N' A') (sys N A) := fun M m Λ l => by
  obtain ⟨C, c, -, -, sup, rank⟩ := r.exists_compl_in (le_baseConstantPart n') n
  have key : (sys N A' * M).raw k Λ ≤ (sys N' A' * M).raw k Λ + Λ * (dist N N' * M.rank) := by
    obtain ⟨P, B, R, h₁, h₂, h₃, h₄, o, b, rfl⟩ := M.exists_apart₄ N N' C A'
    grw [sys_mul h₁ h₄ o b, sys_mul h₂ h₄ o b, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, ← excess_le_dist₂, ← rank, ← excess_le_rk₂ C A', ← excess_inf_sup_of_on_compl₂ h₃ h₄ o b,
      ← unnormalisedHull_le_mul (k.inf c (Sys.over_sys.1 m).1) l, ← unnormalisedHull_sup_le l, ← (On.indep_compl h₂ o).sup_inf (On.indep_compl h₃ o)]
    · exact unnormalisedHull_mono l le_rfl (inf_le_inf_right _ (sup.ge.trans (sup_le_sup_right inf_le_left _))) le_rfl
    all_goals exact exc_nonneg ..
  have q := m.pos; have f := Sys.mul_le_add_inf (M := M) n m.source l A A'
  have o {N A} (n : k N) (p : 0 < exc N A) := ((Sys.over_sys (F := ⊤)).2 ⟨n, trivial, p⟩).mul m
  grw [key, inf_le_right, excess_le_dist₂, dist_comm A', (o n p).raw_eq_rank_mul_hull, (o n' (e ▸ p)).raw_eq_rank_mul_hull] at f
  simp only [Sys.rank_mul, Sys.rank_sys, e] at f
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left h (mul_nonneg l q.le)]) (mul_pos p q)

variable {E : Lin} [Tensor E] [Complete E] [IsRich E] {j : SitedFieldEmbedding S.const.lin E}

theorem ratio_neg (u) : ratio (-u) = (ratio u)⁻¹ := by ext : 1 <;> simp [ratio, funext_iff, Leg.exp_neg, -LogLeg.ofMain_apply]

theorem continuous_act (𝓛 : Legs S j) (A : Ω.Sub Unit) : Continuous fun u => S.act (ratio u)⁻¹ A := by
  refine SitedFieldEmbedding.continuous_adjoin (fun u => S.act (ratio u)⁻¹) (fun X c => ?_) (fun m => ?_) (S.generate.ge (X := A) trivial)
  · have h := (𝓛.continuous_emb (j (S.const.toLin X))).comp continuous_neg
    rw [Metric.continuous_iff] at h ⊢
    simpa only [Function.comp_def, 𝓛.emb_act _ c, Emb.dist_eq, S.const.toLin.dist_eq (S.const_act _ c) (S.const_act _ c), ratio_neg] using h
  · simpa only [S.act_member] using S.continuous_member.comp' (Component.Frames.continuous_div_ratio m)

theorem eventually_legs {α : Type*} {l : Filter α} {P : α → MainLog → Prop} (c : ℝ) (h : ∀ v, ∀ᶠ p in l ×ˢ 𝓝 v, P p.1 p.2) : ∀ᶠ x in l, ∀ u, ‖u‖ ≤ c → P x u :=
  have : ∀ᶠ p in l ×ˢ 𝓝ˢ (Metric.closedBall 0 c), P p.1 p.2 := (isCompact_closedBall ..).mem_prod_nhdsSet_of_forall fun v _ => h v
  this.curry.mono fun _ h u k => h.self_of_nhdsSet u (mem_closedBall_zero_iff.2 k)

theorem eventually_net (𝓛 : Legs S j) (x : X.Over S.const ⊤) (e : 0 < ε) (c : ℝ) : ∀ᶠ t : Finset _ in atTop, ∀ u, ‖u‖ ≤ c →
    let Y := (fn S j).sysMap ((S.act (ratio u)⁻¹).sysMap X)
    ∃ Z ∈ t, Z.Over (surface S j).const (surface S j).field ∧ Sys.Covers (surface S j).const ε Z Y ∧ Sys.Covers (surface S j).const ε Y Z := by
  refine eventually_legs c fun v => ?_
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have o (u) := over_sysMap (j := j) ((S.over_act (m := (ratio u)⁻¹)).2 x)
  have t (A) := tendsto_iff_dist_tendsto_zero.1 ((continuous_act 𝓛 A).tendsto v)
  have p := (Sys.over_sys.1 x).2.2
  filter_upwards [(eventually_ge_atTop {(fn S j).sysMap ((S.act (ratio v)⁻¹).sysMap (sys N A))}).prod_mk
    (((t N).add (t A)).eventually_le_const (u := ε * exc N A) (by simpa using mul_pos e p))] with ⟨t, u⟩ ⟨m, d⟩
  refine ⟨_, Finset.singleton_subset_iff.1 m, o v, ?_⟩
  simp only [SitedFieldEmbedding.sysMap_sys, Sys.over_sys] at o ⊢
  constructor <;> refine covers_of_near (surface S j).rich (o _).1 (o _).1 (by simp only [Emb.excess_hom_eq]) (o _).2.2 ?_ <;>
    simpa only [Emb.excess_hom_eq, Emb.dist_eq, dist_comm] using d

end RankTwoForms.Heights.ExactFrameFilter
