import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.Defs
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.SummandBound

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Heights Points Set ValuedField Fixed MeasureTheory
open Heights.Cuts (small)

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)
  {V : Set Lattices.Lat} {ε : ℝ}

theorem field_fn (A : Ω.Sub Unit) : (surface S j).field (fn S j A) := let ⟨e, h⟩ := exists_change S j; h A ▸ e.field trivial

theorem exists_val (u) (A : Ω.Sub Unit) : ∃ B, 𝓛.Values u (fn S j A) B ∧ (On used A → ∀ z, On used (B z)) := by
  by_cases o : On used A
  · exact (𝓛.exists_values_on u (field_fn A) ((fn S j).on o)).imp fun _ h => ⟨h.1, fun _ => h.2⟩
  · exact (𝓛.exists_values u (field_fn A)).imp fun _ h => ⟨h.1, (o · |>.elim)⟩

def val (A : Ω.Sub Unit) : 𝓛.Q.P → 𝓛.K.Sub Unit := (exists_val 𝓛 0 A).choose

theorem eventually_near (A : Ω.Sub Unit) (e : 0 < ε) : ∀ᶠ u in 𝓝 0, ∀ {B}, 𝓛.Values u (fn S j A) B → (𝓛.Q.w fun z => dist (B z) (val 𝓛 A z)) ≤ ε := by
  have b (u) := (exists_val 𝓛 u A).choose_spec.1
  filter_upwards [(𝓛.tendsto_dist (field_fn A) b 0).eventually_le_const e] with u h B k
  refine (Weight.mono _ fun z => dist_triangle _ ((exists_val 𝓛 u A).choose z) _).trans ?_
  rwa [Weight.map_add, ((𝓛.generic_points u).values_iff (b u).points).1 k.points, zero_add]

namespace Params
omit [Complete E] [IsRich E]

theorem tendsto_ε : Tendsto (Params.ε (E := E)) params (𝓝[>] 0) := fun _ h => eventually_params.2 (Eventually.mono h fun _ m => by simpa using ⟨∅, fun _ _ => m⟩)

theorem eventually_pos : ∀ᶠ π : Params E in params, 0 < π.θ := eventually_params.2 (.of_forall fun _ => eventually_nhdsWithin_of_forall fun _ p => by simp [mem_Ioi.1 p])

theorem eventually_legs {p : MainLog → Prop} (h : ∀ᶠ u in 𝓝 0, p u) : ∀ᶠ π : Params E in params, ∀ u ∈ legBox 0 π.u₀, p u ∧ u ∈ legBox 0 π.ε :=
  eventually_params.2 (eventually_nhdsWithin_of_forall fun _ e => .of_forall fun _ => (eventually_legBox h e).mono fun _ k => .of_forall fun _ => k)

theorem eventually_mem (X) : ∀ᶠ π : Params E in params, X ∈ π.t :=
  eventually_params.2 (.of_forall fun _ => .of_forall fun _ => .of_forall fun _ => (eventually_ge_atTop {X}).mono fun _ l => l (by simp))

end Params

theorem prob_plane (m : MeasurableSet V) : 𝓛.Q.w.prob (𝓛.Q.plane ⁻¹' V) = volume.real V :=
  (𝓛.Q.law (measurable_const.indicator m) ((Bdd.const 1).indicator V)).trans (integral_indicator_one m)

variable (V) in
def SatisfiedByFixedFrame (q : SubspacePairCondition Ω) : Prop := ∃ 𝒜 : Finset (Fin 2 → ℝ), (∀ a ∈ 𝒜, ∀ k, 0 < a k) ∧ ∀ᶠ π in params, ∀ ⦃κ⦄ ⦃T : Form 𝓛⦄, π.IsBase κ T →
  ∃ Γ Γ', q.Fits 𝓛.toSizes Γ Γ' ∧ ∀ ⦃u Y⦄, π.Lifted V 𝒜 κ T u Y → κ * T.rank * (q.rank * q.m) * π.θ ≤
    (𝓛.Q.w.restrict (𝓛.Q.plane ⁻¹' q.U)).lenHull (q.Λ * κ) (lat (Y ⊓ 𝓛.emb u (Γ ⊓ Γ'))) fun z => modulo π.θ (𝓛.emb u T.N ⊓ T.B u z ⊔ val 𝓛 (q.A ⊔ q.A') z)

@[simps] def zones (a b c : ℕ) (d : a ≠ b := by decide) (d' : c ≠ a := by decide) (s : zone a ∪ zone b ∪ zone c ⊆ used := by grind) : Zones :=
  ⟨zone a, zone b, zone c, by simp [countable_zone], by simp [(disjoint_zone c a d').sdiff_eq_left, infinite_zone], disjoint_zone a b d, s⟩

variable {𝓛}

set_option maxHeartbeats 1000000 in
theorem eventually_lift_satisfies_condition (poised : 𝓛.Q.Poised 𝓛.Q.w) (seeds : 𝓛.HasSeeds) (meas : MeasurableSet V) (c c' : Leg) (ε0 : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ p in Descent.late, ∀ q : SubspacePairCondition Ω,
      q.Asks S V c c' a p ε ∧ c * a ≤ q.ρ' ∧ c' * a / 2 ≤ q.ρ ∨ q.Asks S Vᶜ c c' a p ε ∧ c * a / 2 ≤ q.ρ' ∧ c' * a ≤ q.ρ ∨
        q.Asks S univ c c' a p ε ∧ 1 ≤ q.ρ * (1 - rk q.A) ∧ 1 ≤ q.ρ' * (1 - rk q.A') → SatisfiedByFixedFrame 𝓛 V q := by
  classical
  have c0 := c.pos; have c1 := c'.pos
  obtain ⟨τ, ⟨t0, t1⟩, -, t2⟩ := ((small one_pos).and (small (ε := ε / 60))).exists
  obtain ⟨e, ⟨e0, e1⟩, -, e2⟩ := ((small t0).and (small (ε := (τ ^ 2 / 5) ^ 2))).exists
  obtain ⟨ζ, ⟨z0, z1⟩, -, z2⟩ := ((small (ε := e / 16)).and (small (ε := (e / 2) ^ 3 / 393))).exists
  have wing {k : ℝ} (p : 0 < k) (i) := (tendsto_id.const_mul_atTop p).eventually
    ((eventually_hasKernelBlockPair poised seeds meas c c' e0 (e1.trans t1) i).and ((tendsto_id.const_mul_atTop z0).eventually_ge_atTop 2))
  filter_upwards [wing c0 true, wing c1 false, eventually_gt_atTop 0] with a ⟨w, (big : 2 ≤ ζ * (c * a))⟩ ⟨w', (big' : 2 ≤ ζ * (c' * a))⟩ a0
  obtain ⟨⟨b, b0, w⟩, b', b1, w'⟩ := And.intro (w (c' * a) (by positivity)) (w' (c * a) (by positivity))
  filter_upwards [w, w', eventually_serves (a := fun _ => 2) (x := ![c * a, c' * a]) (μ := c * a * (c' * a)) poised c c' (fun _ => two_pos) (half_pos e0)
      (by linarith) z0 (by linarith) (Fin.forall_fin_two.2 ⟨.inr big, .inr big'⟩) (by positivity) (by gcongr ?_ * ?_ <;> simp; positivity),
    eventually_narrow S j (a := fun _ => 2) (x := ![c * a, c' * a]) (μ := c * a * (c' * a)) c c' (fun _ => two_pos)
      (Fin.forall_fin_two.2 ⟨(mul_pos c0 a0).le, (mul_pos c1 a0).le⟩) (half_pos e0) (by linarith) (by
        change (2 + c * a) * (2 + c' * a) ≤ _
        have two : ζ ≤ 2 := by linarith
        linear_combination (2 + c' * a) * big + (1 + ζ) * c * a * big' + c * c' * a ^ 2 * (4 * z1 + ζ * two))] with p w w' serves narrow q h
  obtain ⟨U, asks⟩ : ∃ U, q.Asks S U c c' a p ε := by obtain h | h | h := h <;> exact ⟨_, h.1⟩
  have eq : sys ⊤ (fn S j q.A') = Heights.prod S j (blocksFor c c' p ![c * a, 0]) := by
    simpa [blocksFor, mul_div_mul_left _ _ c0.ne', sysMap_prod] using congrArg (fn S j).sysMap asks.snd
  have eq' : sys ⊤ (fn S j q.A) = Heights.prod S j (blocksFor c c' p ![0, c' * a]) := by
    simpa [blocksFor, mul_div_mul_left _ _ c1.ne', sysMap_prod] using congrArg (fn S j).sysMap asks.fst
  have o := (fn S j).on q.on_A'; have o' := (fn S j).on q.on_A
  have r0 : 0 < 1 - rk q.A' := by have k := (eq ▸ over_prod S j _).pos; rw [Sys.rank_sys] at k; simpa [exc] using k
  have r1 : 0 < 1 - rk q.A := by have k := (eq' ▸ over_prod S j _).pos; rw [Sys.rank_sys] at k; simpa [exc] using k
  rw [show ![c * a, c' * a] = ![c * a, 0] + ![0, c' * a] by simp, blocksFor_add (by simp [Fin.forall_fin_two]), Heights.prod_add, ← eq, ← eq'] at serves narrow
  refine ⟨{b, b'}, by simp [b0, b1], ?_⟩
  filter_upwards [w _ _ _ eq eq' o (by grind), w' _ _ _ eq' eq o' (by grind), Params.tendsto_ε.eventually (serves.and (narrow.and (small e0))), Params.eventually_pos,
    Params.eventually_legs (eventually_near 𝓛 (q.A ⊔ q.A') (mul_pos t0 (mul_pos r1 r0))), Params.eventually_mem (sys ⊤ (fn S j q.A') * sys ⊤ (fn S j q.A))]
    with π w w' ⟨serves, narrow, _, ε1⟩ θ0 near list κ T base
  have κ0 := base.frame.pos; have oN := base.valid.source_on; have oA := base.valid.kernel_on; have oN' := (Fun.const E).on oN
  have apart : Disjoint (zone 3 ∪ zone 4 ∪ zone 7) (zone 1 ∪ zone 2 ∪ zone 6) := by simp [disjoint_zone]
  have off : Disjoint (zone 3 ∪ zone 7 ∪ zone 1 ∪ zone 6) T.sites := base.off.mono_left (by grind)
  obtain ⟨R, le, oR, rel⟩ := exists_rel 𝓛 (N := T.N) (A := T.A ⊔ fn S j q.A' ⊔ fn S j q.A) (T := T.sites ∪ zone 3 ∪ zone 1) (by
    have k := narrow.fits base.frame list
    rwa [← mul_assoc (sys _ _), sys_mul oN' oA (Class.top _) (by sites), sys_mul (S := T.sites ∪ zone 3) (by sites) (by sites) (Class.top _) (by sites),
      inf_top_eq, inf_top_eq] at k : Fits S j (e / 2) (c * a * (c' * a) * κ) _) (by sites) (by sites)
  obtain ⟨Γ, Γ', fits, key⟩ : ∃ Γ Γ', q.Fits 𝓛.toSizes Γ Γ' ∧ ∀ ⦃u Y F F'⦄, π.Lifted V {b, b'} κ T u Y → Copy 𝓛 u ⊤ (fn S j q.A') F ∧ F.sites = zone 3 ∪ zone 7 →
      Copy 𝓛 u ⊤ (fn S j q.A) F' ∧ F'.sites = zone 1 ∪ zone 6 → ∀ ⦃N⦄, T.space u * F * F' = N → N.IsRel 𝓛.Q.w (𝓛.emb u R) (e / 2) (c * a * (c' * a) * κ) →
      N.toSample₂.BalancedAt 𝓛.Q.w π.θ e (c * a * (c' * a) * κ) → lat Y ≤ N.lat → ∃ J, Full N J ∧ N.share 𝓛.Q.w (depthOn π.θ (𝓛.Q.plane ⁻¹' q.U)ᶜ) J ≤ π.θ * e ∧
        c * a * (c' * a) * κ * N.rank * π.θ * (𝓛.Q.w.prob (𝓛.Q.plane ⁻¹' q.U) - 52 * τ) ≤ len (lat (Y ⊓ 𝓛.emb u (Γ ⊓ Γ')) ⊓ J) (N.zero π.θ (𝓛.emb u R)) := by
    obtain ⟨Γ', Γ, g', g, one⟩ := w.fills (z := zones 3 4 7) (z' := zones 1 2 6) (𝒜 := {b, b'}) w' base apart (by simp) (by simp) le oR (by simpa using r0)
      (by simpa using r1) (mul_pos c0 a0) (mul_pos c1 a0) θ0 t0 t1 e0.le ε1 e2
    obtain ⟨Δ, Δ', d, d', two⟩ := w'.fills (z' := zones 3 4 7) (z := zones 1 2 6) (𝒜 := {b, b'}) w base apart.symm (by simp) (by simp) le
      (union_right_comm T.sites _ _ ▸ oR) (by simpa using r1) (by simpa using r0) (mul_pos c1 a0) (mul_pos c0 a0) θ0 t0 t1 e0.le ε1 e2
    rw [show planeSide 𝓛 V true = 𝓛.Q.plane ⁻¹' V by simp [planeSide]] at one
    rw [show planeSide 𝓛 V false = 𝓛.Q.plane ⁻¹' Vᶜ by ext; simp, mul_comm ((c' : ℝ) * _)] at two
    simp only [id, (fn S j).rk_eq, inf_comm Γ'] at one two g g' d d'
    obtain ⟨h, x, y⟩ | ⟨h, x, y⟩ | ⟨h, x, y⟩ := h <;> rw [h.set]
    · refine ⟨Γ, Γ', ⟨g.1, g'.1, g.2.1, g'.2.1, by grw [← y]; exact g.2.2, by grw [← x]; exact g'.2.2⟩, fun u Y F F' l f f' N n r _ _ => ?_⟩
      have := r.valid.rank_pos
      exact (one l f f' n r).imp fun _ k => ⟨k.1, k.2.1, le_trans (by gcongr; norm_num) k.2.2⟩
    · refine ⟨Δ, Δ', ⟨d.1, d'.1, d.2.1, d'.2.1, by grw [← y]; exact d.2.2, by grw [← x]; exact d'.2.2⟩, fun u Y F F' l f f' N n r _ _ => ?_⟩
      have := r.valid.rank_pos
      exact (two l f' f ((mul_right_comm ..).trans n) r).imp fun _ k => ⟨k.1, k.2.1, le_trans (by gcongr; norm_num) k.2.2⟩
    refine ⟨⊤, ⊤, ⟨Class.top _, Class.top _, Class.top _, Class.top _, by simpa, by simpa⟩, fun u Y F F' l f f' N n r bal le => ?_⟩
    obtain ⟨⟨J, full, s, k⟩, J', full', s', k'⟩ := And.intro (one l f f' n r) (two l f' f ((mul_right_comm ..).trans n) r)
    have mono (G J) := len_mono_left (inf_le_inf_right J (lat_mono (inf_le_left (a := Y) (b := G)))) (N.zero π.θ (𝓛.emb u R))
      ((inf_le_of_left_le le).trans_within (Full.zero r _).within)
    have := r.valid.rank_pos
    refine ⟨_, .lat r.valid, by simp [r.valid.share_self 𝓛.Q.w fun z => (depthOn_mem θ0 _ z).1]; positivity, ?_⟩
    rw [preimage_compl] at s' k'; rw [compl_compl] at s'
    rw [inf_top_eq, (𝓛.emb u).map_top, inf_top_eq, inf_eq_left.2 le]
    linear_combination k.trans (mono ..) + k'.trans (mono ..) + len_add_len_le (isRel_mono r (half_le_self e0.le)) bal le full full' (𝓛.Q.plane ⁻¹' V) +
      c * a * (c' * a) * κ * N.rank * (s + s' + π.θ * (6 * e1 + 𝓛.Q.w.prob_le_one (𝓛.Q.plane ⁻¹' univ) - prob_add_prob_compl₂ 𝓛.Q.w (𝓛.Q.plane ⁻¹' V)))
  refine ⟨Γ, Γ', fits, fun u Y l => Weight.le_lenHull _ fun I i within => ?_⟩
  obtain ⟨F, f, eF⟩ := exists_copy_on 𝓛 eq o (countable_zone _) (countable_zone 7) (zones 3 4 7).infinite.2 u
  obtain ⟨F', f', eF'⟩ := exists_copy_on 𝓛 eq' o' (countable_zone _) (countable_zone 6) (zones 1 2 6).infinite.2 u
  have d : Disjoint F.sites F'.sites := by rw [eF, eF']; sites
  have d' : Disjoint T.sites (F.sites ∪ F'.sites) := by rw [eF, eF']; sites
  have hT := base.copy u; have ff := f.mul f' d; have all := hT.mul ff d'
  have bal := serves base.frame list (near u l.leg).2 θ0 hT.holds (by convert l.balanced using 2; norm_num) ff.valid
    (by simpa [Space.toSample_mul f.valid f'.valid d] using f.reduces.mul f'.reduces) d'
  rw [mul_div_cancel₀ _ two_ne_zero] at bal; rw [← sup_assoc] at all
  have eq : (T.space u * (F * F')).lat = (T.space u).lat := congrArg lat all.source
  have le := (lat_mono l.le).trans eq.ge; have le' := (lat_mono (inf_le_left (b := 𝓛.emb u (Γ ⊓ Γ')))).trans le
  replace rel := rel all (by simp only [Space.mul_sites, Form.space_sites, eF, eF']; sites)
  obtain ⟨J, full, s, k⟩ := key l ⟨f, eF⟩ ⟨f', eF'⟩ (mul_assoc ..) rel bal le
  have h₁ := le_len_add_share (isRel_mono rel (half_le_self e0.le)) bal le' full i within (𝓛.Q.plane ⁻¹' q.U)
  have h₂ := lenShare_le_whole (𝓛.Q.w.restrict (𝓛.Q.plane ⁻¹' q.U)) hT.valid (b := val 𝓛 (q.A ⊔ q.A')) (eq ▸ i.trans le')
    (fun z => On.compl (ff.valid.kernel_on z) d') (fun z => On.compl ((exists_val 𝓛 0 _).choose_spec.2
      (Class.sup _ (On.mono q.on_A (by grind)) (On.mono q.on_A' (by grind))) z) base.off.symm) θ0.le
  have h₃ := (𝓛.Q.w.restrict_le (𝓛.Q.plane ⁻¹' q.U) (fun z => dist ((F * F').kernel z) (val 𝓛 (q.A ⊔ q.A') z)) (by fun_prop) fun _ => dist_nonneg).trans
    ((near u l.leg).1 (B := (F * F').kernel) (by rw [(fn S j).map_sup, sup_comm]; exact ff.values))
  have h₄ := all.valid.lenShare_eq (𝓛.Q.w.restrict (𝓛.Q.plane ⁻¹' q.U)) (fun _ => π.θ) I
  rw [← share_depthOn (i.trans le'), Space.vanish, eq] at h₄
  replace h₂ := h₄.ge.trans h₂
  have m := asks.hull; have : 0 < T.rank := hT.valid.rank_pos
  rw [← asks.set, ← prob_plane 𝓛 q.measurable, asks.price] at m
  simp only [Space.mul_rank, f.rank, f'.rank, Form.space_rank, (fn S j).rk_eq] at k h₁ h₂
  rw [asks.price, SubspacePairCondition.rank]
  linear_combination (norm := skip) k + h₁ + c * c' * a ^ 2 * κ * (h₂ + π.θ * T.rank * h₃) +
    κ * T.rank * (1 - rk q.A) * (1 - rk q.A') * (π.θ * m + c * c' * a ^ 2 * (s + π.θ * (4 * e1 + 60 * t2 + 3 * t0)))
  simp only [Form.space_source, Form.space_kernel]; linarith only

end RankTwoForms.Lift.Near
