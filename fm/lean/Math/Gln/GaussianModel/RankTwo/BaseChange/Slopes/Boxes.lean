import Gln.GaussianModel.RankTwo.BaseChange.Slopes.AuxiliarySystemsOfHeight
import Gln.GaussianModel.MaassForms.Variety.StableHull.Existence
import Gln.GaussianModel.MaassForms.Variety.Cut.Degree
import Gln.GaussianModel.MaassForms.Variety.Cut.PoissonTaylor

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {x ε η Λ : ℝ}

theorem eventually_tilt (h : Height k F) {X : Sys Ω} (o : X.Over k F) (e : 0 < ε) : ∀ᶠ b in atTop, h.tilt X b ≤ ε * b := by
  have p := half_pos (mul_pos e o.pos)
  obtain ⟨B, b, d⟩ := Degrees.dense.exists_dist_lt (h.emb (X.source ⊓ X.kernel)) p
  rw [dist_comm] at d
  filter_upwards [eventually_ge_atTop 0, (tendsto_id.atTop_mul_const p).eventually_ge_atTop (ht B)] with c c0 (big : _ ≤ c * _)
  rw [Height.tilt, div_le_iff₀ o.pos]
  linear_combination tiltHt_le c0 b (h.emb (X.source ⊓ X.kernel)) + big + c * d.le

structure Fine (h : Height k F) (x : ℝ) (s : Finset (Ω.Sub Unit)) (R : Set Site) (η : ℝ) (P : Pad Ω) : Prop where
  mem : F P.A
  off : On Rᶜ P.A
  even : IsEven ⊤ (h.emb P.A) x η η
  full : x - η ≤ P.cost k x (⊥ : Ω.Sub Unit)
  flat : ∀ Y ∈ s, F Y → rk Y < 1 → ∃ V D, V.Over k F ∧ 0 < D ∧ h.Even V D η η ∧ Flat k (sys ⊤ Y * sys ⊤ P.A * V) (P.κ * D) η

variable [Complete Ω]

theorem exists_fine {h : Height k F} (r : k.Rich) {p : Pad Ω → Prop} (e : ∀ᶠ P in good h x, p P) :
    ∃ s R η, R.Countable ∧ 0 < η ∧ ∀ P, Fine h x s R η P → p P := by
  let l := atTop.bind fun s => Site.large.bind fun R => (𝓝[>] 0).bind fun η => 𝓟 {P | Fine h x s R η P}
  have ev {p : Pad Ω → Prop} : (∀ᶠ P in l, p P) ↔ ∀ᶠ s in atTop, ∀ᶠ R in Site.large, ∀ᶠ η in 𝓝[>] 0, ∀ P, Fine h x s R η P → p P := .rfl
  suffices f : IsFrame h x l by
    obtain ⟨s, e⟩ := (ev.1 (e.filter_mono (le_sSup f))).exists
    obtain ⟨R, c, e⟩ := Site.exists_large e
    obtain ⟨η, e⟩ := exists_small e
    exact ⟨s, R, η, c, e⟩
  refine ⟨ev.2 (.of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ f => f.mem),
    fun c => ev.2 (.of_forall fun _ => (Site.eventually_subset c).mono fun _ l => .of_forall fun _ _ f => On.mono f.off (compl_le_compl l)),
    fun {η} e => ev.2 (.of_forall fun _ => .of_forall fun _ => (small (ε := η) id).mono fun _ l P f => ?_),
    fun {η} e => ev.2 (.of_forall fun _ => .of_forall fun _ => (small (ε := η) id).mono fun _ l _ f => (sub_le_sub_left l _).trans f.full),
    fun {Y ν γ} y ν0 g g1 => ev.2 ?_⟩
  · exact (even_top h f.mem).1 (((even_top h f.mem).2 f.even).mono l l)
  filter_upwards [eventually_finset_mem_atTop Y] with s m
  filter_upwards [eventually_on Y] with R o
  filter_upwards [small (ε := γ ^ 3 / 2 * ν) id, small (ε := γ ^ 3 / 2) id, small (ε := γ * (γ / 2)) id] with η e₁ e₂ e₃ P f
  have κ0 := P.κ_pos
  obtain z | z := (exc_nonneg ⊤ (Y ⊔ P.A)).eq_or_lt
  · intro S B s _ b _
    rw [unnormalisedHull_eq_zero s (by positivity) (le_top.trans (excess_eq_zero₂.1 z.symm)), ← z]
    have := ht_nonneg b; have := exc_nonneg (h.emb S) B; have := exc_nonneg B (h.emb (Y ⊔ P.A))
    positivity
  obtain ⟨V, D, v, D0, e, fl⟩ := f.flat Y m y ((rk_mono le_sup_left).trans_lt (by simpa using z))
  rw [sys_mul (Class.top _) o (Class.top _) f.off, inf_idem] at fl
  exact castelnuovo r (Sys.over_sys.2 ⟨k.top, Class.sup _ y f.mem, z⟩) v g g1 ν0 κ0 D0 (e.mono e₁ e₂) (fl.mono (by positivity) e₃)

omit [Complete Ω] in
theorem Pad.cost_auxiliarySystem_value_eq_corank_mul_hull (P : Pad Ω) {Y : Ω.Sub Unit} (i : Indep Y P.A) (l : 0 ≤ Λ) :
    P.cost k Λ Y = (1 - rk Y) * ((sys ⊤ Y * sys ⊤ P.A).hull k (Λ * P.κ) / P.κ) := by
  obtain ⟨S, y, a⟩ := i
  have := Sys.rank_mul_hull (X := sys ⊤ Y * sys ⊤ P.A) (Sys.source_mem_mul (k := k) (by simp) (by simp)) (mul_nonneg l P.κ_pos.le)
  conv_rhs at this => rw [sys_mul (Class.top _) y (Class.top _) a, inf_idem, Sys.raw_sys_eq_unnormalisedHull]
  have p := P.r_pos
  simp only [Pad.cost, pow_unit, ← this, Sys.rank_mul, Sys.rank_sys, excess_top_unit, Pad.r] at p ⊢
  field_simp

variable (V : Variety Ω (Fin 2)) (i : Fin 2)

theorem eventually_good (x0 : 0 < x) {p : Pad Ω → Prop} (e : ∀ᶠ P in good (V.height i) x, p P) {Y : Ω.Sub Unit} (y : V.field Y) (y1 : rk Y < 1)
    (l : 0 ≤ Λ) (ε0 : 0 < ε) :
    ∀ᶠ b in atTop, ∃ P, p P ∧ |P.cost V.const Λ Y - (1 - rk Y) * (V.hull (sys ⊤ Y) (Function.update (fun _ => b) i x) (Λ * b) / b)| < ε := by
  classical
  have r : V.const.Rich := ⟨V.packings, V.swaps.mono le_rfl V.le⟩
  obtain ⟨o, ne, two⟩ : ∃ o, o ≠ i ∧ Finset.univ = {i, o} := by clear e; revert i; decide
  obtain ⟨s, R, η, c, η0, fine⟩ := exists_fine r (e.and (good_indep _ x Y))
  obtain ⟨δ, δ0, flat⟩ := exists_small (eventually_flat (V.height o) r η0)
  obtain ⟨θ, θ0, θη, θδ, θ₁, θ₂⟩ := exists_small ((small (ε := η) id).and <| (small (ε := δ) id).and <|
    (small (ε := δ) fun θ => 3 * θ * (1 + θ) ^ 2).and (small (ε := δ) fun θ => (1 + θ) ^ 3 - 1))
  dsimp at θη θδ
  let s' := (insert Y (insert ⊥ s)).filter fun Z => V.field Z ∧ rk Z < 1
  have ov (Z : s') : (sys ⊤ Z.1).Over V.const V.field := by simpa using (Finset.mem_filter.1 Z.2).2
  filter_upwards [eventually_ge_atTop 1, eventually_all.2 fun Z => eventually_tilt (V.height o) (ov Z) θ0] with b b1 tilt
  have b0 : 0 < b := by linarith
  have pos (j) : 0 < Function.update (fun _ => b) i x j := by rw [Function.update_apply]; positivity
  obtain ⟨T, κ, t, H⟩ := exists_isPad (𝓕 := V.family) (X := fun (Z : s') _ => sys ⊤ Z.1) (fun Z => .of_forall fun _ => ov Z) pos
  let Y' : s' := ⟨Y, by simp [s', y, y1]⟩
  have t₁ := ((tendsto_hullIn t.box.even.over t.unit_pos (mul_pos x0 b0).le).div_const b)
  have t₂ := ((tendsto_hullIn (t.box.even.over.mul (Y := fun _ => sys ⊤ Y) (.of_forall fun _ => ov Y')) t.unit_pos (mul_nonneg l b0.le)).div_const b).const_mul (1 - rk Y)
  rw [show V.family.hullIn T κ (x * b) = x * b by simpa only [two, Finset.prod_pair ne.symm, Function.update_self, Function.update_of_ne ne] using t.full,
    mul_div_cancel_right₀ _ b0.ne'] at t₁
  rw [(H Y').2 _ (by positivity), show V.family.hullAt (fun _ => sys ⊤ Y'.1) (Function.update (fun _ => b) i x) (Λ * b) = V.hull (sys ⊤ Y) (Function.update (fun _ => b) i x) (Λ * b) by
    simp only [hullAt, Varieties.lim, Variety.family_term, Variety.family_unit, mul_one, one_pow, div_one]; exact tendsto_const_nhds.limUnder_eq] at t₂
  obtain ⟨n, oT, eT, eT', full, near, abs⟩ := (t.box.even.over.and <| (t.box.even.even i η η0).and <| (t.box.even.even o θ θ0).and <|
    (t₁.eventually_const_le (sub_lt_self x η0)).and <| (Metric.tendsto_nhds.1 t₂ ε ε0).and (eventually_all.2 fun Z => (H Z).1 θ θ0)).exists
  simp only [Varieties.const, Varieties.field, Variety.family_unit, Variety.family_term, mul_one, Function.update_self, Function.update_of_ne ne,
    Pi.mul_apply, div_div] at oT eT eT' full near abs
  have κ0 := t.unit_pos n
  obtain ⟨J, j, eJ, evJ⟩ := Cut.even_fill r oT eT η0.le
  obtain ⟨g, off⟩ := exists_on_compl c J
  have eq : sys ⊤ (perm g J) = sys ⊤ J := by simpa using sys_perm g ⊤ J
  have hull {X : Sys Ω} (x : V.const X.source) {Λ} (l : 0 ≤ Λ) : (X * sys ⊤ (perm g J)).hull V.const Λ = (T n * X).hull V.const Λ := by
    simpa only [eq, eJ, pow_one, mul_comm] using Cut.hull_fill r oT.source x 1 l
  let P : Pad Ω := ⟨perm g J, κ n * b, by simpa [← eJ] using oT.pos.trans_eq (Cut.rank_fill r oT.source).symm, by positivity⟩
  suffices f : Fine (V.height i) x s R η P by
    refine ⟨P, (fine P f).1, ?_⟩
    rw [P.cost_auxiliarySystem_value_eq_corank_mul_hull (fine P f).2 l, hull (by simp) (mul_nonneg l P.κ_pos.le), show Λ * P.κ = Λ * b * κ n by ring]
    exact near
  refine ⟨V.field.perm_mem g j, off, (even_top _ (V.field.perm_mem g j)).1 (eq ▸ (even_top (V.height i) j).2 evJ), ?_,
    fun Z m z z1 => ?_⟩
  · rw [P.cost_auxiliarySystem_value_eq_corank_mul_hull .bot_left x0.le, hull (by simp) (mul_pos x0 P.κ_pos).le, show x * P.κ = x * b * κ n by ring]
    simpa [← Sys.one_def, rk_bot] using full
  let Z' : s' := ⟨Z, by simp [s', m, z, z1]⟩
  obtain ⟨W, D, D0, box, fl⟩ := abs Z'
  have Di := D0 i; have Do := D0 o
  refine ⟨W i, D i, box.over i, Di, (box.same i).mono θη θη, ?_⟩
  have src := ((ov Z').mul (box.over i)).source
  rw [Flat, mul_right_comm (sys ⊤ Z), show P.κ * D i = κ n * D i * b by ring, hull src (by positivity), hull src (by positivity)]
  have θb : θ ≤ θ * b := le_mul_of_one_le_right θ0.le b1
  have bl := (((eT'.block oT).mono θb (le_max_left θ b) le_rfl).mul
    (((Height.block_of_tilt (ov Z') b0 (tilt Z') (mul_comm ..).le).mono le_rfl (le_max_right θ b) le_rfl).mul
      (((box.other ne).block (box.over i)).mono θb (le_max_left θ b) le_rfl)))
  simp only [add_zero] at bl
  refine flat (box.over o) b0 Do (by positivity) (bl.mono (by linear_combination b * θ₁) le_rfl (by linear_combination θ₂))
    ((box.same o).mono (θb.trans (by gcongr)) θδ) (Flat.mono ?_ (by positivity) θδ)
  simpa only [Flat, two, Finset.prod_pair ne.symm, mul_assoc] using fl

theorem good_neBot (x0 : 0 < x) : (good (V.height i) x).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m =>
  let ⟨_, P, h⟩ := (eventually_good V i x0 m (Class.bot _) (by simp [rk_bot]) le_rfl one_pos).exists
  ⟨P, h.1⟩

end RankTwoForms.Slopes
