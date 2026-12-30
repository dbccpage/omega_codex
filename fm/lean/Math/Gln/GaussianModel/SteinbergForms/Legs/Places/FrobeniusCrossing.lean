import Gln.GaussianModel.SteinbergRankThree.Line.Box.FlowCode
import Gln.GaussianModel.MaassForms.TwoLegs.Square.Chebotarev
import Gln.GaussianModel.Foundations.Motives.Reductions.TypicalPlaces

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory Maass.Legs.Square

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) {ι : Type} [Finite ι] {X : L.Sub ι} {ε : ℝ}

theorem controlled_act_of_mem_field [HasCopies L] (m : N.field X) : SubspaceFamilyCondition (N.act · X) := fun ε e =>
  let ⟨A, a, d, C, h⟩ := Integers.Twist.exists_finiteHeight N m e
  ⟨C, fun z => ⟨_, (h z).1, by rw [(N.act z).dist_eq a m, dist_comm]; exact d.le, (h z).2⟩⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Q : ℝ × PrimePlace L → Prop}

variable (D) in
def thin : Filter (ℝ × PrimePlace L) :=
  .comk (fun S => Tendsto (fun y : ℝ × ℝ => window D 1 y.2 {x | (y.1, x) ∈ S}) ((𝓝[>] 0).curry atTop) (𝓝 0)) (by simpa using tendsto_const_nhds)
    (fun _ h _ s => tendsto_nhds_bot_mono' h fun _ => measure_mono fun _ m => s m)
    fun _ h _ k => tendsto_nhds_bot_mono' ((h.add k).trans_eq (by simp)) fun _ => measure_union_le ..

theorem thin_iff : (∀ᶠ y in thin D, Q y) ↔ ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, ∀ᶠ P in atTop, window D 1 P {x | ¬Q (h, x)} ≤ ε := ENNReal.tendsto_nhds_zero

theorem thin_of_most (h : ∀ᶠ h in 𝓝[>] 0, ∀ᶠ x in most D, Q (h, x)) : ∀ᶠ y in thin D, Q y :=
  thin_iff.2 fun _ e => h.mono fun _ h => (most_iff.2 h 1).eventually_le_const e

theorem most_of_thin (h : ∀ᶠ y in thin D, Q y) : ∀ᶠ x in most D, ∃ h, Q (h, x) := most_of_length one_pos <| ENNReal.tendsto_nhds_zero.2 fun ε e =>
  let ⟨h, k⟩ := (thin_iff.1 h ε e).exists
  k.mono fun _ => le_trans (measure_mono fun _ => mt fun q => ⟨h, q⟩)

variable [HasCopies L]

theorem exists_periods {ℓ : ℝ} (l : 0 < ℓ) : ∃ θ : Classes Θ.primes Z, θ.given = .univ ∧ θ.length = ℓ ∧
    ∀ V ∈ 𝓝 1, ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → (θ.cls x)⁻¹ * u ∈ V := by
  obtain ⟨A, a, f, i⟩ := N.exists_primitive
  obtain ⟨θ, g, c⟩ := N.exists_classes a i
  exact ⟨{ θ with length := ℓ, heavy := g ▸ exists_pos_eventually_le_window_univ _ l }, g, rfl, fun V v => by
    simpa only [θ.pos_cls] using N.asymptotic a i most_le_likely (θ := θ.cls) (by simpa [g, a] using (c a f).tendsto_val 1) v⟩

theorem exists_crossing (m : N.field X) {ℓ : ℝ} (l : 0 < ℓ) (e : 0 < ε) : ∃ h > 0, ∀ z, ∀ᶠ P in atTop, window Θ.primes ℓ P
    {x | ∃ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 ∧ ε < thickDist Θ.primes x (h * Z.exp z) (N.act z X) (N.act (z * u⁻¹) X)} ≤ .ofReal ε := by
  obtain ⟨θ, g, rfl, near⟩ := exists_periods N l
  obtain ⟨h, p, c⟩ := N.crosses θ m (fun V v => ((near V v).and (most_le_likely N.exists_period)).mono fun x ⟨h, u, a, b⟩ => ⟨u, a, b, h u a b⟩) _ (half_pos e)
  refine ⟨h, p, fun z => Symmetry.window_le_of_most e (c z) ?_⟩
  have b := N.act.mem z m
  filter_upwards [near _ (Metric.tendsto_nhds.1 (N.act.tendsto_one b) _ (half_pos e))] with x n ⟨u, per, pos, d⟩
  have n : dist _ _ < _ := n u per pos
  have k := N.act.dist_mul b b ((θ.cls x)⁻¹ * u) 1 u⁻¹
  rw [N.act.one_apply b] at k
  rw [← k, mul_inv_cancel_right, one_mul, N.act.apply_apply _ _ m, N.act.apply_apply _ _ m, dist_comm] at n
  have := d.trans_le (locDist_le_add _ _ _ _ (N.act z X) (N.act (z * (θ.cls x)⁻¹) X))
  exact ⟨g ▸ trivial, by rw [dist_self] at this; unfold thickDist; linarith⟩

theorem crossing (m : N.field X) (e : 0 < ε) : ∀ᶠ y in thin Θ.primes, ∀ z, Z.pos z = 0 → ∀ u ∈ N.act.periods y.2.2, Z.pos u = Real.log y.2.1 →
    thickDist Θ.primes y.2 y.1 (N.act z X) (N.act (z * u⁻¹) X) ≤ ε := by
  replace e : 0 < ε / 3 := by positivity
  obtain ⟨T, t, cover⟩ := Z.isCompact_ker.elim_nhds_subcover _ fun z _ => Metric.tendsto_nhds.1 ((N.act.continuous m).tendsto z) _ e
  have key z (k : z ∈ T) : ∀ᶠ y in thin Θ.primes, ∀ u ∈ N.act.periods y.2.2, Z.pos u = Real.log y.2.1 →
      thickDist Θ.primes y.2 y.1 (N.act z X) (N.act (z * u⁻¹) X) ≤ ε / 3 := thin_iff.2 fun η p => by
    obtain ⟨δ, -, d, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
    obtain ⟨h, p, c⟩ := exists_crossing N m one_pos (lt_min e (ENNReal.ofReal_pos.1 d))
    filter_upwards [Ioo_mem_nhdsGT p] with s q
    refine (c z).mono fun P c => (measure_mono fun x n => ?_).trans (c.trans ((ENNReal.ofReal_le_ofReal (min_le_right ..)).trans l.le))
    simp only [Set.mem_ofPred, not_forall, not_le] at n
    obtain ⟨u, a, b, n⟩ := n
    exact ⟨u, a, b, (min_le_left ..).trans_lt (n.trans_le (monotone_thickDist _ _ _ (by simpa [Flow.exp, (t z k).out] using q.2.le)))⟩
  filter_upwards [T.eventually_all.2 key] with y h z k u a b
  obtain ⟨w, i, d : dist _ _ < _⟩ := Set.mem_iUnion₂.1 (cover k)
  refine (locDist_le_add ..).trans ((add_le_add (h w i u a b) le_rfl).trans ?_)
  rw [N.act.dist_mul m m]; linarith

theorem dense_most {Q : Z → Prop} {r : ℝ} (h : ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → ∀ g, Q (g * u * g⁻¹)) (p : 0 < r) :
    ∀ᶠ z in comap Z.pos atTop, ∃ u, Q u ∧ dist u z < r := by
  have key (z : Z) : ∀ᶠ t in atTop, ∃ u, Q u ∧ dist (u * Z.real (-t)) z < r / 2 := by
    obtain ⟨Y, f, M, lie, δ, d, lift, near⟩ := exists_lie_near N (half_pos p)
    refine (M.dense_periods lie (Q := fun w => ∃ u, (∀ g, Q (g * u * g⁻¹)) ∧ dist (f u) w < δ) ?_ (f z) d).mono fun t ⟨v, w, ⟨u, q, a⟩, c, b⟩ => ?_
    · filter_upwards [h, most_le_likely near, most_le_likely N.exists_period] with x h near ⟨u, a, e⟩ w b e' using ⟨u, h u a e, near u a w b (e.trans e'.symm)⟩
    obtain ⟨y, k, l⟩ := lift z (u * Z.real (-t)) w c (by
      rw [map_mul, f.map_real]; linarith [dist_triangle (f u * Y.real (-t)) (v * Y.real (-t)) w, dist_mul_right (f u) v (Y.real (-t))])
    obtain ⟨g, rfl⟩ := isConj_iff.1 k.symm
    exact ⟨_, q g, by rwa [mul_assoc, ← Z.real_comm, ← mul_assoc, dist_mul_right, mul_assoc, dist_mul_left]⟩
  obtain ⟨T, -, cover⟩ := Z.isCompact_ker.elim_nhds_subcover _ fun z _ => Metric.ball_mem_nhds z (half_pos p)
  filter_upwards [(T.eventually_all.2 fun z _ => key z).comap Z.pos] with z h
  obtain ⟨w, i, d : dist _ _ < _⟩ := Set.mem_iUnion₂.1 (cover (Z.pos_phase z))
  refine (h w i).imp fun u => And.imp_right fun l => ?_
  rw [← dist_mul_right u z (Z.real (-Z.pos z)), ← Z.real_comm _ z]
  exact (dist_triangle_right _ (Z.phase z) w).trans_lt (by linarith)

variable {N} in
theorem group_le {F : Type} [Field F] [NumberField F] {A : SteinbergRankThree.Artin Z F} {div} (t : A.IsTrue N div) {T : Subgroup Z} (c : IsClosed (T : Set Z))
    (real : ∀ t, Z.real t ∈ T) (h : ∀ᶠ x in most Θ.primes, ∀ 𝔭, x ∈ selecting Θ.primes div 𝔭 → ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → u ∈ T) :
    A.group ≤ T := fun z k => by
  refine (mul_mem_cancel_left (real (-Z.pos z))).1 <| N.facts.subgroup (H := T.subgroupOf Z.ker) (g := ⟨_, Z.pos_phase z⟩) (c.preimage continuous_subtype_val)
    fun ι _ X m fix => ?_
  replace fix u (k : u ∈ T) : N.act u X = N.act (Z.real (Z.pos u)) X := by
    have : N.act (Z.phase u) X = X := fix ⟨_, Z.pos_phase u⟩ (mul_mem (real _) k : Z.phase u ∈ T)
    conv_rhs => rw [← this, N.act.apply_apply _ _ m, ← Z.real_comm, Z.real_mul_phase]
  let θ := SteinbergRankThree.Line.Flowing.classes Z t.factors
  have code : θ.IsCode fun y => N.act (Z.real (Z.pos y)) X := by
    refine ⟨(N.act.uniformContinuous m).comp (Z.isometry_real.uniformContinuous.comp Z.lipschitz_pos.uniformContinuous),
      fun ε e => (controlled_act_of_mem_field N m ε e).imp fun C k y => by simpa [Flow.exp] using k (Z.real (Z.pos y)), fun ε e => ?_⟩
    refine (exists_crossing N m θ.zero_lt_length (half_pos e)).imp fun s => And.imp_right fun c y =>
      Symmetry.window_le_of_most e (c (Z.real (Z.pos y))) ?_
    filter_upwards [h, most_le_likely N.exists_period] with x h ⟨u, a, b⟩ ⟨g, d⟩
    obtain ⟨𝔭, s⟩ := Set.mem_iUnion.1 g
    refine ⟨u, a, b, (half_lt_self e).trans ?_⟩
    rw [fix _ (mul_mem (real _) (inv_mem (h 𝔭 s u a b)))]
    simpa [Flow.exp, θ.pos_cls, b] using d
  obtain ⟨w, p, e⟩ := t.code code (fun _ => N.act.mem _ m) (.of_forall (Set.subset_iUnion _)) z k
  simpa [p, m, Z.phase_apply] using e (Z.real (-Z.pos z))

end SteinbergForms.Legs
