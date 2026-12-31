import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.ReadingSeparatesNumbers
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.Sheets
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.RealScalarAction
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Existence
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.PolesAndAgreement

open Filter Topology FontaineMazurTheory.Traces FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Fine

variable (B : Base) (w : NumberField.InfinitePlace B.E)

theorem exists_multiplies {Λ : DepthSpace} {G : Ground Λ} [Registers G] {I : Type} {S : Scale I} (t : I → ℕ)
    [S.Moderate fun i => B.Digits (t i)] (E : Elements S fun _ => G.points.innerPairing) :
    ∃ M, Multiplies E (fun i => seedMul B w (t i)) M ∧
      (E.value fun i => t i * (2 * Real.log ‖B.radix w‖)) ≤ E.rank (M 1) := by
  refine ⟨.mk' (fun b => E.mul t fun _ => Pi.single w b) fun a b => ?_, ⟨fun b => (inferInstance : E.IsDefHom (E.mul t fun _ => Pi.single w b)),
    fun a b z => ?_, fun _ => (Scale.isAlmostHom_mul ..).represents_graph.isCrudeSubgroup, fun _ => E.group_graphOf_mul ..⟩,
    (E.rank_mul_single t w (b := fun _ => 1) (C := 1) one_pos (by simp) (by simp)).ge⟩
  · ext z
    simpa only [Pi.single_add, AddMonoidHom.add_apply] using E.mul_add_apply t (fun _ => Pi.single w a) (fun _ => Pi.single w b) z
  · simp only [AddMonoidHom.mk'_apply, E.mul_mul t (Scale.mild_const _) (Scale.mild_const _), Pi.single_mul]

theorem exists_dist_seedMul_le : ∃ C : ℝ, ∀ (P : Points) t b, ∀ᶠ b' in 𝓝 b,
    dist (P.noise fun z : B.Digits t × B.Digits t => z.2 - seedMul B w t b' z.1)
      (P.noise fun z => z.2 - seedMul B w t b z.1) ≤ C := by
  refine ⟨√(4 * Real.log (B.ball (B.radius + 1 + B.radius)).card), fun P t b => ?_⟩
  let f (z : B.Digits t) (b : ℂ) : B.Space := Pi.single w b * (B.radix ^ t * B.seed z)
  have cont z : Continuous (f z) := (continuous_single (A := fun _ => ℂ) w).mul continuous_const
  filter_upwards [eventually_all.2 fun z => Metric.tendsto_nhds.1 ((cont z).tendsto b) 1 one_pos] with b' near
  have uniform b : IsUniform fun z : B.Digits t × B.Digits t => z.2 - seedMul B w t b z.1 :=
    isUniform_snd.comp_equiv (shearBy (seedMul B w t b)).symm
  rw [Points.noise_dist_infoSubWhole]
  refine Real.le_sqrt_of_sq_le ((P.dist_info_sq_le (uniform b') (uniform b)
    (fun z => B.floor (f z.1 b) - B.floor (f z.1 b')) fun x y e => Points.eq_iff_eq_of_sub_eq ?_).trans ?_)
  · simp only [sub_sub_sub_cancel_left, seedMul, Base.mul, ← Submodule.Quotient.mk_sub, ← map_sub]
    exact congrArg _ (congrArg _ e)
  rw [← Set.ncard_coe_finset]
  gcongr
  refine logRange_le_log_ncard (Finset.finite_toSet _) fun z => B.mem_ball.2 ?_
  rw [map_sub, ← dist_eq_norm', ]
  grw [dist_triangle4 _ (f z.1 b') (f z.1 b), (near z.1).le, dist_eq_norm', dist_eq_norm, B.norm_sub_floor_le,
    B.norm_sub_floor_le]

namespace Seed

variable (M : Type) [AddCommGroup M] [Module B.Adic M] [Module.Free B.Adic M] [Module.Finite B.Adic M]

structure Case where
  {δ : ℝ}
  {t n : ℕ}
  le : t ≤ n
  {P : Points}
  {x : P.Point (B.Level M n × B.Digits t)}
  {l : P.Point (B.Level M t × B.Digits t)}
  vector : IsVectorUpTo (δ * t) (B.shift t n) x
  form : IsFormUpTo (δ * t) l
  β : P.Pairing
  [isLocal : β.IsLocal]
  s : B.Level M t →+ B.Level M t
  bijective : Function.Bijective s
  (b b' : ℂ)

attribute [instance] Case.isLocal

variable {B M} {I : Type*} (c : I → Case B M)

noncomputable abbrev Case.pole (c : Case B M) := vectorPole c.β (B.shift c.t c.n) c.x

noncomputable abbrev Case.miss (c : Case B M) (b : ℂ) :=
  Fine.miss c.β ((B.shift c.t c.n).comp c.s) c.x c.l (seedMul B w c.t b)

noncomputable def scale : Scale I :=
  .littleO (comap (fun i => ((c i).δ, (c i).t)) (𝓝 0 ×ˢ atTop)) (fun i => (c i).t) (fun _ => by positivity)
    (tendsto_natCast_atTop_atTop.comp tendsto_comap.snd)

instance {N : Type} [AddCommGroup N] [Module B.Adic N] [Module.Free B.Adic N] [Module.Finite B.Adic N] :
    (scale c).Moderate fun i => B.Level N (c i).t :=
  ⟨inferInstance, Scale.bounded_of_le (Module.finrank B.Adic N * B.unit) fun i => by
    rw [B.log_card_level, scale, Scale.littleO_size]; linarith⟩

theorem inequalities (E : Elements (scale c) fun i => (c i).β) :
    let v := E.value fun i => (c i).pole
    let f := E.value fun i => formPole (c i).β (c i).l
    let m := E.value fun i => (c i).miss w (c i).b
    0 ≤ v ∧ 0 ≤ f ∧ -v ≤ m ∧ E.rank (E.mul (fun i => (c i).t) fun i => Pi.single w ((c i).b - (c i).b')) ≤
      2 * v + f + m + E.value fun i => (c i).miss w (c i).b' := by
  have small : (scale c).Small fun i => (c i).δ * (c i).t := fun ε pos =>
    (tendsto_comap.fst.eventually_le_const pos).mono fun i h => mul_le_mul_of_nonneg_right h (by positivity)
  let ι i := (B.shift (c i).t (c i).n).comp (c i).s
  have inj i : Function.Injective (ι i) := (B.shift_injective (c i).le).comp (c i).bijective.1
  have hx := (small.isApproxSubgroupOn_of_upTo fun i => (c i).vector).of_range (fun i => (ι i).prodMap (.id _))
    fun i a => ⟨((c i).s a.1, a.2), rfl⟩
  have hl := (small.isApproxSubgroupOn_of_upTo fun i => (c i).form).isCrudeSubgroup fun _ a => ⟨a, rfl⟩
  have pole i : (c i).pole = vectorPole (c i).β (ι i) (c i).x := by
    simp only [vectorPole, ι, AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.2 (c i).bijective.2,
      ← AddMonoidHom.range_eq_map]
  have agree (b : I → ℂ) := E.value_agreement hx inj hl (θ := fun i => seedMul B w _ (b i))
    (Scale.isAlmostHom_mul ..).represents_graph.isCrudeSubgroup (E.group_graphOf_mul ..)
  let mul (b : I → ℂ) := E.mul (fun i => (c i).t) fun i => Pi.single w (b i)
  have sub : (mul fun i => (c i).b - (c i).b') = (mul fun i => (c i).b) - mul fun i => (c i).b' := by
    ext z
    simp only [mul, Pi.single_sub, E.mul_sub_apply, AddMonoidHom.sub_apply]
  let X := E.groupOn (fun i => (c i).x) fun i => (ι i).prodMap (.id _)
  have a := E.dim_le_add_pole X
  have b := E.dim_mono (X := E.agreeing X (E.group fun i => (c i).l) (mul fun i => (c i).b)) inf_le_left
  have d := E.dim_agreeing_add_le X (E.group fun i => (c i).l) (mul fun i => (c i).b) (mul fun i => (c i).b')
  simp only [pole, E.value_vectorPole hx inj, E.value_formPole hl, miss, Scale.Ruler.value_sub]
  rw [← sub] at d
  unfold Elements.entropy at a d
  exact ⟨E.dim_nonneg _, E.dim_nonneg _, by linarith! [agree fun i => (c i).b],
    by linarith! [agree fun i => (c i).b, agree fun i => (c i).b']⟩

theorem eventually_le (f : I → ℝ) {ε : ℝ} (pos : 0 < ε) (h : ∀ E : Elements (scale c) fun i => (c i).β, E.value f ≤ 0) :
    ∀ᶠ a in 𝓝 0 ×ˢ atTop, ∀ i, ((c i).δ, (c i).t) = a → f i ≤ ε * (c i).t :=
  eventually_comap.1 (Scale.small_of_elements _ h ε pos)

end Seed

theorem exists_isSound (M : Type) [AddCommGroup M] [Module B.Adic M] [Module.Free B.Adic M] [Module.Finite B.Adic M]
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ᶠ t : ℕ in atTop, ∀ n ≥ t, ∀ (P : Points)
      (x : P.Point (B.Level M n × B.Digits t)) (l : P.Point (B.Level M t × B.Digits t)),
      IsVectorUpTo (δ * t) (B.shift t n) x → IsFormUpTo (δ * t) l →
      IsSound (ε * t) C (t * (2 * Real.log ‖B.radix w‖)) (seedMul B w t) (B.shift t n) x l := by
  have h₁ := Seed.eventually_le (fun c : Seed.Case B M => c) (fun c => -c.pole) hε fun E => by
    simpa using (Seed.inequalities w _ E).1
  have h₂ := Seed.eventually_le (fun c : Seed.Case B M => c) (fun c => -formPole c.β c.l) hε fun E => by
    simpa using (Seed.inequalities w _ E).2.1
  have h₃ := Seed.eventually_le (fun c : Seed.Case B M => c) (fun c => -c.pole - c.miss w c.b) hε fun E => by
    simpa using (Seed.inequalities w _ E).2.2.1
  have h₄ := Seed.eventually_le (fun c : {c : Seed.Case B M // ‖c.b - c.b'‖ ∈ Set.Icc C⁻¹ (C + C)} => c.1)
    (fun c => c.1.t * (2 * Real.log ‖B.radix w‖) -
      (2 * c.1.pole + formPole c.1.β c.1.l + c.1.miss w c.1.b + c.1.miss w c.1.b')) hε fun E => by
    have h := (Seed.inequalities w _ E).2.2.2
    rw [E.rank_mul_single _ w (inv_pos.2 hC) (fun c => c.2.1) fun c => c.2.2] at h
    simpa only [E.value_sub, E.value_add, E.value_const_mul, map_ofNat, sub_nonpos] using h
  obtain ⟨δ, pos, h⟩ := (h₁.and (h₂.and (h₃.and h₄))).curry.exists_gt
  refine ⟨δ, pos, h.mono fun t ⟨h₁, h₂, h₃, h₄⟩ n le P x l hx hl =>
    ⟨fun β _ => ?_, fun β _ => ?_, fun β _ s b hs _ => ?_, fun β _ s b b' hs hb hb' far => ?_⟩⟩
  · exact neg_le.1 (h₁ ⟨le, hx, hl, β, .id _, Function.bijective_id, 0, 0⟩ rfl)
  · exact neg_le.1 (h₂ ⟨le, hx, hl, β, .id _, Function.bijective_id, 0, 0⟩ rfl)
  · have := h₃ ⟨le, hx, hl, β, s, hs, b, 0⟩ rfl
    dsimp only [Seed.Case.pole, Seed.Case.miss] at this
    linarith
  · have := h₄ ⟨⟨le, hx, hl, β, s, hs, b, b'⟩, far, norm_sub_le_of_le hb hb'⟩ rfl
    dsimp only [Seed.Case.pole, Seed.Case.miss] at this
    linarith

end FontaineMazurTheory.Fine
