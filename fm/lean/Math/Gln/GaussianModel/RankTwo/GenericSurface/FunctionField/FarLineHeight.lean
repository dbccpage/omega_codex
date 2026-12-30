import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.RankTwo.GenericSurface.UltrapowerEmbedding
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.LetterSymmetries

noncomputable section
namespace RankTwoForms.Generic
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology Lin.Sub

variable {τ : Scale} {L L' : Lin} [World L] [World L'] {W : AllFields τ L} {Y : Coordinate W} {Ω : Lin} [Tensor Ω] {S : Members Ω} {I ι : Type} [Finite ι]
  {𝒰 : Ultrafilter I} {c : I → ℝ} {d t ε : ℝ}

theorem ht_of_tilts {Z : L.Sub ι} (h : Tendsto (tiltHt · Z) atTop (𝓝 d)) : Bdl Z ∧ ht Z = d := by
  have le {t} (p : 0 ≤ t) : tiltHt t Z ≤ d := ge_of_tendsto h ((eventually_ge_atTop t).mono fun _ l => tiltHt_mono p l Z)
  obtain ⟨b, l⟩ : Bdl Z ∧ ht Z ≤ d := (Degrees.closed d).closure_subset <| Metric.mem_closure_iff.2 fun ε pos => by
    have p : 0 ≤ (|d| + 1) / ε := by positivity
    obtain ⟨B, b, -, e⟩ := exists_tiltHt' p Z
    replace e := e.trans_le (le p)
    refine ⟨B, ⟨b, by nlinarith [dist_nonneg (x := B) (y := Z)]⟩, lt_of_mul_lt_mul_left ?_ p⟩
    rw [div_mul_cancel₀ _ pos.ne', dist_comm]
    linarith [le_abs_self d, Degrees.ht_nonneg b]
  exact ⟨b, l.antisymm (le_of_tendsto h ((eventually_ge_atTop 0).mono fun _ p => tiltHt_le_ht p b))⟩

variable (Λ : EquivariantLimit 𝒰 (fun _ => L) c L')

theorem tilt_limit {X : I → L.Sub ι} [HasLim X] {Z} (z : Λ.To X Z) (p : 0 ≤ t) (h : ∀ᶠ i in 𝒰, |tiltHt (t * c i) (X i) / c i - d| ≤ ε) : |tiltHt t Z - d| ≤ ε := by
  have q i := mul_nonneg p (Λ.pos i).le
  have div i (a b : ℝ) : (a + t * c i * b) / c i = a / c i + t * b := by field [(Λ.pos i).ne']
  simp only [abs_sub_le_iff] at h ⊢
  constructor
  · obtain ⟨S, s, x⟩ := HasLim.exists_on X
    choose B b o e using fun i => exists_tiltHt' (q i) (X i)
    have l : ∀ᶠ i in 𝒰, Bdl (B i) ∧ ht (B i) / c i ≤ d + ε - t * dist (B i) (X i) := h.mono fun i h => ⟨b i, by rw [← e, div] at h; linarith [h.1]⟩
    obtain ⟨A, a⟩ := Λ.exists_lim_of_on s (fun i => o i _ (x i)) (.of_ht_le (l.mono fun i h => ⟨h.1, h.2.trans (sub_le_self _ (by positivity))⟩))
    have := a.ht_le_of_tendsto l (((a.tendsto_dist z).const_mul t).const_sub _)
    linarith [tiltHt_le p this.1 Z, this.2]
  refine sub_le_comm.1 (le_tiltHt fun A b => le_of_forall_pos_le_add fun η pos => ?_)
  obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt pos (1 + 2 * t)
  obtain ⟨B, a⟩ := Λ.exists_to A
  obtain ⟨i, h, ⟨C, k, u, v⟩, w⟩ := (h.and (((Λ.ht_le_iff a).1 ⟨b, le_rfl⟩ δ pos).and ((a.tendsto_dist z).eventually_le_const (lt_add_of_pos_right _ pos)))).exists
  have := div_le_div_of_nonneg_right (tiltHt_le (q i) k (X i)) (Λ.pos i).le
  grw [div, dist_triangle C (B i), u, v, w] at this
  linarith [h.2]

theorem exists_neutral_limit {k : SubField Ω} (j : PartialFieldEmb k L) (n : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, k X → Neutral (j X)) :
    ∃ σ : PartialFieldEmb k L', ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, k X → Λ.To (fun _ => j X) (σ X) := by
  have t {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : k X) : Λ.To (fun _ => j X) (Λ.lim fun _ => j X) :=
    let ⟨_, s, o⟩ := exists_on (j X)
    Classical.epsilon_spec (Λ.exists_lim_of_on s (fun _ => o) (.of_ht_le (C := 0) (.of_forall fun _ => ⟨(n x).1, by simp [(n x).2]⟩)))
  exact ⟨{
    toFun X := Λ.lim fun _ => j X
    map_inf x y := j.map_inf x y ▸ ((t x).inf (t y)).lim_eq
    map_map f _ x := j.map_map f x ▸ ((t x).map f).lim_eq
    map_comap f _ x := j.map_comap f x ▸ ((t x).comap f).lim_eq
    rk_eq x := (tendsto_nhds_unique (t x).tendsto_rk tendsto_const_nhds).trans (j.rk_eq x)
    map_perm g _ x := j.map_perm g x ▸ (Λ.to_perm g (t x)).lim_eq }, t⟩

theorem to_generic (R : S.Realises Y) (σ : SitedFieldEmbedding Ω L') {P : I → Problem} (b : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, R.base X → Λ.To (fun _ => R.emb X) (σ X))
    (l : ∀ x, Λ.To (fun i => Y.letter (P i) x) (σ (S.letter x))) (e : R.Expr ι) : Λ.To (fun i => R.eval e (P i)) (σ (R.generic e)) := by
  simp only [Members.Realises.eval, Members.Realises.generic, Expr.eval, relImage, Hom.map_map, Hom.map_inf, Hom.map_comap, Lax.map_sigma, σ.map_perm]
  have := Limit.To.sigma fun a => Λ.to_perm (e.g a).1 (l (e.g a).2)
  exact (((this.comap .fst).inf (b e.const)).map .snd :)

theorem exists_line (R : S.Realises Y) (deg : ∀ x, ∃ d, R.HasDegree (S.letter x) d) : ∃ H : Height S.const ⊤, ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι} {d},
    R.HasDegree X d → ∀ ε > 0, ∀ᶠ t in atTop, ∀ m : Member, |tiltHt (t * m.scale 0) (H.emb (S.act m X)) - m.scale 0 * d| ≤ m.scale 0 * ε := by
  have : (farLegs.curry (atTop : Filter ℕ)).NeBot := ⟨fun e => by simpa only [eventually_curry_iff, eventually_const] using eventually_false_iff_eq_bot.2 e⟩
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (farLegs.curry (atTop : Filter ℕ))
  have ev {p : _ × ℕ → Prop} (h : ∀ᶠ l in farLegs, ∀ᶠ ζ : ℕ in atTop, p (l, ζ)) : ∀ᶠ i in 𝒰, p i := le h
  have : Unbounded 𝒰.toFilter := ⟨Prod.snd, tendsto_iff_eventually.2 fun _ h => ev (.of_forall fun _ => h)⟩
  have top {s : ℝ} (p : 0 < s) : Tendsto (fun ζ : ℕ => s * Real.log ζ) atTop atTop := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop p
  obtain ⟨c, pos, eq⟩ : ∃ c : _ → ℝ, (∀ i, 0 < c i) ∧ ∀ᶠ i : (Leg × Leg) × ℕ in 𝒰, c i = i.1.1 * Real.log i.2 :=
    ⟨fun i => (i.1.1 * Real.log i.2).log.exp, fun _ => Real.exp_pos _, ev (GenericLegs.far_pos.mono fun l p => ((top p.1).eventually_gt_atTop 0).mono fun _ => Real.exp_log)⟩
  obtain ⟨L', _, ⟨Λ⟩⟩ := EquivariantLimit.exists_equivariantLimit 𝒰 (fun _ => L) pos
  obtain ⟨j, base⟩ := exists_neutral_limit Λ R.emb R.neutral
  have lim : Tendsto (fun i : _ × ℕ => onLine 1 i.1 i.2) 𝒰 (genericLimit 1) := tendsto_iff_eventually.2 fun _ h => ev (eventually_bind.1 h)
  have (x : Letter) : ∃ Z, Λ.To (fun i => Y.letter (onLine 1 i.1 i.2) x) Z := Λ.exists_lim_of_on Y.countable (fun _ => Y.on _) fun ε p => by
    obtain ⟨d, h⟩ := deg x
    obtain ⟨e, v⟩ := Expr.exists_gen R.base.toClass (fun _ : Equiv.Perm Site × Letter => Unit) (1, x)
    obtain ⟨t, h, a, b⟩ := ((h 1 one_pos).and ((eventually_gt_atTop 0).and (eventually_ge_atTop ((d + 1) / ε)))).exists
    use d + 1
    filter_upwards [eq, ev (p := fun i => |tiltHt (t * (i.1.1 * Real.log i.2)) (R.eval e (onLine 1 i.1 i.2)) / (i.1.1 * Real.log i.2) - d| ≤ _) (h e 1)] with i eq h
    have := pos i
    obtain ⟨B, k, -, m⟩ := exists_tiltHt' (mul_pos a this).le (Y.letter (onLine 1 i.1 i.2) x)
    simp only [← eq, Members.Realises.eval, Members.Realises.generic, v, allCopies, perm_one, dist_self, ← m, abs_le, add_div] at h
    rw [mul_right_comm, mul_div_cancel_right₀ _ this.ne'] at h
    rw [div_le_iff₀ p] at b
    exact ⟨B, k, by nlinarith [h.2, div_nonneg (Degrees.ht_nonneg k) this.le], by nlinarith [h.2, dist_nonneg (x := B) (y := Y.letter (onLine 1 i.1 i.2) x)]⟩
  choose Z z using this
  have same : SameType j S.letter Z := fun α _ p x K k =>
    tendsto_nhds_unique (Limit.To.inf (.sigma fun a => Λ.to_perm (p a) (z (x a))) (base k)).tendsto_rk ((R.moving 1 p x K k).comp lim)
  obtain ⟨σ, base, z⟩ : ∃ σ : SitedFieldEmbedding Ω L', (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, R.base X → Λ.To (fun _ => R.emb X) (σ X)) ∧
      ∀ x, Λ.To (fun i => Y.letter (onLine 1 i.1 i.2) x) (σ (S.letter x)) :=
    have m ⦃ι : Type⦄ [Finite ι] (X : Ω.Sub ι) : R.base.adjoin S.letter (SitedFieldEmbedding.id Ω X) := R.generate.ge trivial
    ⟨same.extend.after (.id Ω) m, fun x => by simpa [x] using base x, by simpa using z⟩
  refine ⟨⟨L', σ.toPartialFieldEmb ⊤, le_top, fun k => ?_⟩, fun {ι _ X d} h ε ep => ?_⟩
  · refine (σ.toPartialFieldEmb _).mem_of_adjoin (M := Integers.constants L') (fun _ x => (base x).neutral fun _ => R.neutral x) (fun x => ?_) (R.const_eq.le k)
    have := (z (some x.1, x.2)).ht_le_of_tendsto (C := 0) (eq.mono fun i e => ⟨Y.bdl _, (congrArg (_ / ·) e).le⟩) (tendsto_iff_eventually.2 fun _ h =>
      ev (GenericLegs.far_pos.mono fun l p => ((tendsto_const_nhds (x := ht (Y.member (.ofPoint x.1.g l.1 l.2 x.1.sheet) x.2))).div_atTop (top p.1)).eventually h))
    exact ⟨this.1, this.2.antisymm (Degrees.ht_nonneg this.1)⟩
  filter_upwards [h ε ep, eventually_ge_atTop 0] with t h nn m
  have a := m.pos 0
  refine le_of_forall_pos_le_add fun η p => ?_
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt p (2 * (t * m.scale 0))
  obtain ⟨_, f, near⟩ := Class.closure_iff.1 (SubField.adjoin_iff_span.1 (R.generate.ge (X := X) trivial)) δ p
  obtain ⟨e, rfl⟩ := Class.adjoin_iff_expr.1 f
  replace near : dist X (R.generic e) ≤ δ := near.le
  have z := to_generic Λ R (σ.comp (S.act m)) (P := fun i => onLine m.g (m.leg 0 * i.1.1, m.leg 1 * i.1.2) i.2)
    (fun x => by simpa [R.act_base m x] using base x) (fun x => by
      rw [SitedFieldEmbedding.comp_apply, show S.act m (S.letter x) = S.letter (actOn m x) by obtain ⟨_ | _, _⟩ := x; exacts [S.act_member, S.act_value]]
      refine (z _).congr (.of_forall fun i => ?_)
      rw [Rules.letter, problem_actOn]; simp [Rules.letter, Member.problem, onLine]) e
  have k := tilt_limit Λ z (mul_nonneg nn a.le) (d := m.scale 0 * d) (ε := m.scale 0 * (ε + t * δ)) <| eq.mp <| ev <| by
    filter_upwards [(GenericLegs.far_scale (m.leg 0) (m.leg 1)).eventually (h e m.g)] with l h
    filter_upwards [h] with ζ h eq
    grw [← near, ← h, eq, Leg.coe_mul, m.coe_leg]
    conv_rhs => rw [← abs_of_pos a, ← abs_mul, abs_of_pos a, mul_sub, mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ a.ne', ← mul_assoc]
  have u := tiltHt_le_add (mul_nonneg nn a.le) (σ (S.act m X)) (σ (S.act m (R.generic e)))
  have v := tiltHt_le_add (mul_nonneg nn a.le) (σ (S.act m (R.generic e))) (σ (S.act m X))
  simp only [Emb.dist_eq, dist_comm _ X] at u v
  grw [near] at u v
  simp only [abs_le, SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.toPartialFieldEmb_apply] at k ⊢
  constructor <;> linarith [k.1, k.2]

end RankTwoForms.Generic
