import Gln.GaussianModel.RankTwo.GenericSurface.Degree.MeanDegree

noncomputable section
namespace RankTwoForms.Members.Realises
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lattices Filter Topology Real MeasureTheory
open RankTwoForms.Degree (Family)
variable {Ω : Lin} [Tensor Ω] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {S : Members Ω} {Y : Coordinate W} (R : S.Realises Y) (H : Y.HasLimits)
  {ι : Type} [Finite ι] {X : Ω.Sub ι} {Λ ε : ℝ}

private def family (e : R.Expr ι) : Family Y.toRules ι :=
  have := Fintype.ofFinite e.α
  ⟨H, e.α, fun a => (e.g a).1, fun a => (e.g a).2, R.emb e.K, R.neutral e.const⟩

@[simp] private theorem family_val (e : R.Expr ι) : (R.family H e).val = R.eval e := rfl

private theorem tilt_le (X) (e e' : R.Expr ι) (B) (l : 0 < Λ) (o : 0 < ε) : ∀ᶠ l in farLegs, ∀ᶠ ζ in atTop, ∀ Λ' ≥ Λ,
    (R.family H e).tilt Λ B l ζ ≤ (R.family H e').tilt Λ' B l ζ + Λ * (dist X (R.generic e) + dist X (R.generic e')) + ε := by
  have t (e : R.Expr ι) : Tracks (genericLimit B) (fun _ => R.emb) Y.letter S.letter (R.eval e) (R.generic e) :=
    fun _ p => ⟨e, (dist_self _).trans_lt p, .of_forall fun _ => (dist_self _).trans_lt p⟩
  filter_upwards [eventually_bind.1 (((R.moving B).tendsto_dist (t e) (t e')).eventually_le_const (lt_add_of_pos_right _ (div_pos o l))), farLegs_pos] with s h ⟨p, _⟩
  filter_upwards [eventually_map.1 h, eventually_gt_atTop 1] with ζ h one Λ' le
  have : 0 < log ζ := log_pos (mod_cast one)
  simp only [Family.tilt, family_val]
  grw [tiltHt_le_add (by positivity) (R.eval e _) (R.eval e' (onLine B s ζ)), h, dist_triangle_left _ _ X,
    tiltHt_mono (Λ := Λ * _) (Λ' := Λ' * (s.1 * log ζ)) (by positivity) (by gcongr)]
  exact le_of_eq (by field)

private theorem eventually_size (m : Member) : ∀ᶠ l in farLegs, ∀ᶠ ζ in atTop, (m.problem (onLine 1 l ζ)).Size (16 * m.scale 0 * (l.1 * log ζ)) := by
  filter_upwards [farLegs_pos, farLegs_ordered m] with l ⟨p, q⟩ ord
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * size m.g)] with ζ large
  have := m.pos 0
  refine (Problem.size_line (B := m.g * (1 * upper (ζ : Adele))) (Member.leg_le ord)).mono ?_
  grw [log_le_log (size_pos _) (y := ζ ^ 2) (by grw [size_mul_le, one_mul, size_upper, Adele.norm_natCast]; nlinarith [two_le_size m.g]), log_pow,
    Leg.coe_mul, m.coe_leg]
  push_cast; linarith

private theorem exists_bound (h : S.Formula X) : ∃ C, ∀ ε > 0, ∃ e, dist X (R.generic e) < ε ∧ ∀ᶠ l in farLegs, ∀ᶠ ζ in atTop, ∀ Λ ≥ 0, (R.family H e).tilt Λ 1 l ζ ≤ C := by
  obtain ⟨⟨α, g, K, c⟩, rfl⟩ := Class.adjoin_iff_expr.1 h
  let m : R.Expr (Σ _ : α, Unit) := ⟨α, fun a => ((g a).1, none, (g a).2), .relOfMat 1, Class.relOfMat _⟩
  refine ⟨1 + ∑ a : (R.family H m).α, Y.C * (16 * (g a).2.scale 0), fun ε o => ?_⟩
  obtain ⟨β, _, p, x, T, b, near⟩ := SubField.exists_expr (show R.base.adjoin _ K from R.const_eq ▸ c) o
  let k : R.Expr _ := ⟨β, fun b => (p b, some (x b).1, (x b).2), T, b⟩
  obtain ⟨e, h₁⟩ := m.exists_comap (.fst (κ := ι))
  obtain ⟨e, h₂⟩ := e.exists_inf k
  obtain ⟨e, h⟩ := e.exists_map .snd
  replace h {L : Lin} (φ : PHom _ L) A : e.eval φ A = (k.eval φ A).relImage (.sigma fun a : α => A ((g a).1, none, (g a).2)) := by
    rw [h, h₂, h₁]
    exact congrArg (Lin.Sub.relImage _) (by simp [GaussianFoundations.Expr.eval, m])
  refine ⟨e, by rw [generic, h]; exact (dist_relImage ..).trans_lt (add_lt_of_lt_of_nonpos near (dist_self _).le), ?_⟩
  filter_upwards [farLegs_pos, eventually_all.2 fun a => eventually_size (g a).2] with l ⟨p, _⟩ size
  filter_upwards [RankTwoForms.Degree.eventually_log (ht ((R.family H k).val ⟨1, l.1, l.2, 0⟩)) p, eventually_gt_atTop 1, eventually_all.2 size] with ζ big one size Λ z
  have : 0 < log ζ := log_pos (mod_cast one)
  have val P : (R.family H e).val P = ((R.family H k).val P).relImage ((R.family H m).block P) := h R.emb.toPHom (allCopies (Y.letter P))
  grw [Family.tilt, tiltHt_le_ht (by positivity) (Family.val_mem_class ..), div_le_iff₀ (by positivity), val, add_mul, one_mul, add_comm, Finset.sum_mul]
  simp only [mul_assoc Y.C]
  have fixed (P : Problem) : (R.family H k).val P = (R.family H k).val ⟨1, P.s, P.w, 0⟩ := rfl
  grw [fixed, onLine_s, onLine_w, ht_relImage_le ((R.family H k).val_mem_class _) ((R.family H m).block_mem_class _)]
  exact add_le_add ((R.family H m).ht_block size) big.le

include H in
theorem exists_hasDegree (h : S.Formula X) : ∃ d, R.HasDegree X d := by
  let D := {d | ∃ Λ > 0, ∀ e B, ∀ᶠ l in farLegs, ∀ᶠ ζ in atTop, ∀ Λ' ≥ Λ, d ≤ (R.family H e).tilt Λ' B l ζ + Λ * dist X (R.generic e)}
  obtain ⟨C, bound⟩ := R.exists_bound H h
  replace bound {Λ ε} (l : 0 < Λ) (o : 0 < ε) := (bound _ (div_pos o l)).imp fun _ => And.imp_left (lt_div_iff₀' l).1
  obtain ⟨d, sup⟩ := Real.exists_isLUB (s := D) ⟨0, 1, one_pos, fun e B => farLegs_pos.mono fun l ⟨p, _⟩ => .of_forall fun ζ Λ _ =>
      add_nonneg (div_nonneg (tiltHt_nonneg (by positivity) _) (by positivity)) (by positivity)⟩
    ⟨C, fun d ⟨Λ, l, h⟩ => le_of_forall_pos_le_add fun ε o =>
      let ⟨e, near, k⟩ := bound l o
      let ⟨_, a, b⟩ := ((h e 1).and k).exists
      let ⟨_, a, b⟩ := (a.and b).exists
      by linarith [a Λ le_rfl, b Λ l.le]⟩
  have upper {Λ c} (l : 0 < Λ) (o : 0 < c) (e B) : ∀ᶠ l in farLegs, ∀ᶠ ζ in atTop, (R.family H e).tilt Λ B l ζ ≤ d + 2 * c + Λ * dist X (R.generic e) := by
    obtain ⟨U, cont, u, one⟩ := eventually_nhds_iff.1 ((R.family H e).continuous (div_pos o l))
    obtain ⟨g, top, off, s, unit⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (B : Lattices.Lat)))
      (isOpenMap_smul_of_sigmaCompact (B : Lattices.Lat) U u).isClosed_compl (Set.disjoint_singleton_left.2 fun h => h ⟨1, one, one_smul ..⟩)
    have μ : 0 < ∫ x, g x := g.2.integral_pos_of_hasCompactSupport_nonneg_nonzero s (fun x => (unit x).1) ((top rfl).trans_ne one_ne_zero)
    obtain ⟨ε, ε0, E⟩ : ∃ ε > 0, (18 + Nat.card ι) * ε = c * ∫ x, g x := ⟨c * (∫ x, g x) / (18 + Nat.card ι), by positivity, by field⟩
    obtain ⟨d', ⟨Λ₁, l₁, low⟩, close, -⟩ := sup.exists_between_sub_self ε0
    have int : Integrable fun x => c * g x := (g.2.integrable_of_hasCompactSupport s).const_mul c
    obtain ⟨Λ₂, l₂, mean⟩ := Family.mean_le ι Y.toRules (φ := fun x => d - 2 * ε + c * g x) (by fun_prop) ((integrable_const _).add int) (add_pos l l₁) ε0
    obtain ⟨k, near, -⟩ := bound (Λ := Λ ⊔ Λ₁ ⊔ Λ₂) (by positivity) ε0
    simp only [max_mul_of_nonneg _ _ dist_nonneg, max_lt_iff] at near
    have basis (x : Lattices.Lat) : ∃ β : G, β = x ∧ (g x = 0 ∨ ∃ u ∈ U, β = u * B) := (em _).elim
      (fun ⟨u, m, e⟩ => ⟨u * B, e, .inr ⟨u, m, rfl⟩⟩ : x ∈ (· • (B : Lattices.Lat)) '' U → _) fun n => ⟨_, mk_basis x, .inl (off n)⟩
    choose β basis cases using basis
    by_contra often
    simp only [not_eventually, not_le] at often
    specialize mean (R.family H k) β basis fun S => often.mp <| by
      filter_upwards [farLegs_pos, S.eventually_all.2 fun x _ => (low k (β x)).and (R.tilt_le H X e k (β x) l ε0)] with s ⟨p, q⟩ h often x i
      refine often.mp ?_
      filter_upwards [(h x i).1, (h x i).2, eventually_gt_atTop 1] with ζ low le one high
      obtain z | ⟨u, m, z⟩ := cases x
      · rw [z]; linarith [low (Λ + Λ₁) (by linarith)]
      have : 0 < log ζ := log_pos (mod_cast one)
      have : (R.family H e).tilt Λ B s ζ ≤ (R.family H e).tilt Λ (β x) s ζ + c := by
        simp only [Family.tilt, z, onLine, mul_assoc]
        grw [tiltHt_le_add (by positivity) (Family.val _ ⟨B * _, _, _, _⟩) ((R.family H e).val ⟨u * (B * upper (ζ : Adele)), s.1, s.2, 0⟩), cont u m]
        exact le_of_eq (by field)
      linarith [le (Λ + Λ₁) (by linarith), mul_le_of_le_one_right o.le (unit x).2]
    rw [integral_add (integrable_const _) int, integral_const_mul, integral_const, probReal_univ, one_smul] at mean
    refine (lt_add_of_pos_right d ε0).not_ge (sup.1 ⟨Λ₂, l₂, fun e B => ?_⟩)
    filter_upwards [mean B, R.tilt_le H X k e B l₂ ε0] with s a b
    filter_upwards [a, b] with ζ a b Λ le using by linarith [b Λ le]
  refine ⟨d, fun ε o => ?_⟩
  obtain ⟨d', ⟨Λ₁, l, low⟩, close, -⟩ := sup.exists_between_sub_self o
  filter_upwards [eventually_ge_atTop Λ₁] with Λ le e B
  filter_upwards [low e B, upper (l.trans_le le) (half_pos o) e B] with s a b
  filter_upwards [a, b] with ζ a b
  change |(R.family H e).tilt Λ B s ζ - d| ≤ _
  exact abs_le.2 ⟨by linear_combination a Λ le + close + dist X (R.generic e) * le, by linarith⟩

end RankTwoForms.Members.Realises
