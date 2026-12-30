import Gln.GaussianModel.RankTwo.Heights.Sizes.Points
import Gln.GaussianModel.RankTwo.Square.Interpolation.HeightBoundsCost.TiltedHeightLimit

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Square Filter Topology Real
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {ι : Type} [Finite ι] (F : Far W)

namespace Heights

abbrev legOf (n : F.I) : ℝ := log (F.p n : ℕ)

theorem tendsto_legOf : Tendsto (legOf F) F.𝒰 atTop := tendsto_log_atTop.comp F.tendsto_real

abbrev sideLeg (i : Fin 2) (n : F.I) : LogLeg := (legOf F n, fun _ => ![1, -1] i / 2, 0)

theorem tendsto_sideLeg (i) : Tendsto (fun n => posn (sideLeg F i n)) F.𝒰 Posn.atTop := tendsto_toLogPosition₂ (tendsto_legOf F)

theorem tendsto_frobOf : Tendsto (fun n => (F.p n).frob) F.𝒰 Posn.atTop := Posn.tendsto_atTop.2 (tendsto_legOf F)

def orderOf (k : ℤ) (p : ℕ) : ℕ := 2 ^ (Nat.log 2 (p - 1) + k : ℤ).toNat

theorem log_dyadicBase (p : RayPrime) : log p - log (dyadicBase p) ∈ Set.Ioc 0 1 := by
  have o : (0 : ℝ) < dyadicBase p := by unfold dyadicBase; positivity
  have := log_le_log (prime_pos p) (show (p : ℝ) ≤ 2 * dyadicBase p from mod_cast le_dyadicBase p)
  rw [log_mul two_ne_zero o.ne'] at this
  exact ⟨sub_pos.2 (log_lt_log o (mod_cast dyadicBase_lt p)), by linarith [log_le_sub_one_of_pos two_pos]⟩

theorem log_orderOf (k : ℤ) : ∀ᶠ n in F.𝒰, legOf F n - -k * log 2 - log (orderOf k (F.p n)) ∈ Set.Ioc 0 1 := by
  filter_upwards [F.tendsto.eventually_gt_atTop (2 ^ k.natAbs)] with n h
  have := Nat.le_log_of_pow_le one_lt_two (Nat.le_sub_one_of_lt h)
  have e : ((Nat.log 2 (F.p n - 1) + k : ℤ).toNat : ℝ) = Nat.log 2 (F.p n - 1) + k := mod_cast Int.toNat_of_nonneg (by omega)
  convert log_dyadicBase (F.p n) using 1
  simp only [orderOf, dyadicBase, Nat.cast_pow, log_pow, e]; push_cast; ring

theorem tendsto_orderOf (k) : Tendsto (fun n => orderOf k (F.p n)) F.𝒰 atTop := tendsto_natCast_atTop_iff.1 <|
  tendsto_atTop_mono' _ ((log_orderOf F k).mono fun _ h => le_trans (by linarith [h.2]) (log_le_self (Nat.cast_nonneg _)))
    (tendsto_atTop_add_const_right _ (k * log 2 - 1) (tendsto_legOf F))

variable [HasCopies L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} (Q : Square Θ) [Q.Crossings] [M : Q.HasMembers Y] (R : S.Realises Y)

variable (Θ) in
structure Setup where
  j : SitedFieldEmbedding S.const.lin (IteratedFunctionField Θ)
  isGround : IteratedFunctionField.IsGround R j
  σ : SmallNumbers W
  sizesCondition : SizesDef1 Y σ S

namespace Setup
variable {R} (s : Setup Θ R) {i : Fin 2} {H : ℝ} {A : Posn → L.Sub ι}

abbrev meanAt (k : ℤ) : Weight F.Pt := .ulim F.𝒰 fun n => s.σ.points (orderOf k (F.p n))

abbrev small (i : Fin 2) : Small F.𝒰 L S s.j where
  t := legOf F
  emb := IteratedFunctionField.atSide Q i (tendsto_sideLeg F i)
  Q := smallSample Q s.j (tendsto_sideLeg F i) Y R.sites_eq i
  w := orderLaw.bind (s.meanAt F)
  isMean := inferInstance
  type _ _ p m C c := tendsto_iff_eventually.2 fun _ h => Weight.ae_bind _ <| .of_forall fun k =>
    (s.isGround.type_small Q (tendsto_sideLeg F i) s.sizesCondition i (c := |-k * log 2| + 1) (tendsto_orderOf F k)
      ((log_orderOf F k).mono fun _ h => by have := h.1; have := h.2; grind) p m C c).eventually h

theorem neutral (i) {X : (IteratedFunctionField Θ).Sub ι} (n : IteratedFunctionField.neutral Θ X) : (s.small F Q i).Neutral X :=
  let ⟨Z, n, e⟩ := IteratedFunctionField.neutral_iff.1 n; ⟨Z, n, e ▸ (IteratedFunctionField.atSide_neutral Q i _ n).symm⟩

theorem members : ∃ C ≥ 0, ∀ i (m : Member), (s.small F Q i).Sized (C * size m.g * m.sizeIn i) (fn S s.j (S.member m)) := by
  obtain ⟨⟨C, p, h⟩, D, q, k⟩ := And.intro (exists_mean_ht_le Y s.σ) exists_orderLaw.choose_spec.2.2
  refine ⟨D * C, mul_nonneg q p, fun i m => .of_values (B := ((s.small F Q i).Q.value · m)) (fn_mem ..) (by rw [Small.Values, map_fn]; exact .gen m) fun b _ => ?_⟩
  rw [Weight.bind_apply, orderLaw]
  refine (k _ (C * size m.g * m.sizeIn i) (by fun_prop) fun k => ?_).trans_eq (by ring)
  refine le_of_tendsto (Weight.tendsto_ultralimit₃ _ (f := fun n z => tiltAt (legOf F n) b (atDir Y (sideLeg F i n) z (onSide i m))) fun _ => tendsto_ultralimitTilt ..) ?_
  filter_upwards [(tendsto_orderOf F k).eventually (h (onSide i m) (-k * log 2)), log_orderOf F k] with n h l
  simp only [tiltAt, Weight.div_const, div_le_iff₀ (exp_pos _)]
  exact (Weight.IsFinite.mono _ fun _ => tilt_le_ht (P := ⊤) trivial (Y.bdl _) ..).trans ((h (sideLeg F i n) ⟨l.1, l.2.trans one_le_two⟩).trans_eq (by simp))

variable {F Q s}

theorem sized_iff (a : Q.IsFn₂ A) : (s.small F Q i).Sized H (Fun.const _ (germ Θ _ A)) ↔ HeightApproxAtTopCost Θ.field H (side Θ i A) := by
  have := (a.side i).hasLim fun n => posn (sideLeg F i n)
  have t b := tendsto_ultralimitTilt F.𝒰 (legOf F) b fun n => side Θ i A (posn (sideLeg F i n))
  rw [Small.Sized.const_iff, IteratedFunctionField.atSide_germ a]
  refine ⟨fun h => .exact (P := ⊤) (.of_tilt fun b p c l => ?_) (a.side i).mem, fun h b _ => le_of_forall_gt_imp_ge_of_dense fun c l => le_of_tendsto (t b) ?_⟩
  · have k := (a.side i).tendsto_tilt_atTop b b
    rw [tendsto_nhds_unique (k.comp (tendsto_sideLeg F i)) (t b)] at k
    exact (k.eventually_le_const ((h b p.le).trans_lt l)).mono fun _ => (div_le_iff₀' (exp_pos _)).1
  · exact ((tendsto_sideLeg F i).eventually ((h.field le_top).tilt_le b l)).mono fun _ => (div_le_iff₀' (exp_pos _)).2

theorem sized_zero_iff (a : Q.IsFn₂ A) : (s.small F Q 0).Sized H (Fun.const _ (germ Θ _ A)) ↔ HeightApproxAtBotCost Θ.field H A :=
  (sized_iff a).trans ⟨fun h => Square.mirror_mirror a.mem ▸ h.mirror₂ a.mirror.mem, (·.mirror₁ a.mem)⟩

theorem exists_low {α : Type} [Finite α] {ε} {T : Set Site} {X} {A : α → Posn → L.Sub ι} (h : (s.small F Q i).Sized H X) (a : ∀ a, Q.IsFn₂ (A a)) (e : 0 < ε) (o : On T X) :
    ∃ᶠ t in Posn.atTop, ∃ B, On T B ∧ Bdl B ∧ ht B ≤ (H + ε) * exp t.1 ∧ |rk B - rk X| ≤ ε ∧
      ∀ a, |exc (side Θ i (A a) t) B - exc (Fun.const _ (germ Θ _ (A a))) X| ≤ ε := by
  let σ := s.small F Q i
  have := h.nonneg
  obtain ⟨b, p, big⟩ := exists_pos_lt_mul (half_pos e) (H + ε)
  obtain ⟨B, v, on⟩ := σ.exists_values_on (N := ⊤) h.field (by simp) o (Class.top _)
  obtain ⟨z, l, r, x⟩ := ((σ.w.frequently_lt_const ((h.le v p.le).trans_lt (lt_add_of_pos_right H e))).and_eventually
    ((Metric.tendsto_nhds.1 (σ.type.tendsto_rk v) _ (half_pos e)).and (eventually_all.2 fun a =>
      Metric.tendsto_nhds.1 (σ.type.tendsto_excess (σ.values_const (germ Θ _ (A a))) v) _ (half_pos e)))).exists
  obtain ⟨C, _, on, c⟩ := exists_ultralimit_on (on z).1
  have (k : _) := ((a k).side i).hasLim fun n => posn (sideLeg F i n)
  simp only [← c, σ, IteratedFunctionField.atSide_germ (a _), Emb.excess_hom_eq, Emb.rk_eq] at l r x
  refine (tendsto_sideLeg F i).frequently (Eventually.frequently ?_)
  filter_upwards [(tendsto_ultralimitTilt ..).eventually_lt_const l, ((tendsto_rk_ultralimit ..).dist tendsto_const_nhds).eventually_lt_const r,
    eventually_all.2 fun a => ((tendsto_exc_ultralimit ..).dist tendsto_const_nhds).eventually_lt_const (x a)] with n l r x
  have q := exp_pos (legOf F n)
  obtain ⟨Z, z, -, o, k⟩ := exists_tilt (mul_pos q p).le Neutral.top (le_top (a := C n))
  replace k := k.trans_lt ((div_lt_iff₀ q).1 l)
  have d : dist Z (C n) ≤ ε / 2 := le_of_mul_le_mul_left (by linarith [ht_nonneg z, mul_lt_mul_of_pos_left big q]) (mul_pos q p)
  refine ⟨Z, o _ (Class.top _) (on n), z, (le_add_of_nonneg_right (by positivity)).trans k.le, ?_, fun a => ?_⟩ <;> rw [← add_halves ε]
  · exact (abs_sub_le ..).trans (add_le_add ((abs_rk_sub_le ..).trans d) r.le)
  · refine (abs_sub_le ..).trans (add_le_add (le_trans (abs_sub_le_iff.2 ⟨?_, ?_⟩) d) (x a).le) <;> rw [sub_le_iff_le_add']
    · grw [dist_comm, ← excess_le_dist₂, ← excess_triangle₄]
    · grw [← excess_le_dist₂, ← excess_triangle₄]

variable (F Q s)

def Scales : Class Ω where
  Mem X := ∃ C, ∀ i (m : Member), m.g = 1 → (s.small F Q i).Sized (C * m.sizeIn i) (fn S s.j (S.act m X))
  top {ι} _ := ⟨0, fun i _ _ => by simpa using Small.Sized.of_neutral (s.neutral F Q i (Class.top _ (ι := ι)))⟩
  inf | ⟨C, h⟩, ⟨D, k⟩ => ⟨C + D, fun i m o => by simpa [add_mul] using (h i m o).inf (k i m o)⟩
  map h := h.imp fun _ h i m o => by simpa using (h i m o).map _
  comap h := h.imp fun _ h i m o => by simpa using (h i m o).comap _

theorem scales_value (g : Anchor) (u) : s.Scales F Q (S.value g.g u g.sheet) := by
  refine ⟨Y.cost g u 0 + Y.cost g u 1, fun i m o => ?_⟩
  have c := (M.memberBoundedAtBothEndsCost g u).scale (M.isFn g u).mem (posn (m.leg 0).log) (posn (m.leg 1).log)
  have a := (M.isFn g u).scale (posn (m.leg 0).log) (posn (m.leg 1).log)
  have e : fn S s.j (S.act m (S.value g.g u g.sheet)) = Fun.const _ (germ Θ _ (scale Θ (posn (m.leg 0).log) (posn (m.leg 1).log) (Y.fn g u))) := by
    rw [S.act_value, HasMembers.scale_fn Y g u Q, ← s.isGround.value, ← fnOver_const S s.j (S.const_value ..)]
    simp only [o ▸ m.ofLegs_self, o, inv_one, one_mul, ← dil_inv, inv_div, show g.sheet - (m.leg 0 / m.leg 1).cls = g.sheet + (m.leg 1 / m.leg 0).cls by simp [Leg.cls]; abel]
    rfl
  have k i : m.scale i * Y.cost g u i ≤ (Y.cost g u 0 + Y.cost g u 1) * m.sizeIn i := by
    rw [mul_comm _ (m.sizeIn i)]
    exact mul_le_mul (m.scale_le_sizeIn i) (by fin_cases i <;> simp [(Y.cost_member_value_pos ..).le]) (Y.cost_member_value_pos ..).le (m.sizeIn_pos i).le
  rw [e]; refine .mono ?_ (k i)
  fin_cases i
  exacts [(sized_zero_iff a).2 c.fst, (sized_iff a).2 c.snd]

theorem scales_member (u) : s.Scales F Q (S.member u) := by
  obtain ⟨C, p, h⟩ := s.members F Q
  refine ⟨C * size u.g * (u.sizeIn 0 + u.sizeIn 1), fun i m o => S.act_member ▸ (h i _).mono ?_⟩
  have := size_pos u.g
  rw [Member.mul_g, o, mul_one]; grw [u.sizeIn_mul_le, ← mul_assoc]
  have := m.sizeIn_pos i
  gcongr; fin_cases i <;> simp [(u.sizeIn_pos _).le]

theorem dense (X : Ω.Sub ι) {ε} (e : 0 < ε) : ∃ X', dist X' X ≤ ε ∧ (S.const X → S.const X') ∧ S.Formula X' ∧ s.Scales F Q X' := by
  have key {β : Type} {A : β → Ω.Sub Unit} (a : ∀ b, S.Formula (A b) ∧ s.Scales F Q (A b)) (x : R.base.adjoin A X) :
      ∃ X', dist X' X ≤ ε ∧ R.base.adjoin A X' ∧ S.Formula X' ∧ s.Scales F Q X' := by
    obtain ⟨α, _, p, g, K, k, d⟩ := SubField.exists_expr x e
    refine ⟨_, dist_comm X _ ▸ d.le, Class.relImage _ (SubField.adjoin_const k) (blockOf_mem (R.base.adjoin_self A) p g),
      Class.relImage _ (S.formula_const (R.base_le k)) (Class.sigma _ fun _ => S.formula_perm _ (a _).1),
      Class.relImage _ ⟨0, fun i m _ => ?_⟩ (Class.sigma _ fun b => (a (g b)).2.imp fun _ h i m o => by simpa using (h i m o).perm (p b))⟩
    rw [R.act_base m k, zero_mul, show fn S s.j K = _ from fnOver_const S s.j (R.base_le k)]
    exact .of_neutral (s.neutral F Q i (IteratedFunctionField.neutral_iff.2 ⟨_, R.neutral k, (s.isGround.base k).symm⟩))
  have value (g : Anchor) m := And.intro (S.formula_const (S.const_value g.g m (e := g.sheet))) (s.scales_value F Q g m)
  by_cases c : S.const X
  · exact (key (fun _ => value _ _) (R.const_eq.le c)).imp fun _ h => ⟨h.1, fun _ => R.const_eq.ge h.2.1, h.2.2⟩
  · exact (key (by rintro ⟨_ | g, m⟩; exacts [⟨S.formula_member m, s.scales_member F Q m⟩, value g m]) (R.generate.ge trivial)).imp
      fun _ h => ⟨h.1, (absurd · c), h.2.2⟩

abbrev ground : Ground Q R s.j where
  toGerms := IteratedFunctionField.germs Q
  neutral := IteratedFunctionField.neutral Θ
  packings := IteratedFunctionField.functionField_neutral_isRich.packings
  swaps := IteratedFunctionField.swaps
  Sized i H _ _ := (s.small F Q i).Sized H
  field h := h.field
  nonneg h := h.nonneg
  mono h := h.mono
  of_neutral n i := .of_neutral (s.neutral F Q i n)
  inf h := h.inf
  map h := h.map
  comap h := h.comap
  perm h := h.perm
  mul n n' l l' o a o' a' h k := h.mul k (s.neutral F Q _ n) (s.neutral F Q _ n') l l' o a o' a'
  members := s.members F Q
  dense_formula X _ e := let ⟨X', d, c, f, C, h⟩ := s.dense F Q X e; ⟨X', C, f, d, c, h⟩
  minimiser_near n := Small.minimiser_near (σ := s.small F Q) (s.neutral F Q · n)
  j_base := s.isGround.base
  j_value := s.isGround.value
  neutral_iff := IteratedFunctionField.neutral_iff
  cost₁ := sized_zero_iff
  cost₂ := sized_iff
  exists_low h a e _ := exists_low h a e

end Setup
end RankTwoForms.Heights
