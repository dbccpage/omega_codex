import Gln.GaussianModel.RankTwo.Points.Blocks.RandomSlopes
import Gln.GaussianModel.RankTwo.Points.Grid.Defs
import Gln.GaussianModel.RankTwo.Points.Defs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes

noncomputable section
namespace RankTwoForms.Points.Blocks
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory Finset Real Line Grid
open Weight (IsLimit isLimit_ultralimit)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {l l' : Leg × Leg} {j k n : ℕ} {M v c δ r : ℝ}
  {g : Fin j → Equiv.Perm Site} {σ : Bool}

def sided (σ : Bool) (δ r : ℝ) : Member := bif σ then (skew δ r).mirror else skew δ r

def sidedLegs (σ : Bool) (δ r : ℝ) (t : LegTurn) : Leg × Leg :=
  bif σ then (.real δ, .real (δ / r) * .exp (0, t)) else (.real δ * .exp (0, t), .real (δ / r))

theorem sidedLegs_fst (σ t) (p : 0 < δ) : ((sidedLegs σ δ r t).1 : ℝ) = δ := by cases σ <;> simp [sidedLegs, p]

theorem sidedLegs_ratio (σ t) (p : 0 < δ) (q : 0 < r) : ((sidedLegs σ δ r t).1 : ℝ) / (sidedLegs σ δ r t).2 = r := by
  cases σ <;> simp [sidedLegs, p, q, p.ne']

def plainMember (F : Far W) (Y : Rules W) (m : Member) : Samp F.K F.Pt := sampledSystem₂ ⊤ (F.value Y · m)

section
variable {Y : Rules W} {Λ : Levels W} {F : Far W}

instance (m) : HasLim (F.value Y · m) := .of_on Y.countable fun _ => F.on_member ..

theorem hasLim_val {α : Type} (P : α → Problem) : HasLim fun a => Y.val (P a) := .of_on Y.countable fun _ => Y.on _

attribute [local instance] hasLim_val

theorem hasLim_zero {α : Type} (M : α → ℝ) (ζ : α → ℕ) : HasLim fun a => zero (Λ.frame (M a)) n (ζ a) := .of_on Λ.finite.countable fun _ => on_zero ..

attribute [local instance] hasLim_zero

theorem red_value (σ t l ζ ξ) :
    ValuedField.red (F.value Y (bif σ then cross F l ζ ξ else cross F l ξ ζ) ((sided σ δ r).turn t)) =
      F.fibre (fun p z => Y.val (farAt σ (sidedLegs σ δ r t) p z)) fun i => (basis (l i), ζ i, ξ i) := by
  cases σ <;> simp [Far.value, Far.member, Far.fibre, Rules.member, Member.problem, sided, sidedLegs, farAt, crossing, rowBasis]

theorem on_fibre {α : Type} (P : RayPrime → α → Problem) (a) : On Y.sites (F.fibre (fun p z => Y.val (P p z)) a) :=
  ValuedField.red.on (F.limit.on_lim (.of_forall fun _ => Y.on _))

theorem rk_fibre {α : Type} (P : RayPrime → α → Problem) (a) : rk (F.fibre (fun p z => Y.val (P p z)) a) = 1 / 2 :=
  (ValuedField.red.rk_eq _).trans (F.limit.rk_lim_eq (by simp [Y.rk_val]))

theorem le_farRank {u P} (h : IsLimit F.𝒰 (fun i => bases.prod (((slopes (F.p i)).pow k).prod (slopes (F.p i)))) u) (av : Avoids g Y.sites Λ.sites)
    (near : ∀ᶠ p in cofinite, c ≤ bases.prod ((slopes p).pow k) fun z => nearRank Y (Λ.frame M) g l' v n z.1 fun c => z.2 c % p)
    (keeps : F.Keeps bases (jetMat k) (nearSum Y (Λ.frame M) g l' v n k)) {Z : RayPrime → ℕ → L.Sub Unit} (gap : F.gap slopes (fun p ζ => zero (Λ.frame M) n (ζ % p)) Z ≤ 0)
    (le : ValuedField.red (F.limit.lim fun _ => (Λ.frame M).polys Unit v) ≤ P) :
    c - k / n * (2 * j / 2 ^ j * nearGap Y σ bases l' l F) ≤ u fun a => jetRank P (fun c => F.fibre Z fun i => (a i).2.1 c) fun c =>
      powKer g (F.fibre (fun p z => Y.val (farAt σ l p z)) fun i => ((a i).1, (a i).2.1 c, (a i).2.2)) := by
  have := h.isMean
  have d (a : F.I → G × (Fin k → ℕ) × ℕ) := Data.ulim F.𝒰 fun i => data Y Λ M n (fun c => (a i).2.1 c % F.p i) fun c => onLine (a i).1 l' ((a i).2.1 c % F.p i)
  let x := ValuedField.red.comp F.limit.point
  have e (a : F.I → G × (Fin k → ℕ) × ℕ) : (F.fibre (fun p (a : G × (Fin k → ℕ)) => nearSum Y (Λ.frame M) g l' v n k a.1 fun c => a.2 c % p) fun i => ((a i).1, (a i).2.1)) = _ :=
    .trans (congrArg x.toFun (by simp only [nearSum, jetSum, powKer, ultralimit_prod₂, ultralimit_pi, ultralimit_sup, ultralimit_finsetSup, ultralimit_perm]))
      ((d a).point av x (ulim F.𝒰 fun _ => (Λ.frame M).polys Unit v))
  replace keeps := keeps _ (by convert h.map fun _ a => (a.1, a.2.1); ext; simp)
  simp only [Weight.map_apply, e, ((d _).map x).rk_eq av] at keeps
  simp only [nearSum, (data ..).rk_eq av, Weight.map_add, Weight.const, Weight.IsMean.mass_eq, one_mul, add_le_add_iff_right] at keeps
  have near := ge_of_tendsto (tendsto_ultrafilterLimitMean F.𝒰 _ (Weight.bdd_apply' _ (.exc ..))) (F.tendsto_cofinite.eventually near)
  rw [sub_le_iff_le_add]
  refine (near.trans keeps).trans ((u.mono (fun a => ((d a).map x).le_add av (by positivity)
    (fun c => on_fibre (farAt σ l) fun i => ((a i).1, (a i).2.1 c, (a i).2.2)) (fun _ => rk_fibre ..) le fun c => F.fibre Z fun i => (a i).2.1 c)
      (.exc ..) (.add (.exc ..) (.sum _ fun _ => .add (.mul (.const _) (.mul (.const _) (.dist ..))) (.dist ..)))).trans ?_)
  simp only [Weight.map_add, Weight.map_sum, Weight.const_mul, add_le_add_iff_left]
  refine (sum_le_sum (g := fun _ => (n : ℝ)⁻¹ * (2 * j / 2 ^ j * nearGap Y σ bases l' l F) + 0) fun c _ => ?_).trans_eq (by simp; ring)
  gcongr
  · refine F.le_gap (u := u.map fun a i => ((a i).1, (a i).2.1 c, (a i).2.2)) (X := fun p z => Y.val (nearAt l' p z)) ?_ inferInstance inferInstance
    convert h.map fun _ a => (a.1, a.2.1 c, a.2.2) with i; ext f
    exact (bases.congr fun B => (Weight.pow_eval (slopes (F.p i)) (f := fun ζ => slopes (F.p i) fun ξ => f (B, ζ, ξ)) c).symm :)
  · refine le_trans ?_ gap
    refine F.le_gap (u := u.map fun a i => (a i).2.1 c) (X := fun p ζ => zero (Λ.frame M) n (ζ % p)) (Y := Z) ?_ inferInstance inferInstance
    convert h.map fun _ a => a.2.1 c; ext; simp [Weight.pow_eval]

theorem fibreRank_copy {m N A} (h : IsCopy F Λ (plainMember F Y m ^ j) N A) (av : Avoids g Y.sites Λ.sites) (M l v ζ) (z : Fin k → F.Pt) :
    fibreRank F Λ M n l v N ζ (fun c => A (z c)) = M * jetRank (ValuedField.red (polys F Λ l (v / M)))
      (fun c => ValuedField.red (zeros F Λ l (ζ c ·) n)) fun c => powKer g (ValuedField.red (F.value Y (z c) m)) := by
  have := h.hasLim
  have : HasLim fun z => powKer g (F.value Y z m) := by unfold powKer; infer_instance
  have e := av.sampledSystem_top_pow (A := (F.value Y · m)) (fun _ => F.on_member ..) univ
  obtain ⟨f, a, b⟩ := sample_eq_iff.1 (e.symm.trans (by simpa using! h.eq.symm))
  obtain rfl : ⊤ = N := by simpa using a
  have b z : ValuedField.red (A z) = perm f (powKer g (ValuedField.red (F.value Y z m))) := by
    rw [← top_inf_eq (A z), ← b, ← av.point _ (A := F.value Y z m) (F.on_member ..)]; simp
  rw [← jetRank_perm (g := f) Λ.finite.countable]
  · simp [fibreRank, jetRank, b]
  · have o i : On Λ.sites ((Λ.frame (l i)).polys Unit (v / M)) := Λ.sites_frame _ ▸ Frame.on_polys _
    have := HasLim.of_on Λ.finite.countable o
    exact ValuedField.red.on (F.limit.on_lim (.of_forall o))
  · exact fun c => ValuedField.red.on (F.limit.on_lim (X := fun i => zero (Λ.frame (l i)) n (ζ c i)) (.of_forall fun _ => on_zero ..))
  · exact fun _ => av.on (ValuedField.red.on (F.on_member ..))
  · exact fun _ => b _ ▸ ValuedField.red.on (h.kernel _)

@[simp] theorem mean_rank (m) : F.w (plainMember F Y m ^ j).rank = 1 / 2 ^ j := by
  rw [F.w.congr (g := fun _ => (1 / 2) ^ j) fun z => by rw [Samp.rank_pow, plainMember, Samp.rank_sampledSystem]; norm_num [exc, Far.value]]; simp

variable (F Λ) in
def Fills (σ : Bool) := bif σ then FillsRows F Λ else FillsColumns F Λ

variable (F) in
def pencil (σ : Bool) (k : ℕ) : Weight ((F.I → Lattices.Lat) × (Fin k → F.I → ℕ) × (F.I → ℕ)) :=
  (latticeMean F).prod (bif σ then ((slopeMean F).pow k).prod (slopeMean F) else ((slopeMean F).prod ((slopeMean F).pow k)).map .swap)

theorem isLimit_pencil : IsLimit F.𝒰 (fun i => bases.prod (((slopes (F.p i)).pow k).prod (slopes (F.p i))))
    ((pencil F σ k).map fun a i => (basis (a.1 i), (a.2.1 · i), a.2.2 i)) := by
  have s := isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)
  have l := isLimit_ultralimit F.𝒰 fun _ => .ofMeasure (volume : Measure Lattices.Lat)
  cases σ
  · convert! l.map₂ (s.map₂ (s.pow k) fun _ a b => (b, a)) fun _ a b => (basis a, b) using 2; ext f
    exact bases.congr fun B => Weight.IsFinite.comm (slopes _) _ fun ζ ξ => f (B, ζ, ξ)
  · exact l.map₂ ((s.pow k).map₂ s fun _ => Prod.mk) fun _ a b => (basis a, b)

theorem fills_iff {V a η} : Fills Λ F σ V a η ↔ ∀ ⦃N A⦄, IsCopy F Λ V N A → ∀ᶠ M : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k * M ≤ a * n →
    (k * M / n - η) * F.w V.rank ≤ pencil F σ k fun z => fibreRank F Λ M n (fun i => bif σ then F.p i * M else M) η N z.2.1 fun c =>
      A (bif σ then cross F z.1 (z.2.1 c) z.2.2 else cross F z.1 z.2.2 (z.2.1 c)) := by cases σ <;> rfl

theorem fills_of_le {V a η} (l : a ≤ η) : Fills Λ F σ V a η := fills_iff.2 fun _ _ _ => .of_forall fun M => (eventually_gt_atTop 0).mono fun n p k h =>
  (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (((div_le_iff₀ (by positivity)).2 h).trans l)) (F.w.nonneg (by simp))).trans
    (Weight.nonneg _ (fun _ => mul_nonneg M.cast_nonneg (exc_nonneg ..)) (.mul (.const _) (.exc ..)))

end

variable {Y : Coordinate W} (u : UnitDegree Y.toRules) (rate : HasRate Y.toRules) (Λ : Levels W)
include u rate

theorem typical_fills (σ) : ∀ᶠ F in typicalFar W, ∀ γ > 0, ∀ᶠ j : ℕ in atTop, ∀ᶠ r in atTop, ∀ δ > 0, |log δ| ≤ 2 * log r → ∀ t η, γ * (j * δ) ≤ η →
    Fills Λ F σ (plainMember F Y.toRules ((sided σ δ r).turn t) ^ j) (j * δ) η := by
  have this j : ∃ g : Fin j → _, Avoids g Y.sites Λ.sites :=
    (exists_copies _ Set.countable_empty Y.countable Λ.finite.countable (by simp)).imp fun _ h => ⟨h.1.pairwise, h.2⟩
  choose g av using this
  obtain ⟨a, dense⟩ := TopologicalSpace.exists_dense_seq (Leg × Leg)
  have keeps : ∀ᶠ F in typicalFar W, ∀ (j n k M i : ℕ) (v : ℚ), (0 : ℝ) < M → ((a i).2 : ℝ) ≤ (a i).1 →
      F.Keeps bases (jetMat k) (nearSum Y.toRules (Λ.frame M) (g j) (a i) (v / M) n k) := by
    simp only [eventually_countable_forall]; exact fun j _ _ M _ _ m l => typical_nearSum _ _ (Λ.sites_frame M ▸ av j) l (by rwa [Λ.scale_width m]) _ _ _
  have zeros := eventually_countable_forall.2 fun M : ℕ => eventually_countable_forall.2 fun m => eventually_countable_forall.2 (typical_zero (M := M) Λ σ m)
  filter_upwards [keeps, zeros, rate.typical σ] with F keeps zeros near γ o
  filter_upwards [eventually_nearRank u (γ := γ / 8) (by positivity), eventually_gt_atTop 0] with j rank j0
  obtain ⟨R, rank⟩ := eventually_atTop.1 (eventually_comap.1 rank)
  filter_upwards [near (γ / 8 / j) (by positivity), eventually_ge_atTop R, eventually_ge_atTop 1] with r near big one δ d small t η err
  rcases le_total (j * δ) η with le | le
  · exact fills_of_le le
  have r0 := one_pos.trans_le one
  have e : 0 < η := lt_of_lt_of_le (by positivity) err
  obtain ⟨v, v₁, v₂⟩ := exists_rat_btwn (half_lt_self e)
  have fst := sidedLegs_fst (r := r) σ t d
  have same := sidedLegs_ratio σ t d r0
  obtain ⟨i, near, a₁, a₃, ratio⟩ : ∃ i, nearGap Y.toRules σ bases (a i) (sidedLegs σ δ r t) F ≤ γ / 8 / j ∧ δ < (a i).1 ∧ (a i).1 < 2 * δ ∧ r ≤ (a i).1 / (a i).2 := by
    generalize sidedLegs σ δ r t = l at *
    obtain ⟨x, pos, lt, near⟩ := ((eventually_lt_nhds (log_pos one_lt_two)).and ((Continuous.tendsto' (f := fun x => (l.1 * .exp (x, 0), l.2)) (by fun_prop) 0 l
      (by simp [Prod.mk_zero_zero])).eventually (near l same (by rwa [fst])).eventually_nhds)).exists_gt
    have x₁ := one_lt_exp_iff.2 pos; have x₂ := (lt_log_iff_exp_lt two_pos).1 lt
    have c : Continuous fun l : Leg × Leg => (l.1 : ℝ) := by fun_prop
    refine dense.mem_nhds (near.and (((c.tendsto _).eventually_const_lt ?_).and (((c.tendsto _).eventually_lt_const ?_).and
      (((c.div₀ (c.comp continuous_swap) fun l => l.2.pos.ne').tendsto _).eventually_const_le ?_)))) <;>
      simp only [Function.comp_apply, Prod.swap, Leg.coe_mul, Leg.coe_exp, mul_div_right_comm, same] <;> nlinarith
  refine fills_iff.2 fun N A copy => (tendsto_natCast_atTop_atTop.eventually_ge_atTop η).mono fun M large => ?_
  have m := e.trans_le large
  filter_upwards [rank _ (big.trans ratio) (a i) rfl (Λ.frame M) M m (Λ.scale_width m), eventually_gt_atTop 0] with n rank n0 k mass
  rw [← div_le_iff₀ (by positivity)] at mass
  have up : γ * (j * (a i).1) ≤ 2 * η := by grw [a₃, ← err]; linarith
  have main := le_farRank (σ := σ) (l := sidedLegs σ δ r t) (P := ValuedField.red (polys F Λ (fun i => bif σ then F.p i * M else M) (η / M))) (isLimit_pencil (σ := σ)) (av j)
    (rank (g j) k (v / M) (j * (a i).1 / M) (Λ.sites_frame M ▸ av j) (by field_simp) (by grw [le_div_iff₀ m, div_mul_eq_mul_div, mass, a₁])
      (by rw [← mul_div_assoc]; gcongr 1; linarith) (by grw [v₂, le, a₁]) (by grw [div_le_one m, v₂, large]))
    (keeps j n k M i v m ((one_le_div (exp_pos _)).1 (one.trans ratio))) (zeros M m n) <| by
      have (p : RayPrime) : (Λ.frame (bif σ then p * M else M)).polys Unit (η / M) = (Λ.frame M).polys Unit (η / M) := by
        cases σ; exacts [rfl, Λ.polys_eq m p.2.pos (by positivity)]
      simp only [Grid.polys, this]; exact ValuedField.red.mono (by gcongr)
  simp only [fibreRank_copy copy (av j), red_value σ, Weight.const_mul, mean_rank]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left main m.le)
  grw [near]
  calc _ ≤ (k * M / n - (3 / 8 * (γ * (j * (a i).1)) + γ * (k * M / n) / 4)) * (1 / 2 ^ j) := by gcongr; grw [mass]; linarith
    _ = _ := by field_simp; ring

end RankTwoForms.Points.Blocks
