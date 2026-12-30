import Gln.GaussianModel.RankTwo.Points.FixedPoints.Means
import Gln.GaussianModel.RankTwo.Points.RandomPoints.FixedRatioExcess
import Gln.GaussianModel.RankTwo.Points.Blocks.NearLegValues
import Gln.GaussianModel.RankTwo.Points.Values.ExistenceUniqueness
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.LetterSymmetries
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.FarLineGenericitySample

noncomputable section
namespace RankTwoForms.Points.Fixed
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Finset Lattices MeasureTheory Points.Line
open Weight (uniform)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Coordinate W) {α : Type} [Fintype α] {ε : ℝ}

theorem abs_least_le (x) : |Y.least x| ≤ Y.C :=
  (abs_of_nonneg (Generic.least_nonneg _)).trans_le ((Generic.least_le (P := ⟨1, 1, 1, 0⟩) rfl _).trans (Y.ex_le _))

@[fun_prop] theorem bdd_least : Bdd Y.least := ⟨_, abs_least_le Y⟩

theorem eventually_least_column (m : Member) {r : RayPrime} [r.Principal] (l : 1 ≤ m.scale 1 * r / m.scale 0) (g : G) (e : 0 < ε) : ∀ᶠ k : ℕ in atTop,
    Y.least (some (g * slide (k : Adele)), m) ≤ limitEx Y.toRules ⟨basis (m.g • farLine r (g * fricke)), m.leg 1 * r.leg / m.leg 0, 1, 0⟩ + ε := by
  have le : (m.leg 0 : ℝ) ≤ (m.leg 1 * r.leg : Leg) := by rw [Leg.coe_mul, r.coe_leg]; exact (one_le_div (m.pos 0)).1 l
  have one : ((1 : Leg) : ℝ) ≤ (m.leg 1 * r.leg / m.leg 0 : Leg) := by rwa [Leg.coe_one, Leg.coe_div, one_le_div (Leg.pos _)]
  obtain ⟨T, -, h⟩ := exists_ex_le Y.toRules (fits_one (l := (_, _)) le) (m.g * (g * fricke * dil r.leg⁻¹)) e
  obtain ⟨γ, b⟩ := (mk_eq_mk (g := m.g * (g * fricke * dil r.leg⁻¹)) (h := basis (m.g • farLine r (g * fricke)))).1 (by simp [farLine_eq])
  have inj : Function.Injective fun k : ℕ => intEmb r.gen * intEmb (-k) := fun _ _ => by simp [intEmb]
  filter_upwards [Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.eventually T.eventually_cofinite_notMem] with k out
  refine (Generic.least_le (P := ⟨1, 1, r.leg, 0⟩) rfl _).trans (Eq.trans_le ?_ ((h _ out).trans (add_le_add_left ?_ _)))
  · refine (Y.ex_eq (Generic.near_swap _ m)).symm.trans ?_
    simpa [Member.problem, mul_assoc, ← far_zero] using Y.ex_eq (near_column (m.g * g) r le k)
  · simp only [Member.problem, Member.one_g, Member.one_leg, one_mul, direction]
    refine (congrFun (Blocks.lineEx_eq Y (l := (_, _)) le) _).trans_le ?_
    refine ge_of_tendsto' (tendsto_limitEx _ _ _ one) fun ζ => ?_
    have := Y.ex_eq (Near.upper (B := m.g * (g * fricke * dil r.leg⁻¹) * ofInt γ) (α := 0) one ζ)
    rw [mul_assoc _ (ofInt γ), ← ofInt_upper, ← map_mul, b] at this
    simpa [Blocks.lineEx] using (limitEx_le_basis _ one _ _).trans_eq this

theorem eventually_least (m) (e : 0 < ε) : ∀ᶠ S in atTop, ∀ᶠ n in atTop, ∀ᶠ k in atTop, (sample S n k fun g => Y.least (some g, m)) ≤ 5 * ε := by
  obtain ⟨C, c, o, rate⟩ := limitEx_rate Y
  obtain ⟨r, _, one, small⟩ := (RayPrime.frequently_principal.and_eventually <| ((tendsto_prime.const_mul_atTop (m.pos 1)).atTop_div_const (m.pos 0)).eventually <|
      (eventually_ge_atTop 1).and (((tendsto_rpow_neg_atTop o).const_mul C).eventually_le_const (u := ε) (by simpa))).exists
  let ψ (l : Lattices.Lat) := limitEx Y.toRules ⟨basis (m.g • l), m.leg 1 * r.leg / m.leg 0, 1, 0⟩
  specialize rate (m.leg 1 * r.leg / m.leg 0)
  rw [Leg.coe_div, Leg.coe_mul, r.coe_leg] at rate
  have nonneg (l) : 0 ≤ ψ l := limitEx_nonneg ..
  have meas : Measurable ψ := (continuous_limitEx ..).measurable.comp (measurable_basis.comp (measurable_const_smul _))
  have bdd : Bdd ψ := .of_mem fun _ => ⟨nonneg _, (limitEx_le ..).trans (Y.ex_le _)⟩
  replace small : ∫ l, ψ l ≤ ε := (integral_smul_eq_self fun l => limitEx Y.toRules ⟨basis l, _, 1, 0⟩).trans_le ((rate one).trans small)
  let f (l) := hecke r ψ l / (r : ℕ)
  have b : Bdd f := by unfold f hecke; fun_prop
  have mf : Measurable f := by fun_prop
  have := one_lt_prime r
  have mean : Weight.ofMeasure volume f ≤ 2 * ε := by
    rw [Weight.ofMeasure_apply (b.integrable mf.aestronglyMeasurable), integral_div, integral_hecke r (bdd.integrable meas.aestronglyMeasurable), smul_eq_mul,
      div_le_iff₀ (prime_pos r)]; nlinarith
  have ⟨B, B₀, bound⟩ := b.exists_pos
  filter_upwards [eventually_pick mf (O := {z | z.2 < z.1 + ε}) (isOpen_lt (by fun_prop) (by fun_prop)) (by simpa) (div_pos e (mul_pos two_pos B₀))] with S rare
  filter_upwards [eventually_ge_atTop (r : ℕ)] with n le
  have column (c) : (uniform (Fin n.factorial) fun x => ψ (farLine r (rowBasis c x))) ≤ f c := by
    obtain ⟨q, h⟩ := Nat.dvd_factorial r.2.pos le
    have z : (q : ℝ) ≠ 0 := mod_cast right_ne_zero_of_mul (h ▸ n.factorial_ne_zero)
    have mod := Blocks.sum_range_mod (fun x => ψ (neighbourLattice₂ r c (some (Rows.residue r x)))) r q
    simp only [show ∀ x, Rows.residue r (x % r) = Rows.residue r x from fun _ => Fin.ext (Nat.mod_mod ..)] at mod
    rw [Weight.uniform_apply, ← sum_range fun x => ψ (farLine r (rowBasis c x))]
    simp only [Rows.farLine_rowBasis, Fintype.card_fin, h, mod, Nat.cast_mul, mul_comm (q : ℝ), mul_div_mul_right _ _ z, f, hecke, Fintype.sum_option]
    gcongr
    simpa only [sum_range, show ∀ x : Fin r, Rows.residue r x = x from fun x => Fin.ext (Nat.mod_eq_of_lt x.2), le_add_iff_nonneg_left] using nonneg _
  have cesaro (c) (x : ℕ) : ∀ᶠ k in atTop, (uniform (Fin (k + 1)) fun y => Y.least (some (basis c * upper (x : Adele) * slide (y.1 : Adele)), m)) ≤
      ψ (farLine r (rowBasis c x)) + ε := by
    have := (tendsto_const_nhds.congr' ((eventually_least_column Y m one (basis c * upper (x : Adele)) (half_pos e)).mono fun _ h => (max_eq_right h).symm)).cesaro
    refine ((this.comp (tendsto_add_atTop_nat 1)).eventually_le_const (u := ψ (farLine r (rowBasis c x)) + ε) (by simpa [ψ, rowBasis, mul_assoc])).mono
      fun k h => h.trans' ?_
    rw [Weight.uniform_apply, Function.comp_apply, sum_range, Fintype.card_fin, div_eq_inv_mul]; gcongr; apply le_max_left
  filter_upwards [(finite_pick S).eventually_all.2 fun c _ => eventually_all.2 fun x : Fin n.factorial => cesaro c x] with k h
  have each (l) := ((uniform _).mono (h _ ⟨l, rfl⟩)).trans (by simpa using column _ : _ ≤ f (pick S l) + ε)
  simp only [sample, Weight.map_apply, Weight.prod_apply]
  grw [(Weight.ofMeasure volume).le_add_prob {l | ¬f (pick S l) < f l + ε} (g := (f · + 2 * ε)) (c := 2 * B) (fun l h => (each l).trans (by linarith [not_not.1 h]))
    fun l _ => (each l).trans (by linarith [le_of_abs_le (bound (pick S l)), neg_le_of_abs_le (bound l)]), Weight.prob_ofMeasure_le, Weight.map_add, mean]
  have := (le_div_iff₀ (by positivity)).1 rare
  simp only [Set.mem_ofPred, Weight.const, Weight.IsMean.mass_eq] at this ⊢; linarith

theorem exists_least_le {Ω : Lin} [Tensor Ω] {S : Members Ω} (R : S.Realises Y) (p) (m : α → Member) {K} (c : S.const K) (e : 0 < ε) :
    ∃ ξ > 0, ∀ g : G, (∀ j, Y.least (some g, m j) < ξ) → rk (blockOf S.member p m ⊓ K) ≤ rk (blockOf (S.value g) p m ⊓ K) + 4 * ε := by
  rw [R.const_eq] at c
  obtain ⟨β, _, q, x, C, base, near⟩ := SubField.exists_expr c e
  obtain ⟨ξ, pos, h⟩ := Limit.far_le Y p m e
  refine ⟨ξ, pos, fun g small => ?_⟩
  have moving := (R.moving 1).tendsto_rk ((Tracks.sigma fun a => (Tracks.gen (none, m a)).copy (p a)).inf
    ((Tracks.sigma fun a => (Tracks.gen (some (x a).1, (x a).2)).copy (q a)).image (.const base)))
  have fixed := R.fixed.tendsto_rk ((Tracks.sigma fun a => (Tracks.gen ((g : Anchor), m a)).copy (p a)).inf ((Tracks.sigma fun a => (Tracks.gen (x a)).copy (q a)).image (.const base)))
  dsimp only [Members.letter, Option.elim] at moving fixed
  have key := ge_of_tendsto (b := rk (blockOf S.member p m ⊓ C.relImage (.sigma fun a => perm (q a) (S.value (x a).1.g (x a).2 (x a).1.sheet))) - ε)
    ((fixed.mono_left (le_sup_left : farLegs ≤ _)).add_const ε) <| by
      filter_upwards [eventually_bind.1 (moving.eventually_const_le (sub_lt_self _ e)), h 1,
        eventually_all.2 fun j => (Limit.tendsto_ex_fixed Y g (m j)).eventually_le_const (small j)] with l a b good
      obtain ⟨ζ, a, b⟩ := ((eventually_map.1 a).and (b ((R.emb C).relImage (.sigma fun a => perm (q a) (Y.member (.ofPoint (x a).1.g l.1 l.2 (x a).1.sheet) (x a).2))))).exists
      exact a.trans (b (g * dil (l.2 / l.1)) good)
  have close (B) := abs_sub_le_iff.1 ((abs_rk_sub_le ..).trans ((dist_inf_inf B _ B _).trans ((add_le_add (dist_self B).le near.le))))
  have a := (close (blockOf S.member p m)).1
  have b := (close (blockOf (S.value g) p m)).2
  linarith

end RankTwoForms.Points.Fixed
