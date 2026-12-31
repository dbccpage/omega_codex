import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.AngleSeparation.Hecke
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.AngleSeparation.DistinctJets
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.AngleSeparation.ReductionToFiniteOrder
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.AngleSeparation.FibreValue
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.FrameSquare
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.LatticesOnCover

noncomputable section
namespace RankTwoForms.Points.Far.Chart
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology RankTwoForms.Integers.Orbits Cover
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] [Countable F.I] (P : F.Chart) (N : SubField F.K.Res)

structure HasFlags : Prop where
  packings : N.HasPackings
  kernel (v a : ℚ) : N (P.line.kernel (Fin 1) v 0 a)

structure HasLeaf (A : F.Pt → F.K.Sub Unit) (g : G) : Prop where
  fn (θ : Adele) {α} : α ≠ 0 → N (ValuedField.red (A (F.dir (g * slide θ) (P.origin α))))
  jets (m) (θ : Adele) : N (P.jets A m (g * slide θ))

open ValuedField in
def scaledPoints : Integers.Frames.Scaled P.points where
  val i := intEmb (F.p i.1).gen * (P.c i.1 : Qbar)⁻¹
  powers := F.integral_pow (mul_mem F.gen_mem (F.inv_mem P.unit))
  act_ball {θ} z := by
    have s := F.low.short_len θ
    have a := Entries.scalar (ι := fun i => Fin (F.low i)) (F.integral_pow (F.inv_mem P.unit) s)
    have e := P.low.act_mul (.scalar (F.integral_gen_pow s)) a
    simp only [smul_mul_smul_comm, mul_one, ← mul_pow] at e
    rw [e, act_mul, (act_ball_eq_iff (P.low.red_act a)).2 (F.unit_mem P.low.res (F.inv_mem P.unit) (by simpa [Pi.inv_def] using F.int_mem P.c)
      (P.unit.mono fun _ h e => h (by simp_all)) s).2]
    exact P.isLimit_low.image_ball_gen z
  c := Nat.cast
  pt k i := by rw [Polys.row_pt]; ring
  int := .nat
  distinct j k n := ⟨by simpa, fun _ => F.integral_pow (F.const_mem _)⟩

variable {P N}

theorem exists_hasValue_forall_angle {A B g} {ω : ℝ → ℝ} {b : ℝ} (h : P.System A B) (f : P.HasFlags N) (m : P.HasLeaf N A g) (l : B.b ≤ b)
    (near : ∀ η > 0, ∀ θ t : Adele, ‖t‖ ≤ ω η → ∀ z, dist (A (F.dir (g * slide (θ + t)) z)) (A (F.dir (g * slide θ) z)) ≤ η / 8) :
    ∃ X : (P.cover P.agrees P.origins).Probe N ω b, ∀ θ : Adele, P.points.HasValue (fun k => A (F.fixed (g * slide θ) k)) (rank A g) (X.Y θ) := by
  have s := isSystem h P.origins g
  have c : P.points.Circle _ _ _ := circle h (P.row_pt _ _) g
  obtain ⟨S, count, d, o⟩ := h.on
  obtain ⟨t⟩ := P.isLimit_low.nonempty_twice count d
  have (θ : Adele) : ∃ V, P.points.HasValue (fun k => A (F.fixed (g * slide θ) k)) (rank A g) V :=
    ((c.hasJets θ).exists_value t count fun _ => o _).imp fun _ h => ⟨c.hasJets θ, h.1, h.2⟩
  choose V v using this
  have same {θ θ' : Adele} (e : (θ : Angle) = θ') : V θ' ≤ V θ := by
    obtain ⟨n, rfl⟩ := Angle.coe_eq_coe_iff.1 e
    have := (v θ).excess_mul_le_excess_jets (κ := Fin 1) (m := (1 : ℕ)) (v (θ + n)) (by simp) (by simp)
    exact excess_eq_zero₂.1 (le_antisymm (by simpa using this.trans_eq (excess_eq_zero₂.2 (le_of_eq (s.periodic 1 n θ)))) (exc_nonneg ..))
  have e (θ : Adele) : V (lift 0 θ) = V θ := (same (by simp)).antisymm (same (by simp))
  have deep (m : ℕ) (a) : P.line.kernel (Fin m) m 0 a = P.low.res.deep _ a := by rw [P.kernel_line, Acts.kernel, Acts.polys_eq_top _ (by simp), top_inf_eq]; rfl
  refine ⟨{ A := _, J := _, Y := fun s => V (lift 0 s), taylor := (s.taylor 0).1.mono l, off := fun _ => (v _).off, mem := ⟨fun z => ?_, fun _ _ => Class.left _ (m.jets ..)⟩
            mem_value := fun _ => (v _).mem f.1 (fun a => ⟨?_, ?_⟩) (by simpa only [jets, Nat.cast_one] using m.jets 1 _)
            rk_eq := fun _ => (v _).rk_eq.trans (s.taylor 0).2.symm, near := fun {η} p => ?_, near_value := fun {η θ θ'} p l => ?_, le_rk := fun n θ θ' => ?_
            thin := fun {η} p => ?_ }, fun θ => by simpa only [e] using v θ⟩
  · unfold fnOf; split; exacts [Class.bot _, m.fn _ ‹_›]
  · convert f.2 a 0 using 1
    exact (P.kernel_line ..).trans (inf_of_le_left fun y _ => by simpa using P.low.res.jet_mem_polys .zero 0 y) |>.symm
  · simpa [← deep] using f.2 1 a
  · refine ((s.eventually_fnOf 0 (Adele.cellSize + Adele.cellSize) (η := η / 8) (by positivity)).comap _).mono fun ⟨θ, a⟩ k φ l => ?_
    obtain ⟨t, rfl, e⟩ := Angle.exists_norm_eq φ
    have one : ‖lift 0 θ‖ ≤ Adele.cellSize := by simpa using abs_lift_le 0 θ
    have x := k (lift 0 θ) (by linarith [Adele.cellSize_pos]); have y := k (lift 0 θ + t) (norm_add_le_of_le one (e ▸ Angle.norm_le _))
    simp only [Angle.coe_add, coe_lift] at x y
    rw [Prod.mk_add_mk, add_zero]
    exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((dist_comm ..).trans_le y) ((Spec.dist_le ..).trans (near η p _ t (e ▸ l) _)) x).trans (by linarith))
  · obtain ⟨t, k, n⟩ := Angle.exists_norm_eq (θ - θ')
    rw [show θ = (lift 0 θ' + t : Adele) by simp [k], e]
    exact ((v _).dist_le (v _) fun _ => near η p _ t (by rwa [n, ← dist_eq_norm]) _).trans (by linarith)
  · obtain rfl | p := n.eq_zero_or_pos
    · simp
    have := (v (lift 0 θ')).excess_mul_le_excess_jets (κ := Fin n) (m := n) (v (lift 0 θ)) (by simpa) (by simp)
    rw [exc, exc, (v _).rk_eq, (c.hasJets _).rk_jets n.cast_nonneg (by simp), Nat.card_fin] at this
    rw [jetOf, jetOf, ← Lin.Sub.left_sup, rk_left, Nat.card_unique]; push_cast; linarith
  · have q : 0 < η / 17 := by positivity
    filter_upwards [Row.eventually_forall_ball (P := fun (a : ℝ) θ => ∀ m : ℕ, a ≤ Nat.card (Fin m) →
      exc ((V θ).pow (Fin m)) (P.points.jets _ (fun k => A (F.fixed (g * slide θ) k)) a) ≤ 17 * (η / 17) * a)
      (fun θ => (((v θ).eventually_near q).prod_mk (c.eventually_near θ q)).mono fun y h _ => h.1 (v y.2) h.2 _) Adele.cellSize, Ioc_mem_nhdsGT (one_pos (α := ℝ))] with a k ⟨z, l⟩ n o θ
    replace l : a ≤ n := l.trans (mod_cast o)
    rw [← pow_left_unit, jetOf, ← Lin.Sub.left_sup, deep, jets, (c.hasJets _).sup_deep n.cast_nonneg (by simp) z.le l, exc, ← Lin.Sub.left_sup, rk_left, rk_left]
    simpa [mul_div_cancel₀, exc] using k (lift 0 θ) (by simpa using abs_lift_le 0 θ) n (by simpa)

variable {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor] [Q.Reciprocity] {Y : Coordinate W} [Q.HasMembers Y] {Ω : Lin} [Tensor Ω] {S : Members Ω}

theorem exists_moves {c} (u : F.HasUnit Q c) (R : S.Realises Y) (lim : Y.HasLimits) (h : Y.Faithful) : ∃ T : Set (Member × G), T.Countable ∧
    ∀ (P : F.Chart) N, Disjoint P.low.sites Y.sites → P.HasFlags N → (∀ x ∈ T, P.HasLeaf N (F.value Y.toRules · x.1) x.2) → (P.cover P.agrees P.origins).Moves N := by
  obtain ⟨C, z, _, bounds⟩ := exists_bounds_member Y.toRules
  choose! δ p r g far using fun k (l : Angle.frac k ≠ 0) => (Apart.differs R lim h l).exists_jets u (y := k) rfl z
  have : Countable Fld := Finsupp.Countable.of_moduleFinite (R := ℚ)
  refine ⟨.range fun x : Fld × ℚ => (.ofLegs (.real x.2) (.real x.2 * r x.1), g x.1), Set.countable_range _, fun P N d f m => moves_of_tells fun k l => ?_⟩
  choose! ω o near using fun (η : ℝ) (p : η > 0) => Metric.nhds_basis_closedBall.eventually_iff.1 <|
    (Continuous.tendsto' (f := fun t : Adele => g k * slide t * (g k)⁻¹) ((continuous_slide.const_mul _).mul_const _) 0 1 (by simp)).eventually_mem
      (moves_mem Y.toRules (fun _ : Unit => 1) (η := η / 8) (by positivity))
  refine ⟨δ k, p k l, ω, o, fun b q => ?_⟩
  obtain ⟨t, t0, small⟩ := exists_rat_btwn (div_pos q z)
  obtain ⟨B, ⟨e, -⟩, e', s⟩ := bounds 1 t0 (Leg.real t * r k).pos
  replace s := s P.toPolys (m := .ofLegs (.real t) (Leg.real t * r k)) d (by simp) (by rw [Member.ofLegs_zero, Leg.coe_real t0]) (by rw [Member.ofLegs_one])
  have half (g) : rank (F.value Y.toRules · (.ofLegs (.real t) (Leg.real t * r k))) g = 1 / 2 := by simp only [rank, value, F.rk_member, tendsto_const_nhds.limUnder_eq]; norm_num
  replace m : P.HasLeaf N (F.value Y.toRules · (.ofLegs (.real t) (Leg.real t * r k))) (g k) := (m _ (Set.mem_range_self (k, t)) :)
  obtain ⟨X, v⟩ := exists_hasValue_forall_angle (ω := ω) s f m (e.trans_le ((lt_div_iff₀' z).1 small).le) fun η p θ t l z => by
    rw [show g k * slide (θ + t) = g k * slide t * (g k)⁻¹ * (g k * slide θ) by rw [add_comm, slide_add]; group]
    exact s.near _ z (by positivity) (by rw [e']; exact near η p (by simpa))
  obtain ⟨θ, far⟩ := far k l P.scaledPoints d t t0 fun g => by have := circle s (P.row_pt _ P.unit) g; rwa [half, e] at this
  refine ⟨X, θ, ?_⟩
  exact ((v θ).le_excess_of_eventually_le_excess_jets (v (θ + _)) far).trans (excess_le_dist₂ ..)

end RankTwoForms.Points.Far.Chart
