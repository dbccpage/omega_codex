import Gln.GaussianModel.SteinbergForms.Legs.Values.CoordinateHeights
import Gln.GaussianModel.SteinbergForms.Legs.Values.CoverOfCodes
import Gln.GaussianModel.SteinbergForms.Theta.Types

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Motives Maass Filter Topology Lin.Sub
open SteinbergForms.Theta (Config Pattern Family Test HaveSameType)
open SteinbergRankThree (Origin)

variable {O : Origin} {A ι : Type} {d : ℕ} {c ε : ℝ}

instance {L : Lin} [World L] [HasCopies L] : IsRich (constants L).lin := (Integers.rich le_rfl).isRich_lin

theorem _root_.Maass.SameType.eq_of_mem {Ω Ω' : Lin} [Sited Ω] [Sited Ω'] [Complete Ω'] {k : SubField Ω} {j : PartialFieldEmb k Ω'} {G : Type*} {X : G → Ω.Sub Unit}
    {Y : G → Ω'.Sub Unit} (h : SameType j X Y) (g) (m : k (X g)) : Y g = j (X g) := (h.extend_gen g).symm.trans (h.extend_const m)

variable (O) in
def AllPoints (x : GalQ → ℝ → Family O.L A) : Prop := ∀ {α : Type} [Finite α] {w} (a : α → A × ℝ), 0 < w → IsPoint O.W fun γ t => (x γ t w).comap a

theorem isPoint_test {k : Lin} [Tensor k] {x : GalQ → ℝ → ι → Family O.L A} (T : Test k ι A) (h : ∀ b, AllPoints O (x · · (T.label b))) :
    IsPoint O.W fun γ t => T.config (x γ t) := by
  simp only [T.config_eq]; exact .tensor (fun b => h b _ (T.degree_pos b)) _

namespace AllPoints
variable {x : GalQ → ℝ → Family O.L A} (h : AllPoints O x) {p : Pattern (constants O.L).lin A} (reg : ∀ γ t, (p.map (constants O.L).incl).Regular (x γ t) d c)
include h

local notation "val " γ:max t:max => Pattern.value (Pattern.map p (SubField.incl (constants O.L))) (x γ t)

include reg in
theorem near (e : 0 < ε) : ∀ᶠ u : GalQ × ℝ in 𝓝 (1, 0), ∀ γ t, dist (val (γ * u.1) (t + u.2)) (val γ t) ≤ ε := by
  obtain ⟨n, _, ν, -, δ, q, k⟩ := p.exists_near d (reg 1 0).pos e
  have one (k : Fin n) : ∀ᶠ u : GalQ × ℝ in 𝓝 (1, 0), ∀ γ t, ((p.map (constants O.L).incl).config (x (γ * u.1) (t + u.2)) (p.param k) ν).Below
      ((p.map (constants O.L).incl).config (x γ t) (p.param k) ν) δ := by
    have := h (fun a : Option _ => a.elim (p.probe, ν) fun a => (p.site a, p.order a - p.param k)) (add_pos p.degree_pos (p.param_pos k))
    exact (this.level.prod_nhds (this.continuous δ q)).mono fun u a γ t => ((a.1 γ _).trans (a.2 γ t)).mono (by simp)
  replace one := eventually_all.2 one
  filter_upwards [one, ((by fun_prop : Continuous fun u : GalQ × ℝ => (u.1⁻¹, -u.2)).tendsto' (1, 0) (1, 0) (by simp)).eventually one] with u a b γ t
  linarith [k _ (reg (γ * u.1) (t + u.2)) (reg γ t) fun k => ⟨a k γ t, by simpa using b k (γ * u.1) (t + u.2)⟩]

variable [Sheaves O.L] [Places O.L] (C : TrueCover O) [C.Usual]
include reg

theorem sameType (γ t z) : SameType (C.N.act z) (fun _ : Unit => val γ t) fun _ => val ((C.W.gal z)⁻¹ * γ) (t + C.Z.pos z) := by
  have : IsRich C.N.field.lin := (Integers.rich C.N.act.constants_le).isRich_lin
  let j := (C.N.act z).after C.N.field.incl fun _ _ => C.N.field.incl_mem
  have s : HaveSameType C.N.field.incl j (fun _ : Unit => x γ t) fun _ => x ((C.W.gal z)⁻¹ * γ) (t + C.Z.pos z) := fun T =>
    ((isPoint_test (x := fun γ t _ => x γ t) T fun _ => h).count_act (fun _ => C.N.field.incl_mem _) γ t z).symm
  let i : SitedFieldEmbedding (constants O.L).lin C.N.field.lin := (constants O.L).incl.codRestrict _ fun _ _ X => C.N.act.constants_le ((constants O.L).incl_mem X)
  have a : C.N.field.incl.comp i = (constants O.L).incl := SitedFieldEmbedding.ext fun _ _ _ => SitedFieldEmbedding.incl_codRestrict ..
  have b : j.comp i = (constants O.L).incl := SitedFieldEmbedding.ext fun _ _ X => (congrArg _ (SitedFieldEmbedding.incl_codRestrict ..)).trans (C.N.act.const z ((constants O.L).incl_mem X))
  have := s.sameType (fun _ : Unit => p.map i) id fun _ => ⟨d, c, by simpa [a] using reg γ t⟩
  simp only [Pattern.map_map, a, b] at this
  intro α _ p g K m
  obtain ⟨K, rfl⟩ : ∃ K', C.N.field.incl K' = K := ⟨_, SubField.incl_toLin m⟩
  simpa [j] using this p g _ (C.N.field.incl.range_self K)

theorem exists_code : ∃ θ : Classes O.codes.Θ.primes C.Z, θ.IsCode fun z => val (C.W.gal z)⁻¹ (C.Z.pos z) := by
  obtain ⟨θ, -, -, period⟩ := exists_periods C.N one_pos
  have r : AllReduce O.W x.uncurry x.uncurry _ _ := fun a w => (h a w).down
  have N : (p.map (constants O.L).incl).In Neutral := ⟨fun _ => (constants O.L).incl_mem _, fun _ => (constants O.L).incl_mem _⟩
  refine ⟨θ, Metric.uniformContinuous_iff_le.2 fun ε e => ?_, fun ε e => ?_, fun ε e => ?_⟩
  · obtain ⟨r, q, k⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <|
      ((by fun_prop : Continuous fun z => ((C.W.gal z)⁻¹, C.Z.pos z)).tendsto' 1 (1, 0) (by simp)).eventually (h.near reg e)
    refine ⟨r, q, fun a b l => ?_⟩
    obtain ⟨u, rfl⟩ := mul_right_surjective b a
    simpa [add_comm] using @k u (by rwa [Metric.mem_closedBall, ← dist_mul_right _ _ b, one_mul]) (C.W.gal b)⁻¹ (C.Z.pos b)
  · exact (r.exists_dist_le_and_height_le (fun _ => (Real.exp_pos _).le) (fun _ _ _ _ r => r.2.2 ▸ Real.exp_pos _) N (reg 1 0).pos (fun _ => reg _ _) e).imp fun _ k z => k (_, _)
  have e' : 0 < ε / 5 := by positivity
  obtain ⟨n, δ, q, K, η, pos, k⟩ := r.congruent (fun _ => (Real.exp_pos _).le) (fun _ _ _ _ r => r.2.2 ▸ Real.exp_pos _) N (reg 1 0).pos (fun _ => reg _ _) O.codes e'
  refine ⟨η, pos, fun z => Symmetry.window_le_of_most (S := ∅) e (by simp) ?_⟩
  obtain ⟨f, cost, k⟩ := k ((C.W.gal z)⁻¹, C.Z.pos z)
  obtain ⟨U, hU, V, hV, near⟩ := mem_nhds_prod_iff.1 <| ((by fun_prop : Continuous fun u : GalQ × C.Z =>
    (C.W.gal z * u.1⁻¹ * (C.W.gal u.2)⁻¹ * (C.W.gal z)⁻¹, (0 : ℝ))).tendsto' (1, 1) (1, 0) (by simp)).eventually (h.near reg e')
  filter_upwards [period V hV, most_le_likely C.N.exists_period, cost.typical.most _ e' (mul_pos pos (C.Z.exp_pos z)),
    most_of_twisted ((Twist.tendsto_gal.eventually_mem hU).and (Twist.eventually_le K)) C.Z.pos_one] with v cls ⟨u, a, b⟩ loss ex ⟨_, l⟩
  obtain ⟨t, ⟨m, large⟩, one, eq, rfl⟩ := ex u a b
  obtain rfl : t.u = u := by simpa using eq
  obtain ⟨w, hw⟩ := C.W.surjective t.σ⁻¹
  obtain ⟨w, hw, hp⟩ : ∃ w, (C.W.gal w)⁻¹ = t.σ ∧ C.Z.pos w = -Real.log t.P.p := ⟨C.Z.phase w * C.Z.real _, by simp [C.Z.phase_apply, hw], by simp; rfl⟩
  have h₁ := k (t.σ * (C.W.gal z)⁻¹, C.Z.pos z + -Real.log t.P.p) t.P _ ⟨by simpa using t.isFrob, by simp, rfl⟩ large (reg _ _) (fun k => by
    have : NeZero n := k.neZero
    have := (h (fun a => (p.site a, p.order a - p.param k)) (add_pos p.degree_pos (p.param_pos k))).count_act (fun a => C.N.act.constants_le (N.mark a))
      (C.W.gal z)⁻¹ (C.Z.pos z) w
    rw [hw, hp] at this
    replace this := (congrArg _ (funext fun a => (C.N.act.const w (N.mark a)).symm)).trans this
    simp only [Config.countIn_top]; exact this.ge.trans (le_add_of_nonneg_right q.le)) t.x (by simpa [one] using t.selects)
  have h₂ := (h.sameType reg C (C.W.gal z)⁻¹ (C.Z.pos z) w).rk_eq ()
  have h₃ := @near (_, _) ⟨m, cls _ a b⟩ (t.σ * (C.W.gal z)⁻¹) (C.Z.pos z + -Real.log t.P.p)
  have o := mul_pos (mul_pos pos (C.Z.exp_pos z)) (mul_pos (weight_pos t.x.1) t.selects.pos)
  rw [show η * _ * _ * _ = η * C.Z.exp z * Symmetry.depth O.codes.Θ.primes t.x by
    simp only [Real.exp_add, Real.exp_neg, Real.exp_log (prime_pos _), Symmetry.depth, t.p_eq, Flow.exp]; ring] at h₁
  replace l := l.trans_le (locDist_le_add _ _ _ _ (val (C.W.gal z)⁻¹ (C.Z.pos z)) (val (t.σ * (C.W.gal z)⁻¹) (C.Z.pos z + -Real.log t.P.p)))
  rw [t.selects.regular.locDist_eq o, dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq, dist_self] at l
  rw [hw, hp] at h₂
  rw [show t.σ * _ * _ = (C.W.gal (z * (θ.cls t.x)⁻¹))⁻¹ by simp only [map_mul, map_inv]; group, add_zero] at h₃
  rw [show C.Z.pos (z * (θ.cls t.x)⁻¹) = C.Z.pos z + -Real.log t.P.p by simp [θ.pos_cls, t.p_eq]] at l
  replace loss := loss _ le_rfl
  simp only [Function.uncurry, Symmetry.depth] at h₁ loss
  exact (by linarith : False)

omit [C.Usual] in
theorem mem [C.Large] (γ t) : C.N.field (val γ t) := by
  obtain ⟨θ, code⟩ := h.exists_code reg C
  obtain ⟨C', _, l, m⟩ := (eventually_usual.and (eventually_trueCovers ((Maass.Legs.eventually_le_covers C.N).and (Maass.Legs.eventually_fieldOf_le code)))).exists
  obtain ⟨z, e⟩ := C.W.surjective γ⁻¹
  replace m : C'.N.field (val γ t) := by simpa [C.Z.phase_apply, e] using (fieldOf_le.1 m).2 (C.Z.phase z * C.Z.real t)
  refine C.mem_of_fixed l m fun g zero k => ((h.sameType reg C' γ t g).eq_of_mem () m).symm.trans ?_
  have : C'.W.gal g = 1 := AlgEquiv.ext fun a =>
    let ⟨n, m⟩ := Fields.exists_mem_layer a; C'.W.mem_group.1 ((SteinbergRankThree.Artin.mem_group _).2 ⟨1, k (algebraMap (Fields.layer n) Qbar)⟩) ⟨a, m⟩
  simp [this, zero]

omit [C.Usual] in
theorem act [C.Large] (γ t z) : C.N.act z (val γ t) = val ((C.W.gal z)⁻¹ * γ) (t + C.Z.pos z) := ((h.sameType reg C γ t z).eq_of_mem () (h.mem reg C γ t)).symm

end AllPoints
end SteinbergForms.Legs
