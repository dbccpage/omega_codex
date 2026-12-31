import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.AngleSeparation.ValueStabiliser
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.Main
import Gln.GaussianModel.RankTwo.Points.Line.MemberDirections
import Gln.GaussianModel.RankTwo.Points.Separation.Defs
import Gln.GaussianModel.RankTwo.Points.Separation.UnipotentAction

noncomputable section
namespace RankTwoForms.Integers.Orbits.Apart
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology
open scoped MatrixGroups

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ξ ε : ℝ} (Y : Coordinate W)

theorem eventually_regular (Λ : Lattices.Lat) (x : 0 < ξ) : ∀ᶠ r in atTop.comap Leg.toReal, ∀ B : G, B = Λ → ∀ w, ∀ᶠ α in cofinite, Y.ex ⟨B, r * w, w, α⟩ ≤ ξ := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective Λ
  filter_upwards [Y.far A (half_pos x), tendsto_comap.eventually_ge_atTop 1] with r h o B e w
  have l : (w : ℝ) ≤ (r * w : Leg) := by rw [Leg.coe_mul]; exact le_mul_of_one_le_left w.pos.le o
  obtain ⟨γ, rfl⟩ := mk_eq_mk.1 e
  obtain ⟨n, h⟩ := eventually_atTop.1 h
  obtain ⟨ζ, big, z⟩ : ∃ ζ ≥ n, (γ * .upper ζ : IntMat) 1 1 ≠ 0 := by
    by_contra! z; have := γ.det_eq ▸ γ.det_ne_zero; have a := z n; have b := z (n + 1); simp [Matrix.mul_apply] at a b; grind
  have low := (Points.Line.limitEx_le Y.toRules _).trans <| (Y.ex_eq (Near.rational (B := B) l z)).ge.trans (c := ξ / 2) (by simpa [mul_assoc] using h ζ big w)
  obtain ⟨T, -, k⟩ := Points.Line.exists_ex_le Y.toRules (Points.Line.fits_one (l := (r * w, w)) l) B (half_pos x)
  refine T.eventually_cofinite_notMem.mono fun α n => ?_
  have := k α n
  rw [show Member.problem 1 _ = ⟨B, r * w, w, α⟩ by simp [Member.problem, Problem.on_zero]] at this
  exact this.trans ((add_le_add_left low _).trans (add_halves ξ).le)

theorem exists_regular (e : 0 < ε) : ∃ h > 0, ∀ {B} {s w : Leg} {x}, (w : ℝ) ≤ s →
    Pair Y.toRules h (ε + ε + ε) ⟨B, s, w, 0⟩ ⟨B * slide (Adele.inf (toArch x)), s, w, 0⟩ → ∃ u : FldInt, shear (u • x) ∉ idle Y.toRules := by
  obtain ⟨h', z', shift⟩ := exists_shift Y.toRules one_pos e
  obtain ⟨h, z, up⟩ := exists_up Y.toRules z' e
  refine ⟨h, z, fun {B s w x} l pair => (exists_inverse x 6).imp fun a often idle => ?_⟩
  obtain ⟨ξ, o, S, idle⟩ := idle 1 ε e
  have m := (eventually_near s w (half_pos z) B).and ((continuous_mul_const _).continuousAt.eventually (eventually_near s w (half_pos z) (B * slide (Adele.inf (toArch x)))))
  have big : Tendsto (fun p : RayPrime => p.leg ^ 6 * (s / w)) cofinite (atTop.comap Leg.toReal) := tendsto_comap_iff.2 <| by
    simpa only [Function.comp_def, Leg.coe_mul, Leg.coe_pow, RayPrime.coe_leg] using ((tendsto_pow_atTop (n := 6) (by simp)).comp tendsto_prime).atTop_mul_const (s / w).pos
  obtain ⟨p, ⟨_, ea⟩, u, shape, long⟩ := (often.and_eventually ((up pair _ (mul_pos (half_pos z) s.pos)).and
    ((eventually_shape isOpen_interior ⟨_, mem_interior_iff_mem_nhds.2 m⟩).and
      (big.eventually (S.eventually_all.2 fun b _ => (finite_lattices b).eventually_all.2 fun Λ _ => eventually_regular Y Λ o))))).exists
  obtain ⟨γ, k, -, m⟩ := shape ‹_›
  replace m := interior_subset m
  have c₁ := (Congruent.near m.1).trans (congruent_angle W l (half_pos z).le (ofInt γ) (p := p) (φ := 0) (by simp))
  have c₂ := (Congruent.near m.2).trans (by
    rw [mul_assoc _ (slide (k : Adele)), ← slide_add]
    exact congruent_angle W l (half_pos z).le (ofInt γ) (p := p) (φ := .inf (toArch (a • x))) (by rwa [Angle.coe_add, Angle.coe_int, zero_add]))
  rw [add_halves] at c₁ c₂
  let R : Ray := ⟨ofInt γ, p.leg ^ 6 * s, w, 0, 1, l.trans (by
    rw [Leg.coe_mul, Leg.coe_pow, p.coe_leg]; exact le_mul_of_one_le_left s.pos.le (one_le_pow₀ (one_lt_prime p).le))⟩
  obtain ⟨q, far⟩ := (shift R (shear (a • x)) (c := ε) one_ne_zero (by simp [R]) (by simpa [R, Ray.problem, ofRat_shear] using u c₁ c₂) 1).exists
  have inj : Function.Injective fun m : FldInt => ((q.gen * m : FldInt) : Fld) * 1 := fun _ _ => by simp
  obtain ⟨m, good⟩ := (inj.tendsto_cofinite.eventually (S.eventually_all.2 fun b m => R.eventually_good Y.toRules (ξ := ξ) (a := b) one_ne_zero
    (by simpa only [mul_assoc, div_mul_cancel] using long b m _ ⟨γ, rfl⟩ _ rfl w))).exists
  exact (far _ (dvd_mul_right _ m)).2.le.not_gt (by simpa only [one_mul, Ray.act_one] using idle _ good)

def unipotentCommutator {R : Type} [CommRing R] (t e : R) : SL(2, R) := ⟨!![1 - t * e, t ^ 2 * e; -t * e ^ 2, 1 + t * e + t ^ 2 * e ^ 2], by simp; ring⟩

theorem upper_mul_lower_eq_correctionMatrix_mul {R : Type} [CommRing R] {t e ζ : R} (h : t * e * ζ = t) : upper ζ * lower (-(t * e ^ 2)) = unipotentCommutator t e * (upper t * upper ζ) := by
  apply ext_entries <;> simp only [mul_entry] <;> simp [unipotentCommutator] <;> grind only

theorem tendsto_correctionMatrix_one (t : Adele) : Tendsto (unipotentCommutator t) (𝓝 0) (𝓝 1) := Continuous.tendsto' (.subtype_mk (by fun_prop) _) _ _ (by entries [unipotentCommutator])

theorem eventually_angle (q : G) {t : Adele} (inf : t.2 = 0) (z : 0 < ε) :
    ∀ᶠ ζ : ℕ in atTop, ∃ ψ, ∀ s w, Near ε ⟨q * upper t * upper (ζ : Adele), s, w, 0⟩ ⟨q * upper (ζ : Adele) * slide ψ, s, w, 0⟩ := by
  have e : Tendsto (fun e : ℝ => Adele.inf (e • 1)) (𝓝 0) (𝓝 0) := (Adele.continuous_inf.comp (by fun_prop)).tendsto' _ _ (by simp)
  have small := ((Continuous.tendsto' (f := fun g => move (q * g * q⁻¹)) (by fun_prop) 1 0 (by simp)).comp
    ((tendsto_correctionMatrix_one t).comp (e.comp tendsto_inv_atTop_nhds_zero_nat))).eventually_le_const z
  filter_upwards [eventually_ne_atTop 0, small] with ζ n m
  have inv : t * .inf ((ζ : ℝ)⁻¹ • 1) * ζ = t := by ext <;> simp [inf, n, mul_comm (t.1 _)]
  dsimp only [Function.comp] at m
  generalize Adele.inf _ = e at inv m
  refine ⟨Leg.mu⁻¹.val * -(t * e ^ 2), fun s w => ?_⟩
  have := (Near.of_move (P := ⟨q * upper t * upper (ζ : Adele), s, w, 0⟩) (q * unipotentCommutator t e * q⁻¹)).mono m
  simpa only [Problem.translate_mk, mul_assoc, inv_mul_cancel_left, ← lower_eq_slide, upper_mul_lower_eq_correctionMatrix_mul inv] using this

variable {Y} {Ω : Lin} [Tensor Ω] {S : Members Ω} (R : S.Realises Y) (lim : Y.HasLimits) (h : Y.Faithful)
include R lim h

theorem exists_angle : ∃ c > 0, ∀ ξ > 0, ∃ (ψ : Adele) (B : G) (s w : Leg), (w : ℝ) ≤ s ∧ Pair Y.toRules ξ c ⟨B, s, w, 0⟩ ⟨B * slide ψ, s, w, 0⟩ := by
  by_cases! triv : ∃ k : ModN, k ≠ 0
  · obtain ⟨c, p, h⟩ := h.differs _ triv.choose_spec
    exact ⟨c, p, fun ξ x => let ⟨B, s, w, l, a, b, c⟩ := h ξ x; ⟨_, B, s, w, l, a, b, c⟩⟩
  obtain ⟨q, t, n⟩ := Points.Separate.exists_moved R lim h.moves
  obtain ⟨c, p, lt⟩ := exists_pos_mul_lt (dist_pos.2 n.symm) 2
  refine ⟨c, p, fun ξ x => ?_⟩
  obtain ⟨h, z, near⟩ := exists_near Y.toRules x p
  let x : Fin 2 → Letter := ![(none, .translate q), (none, .translate (q * upper t))]
  have d := R.moving 1 1 x (.map (.pull Sigma.snd) ⊤) (Class.map _ (Class.top _))
  simp only [R.emb.map_map _ (Class.top _), R.emb.map_top, Points.Separate.rk_block_pair] at d
  have ex (m) := (Y.tendsto_ex_letter 1 (none, m)).eventually_le_const (lim.least_moving m ▸ z)
  have far : ∀ᶠ P in genericLimit 1, ∃ l ζ, P = onLine 1 l ζ ∧ (l.2 : ℝ) ≤ l.1 ∧
      ∃ ψ, ∀ s w, Near h ⟨q * upper t * upper (ζ : Adele), s, w, 0⟩ ⟨q * upper (ζ : Adele) * slide ψ, s, w, 0⟩ :=
    eventually_bind.2 <| (tendsto_comap.eventually_ge_atTop 1).mono fun l a => eventually_map.2 ((eventually_angle q (triv t.2) z).mono fun ζ k =>
      ⟨l, ζ, rfl, (one_le_div l.2.pos).1 a, k⟩)
  obtain ⟨_, ⟨l, ζ, rfl, le, ψ, m⟩, d, a, b⟩ := (far.and ((d.eventually_le_const (u := 1 / 2 - c) (by
    simp [x, Members.letter]; simp [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂] at lt; linarith only [lt])).and ((ex (.translate q)).and (ex (.translate (q * upper t)))))).exists
  simp [x, Rules.letter, Letter.problem, Member.problem] at a b d
  exact ⟨ψ, q * upper (ζ : Adele), l.1, l.2, le, near ⟨a, b, by simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Y.rk_val]; linarith only [d]⟩ (Near.refl.mono z.le) (m ..)⟩

theorem differs {x : Fld} (n : Angle.frac x ≠ 0) : Differs Y.toRules (slide (Adele.inf (toArch x))) := by
  have same {φ ψ : Adele} (e : (φ : Angle) = ψ) {B} {s w : Leg} (l : (w : ℝ) ≤ s) : Near 0 ⟨B * slide φ, s, w, 0⟩ ⟨B * slide ψ, s, w, 0⟩ := by
    obtain ⟨k, rfl⟩ := Angle.coe_eq_coe_iff.1 e
    rw [slide_add, ← mul_assoc]; exact (Near.lower l k).symm
  by_cases int : x ∈ (algebraMap FldInt Fld).range
  · obtain ⟨k, rfl⟩ := int
    obtain ⟨c, p, h⟩ := h.differs (-toModN k) fun e => n (Angle.frac_eq_zero.2 ⟨k, toModN_eq_zero.1 (neg_eq_zero.1 e), rfl⟩)
    exact ⟨c, p, fun ξ x => let ⟨B, s, w, l, a, b, c⟩ := h ξ x
      ⟨B, s, w, l, .congr ⟨a, b, c⟩ .refl (same (Angle.coe_eq_coe_iff.2 ⟨k, Prod.ext (by simp) (by simp)⟩).symm l)⟩⟩
  by_contra no
  obtain ⟨M, mem, dense⟩ := exists_dense (toRat_mem_valueStabiliser _) (reflect_mem_valueStabiliser _) (mem_stabiliser_of_not_differs (by simp) (ofRat_shear x ▸ no)) int
  obtain ⟨c, p, h⟩ := exists_angle R lim h
  obtain ⟨c, rfl⟩ : ∃ a, c = a + a + a + a := ⟨c / 4, by ring⟩
  replace p : 0 < c := by linarith
  obtain ⟨ξ, o, reg⟩ := exists_regular Y p
  obtain ⟨ξ', o, near⟩ := exists_near Y.toRules o p
  obtain ⟨ψ, B, s, w, l, pair⟩ := h ξ' o
  obtain ⟨_, ⟨y, m, rfl⟩, φ, close, e⟩ := dense.inter_nhds_nonempty (Angle.isOpenQuotientMap_coe.isOpenMap.image_mem_nhds
    (((continuous_slide.tendsto ψ).const_mul B).eventually (eventually_near s w o _)))
  obtain ⟨u, k⟩ := reg (x := y) l ((near pair (Near.refl.mono o.le) close).congr .refl (same e.symm l))
  exact k (mem _ (M.smul_mem u m))

end RankTwoForms.Integers.Orbits.Apart
