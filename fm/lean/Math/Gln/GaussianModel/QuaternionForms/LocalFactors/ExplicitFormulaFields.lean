import Gln.GaussianModel.QuaternionForms.LocalFactors.Stabilisers
import Gln.GaussianModel.QuaternionForms.LocalFactors.FunctionalEquation
import Gln.GaussianModel.QuaternionForms.Cone.StandardRepresentation.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Cone
open GaussianFoundations (Flow)
variable {K L G V : Type} [CField K] [CField L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {α : Translations K Flow.line}
  {β : Translations L (Flow.line × G)} {i : K →ₒ L} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {π : Representation ℂ G V}

theorem IsUnitaryRep.integral_trace (u : IsUnitaryRep π) [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    ∫ g, (π g).trace ℂ V ∂μ = Module.finrank ℂ π.invariants := by
  have i := Factors.integrable μ (continuous_clm_apply (f := fun g => (π g).toContinuousLinearMap) |>.2 u.continuous)
  refine ((LinearMap.trace ℂ V ∘ₗ ContinuousLinearMap.coeLM ℂ).toContinuousLinearMap.integral_comp_comm i).trans (LinearMap.IsProj.trace ⟨fun x g => ?_, fun x m => ?_⟩)
  all_goals simp only [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.integral_apply i]
  · exact ((π g).toContinuousLinearMap.integral_comp_comm (i.apply_continuousLinearMap x)).symm.trans (.trans (by simp) (integral_mul_left_eq_self _ g))
  · simp [m _]

theorem IsUnitaryRep.exists_matrices (u : IsUnitaryRep π) : ∃ (n : ℕ) (m : Module.End ℂ V ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (H : Type) (_ : Group H)
    (_ : TopologicalSpace H) (_ : IsTopologicalGroup H) (_ : CompactSpace H) (_ : TopologicalSpace.MetrizableSpace H) (f : G →ₜ* H)
    (r : H →ₜ* Matrix.unitaryGroup (Fin n) ℂ), Surjective f ∧ ∀ g, r (f g) = m (π g) := by
  obtain ⟨n, ⟨B⟩⟩ : ∃ n, Nonempty (OrthonormalBasis (Fin n) ℂ V) := ⟨_, ⟨stdOrthonormalBasis ℂ V⟩⟩
  obtain ⟨f, e⟩ : ∃ f : G →* Matrix.unitaryGroup (Fin n) ℂ, ∀ g, f g = (π g).toMatrixAlgEquiv B.toBasis :=
    ⟨((LinearMap.toMatrixAlgEquiv B.toBasis).toMonoidHom.comp π).codRestrict _ fun g =>
      (LinearIsometry.toLinearIsometryEquiv ⟨π g, u.norm g⟩ rfl).toMatrix_mem_unitaryGroup B B, fun _ => rfl⟩
  have c : Continuous f := continuous_induced_rng.2 (continuous_matrix fun a b => by
    simpa [e, LinearMap.toMatrixAlgEquiv_apply, B.repr_apply_apply] using continuous_const.inner (𝕜 := ℂ) (u.continuous (B b)))
  have : TopologicalSpace.MetrizableSpace (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (TopologicalSpace.MetrizableSpace (Fin n → Fin n → ℂ))
  exact ⟨n, _, f.range, _, _, inferInstance, isCompact_iff_compactSpace.1 (isCompact_range c), (IsEmbedding.subtypeVal.comp .subtypeVal).metrizableSpace,
    ⟨f.rangeRestrict, c.subtype_mk _⟩, ⟨f.range.subtype, continuous_subtype_val⟩, f.rangeRestrict_surjective, e⟩

namespace Translations

theorem Extends.exists_rep (x : β.Extends α i (.fst _ G)) (u : IsUnitaryRep π) : ∃ (Z : Flow) (q : _ →ₜ* Z) (_ : Level α β i q) (ρ : GaussianFoundations.Zeros.URep Z),
    (∀ σ, ρ.char (q σ) = (π σ.2).trace ℂ V) ∧ ∫ g, ρ.char g ∂GaussianFoundations.Zeros.haar Z = Module.finrank ℂ π.invariants := by
  obtain ⟨n, m, H, _, _, _, _, _, f, r, onto, eq⟩ := u.exists_matrices
  let Z := Flow.prod H
  let q : Flow.line × G →ₜ* Z := .prodMap (.id _) f
  let ρ : GaussianFoundations.Zeros.URep Z := ⟨Fin n, (Submonoid.subtype _).comp (r.1.comp (Flow.snd H).1), continuous_subtype_val.comp (r.2.comp continuous_snd),
    fun z => congrArg Subtype.val (map_inv r z.2), fun _ => congrArg Subtype.val (map_one r)⟩
  let π' : Representation ℂ Z.ker V := m.symm.toMonoidHom.comp (ρ.hom.comp Z.ker.subtype)
  have e (g) : π' ⟨q (1, g), rfl⟩ = π g := m.symm_apply_eq.2 (eq g)
  have s : Surjective fun g => (⟨q (1, g), rfl⟩ : Z.ker) := fun z => (onto z.1.2).imp fun _ e => Subtype.ext (Prod.ext z.2.symm e)
  have tr (σ) : ρ.char (q σ) = (π σ.2).trace ℂ V := (congrArg Matrix.trace (eq σ.2)).trans
    ((Matrix.trace_toLin'_eq _).symm.trans (LinearMap.trace_map (m.trans Matrix.toLinAlgEquiv') _))
  refine ⟨Z, q, (x.exists_fixed q (surjective_id.prodMap onto) fun _ => rfl).choose, ρ, tr, ?_⟩
  rw [show π.invariants = π'.invariants by ext; simp only [Representation.mem_invariants, s.forall, e],
    ← IsUnitaryRep.integral_trace (π := π') ⟨s.forall.2 fun g => e g ▸ u.norm g, fun y =>
      (LinearMap.applyₗ (R := ℂ) y ∘ₗ m.symm.toLinearMap).continuous_of_finiteDimensional.comp (ρ.continuous.comp continuous_subtype_val)⟩ (GaussianFoundations.Zeros.haar Z)]
  exact congrArg _ (funext (s.forall.2 fun g => e g ▸ tr (1, g)))

theorem Place.exists_spot [α.Integral] (o : α.Place) : ∃ v, o.IsOver v := α.arithmetic.choose_spec.exists_spot o

namespace Hypothesis
variable [α.Integral] (H : α.Hypothesis) {o : α.Place} {C : o.Completion} {p : Nat.Primes}
include H

theorem largest (C : o.Completion) (h : o.IsOver p) : Nonempty (Largest C) := H.nonempty_largest C h (H.infinity.exists_half_prime C h)

theorem exists_product (T : Largest C) (h : o.IsOver p) : ∃ w : T.M.G ≃ₜ* WeilGroup p × S3, ∀ σ, (w σ).2 = T.Y.rot σ ∧ WeilGroup.weilToQuaternion (w σ) = T.Y.u σ :=
  let ⟨X, k⟩ := H.eventually_product C h
  let ⟨w, _, e, _⟩ := k _ (T.localisation X) _ _ T.obeys T.bot; ⟨w, fun σ => ⟨(e σ).1, (e σ).2.1⟩⟩

theorem localGroups : α.LocalGroups := by
  obtain ⟨κ, A⟩ := α.arithmetic
  have := A.closed
  refine ⟨fun z n => (A.curve.some.exists_place n).imp fun o e => ⟨e, ?_⟩, ?_, fun p => ?_, A.nonempty_completion,
    fun C => ⟨C.disc.exists_disc_agrees.nonempty, fun M => let ⟨Δ, _⟩ := exists_obeys M; ⟨Δ.exists_disc_agrees.nonempty, ⟨Δ⟩⟩⟩, fun {o} C => ?_, fun C h => ?_, fun C p h => ?_⟩
  · obtain ⟨_ | p, h⟩ := o.exists_spot; exacts [.inl h, .inr ⟨p, h⟩]
  · obtain ⟨o, h⟩ := A.exists_place none
    refine ⟨o, h, fun o' k => ?_⟩
    obtain ⟨t, rfl⟩ := A.conjugate h k
    obtain ⟨σ, rfl⟩ := Spot.line h t
    exact Place.ext fun a => (Place.smul_apply ..).trans (σ.2 a)
  · obtain ⟨o, h⟩ := A.exists_place p
    exact ⟨o, fun o' => ⟨A.conjugate h, fun ⟨t, e⟩ => e ▸ h.smul t⟩⟩
  · suffices ∃ M : C.S.Covering, M.HasHalf from this.imp fun M h N l _ _ => h.bot l
    obtain ⟨_ | p, h⟩ := o.exists_spot; exacts [H.infinity.exists_half C h, H.infinity.exists_half_prime C h]
  · obtain ⟨T, w, -, e⟩ := exists_largest_infinity C H.infinity h
    exact ⟨T.M, w, T.top, ⟨_, _, T.obeys, T.bot, e⟩, T.M.algClosed ⟨Place.pos_injective _, Spot.line h⟩ T.top⟩
  obtain ⟨T⟩ := H.largest C h
  obtain ⟨w, e⟩ := H.exists_product T h
  exact ⟨T.M, w, T.top, _, _, T.obeys, T.bot, fun σ => (e σ).2⟩

theorem injective [AlgClosed L] {T : Largest C} (f : Embedding β i T) {v} (h : o.IsOver v) (k : α.HasSpin v) : Injective f.ι :=
  (injective_iff_map_eq_one _).2 fun σ e => by
    obtain ⟨Z, X, κ, c, N, A, form, w, bad⟩ := k
    have rot := Shape.rot_eq_one ((T.localisation X).image_ker h T.obeys A form w bad) (f.eq_one e _)
    obtain _ | p := v
    · obtain ⟨per, im⟩ := T.holds (eventually_image C h)
      obtain ⟨g, im⟩ := im _ _ T.obeys
      exact T.obeys.eq_one (Spot.line per) (im ▸ Spin.conjBy_pin_ne g) (by rw [← (T.localisation X).r.pos_map, f.eq_one e, pos_one]) (rot ▸ one_mem _)
    obtain ⟨X, k⟩ := H.eventually_product C h
    obtain ⟨-, -, -, one⟩ := k _ (T.localisation X) _ _ T.obeys T.bot
    exact one σ (f.eq_one e _) rot

theorem theoremC {P : Set Nat.Primes} (spin : ∀ p ∈ P, α.HasSpin p) : α.LocalGroupsTheorem P := by
  refine ⟨H.localGroups, fun L G _ _ _ _ _ _ β i x => ?_⟩
  obtain ⟨κ, A⟩ := α.arithmetic
  choose o h using A.exists_place
  have C (v : Spot) := (A.nonempty_completion (o v)).some
  obtain ⟨T₀, w₀, im, u₀⟩ := exists_largest_infinity (C none) H.infinity (h none)
  obtain ⟨T, rfl⟩ : ∃ T : ∀ v, Largest (C v), T none = T₀ := ⟨Option.rec T₀ fun p => (H.largest _ (h p)).some, rfl⟩
  choose w rot u using fun p : Nat.Primes => H.exists_product (T p) (h p)
  have f (v : Spot) := (x.nonempty_embedding (T v)).some
  let ι (v : Spot) : (T v).M.G →ₜ* _ := ⟨(f v).ι, (f v).continuous x⟩
  have map (v : Spot) {W : Type} [Group W] [TopologicalSpace W] (w : (T v).M.G ≃ₜ* W) (u) (e : ∀ σ, u (w σ) = (T v).Y.u σ) :
      α.IsLocalMap β i v.periods u ((ι v).comp w.symm) :=
    ⟨_, C v, _, w, (f v).e, h v, (T v).top, ⟨_, _, (T v).obeys, (T v).bot, e⟩, (f v).base, fun σ a =>
      ((f v).equivariant σ a).trans (congrArg (fun σ => (f v).e (β ((f v).ι σ) a)) (w.symm_apply_apply σ).symm)⟩
  have stab (v : Spot) {W : Type} [Group W] [TopologicalSpace W] (w : (T v).M.G ≃ₜ* W) (g) :
      range (g * (ι v).comp (w.symm : W →ₜ* _) · * g⁻¹) = β.periods (β.shift g ((f v).place x)) :=
    (w.symm.surjective.range_comp (g * (f v).ι · * g⁻¹)).trans ((f v).periods_shift x g).symm
  refine ⟨_, _, ⟨map none w₀ _ u₀, fun p => map p (w p) _ (u p), fun D => ?_, fun {V} _ _ _ π un => ?_⟩,
    (H.injective (f none) (h _) H.infinity).comp w₀.symm.injective, fun p m => (H.injective (f p) (h _) (spin p m)).comp (w p).symm.injective⟩
  · simp only [stab, SetLike.coe_set_eq]
    refine Iff.trans ?_ (exists_congr fun g => Option.exists (p := fun v => β.periods (β.shift g ((f v).place x)) = D))
    refine ⟨fun ⟨n, E, _, z, e⟩ => ?_, fun ⟨g, v, e⟩ => ⟨fun z => ?_, _, _, _, e⟩⟩
    · have := A.closed
      obtain ⟨o', k⟩ := A.curve.some.exists_place (x.periods_restrict (e ▸ n))
      obtain ⟨v, a⟩ := o'.exists_spot
      obtain ⟨t, rfl⟩ := A.conjugate (h v) a
      obtain ⟨g, c⟩ := x.exists_conj ((f v).restrict_place x) ((congrArg Special.finite k.symm).trans (Special.finite_map ..))
      exact ⟨g, v, c.symm.trans e⟩
    obtain ⟨σ, p⟩ := Scaled.exists_pos (D := (T v).M.G)
    have : (f v).ι σ = 1 := by simpa [e, z] using ((f v).periods_shift x g).ge ⟨σ, rfl⟩
    rw [← (T v).M.π.pos_map, ← Cocompact.pos_coe, ← (f v).fst, this] at p; simp at p
  have pull {W : Type} [Group W] [TopologicalSpace W] (j : W →ₜ* Flow.line × G) : IsUnitaryRep (π.comp ((MonoidHom.snd _ _).comp j.1)) :=
    ⟨fun _ => un.norm _, fun y => (un.continuous y).comp j.2.snd⟩
  have deg (p : Nat.Primes) (σ) : pos σ = WeilGroup.deg (w p σ).1 * Real.log p := by
    have := congrArg (Real.log ‖·‖) (u p σ)
    simp [WeilGroup.weilToQuaternion, norm_smul, Real.log_rpow (x := p) (mod_cast p.2.pos)] at this; linarith
  refine ⟨?_, fun gamma M ⟨a, b⟩ => ?_⟩
  · choose θ e using fun p : Nat.Primes => (Spot.cyclic ((T p).holds (eventually_image _ (h p))).1).exists_frobenius
    choose M b using fun p : Nat.Primes => Factors.exists_prime (pull ((ι p).comp (w p).symm)) (θ := (w p (θ p)).1)
      (Int.cast_eq_one.1 ((mul_eq_right₀ (log_prime_pos p).ne').1 ((deg p _).symm.trans (e p))))
    exact (Factors.exists_real (pull (W := WeilReal) ((ι none).comp w₀.symm))).imp fun _ a => ⟨M, a, b⟩
  obtain ⟨Z, q, l, ρ, char, dim⟩ := x.exists_rep un
  obtain ⟨κ, B⟩ := Integral.out l.X
  obtain ⟨c, t⟩ := B.crossing.choose_spec.exists_terms ρ
  have m (v : Spot) := (T v).localisation l.X
  have S := B.splits (fun v => (m v).above.isOver.2 (h v)) fun v => (m v).B
  have eq (v : Spot) {W : Type} [Group W] [TopologicalSpace W] (w : (T v).M.G ≃ₜ* W) (σ) : ρ.char ((m v).r σ) = (π ((f v).ι (w.symm (w σ))).2).trace ℂ V := by
    obtain ⟨g, -, e⟩ := (f v).level l (m v)
    rw [w.symm_apply_apply, ← char, e, ρ.char_comm, inv_mul_cancel_left]
  obtain ⟨r, e, k⟩ := Factors.hasEquation (M := M) t (Factors.arch_real t S B.full (T none).bot ((m none).local (h _) (T _).obeys) u₀ im a (eq none w₀))
    fun p s z => Factors.factor_prime t S B.full (T p).bot ((m p).local (h _) (T _).obeys) (w p) (rot p) (deg p) (b p) (eq p (w p)) (by linarith)
  exact Nat.cast_injective (e.symm.trans dim) ▸ k

end Hypothesis
end QuaternionForms.Translations
