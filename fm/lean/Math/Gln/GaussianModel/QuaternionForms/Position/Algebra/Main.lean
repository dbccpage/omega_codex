import Gln.GaussianModel.QuaternionForms.Position.Algebra.TwoVariableElements
import Gln.GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Quotient
import Gln.GaussianModel.QuaternionForms.Threefold.Subalgebra

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory Quaternion
set_option linter.unusedSectionVars false

variable {F F' D D' B R R' : Type} [VField F] [VComplete F] [VField F'] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] [NRing B] [NRing R] [NRing R'] {d : Const F →ᵣ R} {S : Scaling F D} {Δ : Disc S} {Z : Shape D}

local instance Position.hasConst_int {E : Type} [VField E] : HasConst (𝒪 E) := ⟨_, _, _, VField.serves E⟩

namespace Position
variable {V : Vars (𝒪.ofConst F) d (Unit ⊕ Unit)} {χ : ℝ → ℝ} {f : S3 → ℝ}

theorem comap_eq_ground {y : Pt B} {β : 𝒪 F →ᵣ B} (h : (y.hom.comp β).depth = 1) : y.comap β = .ground F := by
  ext s a
  simpa [Pt.ground] using NHom.lenTo_depth (x := y.hom.comp β) (t := 1) (by simpa using h) one_pos s a

theorem exists_vars (c : Const F →ᵣ B) : ∃ (R : Type) (_ : NRing R) (d : Const F →ᵣ R), Nonempty (Vars c d (Unit ⊕ Unit)) :=
  ⟨_, _, _, ⟨(Vars.tensor c).trans (.tensor _)⟩⟩

variable (Δ Z V) in
abbrev Second (p : Pt R) (a : ℍ) : Prop := Δ.PlacesAt Z (fun b : Bool => cond b (V.var (.inr ())) (V.old (.id F))) p (cond · a 1)

variable (Δ Z V χ) in
def Reads (g : Pt R → ℝ) (f : S3 → ℝ) : Prop := ∀ p u, ∀ τ ∈ tsupport χ, Second Δ Z V p (place τ u) → g p = f u

def spread (f : S3 → ℝ) (q : ℍ) : ℍ := ∫ p, f p • (p.1 * q * star p.1) ∂haarOn ⊤

theorem spread_mul (c : Continuous f) (u : S3) (q) : spread (fun p => f (u * p)) q = u.1⁻¹ * spread f q * u := by
  refine .trans ?_ ((ContinuousLinearMap.mulLeftRight ℝ ℍ u.1⁻¹ u).integral_comp_comm (integrable_haarOn (by fun_prop)))
  rw [spread, ← integral_mul_left_eq_self _ u⁻¹]
  simp only [mul_inv_cancel_left]; simp [GaussianFoundations.Lie.S3.inv_eq, mul_assoc]

theorem exists_reads (k : Cutoff χ) (φ : R' →ᵣ R) (c : Continuous f)
    (h : ∀ p p' τ τ' u u', Second Δ Z V p (place τ u) → Second Δ Z V p' (place τ' u') → p.comap φ = p'.comap φ → f u = f u') :
    ∃ g : Pt R' → ℝ, Continuous g ∧ Reads Δ Z V χ (fun p => g (p.comap φ)) f := by
  let K := (univ ×ˢ tsupport χ) ∩ {z : (Pt R × S3) × ℝ | Second Δ Z V z.1.1 (place z.2 z.1.2)}
  have : CompactSpace K := isCompact_iff_compactSpace.1 <| (isCompact_univ.prod k.compact).inter_right <| isClosed_iff_ultrafilter.2 fun z u l m =>
    Disc.placesAt_of_tendsto (l := u.1) ((continuous_fst.fst.tendsto z).mono_left l) (a := (cond · (place z.2 z.1.2) 1))
      (b := fun z : (Pt R × S3) × ℝ => (cond · (place z.2 z.1.2) 1))
      (Bool.rec tendsto_const_nhds (((show Continuous fun z : (Pt R × S3) × ℝ => place z.2 z.1.2 by unfold place; fun_prop).tendsto z).mono_left l))
      (Bool.rec one_ne_zero (place_ne_zero _ _)) m
  have e : Continuous fun z : K => z.1.1.1.comap φ := (Pt.continuous_comap φ).comp (by fun_prop)
  obtain ⟨g, cg, eq⟩ := GaussianFoundations.Lie.descend e.rangeFactorization rangeFactorization_surjective (f := fun z => f z.1.1.2) (by fun_prop)
    fun x y e => h _ _ _ _ _ _ x.2.2 y.2.2 (congrArg Subtype.val e)
  obtain ⟨w, r⟩ := ContinuousMap.exists_restrict_eq (isCompact_range e).isClosed ⟨g, cg⟩
  exact ⟨w, w.2, fun p u τ m s => congr($r (rangeFactorization _ ⟨((p, u), τ), ⟨trivial, m⟩, s⟩)).trans (eq _)⟩

theorem exists_spread (o : Δ.Obeys Z) (r : Z.Rigid) (V : Vars (𝒪.ofConst F) d (Unit ⊕ Unit)) : ∃ χ, Cutoff χ ∧ ∃ θ : ℍ ≃ₐ[ℝ] ℍ, ∃ C ≠ (0 : ℝ),
    ∀ {g f} q, Continuous g → Continuous f → Reads Δ Z V χ g f → θ (element Δ Z V (.ground F) χ g q) = C • spread f q := by
  obtain ⟨χ, k, -, nonneg, pos, -⟩ := exists_cutoff (τ := 0) univ_mem
  have one (i) : (ConfigurationRing.var F i).depthAt (ConfigurationRing.lift fun _ : Unit => Point.id F).pt = 1 := by rw [good_lift]; simp [Point.depth]
  obtain ⟨Γ, i, e⟩ := exists_ground Δ (ConfigurationRing.lift fun _ : Unit => Point.id F).pt fun i => ⟨by simp only [one]; simp, by simp only [one]; simp⟩
  have one := one ()
  rw [← e, depthAt_configuration_var] at one
  have z := Ground.lands_member (conf_var Γ.pt) (i ())
  generalize ConfigurationRing.var F (i ()) = x at one z
  generalize Γ.member (i ()) = b at z
  have lb : level b = 0 := by simp [← z.level, lev, one]
  obtain ⟨R', _, d', ⟨V'⟩⟩ := exists_vars (ConfigurationRing.base F Γ.ι)
  have := V'.hasConst
  obtain ⟨ray, chart, main⟩ := element_eq_smul_integral_conj (V := V') o r k (conf_var Γ.pt)
  obtain ⟨φ, alg, var⟩ := V.exists_lift (V'.alg.comp x.hom) V'.var (by simp)
  have ne {u : ℝ → ℝ} (c : Continuous u) (p : ∀ τ, 0 < u τ) : ∫ τ, χ τ * u τ ≠ 0 :=
    ((k.continuous.mul c).integral_pos_of_hasCompactSupport_nonneg_nonzero k.compact.mul_right (fun τ => mul_nonneg (nonneg τ) (p τ).le) (mul_pos pos (p 0)).ne').ne'
  refine ⟨χ, k, (Γ.pt.rot x.hom).trans (MulSemiringAction.toAlgEquiv ℝ ℍ (ConjAct.toConjAct (unitSphereToUnits ℍ (ray b)⁻¹))), _,
    mul_ne_zero (div_ne_zero (ne (u := fun τ => (Real.exp τ ^ 2)⁻¹) (by fun_prop (disch := simp)) fun _ => by positivity) four_ne_zero)
      (ne (u := fun τ => Real.exp τ ^ 4) (by fun_prop) fun _ => by positivity), fun {g f} q cg cf reads => ?_⟩
  rw [AlgEquiv.trans_apply, element_map o r k cg V' x.const alg var (comap_eq_ground one), main _ (fun p => f ((ray b)⁻¹ * p)) q (by fun_prop), map_smul, ← spread,
    spread_mul cf]
  · simp [ConjAct.units_smul_def, mul_assoc, ne_zero_of_mem_unit_sphere]
  refine fun p a e l m => reads _ _ _ m (Disc.placesAt_comap_lift.1 ?_)
  rw [← conf, configuration_comap (fun i : Bool => cond i (V'.var (.inr ())) (V'.old x)) (fun a => by simpa using var (.inl ()) (𝒪.ofConst F a)) (Bool.rec alg (var _)),
    conf, Disc.placesAt_comap_lift]
  convert (chart.places (x := fun i : Bool => cond i (V'.var (.inr ())) (V'.old x)) (a := (cond · a b)) (Bool.rec (z.old V' e) l)).rotate (ray b)⁻¹ with i
  cases i <;> simp [place, lb, ne_zero_of_mem_unit_sphere]

theorem eq_zero_of_spread (Λ : ℍ →L[ℝ] ℝ) {q} (h : Λ (spread (fun p => Λ (p.1 * q * star p.1)) q) = 0) : Λ q = 0 := by
  rw [spread, ← Λ.integral_comp_comm (integrable_haarOn (by fun_prop))] at h
  simp only [map_smul, smul_eq_mul] at h
  have c : Continuous fun p : S3 => Λ (p.1 * q * star p.1) := by fun_prop
  exact by_contra fun n => ((c.fun_mul c).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (.of_compactSpace _)
    (fun _ => mul_self_nonneg _) (by simpa)).ne' h

theorem ground_comap_int {γ : D} (m : γ ∈ inertia D) : (Pt.ground F).comap (S.int γ) = .ground F := by
  ext s a
  simpa [Pt.ground] using NHom.lenTo_depth (x := S.int γ) (t := 1) (by simp [discExp_eq_one_iff_pos_eq_zero.2 m]) one_pos s a

end Position

namespace PreDisc.Obeys
open Position
variable (o : Δ.Obeys Z) (r : Z.Rigid)
include o r

theorem quaternionic : (Pt.ground F).algebra = ⊤ ∧
    ∃ θ : ℍ ≃ₐ[ℝ] ℍ, ∀ γ ∈ inertia D, ∀ c, θ ((Pt.ground F).rot (S.int γ) c) = (Z.rot γ).1⁻¹ * θ c * Z.rot γ := by
  obtain ⟨R, _, d, ⟨V⟩⟩ := exists_vars (𝒪.ofConst F)
  obtain ⟨χ, k, θ, C, ne, main⟩ := exists_spread o r V
  let M : Submodule ℝ ℍ := (Pt.ground F).algebra.toSubmodule ⊓ ⨅ γ ∈ inertia D,
    (θ.toLinearMap ∘ₗ ((Pt.ground F).rot (S.int γ)).toLinearMap).eqLocus (.mulLeftRight ℝ ((Z.rot γ).1⁻¹, Z.rot γ) ∘ₗ θ.toLinearMap)
  have mem (c) : c ∈ M ↔ c ∈ (Pt.ground F).algebra ∧ ∀ γ ∈ inertia D, θ ((Pt.ground F).rot (S.int γ) c) = (Z.rot γ).1⁻¹ * θ c * Z.rot γ := by simp [M]
  suffices h : ∀ c, c ∈ M from ⟨top_unique fun c _ => (h c).1, θ, fun γ m c => ((mem c).1 (h c)).2 γ m⟩
  refine θ.symm.surjective.forall.2 fun q => mem_of_functionals (M := M.comap θ.symm.toLinearMap) fun Λ z => eq_zero_of_spread Λ ?_
  have cf : Continuous fun p : S3 => Λ (p.1 * q * star p.1) := by fun_prop
  generalize (fun p : S3 => Λ (p.1 * q * star p.1)) = f at cf
  obtain ⟨g, cg, reads⟩ := exists_reads (Δ := Δ) (Z := Z) (V := V) k (.id R) cf fun p p' τ τ' u u' a b (e : p = p') => by
    subst e
    have e : place τ' u' = place τ u := by simpa using a.eq_mul b r false true
    obtain rfl : τ' = τ := neg_injective (Real.exp_injective (by rw [← norm_place τ' u', e, norm_place]))
    rw [Subtype.ext (smul_right_injective ℍ (Real.exp_ne_zero _) e)]
  have val := main q cg cf reads
  suffices element Δ Z V (.ground F) χ g q ∈ M by simpa [val, ne] using z (θ (element Δ Z V (.ground F) χ g q)) (by simpa)
  refine (mem _).2 ⟨Variety.Ω_mem _, fun γ m => ?_⟩
  obtain ⟨φ, alg, var⟩ := V.exists_lift (V.alg.comp (S.int γ)) V.var (by simp)
  rw [element_map o r k cg V (S.int_const γ) alg var (ground_comap_int m), main (f := fun p => f (Z.rot γ * p)) q (by fun_prop) (by fun_prop), spread_mul cf, val]
  · simp
  refine fun p u τ n s => reads (p.comap φ) (Z.rot γ * u) τ n (Disc.placesAt_comap_lift.1 ?_)
  rw [← conf, configuration_comap (fun i : Bool => S.move (cond i 1 γ) (cond i (V.var (.inr ())) (V.old (.id F)))) (fun a => by simpa using var (.inl ()) (𝒪.ofConst F a))
    (by rintro (_ | _) <;> simp [alg, var]), conf, Disc.placesAt_comap_lift, PlacesAt]
  simp only [S.map_move]
  convert (s.move (cond · 1 γ)).rotate (Z.rot γ) with i
  cases i
  · simp [Shape.u, mem_inertia.1 m, ne_zero_of_mem_unit_sphere]
  · simp [Z.u_one r.bot, place]

theorem exists_commute (ψ : F' →ᵥ F) : ∃ θ : ℍ ≃ₐ[ℝ] ℍ, ∀ γ ∈ inertia D, (S.int γ).comp ψ.int = ψ.int → ∀ c ∈ (Pt.ground F').algebra, Commute (Z.rot γ).1 (θ c) := by
  obtain ⟨-, θ, h⟩ := o.quaternionic r
  refine ⟨((Pt.ground F).rot ψ.int).trans θ, fun γ m e c n => ?_⟩
  have := h γ m ((Pt.ground F).rot ψ.int c)
  rwa [← Pt.rot_comp (y := .ground F') (y' := .ground F) (ψ.pt_comp (.id _)) (ground_comap_int m) n, e, mul_assoc, eq_inv_mul_iff_mul_eq₀ (ne_zero_of_mem_unit_sphere _)] at this

theorem real (ψ : F' →ᵥ F) (fixed : ∀ γ ∈ inertia D, ∀ a, S γ (ψ a) = ψ a) : (Pt.ground F').algebra = ⊥ := by
  obtain ⟨θ, h⟩ := o.exists_commute r ψ
  refine bot_unique fun c n => ⟨(θ c).re, θ.injective ?_⟩
  have all (q : ℍ) : Commute q (θ c) := Commute.span_left (R := ℝ) (forall_mem_image.2 fun q m => by
    obtain ⟨γ, i, m⟩ := Z.mem_image.1 m
    exact (Z.mem_graph_of_bot r.bot).1 m ▸ h γ i (by ext; simp [fixed γ i]) c n) q (r.span.ge trivial)
  have a := Quaternion.ext_iff.1 (all GaussianFoundations.Lie.S3.I).eq
  have b := Quaternion.ext_iff.1 (all GaussianFoundations.Lie.S3.J).eq
  simp only [re_mul, imI_mul, imJ_mul, imK_mul] at a b
  simp at a b
  refine (θ.commutes _).trans ?_
  ext <;> simp <;> linarith [a.1, a.2, b.1, b.2]

theorem complex [VComplete F'] {S' : Scaling F' D'} (Δ' : Disc S') {ψ : F' →ᵥ F} {π : ScaledHom D D'} (q : S.IsQuot S' ψ.int π)
    (e : Z.image (π : D →* D').ker = Spin.circle) : Nonempty ((Pt.ground F').algebra ≃ₐ[ℝ] ℂ) := by
  have top : (Pt.ground F').algebra ≠ ⊤ := fun t => by
    obtain ⟨θ, h⟩ := o.exists_commute r ψ
    obtain ⟨γ, (k : π γ = 1), m⟩ := Z.mem_image.1 (e.ge (Spin.mem_circle (q := GaussianFoundations.Lie.S3.I) |>.2 ⟨rfl, rfl⟩))
    have := congr($((h γ (by simp [← π.pos_map, k]) (NHom.ext (by simp [q.comm, k])) (θ.symm GaussianFoundations.Lie.S3.J) (by simp [t])).eq).imK)
    simp only [(Z.mem_graph_of_bot r.bot).1 m, θ.apply_symm_apply, imK_mul] at this
    norm_num at this
  suffices bot : (Pt.ground F').algebra ≠ ⊥ from ((Threefold.subalgebra_cases _).resolve_left fun ⟨e⟩ =>
    bot (Subalgebra.eq_bot_of_finrank_one (by simpa using e.toLinearEquiv.finrank_eq))).resolve_right fun ⟨e⟩ =>
      top (Algebra.toSubmodule_eq_top.1 (Submodule.eq_top_of_finrank_eq e.toLinearEquiv.finrank_eq))
  intro bot
  have inj : Injective ψ.int := fun a b e => 𝒪.ext (ψ.toOpHom.injective (congrArg 𝒪.val e))
  obtain ⟨c, const⟩ : ∃ c : Const F →ᵣ 𝒪 F', ∀ a, ψ.int (c a) = 𝒪.ofConst F a := by
    choose c h using fun a => q.fixed (a := 𝒪.ofConst F a) (by simp)
    exact ⟨⟨⟨⟨⟨c, inj (by simp [h])⟩, fun _ _ => inj (by simp [h])⟩, inj (by simp [h]), fun _ _ => inj (by simp [h])⟩, fun _ _ => inj (by simp [h])⟩, h⟩
  obtain ⟨R, _, d, ⟨V⟩⟩ := exists_vars (𝒪.ofConst F)
  obtain ⟨R', _, d', ⟨V'⟩⟩ := exists_vars c
  obtain ⟨χ, k, θ, C, ne, main⟩ := exists_spread o r V
  obtain ⟨φ, alg, var⟩ := V'.exists_lift (V.alg.comp ψ.int) V.var (by simp [const])
  let x : Bool → Point (V'.alg.comp (𝒪.ofConst F')) := fun i => ⟨cond i ((V'.var (.inr ())).hom.comp ψ.int) V'.alg, fun a => by
    obtain ⟨b, h⟩ : ∃ b, ψ.int (𝒪.ofConst F' a) = 𝒪.ofConst F b := ⟨.mk _ (q.const a), rfl⟩
    cases i; · rfl
    simp only [cond, NHom.comp_apply]
    rw [h, Point.const, inj (h.trans (const _).symm), V'.alg_const]⟩
  have down {p a} (s : Second Δ Z V p a) : Δ'.PlacesAt (Z.push π q.surjective) x (p.comap φ) (cond · a 1) := Disc.placesAt_comap.2 <| by
    simpa using s.covers (x := fun i => ((x i).map φ).map p.hom) Δ' q.nearQuot (by rintro (_ | _) <;> simp [x, alg, var])
  have cf : Continuous fun p : S3 => part 1 (Spin.hopf p.1) := by fun_prop
  obtain ⟨g, cg, reads⟩ := exists_reads (Δ := Δ) (Z := Z) (V := V) k φ cf fun p p' τ τ' u u' a b h => by
    have a := down a
    have b := h ▸ down b
    obtain rfl : τ = τ' := neg_injective <| Real.exp_injective <|
      (norm_place τ u).symm.trans ((congrArg (· ^ 2) ((a.norm_eq true).trans (b.norm_eq true).symm)).trans (norm_place τ' u'))
    have := congrFun (a.density_eq b true false) 1
    simp only [(Supplement.rep_one _).density, inv_one, mul_one, Shape.push_H, e, newton_circle, inv_inj, enorm_eq_iff_norm_eq, cond] at this
    have := congr($this ^ 2)
    simp only [norm_sub_sq_real, Spin.norm_hopf, norm_place, add_left_inj, sub_right_inj] at this
    have i (w : ℍ) : inner ℝ w (Spin.hopf 1) = part 1 w := by simp only [Spin.hopf, one_mul, star_one, mul_one, inner_def, re_mul, re_star, imI_star, imJ_star, imK_star]; simp [part_apply]
    simpa [i, place, Spin.hopf_smul] using this
  have val := main GaussianFoundations.Lie.S3.I (by fun_prop) cf reads
  obtain ⟨t, h⟩ := bot.le (show element Δ Z V' (.ground F') χ g GaussianFoundations.Lie.S3.I ∈ _ from Variety.Ω_mem _)
  rw [← element_map (y := .ground F') (y' := .ground F) o r k cg V const alg var (ψ.pt_comp (.id _)), ← h] at val
  have := eq_zero_of_spread (part 1) (q := GaussianFoundations.Lie.S3.I) (mul_left_cancel₀ ne (((part 1).map_smul ..).symm.trans ((congrArg (part 1) val).symm.trans (by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.ofId_apply, AlgEquiv.commutes]; simp [part_apply]))))
  simp [part_apply] at this

end PreDisc.Obeys
end QuaternionForms
