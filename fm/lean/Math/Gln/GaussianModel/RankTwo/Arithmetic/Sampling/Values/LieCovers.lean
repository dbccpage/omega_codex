import Gln.GaussianModel.RankTwo.Arithmetic.Closure.Basic
import Gln.GaussianModel.RankTwo.BaseField.Basic

namespace RankTwoForms.Arithmetic.Closure
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology TopologicalSpace

variable {L : Lin} [World L] {Θ : Integers.Theta L} (C : Closure Θ)

section
variable {H : Type} [Group H] [TopologicalSpace H] [MetrizableSpace H] [IsTopologicalGroup H] [CompactSpace H]

theorem exists_flow (J : Subgroup (Leg × H)) [J.Normal] (closed : IsClosed (J : Set (Leg × H))) (zero : ∀ p ∈ J, p.1.log.1 = 0)
    (unit : ∀ (k : Fin datum.d → ℤ) c, ∃ h, (.exp (0, (k ·), c), h) ∈ J) : ∃ (Z : Flow) (q : Leg × H →* Z), IsQuotientMap q ∧ (∀ p, q p = 1 ↔ p ∈ J) ∧
      (∀ p, Z.pos (q p) = p.1.log.1) ∧ ∀ t, q (.exp (t, 0), 1) = Z.real t := by
  let r : Leg × H →* Leg × H := .mk' (fun p => (.exp (0, p.1.log.2), p.2)) fun _ _ => by simp [← Leg.exp_add]
  have fix {p : Leg × H} (e : p.1.log.1 = 0) : r p = p := Prod.ext (Leg.ext (Prod.ext e.symm rfl)) rfl
  have : IsClosed (J.comap r : Set (Leg × H)) := closed.preimage (show Continuous fun p : Leg × H => (Leg.exp (0, p.1.log.2), p.2) by fun_prop)
  let K := (Leg × H) ⧸ J.comap r
  have : CompactSpace K := ⟨(((isCompact_Icc (a := (0 : Fin datum.d → ℝ)) (b := 1)).prod isCompact_univ).image
      (f := fun p => (QuotientGroup.mk (Leg.exp (0, p.1, 0), p.2) : K)) (by fun_prop)).of_isClosed_subset isClosed_univ <| by
    rintro ⟨s, g⟩ -
    obtain ⟨h, m⟩ := unit (fun i => ⌊s.log.2.1 i⌋) s.cls
    refine ⟨(fun i => Int.fract (s.log.2.1 i), g * h⁻¹), ⟨⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩, trivial⟩, QuotientGroup.eq.2 ?_⟩
    change (Leg.exp (0, fun i => -Int.fract (s.log.2.1 i) + s.log.2.1 i, -0 + s.cls), (g * h⁻¹)⁻¹ * g) ∈ J
    simpa [neg_add_eq_sub] using m⟩
  let q : Leg × H →* Flow.prod K := .mk' (fun p => (Flow.prodEquiv K).symm (.ofAdd p.1.log.1, QuotientGroup.mk p)) fun _ _ => rfl
  have one p : q p = 1 ↔ p.1.log.1 = 0 ∧ r p ∈ J := Prod.ext_iff.trans (and_congr .rfl (QuotientGroup.eq_one_iff (N := J.comap r) p))
  have same {p p'} (e : r p = r p') : (QuotientGroup.mk p : K) = QuotientGroup.mk p' := QuotientGroup.eq.2 (by simp [e])
  refine ⟨_, q, .of_comp (f := fun p : ℝ × Leg × H => (Leg.exp (p.1, p.2.1.log.2), p.2.2)) (by fun_prop)
    ((Flow.prodEquiv K).symm.continuous.comp (.prodMk (continuous_ofAdd.comp (by fun_prop)) (by fun_prop))) ?_,
    fun p => (one p).trans ⟨fun h => fix h.1 ▸ h.2, fun h => ⟨zero p h, (fix (zero p h)).symm ▸ h⟩⟩, fun _ => rfl, fun t => Prod.ext rfl (same (p' := 1) rfl)⟩
  refine (congrArg IsQuotientMap (funext fun p => ?_)).mp ((Flow.prodEquiv K).symm.toHomeomorph.isQuotientMap.comp
    (IsOpenQuotientMap.id.prodMap (QuotientGroup.isOpenQuotientMap_mk (N := J.comap r))).isQuotientMap)
  exact Prod.ext (by rfl) (same (p := p.2) (p' := (.exp (p.1, p.2.1.log.2), p.2.2)) rfl)

structure Contains {Z : Flow} (N : Cover Θ Z) (π : C.G →ₜ* Z) : Prop where
  le : N.field ≤ C.field
  act {ι : Type} [Finite ι] (t : LogLeg) (g) {X : L.Sub ι} : N.field X → t.2.2 = 0 → N.act (N.leg t * π g) X = C.act t (C.gal g X)
  lift (c) : ∃ τ, N.posn τ = (0, 0, rayClass c) ∧
    ∀ {ι : Type} [Finite ι] (t : LogLeg) (g) {X : L.Sub ι}, N.field X → t.2.2 = c → N.act (N.leg t * π g * τ) X = C.act t (C.gal g X)
  range : Set.range π = {z | N.posn z = 0}
  real (t) : N.leg (t, 0) = Z.real t
  main (x) : N.leg x = N.leg (x.1, x.2.1, 0)

theorem theta_gal (g t) : C.gal' g (Θ.A t) = Θ.A (t + (0, 0, C.cls g)) := (C.gal_base g (Θ.mem t)).trans (Θ.cover.act_theta ..)

theorem cls_inc (g) : C.cls (C.inc g) = 0 := by
  simpa using! congr($(Θ.injective ((C.theta_gal (C.inc g) 0).symm.trans (C.gal_inc g ▸ C.gal.fixes g (Θ.mem 0)))).2.2)

theorem inc_injective : Function.Injective C.inc :=
  (injective_iff_map_eq_one _).2 fun g e => C.gal.faithful g fun _ _ _ m => by rw [← C.gal_inc, e, C.gal'.one_apply m]

theorem image_mem_nhds {V} (n : V ∈ 𝓝 1) : C.inc '' V ∈ 𝓝 1 := by
  rw [← _root_.map_one C.inc]
  exact ((map_continuous C.inc).isClosedEmbedding C.inc_injective).image_mem_nhdsWithin n |> nhds_of_nhdsWithin_of_nhds
    (mem_of_superset (((isOpen_discrete {0}).preimage C.cls.continuous).mem_nhds (C.cls_inc 1)) fun _ => C.mem_range)

theorem exists_quotient [HasCopies L] (π : C.G' →* H) (c : Continuous π) (s : Function.Surjective π) (small : ∀ g, π g = 1 → g ∈ Set.range C.inc) :
    ∃ (Z : Flow) (N : Cover Θ Z) (i : H →ₜ* Z), Function.Injective i ∧ C.Contains N (i.comp (.comp ⟨π, c⟩ C.inc)) ∧
      ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, C.field X → (∀ g, π (C.inc g) = 1 → C.gal g X = X) → N.field X := by
  obtain ⟨F, E, mem, gal⟩ := (Integers.facts C.gal' C.constants_le_ground).quotient π c s
  have le : F ≤ C.field := fun _ _ _ m => (mem.1 m).1
  have has {ι : Type} [Finite ι] {X : L.Sub ι} (m : C.field X) (h : ∀ g, π (C.inc g) = 1 → C.gal g X = X) : F X :=
    mem.2 ⟨m, fun g e => by obtain ⟨g, rfl⟩ := small g e; rw [C.gal_inc, h g e]⟩
  have low : Θ.field ≤ F := fun _ _ _ m => has (C.le m) fun _ _ => C.gal.fixes _ m
  let l (s : Leg) : LogLeg := (s.log.1, s.log.2.1, 0)
  have stable {ι : Type} [Finite ι] z {X : L.Sub ι} (m : F X) : F (C.act (l z) X) :=
    mem.2 ⟨C.act_mem _ (le m), fun g e => by rw [← C.act_gal' _ _ (le m) rfl, (mem.1 m).2 g e]⟩
  have comm {ι : Type} [Finite ι] z h {X : L.Sub ι} (m : F X) : E h (C.act (l z) X) = C.act (l z) (E h X) := by
    obtain ⟨g, rfl⟩ := s h
    rw [gal _ (stable z m), gal _ m, C.act_gal' _ _ (le m) rfl]
  let ρ (p : Leg × H) := (C.act (l p.1)).comp (E p.2) fun _ _ _ m => le (E.mem _ m)
  have into {ι : Type} [Finite ι] p {X : L.Sub ι} (m : F X) : F (ρ p X) := stable _ (E.mem _ m)
  obtain ⟨P, cP, at', theta⟩ : ∃ P : Leg × H → Posn, Continuous P ∧ (∀ z g, P (z, π g) = (0, 0, C.cls g) + posn (l z)) ∧ ∀ p t, ρ p (Θ.A t) = Θ.A (t + P p) := by
    choose σ sec using id s
    have e g : C.cls (σ (π g)) = C.cls g := by
      simpa [sec, gal _ (low (Θ.mem 0)), C.theta_gal, Θ.injective.eq_iff] using (gal (σ (π g)) (low (Θ.mem 0))).symm
    have : Continuous fun h => C.cls (σ h) := (IsQuotientMap.of_surjective_continuous s c).continuous_iff.2 (C.cls.continuous.congr fun g => (e g).symm)
    refine ⟨fun p => (0, 0, C.cls (σ p.2)) + posn (l p.1), .add (.prodMk continuous_const (.prodMk continuous_const this.snd')) (by fun_prop), by simp only [e, implies_true], ?_⟩
    refine Prod.forall.2 fun z => s.forall.2 fun g t => ?_
    simp only [ρ, PartialFieldEmb.comp_apply, gal g (low (Θ.mem t)), C.theta_gal, C.act_base _ (Θ.mem _), e, ← add_assoc]
    exact Θ.cover.act_theta ..
  have inr {ι : Type} [Finite ι] g {X : L.Sub ι} (m : F X) : ρ (1, g) X = E g X := C.act_zero (le (E.mem g m))
  have one {ι : Type} [Finite ι] {X : L.Sub ι} (m : F X) : ρ 1 X = X := (inr 1 m).trans (E.one_apply m)
  have old {ι : Type} [Finite ι] g {X : L.Sub ι} (m : F X) : ρ (1, π (C.inc g)) X = C.gal g X := by rw [inr _ m, gal _ m, C.gal_inc]
  have const {ι : Type} [Finite ι] p {X : L.Sub ι} (n : Neutral X) : ρ p X = X := (congrArg _ (E.fixes _ (C.constants_le_ground n))).trans (C.act_const _ n)
  have mul {ι : Type} [Finite ι] p p' {X : L.Sub ι} (m : F X) : ρ (p * p') X = ρ p' (ρ p X) := by
    simp only [ρ, PartialFieldEmb.comp_apply, Prod.snd_mul, E.mul_apply _ _ m, comm _ _ (E.mem _ m), C.act_act (l _) _ (le (E.mem _ (E.mem _ m))) (.inl rfl)]; rfl
  have cont {ι : Type} [Finite ι] {X : L.Sub ι} (m : F X) : Continuous (ρ · X) := by
    refine continuous_iff_continuousAt.2 fun z => (((C.continuous_act (le (E.mem z.2 m))).comp (f := fun p : Leg × H => l p.1) (by fun_prop)).tendsto z).congr_dist ?_
    simpa [ρ, le (E.mem _ m)] using (tendsto_const_nhds (x := E z.2 X)).dist (((E.continuous m).comp continuous_snd).tendsto z)
  have galois {p : Leg × H} (e : P p = 0) : ∃ g, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, F X → ρ (p * (1, π (C.inc g))⁻¹) X = X := by
    obtain ⟨k, eq⟩ := s p.2
    let f := (C.act (l p.1)).comp (C.gal' k) fun _ _ _ => C.gal'.mem _
    replace eq {ι : Type} [Finite ι] {X : L.Sub ι} (m : F X) : f X = ρ p X := by simp [f, ρ, ← eq, gal _ m]
    obtain ⟨g, h⟩ := C.gal.conjugate (C.gal 1) f fun _ _ _ => fieldOf_ext _ _ C.le C.le
      (fun n => by simp [eq (low (Θ.constants_le n)), const _ n, C.gal.one_apply (C.constants_le n)])
      fun t => by simp [eq (low (Θ.mem t)), theta, e, C.gal.one_apply (C.le (Θ.mem t))]
    exact ⟨g, fun m => by rw [mul _ _ m, ← eq m, h (le m), C.gal.one_apply (C.gal.mem g (le m)), ← old g m, ← mul _ _ m, mul_inv_cancel, one m]⟩
  have fst : ∀ p, (P p).1 = p.1.log.1 := Prod.forall.2 fun z => s.forall.2 fun g => by simp [at', l]
  let J : Subgroup (Leg × H) :=
    { carrier := {p | ∀ (ι : Type) [Finite ι] (X : L.Sub ι), F X → ρ p X = X}
      one_mem' _ _ _ := one
      mul_mem' a b ι _ X m := by rw [mul _ _ m, a ι X m, b ι X m]
      inv_mem' {p} a ι _ X m := by rw [← a ι _ (into p⁻¹ m), ← mul _ _ m, inv_mul_cancel, one m] }
  have : J.Normal := ⟨fun p a g ι _ X m => by rw [mul _ _ m, mul _ _ m, a ι _ (into g m), ← mul _ _ m, mul_inv_cancel, one m]⟩
  obtain ⟨Z, q, quot, ker, pos, real⟩ := exists_flow J
    (isClosed_of_closure_subset fun p h ι _ X m => closure_minimal (fun _ (a : _ ∈ J) => a ι X m) (isClosed_eq (cont m) continuous_const) h)
    (fun p a => by simpa [fst] using congrArg Prod.fst (Θ.injective ((theta p 0).symm.trans (a _ _ (low (Θ.mem 0)))))) fun k c => by
      obtain ⟨g, h⟩ := galois (p := (.exp (0, (k ·), c), π (C.inc 1))) (by rw [at', C.cls_inc]; ext <;> simp [l])
      exact ⟨(π (C.inc g))⁻¹, fun _ _ _ m => by simpa using h m⟩
  have onto := quot.surjective
  choose σ sec using id onto
  have eq {ι : Type} [Finite ι] p {X : L.Sub ι} (m : F X) : ρ (σ (q p)) X = ρ p X := by
    rw [← mul_inv_cancel_left p (σ (q p)), mul _ _ m]; exact (ker _).1 (by simp [sec]) ι _ (into p m)
  have same p : P (σ (q p)) = P p := Θ.injective (by simpa only [theta, zero_add] using eq p (low (Θ.mem 0)))
  have cls g : P (σ (q (1, π g))) = (0, 0, C.cls g) := by rw [same, at']; exact add_eq_left.2 (map_zero posn)
  have zero g : P (σ (q (1, π (C.inc g)))) = 0 := by rw [cls, C.cls_inc]; rfl
  refine ⟨Z, ⟨⟨F, ⟨fun u => ρ (σ u), Θ.constants_le.trans low, fun _ _ => into _, fun m => by rw [← q.map_one, eq _ m, one m],
      onto.forall₂.2 fun p p' X m => by rw [← q.map_mul, eq _ m, eq _ m, eq _ (into p m), mul _ _ m],
      fun m => quot.continuous_iff.2 ((cont m).congr fun p => (eq p m).symm), fun _ _ => const _⟩,
      low, fun u => P (σ u), fun u => by rw [fst, ← pos, sec], quot.continuous_iff.2 (cP.congr fun p => (same p).symm), fun _ => theta _⟩,
      fun g _ k => sec g ▸ (ker _).2 k, fun m k => C.gal.fixed_iff.2 ⟨le m, fun g => ((eq _ m).trans (old g m)).symm.trans (k _ (zero g))⟩,
      fun t => q (.exp t, 1), fun _ _ => by simp [← q.map_mul, Leg.exp_add],
      fun _ => onto.forall.2 fun p => by rw [← q.map_mul, ← q.map_mul]; exact congrArg q (Prod.ext (mul_comm ..) (by simp)),
      fun t => by have := at' (.exp t) (C.inc 1); rw [C.cls_inc] at this; simpa [same, l] using this, quot.continuous.comp (by fun_prop), fun z => ?_⟩,
    ⟨q.comp (.inr ..), quot.continuous.comp (.prodMk_right 1)⟩,
    (injective_iff_map_eq_one _).2 fun g e => E.faithful g fun ι _ X m => (inr g m).symm.trans ((ker _).1 e ι X m),
    ⟨le, fun t g X m z => ?_, fun c => ?_, (Set.range_subset_iff.2 zero).antisymm fun u e => (galois e).imp fun g h => ?_, real, fun t => ?_⟩, has⟩
  · obtain ⟨g, e, -⟩ := C.exists_lift z.lift.2.2
    exact ⟨q (.exp z.lift, π g), .trans (by generalize z.lift = t at e; simp [same, at', e, l]) (position_lift z)⟩
  · change ρ (σ (q _ * q (1, π (C.inc g)))) X = _
    rw [← q.map_mul, eq _ m]; simp [ρ, l, gal _ m, C.gal_inc, ← z]
  · obtain ⟨k, e, h⟩ := C.exists_lift c
    refine ⟨q (1, π k), e ▸ cls k, ?_⟩
    rintro _ _ ⟨t, u, _⟩ g X m rfl
    change ρ (σ (q _ * q (1, π (C.inc g)) * _)) X = _
    rw [← q.map_mul, ← q.map_mul, eq _ m, h _ _ (C.gal.mem g (le m))]
    simp [ρ, l, E.mul_apply _ _ m, gal _ (E.mem _ m)]; rw [gal _ m, C.gal_inc]
  · have := (ker _).2 fun _ _ _ => h
    rw [q.map_mul, q.map_inv, sec, mul_inv_eq_one] at this
    exact this.symm
  · rw [← mul_inv_eq_one]
    simp only [← q.map_inv, ← q.map_mul]
    exact (ker _).2 fun _ _ _ m => .trans (by simp [ρ, l]) (one m)
end

namespace Contains
variable {C} {Z : Flow} {N : Cover Θ Z} {π : C.G →ₜ* Z} (h : C.Contains N π)
include h

theorem gal {ι : Type} [Finite ι] (g) {X : L.Sub ι} (m : N.field X) : C.gal g X = N.act (π g) X := by
  simpa [C.act_zero (C.gal.mem g (h.le m)), show N.leg 0 = _ from h.real 0] using (h.act 0 g m rfl).symm

theorem position_pi_eq_zero (g) : N.posn (π g) = 0 := h.range.le ⟨g, rfl⟩

end Contains

theorem exists_lie [HasCopies L] {V : Set C.G} (n : V ∈ 𝓝 1) : ∃ (Z : Flow) (N : Cover Θ Z) (π : C.G →ₜ* Z), Z.Lie ∧
    (∀ g, π g = 1 → g ∈ V) ∧ C.Contains N π ∧
      ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {ε}, C.field X → (∀ g ∈ V, dist X (C.gal g X) ≤ ε) → ∃ Y, N.field Y ∧ dist X Y ≤ 2 * ε := by
  obtain ⟨H, _, _, _, _, _, π, ⟨U, u, lie⟩, c, s, small⟩ := Theory.exists_lie C.G' (C.image_mem_nhds n)
  have := s.compactSpace c
  obtain ⟨Z, N, i, inj, sub, mem⟩ := C.exists_quotient π c s fun g e => Set.image_subset_range _ _ (small g e)
  refine ⟨Z, N, _, ?_, fun g e => C.inc_injective.mem_set_image.1 (small (C.inc g) ((map_eq_one_iff i inj).1 (by exact e))), sub, fun m l => ?_⟩
  · have range := sub.range
    rw [((map_continuous i).isClosedEmbedding inj).nhds_eq_comap, _root_.map_one] at u
    obtain ⟨⟨U', u, sub⟩, W, w, torus⟩ := u, posFlow.lie
    refine ⟨_, inter_mem u ((posFlow.continuous_of.comp N.continuous_toLogPosition).tendsto' 1 1 N.positionHom.map_one w), fun S h => S.eq_bot_iff_forall.2 fun z m => ?_⟩
    obtain ⟨g, rfl⟩ := range.ge ((torus (S.map N.positionHom) (Set.image_subset_iff.2 fun _ m => (h m).2)).le ⟨z, m, rfl⟩)
    exact (congrArg i (Subgroup.mem_bot.1 ((lie (S.comap i.toMonoidHom) fun _ m => sub (h m).1).le m))).trans (_root_.map_one i)
  let K := (π.comp C.inc.toMonoidHom).ker
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage (c.comp (map_continuous C.inc))).isCompact
  obtain ⟨Y, y, l⟩ := (Integers.facts (subExt C.gal K) (Θ.constants_le.trans (le_fixedBy _ _))).near_fixed m fun g =>
    l g (C.inc_injective.mem_set_image.1 (small (C.inc g) g.2))
  rw [fixedBy_apply] at y
  exact ⟨Y, mem y.1 fun g e => y.2 g e, l⟩

end RankTwoForms.Arithmetic.Closure
