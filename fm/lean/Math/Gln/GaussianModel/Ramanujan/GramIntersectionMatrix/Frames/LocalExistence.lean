import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Atlas
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Frames.Basic
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints
import Gln.GaussianModel.Ramanujan.Variety.Points.Ample

noncomputable section
namespace RamanujanBound.Variety
open Gram Tube Frame DualNumber Function
variable {k Φ L S : Type} [Field k] [CommRing L] [Algebra k L] [CommRing S] [Algebra k S] {X : Variety k}

theorem Point.exists_cones [X.Projective] (x y : X.Point) (g : X.G) :
    ∃ s t : X.Form, s.val ∉ x.ideal ∧ t.val ∉ y.ideal ∧ g + s.deg = t.deg := by
  obtain ⟨h, p⟩ := Projective.exists_polarises (X := X)
  obtain ⟨n, ⟨s, hs, ns⟩, t, ht, nt⟩ := ((p.ample x 0).and (p.ample y g)).exists
  exact ⟨⟨_, s, hs⟩, ⟨_, t, ht⟩, ns, nt, by simp⟩

def Point.values (x : X.Point) (v : X.A →ₐ[k] L) : Subalgebra k L where
  carrier := {z | ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ a ∈ X.deg s.deg, z * v s.val = v a}
  algebraMap_mem' c := ⟨1, x.ideal.one_notMem, _, SetLike.algebraMap_mem_graded _ c, by simp⟩
  mul_mem' := fun ⟨s, n, a, ha, e⟩ ⟨t, n', b, hb, f⟩ => ⟨s * t, x.isPrime.mul_notMem n n', _, X.mul_mem ha hb, by simp [← e, ← f]; ring⟩
  add_mem' := fun ⟨s, n, a, ha, e⟩ ⟨t, n', b, hb, f⟩ =>
    ⟨s * t, x.isPrime.mul_notMem n n', _, add_mem (X.mul_mem ha t.mem) (X.mul_mem s.mem hb), by simp [← e, ← f]; ring⟩

theorem Point.isUnit_values {F : Type} [Field F] [Algebra k F] {x : X.Point} {u : X.A →ₐ[k] F} {v : X.A →ₐ[k] k}
    (mem : ∀ s : X.Form, s.val ∈ x.ideal ↔ v s.val = 0) (ne : ∀ a, v a ≠ 0 → u a ≠ 0) {z : x.values (u.prod v)} (one : z.1.2 = 1) : IsUnit z := by
  obtain ⟨⟨z, c⟩, s, ns, a, ha, e⟩ := z
  obtain rfl : c = 1 := one
  obtain ⟨e₁, e₂⟩ : z * u s.val = u a ∧ v s.val = v a := by simpa using e
  have na := e₂ ▸ mt (mem s).2 ns
  have nz := left_ne_zero_of_mul (e₁ ▸ ne _ na)
  exact .of_mul_eq_one ⟨(z⁻¹, 1), ⟨_, a, ha⟩, mt (mem _).1 na, _, s.mem, by simp [← e₁, e₂, nz]⟩ (Subtype.ext (by simp [nz]))

def Form.values (s : X.Form) (v : X.A →ₐ[k] L) : Subalgebra k L where
  carrier := {z | ∃ n : ℕ, ∃ a ∈ X.deg (n • s.deg), z * v s.val ^ n = v a}
  algebraMap_mem' c := ⟨0, algebraMap k _ c, by simpa using SetLike.algebraMap_mem_graded _ c, by simp⟩
  mul_mem' := fun ⟨i, a, ha, e⟩ ⟨j, b, hb, f⟩ => ⟨i + j, _, X.mul_mem ha hb (add_smul ..).symm, by simp [← e, ← f]; ring⟩
  add_mem' := fun ⟨i, a, ha, e⟩ ⟨j, b, hb, f⟩ => ⟨i + j, _, add_mem (X.mul_mem ha (X.pow_mem s.mem j) (add_smul ..).symm)
    (X.mul_mem (X.pow_mem s.mem i) hb (add_smul ..).symm), by simp [← e, ← f]; ring⟩

namespace Placing
section
variable {R : Subalgebra k (Φ → k)} (U : X.Placing R) {w w' : Φ} {g : X.G} {a b : X.A}

def hom : X.A →ₐ[k] R := (AlgHom.pi U.val).codRestrict R U.regular
@[simp] theorem hom_apply (a w) : (U.hom a).1 w = U.val w a := rfl

theorem mem_pt' (h : a ∈ X.deg g) : a ∈ (U.pt w).ideal ↔ U.val w a = 0 := U.mem_pt w ⟨g, a, h⟩
theorem val_eq_zero (h : a ∈ (U.pt w).ideal) : U.val w a = 0 := le_of_forms (J := RingHom.ker (U.val w)) (fun s => (U.mem_pt w s).1) h

theorem val_cross (e : U.pt w = U.pt w') (ha : a ∈ X.deg g) (hb : b ∈ X.deg g) : U.val w' a * U.val w b = U.val w' b * U.val w a := by
  rw [U.val_scale ⟨g, a, ha⟩ e, U.val_scale ⟨g, b, hb⟩ e]; ring

variable [X.Projective]
theorem isMax_pt (w) : IsMax (U.pt w) := by
  let v : X.Coords k := ⟨U.val w, fun h => (U.pt w).relevant (le_of_forms fun s m => (U.mem_pt w s).2 (h m))⟩
  exact v.isMax_pt.mono (Point.le_def.2 (le_of_forms fun s m => (U.mem_pt w s).2 ((v.mem_pt s.mem).1 m)))

theorem pt_eq_of_forms (h : ∀ s : X.Form, s.val ∉ (U.pt w).ideal → ∀ a ∈ X.deg s.deg, U.val w a = 0 → U.val w' a = 0) : U.pt w = U.pt w' :=
  (U.isMax_pt w).eq_of_le <| Point.le_def.2 <| le_of_forms fun f m => by
    obtain ⟨s, t, ns, nt, e⟩ := (U.pt w').exists_cones (U.pt w) f.deg
    rw [U.mem_pt] at m ns ⊢
    simpa [ns, m] using h t nt _ (X.mul_mem f.mem s.mem e)
end

variable {m r r' : ℕ} {I : Finset (Fin (m + 1))} (U : X.Placing (funs k r r' I))

structure Embeds : Prop where
  pt_eq {w w'} : U.pt w = U.pt w' ↔ w.Same w'
  tangent {w} {θ : funs k r r' I →ₐ[k] k[ε]} : (∀ φ, (θ φ).fst = φ.1 w) →
    (∀ s : X.Form, U.val w s.val = 0 → θ (U.hom s.val) = 0) → (Gram.const _ w).Same (frameOf θ)

namespace Embeds
variable {U} [IsAlgClosed k] (h : U.Embeds) {w : Frame k r r' I}
include h

theorem cross [IsReduced S] {φ ψ : funs k r r' I →ₐ[k] S} (s : (frameOf φ).Same (frameOf ψ)) {g a b} (ha : a ∈ X.deg g) (hb : b ∈ X.deg g) :
    ψ (U.hom a) * φ (U.hom b) = ψ (U.hom b) * φ (U.hom a) := by
  refine sub_eq_zero.1 <| eq_zero_of_points k ((Set.finite_range (entry (frameOf φ))).union (Set.finite_range (entry (frameOf ψ)))) fun C l _ v => ?_
  let φ' := φ.codRestrict C (mem_of_entry fun c => l (.inl ⟨c, rfl⟩))
  let ψ' := ψ.codRestrict C (mem_of_entry fun c => l (.inr ⟨c, rfl⟩))
  have := U.val_cross (w := frameOf (v.comp φ')) (w' := frameOf (v.comp ψ'))
    (h.pt_eq.2 (same_map (same_of_map (f := C.val.toRingHom) (w := frameOf φ') (w' := frameOf ψ') Subtype.val_injective s) v.toRingHom)) ha hb
  simp only [← U.hom_apply, ← value_apply, value_frameOf] at this
  change v (ψ' (U.hom a) * φ' (U.hom b) - ψ' (U.hom b) * φ' (U.hom a)) = 0
  simpa [sub_eq_zero]

variable [X.Projective]
omit [IsAlgClosed k] in
theorem frameOf_eq {θ : funs k r r' I →ₐ[k] k[ε]} (n : Normal (Gram.const _ w) (frameOf θ))
    (z : ∀ s : X.Form, s.val ∉ (U.pt w).ideal → ∀ a ∈ X.deg s.deg, U.val w a = 0 → θ (U.hom a) = 0) : Gram.const _ w = frameOf θ := by
  let v := (TrivSqZeroExt.fstHom k k k).comp θ
  have e : w = frameOf v := (Normal.refl w).unique (n.map (TrivSqZeroExt.fstHom k k k)) <| h.pt_eq.1 <| U.pt_eq_of_forms fun s ns a ha e => by
    rw [← U.hom_apply, ← value_apply, value_frameOf]; simp [v, z s ns a ha e]
  have fst φ : (θ φ).fst = φ.1 w := by rw [e, ← value_apply, value_frameOf]; rfl
  refine (Normal.refl _).unique n (h.tangent fst fun f m => ?_)
  obtain ⟨s, t, ns, nt, e⟩ := (U.pt w).exists_cones (U.pt w) f.deg
  have := z t nt _ (X.mul_mem f.mem s.mem e) (by simp [m])
  rwa [map_mul, map_mul, (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by simpa [fst, U.mem_pt] using ns)).mul_left_eq_zero] at this

variable (hr : IsPower k r) (hr' : IsPower k r') {F : Type} [Field F] [Algebra k F] {ι ψ : funs k r r' I →ₐ[k] F}
include hr hr'

theorem mem_valuation (n : Normal (Gram.const _ w) (frameOf ψ)) {V : ValuationSubring F} (base : ∀ c, algebraMap k F c ∈ V)
    (z : ∀ φ : funs k r r' I →ₐ[k] F, (frameOf ψ).Same (frameOf φ) → (∀ a, φ a ∈ V) →
      ∀ s : X.Form, s.val ∉ (U.pt w).ideal → ∀ a ∈ X.deg s.deg, U.val w a = 0 → V.valuation (φ (U.hom a)) < 1) (c) :
    entry (frameOf ψ) c ∈ V := by
  let : Algebra k V := ((algebraMap k F).codRestrict V base).toAlgebra
  let inc : V →ₐ[k] F := ⟨V.subtype, fun _ => rfl⟩
  choose G t using fun b => iwasawa (block I) V (mat (frameOf ψ) b)
  obtain ⟨u, same, e⟩ := exists_change hr hr' (frameOf ψ) _ fun b => triangular_iff.2 ((triangular_iff.1 (t b)).imp .inv .inv)
  obtain ⟨u, rfl⟩ := exists_lift inc.toRingHom Subtype.val_injective u fun ⟨s, b, i, j⟩ => by
    simp only [entry, e, mul_inv_rev, mul_inv_cancel_left]
    cases s
    exacts [⟨(G b).1 i j, rfl⟩, ⟨(G b)⁻¹.1 i j, rfl⟩]
  obtain ⟨φ, rfl⟩ := frameOf_surjective (k := k) u
  obtain ⟨u, s, n'⟩ := exists_normal hr hr' (u := Gram.const V w) (w := frameOf φ) fun b => by
    rw [← map_minors]
    by_contra bad
    have p := (IsLocalRing.maximalIdeal V).comap_isPrime φ
    refine p.one_notMem (p.radical.le (mem_radical_of_points k fun v l => ?_))
    refine (minors_ne (u := w) (w := frameOf v) (h.pt_eq.1 (U.pt_eq_of_forms fun s ns a ha e => ?_)) b (by rw [value_frameOf]; exact l _ bad)).elim
    rw [← U.hom_apply, ← value_apply, value_frameOf]
    exact l _ ((V.valuation_lt_one_iff _).2 (z (inc.comp φ) same (fun a => (φ a).2) s ns a ha e))
  rw [n.unique (n'.map inc) (same_trans same (same_map s _)), entry_map]
  exact (entry u c).2

theorem mem_range {O : Type} [CommRing O] [Algebra k O] (f : O →ₐ[k] F) (v : O →ₐ[k] k) (units : ∀ z, v z = 1 → IsUnit z)
    (ratio : ∀ s : X.Form, s.val ∉ (U.pt w).ideal → ∀ a ∈ X.deg s.deg, U.val w a = 0 →
      ∃ z, v z = 0 ∧ ∀ φ : _ →ₐ[k] F, (frameOf ψ).Same (frameOf φ) → φ (U.hom a) = φ (U.hom s.val) * f z)
    (n : Normal (Gram.const _ w) (frameOf ψ)) (c) : ∃ z, f z = entry (frameOf ψ) c := by
  let : Algebra O F := f.toRingHom.toAlgebra
  have : IsScalarTower k O F := .of_algHom f
  refine mem_range_of_valuations (k := k) (M := RingHom.ker v) (fun x (hx : v x = 0) => Ideal.mem_jacobson_bot.2 fun y => units _ (by simp [hx]))
    (fun a => ⟨v a, by simp⟩) (entry (frameOf ψ)) (entry w) (fun V l small => ?_) (fun B m θ zero c => ?_) c
  · refine h.mem_valuation hr hr' n (fun c => f.commutes c ▸ l (algebraMap k O c)) fun φ t mem s ns a ha e => ?_
    obtain ⟨z, m, e⟩ := ratio s ns a ha e
    rw [e φ t, map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (mem _))).trans_lt (small z m)
  obtain ⟨φ, rfl⟩ : ∃ φ : _ →ₐ[k] B, (B.val.restrictScalars k).comp φ = ψ := ⟨ψ.codRestrict (B.restrictScalars k) (mem_of_entry m), rfl⟩
  rw [frameOf_comp] at n
  have := h.frameOf_eq (w := w) (θ := θ.comp φ) (frameOf_comp φ θ ▸ (n.of_map Subtype.val_injective).map θ) fun s ns a ha e => by
    obtain ⟨z, m, e⟩ := ratio s ns a ha e
    simp [show φ (U.hom a) = φ (U.hom s.val) * algebraMap O B z from Subtype.ext (e _ (same_refl _)), zero z m]
  have := congrArg (entry · c) this
  simp only [entry_map] at this ⊢
  exact this.symm

theorem mem_values (inj : Injective ι) (same : (frameOf ι).Same (frameOf ψ)) (n : Normal (Gram.const _ w) (frameOf ψ)) (c) :
    entry (frameOf ψ) c ∈ (U.pt w).values (ι.comp U.hom) := by
  let O := (U.pt w).values ((ι.comp U.hom).prod (U.val w))
  have ne a (n : U.val w a ≠ 0) : ι (U.hom a) ≠ 0 := (map_ne_zero_iff ι inj).2 fun z => n congr(value w $z)
  obtain ⟨⟨z, s, ns, a, ha, e⟩, eq⟩ := h.mem_range hr hr' ((AlgHom.fst ..).comp O.val) ((AlgHom.snd ..).comp O.val)
    (fun _ => Point.isUnit_values (U.mem_pt w) ne) (fun s ns a ha e => by
      have := ne _ (mt (U.mem_pt w s).2 ns)
      refine ⟨⟨(ι (U.hom a) / ι (U.hom s.val), 0), s, ns, a, ha, by simp [this, e]⟩, rfl, fun φ t => ?_⟩
      simp [← mul_div_assoc, ← h.cross (same_trans same t) ha s.mem, this]) n c
  exact eq ▸ ⟨s, ns, a, ha, congrArg Prod.fst e⟩

omit hr hr' [X.Projective] [IsAlgClosed k] in
theorem exists_section (inj : Injective ι) (same : (frameOf ι).Same (frameOf ψ)) (n : Normal (Gram.const _ w) (frameOf ψ)) {s : X.Form}
    (ns : U.val w s.val ≠ 0) (mem : ∀ φ, ψ φ ∈ s.values (ι.comp U.hom)) (L : Type) [CommRing L] [Algebra k L] [Algebra (funs k r r' I) L]
    [IsScalarTower k (funs k r r' I) L] [IsLocalization.Away (U.hom s.val) L] : ∃ σ, U.IsSection s σ ∧ σ w = w := by
  have unit : IsUnit (ι (U.hom s.val)) := ((map_ne_zero_iff ι inj).2 fun z => ns (congrArg (value w) (z : U.hom s.val = 0))).isUnit
  let j := IsScalarTower.toAlgHom k (funs k r r' I) L
  have lift {T : Type} [CommRing T] [Algebra k T] (φ : _ →ₐ[k] T) (u : IsUnit (φ (U.hom s.val))) : ∃ f : L →ₐ[k] T, f.comp j = φ :=
    ⟨IsLocalization.Away.liftAlgHom _ u, AlgHom.ext fun a => by simp [j]⟩
  obtain ⟨f, rfl⟩ := lift ι unit
  have inj' : Injective f := (IsLocalization.injective_iff_map_algebraMap_eq (.powers (U.hom s.val)) f.toRingHom).2 fun a b =>
    ⟨congrArg _, fun e => congrArg _ (inj e)⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ' : _ →ₐ[k] L, f.comp ψ' = ψ := by
    refine ⟨(AlgEquiv.ofInjective f inj').symm.toAlgHom.comp (ψ.codRestrict _ fun φ => ?_),
      AlgHom.ext fun φ => congrArg Subtype.val ((AlgEquiv.ofInjective f inj').apply_symm_apply _)⟩
    obtain ⟨i, a, -, e⟩ := mem φ
    obtain ⟨z, hz⟩ : j (U.hom s.val) ^ i ∣ j (U.hom a) := (IsLocalization.Away.algebraMap_pow_isUnit ..).dvd
    exact ⟨z, (unit.pow i).mul_right_cancel (.trans (by simp [hz, mul_comm]) e.symm)⟩
  rw [frameOf_comp] at n
  rw [frameOf_comp, frameOf_comp] at same
  have (u : Frame k r r' I) : ∃ v : L →ₐ[k] k, U.val u s.val ≠ 0 → v.comp j = value u := by
    by_cases z : U.val u s.val = 0
    · exact (lift (value w) ns.isUnit).imp (by simp [z])
    · exact (lift (value u) (Ne.isUnit z)).imp fun _ e _ => e
  choose v hv using this
  have near {u} (ne : U.val u s.val ≠ 0) : u.Same (frameOf ((v u).comp ψ)) := by
    simpa only [← frameOf_comp, hv u ne, frameOf_value] using same_map (same_of_map (f := f.toRingHom) inj' same) (v u).toRingHom
  refine ⟨fun u => frameOf ((v u).comp ψ), ⟨fun ne => (h.pt_eq.2 (near ne)).symm, fun {φ} m => ?_⟩,
    ((Normal.refl w).unique (frameOf_comp ψ (v w) ▸ (n.of_map inj').map (v w)) (near ns)).symm⟩
  obtain ⟨i, a, ha, e⟩ := mem ⟨φ, m⟩
  refine ⟨i, a, ha, fun u ne => ?_⟩
  have := congrArg (v u) (inj' (a₁ := ψ ⟨φ, m⟩ * j (U.hom s.val) ^ i) (a₂ := j (U.hom a)) (by simpa using e))
  simp only [map_mul, map_pow, ← (v u).comp_apply, hv u ne] at this
  rwa [← value_frameOf ((v u).comp ψ)] at this

theorem isAtlas [IsDomain (funs k r r' I)] : U.IsAtlas := fun w => by
  classical
  let F := FractionRing (funs k r r' I)
  let ι := IsScalarTower.toAlgHom k (funs k r r' I) F
  have inj : Injective ι := IsFractionRing.injective _ F
  have unit {a} (n : value w a ≠ 0) : IsUnit (ι a) := ((map_ne_zero_iff ι inj).2 fun z => n congr(value w $z)).isUnit
  obtain ⟨u, same, n⟩ := exists_normal hr hr' (u := Gram.const F w) (w := frameOf ι) fun b => map_minors ι b ▸ unit (minors_ne (same_refl w) b)
  obtain ⟨ψ, rfl⟩ := frameOf_surjective (k := k) u
  obtain ⟨s, ns, mem⟩ : ∃ s : X.Form, U.val w s.val ≠ 0 ∧ ∀ φ, ψ φ ∈ s.values (ι.comp U.hom) := by
    choose s ns a ha e using h.mem_values hr hr' inj same n
    refine ⟨∏ c, s c, by simpa only [Form.val_prod, map_prod] using Finset.prod_ne_zero_iff.2 fun c _ => mt (U.mem_pt w _).2 (ns c),
      mem_of_entry fun c => ?_⟩
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ c)
    rw [ht]
    exact ⟨1, _, X.mul_mem (ha c) t.mem (one_smul ..).symm, by simp only [pow_one, Form.val_mul, map_mul, ← e, mul_assoc]⟩
  obtain ⟨σ, a, b⟩ := h.exists_section inj same n ns mem (Localization.Away (U.hom s.val))
  exact ⟨s, σ, a, ns, b⟩
end Embeds
end RamanujanBound.Variety.Placing
