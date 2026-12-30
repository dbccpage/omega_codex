import Gln.GaussianModel.Ramanujan.Averaging.Poles.FunctionPoles
import Gln.GaussianModel.Ramanujan.Sheaf.FormalSections

namespace RamanujanBound.Average.Poles

open Variety Filter Function

variable {k K F : Type} [Field k] [Field K] [Field F] {P : Variety k} {Y : Variety K} {T : Set P.Point} {d g : P.G} {c : P.Form}

theorem IsNear.exists_smul [Y.Projective] {ρ : P.A →+* F} {r : F} (hr : IsNear ρ T g r) (ne : T.Nonempty)
    (ker : ∀ {g a}, a ∈ P.deg g → (ρ a = 0 ↔ a ∈ P.torsion P.A)) {φ : Map Y P} {N : Y.Mod} (sat : Y.SaturatedOn (φ.pt ⁻¹' T) N) {b x} (hx : x ∈ N.deg b)
    {V : Type} [AddCommGroup V] [Module F V] (e : N → V) (smul : ∀ a x, e (φ.ring a • x) = ρ a • e x) : ∃ y ∈ N.deg (φ.deg g + b), e y = r • e x := by
  choose s ns a ha eq using fun z : T => hr z z.2
  have av y (m : φ.pt y ∈ T) := (φ.mem_pt (s _).mem).not.1 (ns ⟨_, m⟩)
  obtain ⟨y, hy⟩ := sat.glue' (fun z => φ.form (s z)) (fun z => φ.ring (a z) • x) (fun y m => ⟨_, av y m⟩) fun z w => sat.eq fun y _ => by
    obtain ⟨u, nu, o⟩ := mem_torsion_iff_forms.1
      ((ker (sub_mem (P.mul_mem (s z).mem (ha w) rfl) (P.mul_mem (s w).mem (ha z)))).1 (by simp [eq]; ring)) (φ.pt y)
    rw [smul_sub, sub_eq_zero] at o
    exact ⟨φ.form u, (φ.mem_pt u.mem).not.1 nu, by simpa [mul_smul] using congr(φ.ring $o • x)⟩
  obtain ⟨z⟩ := ne.to_subtype
  refine ⟨y, sat.mem_deg fun w m => ⟨φ.form _, av w m, hy _ ▸ N.smul_mem' (φ.map_mem (ha _)) hx (by simp [add_assoc])⟩,
    smul_right_injective V (fun o => ns z (z.1.torsion_le ((ker (s z).mem).1 o))) ?_⟩
  simpa [smul, eq, mul_smul] using congr(e $(hy z))

variable [Algebra k K] [Algebra K F]

def Functions.Framed (Φ : Functions K F T) (N : P.Mod) (d : P.G) (c : P.Form) : Prop :=
  ∃ (ι : Type) (α : ι → N →ₛₗ[Φ.ρ] F) (w : ι → N), (∀ i, w i ∈ N.deg d) ∧
    (∀ g, ∀ x ∈ N.deg g, (∀ i, α i x ∈ Φ.sec (c.deg + g - d)) ∧ ((∀ i, α i x = 0) → c.val • x = 0)) ∧
      ∀ x, ∀ᶠ t : Finset ι in atTop, ∀ e : N →ₛₗ[Φ.ρ] F, ∑ i ∈ t, α i x * e (w i) = Φ.ρ c.val * e x

theorem Functions.Framed.summand {Φ : Functions K F T} {M N : P.Mod} (h : Φ.Framed M d c) (s : P.Form) {a d' : P.G} {u v} (hu : u ∈ N.homDeg M a)
    (hv : v ∈ M.homDeg N (s.deg - a)) (e : ∀ x, v (u x) = s.val • x) (hd : d + (s.deg - a) = d') : Φ.Framed N d' (c * s) := by
  obtain ⟨ι, α, w, hw, mem, sum⟩ := h
  refine ⟨ι, fun i => (α i).comp u, fun i => v (w i), fun i => hd ▸ hv _ _ (hw i), fun g x hx => (mem _ _ (hu g x hx)).imp (fun m i => ?_) fun m z => ?_,
    fun x => (sum (u x)).mono fun t ht f => by simpa [e, mul_assoc] using ht (f.comp v)⟩
  · exact (congrArg Φ.sec (by simp [← hd]; abel)).le (m i)
  · simpa [e, mul_smul] using congr(v $(m z))

structure IsFibre [P.Integral] [Y.Integral] (φ : Map Y P) (T : Set P.Point) (J : Ideal Y.A) : Prop where
  bijective : Bijective φ.deg
  den (y : Y.Point) {g : P.G} {a : Y.A} : a ∈ Y.deg (φ.deg g) → ∃ t : P.Form, φ.ring t.val ∉ y.ideal ∧ ∃ b ∈ P.deg (t.deg + g), φ.ring b = φ.ring t.val * a
  generic : φ.pt Y.generic = P.generic
  range : T ⊆ .range φ.pt
  preimage : φ.pt ⁻¹' T = Y.zeros J

theorem saturated_field [Y.Integral] {Z : Set Y.Point} (ne : Z.Nonempty) : Y.SaturatedOn Z Y.generic.ideal.ResidueField := by
  obtain ⟨z, hz⟩ := ne
  have n {a} (n : a ∉ z.ideal) : algebraMap Y.A Y.generic.ideal.ResidueField a ≠ 0 := fun e => n (generic_le z (Ideal.algebraMap_residueField_eq_zero.1 e))
  refine ⟨fun h => ?_, fun s m av e => ?_⟩
  · obtain ⟨s, ns, e⟩ := h z hz
    exact (mul_eq_zero.1 ((Algebra.smul_def ..).symm.trans e)).resolve_left (n ns)
  · obtain ⟨i, ni⟩ := av z hz
    exact ⟨m i / algebraMap _ _ (s i).val, fun j => by rw [← smul_div_assoc, e, Algebra.smul_def, mul_div_cancel_left₀ _ (n ni)]⟩

variable [P.Integral] [Y.Integral] {φ : Map Y P} {J : Ideal Y.A}

theorem IsFibre.exists_fraction (H : IsFibre φ T J) {O : Y.Mod} {o : Y.O ⟶ O} (iso : Y.IsoOn (Y.zeros J) o.hom) {x y} (hx : x ∈ O.deg (φ.deg g))
    (hy : y ∈ Y.zeros J) : ∃ t : P.Form, φ.ring t.val ∉ y.ideal ∧ ∃ b ∈ P.deg (t.deg + g), φ.ring b • o 1 = φ.ring t.val • x := by
  obtain ⟨s, ns, e⟩ := (Mod.surjOn_iff o).1 iso.surj y hy x
  obtain ⟨m, hm, e⟩ := Mod.exists_preimage o (O.smul_mem s.mem hx) e
  obtain ⟨l, hl⟩ := H.bijective.2 s.deg
  obtain ⟨t, nt, a, ha, p⟩ := H.den y (hl ▸ s.mem)
  obtain ⟨u, nu, b, hb, q⟩ := H.den y (g := l + g) (a := m) (by rwa [map_add, hl])
  refine ⟨⟨_, a, ha⟩ * u, by simpa [p] using y.isPrime.mul_notMem (y.isPrime.mul_notMem nt ns) nu, _, P.mul_mem t.mem hb (by simp; abel), ?_⟩
  rw [← mul_one m, ← smul_eq_mul, map_smul] at e
  simp only [Form.val_mul, map_mul, p, q]
  linear_combination (norm := module) (φ.ring t.val * φ.ring u.val) • e

theorem IsFibre.exists_functions [Y.Projective] [Y.Homog J] [φ.Linear] (H : IsFibre φ T J) (lef : Y.WeakLefschetz₃ J) (reg : Y.RegularAlong J) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : FinTrdeg K F) (Φ : Functions K F T), ∀ β : Y.CMBound, ∃ d, ∀ z ∈ T, ∃ c : P.Form, c.val ∉ z.ideal ∧
      ∀ {E N : Y.Mod} (f : E ⟶ N) {M : P.Mod} (r : M →ₛₗ[φ.ring] N), Y.SaturatedOn (Y.zeros J) N → Y.IsoOn (Y.zeros J) f.hom → E.Regular β.h β.g →
        E.Deep Y.dim β.h β.g' → (∀ g, Set.BijOn r (M.deg g) (N.deg (φ.deg g))) → Φ.Framed M d c := by
  obtain ⟨O, o, sat, iso⟩ := Y.O.exists_saturation (Y.zeros J)
  obtain ⟨F, _, _, _, _, fin, zero, satF⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Algebra Y.A F), IsScalarTower K Y.A F ∧ FinTrdeg K F ∧
      (∀ {a}, algebraMap Y.A F a = 0 ↔ a ∈ Y.generic.ideal) ∧ Y.SaturatedOn (Y.zeros J) F :=
    ⟨Y.generic.ideal.ResidueField, _, inferInstance, _, inferInstance,
      have := Algebra.EssFiniteType.comp K Y.A Y.generic.ideal.ResidueField; inferInstance, Ideal.algebraMap_residueField_eq_zero, saturated_field lef.nonempty⟩
  obtain ⟨ev, hev⟩ : ∃ ev : O →ₗ[Y.A] F, ∀ a, ev (o a) = algebraMap Y.A F a := satF.exists_extend iso (Algebra.linearMap Y.A F)
  let ρ := (algebraMap Y.A F).comp φ.ring
  have smul a x : ev (φ.ring a • x) = ρ a * ev x := (map_smul ..).trans (Algebra.smul_def ..)
  have nz {a} {y : Y.Point} (n : a ∉ y.ideal) : algebraMap Y.A F a ≠ 0 := fun e => n (generic_le y (zero.1 e))
  have ker {g a} (ha : a ∈ P.deg g) : ρ a = 0 ↔ a ∈ P.torsion P.A := by rw [← generic_ideal, ← H.generic, φ.mem_pt ha]; exact zero
  obtain ⟨y₀, hy₀⟩ := lef.nonempty
  have ne : T.Nonempty := ⟨_, H.preimage.ge hy₀⟩
  refine ⟨F, _, _, fin, ⟨ρ, fun c => ?_, ker, ne, fun g => (O.deg (φ.deg g)).map (ev.restrictScalars K), fun {g f} => ⟨?_, fun h => ?_⟩, fun g => ?_⟩, fun β => ?_⟩
  · exact (congrArg (algebraMap Y.A F) (Map.Linear.commutes c)).trans (IsScalarTower.algebraMap_apply ..).symm
  · rintro ⟨x, hx, rfl⟩ z hz
    obtain ⟨y, rfl⟩ := H.range hz
    obtain ⟨t, nt, b, hb, e⟩ := H.exists_fraction iso hx (H.preimage.le hz)
    exact ⟨t, (φ.mem_pt t.mem).not.2 nt, b, hb, by simpa only [smul, hev, map_one, mul_one] using! congr(ev $e)⟩
  · simpa [hev] using h.exists_smul ne ker (H.preimage ▸ sat) (o.map_mem Y.one_mem) ev smul
  · obtain ⟨s, ns, hs⟩ := Mod.exists_poles sat iso lef (φ.deg g) hy₀
    refine ((Y.fg_deg (s.deg + φ.deg g)).map ((algebraMap Y.A F s.val)⁻¹ • (IsScalarTower.toAlgHom K Y.A F).toLinearMap)).of_le ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm, e⟩ := Mod.exists_preimage o (O.smul_mem s.mem hx) (hs x hx)
    exact ⟨m, hm, (inv_mul_eq_iff_eq_mul₀ (nz ns)).2 (by simpa [hev, Algebra.smul_def] using congr(ev $e))⟩
  obtain ⟨d, n, c, av, framed⟩ := GrMod.exists_framed β reg
  obtain ⟨d, rfl⟩ := H.bijective.2 d
  refine ⟨d, fun z hz => ?_⟩
  obtain ⟨y, rfl⟩ := H.range hz
  obtain ⟨l, nl⟩ := av y (H.preimage.le hz)
  obtain ⟨g₀, hg⟩ := H.bijective.2 (c l).deg
  obtain ⟨t, nt, b, hb, eq⟩ := H.den y (hg ▸ (c l).mem)
  refine ⟨⟨_, b, hb⟩, (φ.mem_pt hb).not.2 (eq ▸ y.isPrime.mul_notMem nt nl), fun {E N} f M r S i p q bij => ?_⟩
  obtain ⟨ι, u, v, hu, hv, -, sum⟩ := framed sat iso S i p q l
  have B : Bijective r := by
    convert (Bijective.comp ⟨φ.fromPush_injective N H.bijective.1, φ.fromPush_surjective N H.bijective.2⟩
      ((Mod.isIso_iff (φ.isoPushOf N M r bij).hom).1 inferInstance)) using 1
    exact funext fun _ => (φ.fromPush_isoPushOf ..).symm
  choose w hw rw using fun i => (bij d).surjOn (zero_add (φ.deg d) ▸ hv i _ _ (o.map_mem Y.one_mem))
  have deg i {g x} (hx : x ∈ M.deg g) : u i (r (t.val • x)) ∈ O.deg (φ.deg (t.deg + g₀ + g - d)) :=
    (congrArg O.deg (by simp [hg]; abel)).le (hu i _ _ ((bij _).1 (M.smul_mem t.mem hx)))
  have mul (x : M) : (c l).val • r (t.val • x) = r (b • x) := by simp [eq, smul_smul, mul_comm]
  refine ⟨ι, fun i => (ev ∘ₗ u i).comp (r.comp (LinearMap.lsmul P.A M t.val)) |> fun e : M →ₛₗ[φ.ring] F =>
    ⟨e.toAddHom, fun a x => (e.map_smulₛₗ a x).trans (Algebra.smul_def ..)⟩, w, hw,
    fun g x hx => ⟨fun i => ⟨_, deg i hx, rfl⟩, fun (z : ∀ i, ev (u i (r (t.val • x))) = 0) => ?_⟩, fun x => ?_⟩
  · have z i : u i (r (t.val • x)) = 0 := sat.eq_zero fun y hy => by
      obtain ⟨s, ns, a, -, e⟩ := H.exists_fraction iso (deg i hx) hy
      have : ρ a = 0 := by simpa only [smul, hev, map_one, mul_one, z, mul_zero] using congr(ev $e)
      obtain ⟨s', ns', o⟩ := mem_torsion_iff_forms.1 (Y.generic_ideal.le (zero.1 this)) y
      exact ⟨s' * φ.form s, y.isPrime.mul_notMem ns' ns, by rw [Form.val_mul, mul_smul, Map.form_val, ← e, ← smul_assoc, o, zero_smul]⟩
    exact B.1 (by simpa only [z, mul, map_zero, Finset.sum_const_zero, eventually_const, eq_comm] using sum (r (t.val • x)))
  · refine (sum (r (t.val • x))).mono fun S hS (e : M →ₛₗ[ρ] F) => ?_
    choose m hm using fun i => B.2 (v i (u i (r (t.val • x))))
    have key i (a : O) : ∀ m, r m = v i a → e m = ev a * e (w i) := by
      induction a using O.induction with
      | add a a' h h' =>
        obtain ⟨m', e⟩ := B.2 (v i a')
        exact fun m hm => by rw [map_add, add_mul, ← h' m' e, ← h (m - m') (by simp [hm, e]), map_sub, sub_add_cancel]
      | mem g a ha =>
        obtain ⟨g, rfl⟩ := H.bijective.2 g
        obtain ⟨s, ns, b, -, c⟩ := H.exists_fraction iso ha hy₀
        have : ρ b = ρ s.val * ev a := by simpa only [smul, hev, map_one, mul_one] using congr(ev $c)
        refine fun m hm => mul_left_cancel₀ (a := ρ s.val) (nz ns) ?_
        simpa [this, mul_assoc] using congr(e $(B.1 (by simpa [hm, rw] using congr(v i $c).symm : r (s.val • m) = r (b • w i))))
    have := congr(e $(B.1 (by simpa only [map_sum, hm, mul] using hS : r (∑ i ∈ S, m i) = r (b • x))))
    rw [map_sum, map_smulₛₗ] at this
    exact (Finset.sum_congr rfl fun i _ => (key i _ _ (hm i)).symm).trans this

end RamanujanBound.Average.Poles
