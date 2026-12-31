import Gln.GaussianModel.Ramanujan.Averaging.Edge.Defs
import Gln.GaussianModel.Ramanujan.Averaging.Edge.Charts
import Gln.GaussianModel.Ramanujan.Averaging.Edge.ExtensionDegree

noncomputable section
namespace RamanujanBound.Average.Edge
open CategoryTheory Limits Variety

variable {k F R : Type} [Field k] {X : Variety k} [Field F] [CommRing R] [Algebra F R] {ι : X.A →+* R} {C : Type*} [Category C] [Abelian C]
  {V : C} [Acts F V] {U : GrMod X.deg C}

structure Extension (c : Curve F ι) (e : X.G) (ρ : ∀ b, R →ₗ[F] (U.obj b ⟶ V)) where
  W : GrMod X.deg C
  p : W ⟶ U
  ev (b : X.G) : R →ₗ[F] (W.obj b ⟶ V)
  agree {b f} : f ∈ loc F ι c.A (e - b) → ev b f = p.app b ≫ ρ b f
  vanish {b f} : f ∈ loc F ι c.B (e - b) → ev b f = 0
  ext {b} {T : C} {g g' : T ⟶ W.obj b} : g ≫ p.app b = g' ≫ p.app b → (∀ f ∈ loc F ι (c.A ⊔ c.B) (e - b), g ≫ ev b f = g' ≫ ev b f) → g = g'
  lift {b} {T : C} (u : T ⟶ U.obj b) (l : R →ₗ[F] (T ⟶ V)) : (∀ f ∈ loc F ι c.A (e - b), l f = u ≫ ρ b f) →
    (∀ f ∈ loc F ι c.B (e - b), l f = 0) → ∃ g : T ⟶ W.obj b, g ≫ p.app b = u ∧ ∀ f ∈ loc F ι (c.A ⊔ c.B) (e - b), g ≫ ev b f = l f
  act_ev {a b x f} : x ∈ X.deg (b - a) → f ∈ loc F ι (c.A ⊔ c.B) (e - b) → W.act a b x ≫ ev b f = ev a (ι x * f)
  act_ρ {a b x} (f) : x ∈ X.deg (b - a) → U.act a b x ≫ ρ b f = ρ a (ι x * f)

theorem nonempty_extension (c : Curve F ι) (e : X.G) (ρ : ∀ b, R →ₗ[F] (U.obj b ⟶ V))
    (h : ∀ {a b x} (f), x ∈ X.deg (b - a) → U.act a b x ≫ ρ b f = ρ a (ι x * f)) : Nonempty (Extension c e ρ) := by
  have W (b) := (nonempty_univ (ρ b) (c.finite_zero (e - b)) (c.finite_one (e - b))).some
  choose act hp hv using fun a b x (hx : x ∈ X.deg (b - a)) => (W b).lift ((W a).p ≫ U.act a b x) ((W a).ev ∘ₗ LinearMap.mulLeft F (ι x))
    (fun f hf => by simpa [h f hx] using (W a).agree _ (loc_mul (mem_loc hx) hf)) fun f hf => (W a).vanish _ (loc_mul (mem_loc hx) hf)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at hv
  let M : GrMod X.deg C := .mk' (fun b => (W b).W) act
    (fun a b x y hx hy => (W b).ext (by simp [hp]) fun f hf => by simp [hv, hf, add_mul])
    (fun a _ => (W a).ext (by simp [hp]) fun f hf => by simp [hv, hf]) fun a b d x y hx hy _ =>
      (W d).ext (by simp [hp, reassoc_of% hp, U.act_comp hx]) fun f hf => by
        rw [Category.assoc, hv _ _ _ _ f hf, hv _ _ _ _ f hf, hv _ _ _ _ _ (loc_mul (mem_loc hy) hf), map_mul ι]; congr 1; ring
  have eq {a b x} (hx) : M.act a b x = act a b x hx := GrMod.mk'_act hx
  exact ⟨M, GrMod.homMk (fun b => (W b).p) fun a b x hx => eq hx ▸ hp .., fun b => (W b).ev, (W _).agree _, (W _).vanish _, (W _).ext, (W _).lift,
    fun hx hf => eq hx ▸ hv _ _ _ _ _ hf, h⟩

theorem exists_inverse (l : X.System (Fin 2)) {τ : F} (h : ι (l.val 1) = τ • ι (l.val 0)) {a : X.Form} (irr : a.val ∈ X.irr.radical)
    (unit : IsUnit (ι a.val)) : ∃ v ∈ loc F ι (.powers a) (-l.deg), ι (l.val 0) * v = 1 := by
  obtain ⟨n, hn⟩ := Ideal.radical_le_radical_iff.2 l.irr_le irr
  obtain ⟨y, hy⟩ := Ideal.mem_span_range_iff_exists_fun.1 hn
  have e (i) := X.O.proj_smul_right (l.mem i) (n • a.deg) (y i)
  replace hy := congr(ι (X.O.proj (n • a.deg) $hy))
  simp only [smul_eq_mul] at e
  simp only [Fin.sum_univ_two, map_add, e, X.O.proj_of_mem (X.pow_mem a.mem n), map_mul, h, map_pow] at hy
  obtain ⟨v, hv⟩ := (unit.pow n).dvd (a := ι (X.O.proj (n • a.deg - l.deg) (y 0)) + τ • ι (X.O.proj (n • a.deg - l.deg) (y 1)))
  refine ⟨v, ⟨a ^ n, ⟨n, rfl⟩, ?_⟩, (unit.pow n).mul_left_cancel ?_⟩
  · rw [Form.val_pow, map_pow, ← hv, neg_add_eq_sub]
    exact add_mem (mem_forms (X.O.proj_mem ..)) (Submodule.smul_mem _ _ (mem_forms (X.O.proj_mem ..)))
  · simp only [Algebra.smul_def τ] at hv hy
    linear_combination hy - ι (l.val 0) * hv

theorem aeval_comm {K : Type} [Field K] [Linear K C] {A B : C} {t : End A} {t' : End B} {f : A ⟶ B} (h : t ≫ f = f ≫ t') (q : Polynomial K) :
    q.aeval t ≫ f = f ≫ q.aeval t' := by
  induction q using Polynomial.induction_on with
  | C c => simp only [Polynomial.aeval_C]; change (c • 𝟙 A) ≫ f = f ≫ (c • 𝟙 B); simp
  | add p q hp hq => rw [map_add, map_add]; exact (Preadditive.add_comp ..).trans (congr($hp + $hq).trans (Preadditive.comp_add ..).symm)
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ Polynomial.X, Polynomial.aeval_X, Polynomial.aeval_X, End.mul_def, End.mul_def, Category.assoc, ih,
      reassoc_of% h]

theorem exists_inv {a : X.Form} (h : IsUnit (ι a.val)) : ∃ v, ι a.val * v = 1 ∧ v ∈ loc F ι (.powers a) (-a.deg) :=
  h.exists_right_inv.imp fun v e => ⟨e, a, Submonoid.mem_powers a, by simpa [e] using mem_forms (F := F) (ι := ι) X.one_mem⟩

theorem Curve.exists_inv_a (c : Curve F ι) : ∃ v, ι c.a.val * v = 1 ∧ v ∈ loc F ι c.A (-c.a.deg) := exists_inv c.unit_a
theorem Curve.exists_inv_b (c : Curve F ι) : ∃ v, ι c.b.val * v = 1 ∧ v ∈ loc F ι c.B (-c.a.deg) := c.deg ▸ exists_inv c.unit_b

namespace Extension
variable {c : Curve F ι} {e a b : X.G} {ρ : ∀ b, R →ₗ[F] (U.obj b ⟶ V)} (E : Extension c e ρ) {x : X.A} {K : Type} [Field K] [Linear K C]

theorem kills {I : Ideal X.A} [i : X.Homog I] (h : ∀ x ∈ I, ι x = 0) (hU : ∀ x ∈ I, U.act a b x = 0) (hx : x ∈ I) : E.W.act a b x = 0 := by
  rw [← E.W.act_decompose]
  exact E.ext (by simp [hU _ (i.out _ hx)]) fun f hf => by simp [E.act_ev (SetLike.coe_mem _) hf, h _ (i.out _ hx)]

theorem scalar [Algebra k K] (hU : Scalar K U)
    (h : ∀ c : k, ∃ d : F, ι (algebraMap k X.A c) = algebraMap F R d ∧ Acts.θ d = algebraMap k K c • 𝟙 V) : Scalar K E.W := fun b c => by
  obtain ⟨d, h, h'⟩ := h c
  refine E.ext (by simp [hU b c]) fun f hf => ?_
  rw [E.act_ev (by simpa using SetLike.algebraMap_mem_graded X.deg c) hf, h, ← Algebra.smul_def, map_smul, smul_def, h']
  simp

theorem isIso (hx : x ∈ X.deg (b - a)) [IsIso (U.act a b x)] {v : R} (hv : ι x * v = 1) (hA : v ∈ loc F ι c.A (a - b))
    (hB : v ∈ loc F ι c.B (a - b)) : IsIso (E.W.act a b x) := by
  obtain ⟨g, hp, h⟩ := E.lift (E.p.app b ≫ inv (U.act a b x)) (E.ev b ∘ₗ LinearMap.mulLeft F v)
    (fun f hf => (E.agree (loc_mul hA hf)).trans <| by
      rw [Category.assoc]; congr 1; rw [IsIso.eq_inv_comp, E.act_ρ _ hx, ← mul_assoc, hv, one_mul]) fun f hf => E.vanish (loc_mul hB hf)
  refine ⟨g, E.ext (by simp [hp]) fun f hf => ?_, E.ext (by simp [reassoc_of% hp]) fun f hf => ?_⟩
  · simp [h f hf, E.act_ev hx (loc_mul (loc_mono le_sup_left hA) hf), ← mul_assoc, hv]
  · simp [E.act_ev hx hf, h _ (loc_mul (mem_loc hx) hf), ← mul_assoc, mul_comm v (ι x), hv]

theorem onRoots {l : X.System (Fin 2)} {q : Polynomial K} (hU : OnRoots l q U) {τ : F} (h : ι (l.val 1) = τ • ι (l.val 0))
    (hV : q.aeval (Acts.θ τ : End V) = 0) : OnRoots l q E.W := fun b => by
  obtain ⟨_, u, hu, hq⟩ := hU b
  obtain ⟨v, hA, hv⟩ := exists_inverse l h c.irr_a c.unit_a
  obtain ⟨w, hB, hw⟩ := exists_inverse l h c.irr_b c.unit_b
  obtain rfl : v = w := by linear_combination w * hv - v * hw
  have m (i) : l.val i ∈ X.deg (b + l.deg - b) := by simpa using l.mem i
  have := E.isIso (m 0) hv (by simpa) (by simpa)
  obtain ⟨t, ht⟩ : ∃ t : E.W.obj b ⟶ E.W.obj b, IsCoord l E.W t :=
    ⟨E.W.act _ _ (l.val 1) ≫ inv (E.W.act b (b + l.deg) (l.val 0)), by simp [IsCoord]⟩
  refine ⟨this, t, ht, E.ext (g' := 0) ?_ fun f hf => ?_⟩ <;> unfold IsCoord at ht hu
  · rw [aeval_comm (t' := u), hq, zero_comp]
    · exact comp_zero
    · rw [← cancel_mono (U.act b (b + l.deg) (l.val 0)), Category.assoc, Category.assoc, hu, ← E.p.comm, ← E.p.comm, reassoc_of% ht]
  · rw [aeval_comm (t' := Acts.θ τ), hV, zero_comp]
    · exact comp_zero
    · have k (i) := E.act_ev (m i) (loc_mul (loc_mono le_sup_left hA) hf)
      simpa [k, h, ← mul_assoc, hv, ← smul_def] using ht =≫ E.ev _ (v * f)

theorem mono (h : c.a.deg = b - a) [Mono (U.act a b c.a.val)] : Mono (E.W.act a b c.a.val) := by
  refine ⟨fun g g' q => E.ext ((cancel_mono (U.act a b c.a.val)).1 (by simpa using q =≫ E.p.app b)) fun f hf => ?_⟩
  obtain ⟨v, hv, m⟩ := c.exists_inv_a
  simpa [E.act_ev (h ▸ c.a.mem) (loc_mul (loc_mono le_sup_left m) hf (by rw [h]; module)), ← mul_assoc, hv] using q =≫ E.ev b (v * f)

theorem isPullback {d : X.G} (h : c.a.deg = b - a) (h' : c.a.deg = d - b) [IsIso (U.act a b c.a.val)] [Mono (U.act b d c.a.val)] :
    IsPullback (E.W.act a b c.a.val) (E.W.act a b c.b.val) (E.W.act b d c.b.val) (E.W.act b d c.a.val) := by
  have := E.mono h
  have := E.mono h'
  have hb : c.b.val ∈ X.deg c.a.deg := c.deg ▸ c.b.mem
  have sq : E.W.act a b c.a.val ≫ E.W.act b d c.b.val = E.W.act a b c.b.val ≫ E.W.act b d c.a.val := by
    rw [E.W.act_comp (h ▸ c.a.mem), E.W.act_comp (h ▸ hb), mul_comm]
  suffices ∀ {T : C} (y z : T ⟶ E.W.obj b), y ≫ E.W.act b d c.b.val = z ≫ E.W.act b d c.a.val → ∃ g, g ≫ E.W.act a b c.a.val = y by
    choose g hg using @this
    exact .of_isLimit (PullbackCone.IsLimit.mk sq (fun s => g _ _ s.condition) (fun s => hg ..)
      (fun s => by rw [← cancel_mono (E.W.act b d c.a.val), Category.assoc, ← sq, reassoc_of% hg, s.condition])
      fun s m q _ => (cancel_mono _).1 (q.trans (hg ..).symm))
  intro T y z q
  obtain ⟨v, hv, mv⟩ := c.exists_inv_a
  obtain ⟨w, hw, mw⟩ := c.exists_inv_b
  obtain ⟨g, hp, hg⟩ := E.lift (y ≫ E.p.app b ≫ inv (U.act a b c.a.val)) (pre y ∘ₗ E.ev b ∘ₗ LinearMap.mulLeft F v) (fun f hf => by
    have := E.act_ρ (v * f) (h ▸ c.a.mem)
    rw [← mul_assoc, hv, one_mul] at this
    simp [E.agree (b := b) (loc_mul (h ▸ mv) hf), ← this]) fun f hf => by
    have m : w * f ∈ loc F ι c.B (e - b) := loc_mul (h ▸ mw) hf
    have m' : v * (w * f) ∈ loc F ι (c.A ⊔ c.B) (e - d) := loc_mul (loc_mono le_sup_left (h' ▸ mv)) (loc_mono le_sup_right m)
    have := q =≫ E.ev d (v * (w * f))
    rw [Category.assoc, Category.assoc, E.act_ev (h' ▸ hb) m', E.act_ev (h' ▸ c.a.mem) m', mul_left_comm, ← mul_assoc _ w, hw, ← mul_assoc _ v, hv] at this
    simpa [E.vanish m] using this
  refine ⟨g, E.ext (by simp [reassoc_of% hp]) fun f hf => ?_⟩
  simp [E.act_ev (h ▸ c.a.mem) hf, hg _ (loc_mul (mem_loc (h ▸ c.a.mem)) hf), ← mul_assoc, mul_comm v (ι _), hv]

theorem eq_zero (h : loc F ι (c.A ⊔ c.B) (e - b) ≤ loc F ι c.A (e - b) ⊔ loc F ι c.B (e - b)) {T : C} {g : T ⟶ E.W.obj b}
    (z : g ≫ E.p.app b = 0) : g = 0 := E.ext (by simpa) fun f hf => by
  obtain ⟨f, a, f', b, rfl⟩ := Submodule.mem_sup.1 (h hf)
  simp [E.agree a, E.vanish b, reassoc_of% z]

end Extension
end RamanujanBound.Average.Edge
