import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.GeneratorGraph
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Sheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenSites

noncomputable section
namespace FormsAsCovers.Summit.Free
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound
open Submodule (span)
local notation "I" => ℕ × ℕ × ℕ

theorem exists_extension {K M N V : Type} [OpField K] [AddCommGroup M] [Module Kᵐᵒᵖ M] [AddCommGroup N] [Module Kᵐᵒᵖ N] [AddCommGroup V] [Module Kᵐᵒᵖ V] [IsLat K N] [IsLat K V]
    {i : M →ₗ[Kᵐᵒᵖ] N} (inj : Function.Injective i) (f : M → V) (sub : ∀ v w, f (v - w) = f v - f w)
    (smul : ∀ (c : K) v, f (MulOpposite.op c • v) = MulOpposite.op c • f v) : ∃ g : N →ₗ[Kᵐᵒᵖ] V, ∀ v, g (i v) = f v := by
  obtain ⟨⟨n, a⟩, m, b⟩ := And.intro (ENNReal.exists_nat_gt (Rk.ne_top (⊤ : Submodule Kᵐᵒᵖ N) ⊥)) (ENNReal.exists_nat_gt (Rk.ne_top (⊤ : Submodule Kᵐᵒᵖ V) ⊥))
  obtain ⟨ι, _, mono⟩ := IsLat.exists_split (A := K) (M := N) (N := Fin n → K) (by simpa using a.le)
  obtain ⟨j, p, e⟩ := IsLat.exists_split (A := K) (M := V) (N := Fin m → K) (by simpa using b.le)
  obtain ⟨E, h⟩ := exists_shows (ι := ι ∘ₗ i) (by rw [LinearMap.ker_eq_bot (f := ι ∘ₗ i).2 ((Function.LeftInverse.injective mono).comp inj), Rk.self])
  obtain ⟨A, -, k⟩ := h.exists_matrix (j ∘ₗ ⟨AddMonoidHom.ofMapSub f sub, (smul ·.unop)⟩)
  exact ⟨p ∘ₗ Mx.lin A ∘ₗ ι, fun v => (congrArg p (k v)).trans (e (f v))⟩

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} (L : Flat fun _ => M) {a b c h : Deg H} {r : ℝ} {pos : 0 < r}
  (ξ : I → M.obj h) {σ σ' : I → Y.Fn} {U : P → ℝ} {Q : ∀ n, Val (X.E n) → ℝ} {v v' : FreeAmbientModule Y pos}

variable (Y) in
def IsNarrow (σ : I → Y.Fn) : Prop := Tendsto σ tripleUltrafilter (Y.nearby 0) ∧ IsUnit (mk₃ σ)

theorem IsNarrow.one : IsNarrow Y 1 := ⟨by simpa only [map_one] using! nearby_sec (Y := Y) (l := tripleUltrafilter.1) (s := fun _ => 1) (.of_forall fun _ => Y.all.one le_rfl), isUnit_one.map _⟩

theorem IsNarrow.exists (k : IsNarrow Y σ) (a : Deg H) : ∃ u : Y.flat.Fnˣ, mk₃ σ = u.1 ∧ u.1 ∈ Y.wideSec ↑(a - a) ∧ u⁻¹.1 ∈ Y.wideSec ↑(a - a) := by
  obtain ⟨t, u, e⟩ := k
  obtain ⟨x, i⟩ := mk₃_surjective u⁻¹.1
  simp only [sub_self, Submodule.coe_zero, mem_wideSec (Divisors.unit_mem (zero_mem (units P)))]
  exact ⟨u, e.symm, ⟨σ, e.symm, t⟩, x, i, nearby_inv t ((mk₃_eq_iff (a := σ * x) (b := 1)).1 (by rw [RingHom.map_mul, RingHom.map_one, ← e, i, u.mul_inv]))⟩

def Has (Q : ∀ n, Val (X.E n) → ℝ) (σ : I → Y.Fn) (v : FreeAmbientModule Y pos) (w : L.mod.obj b) : Prop :=
  ∃ z : I → Y.Fn, (∀ q, z q ∈ span Y.Cᵐᵒᵖ (ev '' (od '' pad Y Q q))) ∧ vec Y pos z = v ∧ Gives L (κ Y pos) ξ b (fun q => ev (σ q) * z q) (act L b b (mk₃ σ) w)

def Sends (v : FreeAmbientModule Y pos) (w : L.mod.obj b) : Prop := ∃ U Q σ, X.Near U Q ∧ IsNarrow Y σ ∧ Has L ξ Q σ v w

variable {L ξ} {w w' : L.mod.obj b}

theorem Has.zero : Has L ξ Q σ (0 : FreeAmbientModule Y pos) (0 : L.mod.obj b) :=
  ⟨0, fun _ => zero_mem _, map_zero _, by simpa only [Pi.zero_apply, mul_zero, LinearMap.map_zero] using! Gives.zero⟩

theorem Has.sub : Has L ξ Q σ v w → Has L ξ Q σ v' w' → Has L ξ Q σ (v - v') (w - w') := by
  rintro ⟨z, m, rfl, k⟩ ⟨z', m', rfl, k'⟩
  exact ⟨z - z', fun q => sub_mem (m q) (m' q), map_sub .., by simpa only [Pi.sub_apply, mul_sub, LinearMap.map_sub] using! k.sub k'⟩

theorem Has.smul (x : Y.flat.C) : Has L ξ Q σ v w → Has L ξ Q σ (MulOpposite.op x • v) (MulOpposite.op (regroup⁻¹ • x) • w) := by
  rintro ⟨z, m, rfl, k⟩
  obtain ⟨x, rfl⟩ := mk₃_surjective x
  refine ⟨_, fun q => Submodule.smul_mem _ (MulOpposite.op (regroup⁻¹ • x q)) (m q), (op_vec Y pos x z).symm, ?_⟩
  rw [LinearMap.map_smul, smul_mk₃]
  simpa only [mul_assoc] using! k.smul (regroup⁻¹ • x ·)

theorem Sends.eq_act {w' : L.mod.obj c} {s} (m : s ∈ Y.flat.all.sec ↑(c - b)) (big : X.IsBig H) (steady : IsSteady M h) (seed : IsSeed M (κ Y pos) ξ) :
    Sends L ξ v w → Sends L ξ (Y.flat.fn s • v) w' → w' = act L b c (ev (Y.flat.fn s)) w := by
  rintro ⟨U, Q, σ, near, narrow, z, mem, rfl, k⟩ ⟨U', Q', σ', near', narrow', z', mem', e, k'⟩
  obtain ⟨x, ex⟩ := mk₃_surjective (Y.flat.fn s)
  obtain ⟨⟨u, eu, mu, iu⟩, u', eu', mu', iu'⟩ := And.intro (narrow.exists b) (narrow'.exists c)
  obtain ⟨D, convex, le⟩ := exists_convex_ge (c - b)
  have wide : ev (Y.flat.fn s) ∈ Y.wideSec ↑(c - b) := fn_toEven (s := s) ▸ fn_mem_wideSec (toEven_mem m)
  obtain ⟨t, et⟩ := mk₃_surjective (u'.1 * ev (Y.flat.fn s) * u⁻¹.1)
  rw [← ex, smul_vec] at e
  have null := (IsTame.isNull e.symm ((IsTame.of near mem).mul (Y.flat.sec_le le m) convex ex) (.of near' mem')).ev σ'
  replace k' := (k'.congr (z' := fun q => ev (σ' q * ev (x q)) * z q) (null.congr fun _ => by simp only [map_mul, Pi.sub_apply, mul_sub, mul_assoc])).same (y := t * σ) <| by
    rw [RingHom.map_mul, et, eu, u.inv_mul_cancel_right, ← eu', ← ex]; exact (congrArg _ (move_mk₃ _ x)).trans (mk₃.map_mul ..).symm
  simp only [Pi.mul_apply, map_mul, mul_assoc] at k'
  have all := Y.wide.mul_mem_sub iu (Y.wide.mul_mem_sub wide mu')
  have := congrArg (act L c c u'⁻¹.1) (k.eq_act big steady seed (et ▸ all) k')
  rwa [eu', act_act L mu' iu', u'.inv_mul, act_one, et, eu, act_act L mu all, u.inv_mul_cancel_right, act_act L (Y.wide.mul_mem_sub wide mu') iu', u'.inv_mul_cancel_left] at this

theorem gives_comb {n} {N : I → Set Y.Fn} [∀ q, Fintype (N q)] {y : I → Y.Fn} (null : Tendsto (‖y ·‖) tripleUltrafilter (𝓝 0)) {β : ∀ q, N q → Y.Ring}
    (m : ∀ q a, β q a ∈ Y.all.sec ↑(b - h)) (e : ∀ q (a : N q), y q ∣ σ q * a - Y.fn (β q a)) (x : ∀ q, N q → Y.C) :
    Gives L n ξ b (fun q => ev (σ q) * comb (fun a : N q => ev a.1) (x q)) (L.lim b fun q => comb (fun a => mul M h b (β q a) (ξ q)) (x q)) := by
  choose w e using e
  refine ⟨fun q => comb (fun a => (ev (Y.fn (β q a)), mul M h b (β q a) (ξ q))) (x q),
    fun q => Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, m q a⟩, rfl⟩),
    (IsNull.of_small null fun q => comb (ev <| w q ·) (x q)).congr fun q => ?_, congrArg _ (funext fun _ => Prod.snd_sum)⟩
  simp only [comb_apply, Prod.fst_sum, Prod.smul_fst, smul_eq, Finset.mul_sum, ← mul_assoc, ← map_mul, ← e, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem span_ev (N : Set Y.Fn) [Fintype N] : span Y.Cᵐᵒᵖ (ev '' N) = (comb fun a : N => ev a.1).range := by rw [range_comb, Set.image_eq_range]

variable (L ξ) in
theorem exists_has (near : X.Near U Q) (l : U ≤ (b - h).1) : ∃ R σ, X.Near U R ∧ IsNarrow Y σ ∧ ∀ v ∈ pads Y pos Q, ∃ w : L.mod.obj b, Has L ξ R σ v w := by
  obtain small | big := le_or_gt (X.vol U) 0
  · refine ⟨Q, 1, near, .one, fun v m => ⟨0, ?_⟩⟩
    rw [show v = 0 from saturated_bot Y pos ((Rk_pads Y pos near).trans (ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos pos.le small))) m]
    exact .zero
  obtain ⟨R, σ, near', lim, unit, y, null, k⟩ := exists_clears Y near.1 big
  refine ⟨R, σ, near', ⟨lim, unit⟩, fun v m => ?_⟩
  obtain ⟨z, mem, eq⟩ := pads_le Y pos near near' le_rfl m
  have _ (q) := ((finite_pad Y R q).image od).fintype
  choose β mβ e using fun q (a : od '' pad Y R q) => k q a a.2
  choose x ex using fun q => (span_ev _).le (mem q)
  obtain ⟨u, eu, mu, iu⟩ := IsNarrow.exists ⟨lim, unit⟩ b
  have := gives_comb (L := L) (ξ := ξ) (n := κ Y pos) null (fun q a => Y.sec_le l (mβ q a)) e x
  simp only [ex] at this
  generalize L.lim b _ = w at this
  exact ⟨act L b b u⁻¹.1 w, z, mem, eq, by rwa [eu, act_act L iu mu, u.mul_inv, act_one]⟩

variable (L ξ) in
theorem exists_has₂ (l : U ≤ (b - h).1) : v ∈ core Y pos U → v' ∈ core Y pos U →
    ∃ U Q σ, X.Near U Q ∧ IsNarrow Y σ ∧ (∃ w : L.mod.obj b, Has L ξ Q σ v w) ∧ ∃ w : L.mod.obj b, Has L ξ Q σ v' w := by
  have key {V Q} (near : X.Near V Q) (k : V ≤ U) {v v'} (m : v ∈ pads Y pos Q) (m' : v' ∈ pads Y pos Q) :
      ∃ U Q σ, X.Near U Q ∧ IsNarrow Y σ ∧ (∃ w : L.mod.obj b, Has L ξ Q σ v w) ∧ ∃ w : L.mod.obj b, Has L ξ Q σ v' w :=
    let ⟨R, σ, a, b, c⟩ := exists_has L ξ (pos := pos) near (k.trans l); ⟨_, R, σ, a, b, c v m, c v' m'⟩
  rintro (rfl | ⟨_, _, a, k, m⟩) (rfl | ⟨_, _, b, k', m'⟩)
  exacts [⟨0, 0, 1, .zero, .one, ⟨0, .zero⟩, 0, .zero⟩, key b k' (zero_mem _) m', key a k m (zero_mem _),
    key (a.sup b) (sup_le k k') (pads_le Y pos a (a.sup b) le_sup_left m) (pads_le Y pos b (a.sup b) le_sup_right m')]

variable (L) (big : X.IsBig H) (steady : IsSteady M h) (seed : IsSeed M (κ Y pos) ξ)
include big steady seed

variable {L} in
theorem Sends.unique (k : Sends L ξ v w) (l : Sends L ξ v w') : w' = w := by
  have := k.eq_act (w' := w') (Y.flat.all.one_mem_sub b) big steady seed (by rwa [RingHom.map_one, one_smul])
  rwa [RingHom.map_one, RingHom.map_one, act_one] at this

theorem exists_row (a : Deg H) : ∃ φ : rows Y pos a →ₗ[Y.flat.Cᵐᵒᵖ] (spread L.mod).obj (a + h), ∀ v : rows Y pos a, v.1 ∈ core Y pos a → Sends L ξ v.1 (unspread L.mod _ (φ v)) := by
  have two (v v' : core Y pos a) := exists_has₂ L ξ (b := a + h) (U := a) (by rw [add_sub_cancel_right]) v.2 v'.2
  have one (v : core Y pos a) : ∃ w : (spread L.mod).obj (a + h), Sends L ξ v.1 (unspread L.mod _ w) := let ⟨U, Q, σ, a, b, ⟨w, c⟩, _⟩ := two v v; ⟨w, U, Q, σ, a, b, c⟩
  choose f spec using one
  have same {v : core Y pos a} {w} (k : Sends L ξ v.1 w) := k.unique big steady seed (spec v)
  have := Fact.mk (exists_convex_ge a)
  have := (L.isPlain fun _ => steady.plain.isOver).spread.space (a + h)
  have sub (v v') : f (v - v') = f v - f v' := (unspread L.mod (a + h)).injective <| by
    obtain ⟨U, Q, σ, a, b, ⟨w, k⟩, w', k'⟩ := two v v'
    rw [map_sub, same ⟨U, Q, σ, a, b, k⟩, same ⟨U, Q, σ, a, b, k'⟩, same (v := v - v') ⟨U, Q, σ, a, b, k.sub k'⟩]
  have smul (x : Y.flat.C) (v) : f (MulOpposite.op x • v) = MulOpposite.op x • f v := (unspread L.mod (a + h)).injective <| by
    obtain ⟨U, Q, σ, a, b, k⟩ := spec v
    rw [unspread_smul, same (v := MulOpposite.op x • v) ⟨U, Q, σ, a, b, k.smul x⟩]
  obtain ⟨g, e⟩ := exists_extension (Submodule.inclusion_injective (show core Y pos a ≤ rows Y pos a from Rk.le_closure _)) f sub smul
  exact ⟨g, fun v m => (show g v = f ⟨v, m⟩ from e ⟨v, m⟩) ▸ spec ⟨v, m⟩⟩

theorem exists_hom : ∃ φ : module Y pos H ⟶ (spread L.mod).twist h, ∀ (a : Deg H) (v : rows Y pos a), v.1 ∈ core Y pos a → Sends L ξ v.1 (unspread L.mod (a + h) (φ.app a v)) := by
  choose φ spec using exists_row L big steady seed
  refine ⟨⟨fun a => CategoryTheory.ConcreteCategory.ofHom (C := ModuleCat _) (φ a), fun a b x => ?_⟩, spec⟩
  obtain ⟨s, m, e⟩ := exists_part a b x
  have := (L.isPlain fun _ => steady.plain.isOver).spread.space (b + h)
  have up := mem_shift m h
  have key := eq_zero_of_null (X := ⊤) (Y := (core Y pos a).comap (rows Y pos a).subtype) ((Rk.top_comap_subtype ..).trans (Rk.closure_self _))
    (f := φ b ∘ₗ (mul (module Y pos H) a b s).hom - (mul (spread L.mod) (a + h) (b + h) s).hom ∘ₗ φ a) fun v k => sub_eq_zero.2 <| (unspread L.mod (b + h)).injective <| by
    have l := spec b (mul (module Y pos H) a b s v)
    rw [mul_module m] at l
    refine ((spec a v k).eq_act up big steady seed (l (sub_add_cancel b.1 a.1 ▸ smul_mem_core m k))).trans (.trans ?_ (unspread_mul _ up _).symm)
    rw [← fn_toEven]
    exact Subtype.ext ((act_val L (fn_mem_wideSec (toEven_mem up)) _).trans (L.mul_apply (toEven_mem up) _).symm)
  rw [Over.mul.eq_def (spread L.mod), add_sub_add_right_eq_sub] at key
  rw [e (module Y pos H), e ((spread L.mod).twist h)]
  exact ModuleCat.hom_ext (LinearMap.ext fun v => sub_eq_zero.1 (key (x := v) trivial))

end FormsAsCovers.Summit.Free
