import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.PolarisationEnds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.Continuity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.ExactTest

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.ExactTestTheory

open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport
open Grand.Limit (Divisors IsConvex majorant units)
open FormsAsCovers.Tests (Cox Sheaves)
open FormsAsCovers.Near.Copy (whole)
open Fibres (derive polars)
open FormsAsCovers.Summit.Near (hilbertOf)
open FormsAsCovers.Summit.Exact (Class modelConstantsCost point Pulls)
open Robustness.Hodge (thinOf)

variable {P Q I : Type} [Divisors P] [Divisors Q] {d m : ℕ} [NeZero d] {X : Summit.Model Q d}

section

variable {Y : X.Over} {H : (convex Q).Convex} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {h : Deg H} {E : (Y.all.axes H).Mod R} {Z : Set (Q → ℝ)}

variable (h E Z) in
structure Stage where
  T : Sheaves Q
  fit : Summit.Exact.Fit (modelConstantsCost d) T
  nef {u} : u ∈ T.Nef ↔ IsConvex u ∧ u ∈ Deg H
  div : T.Div = Deg H
  polar : T.H = h
  const : T.C = Cox.const d 0
  χ : T.Ob → ℝ
  test : T.IsTest (fun _ => True) 1 χ
  ob : T.Ob
  chi : hilbertOf H χ ob = E.obj.chi
  mass : T.mass ob = size h E
  lies {G : Deg H} : G.1 ∈ Z → 0 ≤ G.1 → T.LiesOn G ob
  cone {G : Deg H} : 0 ≤ G.1 → Dom (Y.all.rich H) ((1 : ℝ) • h) G → T.mass (T.cone G ob) ≤ cost d 1 * loss h G (Y.all.of G 1) E

theorem nonempty_stage (am : IsAmple (Y.all.rich H) h) (big : majorant ∈ Deg H) (k : Belongs Z E) : Nonempty (Stage h E Z) := by
  let K : Cox am.axes Q := { Y.all.cox H with
    toAmple := am.rich.toAmple
    apart e i := Hall.Angles.Ordinary.pow_mem_of_noZero (am.axes.central i) (Same.right (𝔸 := Y.all.axes H) i) ((Y.all.cox H).apart e) }
  have reg : Tests.RegularFrom am.axes 0 := fun n _ => am.rich.good (nsmul_mem am.nef n)
  have pos : 0 ≤ majorant (P := Q) := fun p => (Grand.Limit.majorant_pos p).le
  have res {G : Deg H} (p : 0 ≤ G.1) : size h (Tests.Mods.res (K.form G) ((switch am.axes).obj E)) = loss h G (Y.all.of G 1) E := by
    rw [Robustness.Hodge.size_res, loss_switch, Cox.form_g]; exact congrArg (loss h G · E) (ite_eq_left p)
  have norm (M : am.axes.Mod R) : ‖M‖ = size h M := (size_polar M).symm
  have thick : FormsAsCovers.Near.ThickOn K ⟨_, big⟩ ((switch am.axes).obj E) := by
    exact (k.along (g := ⟨_, big⟩) am.nef pos).congr' (eventually_mem_nhdsWithin.mono fun δ (p : 0 < δ) => ((norm _).trans (res (G := δ • ⟨_, big⟩) (smul_nonneg p.le pos))).symm)
  have test := K.isTest_chi (R := R) reg fun _ => True
  refine ⟨FormsAsCovers.Near.thickSheaves R K reg ⟨_, big⟩, (Summit.Exact.exists_fit_thickSheaves d 0).choose_spec _ _ _ _ pos fun g => ?_, Y.all.mem_nef H, Fibres.div_theory H Y, rfl, rfl,
    fun M => (Cox.IsomorphismClass.out M.1).obj.chi 0, ⟨fun _ _ _ e => test.1 e, zero_le_one, fun {M} => test.le (M := M.1)⟩, FormsAsCovers.Near.thickObject reg thick,
    funext fun g => ?_, (FormsAsCovers.Near.mass_thickObject _).trans ((norm _).trans (size_switch _)),
    fun {G} m p => ⟨1, K.killed_ob_iff.2 ⟨G, p, le_sup_of_le_left (by simpa using! le_rfl), Hecke.kills_switch ((belongs_iff.1 k).2 G m)⟩⟩, fun {G} p dom => ?_⟩
  · obtain ⟨U, c, le⟩ := Summit.Model.exists_convex_ge g
    exact (Divisors.exists_le c).imp fun M h p => (le p).trans (le_of_abs_le (h p))
  · change ((Cox.ob ((switch am.axes).obj E)).twist (K.deg (K.ord g))).out.obj.chi 0 = _
    rw [K.deg_ord, Cox.twist_isoClass, (GenericFibreTheory.Test.additive_chi 0).iso (Cox.outIso _), Frame.chi_shift, zero_add]
    change ((Same.large _ _ am.axes).obj E.obj).chi g = _
    have := funext (Same.homologyLength_large_obj (𝔸' := am.axes) E.obj g)
    unfold Large.chi; rw [this]
  change ((Cox.ob ((switch am.axes).obj E)).cone (K.form (K.deg (K.ord G)))).mass ≤ _
  rw [K.deg_ord, Cox.cone_isoClass, Cox.twist_isoClass, Cox.mass_isoClass, norm, ← res p, Cox.form_g]
  exact size_tw (A := am.rich) am.nef dom.neg _

theorem eventually_stage {Φ : Sheaves Q → Prop} (k : ∀ᶠ T in (whole Q).rich, Φ T) : ∀ᶠ H in polars Q, ∀ T : Sheaves Q, (∀ {u}, u ∈ T.Nef ↔ IsConvex u ∧ u ∈ Deg H) → Φ T := by
  obtain ⟨s, sub, count, k⟩ := Tests.Space.exists_countable_of_eventually_rich k
  filter_upwards [(eventually_countable_ball count).2 fun _ m => Fibres.polars_mem (Tests.Space.mem_div (Y := convex Q) (sub m))] with G all T nef
  exact k _ fun u i => nef.2 ⟨sub i, all u i⟩

variable (H Z) in
def Has (u : Q → ℝ) : Prop := ∃ G : Deg H, G.1 ∈ Z ∧ 0 ≤ G.1 ∧ ∃ c ≥ (0 : ℝ), G.1 ≤ c • u⁺

theorem Stage.liesOn (S : Stage h E Z) {u} : Has H Z u → S.T.LiesOn u S.ob ∧ S.T.LiesOn u⁺ S.ob := fun ⟨_, m, p, c, z, l⟩ =>
  ⟨(S.lies m p).of_le _ (fun y k => (l y).trans_eq (congrArg (c * ·) (posPart_eq_self.2 (posPart_pos_iff.1 (pos_of_mul_pos_right (k.trans_le (l y)) z)).le))) z,
    (S.lies m p).of_le _ (fun y _ => l y) z⟩

theorem Stage.op (S : Stage h E Z) (θ) : derive H (Cox.const d 0) θ E.obj.chi 0 = S.T.op θ S.χ S.ob := by rw [← S.chi, ← S.const, Layers.derive_apply S.div]

end

variable {H : (convex Q).Convex} {l : Filter I} {p : I → Deg H} {N : I → ℝ} {𝒵 : I → Set (Q → ℝ)} {θ θ' : ℕ → Tests.Poly Q} {a b : ℝ}

variable (X l p N 𝒵) in
def AreLinear (θ : ℕ → Tests.Poly Q) (a : ℝ) : Prop := ∃ B, ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ᶠ i in l, 0 < N i ∧ ∀ ⦃Y : X.Over⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R]
  ⦃E : (Y.all.axes H).Mod R⦄, Belongs (𝒵 i) E → ∀ᶠ j in atTop, |derive H (Cox.const d 0) (θ j) E.obj.chi 0| ≤ (a * size (p i) E + B * thinOf (p i) x E) / N i

theorem AreLinear.sub : AreLinear X l p N 𝒵 θ a → AreLinear X l p N 𝒵 θ' b → AreLinear X l p N 𝒵 (θ - θ') (a + b) := fun ⟨B, h⟩ ⟨C, k⟩ =>
  ⟨B + C, fun x m => ((h x m).and (k x m)).mono fun i h => ⟨h.1.1, fun Y R _ _ _ E e => ((h.1.2 e).and (h.2.2 e)).mono fun j h => by
    rw [Pi.sub_apply, map_sub]; exact (abs_sub _ _).trans ((add_le_add h.1 h.2).trans_eq (by ring))⟩⟩

theorem AreLinear.hasDeep (h : AreLinear X l p N 𝒵 θ a) {t : Test H} (k : ∀ F c, (∀ᶠ j in atTop, |derive H (Cox.const d 0) (θ j) F 0| ≤ c) → |t F| ≤ c) :
    HasDeep X l p 𝒵 (N · • t) a := fun _ _ _ lim _ _ _ _ _ deep mem _ z => by
  obtain ⟨B, h⟩ := h
  obtain ⟨ε, z, lt⟩ := exists_pos_mul_lt z |B|
  obtain ⟨x, thin, m⟩ := ((deep.thin z).and (Ioc_mem_nhdsGT one_half_pos)).exists
  filter_upwards [lim.eventually (h x m), mem, thin] with i h e thin
  rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h.1]
  exact ((le_div_iff₀' h.1).1 (k _ _ (h.2 e))).trans (add_le_add le_rfl ((mul_le_mul (le_abs_self B) thin (thin_nonneg ..) (abs_nonneg B)).trans lt.le))

variable {ζ : Class P} {z V : P → ℝ} {U Z : P × ℝ → ℝ} {σ : Q → P × ℝ} {B R : ℝ}

theorem eventually_pole (valid : (ζ.pull (σ · |>.1)).IsValid m) (div : (fun y => V (σ y).1) ∈ (whole Q).Div) (unit : (σ · |>.2) ∈ units Q) : ∀ᶠ H in polars Q,
    ∀ (X : Summit.Model Q d) {I : Type} {l : Filter I} {p : I → Deg H} {N 𝒵}, (∀ᶠ i in l, 0 < N i ∧ IsAmple (X.self.all.rich H) (p i) ∧
      Has H (𝒵 i) (-(σ · |>.2))) → AreLinear X l p N 𝒵 ((ζ.pull (σ · |>.1)).poly (point (V ∘ Prod.fst) Prod.snd ∘ σ)) 0 := by
  have : ∀ᶠ T in (whole Q).rich, ∀ j, T.Null (-(σ · |>.2)) ((ζ.pull (σ · |>.1)).poly (point (fun y => V (σ y).1) (σ · |>.2)) j) :=
    eventually_countable_forall.2 fun j => Tests.Space.eventually_null (multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun t i => Ideal.mul_mem_right _ _ <|
      Layers.null_of_zero ((valid j t i).first (Summit.Exact.point_div div unit) le_sup_right) fun p q => by
        simp [Summit.Exact.Term.first, point, (neg_pos.1 q).le, show 0 ≤ t.e p from (valid j t i).nonneg p])) (Tests.Space.mem_div (Y := whole Q) (Divisors.unit_mem (neg_mem unit)))
  filter_upwards [eventually_stage this, Fibres.polars_mem (Tests.Space.mem_div (Y := convex Q) Divisors.majorant_mem)] with H h big X I l p N 𝒵 k
  refine ⟨0, fun x _ => k.mono fun i ⟨pos, am, has⟩ => ⟨pos, fun Y R _ _ _ E b => .of_forall fun j => ?_⟩⟩
  obtain ⟨S⟩ := nonempty_stage (Y := Y) am big b
  have := h S.T S.nef j (S.test.mono (by simp)) (S.liesOn has).1
  exact (congrArg abs ((S.op _).trans this)).trans_le (by simp)

def strict (z V : P → ℝ) (j : ℕ) (x : P × ℝ) : ℝ := min (V x.1 - x.2) (V x.1 - j * z x.1)

theorem eventually_wall (walled : ζ.IsSmallOnWall z V U Z (modelConstantsCost d) m B) (s : Pulls σ) (cU : IsConvex U) (cZ : IsConvex Z) (dom : (whole _).Dominates Z (point (V ∘ Prod.fst) Prod.snd))
    (dV : (fun y => V (σ y).1) ∈ (convex Q).Div) (dz : (fun y => z (σ y).1) ∈ (convex Q).Div)
    {j : ℕ} (j1 : 1 ≤ j) (R1 : 1 ≤ R) : ∀ᶠ H in polars Q, ∀ (X : Summit.Model Q d) {I : Type} {l : Filter I} {p : I → Deg H} {N 𝒵}, Tendsto N l atTop →
      (∀ᶠ i in l, IsAmple (X.self.all.rich H) (p i) ∧ IsConvex (R • (p i).1 - U ∘ σ) ∧ IsConvex ((p i).1 - N i • Z ∘ σ) ∧
        Has H (𝒵 i) (σ · |>.2) ∧ Has H (𝒵 i) (strict z V j ∘ σ)) →
      AreLinear X l p N 𝒵 ((ζ.pull (σ · |>.1)).poly (point (V ∘ Prod.fst) Prod.snd ∘ σ)) (B * R ^ (m + 1) * Real.exp (-j / 4)) := by
  obtain ⟨c, ⟨c0, -⟩, A, N₀, h⟩ := walled j j1 R R1
  have mem {u} (c : IsConvex u) := Fibres.polars_mem (Tests.Space.mem_div (Y := convex Q) c)
  have du : (σ · |>.2) ∈ (convex Q).Div := Tests.Space.mem_div (Y := convex Q) (s (u := Prod.snd) (by simpa using Line.isConvex_snd (P := P) 1))
  have dw : strict z V j ∘ σ ∈ (convex Q).Div := Tests.Space.inf_div (sub_mem dV du) (sub_mem dV (Submodule.smul_mem _ (j : ℝ) dz))
  replace du := Tests.Space.sup_div du (zero_mem _); replace dw := Tests.Space.sup_div dw (zero_mem _)
  filter_upwards [eventually_stage (h Q σ s), mem Divisors.majorant_mem, mem (s cU), mem (s cZ), mem (s dom.1), Fibres.polars_mem du, Fibres.polars_mem dw,
    Fibres.polars_mem (Tests.Space.inf_div du dw)] with H h big mU mZ mD du dw inf X I l p N 𝒵 top k
  have := cost_twist_constant_pos d 1
  refine ⟨|A| * (cost d 1 * (1 + cost d 1)), fun x mx => ?_⟩
  filter_upwards [k, top.eventually_gt_atTop 0, top.eventually_ge_atTop N₀, top.eventually_ge_atTop (c / x)] with i ⟨am, u, v, o, o'⟩ N0 late far
  refine ⟨N0, fun Y W _ _ _ E b => ?_⟩
  replace am : IsAmple (Y.all.rich H) (p i) := am
  obtain ⟨S⟩ := nonempty_stage am big b
  let D : Deg H := c • ⟨point (V ∘ Prod.fst) Prod.snd ∘ σ, (add_mem_cancel_left mZ).1 mD⟩
  have D0 : 0 ≤ D.1 := smul_nonneg c0.le fun _ => le_sup_right
  have small : Dom (Y.all.rich H) (x • p i) D := by
    have key {w} (k : IsConvex w) := ((v.const_mul mx.1.le).add ((s cZ).const_mul (sub_nonneg.2 ((div_le_iff₀ mx.1).1 far)))).add ((s k).const_mul c0.le)
    exact ⟨(key dom.1).congr fun _ => by dsimp [D]; ring, (key dom.2).congr fun _ => by dsimp [D]; ring⟩
  have cone := (S.cone D0 (small.of_le am.nef (by linarith only [mx.2]))).trans (mul_le_mul_of_nonneg_left ((loss_le_thin (U := injective Y H) ⟨_, 1, Y.all.one D0, isUnit_one, rfl⟩
    (Tests.Filtration.of_mem ..)).trans (Robustness.Hodge.thin_le_thinOf (θ := x) am.nef small mx.2 E)) this.le)
  refine (h S.T S.nef S.fit (S.polar ▸ S.nef.2 ⟨u, sub_mem (R • p i).2 mU⟩) _ late (S.polar ▸ S.nef.2 ⟨v, sub_mem (p i).2 (Submodule.smul_mem _ _ mZ)⟩)).mono fun n h => ?_
  rw [le_div_iff₀' N0, S.op, ← S.mass]
  refine (h _ S.test _ (((S.liesOn o).2.inf (S.liesOn o').2 ⟨S.div.ge du, le_sup_right⟩ ⟨S.div.ge dw, le_sup_right⟩ (S.div.ge inf)).of_le _
    (fun y => by simp only [Pi.inf_apply, posPart_def, Pi.sup_apply, Pi.zero_apply, Function.comp, strict, Summit.Exact.wall]; grind) zero_le_one)).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul (le_abs_self A) cone (S.T.mass_nonneg _) (abs_nonneg A)).trans_eq (by ring)

end FormsAsCovers.Summit.Robustness.ExactTestTheory
