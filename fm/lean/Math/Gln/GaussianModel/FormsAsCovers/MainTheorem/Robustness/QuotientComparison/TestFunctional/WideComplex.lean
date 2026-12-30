import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.DirectImageCommutes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.NoCommonZero
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.EvenSites

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Link.Wide
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset Ranks Fibres Grand.GradedComplexes GenericFibreTheory.Rational Generic
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Filtration (of_mem)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso isoClass_out outIso)
open FormsAsCovers.Tests.Mods (Avoids)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Shear (tw)
open Period.Local (euler euler_ob_eq_chi)
open MvPolynomial (supported rename)
open Infinity.True.Finite (isClosed_thick)
variable {P A R : Type} [Divisors P] [Ring A] {d : ℕ} {X : Summit.Model P d} (Y : X.Over) (F : Tests.Filtration (convex P) d A) (H : (convex P).Convex) [Ring R] [BigLength R]

def units : Set (F.Alg H) := {x | ∃ (g : Deg H) (s : A), s ∈ F.sec g ∧ IsUnit s ∧ F.of g s = x}

variable {H} in
def kindOf (𝒵 𝒱 : Set (Deg H)) : Kind (F.deg H) := ⟨units F H, (F.cox H).form '' 𝒵, (F.cox H).form '' 𝒱⟩

theorem exists_central {U} (c : IsConvex U) : ∃ z : Subring.center Y.flat.Fn, z.1 ∈ Y.wide.sec U ∧ IsUnit z.1 :=
  let ⟨z, m, u⟩ := Y.exists_central c; ⟨Summit.Model.Over.steadyCenter z, Summit.Model.Over.steady_mem m, u.map _⟩

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Summit.Model Summit.Model.Over in
theorem hasSwaps : Labels.Koszul.HasSwaps Y.wide := fun γ s => by
  have mem (c : Y.flat.C) : emb _ Y.flat.Fn c ∈ Y.wide.sec 0 := by
    obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
    exact (open Summit.Free in fn_const (Y := Y.flat) c) ▸ fn_mem_wideSec (Y.flat.const_mem_sec c)
  obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := Y.flat.C) γ ∅ (fun _ => s) Set.countable_empty (by simp)
  have i : emb _ Y.flat.Fn θ.1 * emb _ _ θ⁻¹.1 = 1 := by rw [← map_mul, θ.mul_inv, map_one]
  exact ⟨_, mem θ, _, mem θ⁻¹.1, i, (congrArg (· * _) (e 0)).trans ((mul_assoc ..).trans ((congrArg _ i).trans (mul_one _)))⟩

open GaussianFoundations.Laurent in
def wideNarrow : Thick.Narrow (Y.wide.deg H) (Y.wide.axes H).h :=
  Thick.narrow H (hasSwaps Y) (fun p q => Apart.commute ⟨_, p, q⟩) fun u => let ⟨_, h⟩ := exists_central Y u; ⟨_, h⟩

open GaussianFoundations.Laurent in
def moves : Rate.Moves (Y.wide.deg H) .univ := (Transport.Frame.nonempty_moves (hasSwaps Y) (fun p q => Apart.commute ⟨_, p, q⟩) (fun _ _ => mul_eq_one_symm) H).some

class HasNarrow : Prop where
  central {U} : IsConvex U → ∃ z : Subring.center A, z.1 ∈ F.sec U ∧ IsUnit z.1
  out [F.IsWhole] (H : (convex P).Convex) : ∃ N : Thick.Narrow (F.deg H) (F.axes H).h, ∀ δ, N.sec δ = F.of (δ • polar H) '' {s | s ∈ F.sec ↑(δ • polar H) ∧ IsUnit s}

instance : HasNarrow Y.wide := ⟨exists_central Y, fun H => ⟨wideNarrow Y H, fun _ => rfl⟩⟩

variable [F.IsWhole] [HasNarrow F]

def narrow : Thick.Narrow (F.deg H) (F.axes H).h := by
  refine ⟨fun δ => F.of (δ • polar H) '' {s | s ∈ F.sec ↑(δ • polar H) ∧ IsUnit s}, ?_, ?_, ?_, ?_⟩ <;> obtain ⟨N, e⟩ := HasNarrow.out (F := F) H <;> simp only [← e]
  exacts [N.mem, N.nonempty, N.mul, N.fresh]

variable {Y F H} {h g z : Deg H} {E : (F.axes H).Mod R} {𝒵 𝒱 : Set (Deg H)}

theorem thin_wide (am : IsAmple (F.rich H) h) (t : Tendsto (fun θ : ℝ => thin (units F H) h (θ • h) E) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun θ : ℝ => thin (units F H) h (θ • polar H) E) (𝓝[>] 0) (𝓝 0) := by
  refine (Far.Line.NarrowSectionsNearlyInvertibleOn.of_tendsto am ?_ (fun g n => ?_) t).tendsto_thin h _
  · rintro _ ⟨g, s, m, u, rfl⟩ _ ⟨g', s', m', u', rfl⟩
    exact ⟨g + g', _, F.mul m m', u.mul u', Tests.Filtration.of_mul m m' rfl⟩
  obtain ⟨z, m, u⟩ := HasNarrow.central (F := F) (U := g.1) n
  exact ⟨_, ⟨g, _, m, u, rfl⟩, Tests.Filtration.of_mem ..⟩

theorem isThickCx (am : IsAmple (F.rich H) h) (k : Tendsto (fun θ : ℝ => thin (units F H) h (θ • h) E) (𝓝[>] 0) (𝓝 0)) : (narrow F H).IsThickComplex E := by
  refine fun j a => .of_forall fun t => ?_
  generalize a + _ = a
  obtain ⟨K, pos, da, dH⟩ := ((eventually_gt_atTop 0).and ((am.eventually a).and (am.eventually (polar H)))).exists
  have key {ε : ℝ} (p : 0 < ε) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ s ∈ (narrow F H).sec δ, ∀ x ∈ Set.Icc 0 δ, ∀ b c, b = a - x • polar H → c = b + δ • polar H →
      isoError ((Language.Thick.coh j E).act b c s) ≤ ε := by
    have := cost_twist_constant_pos d (K + K)
    filter_upwards [((thin_wide am k).const_mul (cost d (K + K))).eventually_le_const (show _ < ε by simpa), Ioc_mem_nhdsGT one_pos] with δ l o
    rintro _ ⟨s, m, rfl⟩ x i _ _ rfl rfl
    grw [isoError_le_lossAt, cost_lossAt_le_const_mul_loss (K := K + K) am.nef (da.add ((smul_smul x K h ▸ dH.smul i.1).of_le am.nef (mul_le_of_le_one_left pos.le (i.2.trans o.2))).neg).congr,
      loss_le_thin (U := units F H) ⟨_, _, m.1, m.2, rfl⟩ (Tests.Filtration.of_mem ..), l]
  refine ⟨fun ε p => ?_, fun ε p => ?_⟩ <;> filter_upwards [key p, self_mem_nhdsWithin] with δ k (p : 0 < δ) s m
  · linarith [(isoError_eq _).ge.trans (k s m 0 ⟨le_rfl, p.le⟩ a (a + δ • (F.axes H).h) (by simp) rfl), rank_le_tgt ((Language.Thick.coh j E).act a (a + δ • (F.axes H).h) s)]
  · linarith [(isoError_eq _).ge.trans (k s m δ ⟨p.le, le_rfl⟩ (a - δ • (F.axes H).h) a rfl (sub_add_cancel ..).symm),
      rank_le_src ((Language.Thick.coh j E).act (a - δ • (F.axes H).h) a s)]

variable (F H) in
structure Into (Y₀ : X.Over) where
  ring : Y₀.Ring →+* A
  mem {g : Deg H} {s} : s ∈ Y₀.all.sec g → ring s ∈ F.sec g
  proper : (⟨.id _, ring, mem⟩ : Y₀.all.Map F H H).IsProper

namespace Into

variable (Y H) in
abbrev old : Into Y.wide H Y := ⟨Y.steady, Summit.Model.Over.steady_mem, Y.isProper_constantSectionMap H⟩

variable (Y H) in
abbrev flat : Into Y.wide H Y.flat := ⟨Y.flat.fn, Summit.Model.Over.fn_mem_wideSec, Y.isProper_flat H⟩

variable {Y₀ : X.Over} (e : Into F H Y₀) (E)

abbrev map : Y₀.all.Map F H H := ⟨.id _, e.ring, e.mem⟩

abbrev cx : (Y₀.all.axes H).Mod R := Far.Line.direct e.proper.axes E

theorem eulerChar_wideDirectImage : (e.cx E).obj.chi = E.obj.chi := funext fun _ => Far.Line.chi_direct ..

theorem map_form (g) : e.map.alg ((Y₀.all.cox H).form g).x = ((F.cox H).form g).x := by
  by_cases p : 0 ≤ g.1
  · exact (congrArg _ (ite_eq_left p)).trans ((e.map.alg_of (g := g) (Y₀.all.one p)).trans ((congrArg _ (map_one _)).trans (ite_eq_left p).symm))
  exact ((congrArg _ (ite_eq_right p)).trans (map_zero _)).trans (ite_eq_right p).symm

theorem lossAt_wideDirectImage (a) {x} (k : x ∈ Y₀.all.deg H g) : lossAt a (a + g) x (e.cx E) = lossAt a (a + g) (e.map.alg x) E := Far.Line.lossAt_direct _ (by rwa [add_sub_cancel_left]) E

theorem size_wideDirectImage : size h (e.cx E) = size h E := by simp only [size_eq_sum, Far.Line.row_direct]; rfl

theorem thin_wideDirectImage_le : thin (injective Y₀ H) h g (e.cx E) ≤ thin (units F H) h g E := by
  refine thin_le_of (thin_nonneg ..) ?_
  rintro _ ⟨g, s, k, unit, rfl⟩ o
  refine le_of_eq_of_le ?_ (loss_le_thin (U := units F H) ⟨g, _, e.mem k, unit.map _, (e.map.alg_of k).symm⟩ (e.map.alg_mem _ _ o))
  simp only [loss_eq_sum, e.lossAt_wideDirectImage E _ o]

theorem gauge_wideDirectImage_le (θ) : (kindOf Y₀.all 𝒵 𝒱).gauge h θ (e.cx E) ≤ (kindOf F 𝒵 𝒱).gauge h θ E := add_le_add (e.thin_wideDirectImage_le E) (congrArg _ (e.size_wideDirectImage E)).le

variable {E}

theorem isIso_section_wideDirectImage (k : IsIso (Shear.sec ((F.cox H).form z).cen z E)) : IsIso (Shear.sec ((Y₀.all.cox H).form z).cen z (e.cx E)) :=
  isIso_sec.2 fun a => (e.lossAt_wideDirectImage E a ((Y₀.all.cox H).form z).mem).trans_le (by rw [e.map_form]; exact isIso_sec.1 k _)

theorem kills_wideDirectImage : Kills ((F.cox H).form g) (𝟙 E.obj) → Kills ((Y₀.all.cox H).form g) (𝟙 (e.cx E).obj) := kills_image _ rfl (e.map_form g)

theorem has_wideDirectImage (k : (kindOf F 𝒵 𝒱).Has h E) : (kindOf Y₀.all 𝒵 𝒱).Has h (e.cx E) :=
  ⟨squeeze_zero (fun _ => thin_nonneg ..) (fun _ => e.thin_wideDirectImage_le E) k.thick,
    Set.forall_mem_image.2 fun _ m => ObjectProperty.hom_ext _ (kills_id.1 (e.kills_wideDirectImage (kills_id.2 (congrArg (·.hom) (k.kill _ ⟨_, m, rfl⟩))))),
    Set.forall_mem_image.2 fun _ m => e.isIso_section_wideDirectImage (k.unit _ ⟨_, m, rfl⟩)⟩

theorem isAway_wideDirectImage (k : (narrow F H).IsThickComplex E ∧ Avoids ((F.cox H).form z) E.obj) : IsAway Y₀ z (e.cx E) := by
  have := e.isIso_section_wideDirectImage (E := E) (z := z) (@isIso_of_reflects_iso _ _ _ _ _ _ _ (ObjectProperty.ι _) k.2 _)
  refine ⟨fun j a => (k.1 j a).mono fun t => ?_, (ObjectProperty.ι _).map_isIso (Shear.sec ((Y₀.all.cox H).form z).cen z (e.cx E))⟩
  refine And.imp ?_ ?_ <;> intro l ε p <;> filter_upwards [l ε p] with θ l <;> rintro _ ⟨s, ⟨m, u⟩, rfl⟩ <;>
    rw [Far.Line.len_direct, Far.Line.rank_direct _ (by simp only [add_sub_cancel_left, sub_sub_cancel]; exact of_mem ..)] <;>
    exact l _ ⟨_, ⟨e.mem (g := θ • polar H) m, u.map _⟩, (e.map.alg_of (g := θ • polar H) m).symm⟩

end Into

variable [NeZero d] [Algebra ℚ R] {Z : P → ℝ} {ξ : Tests.Poly P}

variable (F H R) in
abbrev theory : Tests.Sheaves P := (F.cox H).sheaves (F.regular H) R

open Tests.Mods Large Infinity.True.Finite in
theorem liesOn_iff (p : 0 ≤ g.1) : (theory R F H).LiesOn g (ob E) ↔ ∃ b : ℕ, Kills ((F.cox H).form (b • g)) (𝟙 E.obj) := by
  simp only [← Nat.cast_smul_eq_nsmul ℝ, Tests.Cox.form_smul (F.cox H) (g := g) p]
  exact ((F.cox H).liesOn_ord (g := g) p).trans nil_iff

variable (R Z) in
theorem Into.commutes {Y₀ : X.Over} (e : Into F H Y₀) : Commutes Z id id (theory R F H) (theoryOf H R Y₀) (fun M : IsomorphismClass _ _ => ob (e.cx M.out)) (Deg H) := by
  have same (E : (F.axes H).Mod R) : ob (e.cx (ob E).out) = ob (e.cx E) := ob_eq_ob_iff_nonempty_iso.2 (Far.Line.direct_iso _ (outIso E))
  refine ⟨fun {u} i => ⟨(F.cox H).mem_div.2 ⟨⟨u, i⟩, rfl⟩, (Y₀.all.cox H).mem_div.2 ⟨⟨u, i⟩, rfl⟩⟩, fun t _ _ => Tests.Cox.ext_ob_iff_isExt.2 (Far.Line.direct_ext _ t), fun {u M} i o => ?_,
    fun {D M} i z _ l => (liesOn_iff_kills (g := ⟨D, i⟩) z).2 (((liesOn_iff (g := ⟨D, i⟩) z).1 (by rwa [isoClass_out])).imp fun _ => e.kills_wideDirectImage)⟩
  clear o
  induction M using IsomorphismClass.ind with | _ E =>
  exact (congrArg (fun M : IsomorphismClass _ _ => ob (e.cx M.out)) (Tests.Cox.twist_eq (K := F.cox H) (g := ⟨u, i⟩) ..)).trans <| (same _).trans <|
    (ob_eq_ob_iff_nonempty_iso.2 (Far.Line.direct_tw e.proper.axes ⟨u, i⟩ E)).trans <| (twist_object ⟨u, i⟩ (e.cx E)).symm.trans (congrArg _ (same E).symm)

variable (d) (Φ : Formula Z) in
set_option maxHeartbeats 500000 in
theorem sums_eq (poly : ξ ∈ supported ℝ (whole P).Div) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y₁ Y₂ : X.Over} {A : Type} [Ring A] {F : Tests.Filtration (convex P) d A}
    [F.IsWhole] [HasNarrow F] (e₁ : Into F H Y₁) (e₂ : Into F H Y₂) {z B h : Deg H} {b : ℕ} {𝒵 𝒱},
    IsConvex z.1 → 0 ≤ z.1 → B.1 = Z → z ∈ 𝒱 → b • B ∈ 𝒵 → IsAmple (F.rich H) h → ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {t₁ t₂} {E : (F.axes H).Mod R},
      Sums Y₁ z Φ ξ t₁ → Sums Y₂ z Φ ξ t₂ → (kindOf F 𝒵 𝒱).Has h E → t₁ (e₁.cx E) = t₂ (e₂.cx E) := by
  have := Φ.finite
  obtain ⟨S, sub, count, unique⟩ := Tests.Space.exists_countable_of_eventually_rich (term_unique (Ω := .univ) Φ Φ.eff.1 Φ.eff.2 le_rfl)
  filter_upwards [(eventually_countable_ball count).2 fun _ m => polars_mem (Submodule.subset_span (sub m)), (spaces_supported poly).comap Deg,
    eventually_countable_forall.2 fun l => eventually_all.2 fun x => (polars_mem (Φ.div l x).1).and ((spaces_supported (Φ.mem l x)).comap Deg)]
    with H rich poly within X Y₁ Y₂ A _ F _ _ e₁ e₂ z B h b 𝒵 𝒱 cz pz eq mz mB am R _ _ _ t₁ t₂ E h₁ h₂ has
  subst eq
  let T := theory R F H
  let Q (M : T.Ob) := (narrow F H).IsThickComplex (IsomorphismClass.out M) ∧ Avoids ((F.cox H).form z) (IsomorphismClass.out M).obj
  have closed := isClosed_thick (R := R) (F.cox H) (narrow F H) (g := z) cz pz
  have q : Q (ob E) := closed.1.iso (outIso E).symm ⟨isThickCx am has.thick, have := has.unit _ ⟨_, mz, rfl⟩
    (ObjectProperty.ι _).map_isIso (Shear.sec ((F.cox H).form z).cen ((F.cox H).form z).g E)⟩
  have on : T.LiesOn B (ob E) := (liesOn_iff Φ.eff.2).2 ⟨b, Generic.kills_iff.2 (has.kill _ ⟨_, mB, rfl⟩)⟩
  have key {Y₀ : X.Over} (e : Into F H Y₀) {t} (h : Sums Y₀ z Φ ξ t) : ∃ s : ℕ → _, (∀ l, IsTerm Φ T (fun M => Q M ∧ T.LiesOn B M) (T.op ξ euler) l (s l)) ∧ t (e.cx E) = ∑' l, s l (ob E) := by
    obtain ⟨s, term, sum⟩ := h
    have c := e.commutes R B.1
    have mem {M} (k : Q M ∧ T.LiesOn B M) := And.intro (away_iso (e.isAway_wideDirectImage k.1) (outIso _).symm) (c.liesOn B.2 Φ.eff.2 k.2 k.2)
    obtain ⟨i⟩ := Far.Line.direct_iso e.proper.axes (outIso E)
    refine ⟨fun l M => s l (ob (e.cx (IsomorphismClass.out M))), fun l => ⟨fun _ _ _ t x y z => (term l).1 (c.ext t x.2 z.2) (mem x) (mem y) (mem z), fun x M k o => ?_⟩,
      (sum _ (away_iso (e.isAway_wideDirectImage q) i) (ob_eq_ob_iff_nonempty_iso.2 ⟨i⟩ ▸ (mem ⟨q, on⟩).2)).trans (tsum_congr fun l => congrArg _ (ob_eq_ob_iff_nonempty_iso.2 ⟨i.symm⟩))⟩
    have := c.op B.2 Φ.eff.2 (mul_mem (within l x).2 poly) (isTest_euler H R Y₀ _).1 M k.2
    rw [show rename (· ∘ id) (Φ.ζ l x * ξ) = _ from MvPolynomial.rename_id_apply _, Tests.Sheaves.op_mul, Tests.Sheaves.op_mul] at this
    exact ((term l).2 x _ (mem k) (c.liesOn (within l x).1 (Φ.div l x).2 k.2 o)).trans
      (this.trans (congrArg (fun χ => T.op _ (T.op _ χ) M) (funext fun M => euler_ob_eq_chi.trans (congrFun (e.eulerChar_wideDirectImage _) 0))))
  obtain ⟨⟨s₁, a₁, x₁⟩, s₂, a₂, x₂⟩ := And.intro (key e₁ h₁) (key e₂ h₂)
  refine x₁.trans (.trans (tsum_congr fun l => unique T (fun u m => ⟨⟨u, rich u m⟩, sub m, rfl⟩) (closed.isFinite (fun a b x y _ zero M _ i j => ?_) (F.regular H))
    (a₁ l) (a₂ l) (fun _ a b => ⟨⟨a, b⟩, a, b⟩) _ q on) x₂.symm)
  have lies {a : Deg H} (p : 0 ≤ a.1) (n) : T.LiesOn a (ob M) := ((F.cox H).liesOn_ord (g := a) p).2 n
  replace zero : a.1 ⊓ b.1 = 0 := funext fun p => zero ⟨p, trivial⟩
  have null : ‖M‖ = 0 := (Tests.Cox.mass_isoClass (M := M)).symm.trans (((lies x i).inf (lies y j) ⟨(F.cox H).mem_div.2 ⟨a, rfl⟩, x⟩ ⟨(F.cox H).mem_div.2 ⟨b, rfl⟩, y⟩ (zero ▸ zero_mem _)).mass_eq zero.le)
  exact FinPart.isNorm.eq_zero.1 null

end FormsAsCovers.Summit.Robustness.Link.Wide
