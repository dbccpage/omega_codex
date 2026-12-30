import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.Lengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.FiniteTestNatural
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.OddLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.EvenSites

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Transport Filter Topology Finset Fibres Grand.GradedComplexes
open GaussianFoundations.Laurent (OpField)
open Grand.Lift (Carrier)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Summit.Far.Lift (Support numbers huge charge huge_pos)
open FormsAsCovers.Summit.Near.Second (wildTensorOnComplex)
open FormsAsCovers.Summit.Generic (kind IsAway IsTerm SeesOnly)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (ground ground_mem groundMap isProper_ground)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Near.Copy (whole)
open Language.Thick (coh)
open Period.Local (euler)

variable {P K R : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} (Y : X.Over) (H : (convex P).Convex) [OpField K] [Algebra ℚ K] [Ring R] [Algebra ℚ R] [BigLength R]

structure Root where
  ring : X.self.Ring →+* Y.Ring
  mem {g : Deg H} {s} : s ∈ X.self.all.sec g → ring s ∈ Y.all.sec g
  isProper : (⟨.id _, ring, mem⟩ : X.self.all.Map Y.all H H).IsProper

abbrev Root.ground : Root Y H := ⟨Diagonal.PartialClassEmbedding.ground Y, ground_mem Y, isProper_ground Y H⟩

variable (X) in
abbrev Root.odd : Root X.self H := ⟨X.self.oddCopy, Summit.Model.Over.oddCopy_mem, Near.Second.isProper_oddMap X.self (rfl (a := Deg H))⟩

variable {Y H} (f : Root Y H)

abbrev Root.axes := f.isProper.axes

instance : Fact f.axes.Affine :=
  ⟨fun j => (Y.all.exists_span (g := (convex P).polar H) H.2).imp fun n e => e _ (SetLike.pow_mem_graded n (f.axes.mem _ _ ((X.self.all.axes H).mem j)))⟩

variable {f} (V : Carrier K R) {E : (Y.all.axes H).Mod Kᵐᵒᵖ} {z W h g : Deg H}

local notation "𝐟" => Root.axes f
local notation "Ψ" => CategoryTheory.Functor.obj (wildTensorOnComplex V 𝐟 0)

theorem ground_of {s} (m : s ∈ X.self.all.sec g) : (𝐟).ring (X.self.all.of g s) = Y.all.of g (f.ring s) := Tests.Filtration.Map.alg_of _ m

theorem ground_form (g : Deg H) : (𝐟).ring ((X.self.all.cox H).form g).x = ((Y.all.cox H).form g).x := by
  by_cases p : 0 ≤ g.1
  · exact ((congrArg _ (ite_eq_left p)).trans ((ground_of (X.self.sec_le p (by simpa using X.self.const_mem_sec 1))).trans (congrArg _ (map_one _)))).trans (ite_eq_left p).symm
  exact ((congrArg _ (ite_eq_right p)).trans (map_zero _)).trans (ite_eq_right p).symm

theorem nil_ground (k : Nil ((Y.all.cox H).form g) E.obj) : Nil ((X.self.all.cox H).form g) (Ψ E).obj := nil_iff.2 <| (nil_iff.1 k).imp fun n k => by
  obtain ⟨i, e⟩ := times_derive V 𝐟 0 ((X.self.all.cox H).form g ^ n) ((Y.all.cox H).form g ^ n) rfl ((map_pow ..).trans (congrArg (· ^ n) (ground_form g))) E.obj
  exact kills_id.2 (e.symm.trans (by rw [kills_id.1 k, Functor.map_zero, zero_comp]))

theorem avoids_ground (k : Tests.Mods.Avoids ((Y.all.cox H).form g) E.obj) : Tests.Mods.Avoids ((X.self.all.cox H).form g) (Ψ E).obj := by
  obtain ⟨i, e⟩ := times_derive V 𝐟 0 ((X.self.all.cox H).form g) ((Y.all.cox H).form g) rfl (ground_form g) E.obj
  unfold Tests.Mods.Avoids at k
  exact (congrArg IsIso e).mp inferInstance

theorem len_ground (j a) : len ((coh j (Ψ E)).obj a) = (moduleLength R V.V).toReal * len ((coh j E).obj a) := by rw [Near.Second.len_coh_onCx, show (𝐟).deg a + 0 = a from add_zero a]

theorem rank_ground (j) {a b x} (m : x ∈ X.self.all.deg H (b - a)) : rank ((coh j (Ψ E)).act a b x) = (moduleLength R V.V).toReal * rank ((coh j E).act a b ((𝐟).ring x)) := by
  rw [Near.Second.rank_coh_act_onCx V 𝐟 0 E j m, show (𝐟).deg a + 0 = a from add_zero a, show (𝐟).deg b + 0 = b from add_zero b]

theorem chi_ground (a) : (Ψ E).obj.chi a = (moduleLength R V.V).toReal * E.obj.chi a :=
  .trans (finsum_congr fun j => (congrArg (_ * ·.toReal) (Near.Second.hl_derive_eq_mlen_mul V 𝐟 0 E.obj a j)).trans
    (by rw [ENNReal.toReal_mul, mul_left_comm, show (𝐟).deg a + 0 = a from add_zero a])) (mul_finsum ..).symm

theorem thin_ground : thin (injective X.self H) h g (Ψ E) ≤ (moduleLength R V.V).toReal * thin (injective Y H) h g E := by
  refine Real.iSup_le ?_ (mul_nonneg ENNReal.toReal_nonneg (thin_nonneg ..))
  rintro ⟨x, ⟨a, s, m, u, e⟩, k⟩
  grw [← loss_le_thin (U := injective Y H) (g := g) (s := (𝐟).ring x) ⟨a, _, f.mem m, u.map _, by rw [← e, ground_of m]⟩ ((𝐟).mem _ _ k)]
  simp only [Transport.loss, mul_sum, ← tsum_mul_left]
  exact (sum_congr rfl fun n _ => tsum_congr fun j => by rw [isoError_eq, isoError_eq, len_ground, len_ground, rank_ground V j (by rwa [add_sub_cancel_left])]; ring).le

theorem isAway_ground (k : IsAway Y z E) : IsAway X.self z (Ψ E) := by
  refine ⟨fun j a => (k.1 j a).mono fun t => ?_, avoids_ground V k.2⟩
  have pos : 0 ≤ (moduleLength R V.V).toReal := ENNReal.toReal_nonneg
  refine And.imp ?_ ?_ <;> intro l ε p <;> obtain ⟨η, p, lt⟩ := exists_pos_mul_lt p (moduleLength R V.V).toReal <;> filter_upwards [l η p] with θ l <;> rintro _ ⟨s, ⟨m, u⟩, rfl⟩ <;>
    have := mul_le_mul_of_nonneg_left (l _ ⟨_, ⟨f.mem (g := θ • (convex P).polar H) m, u.map _⟩, rfl⟩) pos <;> rw [mul_add] at this
  · rw [len_ground, rank_ground V j (by rw [add_sub_cancel_left]; exact Tests.Filtration.of_mem ..), ground_of m]
    exact this.trans (add_le_add le_rfl lt.le)
  rw [len_ground, rank_ground V j (by rw [sub_sub_cancel]; exact Tests.Filtration.of_mem ..), ground_of m]
  exact this.trans (add_le_add le_rfl lt.le)

variable {Z : P → ℝ} (Φ : Formula Z) (ξ : Tests.Poly P)

theorem op_eq (θ) (E : (Y.all.axes H).Mod R) :
    ((Y.all.cox H).sheaves (Y.all.regular H) R).op θ euler (ob E) = Fibres.derive H (Tests.Cox.const d 0) θ (fun g => ((Tests.Mods.tw g).obj E).obj.chi 0) 0 := by
  let T := (Y.all.cox H).sheaves (Y.all.regular H) R
  have div : T.Div = Deg H := Submodule.ext fun _ => (Y.all.cox H).mem_div.trans ⟨fun ⟨g, e⟩ => e ▸ g.2, fun m => ⟨⟨_, m⟩, rfl⟩⟩
  refine .trans (congrArg _ (T.twist_zero _).symm) ((congrFun (derive_eq div θ euler (ob E)) 0).symm.trans (congrArg (Fibres.derive H _ θ · 0) (funext fun g => ?_)))
  change euler ((ob E).twist ((Y.all.cox H).deg ((Y.all.cox H).ord g))) = _
  rw [Tests.Cox.deg_ord, Tests.Cox.twist_isoClass, Period.Local.euler_ob_eq_chi]

variable (d) in
set_option maxHeartbeats 800000 in
theorem computes_ground (Ω : Set P) : ∀ᶠ H in polars P, ∀ {ξ} {X : Summit.Model P d} {Y : X.Over} {z W : Deg H}, W.1 = Z → IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z Ω →
    ∀ {K R : Type} [OpField K] [Algebra ℚ K] [Ring R] [Algebra ℚ R] [BigLength R] (f : Root Y H) (V : Carrier K R) {t t₀}, Generic.Sums Y z Φ ξ t → Generic.Sums X.self z Φ ξ t₀ → 0 < (moduleLength R V.V).toReal →
      ∀ ⦃E⦄, IsAway Y z E → Nil ((Y.all.cox H).form W) E.obj → t₀ ((wildTensorOnComplex V f.axes 0).obj E) = (moduleLength R V.V).toReal * t E := by
  have := Φ.finite
  filter_upwards [Robustness.polars_values (eventually_theories_of_rich (d := d) (Generic.term_unique (Ω := Ω) Φ Φ.eff.1 Φ.eff.2 le_rfl)),
    eventually_countable_forall.2 fun l => eventually_countable_forall.2 fun x => polars_mem (Φ.div l x).1] with H rich mem ξ X Y z W eW cz pz sees K R _ _ _ _ _ f V t t₀
  rintro ⟨s, term, sum⟩ ⟨s₀, term₀, sum₀⟩ pos E away nil
  subst eW
  let T := (Y.all.cox H).sheaves (Y.all.regular H) Kᵐᵒᵖ
  let T₀ := (X.self.all.cox H).sheaves (X.self.all.regular H) R
  let F := wildTensorOnComplex V f.axes 0
  have closed := Infinity.True.Finite.isClosed_thick (R := Kᵐᵒᵖ) (Y.all.cox H) (Y.narrow H) (g := z) cz pz
  have lies {g : Deg H} (p : 0 ≤ g.1) {M : T.Ob} (o : T.LiesOn g M) : T₀.LiesOn g (ob (F.obj (Tests.Cox.IsomorphismClass.out M))) :=
    ((X.self.all.cox H).liesOn_ord (g := g) p).2 (nil_ground V (((Y.all.cox H).liesOn_ord (g := g) p).1 ((Tests.Cox.isoClass_out M).symm ▸ o)))
  have has {M : T.Ob} (k : IsAway Y z (Tests.Cox.IsomorphismClass.out M) ∧ T.LiesOn W M) := And.intro
    ((Infinity.True.Finite.isClosed_thick (R := R) (X.self.all.cox H) (X.self.narrow H) (g := z) cz pz).1.iso (Tests.Cox.outIso _).symm (isAway_ground (f := f) V k.1)) (lies Φ.eff.2 k.2)
  have o : T.LiesOn W (ob E) := ((Y.all.cox H).liesOn_ord (g := W) Φ.eff.2).2 nil
  rw [sum E away o, sum₀ _ (isAway_ground V away) (((X.self.all.cox H).liesOn_ord (g := W) Φ.eff.2).2 (nil_ground V nil)), ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have key : IsTerm Φ T (fun M => IsAway Y z (Tests.Cox.IsomorphismClass.out M) ∧ T.LiesOn W M) (T.op ξ euler) l fun M => s₀ l (ob (F.obj (Tests.Cox.IsomorphismClass.out M))) / (moduleLength R V.V).toReal := by
    refine ⟨fun A B C e a b c => ?_, fun x M k o => ?_⟩
    · rw [← Tests.Cox.isoClass_out A, ← Tests.Cox.isoClass_out B, ← Tests.Cox.isoClass_out C] at e
      exact (congrArg (· / _) ((term₀ l).1 (Tests.Cox.ext_ob_iff_isExt.2 ((Tests.Cox.ext_ob_iff_isExt.1 e).map F)) (has a) (has b) (has c))).trans (add_div ..)
    rw [div_eq_iff pos.ne', (term₀ l).2 x _ (has k) (lies (g := ⟨_, mem l x⟩) (Φ.div l x).2 o), mul_comm]
    have mul (T : Tests.Sheaves P) (χ) : T.op (Φ.ζ l x) (T.op ξ χ) = T.op (Φ.ζ l x * ξ) χ := by rw [map_mul]; rfl
    rw [mul, mul]; refine (op_eq ..).trans ?_
    refine .trans ?_ (congrArg (_ * ·) ((op_eq (Φ.ζ l x * ξ) (Tests.Cox.IsomorphismClass.out M)).symm.trans (congrArg _ (Tests.Cox.isoClass_out M))))
    refine .trans (congrArg (Fibres.derive H _ _ · 0) (funext fun g => ?_)) (congrFun (map_smul _ (moduleLength R V.V).toReal _) 0)
    rw [← Period.Local.euler_ob_eq_chi, ← Tests.Cox.ob_eq_ob_iff_nonempty_iso.2 (Near.Second.nonempty_twist V f.axes 0 g _), Period.Local.euler_ob_eq_chi]
    exact chi_ground V 0
  rw [rich Y Kᵐᵒᵖ (closed.isFinite (sees _) (Y.all.regular H)) (term l) key (fun _ a b => ⟨⟨a, b⟩, a, b⟩) _ (closed.1.iso (Tests.Cox.outIso E).symm away) o, mul_div_cancel₀ _ pos.ne']
  exact congrArg _ (Tests.Cox.ob_eq_ob_iff_nonempty_iso.2 ⟨F.mapIso (Tests.Cox.outIso E).symm⟩)

variable (X z W h) in
structure Fits : Prop where
  ample : IsAmple (X.self.all.rich H) h
  nef : IsConvex z.1
  small : Dom (X.self.all.rich H) ((huge d)⁻¹ • h) z
  concave : ∃ k : ℕ, IsConvex (k • z - W).1

namespace Fits

variable (k : Fits X z W h)

def chart : Far.Lift.Chart (X.self.all.rich H) := have s := (X.self.all.cox H).sections (g := z) k.nef
  ⟨(X.self.all.cox H).form z, s.choose, s.choose_spec.1, s.choose_spec.2, k.nef⟩

abbrev support : Support (X.self.all.rich H) where
  h := h
  U := injective X.self H
  charts := {k.chart}
  kill := ∅
  nil := {(X.self.all.cox H).form W}
  ample := k.ample
  moves := Transport.Frame.moves ..
  small y m := by rw [Set.union_empty, Set.image_singleton, Set.mem_singleton_iff] at m; rw [show y.g = z from congrArg Form.g m]; exact k.small
  concave := by
    intro y m
    obtain ⟨n, c⟩ := k.concave
    refine ⟨k.chart.u ^ n, pow_mem (Submonoid.subset_closure (Set.mem_image_of_mem _ (Set.mem_singleton _))) n, ?_⟩
    rw [show y.g = W from congrArg Form.g (Set.mem_singleton_iff.1 m)]; exact c

theorem has {b : ℕ} (pos : 0 ≤ W.1) (e : (kind Y z (b • W)).Has h E) : IsAway Y z E ∧ Nil ((Y.all.cox H).form W) E.obj ∧ k.support.Has (Ψ E) := by
  have away := Generic.isAway_of (Y := Y) k.ample e
  have nil : Nil ((Y.all.cox H).form W) E.obj := ((Y.all.cox H).liesOn_ord (g := W) (C := 0) pos).1 <| by
    obtain ⟨n, o⟩ := ((Y.all.cox H).liesOn_ord (g := b • W) (C := 0) (nsmul_nonneg pos b)).2 (Tests.Mods.nil_of_kills (Generic.kills_iff.2 (e.kill _ rfl)))
    exact ⟨n * b, by simpa [mul_smul, Nat.cast_smul_eq_nsmul, -nsmul_eq_mul] using o⟩
  refine ⟨away, nil, squeeze_zero (fun _ => thin_nonneg ..) (fun _ => thin_ground V) (by simpa using! e.thick.const_mul (moduleLength R V.V).toReal), ?_, nofun, fun _ e => e ▸ nil_ground V nil⟩
  intro c m
  rw [show c.u = (X.self.all.cox H).form z from congrArg Far.Lift.Chart.u (Set.mem_singleton_iff.1 m)]
  exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (ObjectProperty.ι _) (avoids_ground V away.2) _

variable {t₀ : Generic.Test (X.self.all.axes H)} {ε : ℝ} (test : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], k.support.IsTest (R := R) (ε * t₀ ·))

variable (f) in
abbrev probe : Probe (Y.all.axes H) (X.self.all.rich H) := ⟨k.support, fun _ _ _ _ E => ε * t₀ E, test, f.axes, Fact.out⟩

theorem weighs {b : ℕ} {x η : ℝ} (pos : 0 ≤ W.1) (e : (kind Y z (b • W)).Has h E) (reg : ∀ n ∈ Icc 1 (numbers d).N, Frame.irreg E (n • h) ≤ η)
    (eq : ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (V : Carrier K R), 0 < (moduleLength R V.V).toReal → IsAway Y z E → Nil ((Y.all.cox H).form W) E.obj →
      t₀ ((wildTensorOnComplex V 𝐟 0).obj E) = (moduleLength R V.V).toReal * x) : (k.probe f test).Weighs 0 E ((charge h E).re + ε * x) η := by
  refine ⟨fun V => (k.has V pos e).2.2, fun V p => ?_, fun n m => (congrArg _ (add_zero _)).trans_le (reg n m)⟩
  dsimp only
  rw [eq V p (k.has (f := f) V pos e).1 (k.has (f := f) V pos e).2.1]
  simp only [Far.Lift.charge, chi_ground, Complex.re_sum, Complex.re_mul_ofReal, mul_add, mul_sum, mul_left_comm]

end Fits

end FormsAsCovers.Summit.Prime.Lift
