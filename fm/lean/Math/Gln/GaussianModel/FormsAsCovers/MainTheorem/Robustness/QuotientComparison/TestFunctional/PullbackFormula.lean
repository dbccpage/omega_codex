import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AwayFromInfinity

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Generic
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves NumberField Filter Finset Fibres
open Grand (Chain HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (Inside IsFinite on)
open FormsAsCovers.Summit.Exact (Pulls)
open MvPolynomial (supported rename)
variable {P P' : Type} [Divisors P] [Divisors P'] {Z D : P → ℝ} {ρ : P' → P} {n N d : ℕ} [NeZero d] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n]
  {pr : P → Pair n} {f : Lattices n N → ℝ} {σ : ℝ}

section
variable {Ω : Set P} {c : P → Chain n} {τ : P → ℝ → ℝ} (C : Chart N Ω c τ) (F : Ω → ℝ) (θ : Tests.Poly Ω)

variable (f) in
def Bears : Prop := (θ = 0 ∧ ∃ a ≥ 0, ∀ p, 0 < F p → 0 < C.patch.e p → f (C.point p) ≠ 0 → F p ≤ a * C.patch.main p) ∨
  ∃ (w : Weight (Flat.Label n)) (i j : _), (∀ p, 0 < C.patch.e p → w (C.patch.label p) = f (C.point p)) ∧ F = C.patch.piece i j ∧ θ = C.patch.form w i j

variable {C F θ}

omit [NeZero n] in
theorem Bears.pull {Ω' : Set P'} (m : MapsTo Ω' Ω ρ) (U) : Bears f C F θ → Bears f (C.pull m U) (F ∘ m.map) (θ.rename (· ∘ m.map)) := by
  rintro (⟨rfl, a, p, l⟩ | ⟨w, i, j, e, rfl, rfl⟩)
  exacts [.inl ⟨map_zero _, a, p, (l <| m.map ·)⟩, .inr ⟨w, i, j, (e <| m.map ·), rfl, (m.form ..).symm⟩]

theorem Bears.eq (h : Bears f C F θ) (smooth : f ∈ (atlas N Ω c τ).smooth) {S} (dS : S ∈ (space Ω).Div) (dF : F ∈ (space Ω).Div) : ∀ᶠ T in (space Ω).rich, ∀ ⦃a χ t M⦄,
    T.IsTest (T.LiesOn S) a χ → C.patch.IsFar T ((atlas N Ω c τ).weight C f) S χ t → T.LiesOn S M → T.LiesOn F M → t M = T.op θ χ M := by
  obtain ⟨rfl, a, p, l⟩ | ⟨w, i, j, e, rfl, rfl⟩ := h
  · filter_upwards [C.patch.vanishes (w := (atlas N Ω c τ).weight C f) dS dF p fun p x y z => l p x y (ne_of_eq_of_ne (Atlas.weight_eq (i := C) smooth y).symm z)]
      with T k a χ t M test far x y
    simpa using k a χ t (test.mono fun _ m => m.mono fun _ _ => inf_le_left) far M x y
  exact .of_forall fun T a χ t M _ far => (far.congr fun p q => (Atlas.weight_eq (i := C) smooth q).trans (e p q).symm).cycle

end

theorem IsConcaveBandAtFinitePlaces.pull (h : IsConcaveBandAtFinitePlaces Z N pr σ) (W : ChartNet N (sharp pr) (fun p => (pr p).chain) fun p => graph (pr p).det) (k : Pulls ρ)
    (U : Flat.IsUnits fun p => (pr (ρ p)).chain) : IsConcaveBandAtFinitePlaces (Z ∘ ρ) N (fun p => pr (ρ p)) σ := by
  have m : MapsTo (sharp fun p => pr (ρ p)) (sharp pr) ρ := ⟨k, fun p => p.2⟩
  obtain ⟨⟨v, cv, e⟩, c, adm⟩ := And.intro h.convexOn h.admits
  refine ⟨div_comp k h.div, fun _ => h.nonneg _, ⟨_, m.convex cv, fun p q => e (x := m.map p) q⟩, c, m.div adm.div, fun _ => h.nonneg _, adm.pos, fun i p q core near => ?_⟩
  obtain ⟨_, one⟩ := (W.pull m U).net.finite i
  obtain ⟨l, -, one⟩ := one p q
  have mem : i.point p ∈ ((W.chart l).pull m U).core := W.core l (ne_of_eq_of_ne one one_ne_zero)
  obtain ⟨le, same⟩ := (atlas N _ _ _).le (i := (W.chart l).pull m U) q mem
  replace same : ((W.chart l).pull m U).point p = i.point p := same
  replace near : |spot (i.point p) - σ| ≤ 1 / 4 := near
  have total := i.add_main q core
  rw [← same] at mem near total
  exact (adm.le (W.chart l) (m.map p) (q.trans_le le) mem near).trans_eq (congrArg (c * ·) ((Chart.add_main ((W.chart l).pull m U) (q.trans_le le) mem).trans total.symm))

variable (Z pr f σ) in
structure PullbackFormula extends Formula Z where
  nonempty : Nonempty ι
  supportCondition : IsConcaveBandAtFinitePlaces Z N pr σ
  rapid : IsRapid f σ
  sectionSystem : ChartNet N (sharp pr) (fun p => (pr p).chain) fun p => graph (pr p).det
  bears (l x) : Bears (sectionSystem.net.part l * f) (sectionSystem.chart l) (on _ (F l x)) ((ζ l x).rename (on _))

theorem IsConcaveBandAtFinitePlaces.nonempty_pullbackFormula (h : IsConcaveBandAtFinitePlaces Z N pr σ) (K : Infinity.True.FiniteCharts N pr) (w : IsRapid f σ) : Nonempty (PullbackFormula Z pr f σ) := by
  have W := ChartNet.of K
  obtain ⟨c, adm⟩ := h.admits
  have pc := adm.pos
  let π l := (W.chart l).patch
  let v l := (atlas N (sharp pr) _ _).weight (W.chart l) (W.net.part l * f)
  let Φ : Formula Z := {
    ι := Option (Fin (frank n) × Fin (frank n))
    F l x := x.elim ((Z - c • outer (π l)) ⊔ 0) fun x => up ((π l).piece x.1 x.2)
    ζ l x := x.elim 0 fun x => ((π l).form (v l) x.1 x.2).rename up
    eff := ⟨h.div, h.nonneg⟩
    div l := Option.rec ⟨sup_div (sub_mem h.div (Submodule.smul_mem _ _ (outer_div _))) (zero_mem _), le_sup_right⟩ fun _ => ⟨up_div _, up_nonneg ((π l).piece_nonneg _ _)⟩
    mem l := Option.rec (zero_mem _) fun _ => rename_mem (form_mem _ _ _ _) fun _ _ => up_div _
    cover l := ⟨2 * c * (frank n * frank n) + 2, by positivity, fun p q => by
      have : NeZero (frank n) := ⟨by have := (π l).two_le; omega⟩
      obtain ⟨x, big⟩ := Finite.exists_max fun x : Fin (frank n) × Fin (frank n) => up ((π l).piece x.1 x.2) p
      have le : outer (π l) p ≤ frank n * frank n * up ((π l).piece x.1 x.2) p := by simpa [outer] using sum_le_sum (s := univ) fun x _ => big x
      have pos : 0 ≤ up ((π l).piece x.1 x.2) p := up_nonneg ((π l).piece_nonneg _ _) p
      obtain k | k := le_total (Z p) (2 * c * outer (π l) p)
      · exact ⟨some x, by grw [k, le]; dsimp; linarith⟩
      · exact ⟨none, by dsimp; grw [← le_max_left]; nlinarith [show (0 : ℝ) ≤ c * (frank n * frank n) by positivity]⟩⟩ }
  refine ⟨Φ, ⟨none⟩, h, w, W, fun l => Option.rec (.inl ⟨map_zero _, c, pc.le, fun p q e z => ?_⟩) fun x =>
    .inr ⟨v l, x.1, x.2, fun _ => Atlas.weight_eq (i := W.chart l) (W.net.part_smooth l w.1.mem), on_up ((π l).piece_div _ _), ?_⟩⟩
  · have x : Z p ≤ c * ((π l).e p + (π l).main p) := adm.le _ _ e (W.net.part_core l f z) (w.2 (right_ne_zero_of_mul z))
    have y : _ ≤ outer (π l) p := le_outer (π l) p
    exact (max_eq_left ((lt_max_iff.1 q).resolve_right (lt_irrefl 0)).le).trans_le (show Z p - c * outer (π l) p ≤ c * (π l).main p by nlinarith)
  exact (MvPolynomial.rename_rename ..).trans ((rename_congr (g' := id) (form_mem (π l) (v l) x.1 x.2) fun u m => on_up m).trans (MvPolynomial.rename_id_apply _))

namespace PullbackFormula
variable (Φ : PullbackFormula Z pr f σ)

def pull (k : Pulls ρ) (U : Flat.IsUnits fun p => (pr (ρ p)).chain) : PullbackFormula (Z ∘ ρ) (fun p => pr (ρ p)) f σ :=
  haveI m : MapsTo (sharp fun p => pr (ρ p)) (sharp pr) ρ := ⟨k, fun p => p.2⟩
  { ι := Φ.ι
    finite := Φ.finite
    F l x := Φ.F l x ∘ ρ
    ζ l x := (Φ.ζ l x).rename (· ∘ ρ)
    eff := ⟨div_comp k Φ.eff.1, fun _ => Φ.eff.2 _⟩
    div l x := ⟨div_comp k (Φ.div l x).1, fun _ => (Φ.div l x).2 _⟩
    mem l x := rename_mem (Φ.mem l x) fun _ => div_comp k
    cover l := (Φ.cover l).imp fun _ => .imp_right fun h _ => h _
    nonempty := Φ.nonempty
    supportCondition := Φ.supportCondition.pull Φ.sectionSystem k U
    rapid := Φ.rapid
    sectionSystem := Φ.sectionSystem.pull m U
    bears l x := by have := (Φ.bears l x).pull m U; rw [MvPolynomial.rename_rename] at this ⊢; exact this }

def Within (V : Submodule ℝ (P → ℝ)) : Prop := Z ∈ V ∧ ∀ l x, Φ.F l x ∈ V ∧ Φ.ζ l x ∈ supported ℝ V

theorem within : ∀ᶠ V in spaces P, Φ.Within V :=
  have := Φ.finite
  (spaces_mem Φ.eff.1).and (eventually_countable_forall.2 fun l => eventually_all.2 fun x => (spaces_mem (Φ.div l x).1).and (spaces_supported (Φ.mem l x)))

omit [NeZero d] in
theorem _root_.FormsAsCovers.Summit.Generic.eventually_op {Ω : Set P} {θ : Tests.Poly P} (m : θ ∈ supported ℝ (whole P).Div) : ∀ᶠ T in (space Ω).rich, ∀ ⦃S : Sheaves P⦄ ⦃Q V a χ⦄ ⦃ι : T.Ob → S.Ob⦄,
    Inside Q V ι → θ ∈ supported ℝ V → S.IsTest (fun _ => True) a χ → ∀ M, S.op θ χ (ι M) = T.op (θ.rename (on Ω)) (χ ∘ ι) M :=
  ((eventually_all_finset θ.vars).2 fun _ k => eventually_div (on_div (Ω := Ω) (MvPolynomial.mem_supported.1 m k))).mono fun _ k _ _ _ _ _ _ I has t =>
    congrFun (I.op (MvPolynomial.mem_supported.2 fun u m => ⟨MvPolynomial.mem_supported.1 has m, k u m⟩) (t.1.mono fun _ _ => trivial))

theorem isTerm {c} (pD : 0 ≤ D) (adm : (atlas N (sharp pr) (fun p => (pr p).chain) fun p => graph (pr p).det).Admits {z | |spot z - σ| ≤ 1 / 4} (on _ D) c) :
    ∀ᶠ T in (space (sharp pr)).rich, ∀ ⦃S : Sheaves P⦄ ⦃Q V a χ⦄ ⦃ι : T.Ob → S.Ob⦄, Inside Q V ι → Φ.Within V → D ∈ V → S.IsTest (fun _ => True) a χ →
      ∀ l, IsTerm Φ.1 S (fun M => Q M ∧ S.LiesOn D M) χ l (Function.extend ι (Φ.sectionSystem.net.term T f (on _ D) (χ ∘ ι) l) 0) := by
  have := Φ.finite
  filter_upwards [Φ.sectionSystem.net.isFar adm Φ.rapid.1.mem Φ.rapid.2, eventually_countable_forall.2 fun l => eventually_all.2 fun x =>
    ((Φ.bears l x).eq (Φ.sectionSystem.net.part_smooth l Φ.rapid.1.mem) adm.div (on_div (Φ.div l x).1)).and (eventually_op (Φ.mem l x))] with T far k S Q V a χ ι I has mD t l
  have t' : T.IsTest (T.LiesOn (on _ D)) a _ := I.isTest t fun _ _ => trivial
  replace far := far l a _ t'
  have on {M} := (I.liesOn (M := M) mD pD).2
  refine ⟨fun A B C e a b c => ?_, fun x M m o => ?_⟩
  · obtain ⟨⟨A, rfl⟩, ⟨B, rfl⟩, C, rfl⟩ := And.intro (I.range.1 a.1) (And.intro (I.range.1 b.1) (I.range.1 c.1))
    simp only [I.injective.extend_apply]; exact far.1 (I.ext.1 e) (on a.2) (on b.2) (on c.2)
  obtain ⟨M, rfl⟩ := I.range.1 m.1
  rw [I.injective.extend_apply, (k l x).2 I (has.2 l x).2 t]
  exact (k l x).1 t' far (on m.2) ((I.liesOn (has.2 l x).1 (Φ.div l x).2).2 o)

theorem bound : ∃ H, IsConvex H ∧ ∀ C, ∃ a : ℝ → ℕ → ℝ, (∀ R, Summable (a R)) ∧ ∀ᶠ S in (whole P).rich, ∀ ⦃Q β χ⦄, IsFinite (whole P) S (sharp pr) Q C → S.IsTest (fun _ => True) β χ →
    ∀ R ≥ (1 : ℝ), R • S.H - H ∈ S.Nef → ∀ l, ∃ s, IsTerm Φ.1 S (fun M => Q M ∧ S.LiesOn Z M) χ l s ∧ ∀ M, Q M → S.LiesOn Z M → |s M| ≤ a R l * β * S.mass M := by
  obtain ⟨⟨c, adm⟩, _, m, b⟩ := And.intro Φ.supportCondition.admits Φ.sectionSystem.bounded
  obtain ⟨H, cH, rfl⟩ := Atlas.Net.Bounded.convex (N := Φ.sectionSystem.net) b
  refine ⟨H, cH, fun C => ?_⟩
  obtain ⟨a, sum, le⟩ := exists_terms (N := Φ.sectionSystem.net) b adm Φ.supportCondition.convexOn (Φ.sectionSystem.rapid Φ.rapid) C
  refine ⟨(a <| 2 * ·), fun _ => sum _, (exists_inside (le.and (Φ.isTerm Φ.eff.2 adm)) Φ.within cH).mono fun S k Q β χ fin t R one nef l => ?_⟩
  obtain ⟨V, T, ι, I, e, big, ⟨le, main⟩, has⟩ := k fin R (by linarith) nef
  refine ⟨_, main I has has.1 t l, fun M q o => ?_⟩
  obtain ⟨M, rfl⟩ := I.range.1 q
  rw [I.injective.extend_apply, I.mass]
  exact (le e _ _ l (by linarith) big (I.isTest t fun _ _ => trivial)).le ((I.liesOn has.1 Φ.eff.2).2 o)

variable (d) in
theorem special (s : IsSpecial D N pr) : ∀ᶠ S in theories P d, ∀ ⦃β χ⦄, S.IsTest (fun _ => True) β χ → ∃ s : ℕ → S.Ob → ℝ, (∀ l, IsTerm Φ.1 S (S.LiesOn D) χ l (s l)) ∧
    ∀ M, S.LiesOn D M → HasSum (s · M) (Fibres.test pr S f D χ M) := s.1.of_inner <| by
  obtain ⟨⟨_, _, b⟩, _, adm⟩ := And.intro Φ.sectionSystem.bounded (admits_atlas s.fibre σ)
  filter_upwards [s.test_eq_net_test rfl Φ.sectionSystem Φ.rapid, eventually_inner_of_rich (Φ.isTerm s.1.nonneg adm), eventually_inner_of_rich (Φ.sectionSystem.net.isTest b adm s.fibre.convexOn (Φ.sectionSystem.rapid Φ.rapid)),
    (tendsto_spaces fun _ => inner_mem).eventually Φ.within] with I same main ⟨_, sum⟩ has β χ t
  have t' : I.S.IsTest (I.S.LiesOn D) β χ := t.mono fun _ _ => trivial
  refine ⟨fun l => I.extend (Φ.sectionSystem.net.term I.T f (on _ D) (χ ∘ I.ι) l), fun l => by simpa only [and_self, Inner.extend] using main I.inside has I.mem t l, I.forall_iff.2 fun M => ?_⟩
  simp only [I.extend_apply, same t']
  exact ((sum β _ (I.isTest_iff.2 t')).1 M (I.liesOn M)).hasSum

end PullbackFormula
end FormsAsCovers.Summit.Generic
