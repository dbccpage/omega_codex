import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ExactFunctor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.UniformBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.ConeSlicing

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Fibres Filter NumberField
open Grand (HasField frank)
open Grand.Limit (Divisors IsConvex)
open Grand.Variety (Consts HasPoints)
open GaussianFoundations.Laurent (OpField)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso)
open FormsAsCovers.Tests.Global (Lattices)
open FormsAsCovers.Graph (Pair IsGauss)
open Period.Local (euler)

variable {P P' : Type} [Divisors P] [Divisors P'] {d : ℕ} [NeZero d] {X : Summit.Model P d} {X' : Summit.Model P' d} {H : (convex P).Convex} {H' : (convex P').Convex}
  {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero n] [NeZero N] {pr : P → Pair n} {w : Lattices n N → ℝ} {Z : P → ℝ} {σ a : ℝ}
  {V : Type} [Ring V] [Algebra ℚ V] [BigLength V]

section
variable {Y : X.Over}

variable (H V Y) in
abbrev theoryOf : Tests.Sheaves P := (Y.all.cox H).sheaves (Y.all.regular H) V

theorem polars_values {p : Tests.Sheaves P → Prop} (h : ∀ᶠ T in theories P d, p T) :
    ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} (Y : X.Over) (V : Type) [Ring V] [Algebra ℚ V] [BigLength V], p (theoryOf H V Y) := by
  obtain ⟨S, sub, count, le⟩ := mem_countableGenerate_iff.1 (eventually_theories.1 h)
  choose u c e using sub
  exact ((eventually_countable_ball count).2 fun _ m => polars_mem (Submodule.subset_span (c m))).mono fun H k X Y V _ _ _ =>
    le (fun _ m => (e m).le ⟨⟨_, k _ m⟩, c m, rfl⟩) ⟨_, _, _, _, _, _, _, _, _, rfl⟩

def LiesOn (Z : P → ℝ) (E : (Y.all.axes H).Mod V) : Prop := (theoryOf H V Y).LiesOn Z (ob E)

variable (pr w Z) in
def finite (E : (Y.all.axes H).Mod V) : ℝ := test pr (theoryOf H V Y) w Z euler (ob E)

variable (Z) in
structure IsBounded (a : ℝ) (t : (Y.all.axes H).Mod V → ℝ) : Prop where
  add ⦃A B C⦄ : IsExt A B C → LiesOn Z A → LiesOn Z B → LiesOn Z C → t B = t A + t C
  le ⦃E⦄ : LiesOn Z E → |t E| ≤ a * size ((convex P).polar H) E

theorem liesOn_iff {g : Deg H} (z : 0 ≤ g.1) {E : (Y.all.axes H).Mod V} : LiesOn g.1 E ↔ Large.Nil ((Y.all.cox H).form g) E.obj := (Y.all.cox H).liesOn_ord (g := g) z

variable (H V Y) in
theorem isTest_euler (Q) : (theoryOf H V Y).IsTest Q 1 euler := by
  refine ⟨fun A B C t _ _ _ => chi_additive _ _ 0 t, zero_le_one, fun {M} _ => ?_⟩
  rw [one_mul]
  exact (Frame.abs_chi_le_row (IsomorphismClass.out M) 0).trans ((row_le_size _ _).trans (size_polar _).le)

theorem isBounded_of {t} (h : (theoryOf H V Y).IsTest ((theoryOf H V Y).LiesOn Z) a t) : IsBounded Z a fun E : (Y.all.axes H).Mod V => t (ob E) :=
  ⟨fun _ _ _ e => h.1 (Tests.Cox.ext_ob_iff_isExt.2 e), fun E l => (h.le l).trans_eq (congrArg _ (Tests.Cox.mass_isoClass.trans (size_polar E).symm))⟩

theorem IsBounded.isTest {g : Deg H} {t : (Y.all.axes H).Mod V → ℝ} (h : IsBounded g.1 a t) (z : 0 ≤ g.1) (pos : 0 < a) {κ : Ranks.Kind (Y.all.deg H)}
    (m : (Y.all.cox H).form g ∈ κ.kill) (θ) : κ.IsTest ((convex P).polar H) θ 0 (t · / a) :=
  have lies {E : (Y.all.axes H).Mod V} (k : κ.Has ((convex P).polar H) E) : LiesOn g.1 E :=
    (liesOn_iff z).2 (Tests.Mods.nil_of_kills (Grand.GradedComplexes.kills_id.2 (congrArg (·.hom) (k.kill _ m))))
  ⟨fun _ _ _ e x y z => by rw [← add_div, ← h.add e (lies x) (lies y) (lies z)], fun _ k => by
    rw [zero_mul, add_zero, abs_div, abs_of_pos pos, div_le_iff₀' pos]; exact h.le (lies k)⟩

end

theorem hasNorm_of {ι : Type} {l : Filter ι} {Y : ι → X.Over} {H : ι → _} {V : ι → Type} [∀ i, Ring (V i)] [∀ i, Algebra ℚ (V i)] [∀ i, BigLength (V i)]
    {𝒞 : ∀ i, ((Y i).all.axes (H i)).Mod (V i) → Prop} {t}
    (h : ∀ᶠ i in l, IsBounded Z a (t i) ∧ ∀ E, 𝒞 i E → LiesOn Z E) : Hodge.HasNorm l (fun i => (convex P).polar (H i)) 𝒞 t a :=
  fun _ _ mem _ z => (h.and mem).mono fun _ k => le_add_of_le_of_nonneg (k.1.1.le (k.1.2 _ k.2)) z.le

variable (d N) in
theorem exists_isBounded [IsGauss (Grand.Fld n)] (h : Infinity.True.IsFamily pr) (rank : 2 ≤ frank n) : ∃ (B : P → ℝ) (q : ℕ), IsConvex B ∧ ∀ {w : Lattices n N → ℝ} {σ},
    IsRapid w σ → ∃ C, ∀ {Z}, IsSpecial Z N pr → ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} (Y : X.Over) (V : Type) [Ring V] [Algebra ℚ V] [BigLength V],
      ∀ R ≥ (1 : ℝ), IsConvex (R • H.1 - B) →
      IsBounded (Y := Y) (H := H) (V := V) Z (C * R ^ q) (finite pr w Z) := by
  obtain ⟨B, c, k⟩ := exists_norm_falls N h rank
  obtain ⟨e, q, E, k⟩ := k d
  refine ⟨B, q, c, fun v => (v.3 e).elim fun A falls => ⟨E * A, fun z => ?_⟩⟩
  filter_upwards [polars_values (k (ρ := id) (fun _ => id) z v falls), polars_mem (Submodule.subset_span c)] with H k m X Y V _ _ _ R one dom
  exact isBounded_of ((k Y V R one ⟨⟨_, sub_mem (R • (convex P).polar H).2 m⟩, dom, rfl⟩ (isTest_euler ..)).of_le (le_of_eq (by ring)))

variable {K F F' : Type} [OpField K] [Algebra ℚ K] [OpField F] [Consts K F] [HasPoints K F] [OpField F'] [Consts K F'] [HasPoints K F'] {ρ : P' → P}
  {f : X.Hom X' (· ∘ ρ)} {c : Change X.k X.F K F} {c' : Change X'.k X'.F K F'} (e : f.Extends c c')

variable (ρ H H') in
structure SameDegrees : Prop where
  mem : H.1 ∘ ρ ∈ Deg H'
  ample : ∃ c > (0 : ℝ), IsConvex (H.1 ∘ ρ - c • H'.1)

abbrev pushforwardComplex (m : SameDegrees H H' ρ) : ((Summit.Model.Over.mk (X := X') K F' c').all.axes H').Mod V ⥤ ((Summit.Model.Over.mk (X := X) K F c).all.axes H).Mod V :=
  direct (A := (Summit.Model.Over.mk (X := X') K F' c').all.rich H') (e.isProper m.mem).axes m.ample

theorem LiesOn.push (m : SameDegrees H H' ρ) {D : P → ℝ} (mem : D ∈ Deg H) (z : 0 ≤ D) {E} (l : LiesOn (V := V) (D ∘ ρ) E) : LiesOn D ((pushforwardComplex e m).obj E) := by
  have z' : 0 ≤ (f.isPull.deg m.mem ⟨D, mem⟩).1 := fun _ => z _
  refine (liesOn_iff (g := ⟨D, mem⟩) z).2 (nil_direct _ _ rfl ?_ ((liesOn_iff z').1 l))
  exact (congrArg _ (ite_eq_left z)).trans (((e.map m.mem).alg_of (g := ⟨D, mem⟩) (Tests.Filtration.one _ z)).trans ((congrArg _ (map_one _)).trans (ite_eq_left z').symm))

variable (d) in
theorem finite_push (h : IsSpecial Z N pr) (v : IsRapid w σ) (pulls : Exact.Pulls ρ) (h' : IsSpecial (Z ∘ ρ) N (pr ∘ ρ)) :
    ∃ S ∈ polars P, ∃ S' ∈ polars P', ∀ H ∈ S, ∀ H' ∈ S', ∀ (m : SameDegrees H H' ρ) {X : Summit.Model P d} {X' : Summit.Model P' d} {f : X.Hom X' (· ∘ ρ)} (Y : X'.Over)
      {F : Type} [OpField F] [Consts Y.K F] [HasPoints Y.K F] {c : Change X.k X.F Y.K F} (e : f.Extends c Y.change) {V : Type} [Ring V] [Algebra ℚ V] [BigLength V] (E : (Y.all.axes H').Mod V),
        LiesOn (Z ∘ ρ) E → finite pr w Z ((pushforwardComplex e m).obj E) = finite (pr ∘ ρ) w (Z ∘ ρ) E := by
  obtain ⟨_, x, _, y, k⟩ := eventually_prod_iff.1 (h.functor (d := d) (d' := d) v pulls (ρ' := id) (fun _ => id) h' h)
  obtain ⟨_, y, _, z, k'⟩ := eventually_prod_iff.1 y
  refine ⟨_, (x.comap Deg).and (polars_values z), _, polars_values y, fun H a H' b m X X' f Y F _ _ _ c e V _ _ _ E l => ?_⟩
  have key (E : (Y.all.axes H').Mod V) : ob ((pushforwardComplex e m).obj (ob E).out) = ob ((pushforwardComplex e m).obj E) := ob_eq_ob_iff_nonempty_iso.2 ⟨Functor.mapIso _ (Tests.Cox.outIso E)⟩
  rw [finite, ← key]
  refine k a.1 (k' (b Y V) (a.2 (Summit.Model.Over.mk (X := X) Y.K F c) V)) (G := fun M : IsomorphismClass _ _ => ob ((pushforwardComplex e m).obj M.out))
    ⟨fun {u} i => ⟨(Y.all.cox H').mem_div.2 ⟨f.isPull.deg m.mem ⟨u, i⟩, rfl⟩, ((Summit.Model.Over.mk (X := X) Y.K F c).all.cox H).mem_div.2 ⟨⟨u, i⟩, rfl⟩⟩,
      fun t _ _ => Tests.Cox.ext_ob_iff_isExt.2 (IsExt.map t _), fun {u M} i _ => ?_, fun {D M} i z _ l => LiesOn.push _ m i z (by rwa [LiesOn, Tests.Cox.isoClass_out])⟩
    (isTest_euler ..) (isTest_euler ..) (fun M _ => Period.Local.euler_ob_eq_chi.trans ?_) _ l
  · change ob ((pushforwardComplex e m).obj (IsomorphismClass.twist ((Y.all.cox H').deg ((Y.all.cox H').ord (f.isPull.deg m.mem ⟨u, i⟩))) M).out) =
      IsomorphismClass.twist (((Summit.Model.Over.mk (X := X) Y.K F c).all.cox H).deg (((Summit.Model.Over.mk (X := X) Y.K F c).all.cox H).ord ⟨u, i⟩)) _
    rw [Tests.Cox.deg_ord, Tests.Cox.deg_ord, twist_direct]; exact key _
  · simp only [Large.chi, hl_directImage, map_zero, euler]

end FormsAsCovers.Summit.Robustness
