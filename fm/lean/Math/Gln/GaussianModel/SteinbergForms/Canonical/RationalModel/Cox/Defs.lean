import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.LowenheimSkolem
import Gln.GaussianModel.SteinbergForms.Crossing.Gauge.FreeGauge

namespace SteinbergForms.Filling

open GaussianFoundations Maass RankTwoForms ValuedField Filter Lifting
open SteinbergRankThree (Bop)
open scoped NNRat

variable [SteinbergRankThree.Datum] {n q : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Z : Y.Pt → Bool} {S T : Set Site} {D : Divisor n} {f : Y.Germ}

variable (Y Z q S) in
structure Cutting where
  scheme : Scheme n
  cut : scheme.Cut q
  φ : scheme.B →+* Y.Germ
  δ : ℝ
  pos : 0 < δ
  germ (s : scheme.B) : φ s ∈ Y.germs S
  scalar : φ cut.ϖ = (pw δ : Y.Pt → Bop K)
  mem {p t w} {s : scheme.B} : s ∈ cut.ideal p t w → φ s ∈ Y.sec S (.std n (w ·)) ∧ Y.Low (if Z · = p then t * δ else 0) (φ s)
  unit (e : Exp n) : ∃ u : Y.Germˣ, u = φ (scheme.mono e) ∧ u.1 ∈ Y.sec S (Poles.ofExp e).gap ∧ u⁻¹.1 ∈ Y.sec S (-(Poles.ofExp e).gap)

def Fibre.HasScheme (Y : Fibre n K) (Z : Y.Pt → Bool) (q : ℕ) : Prop := ∀ S : Set Site, S.Countable → Nonempty (Cutting q Y Z S)

omit [SteinbergRankThree.Datum] [NeZero n] in
theorem Poles.ofExp_coord (k) (i : Fin n) : ofExp (Scheme.coord k i) = axis k i := by simp [Scheme.coord]

omit [NeZero n] in
theorem Fibre.eventually_off {a} (m : a ∈ Y.forms D) (o : Off S a) : ∀ᶠ U in Site.large, Off (U \ S)ᶜ a :=
  let ⟨_, c, h⟩ := Y.exists_on m; (Site.eventually_subset c).mono fun U l y => (((h y).mono l).inter (o y)).mono (compl_compl (U \ S)).ge

omit [NeZero n] in
theorem Fibre.eventually_sec : ∀ᶠ U in Site.large, f ∈ Y.sec S D → f ∈ Y.sec (U \ S)ᶜ D :=
  eventually_imp_distrib_left.2 fun ⟨a, i, o, e⟩ => (Y.eventually_off i.mem o).mono fun _ o => ⟨a, i, o, e⟩

omit [NeZero n] in
theorem Fibre.eventually_germs : ∀ᶠ U in Site.large, f ∈ Y.germs S → f ∈ Y.germs (U \ S)ᶜ :=
  eventually_imp_distrib_left.2 fun ⟨a, ⟨⟨D, m⟩, o⟩, e⟩ => (Y.eventually_off m o).mono fun _ o => ⟨a, ⟨⟨D, m⟩, o⟩, e⟩

namespace Cutting

variable (C : Cutting q Y Z S)

theorem mem_sec {w s} (m : s ∈ C.scheme.sec w) : C.φ s ∈ Y.sec S (.std n (w ·)) := (C.mem ((C.cut.ideal_zero true w).ge m)).1

abbrev action (le : Y.sites ⊆ S) : Gauge.Action Y Z S C.scheme.nets C.cut.parts := { C with
  le
  mem m := by simpa [Divisor.hodge] using C.mem_sec m
  unit k i := Poles.ofExp_coord k i ▸ C.unit _
  scalar := ⟨Bop.power K C.δ, by simp, C.scalar, fun _ _ _ => (Bop.on_power ∅ _).act_diag_le (by simp) (Bop.norm_power _).le⟩
  low m := by simpa using (C.mem m).2 }

theorem exists_countable (c : S.Countable) : ∃ U : Set Site, U.Countable ∧ U.Nonempty ∧ Disjoint S U ∧
    ∃ C' : Cutting q Y Z Uᶜ, Countable C'.scheme.B ∧ C'.φ.range ≤ C.φ.range := by
  obtain ⟨A, γ, f, count, mono, ϖ, mem⟩ := Canonical.Model.exists_countable C.cut
  choose u eq a b using C.unit
  obtain ⟨x, out⟩ := (Set.ne_univ_iff_exists_notMem S).1 fun e => Set.not_countable_univ (e ▸ c)
  have sec (f D) := Y.eventually_sec (f := f) (S := S) (D := D)
  obtain ⟨U, c, i, h, k⟩ := Site.exists_large <| (Site.eventually_subset (Set.countable_singleton x)).and <| (eventually_countable_forall.2 fun s =>
    (Y.eventually_germs (f := C.φ (f s)) (S := S)).and (eventually_countable_forall.2 fun w : Lifting.Weight => sec (C.φ (f s)) (.std n (w ·)))).and
      (eventually_countable_forall.2 fun e => (sec (u e) (Poles.ofExp e).gap).and (sec (u e)⁻¹.1 (-(Poles.ofExp e).gap)))
  exact ⟨U \ S, c.mono Set.sdiff_subset, ⟨x, i rfl, out⟩, Set.disjoint_sdiff_right, ⟨A, γ, C.φ.comp f, _, C.pos, fun s => (h s).1 (C.germ _), (congrArg C.φ ϖ).trans C.scalar,
    fun m => (C.mem (mem _ _ _ _ m)).imp_left ((h _).2 _), fun e => ⟨u e, (eq e).trans (congrArg C.φ (mono e).symm), (k e).1 (a e), (k e).2 (b e)⟩⟩, count, fun _ ⟨s, e⟩ => ⟨f s, e⟩⟩

end Cutting

end SteinbergForms.Filling
