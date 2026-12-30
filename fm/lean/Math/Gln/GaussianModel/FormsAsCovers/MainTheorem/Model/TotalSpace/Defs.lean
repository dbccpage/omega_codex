import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.CompositumCharts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Tower
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.PolytopeLimits
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.ToricNumberLimits

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Graph Filter

structure Counted (P : Type) {d : ℕ} [Meets d P] extends Source (d + 1) where
  val : P → Val toSource.E
  mem_units (u : P → ℝ) : u ∈ units P ↔ ∃ ψ, (val · ψ) = u
  computes : Computes toSource.numbers val
  separable : ∃ s : Set toSource.E, s.Countable ∧ ∀ ψ, ∀ ε > 0, ∃ χ ∈ s, ∀ p, |val p χ - val p ψ| ≤ ε * weak p

namespace Counted
variable {P : Type} {d : ℕ} [Meets d P] (W : Counted P)

structure Atlas where
  piece : ℕ → W.Piece
  mono : Monotone (piece · |>.V)
  base {m n : ℕ} : m ≤ n → Tendsto (piece m).chart.base Variety.late ((piece n).chart.variety.sections 0)
  dense (ψ) : ∀ ε > 0, ∃ n, ∃ χ ∈ (piece n).V, ∀ p, |W.val p χ - W.val p ψ| ≤ ε * weak p

variable {W} in
theorem Atlas.exists_polytope (A : W.Atlas) {D : P → ℝ} (c : IsConvex D) {ε : ℝ} (pos : 0 < ε) :
    ∃ n Q, IsPolytope Q ∧ ∀ p, |Q ((W.val p).comp (A.piece n).V.subtype.toAddMonoidHom) - D p| ≤ ε * weak p := by
  obtain ⟨K, ⟨s, ne, unit, e⟩, near⟩ := Meets.dense c _ (half_pos pos)
  have (u : s) : ∀ᶠ n in atTop, ∃ χ : (A.piece n).V, ∀ p, |W.val p χ - u.1 p| ≤ ε / 2 * weak p := by
    obtain ⟨ψ, e⟩ := (W.mem_units _).1 (unit u u.2)
    obtain ⟨m, χ, i, l⟩ := A.dense ψ _ (half_pos pos)
    exact eventually_atTop.2 ⟨m, fun n k => ⟨⟨χ, A.mono k i⟩, e ▸ l⟩⟩
  obtain ⟨n, h⟩ := (eventually_all.2 this).exists
  choose χ l using h
  refine ⟨n, fun G => s.attach.sup' ne.attach (G <| χ ·), .fun_finsetSup' _ fun _ _ => by fun_prop, fun p => ?_⟩
  have a : (s.attach.sup' ne.attach (W.val p <| χ ·)) ≤ K p + ε / 2 * weak p :=
    Finset.sup'_le _ _ fun u _ => by linarith [(abs_le.1 (l u p)).2, (Finset.le_sup' (fun v : P → ℝ => v p) u.2).trans (e p).ge]
  have b : K p ≤ (s.attach.sup' ne.attach (W.val p <| χ ·)) + ε / 2 * weak p := e p ▸
    Finset.sup'_le _ _ fun u m => by linarith [(abs_le.1 (l ⟨u, m⟩ p)).1, Finset.le_sup' (W.val p <| χ ·) (s.mem_attach ⟨u, m⟩)]
  have := abs_le.1 (near p)
  change |s.attach.sup' ne.attach (W.val p <| χ ·) - _| ≤ _
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {W} in
abbrev Atlas.model (A : W.Atlas) : Model P (d + 1) where
  k := W.K
  F := W.F
  E n := (A.piece n).V
  chart n := (A.piece n).chart
  val n p := (W.val p).comp (A.piece n).V.subtype.toAddMonoidHom
  unit _ ψ := (W.mem_units _).2 ⟨ψ, rfl⟩
  mono l := ⟨(Submodule.inclusion (A.mono l)).toAddMonoidHom, ⟨fun _ => (Source.Piece.x ..).trans (Eq.symm (Source.Piece.x ..)), by simpa using A.base l⟩, fun _ => rfl⟩
  weak := weak
  le_weak := le_weak
  dense c _ := A.exists_polytope c
  vol := Tests.volume
  vol_eq {n Q} q := by
    have := W.computes (j := d + 1) fun _ => (q.comp (A.piece n).V.subtype.toAddMonoidHom).toric
    simp only [Fin.prod_const] at this
    refine ((A.piece n).chart.vol_eq q).trans ?_
    rw [(A.piece n).numbers, Numbers.comap_num, map_pow, Chow.map_of _ q.toric, ← this]; rfl
  vol_near {u} c ε q := by
    by_contra! no
    choose v k near far using fun n : ℕ => no (1 / (n + 1)) (by positivity)
    have w : Tests.Weakly atTop v u := fun δ z => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z).mono fun n l p =>
      (near n p).trans (mul_le_mul_of_nonneg_right l (weak_pos p).le)
    exact ((w.volume k c).eventually (eventually_abs_sub_lt _ q)).exists.elim (far · |>.not_gt)

structure CountableUnitData where
  units : W.Piece → Set W.E
  first : Set (Set W.Term)
  later : W.Piece → Set (Set W.Term)
  countable : first.Countable ∧ ∀ B, (units B).Countable ∧ (later B).Countable

variable {W} in
structure Atlas.Obeys (A : W.Atlas) (D : W.CountableUnitData) : Prop where
  units (m) : ∀ ψ ∈ D.units (A.piece m), ∃ n, ψ ∈ (A.piece n).V
  first (n) : (A.piece n).Narrows D.first
  later {m n} : m < n → (A.piece n).Narrows (D.later (A.piece m))

def models : Filter W.Atlas := .countableGenerate (.range fun D : W.CountableUnitData => {A | A.Obeys D})

instance : CountableInterFilter W.models := inferInstanceAs (CountableInterFilter (.countableGenerate _))

variable {W} in
theorem CountableUnitData.eventually (D : W.CountableUnitData) : ∀ᶠ A in W.models, A.Obeys D := CountableGenerateSets.basic ⟨D, rfl⟩

theorem eventually_mem (ψ : W.E) : ∀ᶠ A in W.models, ∀ᶠ n in atTop, ψ ∈ (A.piece n).V :=
  (CountableUnitData.eventually ⟨fun _ => {ψ}, ∅, fun _ => ∅, by simp⟩).mono fun A h => eventually_atTop.2 ((h.units 0 ψ rfl).imp fun _ m _ l => A.mono l m)

theorem eventually_narrows {S : Set (Set W.Term)} (c : S.Countable) : ∀ᶠ A in W.models, ∀ n, (A.piece n).Narrows S :=
  (CountableUnitData.eventually ⟨fun _ => ∅, S, fun _ => ∅, by simpa⟩).mono fun _ => Atlas.Obeys.first

end Counted
end FormsAsCovers.Summit
