import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.Flatness
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.StagesAndLimit

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Topology Finset SlopeInstability Plane
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}
  {F : Type} [Finite F]

namespace PackedEnsembleMember
variable {unit : ℕ+} {sites : Set Site} (s : PackedEnsembleMember k e unit sites) (j : ℕ) (x : Fin 2 → e.ideal) {N : s.Sub F}

abbrev centred : Adding L := adding s.ω.toSheaf sites (ShiftEquivariantMap.ofMatrix e.ideal s.L x) ((s.setting.chern j).1 (ShiftEquivariantMap.ofMatrix e.ideal s.L x))

theorem centred_deg (N : s.Sub F) : (s.centred j x).deg N = s.ω.vars.deg (s.probe x) N - ((s.chern j).1 x + s.centre.1 x) * rk N := rfl

theorem ht_packed_le (h : Forms e (Fin 2)) (f : s.ω.vars.Fin (s.probe x) N) (o : On sites N) (has : (s.piece j h).Has (s.packed N)) {ε : ℝ} (pos : 0 < ε) :
    (s.piece j h).ht x (s.packed N) ≤
      ((s.centred j x).deg (.pi fun p : F × offsets k (unit * unit) => (s.chain j).1.fibre (place s.A s.point p.2)) - (s.centred j x).deg N) / s.bulk +
        Nat.card F * (ε * (s.piece j h).size + ε⁻¹ * ((s.piece j h).size * (dirs e _).ev (.inl x) (s.chern j - h) ^ 2)) := by
  rw [show (dirs e _).ev (.inl x) (s.chern j - h) = (s.chern j).1 x - h.1 x from rfl]
  have on : On sites (.pi fun p : F × offsets k (unit * unit) => (s.chain j).1.fibre (place s.A s.point p.2)) := Class.pi _ fun p => (s.fair p.2).on j
  have r : 0 ≤ rk (s.packed N) - rk ((s.step j).pow F) := sub_nonneg.2 (rk_mono has.bot_le)
  have r' : rk (s.packed N) - rk ((s.step j).pow F) ≤ Nat.card F * (s.piece j h).size :=
    (sub_le_sub_right (rk_mono has.le_top) _).trans_eq (by simp only [rk_pow, Flat.Piece.size, mul_sub, piece_lo])
  rw [show (s.piece j h).ht x (s.packed N) = s.ω.vars.deg (s.probe x) ((s.step j).pow F) - s.ω.vars.deg (s.probe x) (s.packed N) +
    (h.1 x + s.centre.1 x) * (rk (s.packed N) - rk ((s.step j).pow F)) from rfl, centred_deg, centred_deg]
  have le (u : ℝ) : -u ≤ ε + ε⁻¹ * u ^ 2 := le_of_mul_le_mul_left (by rw [mul_add, mul_inv_cancel_left₀ pos.ne']; nlinarith [sq_nonneg (ε + u)]) pos
  have := mul_le_mul (le ((s.chern j).1 x - h.1 x)) r' r (by positivity)
  rw [← s.packed_step j, rk_packed o, rk_packed on] at this ⊢
  rw [deg_packed f o, deg_packed (Class.pi _ fun p => (s.subquotient_chain_fibre (le_refl j) x p.2).left) on]
  linear_combination this

end PackedEnsembleMember

theorem Scene.ht_le {D : ℝ} (S : Scene k e D) {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {Λ : S.stages.Limit (hyperfilter ℕ) k K} {W} (g : Λ.Gives W)
    {X : S.layout.Family F} {Y} (h : (S.limit Λ).To X Y) {x} {a : ℕ → ℝ} {C : ℝ} (t : Tendsto a (hyperfilter ℕ) (𝓝 C))
    (fin : ∀ n j v, (S.seat n j.1).ω.vars.Fin ((S.seat n j.1).probe v) (X n j))
    (l : ∀ᶠ n in hyperfilter ℕ, S.layout.sum n (fun j => (((S.seat n j.1).centred j.2 x).deg (S.layout.bot (F := F) n j) -
      ((S.seat n j.1).centred j.2 x).deg (X n j)) / Nat.card (S.layout.Offset n)) ≤ a n) : W.Fin x Y ∧ W.ht x Y ≤ C := by
  obtain ⟨has, h⟩ : S.Has X ∧ Λ.To (S.packed X) Y := h
  have sum (W : Flat.Stage c (Fin 2 → e.ideal)) {X : W.J → L.Sub F} {g u : W.J → ℝ} {b ε δ a v : ℝ} (size : W.size = 1) (p : W.sum g ≤ a)
      (q : W.sum (fun j => (W j).size * u j) = v) (l : ∀ j, (W j).ht x (X j) ≤ g j + b * (ε * (W j).size + δ * ((W j).size * u j))) :
      W.ht x X ≤ a + b * (ε * 1 + δ * v) := by
    grw [← size, ← p, ← q, Flat.Stage.ht]
    simp only [Flat.Stage.size, Flat.Stage.sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (l j) (W.nonneg j)).trans_eq (by ring)
  have key (ε : ℝ) (pos : 0 < ε) : W.Fin x Y ∧ W.ht x Y ≤ C + Nat.card F * (ε * 1 + ε⁻¹ * 0) := by
    refine g.ht_le_of_tendsto h ⟨h.has, fun n j v => PackedEnsembleMember.fin_packed (fin n j v)⟩ (l.mono fun n l => ?_)
      (t.add (((((S.tendsto_near ((dirs e _).ev (.inl x))).mono_left Nat.hyperfilter_le_atTop).const_mul ε⁻¹).const_add (ε * 1)).const_mul _))
    refine sum (S.stages n) (S.size_eq n) ((S.sum_div n _).trans_le l) (S.sum_size n _) fun j => ?_
    have := (S.seat n j.1).ht_packed_le j.2 x (S.near n j) (fin n j x) (has n j).mem.1 (h.has.has n j) pos
    exact this
  refine ⟨(key 1 one_pos).1, le_of_forall_pos_le_add fun δ pos => ?_⟩
  obtain ⟨ε, pos, l⟩ := exists_pos_mul_lt pos (Nat.card F)
  linarith only [(key ε pos).2, l]

end GaussianFoundations.Points.Construction.Transport
