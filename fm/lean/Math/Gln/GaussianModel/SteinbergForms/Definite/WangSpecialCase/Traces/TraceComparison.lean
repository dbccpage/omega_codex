import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Traces.TwistingAutomorphism
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Traces.GeometricSides
import Gln.GaussianModel.SteinbergForms.Definite.Traces.Main

noncomputable section
namespace SteinbergForms.Definite.Wang.Twisted
open Definite.Traces MeasureTheory Finset
open scoped ENNReal
set_option maxSynthPendingDepth 3
variable [Datum] {U : Wide} {e ψ : LeafGroup → ℝ} {h : (Full D)ˣ}

variable (U) in
def Commutes (ψ : LeafGroup → ℝ) (h : (Full D)ˣ) : Prop := ∀ k ∈ U.group, ∀ g : NormOneGroup D FullAdeleRing, g.1 = h * k * h⁻¹ * k⁻¹ → ∀ u, ψ (u * Full.toGc g) = ψ u

def bracket (h k : (Full D)ˣ) : NormOneGroup D FullAdeleRing := ⟨h * k * h⁻¹ * k⁻¹, show unitReducedNorm _ = 1 by simp⟩

variable (U) in
structure Suits (ψ : LeafGroup → ℝ) (h : (Full D)ˣ) : Prop where
  tame : Tame ψ
  mem : h ∈ U.group
  keeps {k} : k ∈ U.group → ∀ u, ψ (LeafGroup.conj (Full.toAddr k) u) = ψ u
  commutes : Commutes U ψ h
  dominant (g) : ψ (Full.toGc g) ≠ 0 → Dominant (U.P.full.slAt g).1

theorem suits_power (t : IsTest U e) (mem : h ∈ U.group) (comm : Commutes U e h) (k) : Suits U (power U e k) h := by
  refine ⟨tame_power t k, mem, fun {h} p => ?_, fun x p g q u => ?_, ?_⟩
  · have first (u) : power U e 0 (LeafGroup.conj (Full.toAddr h) u) = power U e 0 u := by
      obtain ⟨⟨c, a⟩, d, b⟩ := And.intro (U.iwahori (inv_mem p)) (U.iwahori p)
      obtain ⟨α, neat, eq⟩ := exists_preservesCorners_toGL_eq_conj a (d := d) (by rwa [map_inv, inv_inv])
      have s (g) : LeafGroup.conj (Full.toAddr h) (spare U (α g)) = spare U g := by
        have : h * U.P.full.gl (α g).toGL * h⁻¹ = U.P.full.gl g.toGL := by rw [Split.conj_gl, eq, map_inv]; congr 1; group
        replace this := congrArg Full.toAddr this
        rw [map_mul, map_mul, map_inv] at this
        exact (LeafGroup.conj_toGc ..).trans (congrArg G.toGc (Subtype.ext this))
      refine .trans (sum_congr rfl fun i _ => ?_) <| (word U).keeps (f := fun g => e ((spare U g)⁻¹ * u)) neat fun k z g => by
        simp only [map_mul, mul_inv_rev, mul_assoc, level_left t z]
      rw [← t.keeps (_ * u) p, map_mul, map_inv, s]
    induction k with
    | zero => exact first
    | succ k last =>
      intro u
      have := (tame_power t k).continuous; have := (tame_power t 0).continuous
      change ∫ w, _ * power U e 0 _ = ∫ w, _ * power U e 0 _
      conv_lhs => rw [← (LeafGroup.measurePreserving_conj (Full.toAddr h)).map_eq, integral_map (by fun_prop) (by fun_prop)]
      simp only [← map_inv, ← map_mul, first, last]
  · cases k <;> simp only [power, conv, ← mul_assoc, comm x p g q]
  have mul {g h} (a : Dominant (U.P.full.slAt h).1) (b : Weak (U.P.full.slAt (h⁻¹ * g)).1) : Dominant (U.P.full.slAt g).1 := by
    rw [← mul_inv_cancel_left h g, map_mul]; exact a.mul b
  have first (g) (z : power U e 0 (Full.toGc g) ≠ 0) : Dominant (U.P.full.slAt g).1 := by
    obtain ⟨i, -, z⟩ := exists_ne_zero_of_sum_ne_zero z
    exact mul (h := U.P.full.sl ((word U).g i)) (by rw [Split.slAt_sl]; exact (exists_coxeter U.p).choose_spec i)
      (weak_of_iwahori (t.iwahori_support (by rwa [map_mul, map_inv])))
  induction k with
  | zero => exact first
  | succ k last =>
    intro g z
    obtain ⟨h, z⟩ := Full.isOpenQuotientMap_toGc.surjective.exists.1 (exists_ne_zero_of_integral_ne_zero z)
    exact mul (last h (left_ne_zero_of_mul z)) (first _ (by rw [map_mul, map_inv]; exact right_ne_zero_of_mul z)).weak

open Classical in
def along (h : (Full D)ˣ) (ψ : LeafGroup → ℝ) (u : Addrˣ) : ℝ≥0∞ := if m : (Full.toAddr h)⁻¹ * u ∈ G then .ofReal (ψ (G.toGc ⟨_, m⟩)) else 0

theorem along_eq {u} (g : G) (e : Full.toAddr h * g = u) : along h ψ u = .ofReal (ψ (G.toGc g)) := by simp [along, ← e]

theorem along_cases (h u) : (∃ g : NormOneGroup D FullAdeleRing, Full.toAddr h * Full.toG g = u) ∨ ∀ v, unitReducedNorm v = unitReducedNorm u → along h ψ v = 0 := by
  refine (em ((Full.toAddr h)⁻¹ * u ∈ G)).imp (fun m => (Full.toG_surjective ⟨_, m⟩).imp fun _ e => by rw [e, mul_inv_cancel_left]) fun m v e => ?_
  simp only [along, show (Full.toAddr h)⁻¹ * v ∉ G from fun (k : unitReducedNorm _ = 1) => m (show unitReducedNorm _ = 1 by rwa [map_mul, ← e, ← map_mul]), reduceDIte]

def ofGamma {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {a} (δ : Coset B a) : Gamma B ≃ Coset B a :=
  (Equiv.mulLeft δ.1).subtypeEquiv fun γ => show Orbits.norm γ = 1 ↔ Orbits.norm (δ.1 * γ) = a by rw [map_mul, δ.2, mul_eq_left]

theorem Lift.mass_twist (L : Lift h) : (frame U).c * (L.twist.mass fun x => .ofReal ((frame U).lift ψ x)) = trace L.a (along h ψ) := by
  simp only [Twist.mass, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← ENNReal.tsum_mul_left]
  refine lintegral_congr fun x => .trans (tsum_congr fun γ => ?_) ((ofGamma (L.pick D)).tsum_eq _)
  rw [Frame.lift, ite_eq_left (by trivial), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 (Frame.pos _))]
  refine (along_eq (Full.toG _) ?_).symm
  have e (δ) : Orbits.copy.unit δ = Full.toAddr (Alg.unitOf FullAdeleRing δ) := Units.ext (Full.addr_of _).symm
  change _ * Full.toAddr (((Alg.unitOf FullAdeleRing (L.pick D).1)⁻¹ * x.1 * h)⁻¹ * Alg.unitOf FullAdeleRing γ.1 * x.1) = (Full.toAddr x)⁻¹ * Orbits.copy.unit ((L.pick D).1 * γ.1) * Full.toAddr x
  simp only [e, map_mul, map_inv]; group

theorem Lift.mass_twist' (L : Lift h) {S} (ne) : (L.twist'.mass fun x => .ofReal ((frameAt U (S := S) ne).lift ψ x)) = traceAt L.R S (along h ψ) := by
  simp only [traceAt, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (volume_parahoric ne).1), ← ENNReal.tsum_mul_left]
  refine lintegral_congr fun x => .trans (tsum_congr fun γ => ?_) ((ofGamma (L.pick D')).tsum_eq _)
  rw [cell, orbital, along_eq ((L.twist'.τ x)⁻¹ * Γ.diag γ * x).1, show x.2⁻¹ * L.R.toSL (ofGamma (L.pick D') γ) * x.2 = ((L.twist'.τ x)⁻¹ * Γ.diag γ * x).2 by
    rw [L.R.toSL_eq (γ := L.pick D') (u := 1) (v := γ) (congrArg (· * γ.1) (one_mul (L.pick D').1).symm)]; simp [twist', mul_assoc]]
  swap
  · change _ * (((unitAddr (L.pick D').1)⁻¹ * x.1.1 * Full.toAddr h)⁻¹ * unitAddr γ.1 * x.1.1) = _ * unitAddr ((L.pick D').1 * γ.1) * _
    rw [map_mul]; group
  generalize (L.twist'.τ x)⁻¹ * Γ.diag γ * x = y
  dsimp only [Frame.lift]; split_ifs with k
  · rw [Set.indicator_of_mem (by exact k), ENNReal.ofReal_mul (by positivity), ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv (Frame.pos _),
      ← ENNReal.coe_toNNReal (volume_parahoric ne).2]; rfl
  · rw [Set.indicator_of_notMem (by exact k)]; simp

namespace Suits
variable (s : Suits U ψ h)
include s

theorem neg : Suits U (-ψ) h :=
  ⟨s.tame.neg, s.mem, fun p u => congrArg Neg.neg (s.keeps p u), fun k p g e u => congrArg Neg.neg (s.commutes k p g e u), fun g z => s.dominant g (neg_ne_zero.1 z)⟩

theorem measurable (y) : Measurable fun g : G => along h ψ (g.1⁻¹ * y * g) := by
  obtain ⟨x, rfl⟩ | z := along_cases (ψ := ψ) h y
  · have := s.tame.continuous
    rw [funext fun g : G => along_eq (G.conj (Full.toAddr h)⁻¹ g⁻¹ * Full.toG x * g) (by simp only [Subgroup.coe_mul, G.val_conj, Subgroup.coe_inv]; group)]
    exact (Continuous.measurable (by fun_prop)).ennreal_ofReal
  · rw [funext fun g : G => z (g.1⁻¹ * y * g) (by simp)]; exact measurable_const

theorem stable : Stable (along h ψ) := fun c => by
  obtain ⟨k, p, q⟩ := U.onto c
  refine ⟨k, q, fun u => ?_⟩
  obtain ⟨x, rfl⟩ | z := along_cases (ψ := ψ) h u
  swap; · rw [z u rfl, z _ (by simp)]
  have m := mul_mem (mul_mem (inv_mem s.mem) p) s.mem
  rw [along_eq _ rfl, along_eq (G.conj (Full.toAddr (h⁻¹ * k * h)) (Full.toG x) * (Full.toG (bracket h (h⁻¹ * k * h)))⁻¹)]
  · rw [← s.commutes _ m (bracket ..) rfl, ← Full.toGc_toG, ← map_mul, inv_mul_cancel_right, ← LeafGroup.conj_toGc, s.keeps m]
  rw [Subgroup.coe_mul, G.val_conj]
  change _ * (_ * (Full.toAddr (h * _ * h⁻¹ * _))⁻¹) = _
  simp only [map_mul, map_inv]; group

theorem regular (u) (z : along h ψ u ≠ 0) (f k) (two : 2 ≤ k) : reducedCharpoly u.1 ≠ f ^ k := fun e => by
  obtain ⟨x, rfl⟩ := (along_cases h u).resolve_right fun k => z (k u rfl)
  obtain ⟨c, w⟩ := (U.iwahori s.mem).imp fun _ => weak_of_iwahori
  have pos : 0 < ‖c‖ := norm_pos_iff.2 (left_ne_zero_of_mul (norm_pos_iff.1 w.pos))
  refine ((s.dominant x fun o => z (by simp [along_eq _ rfl, o])).mul (b := U.P.full.mat h)
    ⟨fun i j => by simpa [pos] using w.le i j, fun z => by simpa [pos] using w.lt z⟩).regular (f.map U.P.onX.val) two ?_
  rw [Matrix.charpoly_mul_comm, Split.val_slAt, ← U.P.onX_addr, ← U.P.onX_addr, ← map_mul, charpoly_eq_map_reducedCharpoly _ _ U.P.onX.mat_algebraMap, ← Polynomial.map_pow, ← e]; rfl

theorem mass_eq (L : Lift h) : (L.twist.mass fun x => .ofReal ((frame U).lift ψ x)).toReal =
    ∑ S ∈ faces 0, (traceAt L.R S (along h ψ)).toReal - ∑ S ∈ faces 1, (traceAt L.R S (along h ψ)).toReal := by
  have k := trace_eq L.R s.measurable (c := (frame U).c) (.trans (congrArg _ Measure.restrict_univ.symm) (frame U).map) s.stable s.regular
  have fin {k} (S) (p : S ∈ faces k) : traceAt L.R S (along h ψ) ≠ ∞ :=
    (L.mass_twist' (U := U) (nonempty_of_face p)).symm.trans_ne (L.twist'.mass_ne_top (Frame.tame _ s.tame) fun _ => Real.ofReal_le_enorm _)
  rw [← L.mass_twist (U := U), ← mul_add, ENNReal.mul_right_inj (ENNReal.coe_ne_zero.2 (Frame.pos _)) ENNReal.coe_ne_top] at k
  rw [← ENNReal.toReal_sum fin, ← ENNReal.toReal_sum fin, k,
    ENNReal.toReal_add (ENNReal.sum_ne_top.2 fin) (L.twist.mass_ne_top ((frame U).tame s.tame) fun _ => Real.ofReal_le_enorm _), add_sub_cancel_left]

theorem diagonal_eq (L : Lift h) {r : _ → ℝ} (k : ∀ S ne, r S = L.twist'.diagonal ((frameAt U (S := S) ne).lift ψ)) :
    L.twist.diagonal ((frame U).lift ψ) = ∑ S ∈ faces 0, r S - ∑ S ∈ faces 1, r S := by
  simp only [Twist.diagonal, Frame.lift_neg, L.mass_twist'] at k ⊢
  have e (j) := sum_congr rfl fun S (p : S ∈ faces j) => k S (nonempty_of_face p)
  rw [e, e, sum_sub_distrib, sum_sub_distrib, s.mass_eq, s.neg.mass_eq]; ring

end Suits
end SteinbergForms.Definite.Wang.Twisted
