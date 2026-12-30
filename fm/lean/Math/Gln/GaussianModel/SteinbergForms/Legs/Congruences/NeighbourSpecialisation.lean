import Gln.GaussianModel.SteinbergForms.Legs.Congruences.TruncatedLogarithms

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Topology
open Filter hiding Germ
open scoped NNReal

variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [DecidableEq ι] {P : QPlace} {S : Finset ι} {L ψ : Germ ι ι Qbar}

def short (S : Finset ι) (ψ : Germ ι ι Qbar) : Germ ι ι Qbar := ⟨fun i => if i ∈ S then X i else ψ i, fun i => by split_ifs <;> simp⟩

omit [Fintype ι] in
theorem short_apply (i) : short S ψ i = if i ∈ S then X i else ψ i := rfl

theorem jacobian_short (i j) : jacobian (short S ψ) i j = if i ∈ S then (1 : Matrix ι ι Qbar) i j else jacobian ψ i j := by
  rw [← Germ.jacobian_id, Germ.jacobian_apply, short_apply]; split_ifs <;> rfl

theorem short_inv (u : IsUnit (jacobian (short S ψ))) (i) (h : i ∉ S) : ψ.comp (short S ψ).inv i = X i := by simpa [short_apply, h] using inv_apply u i

omit [Fintype ι] in
theorem adapted_short {w : ι → ℝ} (p : ∀ i, 0 < w i) (l : ∀ i ∈ S, ∀ j, w i ≤ w j) (s : ∀ i ∉ S, L i = X i) : Adapted w L := adapted_of p fun i d n => by
  by_cases h : i ∈ S
  · exact (Finsupp.ne_iff.1 fun e : d = 0 => n (by simp [e])).imp fun j k => ⟨k, l i h j⟩
  · exact ⟨i, by simp_all [coeff_X], le_rfl⟩

theorem exists_straight (m : Maps P.v 1 1 ψ) {B : Matrix ι ι Qbar} (n : ∀ i j, P.v (jacobian ψ i j - B i j) ≤ P.v P.p) (z : ∀ i, ∀ j ∈ S, P.v (B i j) ≤ P.v P.p)
    (d : P.v (B.toSquareBlockProp (· ∉ S)).det = 1) :
    ∃ η, IsAut P.v η ∧ (∀ i ∉ S, ψ.comp η i = X i) ∧ ∀ i, ∀ j ∈ S, P.v (jacobian (ψ.comp η) i j) ≤ P.v P.p := by
  have g : IsIntegralGeneralLinear P.v (.of fun i j => if i ∈ S then (1 : Matrix ι ι Qbar) i j else B i j) := by
    refine ⟨fun i j => ?_, ?_⟩
    · rw [Matrix.of_apply]; split_ifs
      exacts [IsIntegralGeneralLinear.one.le i j, by simpa using P.v.map_sub_le (m.jacobian_le i j) ((n i j).trans P.v_lt.le)]
    rw [Matrix.twoBlockTriangular_det _ (· ∉ S) fun i a j b => by simp_all [ne_of_mem_of_not_mem (not_not.1 a) b], ← d]
    refine congrArg P.v ((congrArg₂ (· * ·) (congrArg Matrix.det ?_) ((congrArg Matrix.det ?_).trans Matrix.det_one)).trans (mul_one _)) <;> ext ⟨i, h⟩ j <;>
      simp_all [Matrix.toSquareBlockProp, Matrix.one_apply, Subtype.ext_iff]
  have a : IsAut P.v (short S ψ) := ⟨fun i => by rw [short_apply]; split_ifs; exacts [.X i, m i], (g.of_near fun i j => by
    rw [jacobian_short, Matrix.of_apply]; split_ifs; exacts [by simp, (n i j).trans_lt P.v_lt]).det⟩
  refine ⟨_, a.inv, short_inv a.isUnit, fun i j h => ?_⟩
  replace z (i) : P.v (jacobian ψ i j) ≤ P.v P.p := by simpa using P.v.map_add_le (n i j) (z i j h)
  rw [show jacobian (ψ.comp (short S ψ).inv) = jacobian ψ - jacobian (ψ.comp (short S ψ).inv) * (jacobian (short S ψ) - 1) by
    rw [mul_sub, ← Germ.jacobian_comp, Germ.comp_assoc, Germ.inv_comp a.isUnit]; simp]
  refine P.v.map_sub_le (z i) ((mul_le ((m.comp a.inv.maps).jacobian_le i) fun k => ?_).trans (one_mul _).le)
  rw [Matrix.sub_apply, jacobian_short]; split_ifs with c
  · simp
  · simp [(ne_of_mem_of_not_mem h c).symm, z]

variable [Finite α] {x y : Problem V ι α} {δ Δ w w₀ κ κ' N τ : ℝ} {D : ℕ}

theorem avoids (h : y.Avoids P S x) (X₀ : Chart P x) (Y₀ : Abelian.Model y.A y.Λ P) (gx : IsIntegralGeneralLinear P.v x.frame) (fl : Flat D (X₀.X.log.comp X₀.η)) (two : 2 ≤ D)
    (w0 : 0 < w₀) (lo : ∀ i, 2 * w₀ ≤ x.weight i) (hi : ∀ i, x.weight i ≤ D * w₀) (sl : DepthConstantConditions x 0 1 κ w N τ δ) (sm : κ * w < 1) (k0 : 0 ≤ κ') (k1 : κ' < κ)
    (big : 1 ≤ (κ - κ') * w₀ * P.p) (hΔ : ∀ a, 0 < x.order a → Δ < (κ' - κ * (1 - δ)) * x.order a) : y.Specialises P (.id _) x Δ δ := by
  obtain ⟨X₀, η, aη⟩ := X₀
  obtain ⟨Γ, Γ', U, B, l, l', inv, iU, dU, eB, zB, dB⟩ := h.lie
  have gy := gx.of_near fun i j => (h.frame i j).trans_lt P.v_lt
  have gT := gx.inv.mul gy
  have nT (i j) : P.v ((x.frame⁻¹ * y.frame - 1 : Matrix ι ι Qbar) i j) ≤ P.v P.p := by
    rw [← x.frame.nonsing_inv_mul gx.isUnit_det, ← mul_sub]; exact (mul_le (gx.inv.le i) (h.frame · j)).trans (one_mul _).le
  let X : Chart P x := ⟨X₀, _, aη.comp gy.isAut⟩
  let L := (Germ.ofMatrix y.frame⁻¹).comp (X.X.log.comp X.η)
  have fL : Flat D L := by simpa only [Germ.comp_assoc] using fl.conj gy.isUnit_det
  have jL := Tower.jacobian_eq_one fun i => deep_anti two (fL i)
  have lL : IsLog P.v L := ((isLog X₀).comp X.aut).linear _
  obtain ⟨Y, ψ, t, e, s, z⟩ : ∃ (Y : Chart P y) (ψ : _), Thin P (P.p ^ S.card) ψ ∧ (X.X.log.comp X.η).comp ψ = Y.X.log.comp Y.η ∧ (∀ i ∉ S, ψ i = .X i) ∧
      ∀ i, ∀ j ∈ S, P.v (jacobian ψ i j) ≤ P.v P.p := by
    obtain ⟨χ, a, e⟩ : ∃ χ, IsAut P.v χ ∧ Y₀.log.comp χ = (Germ.ofMatrix Γ).comp X₀.log := by revert Y₀; rw [h.A]; exact fun Y₀ => exists_aut _ _ l l' inv
    let Y : Chart P y := ⟨Y₀, _, a.comp (aη.comp (IsIntegralGeneralLinear.isAut ⟨iU, dU⟩))⟩
    obtain ⟨ψ, t, E⟩ := neighbour_thin h.toNeighbour Y X
    have j : y.frame * jacobian ψ = x.frame * B := by
      have o := Tower.jacobian_eq_one fun i => deep_anti two (fl i)
      simp only [X, Y, ← Germ.comp_assoc, e] at E
      rw [Germ.comp_assoc _ _ η] at E
      generalize X₀.log.comp η = M at E o
      simpa [o, eB] using congr(jacobian $E)
    obtain ⟨θ, a, k⟩ := exists_straight t.maps (fun i k => by
      simpa [sub_mul, mul_assoc, j, Matrix.nonsing_inv_mul_cancel_left _ _ gx.isUnit_det, P.v.map_sub_swap (B i k)] using mul_le (nT i) (t.maps.jacobian_le · k)) zB dB
    exact ⟨Y.comp a, _, by simpa using t.comp a.thin, by rw [← Germ.comp_assoc, E, Germ.comp_assoc]; rfl, k⟩
  have eY : L.comp ψ = Y.log := by rw [Chart.log, ← e, Germ.comp_assoc]
  obtain ⟨G, aG, -, fix, sh⟩ := exists_normal lL (eY ▸ Y.isLog) (jL ▸ isUnit_one) t.maps s z t
  replace sh : Shape P.v (powers P S) (fun _ => P.v P.p) (G.inv.comp ψ) := fun i => (sh i).imp fun u k => ⟨k.1, k.2.1, k.2.2.mono (by dsimp only; split_ifs <;> simp)⟩
  have r := related h.toLonger (neighbour_tame h.toNeighbour)
  have ad := adapted_short x.weight_pos h.long fix
  have κ0 := sl.κ0
  have hε {k} (p : 0 < k) (l : k ≤ κ) (i) : P.v P.p < disc (P.v P.p) k x.weight i := rpow_gt (lt_of_le_of_lt (by have := sl.w0; grw [sl.weight, l]) sm)
  have M {k} (l : κ - κ' ≤ k) (l' : k ≤ κ) : Maps P.v (disc (P.v P.p) k y.weight) (disc (P.v P.p) k y.weight) (short S Y.log) := fun i => by
    have p : 0 < k := by linarith
    have m := sh.maps (ρ := disc (P.v P.p) (k / 1) y.weight) ⟨fun i => NNReal.rpow_lt_one P.v_lt (mul_pos (by simpa) (y.weight_pos i)), fun i => r.disc_pow i ▸ hε p l' i⟩
    rw [funext r.disc_pow, div_one] at m
    have := (fL.maps two lL p.le lo hi (by grw [← l, big])).comp (Maps.comp (fun i => (ad i).le P.v_p_pos P.v_lt.le (by simpa using aG.maps i) p.le) m) i
    rw [aG.comp_inv, eY] at this
    rw [short_apply]; split_ifs with c
    exacts [.X i, this.mono (by simp [disc, h.weight, c])]
  have jZ : jacobian (short S Y.log) = 1 := by
    ext i j; rw [jacobian_short, ← eY, Germ.jacobian_comp, jL, one_mul]; split_ifs with c
    exacts [rfl, by rw [← Germ.jacobian_id, Germ.jacobian_apply, s i c]; rfl]
  refine (neighbour_lifts h.toNeighbour (Y := Y) (X := Chart.comp ⟨X₀, _, aη.comp gx.isAut⟩ aG) (ψ := G.inv.comp ((Germ.ofMatrix (x.frame⁻¹ * y.frame)).comp ψ))
    (sh.of_near fun i => (gT.isAut.maps.comp t.maps).pull_near t.maps (fun i => ?_) (aG.inv.maps i)) (fun _ => P.v_lt) ?_).up (fun _ => rfl) r sl (hε κ0 le_rfl) ?_ ?_
    k0 k1.le (by simpa using hΔ) le_rfl (by simpa using sl.share)
  · simpa [Germ.ofMatrix_apply, sub_smul, Matrix.one_apply] using IsBoundedOnPolydisc.sum (s := .univ) fun j _ => IsBoundedOnPolydisc.smul (c := 1) (nT i j) (t.maps j)
  · rw [← e]
    simp only [X, Chart.comp, Germ.comp_assoc, aG.comp_inv]
    rw [← Germ.comp_assoc (.ofMatrix _), Germ.ofMatrix_comp, Matrix.mul_nonsing_inv_cancel_left _ _ gx.isUnit_det]
  · rw [div_one, div_one]
    exact schwarz_of_maps (adapted_short y.weight_pos (fun i c j => by
      rw [h.weight, h.weight, ite_eq_left c]; split_ifs
      exacts [by grw [h.long i c j], (div_le_self (x.weight_pos i).le (Nat.one_le_cast.2 P.prime.pos)).trans (h.long i c j)]) (short_inv (jZ ▸ isUnit_one)))
      jZ (M (by linarith) le_rfl) (M le_rfl (by linarith)) y.weight_pos P.v_p_pos P.v_lt.le k0 k1.le
  · rw [Chart.comp_log, Chart.log, ← Germ.comp_assoc X₀.log]
    exact ((fl.conj gx.isUnit_det).adapted w0.le (fun i => by linarith [lo i]) hi).comp ad

end SteinbergForms.Legs.Congr
