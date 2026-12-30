import Gln.GaussianModel.RankTwo.Points.Levels.MultiDepthTest
import Gln.GaussianModel.RankTwo.Points.Levels.RatioDependence
import Gln.GaussianModel.RankTwo.Points.Levels.AdmissiblePoints

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations Maass Lattices Planes Lin.Sub Filter Topology MeasureTheory Real
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (Numbers)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W) (Λ : Planes.Levels W) {α β κ : Type} [Finite α] [Finite β] [Finite κ]
  {p : RayPrime} {θ ε l : ℝ}

structure Block (α β κ : Type) [Finite κ] where
  c : α → Equiv.Perm Site
  C : L.Sub κ
  s : β → Shape
  disjoint (j) : Disjoint (c j '' Y.sites) Λ.sites
  neutral : Neutral C
  off : On Λ.sitesᶜ C

theorem log_size_le {v : G} {ξ} (hv : move v ≤ 1) (h : ξ ∈ legCube 1) (B) : log (size (v * (B * dil (mainLeg (-ξ))))) ≤ log (size B) + log (3 * dilConst) := by
  have a : size v ≤ move v + size 1 := by convert nrm_add_le (v.1 - 1) 1 <;> simp [size, Lattices.move]
  have := dilConst_pos; have := size_pos v; have := size_pos B
  rw [← log_mul this.ne' (by positivity)]
  exact log_le_log (size_pos _) (by grw [size_mul_le, size_mul_le, size_le_dilConst (norm_exp_neg_le h), a, hv, size_one]; linarith)

theorem member_mirror (B m) (e : Cls := 0) : Y.member (.ofPoint (B * fricke) p.leg 1 (-e)) (Member.mirror m) = Y.member (.ofPoint B 1 p.leg e) m := Y.val_eq <| by
  convert Near.mirrorOn (B := m.g * (B * dil p.leg)) (s := m.leg 0) (w := m.leg 1 * p.leg) (e + p.leg.cls) using 1 <;> ext : 1 <;>
    simp [mul_assoc, dil_mul_fricke, dil_inv, add_comm]

theorem continuous_member {s w e} (z m) {g : G → G} (c : Continuous g) : Continuous fun B => Y.member (.on e (g B) s w z) m :=
  continuous_iff_continuousAt.2 fun B => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun B' => le_sqrt_of_sq_le <| by
      simpa only [Problem.translate, inv_mul_cancel_right] using! Y.dist_near (Near.of_move (P := .on e (m.g * g B) (m.leg 0 * s) (m.leg 1 * w) z)
        (m.g * g B' * (m.g * g B)⁻¹)).symm)
    (Continuous.tendsto' (f := fun B' => √(Y.C * move (m.g * g B' * (m.g * g B)⁻¹)))
      ((continuous_move.comp' ((c.const_mul _).mul_const _)).const_mul _).sqrt _ _ (by simp only [mul_inv_cancel]; simp))

instance {I : Type} (l : I → ℝ) (s) (y : I → Qbar) : HasLim fun i => explicit Λ (l i) s (y i) := .of_on Λ.finite.countable fun _ => on_explicit ..

variable {Y Λ} (D : Block Y Λ α β κ) (m : α → Member)

namespace Block

def eval (l : ℝ) (P : α → Problem) (y : β → Qbar) : L.Sub (α × Unit ⊕ κ ⊕ β) :=
  (pi fun j => perm (D.c j) (Y.member (P j) (m j))).prod (D.C.prod (coords fun b => explicit Λ l (D.s b) (y b)))

instance {I : Type} (l : I → ℝ) (P : I → _) (y : I → _) : HasLim fun i => D.eval m (l i) (P i) (y i) := by unfold eval coords; infer_instance

theorem distAt_eval [Fintype α] [Fintype β] (o : 0 < θ) (P P' y y') : distAt (power W p θ) (D.eval m l P y) (D.eval m l P' y') =
    ∑ j, distAt (power W p θ) (Y.member (P j) (m j)) (Y.member (P' j) (m j)) +
      ∑ b, distAt (power W p θ) (explicit Λ l (D.s b) (y b)) (explicit Λ l (D.s b) (y' b)) := by
  have v := (modulus_power (W := W) (p := p) o).1
  simp only [eval, coords, distAt_prod v, distAt_self v, distAt_reindex v, distAt_pi v, distAt_perm, zero_add]

theorem continuous_eval {P : G → α → Problem} (h : ∀ j m, Continuous fun B => Y.member (P B j) m) (y) : Continuous fun B => D.eval m l (P B) y := by
  unfold eval; fun_prop

theorem distAt_leg_le [Fintype α] {r η : ℝ} {ξ} {s w : Leg} {v : α → G} (o : 0 < θ) (hr : 0 < r) (hξ : ξ ∈ legCube η) (hv : ∀ j, move (v j) ≤ η)
    (near : ∀ j, Y.C * size (m j).g ^ 2 * η ≤ r ^ 2) (B : α → G) (e : α → Cls) (l y) :
    distAt (power W p θ) (D.eval m l (fun j => .ofPoint (B j) s w (e j)) y) (D.eval m l (fun j => .ofPoint (v j * (B j * dil (mainLeg (-ξ)))) s (w * mainLeg ξ) (e j)) y) ≤
      Fintype.card α * r := by
  have := Fintype.ofFinite β
  have pos := (modulus_power (W := W) (p := p) o).1
  simp only [D.distAt_eval m o, distAt_self pos, Finset.sum_const_zero, add_zero, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => (distAt_le_dist pos ..).trans (le_of_sq_le_sq (le_trans ?_ (near j)) hr.le)
  rw [mul_assoc]; apply Y.dist_near
  have n := (norm_mainLeg ξ).trans_le (norm_le_of_mem_legCube hξ)
  convert (Near.close (P := (Problem.ofPoint (B j) s w (e j)).scale ((m j).leg 0) ((m j).leg 1)) (a := 1) (b := mainLeg ξ)
    (by simpa using (norm_nonneg' _).trans n) n (hv j)).translate (m j).g using 1
  · rfl
  ext : 1 <;> simp [mul_assoc, ← dil_mul, mainLeg_neg, mul_comm _ (mainLeg ξ), mul_div_assoc, mul_left_comm (mainLeg ξ)]

variable [Sheaves L] [Places L] (T : Gauge (α × Unit ⊕ κ ⊕ β))

def apart (l : ℝ) (p : RayPrime) (B : α → G) (y : β → FldInt) (e : α → Cls := 0) : ℝ :=
  T.apart W p (D.eval m (p * l) (fun j => .ofPoint (B j) p.leg 1 (e j)) (intEmb <| y ·))
    (D.eval (fun j => (m j).mirror) l (fun j => .ofPoint (B j * fricke) p.leg 1 (-e j)) (intEmb <| y ·))

variable [ValuedLimits] [HasCopies L]

theorem sum_apart_le [Fintype α] {r η δ t : ℝ} {ξ} {v B : α → G} {e : α → Cls} {y : β → FldInt} (hr : 0 < r) (hδ : 0 ≤ δ) (hξ : ξ ∈ legCube η) (hv : ∀ j, move (v j) ≤ η)
    (near : ∀ j, Y.C * size (m j).g ^ 2 * η ≤ r ^ 2) (h : window W.primes 1 t {x | δ < T.gap W x.1 x.2
      (D.eval m (x.1 * l) (fun j => .ofPoint (v j * (B j * dil (mainLeg (-ξ)))) x.1.leg (1 * mainLeg ξ) (e j)) (intEmb <| y ·))
      (D.eval m l (fun j => .ofPoint (v j * (B j * dil (mainLeg (-ξ)))) 1 (x.1.leg * mainLeg ξ) (e j)) (intEmb <| y ·))} ≤ .ofReal δ) :
    ∑ p ∈ primesIn 1 t, log p / p * D.apart m T l p B y e ≤ Nat.card T.κ * δ + fldDeg * log 4 * exp 1 * (δ + 2 * Fintype.card α * r) := by
  have sum := T.sum_apart_le W (X := fun p => D.eval m (p * l) (fun j => .ofPoint (v j * (B j * dil (mainLeg (-ξ)))) p.leg (1 * mainLeg ξ) (e j)) (intEmb <| y ·))
    (Y := fun p => D.eval m l (fun j => .ofPoint (v j * (B j * dil (mainLeg (-ξ)))) 1 (p.leg * mainLeg ξ) (e j)) (intEmb <| y ·)) hδ h
  refine le_trans ?_ (add_le_add sum (Blocks.Rare.sum_le t (e := fun _ => δ + 2 * Fintype.card α * r) (fun _ _ => le_rfl) (by positivity)))
  rw [← Finset.sum_add_distrib, max_eq_left (by positivity)]
  refine Finset.sum_le_sum fun p _ => (mul_le_mul_of_nonneg_left ?_ (weight_pos p).le).trans_eq (mul_add ..)
  have : D.apart m T l p B y e =
      T.apart W p (D.eval m (p * l) (fun j => .ofPoint (B j) p.leg 1 (e j)) (intEmb <| y ·)) (D.eval m l (fun j => .ofPoint (B j) 1 p.leg (e j)) (intEmb <| y ·)) := by
    simp only [apart, eval, member_mirror]
  refine this.trans_le ((T.apart_le_add W p ..).trans ((add_le_add le_rfl (add_le_add (D.distAt_leg_le m T.pos hr hξ hv near ..)
    (D.distAt_leg_le m T.pos hr hξ hv near ..))).trans_eq (by ring)))

variable {Θ : Integers.Theta L} [R : Reciprocal Θ Y] (same : ∀ p, Θ.primes.div p = W.primes.div p)
include R same

theorem exists_good {μ} (h : Admissible μ) (pos : 0 < l) (n : ℕ) (e : 0 < ε) (c : α → Cls := 0) : ∀ᶠ t in atTop, ∃ A, μ t A ≤ .ofReal ε ∧ ∀ B (y : β → FldInt),
    (∀ j, B j ∉ A ∧ log (size (B j)) ≤ t ^ n) → (∀ b, log ‖(y b : Adele)‖ ≤ t ^ n) → ∑ p ∈ primesIn 1 t, log p / p * D.apart m T l p B y c ≤ ε := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  obtain ⟨r, hr, small⟩ := exists_pos_mul_lt e (Nat.card T.κ + fldDeg * log 4 * exp 1 * (1 + 2 * Fintype.card α))
  have tiny (c) {a : ℝ} (o : 0 < a) : ∀ᶠ x in 𝓝 0, c * x ≤ a := ((continuous_const_mul c).tendsto' 0 0 (by simp)).eventually_le_const o
  obtain ⟨η, hη, one, near⟩ := ((eventually_le_nhds (one_pos (α := ℝ))).and (eventually_all.2 fun j => tiny (Y.C * size (m j).g ^ 2) (pow_pos hr 2))).exists_gt
  obtain ⟨C, h⟩ := h η hη
  obtain ⟨ρ, hρ, few⟩ := exists_pos_mul_lt (pow_pos hη (datum.d + 1)) (Fintype.card α)
  obtain ⟨δ, hδ, le, rare⟩ := ((eventually_le_nhds hr).and (tiny C (mul_pos hρ e))).exists_gt
  obtain ⟨N, R⟩ := R.out D.c m c T.f (fun p => Numbers.power W p one_pos) (fun k => (T.d_pos k).le) T.pos (show 0 < δ / Fintype.card RayClass by positivity)
  have large (a b : ℝ) : ∀ᶠ t in atTop, a * t ^ n + b ≤ exp ((N + 1 : ℝ)⁻¹ * t) := by
    have o (n) := isLittleO_pow_exp_pos_mul_atTop n (b := (N + 1 : ℝ)⁻¹) (by positivity)
    exact (((o n).const_mul_left a).add ((o 0).const_mul_left b)).eventuallyLE.mono fun t h => le_of_abs_le (by simpa using h)
  filter_upwards [h, eventually_ge_atTop 0, large 0 2, large 1 (log (3 * dilConst)), large (Nat.card β * l) (Nat.card β * (l + 2 / l))] with t h ht two big big'
  obtain ⟨bad₀, vol, R⟩ := R (exp ((N + 1 : ℝ)⁻¹ * t)) (by simpa using two) t (by rw [← exp_nat_mul, exp_le_exp]; field_simp; linarith)
  let bad g := (fun ξ => posn (mainLeg ξ).log) ⁻¹' bad₀ g ∩ legCube 1
  replace vol g : volume (bad g) ≤ _ := volume_preimage_position_le (vol g)
  refine ⟨{B | .ofReal ρ ≤ volume (inadmissibleLegs η bad B)}, ?_, fun B y good hy => ?_⟩
  · refine (ENNReal.mul_le_mul_iff_right (a := .ofReal ρ) (by simpa) (by simp)).1 ((h _ _ _ vol).trans ?_)
    simpa [ENNReal.ofReal_mul, hρ.le] using ENNReal.ofReal_le_ofReal rare
  obtain ⟨ξ, hξ, fit⟩ : ∃ ξ ∈ legCube η, ξ ∉ ⋃ j, inadmissibleLegs η bad (B j) := Set.not_subset.1 fun s => by
    have := (measure_mono s).trans <| (measure_iUnion_fintype_le volume _).trans (Finset.sum_le_sum fun j _ => le_of_not_ge (good j).1)
    exact ((ENNReal.ofReal_lt_ofReal_iff (pow_pos hη _)).2 few).not_ge (by simpa [ENNReal.ofReal_mul, volume_legCube hη.le] using this)
  have unit := legCube_mono one hξ
  simp only [Set.mem_iUnion, inadmissibleLegs, Set.mem_ofPred, unit, true_and, not_exists, not_forall] at fit
  choose v hv fit using fit
  have twin := levelConstantPair_kernels Λ same D.s (algebraMap _ _ <| y ·) D.neutral D.off pos (H := (t ^ n + 1) * l + 2 / l) (le_add_of_nonneg_left (by positivity))
    fun b => le_add_of_le_of_nonneg (by grw [embH_algebraMap, ht_explicit_le Λ pos, hy b]) (by positivity)
  replace R := R (fun j => v j * (B j * dil (mainLeg (-ξ)))) Λ.sites _ _ (mainLeg ξ).log ⟨⟨unit.1.1, unit.1.2, le_rfl⟩, unit.2.1, unit.2.2, le_rfl⟩
    { twin with ht_le := twin.ht_le.trans (by linarith), congruent p _ o := (twin.congruent p o).trans (by gcongr; linarith) } 
    fun j => ⟨(log_size_le ((hv j).le.trans one) unit _).trans (by linarith [(good j).2]), fun h => fit j ⟨h, unit⟩, D.disjoint j⟩
  refine (D.sum_apart_le m T hr hδ.le hξ (hv · |>.le) near (B := B) ?_).trans (by grw [le, ← small]; apply le_of_eq; ring)
  have less := div_le_self hδ.le (Nat.one_le_cast.2 (Fintype.card_pos (α := RayClass)))
  replace R := (measure_mono (Set.ofPred_subset_ofPred.2 fun _ => less.trans_lt)).trans (R.trans (ENNReal.ofReal_le_ofReal less))
  simp only [window, placesOver, same, Leg.exp_log] at R ⊢
  simp only [Gauge.gap, one_mul, abs_sub_comm (T.value W _ _ (D.eval m (_ * l) _ _))]
  simpa only [Gauge.value, eval, kernels, embH_algebraMap] using R

end Block
end RankTwoForms.Points.Levels
