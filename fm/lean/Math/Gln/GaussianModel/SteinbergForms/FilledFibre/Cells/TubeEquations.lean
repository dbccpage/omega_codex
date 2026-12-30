import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Tube
import Gln.GaussianModel.SteinbergForms.Local.TubeEquations

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree SteinbergRankThree.Half Filter Set Topology Matrix SteinbergForms.Leaf SteinbergForms.Leaf.Roots SteinbergForms.Local
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {c ε B : ℝ} {Y : Set (Shtuka Cl n)} (j : ℕ) (z z' : Shtuka Cl n)

def firstEq (i : Fin n) : Cl := (∑ k : Fin n, z.log i k * j ^ k.1) * form (.of z'.log) j - (∑ k : Fin n, z'.log i k * j ^ k.1) * form (.of z.log) j

def residue (k : Fin n) : Curve := ∑ i : Fin n, j ^ i.1 * cofactorNumerator z (col z' k) i

def secondEq (k : Fin n) : Curve := residue j z z' k - j ^ k.1 * residue j z z' 0

variable (n) in
abbrev Eqn := Bool × {i : Fin n // i ≠ 0}

def eqn (i : Eqn n) : ℝ := if i.1 then ‖firstEq j z z' i.2‖ else z.base.leg (secondEq j z z' i.2)

private theorem pow_le (k : ℕ) : ‖(j : Cl) ^ k‖ ≤ 1 := mod_cast IsUltrametricDist.norm_natCast_le_one Cl (j ^ k)

private theorem leg_pow_le (y : Roots ℂ_[ℓ]) (k : ℕ) (f) : (y.leg (j ^ k * f) : ℝ) ≤ y.leg f := by
  grw [map_mul, show y.leg (j ^ k) ≤ 1 from y.leg.integer.pow_mem (natCast_mem _ j) _, one_mul]

private theorem leg_sub {y : Roots ℂ_[ℓ]} {f g} (a : (y.leg f : ℝ) ≤ ε) (b : (y.leg g : ℝ) ≤ ε) : (y.leg (f - g) : ℝ) ≤ ε := by
  grw [Valuation.map_sub, NNReal.coe_max]; exact max_le a b

private theorem row_le {v : Fin n → Cl} (h : ∀ k, ‖v k‖ ≤ B) : ‖∑ k : Fin n, v k * j ^ k.1‖ ≤ B :=
  sum_le ((norm_nonneg _).trans (h 0)) fun k _ => by grw [norm_mul, pow_le, mul_one, h]

omit [NeZero n] in
private theorem norm_wedge (i i' u k) : ‖wedge z (col z' k) i i' u‖ = ‖z.log i u * z'.log i' k - z.log i' u * z'.log i k‖ := by
  rw [← norm_toC (K := Cl)]; simp only [wedge, col, log_up, Shtuka.log, map_sub, map_mul]

omit [NeZero n] in
private theorem exists_parts : ∃ α π : Fin n → Cl, (∀ i k, z.log i k = α i * π k) ∧
    form (.of z.log) j = (∑ i : Fin n, α i * j ^ i.1) * ∑ k : Fin n, π k * j ^ k.1 :=
  z.exists_log.imp fun α => .imp fun π e => ⟨e, by
    simp only [Finset.sum_mul_sum, form, of_apply, show ∀ i k, z.log i k = _ from e]; exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by ring⟩

variable {j z z'}

theorem Touches.eqn_le (h : Touches z z' ε) (j i) : eqn j z z' i ≤ ε := by
  rw [eqn]; split
  swap; · exact leg_sub ((h _).long_le j) ((leg_pow_le ..).trans ((h 0).long_le j))
  refine le_of_eq_of_le (congrArg _ ?_) (row_le j fun i' => row_le j fun u => row_le j fun k => norm_wedge z z' .. ▸ (h k).1 i.2 i' u)
  obtain ⟨⟨α, π, a, b⟩, α', π', c, d⟩ := And.intro (exists_parts j z) (exists_parts j z')
  have this (i i' u k) : α i * π u * (α' i' * π' k) - α i' * π u * (α' i * π' k) = (α i * α' i' - α' i * α i') * (π u * π' k) := by ring
  simp only [firstEq, b, d]; simp only [a, c, this]
  simp only [mul_assoc, ← Finset.mul_sum]
  generalize ∑ k : Fin n, π' k * j ^ k.1 = P'
  simp only [mul_left_comm (π _) P', ← Finset.mul_sum]
  generalize ∑ k : Fin n, π k * j ^ k.1 = P
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Fintype.sum_congr _ _ fun _ => by ring

theorem wedge_le_eqn (p : 0 ≤ ε) (b : ∀ i k, ‖z.log i k‖ ≤ B) (b' : ∀ i k, ‖z'.log i k‖ ≤ B) (h : ∀ i, eqn j z z' i ≤ ε) (i i' u k) :
    ‖form (.of z.log) j‖ * ‖form (.of z'.log) j‖ * ‖wedge z (col z' k) i i' u‖ ≤ B * (B * ε) := by
  obtain ⟨⟨α, π, a, e⟩, α', π', c, d⟩ := And.intro (exists_parts j z) (exists_parts j z')
  have H (i) : ‖firstEq j z z' i‖ ≤ ε := by
    obtain rfl | k := eq_or_ne i 0
    swap; · exact h (true, ⟨i, k⟩)
    have F (z : Shtuka Cl n) : ∑ i : Fin n, (∑ k : Fin n, z.log i k * j ^ k.1) * j ^ i.1 = form (.of z.log) j := by
      simp only [form, Finset.sum_mul, of_apply, mul_rotate (_ ^ _)]
    have o : ∑ i : Fin n, firstEq j z z' i * j ^ i.1 = 0 := by
      simp only [firstEq, sub_mul, mul_right_comm _ (form ..), Finset.sum_sub_distrib, ← Finset.sum_mul _ _ (form ..), F]; ring
    have := eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase _ _ (Finset.mem_univ 0)).trans o)
    rw [Fin.val_zero, pow_zero, mul_one] at this
    rw [this, norm_neg]; exact sum_le p fun i m => by grw [norm_mul, pow_le, mul_one]; exact h (true, ⟨i, Finset.ne_of_mem_erase m⟩)
  rw [norm_wedge, ← norm_mul, ← norm_mul]
  convert norm_mul_le_of_le (row_le j (b' · k)) (sub_le (norm_mul_le_of_le (b i' u) (H i)) (norm_mul_le_of_le (b i u) (H i'))) using 2
  simp only [firstEq, e, d]; simp only [a, c, mul_assoc, mul_left_comm (α' _) (π' k), ← Finset.mul_sum]; ring

theorem cofactorNumerator_le_eqn (y : z.base ≠ 0) (b : ∀ i k, (z.base.leg (z.mat.adjugate i k) : ℝ) ≤ B) (b' : ∀ i k, (z.base.leg (z'.mat.adjugate i k) : ℝ) ≤ B)
    (d : (z.base.leg z'.mat.det : ℝ) ≤ ε) (h : ∀ i, eqn j z z' i ≤ ε) (k u) :
    (z.base.leg (form z.mat.adjugate j) * z.base.leg (form z'.mat.adjugate j) * z.base.leg (cofactorNumerator z (col z' k) u) : ℝ) ≤ B * (B * ε) := by
  obtain ⟨p, q⟩ := And.intro (NNReal.zero_le_coe.trans d) (NNReal.zero_le_coe.trans (b 0 0))
  have H (i) : (z.base.leg (secondEq j z z' i) : ℝ) ≤ ε := by obtain rfl | k := eq_or_ne i 0; exacts [by simpa [secondEq], h (false, ⟨i, k⟩)]
  let w (i : Fin n) : Curve := j ^ i.1
  have F (M : Matrix (Fin n) (Fin n) Curve) : form M j = w ⬝ᵥ M *ᵥ w := by simp [form, dotProduct, mulVec, Finset.mul_sum, mul_assoc, w]
  have R {M : Matrix (Fin n) (Fin n) Curve} (b : ∀ i k, (z.base.leg (M i k) : ℝ) ≤ B) (i) : (z.base.leg ((M *ᵥ w) i) : ℝ) ≤ B := by
    rw [mulVec, dotProduct]; exact leg_sum_le q fun k _ => by grw [mul_comm, leg_pow_le, b]
  have Q {M : Matrix (Fin n) (Fin n) Curve} (b : ∀ i k, (z.base.leg (M i k) : ℝ) ≤ B) : (z.base.leg (form M j) : ℝ) ≤ B :=
    F M ▸ leg_sum_le q fun i _ => (leg_pow_le ..).trans (R b i)
  have M {f g} (a : (z.base.leg f : ℝ) ≤ B) (b : (z.base.leg g : ℝ) ≤ ε) : (z.base.leg (f * g) : ℝ) ≤ B * ε := by grw [map_mul, NNReal.coe_mul, a, b]
  have E : residue j z z' ⬝ᵥ z'.mat.adjugate *ᵥ w = z'.mat.det * form z.mat.adjugate j := by
    rw [show residue j z z' = w ᵥ* (z.mat.adjugate * z'.mat) by funext k; simp only [residue, cofactorNumerator_col]; rfl, ← dotProduct_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, mul_adjugate, F]; simp [smul_mulVec]
  have : form z'.mat.adjugate j * residue j z z' k = form z'.mat.adjugate j * secondEq j z z' k -
      j ^ k.1 * (∑ i, (z'.mat.adjugate *ᵥ w) i * secondEq j z z' i - form z.mat.adjugate j * z'.mat.det) := by
    rw [show ∑ i, (z'.mat.adjugate *ᵥ w) i * secondEq j z z' i = residue j z z' ⬝ᵥ z'.mat.adjugate *ᵥ w - form z'.mat.adjugate j * residue j z z' 0 by
      simp only [F, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib, secondEq, w]; exact Fintype.sum_congr _ _ fun _ => by ring, E, secondEq]; ring
  rw [mul_right_comm, cofactorNumerator_le y, mul_assoc]
  refine mul_le_mul (R b u) ?_ (mul_nonneg NNReal.zero_le_coe NNReal.zero_le_coe) q
  rw [long, mul_comm, ← NNReal.coe_mul, ← map_mul, ← residue, this]
  exact leg_sub (M (Q b') (H k)) ((leg_pow_le ..).trans (leg_sub (leg_sum_le (by positivity) fun i _ => M (R b' i) (H i)) (M (Q b) d)))

theorem eventually_mem_shell (h : Local.Tame Y) (p : 0 < c) (l : ∀ z ∈ Y, c ≤ ‖form (.of z.log) j‖ ∧ c ≤ (z.base.leg (form z.mat.adjugate j) : ℝ)) :
    ∀ᶠ a in atTop, (∀ z ∈ Y, ∀ t, ∀ z' ∈ shell a z t, c ≤ ‖form (.of z'.log) j‖) ∧ ∀ᶠ C in atTop, ∀ K, ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ Y, ∀ t,
      ∀ z' ∈ shell a z t, ‖z'.base - z.base‖ ≤ r → ∀ s ≤ K, (∀ i, eqn j z z' i ≤ (ℓ : ℝ) ^ (-(s + C))) → z' ∈ shell a z s := by
  obtain ⟨d, d₀, k⟩ := eventually_bounds h
  obtain ⟨R, o, k⟩ := k.exists
  obtain ⟨δ, T, A, N, δ₀⟩ := ((tame_thick h).and <| (log_near (n := n) (half_pos p)).and <|
    (leg_near (form_mem_entries (n := n) j) o d₀ (half_pos p)).and self_mem_nhdsWithin).exists
  obtain ⟨L, L₀, lg⟩ := log_bdd T
  obtain ⟨B, b, BL⟩ := ((eventually_all.2 fun i => eventually_all.2 fun k => entries_bdd T (adjugate_mem_entries i k)).and (eventually_ge_atTop L)).exists
  simp only [mat_up] at b
  filter_upwards [shell_small h δ₀] with a S
  have F (z) (m : z ∈ Y) (t z') (i : z' ∈ shell a z t) : c ≤ ‖form (.of z'.log) j‖ := by
    rw [norm_eq_of_near (y := form (.of z.log) j) (lt_of_le_of_lt ?_ ((half_lt_self p).trans_le (l z m).1))]; · exact (l z m).1
    convert row_le j fun u => row_le j (A z z' (S z m t z' i) u) using 2
    simp only [form, Finset.sum_mul, ← Finset.sum_sub_distrib, of_apply]; exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by ring
  obtain ⟨D, H⟩ := (shell_touches h a).exists
  refine ⟨F, ((tendsto_atTop_add_const_right _ (-D) tendsto_id).eventually (exists_le_rpow (B * B / (c * c)))).mono fun C e K => ?_⟩
  filter_upwards [leg_base T det_mem_entries (p_rpow_pos (-(K + C)))] with r E z m t z' i y s u q
  have m₀ : ∃ w ∈ Y, apart w z ≤ δ := ⟨z, m, by simpa using δ₀.le⟩
  have m₁ : ∃ w ∈ Y, apart w z' ≤ δ := ⟨z, m, S z m t z' i⟩
  have key {x} (h : c * c * x ≤ B * (B * (ℓ : ℝ) ^ (-(s + C)))) : x ≤ (ℓ : ℝ) ^ (-(s + D)) := by
    grw [← e, div_mul_eq_mul_div, le_div_iff₀' (by positivity), h, mul_assoc, show s + D + (id C + -D) = s + C by simp; ring]
  refine (H z m z' s).2 (fun u => (i u).1) fun w => ⟨fun _ _ _ => key ?_, fun _ => key ?_⟩
  · grw [mul_le_mul (l z m).1 (F z m t z' i) p.le (norm_nonneg _)]
    exact wedge_le_eqn (p_rpow_pos _).le (fun _ _ => (lg z m₀ ..).trans BL) (fun _ _ => (lg z' m₁ ..).trans BL) q ..
  replace N := N _ _ z'.up.entry z.base (k z m).1 (k z m).2 (up_sub_le (S z m t z' i)) (by simpa using δ₀.le)
  replace E := E z m₀ z' m₁ y z'.up.entry fun _ _ => ⟨z', m₁, _, _, rfl⟩
  simp only [mat_up, leg_det (T.base_ne m₁)] at N E
  have := (l z m).2
  grw [mul_le_mul this (show c ≤ z.base.leg (form z'.mat.adjugate j) by clear * - N this p; grind) p.le NNReal.zero_le_coe]
  exact cofactorNumerator_le_eqn (h.base_ne m) (b · · z m₀ z m₀) (b · · z m₀ z' m₁)
    ((le_max_left ..).trans (E.ge.trans (max_le (p_rpow_pos _).le (p_rpow_le.2 (by linarith))))) q ..

end SteinbergForms.Filling.Cells
