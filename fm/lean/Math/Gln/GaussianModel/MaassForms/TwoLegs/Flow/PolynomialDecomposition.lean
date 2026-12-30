import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Blocks.MarkedLine.Main
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Blocks.Bubbles.SizeRules
import Gln.GaussianModel.Foundations.Motives.NumberFields.MarkedLine.FermatBinomial
import Gln.GaussianModel.Foundations.Classes.Metric

noncomputable section
namespace Maass.Legs.Blocks.Flowing
open GaussianFoundations Finset NumberField Filter Jet Bubble Reduction
open Ideles (Place pnorm)
open Motives.Fields (cartier coeff_cartier sum_cartier cartier_monomial Divisible Fermat)
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : Blocks K L} {p m k j D : ℕ} {𝔭 : Place K} {b c : K} {Δ : ℝ}

section
open Polynomial

def down (r : Fin p) : Ops K := ⟨fun _ => cartier r, fun h => .of_coeff h.short
  (fun _ => natDegree_le_iff_coeff_eq_zero.2 fun i l => by rw [coeff_cartier, coeff_eq_zero_of_natDegree_lt (by nlinarith [r.pos])])
  fun e _ _ => by simp only [coeff_cartier]; exact (h.comp e).coeff⟩

def up (r : Fin p) : Ops K := ⟨fun _ => .mulLeft K (X ^ r.1) ∘ₗ (expand K p).toLinearMap, fun h => (TamePoly.const _).mul (h.subst (X ^ p))⟩

def low (m : ℕ) : Ops K := ⟨fun n => part (range (m * n !)), fun h => h.part⟩

theorem sum_up_down (h : 0 < p) (f : Pol 𝓜) : ∑ r : Fin p, (up r : Ops K) • (down r : Ops K) • f = f := by
  simp only [← mul_smul, ← sum_smul]
  rw [show ∑ r : Fin p, (up r * down r : Ops K) = 1 from ops_ext fun n g =>
    (map_sum (AddMonoidHom.mk' (fun A : Ops K => A.val n g) fun _ _ => rfl) _ _).trans (sum_cartier h g), one_smul]

theorem low_val (f : Pol 𝓜) : ((low m : Ops K) • f).val k = if k < m then f.val k else 0 := by
  split_ifs with h
  · exact smul_val_eq (fun n g q => (coeff_part ..).trans (ite_eq_left (mem_range.2 (index_lt h q)))) f
  · exact smul_val_zero (fun n g q => (coeff_part ..).trans (ite_eq_right (by simp; nlinarith))) f

def high (b : K) (m : ℕ) : Ops K := 1 - aff (-b) 1 * low m * aff b 1

theorem exists_high {g : K[X]} (hb : 𝔭.valuation K b ≤ 1) (hg : Divisible 𝔭 0 g) (m n) :
    ∃ q, Divisible 𝔭 0 q ∧ (high b m).val n g = (X - C b) ^ (m * n !) * q := by
  have d := hg.comp (Divisible.X.add (.C hb))
  obtain ⟨q, e⟩ := dvd_sub_comm.1 (dvd_part (m * n !) (g.comp (X + C b)))
  refine ⟨q.comp (X - C b), .comp (fun i => ?_) (Divisible.X.sub (.C hb)), ?_⟩
  · simpa only [e, coeff_X_pow_mul] using d.sub (g := part (range (m * n !)) (g.comp (X + C b))) (d.part (range (m * n !))) (i + m * n !)
  · change g - (part _ (g.comp (C b + C 1 * X))).comp (C (-b) + C 1 * X) = _
    have e := congrArg (fun f : K[X] => f.comp (X - C b)) e
    simp only [sub_comp, comp_assoc, add_comp, X_comp, C_comp] at e
    rw [show (X - C b + C b : K[X]) = X by ring] at e
    simpa [neg_add_eq_sub, add_comm (C b)] using e

theorem admissible_mat {κ : Type} [Finite κ] (A : κ → Ops K) (k D) : Admissible (Jet.mat A k D) := by
  choose E h using fun x : κ × Fin D => (blk (A x.1) (k x.1) x.2).2
  obtain ⟨M, l⟩ := Finite.exists_le E
  exact ⟨M, fun v n i j => (h (i.1, j.1) v n i.2 j.2).trans (by gcongr; exact l _ v)⟩

theorem reduces_down [Reductions L] (h : Fermat p 𝔭 b c) (pos : 0 < Δ) (le : Δ ≤ k * Real.log (pnorm 𝔭)) (m D) (r s : Fin p) :
    Reduces (red (Δ • 𝓜.div 𝔭)) (op 𝓜 (Jet.mat (fun _ : Fin m => aff c 1 * down r * high b (p * (m + k)) * up s) (·.1) D)) fun _ => 0 := by
  refine reduces_zero 𝓜 (admissible_mat ..) (fun n i l => ?_) pos le
  obtain ⟨q, d, e⟩ := exists_high h.left (g := (up s).val n (X ^ (l.1 * n ! + l.2)))
    ((Divisible.X.pow₀ _).mul ((Divisible.X.pow₀ _).comp (Divisible.X.pow₀ p))) (p * (m + k)) n
  simp only [Jet.mat, Matrix.of_apply, blk_val, Ops.mul_val, e, aff_val, map_one, one_mul, add_comm (C c)]
  rw [mul_assoc, add_mul]; exact h.valuation_le r d (index_lt i.1.2 i.2)

theorem valuation_up (h : Fermat p 𝔭 b c) {g : K[X]} {i : ℕ} (hg : Divisible 𝔭 0 g) (l : i < p * m) :
    𝔭.valuation K (((expand K p (X - C c) ^ (m + k) * g).comp (X + C b)).coeff i) ≤ .exp (-k) := by
  obtain ⟨e, d, q, eq⟩ := Divisible.add_pow ((Divisible.X.sub (.C h.left)).pow₀ p) (Divisible.zero.sub h.divisible) m k
  rw [zero_sub, neg_sub, sub_add_cancel, ← pow_mul, sub_eq_iff_eq_add] at eq
  rw [eq, add_mul, mul_assoc]
  simpa [coeff_X_pow_mul', l.not_ge] using (d.mul hg).comp (Divisible.X.add (.C h.left)) i

theorem reduces_up [Reductions L] (h : Fermat p 𝔭 b c) (pos : 0 < Δ) (le : Δ ≤ k * Real.log (pnorm 𝔭)) (m D) (r : Fin p) :
    Reduces (red (Δ • 𝓜.div 𝔭)) (op 𝓜 (Jet.mat (fun _ : Fin (p * m) => aff b 1 * up r * high c (m + k) * down r) (·.1) D)) fun _ => 0 := by
  refine reduces_zero 𝓜 (admissible_mat ..) (fun n i l => ?_) pos le
  obtain ⟨q, d, e⟩ := exists_high h.right (g := (down r).val n (X ^ (l.1 * n ! + l.2))) ((Divisible.X.pow₀ _).cartier r) (m + k) n
  have u (f : K[X]) : (up r).val n f = X ^ r.1 * expand K p f := rfl
  simp only [Jet.mat, Matrix.of_apply, blk_val, Ops.mul_val, e, aff_val, map_one, one_mul, add_comm (C b), u]
  rw [map_mul, map_pow, mul_left_comm, add_mul]
  exact valuation_up h ((Divisible.X.pow₀ _).mul (d.comp (Divisible.X.pow₀ p))) (mul_assoc p .. ▸ index_lt i.1.2 i.2)

end

open Lin.Sub

def jetMat (S : Finset K) (m D : ℕ) : Big K (S × Fin m) (Fin D) := fun n => .of fun k l => taylor k.1.1.1 m D n (k.1.2, k.2) l

theorem op_jetMat {S : Finset K} (x i) : op 𝓜 (jetMat S m D) x i = (aff i.1.1 1 • poly 𝓜 x).val i.2 := op_taylor i.1.1 x i.2

theorem exists_size (S : Finset K) : ∃ E : Spot K →₀ ℝ, 0 ≤ E ∧
    ∀ m (D : ℕ) (v : Spot K) n k i, v.abs (jetMat S m D n k i) ≤ Real.exp (((2 * D : ℝ) • E) v * n !) := by
  obtain ⟨E, p, h2, hc⟩ := ((eventually_ge_atTop 0).and ((eventually_abs_le (2 : K)).and (eventually_all.2 fun s : S => eventually_abs_le s.1))).exists
  refine ⟨E, p, fun m D v n k i => ?_⟩
  have o : 1 ≤ Real.exp (E v) := Real.one_le_exp (p v)
  have l : index i ≤ D * n ! := (index_lt i.1.2 i.2).le
  calc _ ≤ Real.exp (E v) ^ index i * v.abs k.1.1.1 ^ (index i - index (k.1.2, k.2)) := by
        simp only [jetMat, taylor, Matrix.of_apply]; cases v
        · refine (pow_le_pow_left₀ (house_nonneg _) (by simpa only [pow_zero, one_mul] using house_term 0 _ _ _ k.1.1.1) _).trans ?_
          rw [mul_pow, pow_right_comm, pow_right_comm _ (_ - _)]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (pow_nonneg (Spot.abs_nonneg none _) _)
          simpa [Spot.abs, show house (2 : K) = 2 by simpa using house_intCast (K := K) 2] using h2 none
        · simp only [Spot.abs, map_mul, map_pow]
          gcongr; exact (HeightOneSpectrum.adicAbv_natCast_le_one ..).trans (one_le_pow₀ o)
    _ ≤ Real.exp (E v) ^ (D * n !) * Real.exp (E v) ^ (D * n !) :=
      mul_le_mul (pow_le_pow_right₀ o l) ((pow_le_pow_left₀ (v.abs_nonneg _) (hc _ v) _).trans (pow_le_pow_right₀ o (by omega)))
        (pow_nonneg (v.abs_nonneg _) _) (by positivity)
    _ = _ := by rw [← pow_add, ← Real.exp_nat_mul]; simp; ring

variable (L) in
theorem exists_ht_jetMat (S : Finset K) : ∃ C ≥ 0, ∀ (𝓜 : Blocks K L) (m D : ℕ), ht (plot 𝓜 (jetMat S m D)) ≤ C * (D : ℝ) ^ 2 * 𝓜.scale := by
  obtain ⟨E, p, h⟩ := exists_size S
  refine ⟨2 * ∑ v ∈ E.support, E v, mul_nonneg (by simp) (sum_nonneg fun v _ => p v), fun 𝓜 m D => ?_⟩
  have n : 0 ≤ Finsupp.linearCombination ℝ 𝓜.div E := sum_nonneg fun v _ => Bubble.smul_div_nonneg _ _ (p v)
  have e : ddeg (Finsupp.linearCombination ℝ 𝓜.div E) = (∑ v ∈ E.support, E v) * 𝓜.scale := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, 𝓜.divisorDegree_div, sum_mul]
  have d := deg_plot 𝓜 (h m D)
  rw [deg, sub_eq_zero, map_smul] at d
  refine d.ge.trans ((vol_mono (D' := fun _ => (2 * D : ℝ) • Finsupp.linearCombination ℝ 𝓜.div E) ?_ _).trans (le_of_eq ?_))
  · rintro (_ | _); exacts [fun v => mul_nonneg (by positivity) (n v), le_rfl]
  · simp [rk_graph (rel_plot 𝓜), e]; ring

def marks (X : Line 𝓜) (m : ℕ) : L.Sub (X.pts × Fin m) := pi fun b : X.pts => (X.mark b).pow (Fin m)

theorem neutral_marks (X : Line 𝓜) (m) : Neutral (marks X m) := Neutral.pi fun _ => Neutral.pow (X.neutral _)

theorem sections_eq (X : Line 𝓜) (m D) : X.sections m D = preimage 𝓜 (jetMat X.pts m D) (marks X m) := by
  ext x; simp [Line.sections, marks, op_jetMat]

theorem ht_sections (X : Line 𝓜) (m D) : Bdl (X.sections m D) ∧ ht (X.sections m D) ≤ ht (plot 𝓜 (jetMat X.pts m D)) := by
  have n := Neutral.comap (f := (.snd : Mat (Fin D ⊕ _) _)) (neutral_marks X m)
  have b := Bdl.inf (finiteHeight_plot 𝓜 (a := jetMat X.pts m D)) n.1
  rw [sections_eq]; exact ⟨Bdl.map b, (ht_map_le _ b).trans (ht_inf_neutral (finiteHeight_plot 𝓜) n)⟩

variable {X X' : Line 𝓜}

def parts (X : Line 𝓜) (p m D : ℕ) : L.Sub (Fin p × Fin D) := image 𝓜 (Jet.mat (fun i : Fin p × Fin D => down i.1) (·.2) (p * D)) (X.sections m (p * D))

theorem poly_down (x) (r : Fin p) :
    (poly 𝓜 fun i => op 𝓜 (Jet.mat (fun i : Fin p × Fin D => down i.1) (·.2) (p * D)) x (r, i)) = (down r : Ops K) • poly 𝓜 x := by
  obtain ⟨y, e⟩ := exists_poly (smul_below (A := down r) (E := D) (fun n i l => by
    change (cartier r _).natDegree < _
    rw [Polynomial.X_pow_eq_monomial, cartier_monomial]
    exact lt_of_le_of_lt (b := i / p) (by split; exacts [Polynomial.natDegree_monomial_le _, by simp]) (Nat.div_lt_of_lt_mul (mul_assoc p .. ▸ l))) (poly_below (𝓜 := 𝓜) x))
  simp [← e]

theorem rk_parts (h : 0 < p) : rk (parts X p m D) = rk (X.sections m (p * D)) := rk_image_eq fun x _ e => poly_eq_zero (𝓜 := 𝓜) <| by
  rw [← sum_up_down h (poly 𝓜 x)]
  exact sum_eq_zero fun r _ => by rw [← poly_down, e]; exact (congrArg _ (map_zero _)).trans (smul_zero _)

theorem parts_le (h : 0 ∈ X.unmarkedPoints₂) (l : j ≤ D) :
    (parts X p m D).map (.pull (Prod.map id (Fin.castLE l))) ≤ (X.step m 0 (p * (D + 2 * j * #X.pts))).pow (Fin p × Fin j) := map_le_iff.2 fun y hy => by
  obtain ⟨x, s, rfl⟩ := Blocks.mem_image.1 hy
  refine Lin.Sub.mem_pow.2 fun ⟨r, i⟩ => ?_
  have t : Triangular (0 : K) 0 (times (T 0 ^ (p * j)) * low j * down r) := fun n a f d => by
    simp only [Ops.mul_val, times_val, T_pow_val, _root_.map_zero, sub_zero] at d ⊢
    obtain l | l := le_total a (p * j * n !)
    · exact (pow_dvd_pow _ l).mul_right _
    refine Dvd.dvd.mul_left (Polynomial.X_pow_dvd_iff.2 fun b _ => (coeff_part ..).trans (ite_eq_right_iff.2 fun m => ?_)) _
    exact (coeff_cartier r f b).trans (Polynomial.X_pow_dvd_iff.1 d _ (by nlinarith [r.2, mem_range.1 m]))
  have := Reach.mem_step (j := p * j + i) (k := 2 * p * j) (E := p * (D + 2 * j * #X.pts)) ⟨_, t, rfl⟩ h (mem_sections.1 s) (poly_below x)
    (by nlinarith [i.2, r.pos]) (by linarith)
  rw [mul_smul, mul_smul, times_smul] at this
  simpa [shift_val, low_val] using this

theorem le_jets {E} (h : 0 ∈ X.unmarkedPoints₂) (l : j ≤ D) (d : E + j * #X.pts < D) :
    (X.step m 0 E).pow (Fin j) ≤ (X.sections m D).map (.pull (Fin.castLE l)) := fun v hv => by
  rw [← univ_sum_single v]; refine sum_mem fun i _ => ?_
  obtain ⟨f, hf, b, z⟩ := mem_step.1 (Lin.Sub.mem_pow.1 hv i)
  obtain ⟨s, hs, b, e, -⟩ := exists_section h hf b (((Reach.refl 0 f).smul (T 0 ^ i.1)).op (triangular_proj i)) j
  obtain ⟨x, rfl⟩ := exists_poly (below_mono b (E := D) (by omega))
  refine Lin.Sub.mem_map.2 ⟨x, mem_sections.2 hs, funext fun a => ?_⟩
  simp only [Mat.pull_app, ← poly_val (𝓜 := 𝓜) x, Fin.val_castLE]
  replace e := (sub_mult_iff one_ne_zero).1 e a a.2
  simp only [aff_id] at e z
  simp +contextual [e, Pi.single_apply, Fin.ext_iff, shift_val, z]

end Maass.Legs.Blocks.Flowing
