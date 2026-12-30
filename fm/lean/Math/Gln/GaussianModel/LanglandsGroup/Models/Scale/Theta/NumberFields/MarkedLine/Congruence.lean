import Gln.GaussianModel.Foundations.Motives.NumberFields.MarkedLine.Congruence
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.NumberFields.Defs
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.MarkedLine.Main
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.LocalSolutions.AdmissibleReduction

noncomputable section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields
namespace LanglandsGroupTheory.AnyScale.Fields
open Finset NumberField Filter GaussianFoundations.Theta AnyScale.Jet AnyScale.Bubble Reduction
open GaussianFoundations.Theta.Jet (coeff_part dvd_part excess_pow₂ index_lt part)
open GaussianFoundations.Theta.Bubble (eventually_abs_le house_term valuation_natCast)
open Ideles (Place pnorm)
open scoped Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {p m k j D : ℕ} {𝔭 : Place K} {b c : K} {Δ : ℝ}

section
open Polynomial

def down (r : Fin p) : Ops K := ⟨fun _ => cartier r, fun h => .of_coeff h.short
  (fun _ => natDegree_le_iff_coeff_eq_zero.2 fun i l => by rw [coeff_cartier, coeff_eq_zero_of_natDegree_lt (by nlinarith [r.pos])])
  fun e _ _ => by simp only [coeff_cartier]; exact (h.comp e).coeff⟩

def up (r : Fin p) : Ops K := ⟨fun _ => .mulLeft K (X ^ r.1) ∘ₗ (expand K p).toLinearMap, fun h => (TamePoly.const _).mul (h.subst (X ^ p))⟩

def low (m : ℕ) : Ops K := ⟨fun n => part (range (m * size n)), fun h => h.part⟩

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
    ∃ q, Divisible 𝔭 0 q ∧ (high b m).val n g = (X - C b) ^ (m * size n) * q := by
  have d := hg.comp (Divisible.X.add (.C hb))
  obtain ⟨q, e⟩ := dvd_sub_comm.1 (dvd_part (m * size n) (g.comp (X + C b)))
  refine ⟨q.comp (X - C b), .comp (fun i => ?_) (Divisible.X.sub (.C hb)), ?_⟩
  · simpa only [e, coeff_X_pow_mul] using d.sub (d.part (range (m * size n))) (i + m * size n)
  · change g - (part _ (g.comp (C b + C 1 * X))).comp (C (-b) + C 1 * X) = _
    have e := congrArg (fun f : K[X] => f.comp (X - C b)) e
    simp only [sub_comp, comp_assoc, add_comp, X_comp, C_comp] at e
    rw [show (X - C b + C b : K[X]) = X by ring] at e
    simpa [neg_add_eq_sub, add_comm (C b)] using e

theorem admissible_mat {κ : Type} [Finite κ] (A : κ → Ops K) (k D) : Admissible (Jet.mat A k D) := by
  choose E h using fun x : κ × Fin D => (blk (A x.1) (k x.1) x.2).2
  obtain ⟨M, l⟩ := Finite.exists_le E
  exact ⟨M, fun v n i j => (h (i.1, j.1) v n i.2 j.2).trans (by gcongr; exact l _ v)⟩

theorem Fermat.reduces [Reductions L] (h : Fermat p 𝔭 b c) (pos : 0 < Δ) (le : Δ ≤ k * Real.log (pnorm 𝔭)) (m D) (r s : Fin p) :
    Reduces (red (Δ • 𝓜.div 𝔭)) (op 𝓜 (Jet.mat (fun _ : Fin m => aff c 1 * down r * high b (p * (m + k)) * up s) (·.1) D)) fun _ => 0 := by
  refine reduces_zero 𝓜 (admissible_mat ..) (fun n i l => ?_) pos le
  obtain ⟨q, d, e⟩ := exists_high h.left (g := (up s).val n (X ^ (l.1 * size n + l.2)))
    ((Divisible.X.pow₀ _).mul ((Divisible.X.pow₀ _).comp (Divisible.X.pow₀ p))) (p * (m + k)) n
  simp only [Jet.mat, Matrix.of_apply, blk_val, Ops.mul_val, e, aff_val, map_one, one_mul, add_comm (C c)]
  rw [mul_assoc, add_mul]; exact h.valuation_le r d (index_lt i.1.2 i.2)

end

open Lin.Sub

def jetMat (S : Finset K) (m D : ℕ) : Big K (S × Fin m) (Fin D) := fun n => .of fun k l => taylor k.1.1.1 m D n (k.1.2, k.2) l

theorem op_jetMat {S : Finset K} (x i) : op 𝓜 (jetMat S m D) x i = (aff i.1.1 1 • poly 𝓜 x).val i.2 := op_taylor i.1.1 x i.2

theorem exists_size (S : Finset K) : ∃ E : Spot K →₀ ℝ, 0 ≤ E ∧
    ∀ m (D : ℕ) (v : Spot K) n k i, v.abs (jetMat S m D n k i) ≤ Real.exp (((2 * D : ℝ) • E) v * size n) := by
  obtain ⟨E, p, h2, hc⟩ := ((eventually_ge_atTop 0).and ((eventually_abs_le (2 : K)).and (eventually_all.2 fun s : S => eventually_abs_le s.1))).exists
  refine ⟨E, p, fun m D v n k i => ?_⟩
  have o : 1 ≤ Real.exp (E v) := Real.one_le_exp (p v)
  have l : index i ≤ D * size n := (index_lt i.1.2 i.2).le
  calc _ ≤ Real.exp (E v) ^ index i * v.abs k.1.1.1 ^ (index i - index (k.1.2, k.2)) := by
        simp only [jetMat, taylor, Matrix.of_apply]; cases v
        · refine (pow_le_pow_left₀ (house_nonneg _) (by simpa only [pow_zero, one_mul] using house_term 0 _ _ _ k.1.1.1) _).trans ?_
          rw [mul_pow, pow_right_comm, pow_right_comm _ (_ - _)]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (pow_nonneg (Spot.abs_nonneg none _) _)
          simpa [Spot.abs, show house (2 : K) = 2 by simpa using house_intCast (K := K) 2] using h2 none
        · simp only [Spot.abs, map_mul, map_pow]
          gcongr; exact (HeightOneSpectrum.adicAbv_natCast_le_one ..).trans (one_le_pow₀ o)
    _ ≤ Real.exp (E v) ^ (D * size n) * Real.exp (E v) ^ (D * size n) :=
      mul_le_mul (pow_le_pow_right₀ o l) ((pow_le_pow_left₀ (v.abs_nonneg _) (hc _ v) _).trans (pow_le_pow_right₀ o (by omega)))
        (pow_nonneg (v.abs_nonneg _) _) (by positivity)
    _ = _ := by rw [← pow_add, ← Real.exp_nat_mul]; simp; ring

variable (𝓜) in
theorem exists_ht_jetMat (S : Finset K) : ∃ C ≥ 0, ∀ m D : ℕ, ht (plot 𝓜 (jetMat S m D)) ≤ C * (D : ℝ) ^ 2 := by
  obtain ⟨E, p, h⟩ := exists_size S
  have n : 0 ≤ Finsupp.linearCombination ℝ 𝓜.div E := sum_nonneg fun v _ => prime_nonneg _ _ (p v)
  refine ⟨2 * ddeg (Finsupp.linearCombination ℝ 𝓜.div E), mul_nonneg (by simp) (Divisors.degree_nonneg _ _ n), fun m D => ?_⟩
  have d := deg_plot 𝓜 (h m D)
  rw [deg, sub_eq_zero, map_smul] at d
  refine d.ge.trans ((vol_mono (D' := fun _ => (2 * D : ℝ) • Finsupp.linearCombination ℝ 𝓜.div E) ?_ _).trans (le_of_eq ?_))
  · rintro (_ | _); exacts [fun v => mul_nonneg (by positivity) (n v), le_rfl]
  · simp [rk_graph (rel_plot 𝓜)]; ring

def marks (X : Line 𝓜) (m : ℕ) : L.Sub (X.pts × Fin m) := pi fun b : X.pts => (X.mark b).pow (Fin m)

theorem neutral_marks (X : Line 𝓜) (m) : Neutral (marks X m) := Neutral.pi fun _ => Neutral.pow (X.neutral _)

theorem sections_eq (X : Line 𝓜) (m D) : X.sections m D = preimage 𝓜 (jetMat X.pts m D) (marks X m) := by
  ext x; simp [Line.sections, marks, op_jetMat]

theorem ht_sections (X : Line 𝓜) (m D) : Bdl (X.sections m D) ∧ ht (X.sections m D) ≤ ht (plot 𝓜 (jetMat X.pts m D)) := by
  have n := Neutral.comap (f := (.snd : Mat (Fin D ⊕ _) _)) (neutral_marks X m)
  have b := Bdl.inf (isBundle_graph 𝓜 (a := jetMat X.pts m D)) n.1
  rw [sections_eq]; exact ⟨Bdl.map b, (ht_map_le _ b).trans (ht_inf_neutral (isBundle_graph 𝓜) n)⟩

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

theorem parts_le (h : 0 ∈ X.unmarkedPoints₃) (l : j ≤ D) :
    (parts X p m D).map (.pull (Prod.map id (Fin.castLE l))) ≤ (X.step m 0 (p * (D + 2 * j * #X.pts))).pow (Fin p × Fin j) := map_le_iff.2 fun y hy => by
  obtain ⟨x, s, rfl⟩ := AnyScale.mem_image.1 hy
  refine Lin.Sub.mem_pow.2 fun ⟨r, i⟩ => ?_
  have t : Triangular (0 : K) 0 (times (T 0 ^ (p * j)) * low j * down r) := fun n a f d => by
    simp only [Ops.mul_val, times_val, T_pow_val, _root_.map_zero, sub_zero] at d ⊢
    obtain l | l := le_total a (p * j * size n)
    · exact (pow_dvd_pow _ l).mul_right _
    refine Dvd.dvd.mul_left (Polynomial.X_pow_dvd_iff.2 fun b _ => (coeff_part ..).trans (ite_eq_right_iff.2 fun m => ?_)) _
    exact (coeff_cartier r f b).trans (Polynomial.X_pow_dvd_iff.1 d _ (by nlinarith [r.2, mem_range.1 m]))
  have := Reach.mem_step (j := p * j + i) (k := 2 * p * j) (E := p * (D + 2 * j * #X.pts)) ⟨_, t, rfl⟩ h (mem_sections.1 s) (poly_below x)
    (by nlinarith [i.2, r.pos]) (by linarith)
  rw [mul_smul, mul_smul, times_smul] at this
  simpa [shift_val, low_val] using this

theorem le_jets {E} (h : 0 ∈ X.unmarkedPoints₃) (l : j ≤ D) (d : E + j * #X.pts < D) :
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

variable [Reductions L]

theorem exists_reduced (H : ∀ c ∈ X'.pts, ∃ b, X.mark b = X'.mark c ∧ Fermat p 𝔭 b c) (pos : 0 < Δ) (le : Δ ≤ k * Real.log (pnorm 𝔭)) (m D) :
    ∃ S, red (Δ • 𝓜.div 𝔭) (X'.sections m D) ≤ S ∧ red (Δ • 𝓜.div 𝔭) (parts X p (p * (m + k)) D) ≤ pi (fun _ : Fin p => S) ∧
      rk S ≤ rk (X'.sections m D) + ht (plot 𝓜 (jetMat X'.pts m D)) / Δ := by
  choose b mark fermat using fun c : X'.pts => H c c.2
  obtain ⟨u, R⟩ := reduces 𝓜 (p := 𝔭) ⟨_, (exists_size X'.pts).choose_spec.2 m D⟩
    (fun n k i => (map_mul ..).trans_le (mul_le_one' (valuation_natCast ..) ((map_pow ..).trans_le (pow_le_one' (fermat k.1.1).right _)))) pos
  have P := posDiv_prime 𝓜.toPrimeDivisors (some 𝔭) pos
  let Y : L.Sub (Fin D ⊕ _) := (marks X' m).comap .snd
  have n : Neutral Y := Neutral.comap (neutral_marks ..)
  have mem {x} (h : u x ∈ red _ (marks X' m)) : x ∈ (red _ (plot 𝓜 (jetMat X'.pts m D)) ⊓ red _ Y).map .fst :=
    ⟨Sum.elim x (u x), ⟨(R.rel_iff (rel_plot 𝓜) _ _).2 rfl, (red_comap _ (neutral_marks ..)).ge (by simpa using h)⟩, by simp⟩
  refine ⟨_, fun x h => mem (R.mapsTo (by simp [sections_eq]) x h), fun x h => Lin.Sub.mem_pi.2 fun r => mem ?_, (rk_map_le ..).trans ?_⟩
  · rw [marks, Lax.map_pi]; refine Lin.Sub.mem_pi.2 fun c => ?_
    have := (((Reduces.mat (.pull (c, ·))).comp (R.comp (.mat (.pull (r, ·))))).sub
      (.sum (s := univ) fun s _ => (AnyScale.Fields.Fermat.reduces (fermat c) pos le m D r s).comp (.mat (.pull (s, ·))))).mapsTo (Y := (X'.mark c).pow _) (fun y hy => ?_) x h
    · simpa using! this
    obtain ⟨y, s, rfl⟩ := AnyScale.mem_image.1 hy
    have o := (obeys_iff_jet (X.off _) one_ne_zero).1 (mem_sols.1 (mem_sections.1 s) (b c))
    have v : poly 𝓜 y - high (b c) (p * (m + k)) • poly 𝓜 y ∈ valued (X'.mark c) := by
      rw [high, sub_smul, one_smul, sub_sub_cancel, mul_smul, mul_smul, ← mark]
      exact smul_valued ((mem_valued (X.off _)).2 fun i => by rw [low_val]; split; exacts [o i ‹_›, zero_mem _]) _
    have e s : poly 𝓜 ((Mat.pull (s, ·)).app (op 𝓜 (Jet.mat (fun i : Fin p × Fin D => down i.1) (·.2) (p * D)) y)) =
      (down s : Ops K) • poly 𝓜 y := by rw [Mat.pull_app, poly_down]
    refine Lin.Sub.mem_pow.2 fun i => ?_
    convert v (aff c.1 1 * down r) i using 2
    rw [Pi.sub_apply, Mat.pull_app, Finset.sum_apply]
    simp only [op_jetMat, op_mat _ _ _ i, e, mul_smul, ← Pol.sum_val, ← smul_sum, sum_up_down r.pos, smul_sub, Pol.sub_val]
  · have l := distAt_liouville P.nonneg (isBundle_graph 𝓜 (a := jetMat X'.pts m D)) n.1
    have e : rk (X'.sections m D) = rk (plot 𝓜 (jetMat X'.pts m D) ⊓ Y) := sections_eq X' m D ▸ rk_map_eq fun x h z => by
      have k := mem_plot.1 h.1
      rw [show (fun i => x (.inl i)) = 0 by simpa using z, _root_.map_zero] at k
      ext (i | i); exacts [by simpa using congrFun z i, congrFun k.symm i]
    rw [map_smul, 𝓜.divisorDegree_div, n.2, smul_eq_mul] at l
    rw [rk_inf_red P, e, add_le_add_iff_left, le_div_iff₀ pos]; linarith

theorem frobenius {E} (H : ∀ c ∈ X'.pts, ∃ b, X.mark b = X'.mark c ∧ Fermat p 𝔭 b c) (h : 0 ∈ X.unmarkedPoints₃) (h' : 0 ∈ X'.unmarkedPoints₃) (hp : 0 < p)
    (pos : 0 < Δ) (le : Δ ≤ k * Real.log (pnorm 𝔭)) (d : E + j * #X'.pts < D) (m) :
    p * j * exc (red (Δ • 𝓜.div 𝔭) (X'.step m 0 E)) (red _ (X.step (p * (m + k)) 0 (p * (D + 2 * j * #X.pts)))) + rk (X.sections (p * (m + k)) (p * D)) ≤
      p * (rk (X'.sections m D) + 2 * (ht (plot 𝓜 (jetMat X'.pts m D)) / Δ)) := by
  obtain ⟨S, small, big, r⟩ := exists_reduced H pos le m D
  have l : j ≤ D := by nlinarith [card_pos.2 ⟨0, X'.unmarkedPoints_subset₃ h'⟩]
  have P := posDiv_prime 𝓜.toPrimeDivisors (some 𝔭) pos
  have dd : ddeg (Δ • 𝓜.div 𝔭) = Δ := by simp [𝓜.divisorDegree_div]
  generalize Δ • 𝓜.div 𝔭 = V at *
  let f : Mat (Fin D) (Fin j) := .pull (Fin.castLE l)
  let g : Mat (Fin p × Fin D) (Fin p × Fin j) := .pull (Prod.map id (Fin.castLE l))
  obtain ⟨b, low⟩ := ht_sections X' m D
  have e₁ : exc ((red V (X'.step m 0 E)).pow (Fin j)) (S.map f) ≤ ht (plot 𝓜 (jetMat X'.pts m D)) / Δ := by
    grw [← Lax.map_pow, excess_mono₃ ((red V).mono (le_jets h' l d)) (Lin.Sub.map_mono f small), excess_of_ge₂ ((red V).map_le _ f), le_div_iff₀' pos, ← dd, mul_sub,
      mul_rk_map_red P.nonneg, (red V).rk_eq, lenAt_liouville f V b, ← ht_nonneg (Bdl.map b), ← ht_nonneg (Bdl.inf b (Bdl.comap Bdl.bot))]
    simpa
  have e₂ : exc (pi fun _ : Fin p => S.map f) ((red V (X.step (p * (m + k)) 0 (p * (D + 2 * j * #X.pts)))).pow _) ≤
      p * rk S - rk (X.sections (p * (m + k)) (p * D)) := by
    refine (excess_mono₃ (fun x m => ?_) ?_).trans ((excess_map_le₃ g _ _).trans ((excess_of_ge₂ big).trans_le (by simp [rk_parts hp])))
    · choose y s e using fun r => Lin.Sub.mem_map.1 (Lin.Sub.mem_pi.1 m r)
      exact Lin.Sub.mem_map.2 ⟨fun i => y i.1 i.2, Lin.Sub.mem_pi.2 s, funext fun i => by simpa [f, g] using congrFun (e i.1) i.2⟩
    · rw [← Lax.map_pow]; exact ((red V).map_le _ g).trans ((red V).mono (parts_le h l))
  have t := (excess_triangle₄ (pi fun _ : Fin p => (red V (X'.step m 0 E)).pow (Fin j)) _ _).trans (add_le_add le_rfl e₂)
  rw [excess_pi₂, show (pi fun _ : Fin p => (red V (X'.step m 0 E)).pow (Fin j)) = (red V (X'.step m 0 E)).pow _ by ext; simp, GaussianFoundations.excess_pow] at t
  grw [e₁, r] at t; simp at t; linarith

end LanglandsGroupTheory.AnyScale.Fields
