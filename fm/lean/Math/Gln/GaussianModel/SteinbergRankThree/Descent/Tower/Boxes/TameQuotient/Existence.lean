import Gln.GaussianModel.RankTwo.TameSystems.Perturbation.TameSubsheaves
import Gln.GaussianModel.MaassForms.Variety.Roof.Taylor

noncomputable section
namespace SteinbergRankThree.Descent.Tame
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {A C K N X Z : Ω.Sub Unit} {c l q ε τ : ℝ}

theorem ht_le_of_spans {A : ℕ → Ω.Sub Unit} {S} (k : V.family.Subsheaf fun _ => K) (x : V.family.Subsheaf fun _ => X) (le : X ≤ K) (p : rk K < 1)
    (ok : On S K) (ox : On S X) (oN : On Sᶜ N) (oA : ∀ n, On Sᶜ (A n)) (z : V.const Z) (r : V.family.Rational fun n => sys N (A n)) (sub : ∀ n, A n ≤ N)
    (near : Tendsto (fun n => dist (Z ⊔ A n) (A n ⊔ K ⊓ N) / exc N (A n)) V.family.𝒰 (𝓝 0)) (i) :
    ht ((V.height i).emb K) ≤ ht ((V.height i).emb X) + V.family.deg (fun n => sys N (A n)) i * (rk K - rk X) := by
  have key {Y} (y : V.family.Subsheaf fun _ => Y) (o : On S Y) (p : rk Y < 1) : ∃ t : ℝ → ℝ,
      Tendsto t atTop (𝓝 (ht ((V.height i).emb Y) + (1 - rk Y) * V.family.deg (fun n => sys N (A n)) i)) ∧
      ∀ Λ ≥ 0, Tendsto (fun n => tiltHt Λ ((V.height i).emb (A n ⊔ Y ⊓ N)) / exc N (A n)) V.family.𝒰 (𝓝 (t Λ)) := by
    have ⟨f, b⟩ := subsheaf_family_iff.1 y
    have e : exc ⊤ Y = 1 - rk Y := by simp [exc]
    replace p := sub_pos.2 p
    have ⟨s, d⟩ := Sheaf.rational_fixed (Sys.over_sys.2 ⟨Class.top _, f, e ▸ p⟩) le_top b
    refine ⟨_, ?_, fun Λ l => (((s.mul r).over.tendsto_tilt i l).const_mul (1 - rk Y)).congr' ?_⟩
    · convert ((s.mul r).tendsto_deg i).const_mul (1 - rk Y) using 2
      rw [deg_mul s r, d, e]; field_simp
    filter_upwards [r.over] with n a
    obtain ⟨c, a, -⟩ := Sys.over_sys.1 a
    have m := sys_mul (Class.top _) o oN (oA n)
    have rank := congrArg Sys.rank m
    simp only [top_inf_eq, Sys.rank_mul, Sys.rank_sys, e] at m rank
    change _ * ((V.height i).tilt (sys ⊤ Y * sys N (A n)) (Λ * 1) / 1) = _
    rw [m, mul_one, div_one, (V.height i).tilt_sys (V.le c) (Class.sup _ f a), ← rank, ← PHom.map_inf _ (V.le c) (Class.sup _ f a), inf_comm N, sup_comm Y,
      sup_inf_assoc_of_le _ (sub n)]
    field_simp
  obtain ⟨t, a, b⟩ := key k ok p
  obtain ⟨t', a', b'⟩ := key x ox ((rk_mono le).trans_lt p)
  have := le_of_tendsto_of_tendsto a a' <| (eventually_ge_atTop 0).mono fun Λ l => by
    refine (le_of_tendsto_of_tendsto (b Λ l) ((b' Λ l).add (near.const_mul (Λ + Λ))) ?_).trans_eq (by simp)
    filter_upwards [r.over] with n a
    obtain ⟨c, a, p⟩ := Sys.over_sys.1 a
    have f {Y} (y : V.family.Subsheaf fun _ => Y) : V.field (A n ⊔ Y ⊓ N) := Class.sup _ a (Class.inf _ (subsheaf_family_iff.1 y).1 (V.le c))
    have d : dist (A n ⊔ K ⊓ N) (A n ⊔ X ⊓ N ⊔ Z) ≤ dist (Z ⊔ A n) (A n ⊔ K ⊓ N) := by
      have := dist_sup_sup (X ⊓ N) (Z ⊔ A n) (X ⊓ N) (A n ⊔ K ⊓ N)
      rw [dist_self, zero_add, sup_eq_right.2 (le_sup_of_le_right (inf_le_inf_right N le)), dist_comm] at this
      convert this using 2; ac_rfl
    rw [← mul_div_assoc, ← add_div, ← Norms.skewHt_self]
    grw [Norms.skewHt_le_add l l _ ((V.height i).emb (A n ⊔ X ⊓ N ⊔ Z)), (V.height i).emb.dist_eq (f k) (Class.sup _ (f x) (V.le z)), d,
      PHom.map_sup _ (f x) (V.le z), Norms.skewHt_sup_le l l, Norms.skewHt_self, Norms.skewHt_self, tiltHt_neutral l ((V.height i).neutral z), add_zero]
  linarith

theorem total_eq (x : V.family.Subsheaf fun _ => X) :
    V.family.dot V.family.rulings (V.family.chern fun _ => X) = ht ((V.height 0).emb X) + ht ((V.height 1).emb X) := by
  rw [dot_rulings, x.degree_family, x.degree_family]

theorem subsheaf_const (n : V.const N) : V.family.Subsheaf fun _ => N := subsheaf_family_iff.2 ⟨V.le n, fun i => ((V.height i).neutral n).1⟩

theorem upperLe_sub {b : ℝ} (a : V.family.Subsheaf fun _ => A) (sq : SquaresLe (V.family.slack V.family.rulings fun _ => A) q) (k : V.const C)
    (p : 0 < exc C A) (b0 : 0 ≤ b) (le : heightsConst * q ≤ exc C A * b ^ 2) : V.family.UpperLe (fun _ => sys C A) b := by
  have e : exc ⊤ A = V.family.corank fun _ => A := by simp [exc]
  have pos : 0 < exc ⊤ A := p.trans_le (by gcongr; exact le_top)
  have r := a.rational (e ▸ pos)
  have sub : ∀ᶠ n in V.family.𝒰, (sys C A).IsSub (V.family.const n) (sys ⊤ A) := .of_forall fun _ => ⟨C, ⊤, A, k, le_top, rfl, rfl⟩
  have share : Tendsto (fun _ : ℕ => (sys C A).rank / (sys ⊤ A).rank) V.family.𝒰 (𝓝 (exc C A / exc ⊤ A)) := by simp
  have s : V.family.Rational fun _ => sys C A := (r.of_share (div_pos p pos) (sub.mono fun _ s => ⟨s, by simp [pos.ne']⟩)).1
  refine ⟨s, b0, fun R l => le_of_mul_le_mul_left ?_ p⟩
  grw [← le, ← a.squaresLe_tail sq R l, mul_left_comm, ← intervalIntegral.integral_const_mul (exc C A), ← e]
  gcongr 2 * ?_
  refine intervalIntegral.integral_mono_on l ((TwoHeights.integrable (fun _ p _ _ l => ?_) le_rfl l).const_mul _)
    ((TwoHeights.integrable (fun _ p _ _ l => r.over.tail_anti p l) le_rfl l).const_mul _) fun u m => ?_
  · exact Finset.sum_le_sum fun i _ => s.upper_anti i p l
  rw [tail, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  grw [← r.upper_le_sub i m.1, ← r.upper_sub (div_pos p pos) sub share i m.1]
  field_simp; rfl

variable (k : V.family.Subsheaf fun _ => K) (n : V.const N) (le : K ≤ N)
  (low : ∀ X ≤ K, (V.family.Subsheaf fun _ => X) → ∀ i, ht ((V.height i).emb K) ≤ ht ((V.height i).emb X) + l * (rk K - rk X))
include k n le low

theorem exists_tames (t : 0 ≤ τ) (big : 2 * l ≤ τ) : ∃ A ∈ Set.Icc K N, V.family.Tames τ (fun _ => A) fun _ => K := by
  obtain ⟨Z, z, least⟩ := exists_fixed_trunc_eq V t K
  have s : V.family.Subsheaf fun _ => Z ⊔ K := z.sup k
  have m : V.family.Subsheaf fun _ => Z ⊓ K := z.inf k
  have a : V.family.Subsheaf fun _ => (Z ⊔ K) ⊓ N := s.inf (subsheaf_const n)
  have above : K ≤ (Z ⊔ K) ⊓ N := le_inf le_sup_right le
  refine ⟨_, ⟨above, inf_le_right⟩, t, a, (a.trunc_le V.family.nef_rulings t _).antisymm' ?_⟩
  have sub {X Y} (x : V.family.Subsheaf fun _ => X) (y : V.family.Subsheaf fun _ => Y) : letI h (X : Ω.Sub Unit) := V.family.dot V.family.rulings (V.family.chern fun _ => X)
      h (X ⊔ Y) + h (X ⊓ Y) ≤ h X + h Y := by
    have := NumLe.of_le (x.submodular y) V.family.nef_rulings
    rw [map_add, map_add, add_comm] at this
    exact this
  have gap : dist ((Z ⊔ K) ⊓ N) K + (rk K - rk (Z ⊓ K)) ≤ dist Z K := by
    rw [dist_eq_excess_add_excess, dist_eq_excess_add_excess, excess_eq_zero₂.2 above, excess_of_ge₂ above, excess_eq_rank_sub_rank_inf₂ K Z, inf_comm K, exc]
    linarith [rk_mono (inf_le_left (a := Z ⊔ K) (b := N))]
  have zero := total_eq (subsheaf_const n)
  rw [((V.height 0).neutral n).2, ((V.height 1).neutral n).2] at zero
  rw [← least, gap_family]
  linear_combination sub z k + sub s (subsheaf_const n) + zero + (nef_chern (𝓕 := V.family) fun _ => Z ⊔ K ⊔ N).total_nonneg + total_eq k - total_eq m +
    low _ inf_le_right m 0 + low _ inf_le_right m 1 + τ * gap + mul_le_mul_of_nonneg_right big (sub_nonneg.2 (rk_mono (inf_le_right (a := Z) (b := K))))

theorem exists_tame (p : 0 < c) (e : 0 < ε) : ∃ A ∈ Set.Icc K N, ∃ b ≥ 1, (V.family.Subsheaf fun _ => A) ∧ exc A K * b ^ 2 ≤ ε ∧
    (∀ i, ht ((V.height i).emb A) ≤ ht ((V.height i).emb K) + ε) ∧ ∀ C, V.const C → c ≤ exc C A → V.family.UpperLe (fun _ => sys C A) b := by
  obtain ⟨A, a⟩ := Filter.skolem.1 (((eventually_ge_atTop 0).and (eventually_ge_atTop (2 * l))).mono fun τ t => exists_tames k n le low t.1 t.2)
  have fast : Tendsto (fun τ => τ * dist (A τ) K) atTop (𝓝 0) := by
    have := ((k.slack_arbitrarily_small V.family.nef_rulings one_pos (by rw [one_smul])).comp (tendsto_id.atTop_div_const two_pos)).const_mul 2
    refine squeeze_zero' (a.mono fun τ a => mul_nonneg a.2.nonneg dist_nonneg) (a.mono fun τ a => ?_) (mul_zero (2 : ℝ) ▸ this)
    have := a.2.gap_le (div_nonneg a.2.nonneg zero_le_two)
    rw [gap_family] at this
    simp only [Function.comp, id]
    linarith [Move.slack_nonneg k a.2.nonneg]
  have near : Tendsto (fun τ => dist (A τ) K) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_ge_atTop 1).mono fun _ => le_mul_of_one_le_left dist_nonneg) fast
  obtain ⟨δ, d, lower⟩ := k.exists_chern_le e
  have h0 := (nef_chern (𝓕 := V.family) fun _ => K).total_nonneg
  have c0 := heightsConst_pos
  set q := heightsConst * (2 * V.family.dot V.family.rulings (V.family.chern fun _ => K)) / c with hq
  obtain ⟨τ, ⟨m, a⟩, close, small⟩ := (a.and ((near.eventually_le_const d).and ((near.add (fast.const_mul q)).eventually_le_const (v := 0 + q * 0) (u := ε) (by simpa)))).exists
  have t := a.nonneg
  have sq : √(1 + q * τ) ^ 2 = 1 + q * τ := Real.sq_sqrt (by positivity)
  refine ⟨_, m, √(1 + q * τ), Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity)), a.subsheaf, ?_, ?_, fun C z l => ?_⟩
  · rw [dist_eq_excess_add_excess, excess_eq_zero₂.2 m.1] at small
    rw [sq]; linarith
  · have b (i) : ht ((V.height i).emb K) ≤ ht ((V.height i).emb (A τ)) + ε := by
      have := lower _ a.subsheaf ((gap_family ..).trans_le close) (V.family.nef_ruling (i + 1))
      rwa [dot_ruling_succ, dot_ruling_succ, map_add, map_smul, k.degree_family, a.subsheaf.degree_family, Roofs.degree_rulings, smul_eq_mul, mul_one] at this
    have := a.ht_le k
    rw [total_eq k, total_eq a.subsheaf, gap_family] at this
    have := mul_nonneg t (dist_nonneg (x := A τ) (y := K))
    exact Fin.forall_fin_two.2 ⟨by linarith [b 1], by linarith [b 0]⟩
  · refine upperLe_sub a.subsheaf (a.squaresLe k) z (p.trans_le l) (Real.sqrt_nonneg _) ?_
    grw [← l, sq, hq]
    field_simp; linarith

end SteinbergRankThree.Descent.Tame
