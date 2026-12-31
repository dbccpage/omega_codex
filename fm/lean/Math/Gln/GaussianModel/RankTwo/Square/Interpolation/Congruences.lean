import Gln.GaussianModel.RankTwo.Square.Functions
import Gln.GaussianModel.RankTwo.Square.Kernels.Factor
import Gln.GaussianModel.RankTwo.Square.Kernels.SharpLiouville
import Gln.GaussianModel.RankTwo.Square.FarImages.ReducedExcess
import Gln.GaussianModel.RankTwo.Square.Interpolation.CrossingPrimes

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} {P : SubField L}
  {A : Posn → L.Sub ι} {φ : Posn → ℝ} {η a : ℝ}

namespace Interpolation

theorem excTo_le_mul_excess (X Y : L.Sub ι) (v) (p : 0 ≤ a) : excessUpToDepth X Y v a ≤ a * exc X Y := by grw [excessUpToDepth_le_mul _ _ _ p, excessAt_le_excess]

theorem excTo_sup_le (X X' Y : L.Sub ι) (v) (p : 0 ≤ a) : excessUpToDepth (X ⊔ X') Y v a ≤ excessUpToDepth X Y v a + excessUpToDepth X' Y v a + (a * exc X X' - excessUpToDepth X X' v a) := by
  have e : exc (X ⊔ X') X' = exc X X' := by simp [exc]
  linarith [Far.excTo_four v (X ⊔ X') Y X X' a, e ▸ excTo_le_mul_excess (X ⊔ X') X' v p, excTo_of_le (v := v) (a := a) (le_sup_left : X ≤ X ⊔ X')]

theorem clean_pow {S} {X : L.Sub ι} {K : L.Sub Unit} (x : On Sᶜ X) (k : On S K) (v) : Clean X (K.pow ι) v := by
  refine Far.of_isClosed_of_bdl_on X x (isClosed_le (by fun_prop) (by fun_prop)) fun X b x => ?_
  refine Far.of_isClosed_of_bdl_on K k (isClosed_le (by fun_prop) (by fun_prop)) fun K c k => ?_
  have i := On.indep_compl k x
  rw [Clean, excAt_eq b (Bdl.pow c), sheaf_pow c, tail_sup_pow (apart_sheaf i), tail_sheaf, tail_sheaf, sheafCorank_sheaf b, sheafCorank_sheaf c, exc_pow_eq_rk_mul_one_sub i.symm]
  simp only [rk_pow, Nat.card_unique, Nat.cast_one]; linarith

theorem exists_loss (X Y : L.Sub ι) (e : 0 < η) :
    ∃ loss : L.Place → ℝ, 0 ≤ loss ∧ Integrable loss ∧ ∀ᵐ v, ∀ a ≥ 0, a * exc X Y - excessUpToDepth X Y v a ≤ η * a + loss v := by
  obtain ⟨X', x, d⟩ := Degrees.dense.exists_dist_lt X (half_pos e)
  obtain ⟨Y', y, d'⟩ := Degrees.dense.exists_dist_lt Y (half_pos e)
  refine ⟨_, colength_nonneg X' Y', integrable_colength .., (ae_le_excTo x y).mono fun v h a p => ?_⟩
  rw [dist_eq_excess_add_excess] at d d'
  linear_combination h a p + excessUpToDepth_le X' Y' X Y v p + a * (d.le + d'.le + excess_triangle₄ X X' Y + excess_triangle₄ X' Y' Y)

theorem enlargedScale_strip {d s t : Posn} {τ ℓ ℓ' h h'} (p : 0 ≤ d.1) (l : h' ≤ h) (sub : boxAt (t - d) ℓ' ⊆ boxAt s ℓ) (deep : τ ≤ (h - h') * exp (t.1 - d.1)) :
    Thicker d τ (strip s ℓ h) (strip t ℓ' h') := .of_forall fun σ n => by
  have m := mem_boxAt_of_strip n; have := sub_nonneg.2 l
  grw [strip_of_mem m, strip_of_mem (sub (by rwa [← add_mem_boxAt (t := d), sub_add_cancel])), min_eq_left (by simpa), deep,
    show t.1 - d.1 ≤ σ.1 from sub_le_iff_le_add.2 m.1.1.le]
  simp [mul_assoc, ← exp_add]

theorem enlargedScale_crossingPrimes {s t ℓ ℓ' h h'} {p : RayPrime} (m : p ∈ crossingPrimes s ℓ ℓ' t) (l : h' ≤ h) :
    Thicker p.frob ((h - h') * exp (t.1 - log p)) (strip s ℓ h) (strip t ℓ' h') := enlargedScale_strip (log_prime_pos p).le l (crossingPrimes_subset m) le_rfl

variable [Q.Crossings]

theorem eq_of_unit_pos {p q : RayPrime} {v} (u : 0 < Q.unit (p, v)) (u' : 0 < Q.unit (q, v)) : p = q := Crossings.prime_eq u u'

variable (Q) in
theorem sum_integral_le {α : Type*} {s : Finset α} {p : α → RayPrime} {f : α → L.Place → ℝ} {loss : L.Place → ℝ} (inj : InjOn p s)
    (i : ∀ a, Integrable (f a)) (n : 0 ≤ loss) (j : Integrable loss) (z : ∀ a v, Q.unit (p a, v) = 0 → f a v = 0)
    (h : ∀ a ∈ s, ∀ᵐ v, 0 < Q.unit (p a, v) → f a v ≤ loss v) : ∑ a ∈ s, ∫ v, f a v ≤ ∫ v, loss v := by
  rw [← integral_finsetSum _ fun a _ => i a]
  refine integral_mono_ae (integrable_finsetSum _ fun a _ => i a) j ((s.eventually_all.2 h).mono fun v h => ?_)
  have z a (k : ¬0 < Q.unit (p a, v)) := z a v ((not_lt.1 k).antisymm (Crossings.unit_nonneg _))
  by_cases e : ∃ a ∈ s, 0 < Q.unit (p a, v)
  · obtain ⟨a, m, u⟩ := e
    exact (s.sum_eq_single_of_mem a m fun b k n => z b fun u' => n (inj k m (eq_of_unit_pos u' u))).trans_le (h a m u)
  · exact (Finset.sum_eq_zero fun a m => z a fun u => e ⟨a, m, u⟩).trans_le (n v)

end Interpolation
open Interpolation
variable [Q.Crossings]

theorem Factor.exists_congruent_K (F : Q.Factor) (p : Profile φ) (e : 0 < η) : ∃ δ > 0, ∀ (s t : Posn) (x : PrimePlace L), 0 < Q.unit x →
    ‖t - x.1.frob - s‖ ≤ δ → ∀ τ ∈ Icc 0 (δ * exp s.1), excessUpToDepth (F.K (shift s φ)) (F.K (shift t φ)) x.2 (τ * Q.unit x) ≤ η * (τ * Q.unit x) := by
  obtain ⟨R, r, bound⟩ := p.exists_bound
  obtain ⟨δ', d', near⟩ := Metric.continuous_iff.1 (F.continuous_K_shift p) 0 _ (half_pos e)
  have w := F.width_pos
  obtain ⟨δ, d, d₁, d₂⟩ := ((eventually_lt_nhds d').and ((show Continuous fun δ => 2 * R * (δ * exp (δ + R)) by fun_prop).continuousAt (x := 0)
    |>.eventually_lt_const (u := F.width * (η / 2)) (by simp; positivity))).exists_gt
  refine ⟨δ, d, fun s t x u close τ ⟨n, deep⟩ => ?_⟩
  have k : 0 ≤ δ * exp (δ + R) := by positivity
  have c := profile_slabStrip (ξ := (-R, 0)) (a := 2 * R) (b := 2) k
  have q := p.sub (p.inf c) inf_le_left
  have van := Crossings.vanishes F (τ := τ) 1 u .zero (p.shift (t - x.1.frob)) (q.shift t) le_rfl (.of_forall fun σ => by
    simp only [one_smul, shift, Pi.sub_apply, Pi.inf_apply, sub_sub_eq_add_sub]
    intro z
    have lt : slabStrip (-R, 0) (2 * R) 2 (δ * exp (δ + R)) (σ + x.1.frob - t) < φ (σ + x.1.frob - t) := by contrapose! z; simp [z]
    have b := abs_lt.1 ((Posn.abs_fst_le _).trans_lt (bound _ ((c.nonneg _).trans_lt lt).ne')); have near := abs_le.1 ((Posn.abs_fst_le _).trans close)
    have turn := Posn.norm_turn_le (σ + x.1.frob - t).2
    grw [min_eq_right lt.le, slabStrip_apply, ite_eq_left ⟨b.1, by linarith, by rw [dist_zero_right]; linarith⟩, min_eq_left (by simp [(log_prime_pos _).le]), deep,
      mul_assoc, ← exp_add, show s.1 + -σ.1 ≤ δ + R by simp only [Prod.fst_sub, Prod.fst_add] at b near; linarith]; simp)
  simp only [zero_add, F.T_width, inf_top_eq] at van
  have a : exc (F.K (shift s φ)) (F.K (shift (t - x.1.frob) φ)) ≤ η / 2 := by
    grw [excess_le_dist₂, ← sub_add_cancel (t - x.1.frob) s, ← shift_shift, ← F.tr_K p s, ← F.tr_K (p.shift _) s, dist_comm]
    simpa using (near (t - x.1.frob - s) (by simpa using close.trans_lt d₁)).le
  have b : F.width * exc (F.K (shift t (φ - φ ⊓ slabStrip (-R, 0) (2 * R) 2 (δ * exp (δ + R))))) (F.K (shift t φ)) ≤ F.width * (η / 2) := by
    grw [F.width_mul_exc_kernel_le (q.shift t) (p.shift t), ← shift_sup, sup_eq_right.2 (sub_le_self _ (p.inf c).nonneg), mass_shift, mass_shift, mass_sub p (p.inf c),
      sub_sub_cancel, mass_mono (p.inf c) c inf_le_right, mass_slabStrip (by positivity) two_pos, turnVol_two, mul_one, d₂]
  refine (excessUpToDepth_le _ _ _ _ _ (by positivity)).trans ((add_le_add van.le le_rfl).trans ?_)
  grw [a, le_of_mul_le_mul_left b w]; simp

theorem IsFn.exists_congruent (f : Q.IsFn P A) (e : 0 < η) : ∃ δ > 0, ∀ᶠ s in cocompact Posn, ∃ loss : L.Place → ℝ, 0 ≤ loss ∧ Integrable loss ∧
    ∀ᶠ t in cocompact Posn, ∀ᵐ v, ∀ p : RayPrime, 0 < Q.unit (p, v) → ‖t - p.frob - s‖ ≤ δ → ∀ τ ∈ Icc 0 (δ * exp s.1),
      excessUpToDepth (A s) (A t) v (τ * Q.unit (p, v)) ≤ η * (τ * Q.unit (p, v)) + loss v := by
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt e (Nat.card ι + 3)
  obtain ⟨F, φ, U, -, p, m, wide, o, near⟩ := f.near ε e
  have w := F.width_pos
  obtain ⟨c, c0, eq⟩ : ∃ c > 0, mass φ / F.width = c := ⟨_, by positivity, rfl⟩
  have le {t} {X Y : L.Sub ι} (h : F.jets (shift t φ) X Y + F.jets (shift t φ) Y X ≤ ε) : exc X (Y ⊔ (F.K (shift t φ)).pow ι) ≤ ε * c := by
    grw [← h, Factor.jets, Factor.jets, mass_shift, ← exc_nonneg Y, ← eq]; field_simp; simp
  obtain ⟨δ, d, con⟩ := F.exists_congruent_K p (mul_pos e c0)
  refine ⟨δ, d, near.mono fun s hs => ?_⟩
  obtain ⟨loss, n, i, h⟩ := exists_loss U ((F.K (shift s φ)).pow ι) (mul_pos e c0)
  refine ⟨_, fun v => div_nonneg (n v) c0.le, i.div_const c, near.mono fun t ht => h.mono fun v h q u close τ deep => ?_⟩
  have a := mul_nonneg deep.1 u.le
  have k := excTo_sup_pow (o s) (o t) (F.on_K (shift t φ)) v (τ * Q.unit (q, v))
  rw [F.corank_kernel_eq_mass_div_width (p.shift t) (by simpa), mass_shift, eq] at k
  refine le_of_mul_le_mul_left ?_ c0
  set K := (F.K (shift s φ)).pow ι; set K' := (F.K (shift t φ)).pow ι
  have h₁ := (clean_pow (o s) (F.on_K (shift t φ)) v).excTo_sup (A t ⊔ K') (τ * Q.unit (q, v))
  have h₂ : excessUpToDepth K' (A t ⊔ K') v (τ * Q.unit (q, v)) = 0 := excTo_of_le le_sup_right
  have h₃ : excessUpToDepth K (A t ⊔ K') v (τ * Q.unit (q, v)) ≤ _ := (excTo_mono le_rfl le_sup_right).trans_eq (Far.excTo_pow ..)
  rw [mul_add, mul_div_cancel₀ _ c0.ne', ← k]
  linear_combination h₁ + h₂ + h₃ + excTo_triangle (A s) (U ⊔ K) (A t ⊔ K') v (τ * Q.unit (q, v)) + excTo_sup_le U K (A t ⊔ K') v a + h _ a +
    excTo_le_mul_excess (A s) (U ⊔ K) v a + excTo_le_mul_excess U (A t ⊔ K') v a + (Nat.card ι : ℝ) * con s t (q, v) u close τ deep +
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le ht) (le ((add_comm _ _).trans_le hs))) (mul_le_mul_of_nonneg_left small.le c0.le)) a

end RankTwoForms.Square
