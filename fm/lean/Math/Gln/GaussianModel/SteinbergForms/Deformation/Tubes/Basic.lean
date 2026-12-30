import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Points
import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.RescaledCoordinates

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Submodule Filter Topology MvPowerSeries
open Algebra (adjoin)
open Fintype (card)
open scoped Pointwise NNReal

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {ι κ : Type} [Fintype ι] [Fintype κ] {M δ : ℕ} {w : ι → ℝ} {E : Subalgebra 𝕜.int (MvPowerSeries ι Cl)} {T : ι → MvPowerSeries ι Cl}

theorem ev_at_zero (f : MvPowerSeries ι Cl) : ev f 0 = constantCoeff f := (tsum_eq_single 0 fun d n => by
  obtain ⟨i, n⟩ := Finsupp.ne_iff.1 n
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow n), mul_zero]).trans (by simp)

abbrev Tub (𝕜 : Coef) (ι : Type) := Pair 𝕜 ι (MvPowerSeries ι Cl)

namespace Pair

variable {τ τ' : Tub 𝕜 ι}

abbrev points (τ : Tub 𝕜 ι) : Set (ι → Cl) := pts τ.E

structure IsTube (τ : Tub 𝕜 ι) : Prop extends τ.IsFinite, IsRing τ.E

theorem isTube_join {u : κ → MvPowerSeries ι Cl} (x : ∀ i, X i ∈ Set.range u) (h : IsRing (join (ring 𝕜 (.range u)) T).E)
    (k : ∀ j, ∀ x ∈ (join (ring 𝕜 (.range u)) T).points, ‖ev (u j) x‖₊ ^ M ≤ (ℓ : ℝ≥0)⁻¹) : (join (ring 𝕜 (.range u)) T).IsTube := by
  have m (j) : u j ∈ (join (ring 𝕜 (.range u)) T).E := Algebra.mem_sup_right (subset_ring (Set.mem_range_self j))
  obtain ⟨c, n⟩ := (eventually_all.2 fun j => h.exists_pow_mem (h.bdd (m j)) (k j)).exists
  set S := span 𝕜.int (mon u '' box κ (M * (c + 1)))
  refine ⟨⟨mem_join, S, span_le.2 (Set.image_subset_iff.2 fun _ _ => Subalgebra.prod_mem _ fun j _ => pow_mem (m j) _), fg_span ((Finset.finite_toSet _).image _), ?_⟩, h⟩
  refine join_le fun a _ b => ring_le_box (M := M * (c + 1))
    (N := ((adjoin 𝕜.int (.range T)).toSubmodule * S ⊔ (ℓ : 𝕜.int) • (join (ring 𝕜 (.range u)) T).E.toSubmodule).comap (.mulLeft _ (mon T a))) x
    (fun _ m => mem_sup_left (Submodule.mul_mem_mul ((adjoin_eq_span_mon T).ge (subset_span ⟨a, rfl⟩)) (subset_span ⟨_, m, rfl⟩))) (fun j g b => mem_sup_right ?_) b
  obtain ⟨f, p, e⟩ := n j 1
  exact ⟨mon T a * (f * g), Subalgebra.mul_mem _ (mon_mem (τ := join _ T) mem_join a) (Subalgebra.mul_mem _ p (Algebra.mem_sup_right b)), by simp [← e]⟩

namespace IsTube

variable (h : τ.IsTube)

include h

theorem of_le (k : IsRing E) (l : τ.E ≤ E) (p : τ.points ⊆ pts E) : IsTube ⟨E, τ.T⟩ ∧ ∃ c, ∀ w t, τ.Isog ⟨E, τ.T⟩ w t c :=
  let ⟨_, a, b, c⟩ := h.exists_fg k l p
  ⟨⟨h.extend l b a c, k⟩, (h.exists_smul_mem k l p).imp fun _ h _ _ => isog_of_smul l h _⟩

theorem degree_le (p : 0 < δ) (k : ∀ i, τ.T i ∈ polys ι 𝕜 δ) : τ.degree ≤ δ ^ card ι := by
  have hw (i : ι) : (0 : ℝ) < (1 : ι → ℝ) i := one_pos
  obtain ⟨_, l, ⟨s, rfl⟩, g⟩ := h.fin
  obtain ⟨M, sm⟩ := h.small
  have (f) (m : f ∈ s) : ∃ δ, ∃ g ∈ τ.E, f - (ℓ : 𝕜.int) • g ∈ polys ι 𝕜 δ := by
    obtain ⟨δ, p, a, b⟩ := exists_polys h.integralSeries_le sm (smul_mem_frac (inv_mem (natCast_mem _ ℓ)) (h.bdd (l (subset_span m))))
    exact ⟨δ, _, b, by simpa [smul_sub, int_smul, smul_inv_smul₀ ell_ne] using smul_mem _ (ℓ : 𝕜.int) a⟩
  choose! d G mem poly using this
  refine le_of_tendsto_of_tendsto (h.tendsto_one hw) (tendsto_card_low_div hw (Nat.cast_pos.2 p) (s.sup d + 1 : ℕ)) ((eventually_ge_atTop 0).mono fun t z => ?_)
  obtain ⟨b, c, e⟩ := exists_gens_of_polys (δ := ⌊t⌋₊ * δ + s.sup d) (t := δ * t + (s.sup d + 1 : ℕ))
    (fg_span (R := 𝕜.int) ((low (1 : ι → ℝ) t).finite_toSet.image2 (fun a f => mon τ.T a * (f - (ℓ : 𝕜.int) • G f)) s.finite_toSet))
    (span_le.2 (Set.image2_subset_iff.2 fun a m f n => SetLike.mul_mem_graded
      (polys_mono (Nat.mul_le_mul_right _ (Nat.le_floor (mem_low_one.1 m).le)) (mon_mem_polys k a)) (polys_mono (s.le_sup n) (poly f n))))
    (by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ]; grw [Nat.floor_le z]; linarith)
  have E {f} (m : f ∈ τ.E) : (ℓ : 𝕜.int) • f ∈ span 𝕜.int b ⊔ τ.cut 1 1 t := mem_sup_right (by simpa using smul_mem_cut (w := 1) (D := 1) (t := t) m)
  refine div_le_div_of_nonneg_right ((thin_of_span (b := b) ?_ (g.trans (sup_le ?_ (map_le_iff_le_comap.2 fun _ => E)))).le.trans (by simpa using c)) (by simp)
  · exact span_le.1 (e.trans_le ((span_le (p := τ.E.toSubmodule)).2 (Set.image2_subset_iff.2 fun a _ f m =>
      τ.E.mul_mem (mon_mem h.mem a) (τ.E.sub_mem (l (subset_span m)) (τ.E.smul_mem (mem f m) _)))))
  rw [adjoin_eq_span_mon, span_mul_span, span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, f, m, rfl⟩
  obtain k | k := le_or_gt t (a.weight 1)
  · exact mem_sup_right (mon_mem_cut k (l (subset_span m)))
  · simpa [mul_sub] using add_mem (mem_sup_left (e.ge (subset_span ⟨a, (mem_low hw).2 k, f, m, rfl⟩))) (E (mul_mem (mon_mem h.mem a) (mem f m)))

theorem degree_pos (z : 0 ∈ τ.points) (k : ∀ i, constantCoeff (τ.T i) = 0) : 0 < τ.degree := by
  have hw (i : ι) : (0 : ℝ) < (1 : ι → ℝ) i := one_pos
  obtain ⟨r, p, G⟩ : ∃ r > 0, ∀ f ∈ τ.E, GaussLe r 1 f := by
    obtain ⟨s, fin, e⟩ := h.gens
    have (f) (m : f ∈ τ.E) : ∀ᶠ r in 𝓝 0, GaussLe r 1 f := by
      obtain ⟨-, B, b⟩ := exists_gaussLe (h.bdd m)
      filter_upwards [eventually_le_nhds one_pos, ((continuous_const_mul B).tendsto 0).eventually_le_const (u := 1) (by simp)] with r l k d
      obtain rfl | n := eq_or_ne d 0
      · simpa [ev_at_zero] using z.2 f m
      · exact le_trans (mul_le_mul' (by simpa using b d) (pow_le_of_le_one zero_le l (by simpa [Finsupp.degree_eq_zero_iff]))) k
    obtain ⟨r, p, l, g⟩ := ((eventually_le_nhds one_pos).and ((eventually_all_finite fin).2 fun f m => this f (e.le (subset_ring m)))).exists_gt
    have i (f) (m : f ∈ integralSeries₃ ι 𝕜) := (gaussLe_of_mem_integralSeries m).mono l le_rfl
    let E : Subalgebra 𝕜.int (MvPowerSeries ι Cl) :=
      { carrier := {f | GaussLe r 1 f}, mul_mem' a b := by simpa using GaussLe.mul a b, add_mem' := GaussLe.add, algebraMap_mem' c := i _ (algebraMap_mem _ c) }
    exact ⟨r, p, e.ge.trans (ring_le (E := E) g i)⟩
  have (t : ℝ) : ∃ D : ℕ+, (low (1 : ι → ℝ) t).card / 2 ≤ τ.len 1 D t / (D : ℕ) := by
    obtain ⟨c, n, b⟩ := ((eventually_gt_atTop 0).and ((eventually_all_finset (low (1 : ι → ℝ) t)).2 fun d _ => eventually_mul_le 1 (pow_pos p d.degree))).exists
    let j := (MvPolynomial.coeToMvPowerSeries.algHom (σ := ι) (R := 𝕜.int) Cl).toLinearMap
    have e (f d) : coeff d (j f) = f.coeff d := rfl
    have := (((h.thin hw (c + c) t).comap j).mono (X' := ⊤) (Z' := (cutIdeal 𝕜 1 c t).restrictScalars _) (fun f _ => h.integralSeries_le fun d => (f.coeff d).2)
      fun f m => (mem_cutIdeal hw).2 fun d l => dvd_iff.2 ?_).le
    · refine ⟨⟨c + c, by omega⟩, (le_div_iff₀ (by simpa)).2 ?_⟩
      rw [(cutIdeal_length hw).2] at this; rw [PNat.mk_coe, Nat.cast_add]; linarith
    have := cut_le (τ := τ) (w := 1) (D := c + c) (t := t) (N := (𝕜.cube Unit (ℓ ^ c)).comap (.pi fun _ => (coeff d).restrictScalars _)) (fun f m _ => ⟨?_, ?_⟩) (fun a v f _ _ => ?_) m ()
    · exact this.2
    · exact (exists_gaussLe (h.bdd (τ.E.smul_mem m _))).1 d
    · change ‖(ℓ : Cl) ^ (c + c) * coeff d f‖₊ ≤ ‖(ℓ : Cl) ^ c‖₊
      rw [pow_add, mul_assoc, nnnorm_mul]; refine mul_le_of_le_one_right' (le_trans ?_ (G f m d))
      grw [← b d ((mem_low hw).2 l)]; simp [mul_comm]
    have o : (a.degree : ℕ∞) ≤ (mon τ.T a).order := by
      grw [mon, ← le_order_prod, a.degree_eq_sum, Nat.cast_sum]
      exact Finset.sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero _ (k i)
    have : coeff d (mon τ.T a * f) = 0 := coeff_of_lt_order <| by
      grw [← le_order_mul, ← le_self_add, ← o, Nat.cast_lt, ← Nat.cast_lt (α := ℝ)]
      simpa [weight_eq, Finsupp.degree_eq_sum] using l.trans_le v
    simp [this]
  choose D d using this
  refine one_half_pos.trans_le (ge_of_tendsto (h.tendsto hw D) ((eventually_gt_atTop 0).mono fun t p => ?_))
  rw [le_div_iff₀ (mod_cast card_low_pos hw p)]; linarith [d t]

end IsTube

end Pair

end SteinbergForms.Deform.Tube
