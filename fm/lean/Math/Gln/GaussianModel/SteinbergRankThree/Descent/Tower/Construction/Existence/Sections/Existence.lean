import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.MultiplierPoles
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Jets
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Mass.ConvolutionBound
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Factor.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.Factor.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.Jets
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.Mass.ConvolutionBound
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.MultiplierPoles

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Finset Nagata

theorem monotoneOn_weights₃ {K : Ground} {O : Origin₃ K} {B : Ball} (h : O.Small B) (R) : MonotoneOn (weights₃ O B R) (.Iic (R + 1)) := by
  rintro (_ | s) - (_ | t) m l
  · rfl
  · exact sq_nonneg _
  · omega
  refine sub_nonneg.1 ((sq_nonneg _).trans ((h.mono (le_ballAtStep_of_le (Nat.le_of_succ_le_succ m))).weight_sub_mem K.centre (B' := rung B R s) rfl ?_).1)
  have := B.pos
  simp only [rung_radius]; gcongr; omega

theorem exists_sections₃ {K F : Ground} (O : Origin₃ K) (e : K.Hom F) {D : F.S.Prim} {ε : ℝ} (x : Surf.Nef (1 / 2, D)) (x' : Surf.Nef (1 / 2, -D)) (p : 0 < ε) :
    ∀ᶠ B : Ball in atTop, ∃ C : ℕ, ∀ (n P : ℕ) [NeZero n], C ^ n ≤ P → ∃ (u : ℕ → ℕ) (lam : _), ∃ c ≥ 2, (∀ i, 0 < u i) ∧ Tendsto u (hyperfilter ℕ) atTop ∧
      Surf.Nef lam ∧ ‖lam - (1, D)‖ ≤ ε ∧ ∀ {A₀ A : Multi} (base : A₀.Hom A) (low : ∀ j, K.Hom (A₀.ground j)) (high : ∀ j, F.Hom (A.ground j)),
        (∀ j, (base.ground j).comp (low j) = (high j).comp e) →
          HasSections₃ ⟨fun j => O.map (low j)⟩ base u B (fun j : Fin n => (high j).cl lam) (Surf.dot lam lam / 2) C P (P ^ c) := by
  filter_upwards [Factors₃.out (O.map e) x x' (ε := min ε (1 / 20)) (by positivity), O.eventually_small] with B ⟨c, c0, C, C0, h⟩ small
  obtain ⟨k₀, h⟩ := eventually_atTop.1 h
  obtain ⟨W, hW⟩ := exists_nat_ge (O.weight B + 1)
  obtain ⟨C', c₁, c₂, c₃⟩ : ∃ C', 40 * C ≤ C' ∧ W ≤ C' ∧ k₀ ≤ C' := ⟨40 * C + W + k₀, by omega⟩
  refine ⟨C', fun n P _ big => ?_⟩
  have n0 := NeZero.pos n
  have le := (Nat.le_self_pow n0.ne' C').trans big
  obtain ⟨u, lam, m, km, pos, top, nef, near, h⟩ := h (P ^ (40 * n)) ((c₃.trans le).trans (Nat.le_self_pow (by omega) _))
  refine ⟨u, lam, 40 * n * c, by nlinarith, pos, top, nef, near.trans (min_le_left ..), fun {A₀ A} base low high comm q Y _ _ s l t few mem first sum thin nefs lo hi => ?_⟩
  let O₀ : Origins₃ A₀ := ⟨fun j => O.map (low j)⟩
  have s₀ : O₀.Small B := fun _ => small.map _
  have s₁ := s₀.map base
  obtain ⟨R, hR⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero 7 (by omega : P ≠ 0))
  let S (j : Fin n) := Set.range fun i => Infinite.natEmbedding Site (Nat.pair j i)
  have d : Pairwise fun i j => Disjoint (S i) (S j) := fun i j ne => by simp [S, Set.disjoint_range_iff, Fin.val_inj, ne]
  have Φ (j : Fin n) : Factor₃ ((O₀.map base).of j) (fun a : Y × Fin q => A.pointAt j a.2) B (fun a => l a.2 + t a.1 a.2) R u ((A.diag _).cl j ((high j).cl lam))
      (P ^ (40 * n * c) : ℕ) C (P ^ (40 * n)) m (S j) := by
    rw [show (O₀.map base).of j = (O.map e).map (high j) from congr(O.map $(comm j)), pow_mul _ (40 * n), Nat.cast_pow]
    exact (h (high j) ((A.diag (nestedTupleUltrafilter n q)).ground j) (fun a : Y × Fin q => A.pointAt j a.2) (fun a => l a.2 + t a.1 a.2) R (S j)
      (fun _ => A.toHom_pointAt ..) (fun a => ⟨Nat.add_pos_left (mem _).2 _,
      ((Nat.mul_le_mul_right _ (by omega)).trans (thin a.1 a.2)).trans_eq (pow_mul ..)⟩) (hR.ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      (Set.infinite_range_of_injective fun _ _ => by simp)).some
  replace near := norm_prod_le_iff.1 (near.trans (min_le_right ..))
  have deg (i) : |lam.1 i - 1| ≤ 1 / 20 := (norm_le_pi_norm _ i).trans near.1
  have sizes : Factor₃.Sizes (A := A.upow (nestedTupleUltrafilter n q)) (fun j : Fin n => (O₀.map base).of j) B (fun a : Y × Fin q => l a.2 + t a.1 a.2) R C (P ^ (40 * n)) m q
      (fun j => (A.diag _).cl j ((high j).cl lam)) (P ^ (40 * n * c) : ℕ) (Surf.dot lam lam / 2) C' P :=
    { big := by norm_cast; omega
      n_le := mod_cast (Nat.lt_pow_self (by omega)).le.trans big
      q_le := mod_cast few
      C_pos := C0
      C_le := by norm_cast; omega
      le_W := by norm_cast; omega
      W_le := mod_cast big
      R_eq := mod_cast hR.symm
      le_k := by simp
      le_m := km
      M_pos := Nat.cast_pos.2 (pow_pos (by omega) _)
      thin a := Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ (by omega)).trans (thin a.1 a.2))
      nef j := ((A.diag _).change j).nef ((high j).change.nef nef)
      degree j i := by simp; linarith [le_of_abs_le (deg i)]
      vol j := by simp
      v_mem := by
        have ⟨a, b⟩ := abs_le.1 (deg 0)
        have ⟨a', b'⟩ := abs_le.1 (deg 1)
        have : ‖D‖ ≤ 1 / 2 := le_of_sq_le_sq (by simpa [sq] using x.norm_snd_sq_le) (by norm_num)
        replace : ‖lam.2‖ ≤ 11 / 20 := by linarith [(norm_sub_norm_le lam.2 D).trans near.2]
        rw [Surf.dot_self]; constructor <;> nlinarith [norm_nonneg lam.2]
      mono j := (monotoneOn_weights₃ (s₁ j) R).mono Set.Iio_subset_Iic_self
      weight j t l := by
        grw [monotoneOn_weights₃ (s₁ j) R l Set.self_mem_Iic l, ← c₂, ← hW]
        simp [weights₃, show rung B R R = B from Ball.ext rfl (by simp [Nat.cast_add_one_ne_zero]), (s₀ j).proper.weight_map, O₀, small.proper.weight_map] }
  have zero (a) := (mem a).1
  have thick (y a) : 0 < l a + t y a := Nat.add_pos_left (mem a).2 _
  have div (y) := s₁.divisor_crowd pos top zero (l + t y)
  simp only [Pi.add_apply, Nat.cast_add] at div
  refine nonempty_sections₃ s₀ pos top base (l := l) zero first sum (fun y => Factor₃.isPart_after Φ d (y, ·) s) (fun _ _ => SubsystemClass.whole_subsystemClassMk ..)
    (fun y => Factor₃.localShare_descended Φ d sizes pos top (y, ·) s (s₁ ·) (thick y) (fun a => s₁.isIdeal_at pos top ⟨0, zero a⟩ a _) (fun a => s₁.contains pos top ⟨0, zero a⟩ a _ R)
      (fun a b ne => s₁.coprime_at pos top (zero a) (zero b) ne (thick y a) (thick y b)) (nefs y) (congrArg _ (div y)) (lo y) ((hi y).trans ?_)) (fun y => ?_)
    ((Factor₃.eventually_absorbs Φ d sizes rfl).mono fun _ ⟨X, μ, b, x⟩ => ⟨X, μ, ⟨b.1, b.2.trans (pow_le_pow_right₀ (by norm_cast; omega) (by gcongr))⟩, x⟩)
  · simp only [Nat.cast_add]
    have := sizes.v_mem.1.trans' (by norm_num : (0 : ℝ) ≤ _)
    gcongr with a
    exact (s₁.low_le_mass ⟨0, zero a⟩ pos top R).trans_eq (s₀.mass_map ⟨0, zero a⟩ pos top base)
  · grw [Factor₃.cls_jets_le Φ d sizes pos top, div]
    apply le_of_eq; module

end RankTwoForms.Hybrid
