import Gln.GaussianModel.TensorProducts.Volume.OneFactor
import Gln.GaussianModel.TensorProducts.Volume.Halves
import Gln.GaussianModel.TensorProducts.Base.BandValues
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.ThetaProfileEquations

noncomputable section
namespace GaussianTensorProducts.Volume
open Grand Grand.Limit Filter Topology Finset
open scoped ContDiff

def Mono {P : Type} [Divisors P] (S : Set (P → ℝ)) (k : ℕ) (y : Cls P) : Prop := ∃ u : Fin k → P → ℝ, (∀ a, u a ∈ S) ∧ ∏ a, cl (u a) = y

namespace Mono
variable {P A : Type} [Divisors P] {S : Set (P → ℝ)} {j k : ℕ} {x y : Cls P} {u : P → ℝ}

theorem of (h : u ∈ S) : Mono S 1 (cl u) := ⟨fun _ => u, fun _ => h, by simp⟩
theorem one : Mono S 0 1 := ⟨Fin.elim0, (·.elim0), by simp⟩
theorem cast (h : Mono S j x) (e : j = k) : Mono S k x := e ▸ h

theorem mul : Mono S j x → Mono S k y → Mono S (j + k) (x * y)
  | ⟨u, a, b⟩, ⟨v, c, d⟩ => ⟨Fin.append u v, Fin.addCases (by simpa) (by simpa), by simp [Fin.prod_univ_add, b, d]⟩

theorem prod {s : Finset A} {k : A → ℕ} {y : A → Cls P} (h : ∀ a ∈ s, Mono S (k a) (y a)) : Mono S (∑ a ∈ s, k a) (∏ a ∈ s, y a) := by
  induction s using cons_induction with
  | empty => exact one
  | cons a s _ ih => rw [forall_mem_cons] at h; rw [sum_cons, prod_cons]; exact h.1.mul (ih h.2)

theorem pow (h : Mono S j x) (k : ℕ) : Mono S (k * j) (x ^ k) := by simpa using prod (s := range k) fun _ _ => h

end Mono

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] (π : Projection (deg (P := P))) {p : P} {q M : ℕ}

def own (j : I) : Set (P → ℝ) := letI := @ratField _ (Factors.neZero P j); lift (chain j) '' {u : π.Q j → ℝ | IsDivisor u}

def based : Set (P → ℝ) := lift det '' {u : π.B → ℝ | IsDivisor u}

theorem isDivisor_of_mem_own {j u} : u ∈ own π j → IsDivisor u
  | ⟨_, d, e⟩ => letI := @ratField _ (Factors.neZero P j); e ▸ (π.factor j).divisor d

theorem divisor_of_based {u} : u ∈ based π → IsDivisor u | ⟨_, d, e⟩ => e ▸ π.base.divisor d

theorem val_ne_zero (j) (pos : 0 < zp q p) : (chain j p).val ≠ 0 := fun e => by
  rw [← chain_fibreAt j] at pos
  simp [Chain.zp, Chain.z, Chain.anomaly, G_eq_zero e] at pos

theorem not_dvd_of_over (j) (ne : M ≠ 0) : p ∈ placesOver {q | M < q} → ¬(chain j p).leg ∣ M
  | ⟨q, l, pr, pos⟩ => (leg_eq_of_zp_pos (c := chain j p) pr (by rwa [chain_fibreAt])).symm ▸ Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ne) l

theorem exists_halved_and_mem_own (j) {ε : ℝ} (pos : 0 < ε) : ∃ w > 0, ∃ A : P → Test (Fin (n j)) ℝ → ℝ, (∀ p q, 0 < zp q p → ∃ x, Halved (chain j p) w ε x (A p)) ∧
    ∀ φ, ∃ M, ∃ u ∈ own π j, ∀ p ∈ placesOver {q | M < q}, u p = A p φ := by
  let _ := @ratField _ (Factors.neZero P j)
  obtain ⟨w, z, A, a, b⟩ := exists_halves (c := fun q : π.Q j => Limit.chain q) ⟨fun φ => mem_units.2 ⟨φ, rfl⟩, order (π.Q j), 1, fun φ p => by simpa using abs_G_le φ p⟩ pos
  refine ⟨w, z, fun p => A (chain j p), fun p q pos => ?_, fun φ => ?_⟩
  · obtain ⟨r, e⟩ := ((π.factor j).mem p).1 (val_ne_zero j pos)
    simpa only [e] using a r (by rw [e, chain_z]; exact sharp_of_pos pos)
  obtain ⟨M, ne, v, d, k⟩ := b φ
  refine ⟨M, _, ⟨v, d, rfl⟩, fun p m => ?_⟩
  obtain ⟨r, e⟩ := ((π.factor j).mem p).1 (val_ne_zero j m.choose_spec.2.2)
  rw [lift_eq e, k r (by rw [e, chain_z, z_of_over m]) (Chain.fibreWeight_eq_zero _ (e ▸ not_dvd_of_over j ne m)), e]

theorem exists_mem_based_eq_band {ψ : ℝ → ℝ} (d : ContDiff ℝ ∞ ψ) (s : HasCompactSupport ψ) (pos : ∀ σ, 0 ≤ ψ σ) : ∃ Γ ∈ based π, ∀ p q, 0 < zp q p → Γ p = tauFunctional ψ p := by
  let _ := ratField 1
  have h : IsChains fun q : π.B => Limit.chain q := ⟨fun φ => mem_units.2 ⟨φ, rfl⟩, order π.B, 1, fun φ p => by simpa using abs_G_le φ p⟩
  obtain ⟨H, _, c, -, e⟩ := h.toForm.flatOn_finite_band d s
  obtain ⟨N, u, le, fin⟩ := h.toForm.exists_cover d.continuous s
  refine ⟨_, ⟨_, (c.isDivisor.min (.of_unit u)).max .zero, rfl⟩, fun p q l => ?_⟩
  obtain ⟨r, k⟩ := (π.base.mem p).1 fun e => by simp [zp, Chain.zp, Chain.z, Chain.anomaly, G_eq_zero e] at l
  have same : FormsAsCovers.Graph.band (Limit.chain r) ψ = tauFunctional ψ p := by rw [FormsAsCovers.Graph.band, OverRat.graph_eq, k]; rfl
  rw [lift_eq k]
  by_cases f : FormsAsCovers.Graph.IsFinite (Limit.chain r)
  · rw [← show FormsAsCovers.Graph.band (Limit.chain r) ψ = H r from (e r f).1, min_eq_left (le r f), same, max_eq_left (band_nonneg pos p)]
  rw [max_eq_right (min_le_of_right_le (not_lt.1 (mt (fin r (.inl (k ▸ sharp_of_pos l))) f)))]
  exact (not_not.1 (mt z_eq_zero_of_band_ne_zero (k ▸ f : ¬FormsAsCovers.Graph.IsFinite (det p)))).symm

theorem exists_rest [Nonempty I] : ∃ T : I → Cls P, (∀ j, ∃ k, Mono {H | IsConvex H} k (T j)) ∧
    (∀ j, ∀ V ∈ 𝓝 (1 : Matrix (Fin (n j)) (Fin (n j)) ℝ), ∃ (M : ℕ) (K : ℝ) (D X Y : P → ℝ), IsDivisor D ∧ IsDivisor X ∧ IsDivisor Y ∧
      deg (cl z * (cl D * (-cl X * cl Y) ^ (n j - 1)) * T j) ≠ 0 ∧ ∀ p ∈ placesOver {q | M < q}, D p ≠ 0 → Y p < X p ∧ |D p| ≤ (X p - Y p) * K ∧
        ∃ g ∈ V, (points (chain j p) (Y p) : Set (Euc (Fin (n j)))) = FormsAsCovers.Graph.spanOf g ∧ timesAt (chain j p) (-Real.log |g.det|) = .Ico (Y p) (X p)) ∧
    ∀ Γ ∈ based π, ∀ y : I → Cls P, (∀ j, Mono (own π j) (2 * (n j - 1)) (y j)) → deg (cl z * (cl Γ * ∏ j, y j)) = 0 → ∃ j, deg (cl z * (cl Γ * y j) * T j) = 0 := by
  classical
  let _ (j) := @ratField _ (Factors.neZero P j)
  choose H c ne using π.fibre
  refine ⟨fun j => ∏ i ∈ univ.erase j, cl (lift (chain i) (H i)) ^ (2 * (n i - 1)), fun j => ⟨_, .prod fun i _ => (Mono.of ((π.factor i).convex (c i))).pow _⟩, fun j V hV => ?_, ?_⟩
  · obtain ⟨M, o, K, D, x, y, dD, dx, dy, pos, big, k⟩ := exists_single (π.Q j) hV
    have f := π.factor j
    refine ⟨M, K, _, _, _, f.divisor dD, f.divisor dy, f.divisor dx, ?_, fun p m => ?_⟩
    · obtain ⟨u, d, e⟩ := (((Mono.of (S := {u : π.Q j → ℝ | IsDivisor u}) (isConvex_z (P := π.Q j)).isDivisor).mul (.of dD)).mul
        (((Mono.of dx).mul (.of dy)).pow (n j - 1))).cast (k := 2 * n j) (by have := two_le P j; omega)
      have a := congrArg (f.pull (chains P j)) e
      have b := congrArg factorDegree e
      simp only [map_prod, map_mul, map_pow, f.pull_cl, f.lift_z, chain_z] at a
      rw [factorDegree_apply, map_prod, prod_congr rfl fun a _ => toClass_cl (d a)] at b
      have := π.single (v := fun i _ => H i) d fun i _ => (c i).isDivisor
      simp only [Fin.prod_const, a] at this
      refine fun zero => mul_ne_zero (mul_ne_zero π.height_ne (b.trans_ne big)) (prod_ne_zero_iff.2 fun i _ => ne i) (this.symm.trans ?_)
      rw [neg_mul, mul_comm (cl (lift _ y))] at zero
      obtain h | h := (n j - 1).even_or_odd <;> simpa only [h.neg_pow, mul_neg, neg_mul, map_neg, neg_eq_zero, mul_assoc] using zero
    obtain ⟨r, e⟩ := (f.mem p).1 (val_ne_zero j m.choose_spec.2.2)
    simpa only [lift_eq e, abs_of_nonneg (show 0 ≤ D r from pos r), e] using k r (by rw [e, chain_z, z_of_over m]) (e ▸ not_dvd_of_over j o m)
  rintro _ ⟨A, d, rfl⟩ y h zero
  choose u m e using h
  choose v dv ev using m
  simp only [← ev] at e
  have key := π.eq d dv
  simp only [e, mul_assoc (cl z), zero, zero_eq_mul, prod_eq_zero_iff, mem_univ, true_and] at key
  obtain ⟨j, key⟩ := exists_or.2 (key.imp_left (exists_const I).2)
  have := π.eq (v := fun i a => if i = j then v i a else H i) d fun i a => by split; exacts [dv i a, (c i).isDivisor]
  refine ⟨j, Eq.trans (congrArg deg ?_) (this.trans (mul_eq_zero.2 (key.imp_right fun h => prod_eq_zero (mem_univ j) (by simpa using h))))⟩
  rw [← mul_prod_erase _ _ (mem_univ j)]
  simp only [ite_true, e, mul_assoc]
  congr 3
  exact prod_congr rfl fun i m => by simp [ne_of_mem_erase m]

end GaussianTensorProducts.Volume
