import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThinJets.SplitInjection
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.PointTests
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.LevelIndependence

noncomputable section

namespace SteinbergRankThree.Coordinates.Thin
open Filter Topology GaussianFoundations Maass Maass.Adic RankTwoForms Half Real Matrix Many

variable [Datum] {σ : Scale} {J α β : Type} {𝕜 : Coef} {z : Fin 3 → 𝕜.field} {m : σ → ℕ} {w w' δ r : ℝ} {A A' : J → Addr → ℝ}

section
variable [Fintype α] [DecidableEq α] (f : (α → 𝕜.field) →ₗ[𝕜.field] β → 𝕜.field)

def matOf : Matrix β α Cl := f.toMatrix'.map (algebraMap 𝕜.field Cl)

theorem matOf_mulVec (x : α → 𝕜.field) : (matOf f *ᵥ fun u => (x u : Cl)) = fun u => (f x u : Cl) :=
  funext fun u => (RingHom.map_mulVec (algebraMap 𝕜.field Cl) f.toMatrix' x u).symm.trans (by simp)

theorem entries_matOf [Fintype β] (h : ∀ x, ‖f x‖ ≤ r * ‖x‖) : Entries 𝕜 r (matOf f) := fun u v =>
  ⟨(f.toMatrix' u v).2, (norm_le_pi_norm (f (Pi.single v 1)) u).trans <| (h _).trans (by simp [Pi.norm_single])⟩

end

open Classical in
theorem point_mulVec_coe (a i) (x : Idx m w i → 𝕜.field) (r) : (point (fun j => z j) m w A a i *ᵥ fun u => (x u : Cl)) r =
    (if r ∈ jetsOf (m i) (σ.N i) (A a) then (shifted (site z (matL r.1)) (poly z i x)).coeff r.2 else 0 : 𝕜.field) := by
  have e (k) : ((shifted (site z (matL r.1)) (binom₃ z (m i) k)).coeff r.2 : 𝕜.field) =
      (shifted (site (fun j => (z j : Cl)) (matL r.1)) (binom₃ (fun j => (z j : Cl)) (m i) k)).coeff r.2 := by
    refine (MvPolynomial.coeff_map (𝕜.field.val : 𝕜.field →+* Cl) _ _).symm.trans ?_
    rw [map_shifted, map_binom₃]; congr 3
  rw [point_mulVec]
  split <;> simp [poly, Fintype.linearCombination_apply, MvPolynomial.coeff_sum, e]

theorem norm_point_le_iff {a i} {x : Idx m w i → 𝕜.field} : (∀ p, ‖(point (fun j => z j) m w A a i *ᵥ fun u => (x u : Cl)) p‖ ≤ exp r) ↔
    ∀ p ∈ jetsOf (m i) (σ.N i) (A a), ‖(shifted (site z (matL p.1)) (poly z i x)).coeff p.2‖ ≤ exp r := by
  refine forall_congr' fun p => ?_
  rw [point_mulVec_coe]; split_ifs with j <;> simp [j, exp_nonneg]

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (Y : J → K.Sub Unit)

theorem count_eq_passing : count (adic K 𝕜) z w (.range fun a => ⟨0, A a, Y a⟩) = w ^ 3 * passing 𝕜 Y (point (fun j => z j) (stdLevel σ) w A) := by
  rw [count, countAt_range, passing]; congr 2; ext a x
  refine forall_congr' fun C => eventually_congr (.of_forall fun i => .trans ?_ norm_point_le_iff.symm)
  simp

theorem exists_fixed [Finite J] (hz : LinearIndependent ℚ_[ℓ] fun j => (z j : Cl)) (t : ∀ a, IsThickness (A a)) (p : 0 < w) (l : w < w') (e : 0 < δ) :
    ∃ C, ∀ M ≥ 0, ∀ᶠ m : ℕ in atTop, w' ^ 3 * length Y M (point (fun j => z j) (fun _ : σ => m) w' fun a u => A a u - δ) ≤
      w ^ 3 * length Y M (point (fun j => z j) (stdLevel σ) w A) + (w' ^ 3 - w ^ 3) * M + C := by
  have q := p.trans l
  have std := isLevel_stdLevel σ
  obtain ⟨B, b⟩ := exists_hasBoundedDistortion hz
  obtain ⟨B', b'⟩ := exists_hasBoundedDistortion (z := z) (.of_comp 𝕜.field.val.toLinearMap hz)
  obtain ⟨C, C₀, most⟩ := exists_atMost (σ := σ) B w'
  refine ⟨(w ^ 3 + w' ^ 3) * (C + 1), fun M M₀ => ?_⟩
  obtain ⟨m₀, cut⟩ := exists_isCut (γ := 1) (w := w) (w' := w') B' (by simp) (by simpa) 1 (M + (C + 1))
  filter_upwards [eventually_ge_atTop m₀, eventually_represents 1 (eventually_all.2 fun a => (t a).eventually_le e)] with m big rep
  simp only [Units.val_one, map_one] at rep
  have ins := (std.tendsto.eventually_ge_atTop m).mono fun _ => Inside.one
  obtain ⟨n, rep⟩ := skolem.1 (ins.mono fun i => rep _)
  have P : σ.Poly fun _ => ℓ ^ m := .const _
  have L : (0 : ℝ) < ℓ := mod_cast ell_pos
  have card := rep.mono fun i ⟨_, r, _⟩ => r.card
  simp only [det_one, norm_one, one_mul] at card
  have few : σ.Poly fun i => Fintype.card (Fin (n i + 1)) := ((std.poly.pow 3).pow 3).mono <| card.mono fun i r => by
    rw [Fintype.card_fin]; rify; rw [r, pow_mul' _ 3]; gcongr
    exact div_le_self (by positivity) (one_le_pow₀ (Nat.one_le_cast.2 (Nat.cast_pos.1 L)))
  have s : HasSize (fun i => Fin (n i + 1) × Idx (fun _ => m) w' i) (fun i => unitDeg (stdLevel σ) i ^ 3) (w' ^ 3) := by
    have h := hasSize_idx P q.le
    refine ⟨by simpa only [Fintype.card_prod] using few.mul h.poly, h.tendsto.congr' (card.mono fun i r => ?_)⟩
    simp only [Fintype.card_prod, Fintype.card_fin]
    generalize Fintype.card (Idx _ _ i) = c
    simp only [unitDeg]; push_cast; rw [r]; field_simp
  have o := over_point (𝕜 := 𝕜) (fun a u => A a u - δ) P q b fun j => (z j).2
  have bound : AtMost (copies (fun i => Fin (n i + 1)) (point (fun j => z j) (fun _ : σ => m) w' fun a u => A a u - δ)) (C + 1) :=
    (most (fun a u => A a u - δ) P b).mono fun i h a r u => by
      simp only [copies, kroneckerMap_apply, Matrix.one_apply]
      split
      · grw [one_mul, h]; gcongr; linarith
      · simpa using exp_nonneg _
  rw [← length_copies Y few (.of_forall fun _ => inferInstance) o]
  refine length_le_of_split Y (over_point (𝕜 := 𝕜) A std.poly p b fun j => (z j).2) ⟨s.poly, s.nonempty (by positivity), ⟨_, bound⟩,
    o.mem.mono fun i h a r u => mul_mem (by simp only [Matrix.one_apply]; split; exacts [one_mem _, zero_mem _]) (h ..)⟩
    (hasSize_idx std.poly p.le) s (by positivity) (by positivity) bound (by positivity) M₀ ?_
  filter_upwards [cut 𝕜.field std.poly P (.of_forall fun _ => big) ins (C + 1) (by positivity), rep, ins] with i cut ⟨c, rep, near⟩ ins
  specialize cut z b'
  obtain ⟨L, le, inv⟩ := cut.inverse _ rep.mem rep.cover
  let T : (Idx (stdLevel σ) w i → 𝕜.field) →ₗ[𝕜.field] Fin (n i + 1) × Idx (fun _ => m) w' i → 𝕜.field :=
    .pi fun u => .proj u.2 ∘ₗ cutMap z 1 _ w' i (matL (c u.1))
  refine ⟨matOf T, matOf L, entries_matOf T fun x => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun u =>
    (norm_le_pi_norm _ u.2).trans (cut.norm_le _ (rep.mem u.1) x), entries_matOf L le, ?_, fun a x k h ⟨s, r⟩ => ?_⟩
  · rw [matOf, matOf, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp, show L ∘ₗ T = .id from LinearMap.ext inv, LinearMap.toMatrix'_id]
    exact Matrix.map_one _ rfl rfl
  obtain ⟨x, rfl⟩ : ∃ y : _ → 𝕜.field, x = fun u => (y u : Cl) := ⟨fun u => ⟨x u, (k u).1⟩, rfl⟩
  have each (b : Tests J (Rows σ) (Idx (fun _ => m) w')) (y) :
      (copies (fun i => Fin (n i + 1)) b a i *ᵥ y) (s, r) = (b a i *ᵥ fun u => y (s, u)) r := by
    simp [copies, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  rw [matOf_mulVec, each]
  refine (norm_point_le_iff (x := cutMap z 1 _ w' i (matL (c s)) x)).2 (fun r j => ?_) r
  have error := size_one_le_iff.1 (cut.error _ (rep.mem s) x) _ j.1 r.2
  grw [(pi_norm_le_iff_of_nonneg (exp_nonneg _) (x := x)).2 fun u => (k u).2, ← exp_add] at error
  rw [site_one, map_sub, MvPolynomial.coeff_sub, shifted_shifted, ← map_add, ← map_add, norm_sub_rev] at error
  have main := norm_point_le_iff.1 h (r.1 + c s, r.2) ⟨by simpa using add_mem (ins.mul_mem j.1) (rep.mem s), by
    have o : _ < (A a _ - δ) * _ := j.2
    grw [near s a, max_mul_of_nonneg _ _ (by positivity)] at o
    simpa using (lt_max_iff.1 o).resolve_right (by simp)⟩
  have sum := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max error main)
  rw [sub_add_cancel] at sum
  exact sum.trans (max_le (exp_le_exp.2 (by linarith)) (by gcongr; linarith))

end SteinbergRankThree.Coordinates.Thin
