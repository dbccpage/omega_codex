import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.SectionGrowth
import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.ThreeCircles
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellPoints

noncomputable section

namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal

namespace Diag

variable [Datum] {σ : Scale} {V : Type} [Fintype V] [DecidableEq V] {U : Set Gd} {R : ℕ}

section
variable (j : Fin 2) (p : Hs m × Hs m) (y : Hs m)

def pair : Hs₂ := fun k => if k = j then p.1 else p.2

@[simp] theorem pair_fst : pair j p j = p.1 := by simp [pair]
@[simp] theorem pair_snd : pair j p (j + 1) = p.2 := by simp [pair]
@[simp] theorem update_fst : update (pair j p) j y = pair j (y, p.2) := funext fun k => by fin_cases j <;> fin_cases k <;> rfl
@[simp] theorem update_snd : update (pair j p) (j + 1) y = pair j (p.1, y) := funext fun k => by fin_cases j <;> fin_cases k <;> rfl

theorem pair_surjective : Surjective (pair j) := fun z => ⟨(z j, z (j + 1)), funext fun k => by fin_cases j <;> fin_cases k <;> rfl⟩

theorem isFn_pair (𝕜) : IsFn 𝕜 (pair j) := isFn_pi fun k => by
  unfold pair; split_ifs; exacts [isFn_fst, isFn_snd]

variable {j p} in
theorem pair_mem : pair j p ∈ region _ R ↔ p ∈ region _ R := by fin_cases j <;> simp [pair, and_comm]

end

theorem growth_smul_le (W t) (i : σ) (z : V → Hs₂) (a) (γ : LocalGL₂) (p q : Hs₂) (j) : growth W t i (update z a (γ • q)) ≤ growth W t i (update z a (γ • p)) *
    ((spread (p j) (q j) ^ W) ^ expo (t j) i * (spread (p (j + 1)) (q (j + 1)) ^ W) ^ expo (t (j + 1)) i) := by
  refine (growth_update_le (p := γ • p) (C := fun j => spread (p j) (q j)) (by simp) fun j => ?_).trans_eq (congrArg _ ?_)
  · grw [← height_le_heightBound j _ a]; simpa using height_le_spread (γ j • p j) (γ j • q j)
  · fin_cases j <;> simp [mul_comm]

variable (σ V) in
theorem exists_step (R W : ℕ) : ∃ S : Finset (Hs m × Hs m), ∃ η > 0, ∀ 𝕜 t (i : σ) j a (γ : LocalGL₂) (z : V → Hs₂) f, ∀ B > 0, 0 < expo (t j) i →
    expo (t j) i ≤ expo (t (j + 1)) i → IsFn 𝕜 f → (∀ y ∈ region Hs₂ (R + 1), ‖f (update z a y)‖₊ ≤ B * growth W t i (update z a (γ • y))) →
      (∀ x ∈ S, ∀ y ∈ region Hs₂ R, ‖atPoint a (pair j x) t j i f (update z a y)‖₊ ≤ B * η ^ expo (t (j + 1)) i) →
        ∀ p ∈ region Hs₂ R, ‖f (update z a p)‖₊ ≤ B * growth W t i (update z a (γ • p)) * (ℓ : ℝ≥0)⁻¹ ^ expo (t j) i := by
  obtain ⟨C, one, far⟩ : ∃ C ≥ 1, ∀ y ∈ region (Hs m) R, ∀ z ∈ region _ (R + 1), spread y z ^ W ≤ C :=
    ⟨1 ⊔ ((ℓ ^ R * ℓ ^ (R + 1)) ^ 2) ^ W, le_sup_left, fun y a z b => le_sup_of_le_right (by
      grw [spread_le_height, mem_region_iff_height.1 a, mem_region_iff_height.1 b])⟩
  obtain ⟨S, η, pos, h⟩ := exists_gain₂ ((exists_vertex (m := m)).mono (region_mono R.zero_le)) one (inv_pos.2 (ell_pos : (0 : ℝ≥0) < ℓ))
  refine ⟨S, η, pos, fun 𝕜 t i j a γ z f B b n l o u jets => (pair_surjective j).forall.2 fun p r => ?_⟩
  obtain ⟨𝕜', le, has⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has z)).exists
  have k (q) (w : q ∈ region _ (R + 1)) := (u _ (pair_mem.2 w)).trans (mul_le_mul' le_rfl (growth_smul_le W t i z a γ (pair j p) (pair j q) j))
  simp only [pair_fst, pair_snd, ← mul_assoc B] at k
  have one := one_le_growth W t i (update z a (γ • pair j p))
  obtain ⟨p₁, p₂⟩ := mem_region_prod.1 (pair_mem.1 r)
  refine h 𝕜' _ n _ l _ (mul_pos b (one_pos.trans_le one)) (fun q => f (update z a (pair j q)))
    ⟨(o.mono le).comp (isFn_update (isFn_point has) (isFn_pair j _)), fun q w => ?_⟩ (fun x s y w => ?_) p (pair_mem.1 r) fun y w => ?_
  · grw [k q w, far _ p₁ _ (mem_region_prod.1 w).1, far _ p₂ _ (mem_region_prod.1 w).2]
  · grw [← one]; simpa [both, Slot.poly, Slot.pi] using jets x s (pair j y) (pair_mem.2 w)
  · grw [k (y, p.2) (mem_region_prod.2 ⟨w, region_mono R.le_succ p₂⟩), far _ p₁ _ w]; simp

theorem exists_region_units (o : IsOpen U) (n : U.Nonempty) :
    ∃ R, ∀ (k : Gd) (z : Hs₂), ∃ δ, k * toTranslationGroup δ ∈ U ∧ ∃ y ∈ region Hs₂ R, unitMat δ • y = z := by
  have e (u : Gd) : ∃ δ g, (toTranslationGroup δ * LeafGroup.toTranslationGroup g)⁻¹ = u := by simpa only [inv_eq_iff_eq_inv] using exists_mul_groupInclusion_eq u⁻¹
  obtain ⟨u, n⟩ := n
  obtain ⟨δ, g, rfl⟩ := e u
  obtain ⟨R, h⟩ := IsLamination.cocompact (P := Hs₂) (Γ := Γ) (o.preimage (f := fun g => (toTranslationGroup δ * LeafGroup.toTranslationGroup g)⁻¹) (by fun_prop)) ⟨g, n⟩
  obtain ⟨R', r⟩ := (isFn_pair_smul (isFn_id (𝕜 := ⊥)) (unitMat δ)).exists_mapsTo R
  refine ⟨R', fun k z => ?_⟩
  obtain ⟨ε, g, rfl⟩ := e k
  obtain ⟨γ, a, b⟩ := h g (unitMat ε⁻¹ • z)
  exact ⟨ε * γ.1⁻¹ * δ⁻¹, by simpa [smul_G, mul_assoc] using a, _, r b, by simp [smul_eq_unitMat, mul_smul]⟩

theorem exists_finset_units (o : IsOpen U) (n : U.Nonempty) (b : IsCompact (closure U)) : ∃ R, ∀ k C, IsCompact C → ∀ R', ∃ E : Finset D'ˣ,
    ∀ g ∈ C, ∀ z ∈ region Hs₂ R', ∃ δ ∈ E, k * shift 1 g δ ∈ U ∧ ∃ y ∈ region Hs₂ R, unitMat δ • y = z := by
  refine (exists_region_units o n).imp fun R h k C c R' =>
    ⟨(finite_units ((c.prod b).image (f := fun p => LeafGroup.toTranslationGroup p.1 * k⁻¹ * p.2) (by fun_prop)) (R ⊔ R')).toFinset, fun g a z r => ?_⟩
  obtain ⟨δ, u, y, p, rfl⟩ := h (k * (LeafGroup.toTranslationGroup g)⁻¹) z
  exact ⟨δ, (Set.Finite.mem_toFinset _).2 ⟨⟨(g, _), ⟨a, subset_closure u⟩, by simp [mul_assoc]⟩, y, region_mono le_sup_left p, region_mono le_sup_right r⟩,
    by simpa [shift, mul_assoc] using u, y, p, rfl⟩

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem isFn_move (a : V) (γ : LocalGL₂) : IsFn ⊥ fun z : V → Hs₂ => update z a (γ • z a) :=
  isFn_update isFn_id (isFn_pair_smul (isFn_apply (A := fun _ => Hs₂) a) γ)

theorem move_mem {L : Cuts K (V → Hs₂) (V → LeafGroup)} {s x a δ t} (h : s ∈ L.boxIdeal (Edge.dist ⟨.inr x, a⟩ δ) t) :
    L.app (fun _ f z => f (update z a (unitMat δ • z a))) s ∈ L.boxIdeal (fun j z => gap (x.2 j) (z a j)) t := by
  have o := isFn_move a (unitMat δ)
  refine (iSup_le fun j s l => vanishTo_le_boxIdeal _ _ j ?_ : _ ≤ (L.boxIdeal (fun j z => gap (x.2 j) (z a j)) t).comap (L.app _)) h
  obtain ⟨τ, w, l⟩ := l
  refine ⟨_, w.comp continuous_id measurable_id o, l.app (w.mul (isWeight_of_le_one fun _ _ => pow_le_one' (gap_le_one ..) _)) o.isOper
    (.of_forall fun 𝕜 R ε p => (o.exists_mapsTo R).imp fun _ r => .of_forall fun i g _ f b z k => le_mul_of_one_le_of_le (one_le_size.2 p.le) ?_)⟩
  simpa [Edge.dist, Edge.base] using b.2 _ (r k)

variable (V K) in
theorem exists_net (o : IsOpen U) (n : U.Nonempty) (b : IsCompact (closure U)) (W : ℕ) : ∃ S : Finset Hs₂, ∀ t : Width, t.Pos →
    ∀ (L : Cuts K (V → Hs₂) (V → LeafGroup)) s a k, Grows W t L s →
      (∀ δ, ∀ x ∈ S, L.only {g | k * shift 1 (g a) δ ∈ U} s ∈ L.boxIdeal (Edge.dist ⟨.inr (1, x), a⟩ δ) t) → s = 0 := by
  classical
  obtain ⟨R₀, cover⟩ := exists_finset_units o n b
  obtain ⟨S, η, pos, step⟩ := exists_step σ V R₀ W
  refine ⟨.image₂ pair .univ S, fun t p L s a k ⟨c, bound⟩ jets => ?_⟩
  obtain ⟨j, least⟩ := Finite.exists_min t
  suffices h : ∀ c, (L.Le s fun i _ z => size c i * growth W t i z) → L.Le s fun i _ z => size (c + -(t j / 2)) i * growth W t i z by
    have h (n : ℕ) : L.Le s fun i _ z => size (c - n • (t j / 2)) i * growth W t i z := by
      induction n with
      | zero => simpa
      | succ n ih => simpa only [succ_nsmul, ← sub_eq_add_neg, sub_sub] using h _ ih
    refine eq_zero_of_le (isWeight_growth 0 W t) fun d => ?_
    obtain ⟨n, l⟩ := Archimedean.arch (c - d) (half_pos (p j))
    exact (h n).trans fun i g z => mul_le_mul' (size_mono (by linarith)) (by simp)
  refine fun c bound => (Models.var ()).le (s := fun _ => s) (fun _ => isWeight_growth c W t) (fun _ => bound) ?_
  have meas (δ) : MeasurableSet {g : V → LeafGroup | k * shift 1 (g a) δ ∈ U} := (o.preimage (f := fun g : V → LeafGroup => k * shift 1 (g a) δ) (by fun_prop)).measurableSet
  have oper (x) := (isBox_point a (pair j x)).isOper (σ := σ) t j
  filter_upwards [S.eventually_all.2 fun x _ => (oper x).eventually] with 𝕜 lin
  have null (δ x) (h : x ∈ S) := ((((Models.var (L := L) ()).only (meas δ)).app (isFn_move a (unitMat δ)).isOper).app (oper x)).null_over (𝕜 := 𝕜)
    (s := fun _ => s) (ρ := fun _ i _ z => size c i * growth W t i z)
    ((isBox_point a _).app_eq_zero (move_mem (jets δ _ (Finset.mem_image₂_of_mem (Finset.mem_univ j) h))) j)
    ((lin x h).1.mono fun i l g f o => l.isFn (by split_ifs; exacts [(o _).comp ((isFn_move a (unitMat δ)).mono bot_le), isFn_zero]))
  filter_upwards [shadow_obeys .., eventually_countable_forall.2 fun δ => S.eventually_all.2 (null δ)] with x ⟨x₁, x₂, x₃⟩ null R ε e
  obtain ⟨E, cover⟩ := cover k _ (L.bounded.image (continuous_apply a)) R
  choose R' maps using fun δ => (isFn_pair_smul (isFn_id (𝕜 := ⊥)) (unitMat δ)).exists_mapsTo (R₀ + 1)
  obtain ⟨d, small⟩ := (IsCount.expo (σ := σ) (t (j + 1))).size_le_pow pos
  filter_upwards [E.eventually_all.2 fun δ _ => (x₃ () (R ⊔ R' δ)).and (S.eventually_all.2 fun y h => null δ y h (R ⊔ R₀) (c + d)), small, scaledExponent_pos (p j),
    scaledExponent_mono (least (j + 1)), inv_pow_exponent_le_size (neg_lt_neg (half_lt_self (p j)))] with i h small e₁ e₂ gain z r
  obtain ⟨δ, mem, u, y, near, eq⟩ := cover _ ⟨_, subset_closure (x₁ i), rfl⟩ _ (mem_region_pi.1 r a)
  have := step 𝕜 t i j a (unitMat δ) z (fun z => x.f i () (update z a (unitMat δ • z a))) _ (size_pos c i) e₁ e₂
    ((x₂ i ()).comp ((isFn_move a (unitMat δ)).mono bot_le)) (fun y w => ?_) (fun q s y w => ?_) y near
  · simp only [update_self, update_idem, eq, update_eq_self] at this
    exact le_mul_of_one_le_of_le (one_le_size.2 e.le) (by grw [this, gain, size_add, mul_right_comm])
  · simpa only [update_self, update_idem] using
      (h δ mem).1.2 _ (update_mem_region (a := a) (region_mono le_sup_left r) (region_mono le_sup_right (maps δ w)))
  · have := (h δ mem).2 q s _ (update_mem_region (a := a) (region_mono le_sup_left r) (region_mono le_sup_right w))
    rw [ite_eq_left (by exact u), size_add] at this
    exact this.trans (mul_le_mul' le_rfl small)

end Diag
end SteinbergForms.Lam
