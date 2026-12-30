import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.VaryingCentre

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set Matrix
open Roots (log)
open Curve (tilt)
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {n m : ℕ} {X : Type} {M : Axes m} {B V : Set (Pt (m + 1))} {x z : Pt (m + 1)} {ε δ C R : ℝ≥0} {a : Fin 2 × Fin m → Curve}

theorem comp_mem_circleBoundedFamilies {S : Type} {f : X → Curve} (h : f ∈ circleBoundedFamilies ⊤) (φ : S → X) (l) : (fun s => f (φ s)) ∈ circleBoundedFamilies l :=
  fun ρ p => (h ρ p).imp fun _ h => .of_forall fun _ => eventually_top.1 h _

theorem mem_circleBoundedFamilies_of_gauss_le {f : X → Curve} (h : ∀ u ρ, gauss ρ (f u) ≤ C) : f ∈ circleBoundedFamilies ⊤ := fun ρ _ => ⟨C, .of_forall (h · ρ)⟩

theorem leg_bdd (b : Bounded B) {f : X → Curve} (h : f ∈ circleBoundedFamilies ⊤) (k) : ∀ᶠ C in atTop, ∀ u, ∀ z ∈ B, (z.side k).leg (f u) ≤ C :=
  let ⟨C, h⟩ := (hasBoundedRange_side b (z := fun p : X × B => p.2) (.of_forall (·.2.2)) k).bdd (comp_mem_circleBoundedFamilies h Prod.fst ⊤)
  (eventually_ge_atTop C).mono fun _ l u z m => (eventually_top.1 h (u, ⟨z, m⟩)).2.trans l

theorem leg_same (b : Bounded B) {f : X → Curve} (h : f ∈ circleBoundedFamilies ⊤) (k) (e : 0 < ε) :
    ∀ᶠ δ in 𝓝 0, ∀ u, ∀ x ∈ B, ∀ z : Pt (m + 1), ‖z.side k - x.side k‖₊ ≤ δ → max ε ((z.side k).leg (f u)) = max ε ((x.side k).leg (f u)) := by
  have := (hasBoundedRange_side b (z := fun p : X × B × Pt (m + 1) => p.2.1) (.of_forall (·.2.1.2)) k).close (x := (·.2.2.side k)) tendsto_comap (comp_mem_circleBoundedFamilies h Prod.fst _) e
  obtain ⟨δ, p, h⟩ := (NormedAddGroup.nhds_zero_basis_norm_lt.comap _).eventually_iff.1 this
  exact (eventually_lt_nhds (a := (0 : ℝ≥0)) (b := ⟨δ, p.le⟩) p).mono fun _ l u x m z k => @h (u, ⟨x, m⟩, z) (k.trans_lt l)

theorem side_le (h : ‖z.base - x.base‖₊ ≤ δ) (k) : ‖z.side k - x.side k‖₊ ≤ δ := by simp only [Shtuka.side]; split <;> simp [h]

theorem leg_lead (b : Bounded B) {f : X → Curve} (h : f ∈ circleBoundedFamilies ⊤) (k) (e : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ u, ∀ x ∈ B, ∀ z : Pt (m + 1), ‖z.base - x.base‖₊ ≤ δ →
    (z.side k).leg (f u - teich ((x.side k).lead (f u))) ≤ max ε (x.base.blur * (x.side k).leg (f u)) := by
  obtain ⟨C, l⟩ := (leg_bdd b h k).exists
  filter_upwards [leg_same b (sub_mem (comp_mem_circleBoundedFamilies h Prod.fst ⊤) (mem_circleBoundedFamilies_of_gauss_le (f := fun p : X × B => teich ((p.2.1.side k).lead (f p.1))) (C := C)
    fun p _ => by simpa using l _ _ p.2.2)) k e] with δ h u x m z d
  refine (le_max_right ..).trans ((h (u, ⟨x, m⟩) x m z (side_le d k)).trans_le (max_le_max_left _ ((Roots.leg_sub_lead _ (Shtuka.side_ne (b.log_ne m) k)).trans ?_)))
  exact mul_le_mul_left ((negPower_anti (min_le_right ..)).trans (x.blur_side k)) _

theorem sharp_near {y : Roots ℂ_[ℓ]} (o : y ≠ 0) {f g b} (h : y.leg (f - teich b * g) ≤ R * y.leg g) (l : y.blur * ‖b‖₊ ≤ R) :
    ‖y.sharp f - untilt b * y.sharp g‖₊ ≤ R * y.leg g := by
  have k : y.blur * y.leg (teich b * g) ≤ R * y.leg g := by grw [map_mul, Roots.leg_teich, ← mul_assoc, l]
  refine Curve.val_trans NormedField.valuation _ ((Valuation.map_sub_swap ..).trans_le (Roots.sharp_sub_le (by rwa [Valuation.map_sub_swap]) k)) (le_trans ?_ k)
  rw [Roots.sharp.eq_1 y g, ← map_mul]
  refine Curve.sharp_sub le_rfl ?_
  grw [map_mul, ← mul_sub, map_mul, map_mul, Roots.leg_sub_lead _ o, mul_left_comm]; exact mul_le_mul_left (negPower_anti (min_le_right ..)) _

theorem nn_gap (j c) : ‖gap M j c z‖₊ = (z.side j.1).leg (M j.1 j.2.succ ⬝ᵥ z.vector j.1 - c * M j.1 0 ⬝ᵥ z.vector j.1) / ‖z.form j.1 (M j.1 0)‖₊ := by
  rw [gap, nnnorm_div, nn_form, sub_dotProduct, smul_dotProduct, smul_eq_mul]

theorem gap_near {j c d b} (o : log z.base ≠ 0) (p : z.form j.1 (M j.1 0) ≠ 0) (h : ‖gap M j d z‖₊ ≤ R) (k : (z.side j.1).leg (d - c - teich b) ≤ R) (l : z.base.blur * ‖b‖₊ ≤ R) :
    ‖gap M j c z - untilt b‖₊ ≤ R := by
  rw [nn_gap, div_le_iff₀ (nnnorm_pos.2 p), nn_form] at h
  rw [gap, div_sub' p, nnnorm_div, div_le_iff₀ (nnnorm_pos.2 p), mul_comm, nn_form]
  refine sharp_near (Shtuka.side_ne o _) ?_ (by grw [z.blur_side, l])
  convert Valuation.map_add_le _ h ((Valuation.map_mul ..).trans_le (mul_le_mul_left k _)) using 2; simp; ring

theorem Affine.ne (A : Affine M B) (h : z ∈ B) (k) : z.form k (M k 0) ≠ 0 := nnnorm_pos.1 ((A k).pos h)
theorem Affine.subset (A : Affine M B) (l : V ⊆ B) : Affine M V := fun k => (A k).subset l
@[simp] theorem gap_smul (γ : SL(m + 1, ℚ_[ℓ])) (j c) : gap M j c (γ • z) = gap M j c z := by simp [gap]

theorem Affine.around (A : Affine M B) (b : Bounded B) : ∃ V ∈ around B, Bounded V ∧ Affine M V := by
  obtain ⟨V, m, a⟩ := around_bounded b
  choose c p l using A
  exact ⟨_, inter_mem m (eventually_all.2 fun k => (slow_form b k _).gt (l k) (half_lt_self (p k))), a.bounded.subset inter_subset_left,
    fun k => ⟨_, half_pos (p k), fun z m => (m.2 k).le⟩⟩

variable (M) in
def coeffs (k : Fin 2) (a : Fin 2 × Fin m → Curve) (f : Fin (m + 1) → Curve) : Fin (m + 1) → Curve :=
  vecCons (f ᵥ* (M k)⁻¹.1 ⬝ᵥ vecCons 1 fun i => a (k, i)) fun i => (f ᵥ* (M k)⁻¹.1) i.succ

variable (M) in
def rows (k : Fin 2) (a : Fin 2 × Fin m → Curve) : Fin (m + 1) → Fin (m + 1) → Curve := vecCons (M k 0) fun i => M k i.succ - a (k, i) • M k 0

variable (M) in
theorem sum_coeffs (k a f Q) : ∑ i, coeffs M k a f i * rows M k a i ⬝ᵥ Q = f ⬝ᵥ Q := by
  rw [show f ⬝ᵥ Q = f ᵥ* (M k)⁻¹.1 ⬝ᵥ (M k).1 *ᵥ Q by rw [dotProduct_mulVec, vecMul_vecMul, Units.inv_mul, vecMul_one], coeffs, rows]
  generalize f ᵥ* _ = w
  simp only [dotProduct.eq_1 w, Fin.sum_univ_succ, cons_val_zero, cons_val_succ, sub_dotProduct, smul_dotProduct, smul_eq_mul, mulVec, add_mul, Finset.sum_mul,
    mul_sub, Finset.sum_sub_distrib, mul_assoc]
  ring

theorem coeffs_mem_boundedFamilies {a : X → Fin 2 × Fin m → Curve} {f : X → Fin (m + 1) → Curve} (h : ∀ j, (a · j) ∈ circleBoundedFamilies ⊤) (l : ∀ j, (f · j) ∈ circleBoundedFamilies ⊤) (k) : ∀ i, (fun u => coeffs M k (a u) (f u) i) ∈ circleBoundedFamilies ⊤ :=
  have this (i : Fin (m + 1)) : (fun u => (f u ᵥ* (M k)⁻¹.1) i) ∈ circleBoundedFamilies ⊤ := dotProduct_mem_boundedFamilies l fun _ => const_mem_boundedFamilies _
  Fin.cases (dotProduct_mem_boundedFamilies (g := fun u => vecCons 1 fun i => a u (k, i)) this (Fin.cases (one_mem _) fun i => h (k, i))) fun i => this i.succ

variable (M C δ x a) in
def Centred : Prop := ∀ j, (∀ ρ, gauss ρ (a j) ≤ C) ∧ Tidy (a j) ∧ ‖gap M j (a j) x‖₊ ≤ δ

theorem Centred.mono (h : Centred M x ε C a) (l : ε ≤ δ) : Centred M x δ C a := fun j => ⟨(h j).1, (h j).2.1, (h j).2.2.trans l⟩

variable (M x z ε) in
structure Along (j : Option (Fin 2 × Fin m)) (s : Finset (Fin (m + 1) → Curve)) : Prop where
  off : log z.base ≠ 0
  ne (k) : z.form k (M k 0) ≠ 0
  akin (i) : some i ≠ j → Akin ε (gap M i 0 x) (gap M i 0 z)
  same (k) : (j = none → k = 0) → ∀ f ∈ s, (∀ i, some (k, i) = j → (f ᵥ* (M k)⁻¹.1) i.succ = 0) →
    max ε ‖x.form k f / x.form k (M k 0)‖₊ = max ε ‖z.form k f / z.form k (M k 0)‖₊

variable (m C) in
abbrev Centres := {a : Fin 2 × Fin m → Curve // ∀ j ρ, gauss ρ (a j) ≤ C}

theorem centres_mem_boundedFamilies (j) : (fun a : Centres m C => a.1 j) ∈ circleBoundedFamilies ⊤ := mem_circleBoundedFamilies_of_gauss_le (·.2 j)

variable (b : Bounded B) (A : Affine M B)
include b A

theorem exists_centred : ∃ C, ∀ δ > 0, ∃ N, ∀ x ∈ B, ∃ a, Centred M x δ C a ∧ ∀ j, a j ∈ sums N C := by
  have (j : Fin 2 × Fin m) : ∀ᶠ C in atTop, ∀ z ∈ B, ‖z.form j.1 (M j.1 j.2.succ)‖₊ ≤ C * ‖z.form j.1 (M j.1 0)‖₊ := by
    obtain ⟨⟨C, -, h⟩, c, p, l⟩ := And.intro ((vertical_form j.1 (M j.1 j.2.succ) 0).exists_le b) (A j.1)
    filter_upwards [eventually_ge_atTop (C / c)] with D k z m using (max_le_iff.1 (h z m)).2.trans (((div_le_iff₀ p).1 k).trans (mul_le_mul_right (l z m) _))
  obtain ⟨C, h⟩ := (eventually_all.2 this).exists
  choose _ _ r p _ l using hasBoundedRange_side b (z := id) (mem_principal_self B)
  refine ⟨C, fun δ q => (eventually_all.2 fun k => Curve.eventually_geometric (powNeg_lt_one_iff.2 (p k)) C q).exists.imp fun N u x m => ?_⟩
  simp only [nn_form] at h
  choose a s t e using fun j : _ × _ => exists_centre (N := N) (Shtuka.side_ne (b.log_ne m) j.1) (nn_form x .. ▸ (A j.1).pos m) (h j x m)
  refine ⟨a, fun j => ⟨gauss_sums (s j), t j, ?_⟩, s⟩
  grw [nn_gap, div_le_iff₀ ((A j.1).pos m), e, nn_form, ← u j.1]; gcongr; exact (l j.1 m).2.1

theorem eventually_along (C j s) (e : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ x ∈ B, ∀ z ∈ B, ∀ a, Centred M x δ C a → (none ≠ j → ‖z.base - x.base‖₊ ≤ δ) →
    (∀ i, some i ≠ j → ‖gap M i (a i) z‖₊ ≤ δ) → Along M x z ε j s := by
  have H (f : s) := coeffs_mem_boundedFamilies (M := M) (centres_mem_boundedFamilies (C := C)) fun j => const_mem_boundedFamilies (f.1 j)
  obtain ⟨D, l⟩ := (eventually_all.2 fun f => eventually_all.2 fun k => eventually_all.2 fun i => leg_bdd b (H f k i) k).exists
  filter_upwards [eventually_lt_nhds e, ((continuous_const_mul D).tendsto' 0 0 (mul_zero D)).eventually_le_const e,
    eventually_all.2 fun f => eventually_all.2 fun k => leg_same b (H f k 0) k e] with δ u v same x hx z hz a c base near
  refine ⟨b.log_ne hz, A.ne hz, fun i o => ?_, fun k o f m zero => ?_⟩
  · obtain ⟨t, q, p, l⟩ := (c i).2.1
    have {z} (m : z ∈ B) (h : ‖gap M i (a i) z‖₊ ≤ δ) : Akin ε (untilt t) (gap M i 0 z) := by
      refine .of_le e (max_lt ((div_lt_one e).2 u) (max_lt p (Roots.blur_lt_one (Roots.ne_of_log (b.log_ne m))))) ?_
      rw [← nnnorm_neg, neg_sub, nnnorm_untilt]
      refine gap_near (b.log_ne m) (A.ne m _) (h.trans ?_) (((Roots.leg_le_gauss _ (Shtuka.side_ne (b.log_ne m) _)).trans ((sub_zero (a i)).symm ▸ l _)).trans ?_) ?_
      · exact (div_mul_cancel₀ _ e.ne').ge.trans (mul_le_mul' (le_max_left ..) (le_max_left ..))
      all_goals gcongr <;> simp
    exact (this hx (c i).2.2).symm.trans (this hz (near i o))
  have {z} (hz : z ∈ B) (h : ∀ i, some i ≠ j → ‖gap M i (a i) z‖₊ ≤ δ) : max ε ‖z.form k f / z.form k (M k 0)‖₊ = max ε ((z.side k).leg (coeffs M k a f 0)) := by
    have p := (A k).pos hz
    have : (z.side k).leg (f ⬝ᵥ z.vector k - coeffs M k a f 0 * M k 0 ⬝ᵥ z.vector k) ≤ ε * ‖z.form k (M k 0)‖₊ := by
      rw [← sum_coeffs M k a f, Fin.sum_univ_succ, rows, cons_val_zero, add_sub_cancel_left]
      refine Valuation.map_sum_le _ fun i _ => ?_
      by_cases o : some (k, i) = j; · simp only [coeffs, cons_val_succ, zero i o]; simp
      grw [map_mul, l ⟨f, m⟩ k _ ⟨a, fun j => (c j).1⟩ z hz, ← v, mul_assoc, ← h _ o, gap, nnnorm_div, div_mul_cancel₀ _ p.ne', nn_form, cons_val_succ]
    refine eq_of_forall_ge_iff fun r => max_le_iff.trans (.trans (and_congr_right fun l => ?_) max_le_iff.symm)
    grw [l] at this
    rw [nnnorm_div, div_le_iff₀ p, ← mul_le_mul_iff_left₀ p (c := r)]
    simp only [nn_form, ← map_mul] at this ⊢
    exact ⟨Curve.val_le _ _ (by rwa [Valuation.map_sub_swap]), Curve.val_le _ _ this⟩
  rw [this hx fun i _ => (c i).2.2, this hz near]
  refine (same ⟨f, m⟩ k ⟨a, fun j => (c j).1⟩ x hx z ?_).symm
  obtain e | e := eq_or_ne j none
  exacts [by simp [o e, Shtuka.side], side_le (base e.symm) k]

theorem eventually_splits (C) {P} (k : ∀ᶠ V in fine B, P V) :
    ∀ᶠ δ in 𝓝 0, ∀ x ∈ B, ∀ a, Centred M x δ C a → Splits B P {z | ‖z.base - x.base‖₊ ≤ δ ∧ ∀ j, ‖gap M j (a j) z‖₊ ≤ δ} := by
  obtain ⟨V, v, b', A⟩ := A.around b
  refine (eventually_bind.1 (splits (L := 𝓝 0) (𝓕 := fun δ => 𝓟 {S | ∃ x ∈ B, ∃ a, Centred M x δ C a ∧ S = {z | ‖z.base - x.base‖₊ ≤ δ ∧ ∀ j, ‖gap M j (a j) z‖₊ ≤ δ}})
    (fun s g m r p => ?_) b v k)).mono fun δ h x m a c => h ⟨x, m, a, c, rfl⟩
  obtain ⟨δ, q, s, h⟩ := eventually_contact b' A C (tight_near m p)
  filter_upwards [eventually_le_nhds q]
  rintro ε l η - _ ⟨x, m, a, c, rfl⟩
  have f := s.finite_toSet.image fun γ => lg ‖g (γ • x)‖₊
  refine ⟨_, f.isClosed, (f.measure_zero _).trans_le zero_le, fun z k w o => ?_⟩
  obtain ⟨γ, u, h⟩ := h x (subset_of_around v m) z w (k.1.trans l) a fun j => ⟨(c j).1, (c j).2.2.trans l, (k.2 j).trans l⟩
  exact ⟨γ, u, congrArg lg (Rigid.eq_left (lt_trans h o))⟩

end SteinbergForms.Leaf.Potential
