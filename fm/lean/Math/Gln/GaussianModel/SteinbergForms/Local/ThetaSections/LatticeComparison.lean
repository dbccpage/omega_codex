import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.TaylorCoefficientJets
import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.Defs

noncomputable section
namespace SteinbergForms.Local.LocalThetaSections
open Filter Maass SteinbergRankThree.Half Set
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)
open scoped Matrix

variable [SteinbergRankThree.Datum] {ι δ δ' J : Type} [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] {m : ℕ} {B B' : GL ι ℚ_[ℓ]} {ε : ℝ}

section
variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {b : κ → Pt ι → ℂ_[ℓ]} {g : δ × κ → Pt ι → ℂ_[ℓ]} {b' : κ' → Pt ι → ℂ_[ℓ]} {g' : δ' × κ' → Pt ι → ℂ_[ℓ]}

theorem characterClosureSubring.comb {𝔞} (h : ∀ u, b u ∈ characterClosureSubring 𝔞) {v} (l : ‖v‖ ≤ 1) : comb b v ∈ characterClosureSubring 𝔞 :=
  characterClosureSubring.sum fun u => characterClosureSubring.mul (characterClosureSubring.const ((PadicComplex.norm_extends ℓ _).trans_le ((norm_le_pi_norm v u).trans l))) (h u)

theorem norm_block (v : δ × κ → Cl) (j) : ‖fun u => v (j, u)‖ ≤ ‖v‖ := pi_norm_comp_le v (j, ·)

variable (b) in
def Orth : Prop := ∀ v r, (∀ x, ‖comb b v x‖ ≤ r) → ∀ u, ‖v u‖ ≤ r

variable (m B b g) in
def Lifts : Prop := ∃ e : δ → Pt ι → ℂ_[ℓ], (∀ j, e j ∈ characterClosureSubring (lev ι m)) ∧ HasDual m e ∧ ∀ j u x, g (j, u) (lin B⁻¹.1 x) = e j x * b u x

theorem Lifts.out (h : Lifts m B b g) : ∃ e : δ → Pt ι → ℂ_[ℓ], (∀ j, e j ∈ characterClosureSubring (lev ι m)) ∧
    ∀ v, (fun x => comb g v (lin B⁻¹.1 x)) = ∑ j, e j * comb b (v ⟨j, ·⟩) :=
  h.imp fun e h => ⟨h.1, fun v => funext fun x => by simp only [comb, Fintype.sum_prod_type, h.2.2, Finset.sum_apply, Pi.mul_apply, Finset.mul_sum, mul_left_comm]⟩

theorem Lifts.coeff (h : Lifts m B b g) (o : ∀ u, b u ∈ characterClosureSubring (lev ι 0)) (j) :
    ∃ f ∈ characterClosureSubring (lev ι m), ∀ v, mean 0 m (f * fun x => comb g v (lin B⁻¹.1 x)) = comb b (v ⟨j, ·⟩) := by
  obtain ⟨e, -, d, h⟩ := h
  refine (d j).imp fun f => .imp_right fun d v => funext fun x => ?_
  have : (f * fun x => comb g v (lin B⁻¹.1 x)) = ∑ u : δ × κ, (v u : ℂ_[ℓ]) • (f * e u.1 * b u.2) := by
    ext; simp only [comb, Fintype.sum_prod_type, h, Finset.sum_apply, Pi.mul_apply, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm (f _)]
  rw [this]; simp [fun j u => mean_mul (f := f * e j) (m := m) (x := x) fun _ => characterClosureSubring.periodic (o u), d, Fintype.sum_prod_type]; rfl

theorem Lifts.norm_le (h : Lifts m B b g) (l : ∀ i j, ‖B⁻¹.1 i j‖ ≤ (ℓ : ℝ) ^ m) (o : ∀ u, b u ∈ characterClosureSubring (lev ι 0)) (n : Orth b) (o' : ∀ u, b' u ∈ characterClosureSubring (lev ι 0)) {v v'}
    (e : comb g v = comb b' v') : ‖v‖ ≤ ‖v'‖ := le_of_forall_gt_imp_ge_of_dense fun r u => by
  obtain ⟨s, u, w⟩ := exists_between u
  obtain ⟨c, t, w⟩ := exists_norm_btwn Cl ((norm_nonneg _).trans_lt u) w
  have z := norm_pos_iff.1 ((norm_nonneg _).trans_lt (u.trans t))
  refine le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun ⟨j, k⟩ => n (v ⟨j, ·⟩) _ (fun x => ?_) k) w.le
  obtain ⟨f, i, k⟩ := h.coeff o j
  have : (f * fun x => comb g v (lin B⁻¹.1 x)) = (c : ℂ_[ℓ]) • (f * fun x => comb b' (c⁻¹ • v') (lin B⁻¹.1 x)) := by
    ext; rw [e]; simp only [comb, PadicComplex.coe_eq, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, map_mul, map_inv₀]
    have := (map_ne_zero (algebraMap Cl ℂ_[ℓ])).2 z
    exact Fintype.sum_congr _ _ fun _ => by field_simp
  rw [← k, this, map_smul, Pi.smul_apply, norm_smul, PadicComplex.norm_extends]
  exact mul_le_of_le_one_right (norm_nonneg _) (characterClosureSubring.le (characterClosureSubring.mean (k := 0) (m := m) (mul_mem i (characterClosureSubring.level (characterClosureSubring.comb o' (by
    rw [norm_smul, norm_inv]; exact inv_mul_le_one_of_le₀ (u.trans t).le (norm_nonneg _))) l))) x)

theorem Lifts.splits (h : Lifts m B b g) (h' : Lifts m B' b' g') (o : ∀ u, b' u ∈ characterClosureSubring (lev ι 0)) (o' : ∀ u, g' u ∈ characterClosureSubring (lev ι 0)) {v v'} (e : comb g v = comb g' v') (n : ‖v'‖ ≤ 1)
    (l' : ∀ i j, ‖B'⁻¹.1 i j‖ ≤ (ℓ : ℝ) ^ m) {k t : ℕ} (l : ∀ i j, ‖(B * B'⁻¹).1 i j‖ ≤ (ℓ : ℝ) ^ t) {U U' W W'} {η} (p : 0 < ε) (q : 0 ≤ η) (s : ∀ j, Splits k U U' ε η (comb b (v ⟨j, ·⟩)))
    (w : Periodic 0 W ∧ Bdd W ∧ W ⊆ lin (B * B'⁻¹).1 ⁻¹' U) (w' : Periodic 0 W' ∧ Bdd W' ∧ W' ⊆ lin (B * B'⁻¹).1 ⁻¹' U') (j) :
    let c := ((ℓ : ℝ) ^ m) ^ card ι * ((ℓ : ℝ) ^ (k + m + t)) ^ card ι; Splits 0 W W' (c * ε) (c * η) (comb b' (v' ⟨j, ·⟩)) := by
  obtain ⟨f, i, x⟩ := h.out
  obtain ⟨f', i', y⟩ := h'.coeff o j
  have per {W : Set (Pt ι)} (h : Periodic 0 W) : Periodic m W := fun x o y e => h x o y (funext fun j => characterClosureSubring.periodic (characterClosureSubring.up (characterClosureSubring.coord 0 j) m.zero_le) e)
  have := ((Splits.sum (fun j => (((s j).up (Nat.le_add_right k m)).mono (image_subset_iff.2 w.2.2) (image_subset_iff.2 w'.2.2) le_rfl le_rfl).mul (characterClosureSubring.up (i j) le_add_self)
    (bdd_lin w.2.1 _) (bdd_lin w'.2.1 _) p) p.le q).comp l).mono (subset_preimage_image ..) (subset_preimage_image ..) le_rfl le_rfl
  simp only [← x, Units.val_mul, lin_mul, inv_lin, e] at this
  simpa only [y, mul_assoc] using ((this.down (per w.1) (per w'.1) fun _ _ => characterClosureSubring.periodic (characterClosureSubring.level (characterClosureSubring.comb o' n) l')).mul i' w.2.1 w'.2.1
    (mul_pos (pow_pos (pow_pos p_pos _) _) p)).mean (k := 0) w.1 w'.1

end

variable {σ : Scale} {κ κ' μ : σ → Type} [∀ i, Fintype (κ i)] [∀ i, Fintype (κ' i)] [∀ i, Fintype (μ i)] {b : J → ∀ i, κ i → Pt ι → ℂ_[ℓ]} {b' : J → ∀ i, κ' i → Pt ι → ℂ_[ℓ]}

variable (ε B b b') in
def Compares : Prop := ∀ ⦃U U'⦄ {C K c : ℝ} {ν ν' : J → ℝ} {ρ ρ' : J → σ → Type} {a : ∀ j i, Matrix (ρ j i) _ Cl} {a' : ∀ j i, Matrix (ρ' j i) _ Cl}, 1 ≤ C → 1 ≤ c →
  (∀ j, Reads U C K (ν j) (b j) (a j)) → (∀ j, Reads U' C K (ν' j) (b' j) (a' j)) → (∀ s ∈ Icc (2 * c * C) K, Periodic 0 (U' s) ∧ Bdd (U' s) ∧ U' s ⊆ lin B.1 ⁻¹' U (s / c - C)) →
  ∀ {M θ : ℝ}, 0 < θ → θ + 6 * M * C ≤ K → (∀ j, ν' j ≤ 0 ∨ ν j ≤ M ∧ ν' j ≤ M ∧ θ + 6 * M * C ≤ (ν j / c - ν' j) * K) → Cong θ (6 * M * C) ε a a'

theorem compares_of_lifts [Finite J] [Nonempty δ] [Nonempty δ'] {g g'} {T : ∀ i, Matrix (δ × κ i) (μ i) Cl} {T' : ∀ i, Matrix (δ' × κ' i) (μ i) Cl} (t : IsInt T) (t' : IsInt T')
    (l' : ∀ i j, ‖B'⁻¹.1 i j‖ ≤ (ℓ : ℝ) ^ m) (o : ∀ j i u, b' j i u ∈ characterClosureSubring (lev ι 0))
    (h : ∀ᶠ i in σ.𝒰, (∀ v, ‖T i *ᵥ v‖ = ‖v‖) ∧ (∀ v, ‖T' i *ᵥ v‖ = ‖v‖) ∧ (1 - ε) * card (δ × κ i) ≤ card (μ i) ∧ (1 - ε) * card (δ' × κ' i) ≤ card (μ i) ∧
      ∀ j, Lifts m B (b j i) ((g : J → ∀ i, δ × κ i → _) j i) ∧ Lifts m B' (b' j i) ((g' : J → ∀ i, δ' × κ' i → _) j i) ∧ (∀ u, g' j i u ∈ characterClosureSubring (lev ι 0)) ∧
        ∀ v, comb (g j i) (T i *ᵥ v) = comb (g' j i) (T' i *ᵥ v)) : Compares (B * B'⁻¹) ε b b' := by
  intro U U' C K q ν ν' ρ ρ' a a' c q₁ r r' w M θ p le or
  suffices ∀ j, ∀ᶠ i : σ in σ.𝒰, ∀ v, ‖v‖ ≤ 1 → (∀ d, ApproxAnnihilates (a j i) (small (θ + 6 * M * C) i) fun k => (T i *ᵥ v) (d, k)) →
      ∀ d, ApproxAnnihilates (a' j i) (small θ i) fun k => (T' i *ᵥ v) (d, k) from
    ⟨δ, δ', _, _, ‹_›, ‹_›, μ, _, T, T', t, t', (h.and (eventually_all.2 this)).mono fun _ ⟨⟨a, b, c, d, _⟩, e⟩ => ⟨a, b, c, d, e⟩⟩
  intro j
  obtain z | z := le_or_gt (ν' j) 0
  · exact .of_forall fun i => by simp [(r' j).zero z, ApproxAnnihilates, small, (p_rpow_pos _).le]
  obtain ⟨x, y, gap⟩ := (or j).resolve_left z.not_ge
  have c₀ : 0 < C := one_pos.trans_le c
  have mc := mul_pos (z.trans_le y) c₀
  have k₀ : 0 < K := by linarith
  have q₀ : 0 < q := one_pos.trans_le q₁
  have lt : ν' j * q < ν j := (lt_div_iff₀ q₀).1 (sub_pos.1 (pos_of_mul_pos_left (by linarith : 0 < (ν j / q - ν' j) * K) k₀.le))
  rw [sub_mul, div_mul_eq_mul_div, mul_div_assoc] at gap
  have kq := div_le_self k₀.le q₁
  have ck : 6 * C ≤ K / q := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right x (div_pos k₀ q₀).le, mul_pos z k₀]) (z.trans_le y)
  have qc := mul_pos q₀ c₀
  have qk := (le_div_iff₀ q₀).1 ck
  have b₁ := mul_le_mul_of_nonneg_right x c₀.le; have b₂ := mul_le_mul_of_nonneg_right y c₀.le; have b₃ := mul_lt_mul_of_pos_right lt c₀
  obtain ⟨k, s⟩ := (r j).splits ((mul_pos z q₀).trans lt)
  obtain ⟨n, l⟩ := (eventually_level (B * B'⁻¹).1).exists
  filter_upwards [h, s _ le (K / q - C) ⟨by linarith, by linarith⟩, (r' j).le z 0 θ (by linarith) (2 * q * C) ⟨by linarith, by linarith⟩ K ⟨k₀.le, le_rfl⟩,
    eventually_mul_small (s := θ + ν' j * (2 * q * C + C)) (t := θ + 6 * M * C - ν j * C) (by linarith) (((ℓ : ℝ) ^ m) ^ card ι * ((ℓ : ℝ) ^ (k + m + n)) ^ card ι),
    eventually_mul_small (s := θ + ν' j * (K + C)) (t := ν j * (K / q - C - C)) (by linarith) (((ℓ : ℝ) ^ m) ^ card ι * ((ℓ : ℝ) ^ (k + m + n)) ^ card ι)]
    with i ⟨_, e, _, _, h⟩ s r x y v u d d'
  obtain ⟨f, f', o', eq⟩ := h j
  have u' := (e v).trans_le u
  exact r _ ((norm_block ..).trans u') ((f.splits f' (o j i) o' (eq v) u' l' l (p_rpow_pos _) (p_rpow_pos _).le (fun j => s _ ((norm_block ..).trans (by simpa [*])) (d j))
    (by simpa only [show 2 * q * C / q - C = C by field_simp; ring] using w (2 * q * C) ⟨le_rfl, by linarith⟩) (w K ⟨by linarith, le_rfl⟩) d').mono le_rfl le_rfl x y)

end SteinbergForms.Local.LocalThetaSections
