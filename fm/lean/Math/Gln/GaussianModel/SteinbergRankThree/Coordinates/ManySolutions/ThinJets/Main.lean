import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThinJets.PolydiscFrame

namespace SteinbergRankThree.Coordinates.Many
open Filter Topology GaussianFoundations Maass RankTwoForms Half Real Thin Matrix
open Fintype (card)

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K]

namespace Thin

theorem jetTestMatrix_mulVec {R α : Type} [CommRing R] [Algebra ℚ_[ℓ] R] {z : Fin 3 → R} {m : σ → ℕ} {w u} {A : α → Addr → ℝ} {a i x r}
    (h : r ∈ jetsOf (m i) (σ.N i) (A a)) : (jetTestFamily z m w u A a i *ᵥ x) r =
      (shifted (fun j => ∑ l, matL r.1 j l • z l) (∑ k, (u i k * x k) • monic z (m i) 0 (k ·))).coeff r.2 := by
  simp only [mulVec, dotProduct, jetTestFamily, of_apply, h, ite_true, map_sum, map_smul, Thin.shifted_monic, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul, smul_eq_mul, mul_right_comm _ (x _)]

theorem box_still {ν α : Type} [Fintype ν] (n m : σ → ℕ) (z w) (A : α → Addr → ℝ) :
    box n (jetTestFamily (moving (ν := ν) z 0) m w (fun i k => .C (denominatorInv z (m i) (k ·))) A) = copies (fun i => ν → Fin (n i)) (point z m w A) := by
  classical
  have this (m a k) : monic (moving (ν := ν) z 0) m a k = (monic z m a k).map MvPolynomial.C :=
    .trans (by congr 1; ext1; simp [moving]) (Thin.map_monic (IsScalarTower.toAlgHom ℚ_[ℓ] Cl (MvPolynomial ν Cl)) ..).symm
  ext a i r u
  simp only [box, copies, point, jetTestFamily, of_apply, kroneckerMap_apply, this, MvPolynomial.coeff_map, ← MvPolynomial.C_mul, Matrix.one_apply]
  by_cases h : r.2 ∈ jetsOf (m i) (σ.N i) (A a)
  · simp only [h, ite_true]
    rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_comm]
    simp only [Thin.boxExponent_inj₂, eq_comm (a := u.1)]; congr
  · simp [h]

omit [Datum] in
theorem change_sub_mem {R ι : Type} [CommRing R] [Fintype ι] {I : Ideal R} {P Q : ι → Pol R} {T : ι → ι → R} {u' g : ι → R}
    (e : ∀ k, P k = ∑ s, T k s • Q s) (h : ∀ s, 1 - u' s * g s ∈ I) (u x : ι → R) (δ d) : (shifted δ (∑ k, (u k * x k) • P k)).coeff d -
      (shifted δ (∑ s, (u' s * (Matrix.of (fun s k => g s * T k s * u k) *ᵥ x) s) • Q s)).coeff d ∈ I := by
  simp only [e, map_sum, map_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, mulVec, dotProduct, of_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib]
  refine sum_mem fun s _ => sum_mem fun k _ => ?_
  convert I.mul_mem_right (u k * x k * T k s * (shifted δ (Q s)).coeff d) (h s) using 1; ring

theorem jetTestMatrix_bound_of_isFrame {α ν : Type} [Fintype ν] {B w r t m c 𝕜 z v u v' u' n a} {i : σ} {A A' : α → Addr → ℝ} (p : 0 ≤ t) (tiny : Tiny B r m c)
    (h : IsFrame (ν := ν) (m := m) (w := w) 𝕜 B r z v u) (h' : IsFrame (ν := ν) (m := m) (w := w) 𝕜 B r z v' u')
    {T : Idx (fun _ => m) w i → Idx (fun _ => m) w i → MvPolynomial ν Cl} {g x : Idx (fun _ => m) w i → MvPolynomial ν Cl}
    (eT : ∀ k : Idx (fun _ => m) w i, monic (moving z v) m 0 (k ·) = ∑ s, T k s • monic (moving z v') m 0 (s ·))
    (eg : ∀ s, 1 - u' i s * g s ∈ MvPolynomial.idealOfVars ν Cl ^ (card ν * n + 1))
    (hA : ∀ u, 0 < A a u → A a u * σ.N i + card ν * n ≤ A' a u * σ.N i)
    (small : ∀ y, Under n c t ((jetTestFamily (moving z v') _ w u' A' a i *ᵥ Matrix.of (fun s k => g s * T k s * u i k) *ᵥ x) y)) (y) :
    Under n c t ((jetTestFamily (moving z v) _ w u A a i *ᵥ x) y) := by
  by_cases j : y ∈ jetsOf m (σ.N i) (A a)
  swap; · exact .of_mem p (Nat.lt_succ_self _) (by simp [mulVec, dotProduct, jetTestFamily, j])
  rw [Thin.jetTestMatrix_mulVec (m := fun _ => m) j]
  have (δ δ' : Fin 3 → MvPolynomial ν Cl) (F) : shifted δ F = shifted (δ - δ') (shifted δ' F) := by rw [shifted_shifted, sub_add_cancel]
  rw [this _ fun j => ∑ l, matL y.1 j l • moving z v' l]
  refine .shifted p (fun j => ?_) (fun ε l k => ?_) fun d l => ?_
  · simp only [Pi.sub_apply, map_sub, eval_dot, moved_zero, sub_self]
  · simp only [Pi.sub_apply, map_sub, eval_dot]; exact h.near h' tiny l (j.1 k)
  have j' : (y.1, d) ∈ jetsOf m (σ.N i) (A' a) := ⟨j.1, by
    have l : (d.degree : ℝ) ≤ y.2.degree + card ν * n := mod_cast l
    linarith [hA _ (pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt j.2) (Nat.cast_nonneg _)), j.2]⟩
  have := (small (y.1, d)).add (.of_mem p (Nat.lt_succ_self _) (change_sub_mem eT eg (u i) x (fun j => ∑ l, matL y.1 j l • moving z v' l) d))
  rw [Thin.jetTestMatrix_mulVec (m := fun _ => m) j'] at this
  simpa only [add_sub_cancel] using this

theorem exists_compare (B : ℝ) {w : ℝ} (p : 0 < w) : ∃ C ≥ 0, ∀ {α ν : Type} [Finite α] [Fintype ν] [DecidableEq ν] (Y : α → K.Sub Unit) (M)
    {r m c 𝕜 z v u v' u'} {η : ℝ} {n : σ → ℕ} {A A' : α → Addr → ℝ}, Tiny B r m c → IsFrame (ν := ν) (m := m) (w := w) 𝕜 B r z v u →
    IsFrame (ν := ν) (m := m) (w := w) 𝕜 B r z v' u' → (∀ᶠ i in σ.𝒰, 0 < n i ∧ n i ≤ η * σ.N i) → card ν * log ‖c‖⁻¹ * η ≤ 1 →
    (∀ a u, 0 < A a u → A a u + card ν * η ≤ A' a u) →
      length Y M (box n (jetTestFamily (moving z v) _ w u A)) ≤ length Y M (box n (jetTestFamily (moving z v') _ w u' A')) + C := by
  obtain ⟨C, C₀, b⟩ := exists_change_le σ B w
  refine ⟨2 * (C + 1), by positivity, ?_⟩
  intro α ν _ _ _ Y M r m c 𝕜 z v u v' u' η n A A' t h h' hn hη hA
  have q := (norm_pos_iff.2 t.ne).trans_le t.le
  refine (one_mul _).ge.trans (length_le Y (h.over q p A hn) (h'.over q p A' hn) (tendsto_const_nhds.congr' ?_) (by positivity) ?_)
  · filter_upwards [(h.over q p A hn).nonempty] with i _ using (div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).symm
  filter_upwards [hn, b m] with i hn b
  have N₀ : (0 : ℝ) < σ.N i := mod_cast σ.N_pos i
  choose T mT eT using fun k : Idx (fun _ => m) w i => Thin.exists_change h.moving_mem h'.moving_mem m k
  choose g mg eg bg using fun k => Thin.exists_inverse (c := c) (h'.mem_coeff i k) (norm_ne_zero_iff.2 (denominatorInv_ne h.distorts m (k ·)))
    (fun ε l => h'.norm_eval i k fun j => (l j).trans t.le) (card ν * n i + 1)
  let Θ := Matrix.of fun s k => g s * T k s * u i k
  refine ⟨onBox (n i) Θ, fun x y => ⟨onBox_mem (b := Θ) (fun s k => (polys 𝕜).mul_mem (mul_mem (mg s) (mT k s)) (h.mem_coeff i k)) x y, ?_⟩, ?_⟩
  · refine (norm_onBox_le (exp_pos (C * σ.N i)).le t.ne t.le_one (fun s k => .of_eval fun ε l => ?_) x y).trans ?_
    · refine le_trans ?_ (b (h.hasBoundedDistortion_moved t l) (h'.hasBoundedDistortion_moved t l) (fun x => h'.near h t l) k (fun s => (T k s).eval ε) ?_ s)
      · simp only [Θ, of_apply, map_mul, norm_mul, norm_inv, h.norm_denominatorInv t l, h'.norm_denominatorInv t l, h.norm_eval i k fun j => (l j).trans t.le]
        gcongr; exact bg s ε l
      · simp only [← Thin.eval_monic, eT, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
    · rw [add_mul, exp_add]; gcongr; exact (t.loss_le _ hn.2).trans (by gcongr)
  rintro a x - small ⟨e, y⟩
  obtain ⟨x, rfl⟩ := Thin.exists_cut x
  change ∀ r, ‖(onBox _ _ *ᵥ _) r‖ ≤ _ at small
  change ‖(onBox _ _ *ᵥ _) _‖ ≤ _
  simp only [onBox_mulVec, Thin.cut] at small ⊢
  have := jetTestMatrix_bound_of_isFrame (A := A) (exp_nonneg _) t h h' eT eg
    (fun u l => by nlinarith [hA a u l, mul_le_mul_of_nonneg_left hn.2 (card ν).cast_nonneg]) (fun y => .of_coeff t.le_one fun e => small (e, y)) y
  refine (this.coeff_le (e := expo e) t.ne t.le_one fun k => (e k).2).trans ((mul_le_mul_of_nonneg_left (t.loss_le _ hn.2) (exp_nonneg _)).trans ?_)
  rw [← exp_add, ← add_mul]; gcongr; linarith

end Thin

theorem exists_thin (B : ℝ) {w : ℝ} (p : 0 < w) : ∃ C ≥ 0, ∀ {α : Type} [Finite α] (Y : α → K.Sub Unit) {A : α → Addr → ℝ} {V H M},
    IsCompact V → Window V H A → 0 ≤ M → ∀ᶠ m : ℕ in atTop, ∀ (g : G) (ν : Type) [Fintype ν] [DecidableEq ν], ∀ r > 0, ∃ η > (0 : ℝ),
      ∀ {𝕜 z v u} {n : σ → ℕ}, IsFrame (ν := ν) (m := m) (w := w) 𝕜 B r z v u → (∀ᶠ i in σ.𝒰, 0 < n i ∧ n i ≤ η * σ.N i) →
        |length Y M (box n (jetTestFamily (moving z v) _ w u (seen g A))) - length Y M (point z (fun _ => m) w (seen g A))| ≤ C := by
  obtain ⟨C, C₀, b⟩ := exists_compare (σ := σ) K B p
  refine ⟨C + 1, by positivity, fun {α} _ Y A V H M hV W M₀ => .of_forall fun m g ν _ _ r q => ?_⟩
  obtain ⟨c, t⟩ := exists_tiny B m q
  obtain ⟨δ, δ₀, hδ⟩ := exists_length_le (σ := σ) Y (hV.image (continuous_mul_const g.1⁻¹.1)) (H + 1) B M p M₀
  replace W (a u) (l : 0 < seen g A a u) : seen g A a u ≤ H ∧ u ∈ (· * g.1⁻¹.1) '' V := ⟨(W a _ l).1, _, (W a _ l).2, by simp⟩
  generalize seen g A = A at W
  have e (x : ℝ) {y : ℝ} (p : 0 < y) : ∀ᶠ η in 𝓝[>] 0, x * η < y :=
    nhdsWithin_le_nhds ((continuous_const_mul x).continuousAt.eventually_lt_const (by simpa))
  obtain ⟨η, η₀, l, l'⟩ := (eventually_mem_nhdsWithin.and ((e (card ν * log ‖c‖⁻¹) one_pos).and (e (card ν) (lt_min δ₀ one_pos)))).exists
  rw [lt_min_iff] at l'
  refine ⟨η, η₀, fun {𝕜 z v u n} h hn => ?_⟩
  let A' a u := if 0 < A a u then A a u + card ν * η else 0
  have pos {a u} (l : 0 < A' a u) : 0 < A a u ∧ A' a u = A a u + card ν * η := by by_cases k : 0 < A a u <;> simp [A', k] at l ⊢
  have up := b Y M (A := A) (A' := A') t h h.still hn l.le fun a u l => by simp [A', l]
  have down := b Y M (A := fun a u => A a u - card ν * η) (A' := A) t h.still h hn l.le (by simp)
  rw [box_still n fun _ => m, length_copies Y (poly_card ν (hn.mono fun _ => And.right)) (hn.mono fun i l => ⟨fun _ => ⟨0, l.1⟩⟩)
    (over_point _ (.const (ℓ ^ m)) p h.distorts h.mem)] at up down
  have := hδ m (A := A') (A' := A) h.distorts (fun a u l => (W a u (pos l).1).imp_left fun _ => by linarith [(pos l).2, l'.2])
    fun a u l => by linarith [(pos l).2, l'.1]
  have := hδ m (A := A) (A' := fun a u => A a u - card ν * η) h.distorts (fun a u l => (W a u l).imp_left fun _ => by linarith)
    fun a u l => by linarith [l'.1]
  rw [abs_le]; constructor <;> linarith

end SteinbergRankThree.Coordinates.Many
