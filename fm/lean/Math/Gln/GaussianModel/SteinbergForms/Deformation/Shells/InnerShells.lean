import Gln.GaussianModel.SteinbergForms.Deformation.Shells.TubeEquations

noncomputable section

namespace SteinbergForms.Deform.Shell

open Abelian SteinbergRankThree.Half Filter IsUltrametricDist Topology Matrix
open scoped NNReal Matrix.Norms.Elementwise

variable [Datum] {ι : Type} [Fintype ι] {𝕜 : Coef}

open Polynomial in
theorem exists_teichmuller {a : ℚ_[ℓ]} (h : ‖a‖₊ ≤ 1) : ∃ ω : Cl, ω ^ ℓ = ω ∧ ‖algebraMap _ _ a - ω‖₊ < 1 := by
  classical
  have l := sum_pow_near (α := Unit) (x := 1) (fun _ => h) (by simp) 1
  have e := (IsAlgClosed.splits (X ^ ℓ - X : Cl[X])).eval_eq_prod_roots_of_monic
    (monic_X_pow_sub (by simpa using (Fact.out : Nat.Prime ℓ).one_lt)) (algebraMap _ _ a)
  rw [← nnnorm_neg, neg_sub] at l; simp at l e
  rw [e, Finset.prod_multiset_map_count, nnnorm_prod] at l
  contrapose! l
  exact Finset.one_le_prod fun r m => nnnorm_pow (α := Cl) .. ▸ one_le_pow₀ (l r (by simpa [sub_eq_zero] using isRoot_of_mem_roots (Multiset.mem_toFinset.1 m)))

theorem Expansion.smul {n d top μ w} (E : Expansion n d top μ w) {a : ℚ_[ℓ]} {v} (h : ‖a‖₊ = lev v) :
    ∃ w, Expansion n d (top · + v) (algebraMap _ _ a * μ ·) w := by
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, t = v := ⟨a.valuation, by
    rw [← lev_inj, ← h, ← nnnorm_ell_zpow]; ext; simp [Padic.norm_eq_zpow_neg_valuation (nnnorm_ne_zero_iff.1 (h ▸ lev_ne_zero))]⟩
  have o : ‖algebraMap _ Cl (a / ℓ ^ t)‖₊ = 1 := by rw [map_div₀, map_zpow₀, map_natCast, nnnorm_div, nnnorm_ell_zpow, nnnorm_algebraMap', h, div_self lev_ne_zero]
  obtain ⟨ω, e, l⟩ := exists_teichmuller ((nnnorm_algebraMap' Cl _).symm.trans o).le
  have u : ‖ω‖₊ = 1 := eq_of_sub_lt (by rwa [← nnnorm_neg, neg_sub]) o
  replace E := E.scale t
  refine ⟨fun ν k => ω * w (ν - t) k, fun ν k => by simpa [u] using E.lt_one ν k, fun ν k => by rw [mul_pow, e]; exact congrArg _ (E.roots ν k),
    fun ν k => congrArg _ (E.period ν k), fun {k v} S x y z => ?_⟩
  simp only [mul_left_comm _ ω, nnnorm_mul ω, u, one_mul, ← Finset.mul_sum] at y z ⊢
  convert add_lt ((nnnorm_mul ..).trans_lt (mul_lt_of_le_one_of_lt o.le (E.lead S x y z)))
    (((nnnorm_mul ..).trans_le (mul_le_mul_right (nnnorm_sum_le_of_forall_le y) _)).trans_lt (mul_lt_of_lt_one_left lev_pos l)) using 2
  have : (ℓ : Cl) ≠ 0 := NeZero.ne _
  rw [map_div₀, map_zpow₀, map_natCast]; field_simp; ring

theorem eventually_polynomial {ε : ℝ} (p : 0 < ε) : ∀ᶠ 𝕜 : Coef in atTop, ∀ f ∈ analytic ι, f ∈ Over ι 𝕜 → ∀ r < 1, ∀ u, ∃ p : MvPolynomial ι Cl,
    (∀ d, p.coeff d ∈ 𝕜) ∧ (∀ x, ‖x‖₊ ≤ r → ‖p.eval x‖₊ ≤ 1 → ‖ev f x‖₊ < lev (u - ε)) ∧ ∀ᶠ c in 𝓝 1, ∀ x, ‖x‖₊ ≤ r → ‖ev f x‖₊ ≤ lev u → ‖p.eval x‖₊ ≤ c := by
  classical
  filter_upwards [eventually_dense p] with 𝕜 D f A O r l u
  obtain ⟨c, m, v, ⟨x, y⟩, e⟩ := D (-u)
  have F := eventually_cofinite.1 (eventually_coeff_le A l (lev_pos (v := u)))
  obtain ⟨p, h⟩ : ∃ p : MvPolynomial ι Cl, ∀ d, p.coeff d = if d ∈ F.toFinset then f.coeff d else 0 :=
    ⟨∑ d ∈ F.toFinset, MvPolynomial.monomial d (f.coeff d), by simp [MvPolynomial.coeff_sum]⟩
  have N (x) (a : ‖x‖₊ ≤ r) : ‖ev f x - p.eval x‖₊ ≤ lev u := by
    rw [← ev_coe, ← ev_sub A (coe_mem_analytic p) (a.trans_lt l)]; refine GaussLe.ev_le (fun d => ?_) a
    rw [map_sub, MvPolynomial.coeff_coe, h]; split_ifs with z; exacts [by simp, by simpa using z]
  refine ⟨c • p, fun d => ?_, fun z a b => (lt_congr ((N z a).trans_lt (by simpa))).2 ?_,
    (eventually_ge_nhds (lev_lt_one.2 (show 0 < v + u by linarith))).mono fun t i z a b => ?_⟩
  · rw [MvPolynomial.coeff_smul, h]; split_ifs; exacts [mul_mem m (O d), by simp]
  · rw [MvPolynomial.smul_eval, nnnorm_mul, e, ← lev_zero, lev_mul_le] at b; exact b.trans_lt (lev_lt.2 (by linarith))
  · grw [MvPolynomial.smul_eval, nnnorm_mul, e, (le_congr (N z a)).1 b, ← lev_add, i]

theorem eventually_finset {α : Type} [Fintype α] {ε : ℝ} (p : 0 < ε) : ∀ᶠ 𝕜 : Coef in atTop, ∀ f : α → MvPowerSeries ι Cl, (∀ a, f a ∈ analytic ι ∧ f a ∈ Over ι 𝕜) →
    ∀ (t : α → ℝ), ∀ M > 0, ∃ c < 1, ∃ u : Finset (MvPolynomial ι Cl), (∀ i, (ℓ : Cl)⁻¹ • .X i ^ M ∈ u) ∧ (∀ p ∈ u, ∀ d, p.coeff d ∈ 𝕜) ∧
      (∀ x, (∀ p ∈ u, ‖p.eval x‖₊ ≤ 1) → ‖x‖₊ < 1 ∧ ∀ a, ‖ev (f a) x‖₊ < lev (t a - ε)) ∧
      ∀ x : ι → Cl, (∀ i, ‖x i‖₊ ^ M ≤ lev 2) → (∀ a, ‖ev (f a) x‖₊ ≤ lev (t a)) → ∀ p ∈ u, ‖p.eval x‖₊ ≤ c := by
  classical
  filter_upwards [eventually_polynomial (ι := ι) p] with 𝕜 U f h t M p
  have o : lev (1 / M) < 1 := lev_lt_one.2 (by positivity)
  have X (x : ι → Cl) (i) : ‖((ℓ : Cl)⁻¹ • .X i ^ M : MvPolynomial ι Cl).eval x‖₊ = lev (-1) * ‖x i‖₊ ^ M := by simp [lev_neg, lev_one]
  have disc {x : ι → Cl} (l : ∀ i, ‖x i‖₊ ^ M ≤ lev 1) : ‖x‖₊ ≤ lev (1 / M) := pi_nnnorm_le_iff.2 fun i => (pow_le_lev p).1 (l i)
  choose u u₁ u₂ u₃ using fun a => U (f a) (h a).1 (h a).2 _ o (t a)
  have := nhdsLT_neBot_of_exists_lt ⟨0, one_pos (α := ℝ≥0)⟩
  obtain ⟨c, c₁, c₂, u₃⟩ := ((eventually_ge_nhds (lev_lt_one.2 one_pos)).and (eventually_all.2 u₃)).exists_lt
  refine ⟨c, c₁, Finset.univ.image (fun i => (ℓ : Cl)⁻¹ • .X i ^ M) ∪ Finset.univ.image u, fun i => Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, by simp⟩), ?_⟩
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, Finset.mem_univ, true_implies, X]
  refine ⟨⟨fun i d => ?_, u₁⟩, fun x a => ?_, fun x a b => ⟨fun i => le_trans (lev_mul_le.2 ((a i).trans (by norm_num))) c₂,
    fun i => u₃ i x (disc fun i => (a i).trans (by simp)) (b i)⟩⟩
  · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X_pow]; split_ifs <;> simp
  have d := disc (x := x) fun i => by simpa using lev_mul_le.1 ((@a.1 i).trans lev_zero.ge)
  exact ⟨d.trans_lt o, fun i => u₂ i x d (@a.2 i)⟩

theorem exists_column (i h) (Y : Mat Cl) (y : Fin n → ℚ_[ℓ]) : ∃ a : Fin n → ℚ_[ℓ], ‖a‖₊ ≤ ‖twist i h‖₊ * ‖y‖₊ ∧ Y *ᵥ (algebraMap _ Cl ∘ a) = (Y * twist i h) *ᵥ (algebraMap _ Cl ∘ y) := by
  obtain ⟨A, e⟩ : ∃ A : Mat ℚ_[ℓ], ∀ j k, twist i h j k = algebraMap _ _ (A j k) := by
    obtain rfl | rfl := zero_or_one i; exacts [⟨h⁻¹.1ᵀ, fun j k => by rw [twist_zero, transpose_apply]⟩, ⟨_, twist_one h⟩]
  generalize twist i h = T at e
  have t (j) : algebraMap _ Cl ((A *ᵥ y) j) = ∑ k, T j k * algebraMap _ _ (y k) := by simp only [mulVec, dotProduct, map_sum, map_mul, e]
  refine ⟨A *ᵥ y, pi_nnnorm_le_iff.2 fun j => ?_, by rw [← mulVec_mulVec]; exact congrArg _ (funext t)⟩
  rw [← nnnorm_algebraMap' Cl, t]; refine nnnorm_sum_le_of_forall_le fun k _ => ?_
  rw [nnnorm_mul, nnnorm_algebraMap']; exact mul_le_mul' (nnnorm_entry_le_entrywise_sup_nnnorm T) (nnnorm_le_pi_nnnorm y k)

theorem Expands.mul {i h B Y} (E : Expands i (‖twist i h‖₊ * B) Y) : Expands i B (Y * twist i h) := fun y m => by
  obtain ⟨a, l, e⟩ := exists_column i h Y y
  generalize (Y * twist i h) *ᵥ (algebraMap _ Cl ∘ y) = v at e
  subst e; exact E a (l.trans (mul_le_mul_right m _))

namespace Dieudonne

variable (S : Dieudonne ι)

theorem eventually_expands (i : Fin 2) (A B : ℝ≥0) : ∀ᶠ k in atTop, ∀ x, ‖x‖₊ < 1 → ‖S.mat (S.lam i) k x‖₊ ≤ B → Expands i A (S.mat (S.lam i) k x) := by
  suffices ∀ᶠ k in atTop, ∀ a ∈ Metric.closedBall (0 : Fin n → ℚ_[ℓ]) A, ∀ x, ‖x‖₊ < 1 → ‖S.mat (S.lam i) k x‖₊ ≤ B →
      ∃ w, Expansion n (dim i) (stair i · + 4) (seq i (S.mat (S.lam i) k x *ᵥ (algebraMap _ Cl ∘ a))) w from
    this.mono fun k h x l b a m => h a (mem_closedBall_zero_iff.2 m) x l b
  refine (isCompact_closedBall (0 : Fin n → ℚ_[ℓ]) A).induction_on (by simp) (fun s t l h => h.mono fun _ h a m => h a (l m))
    (fun s t a b => (a.and b).mono fun _ h a m => m.elim (h.1 a) (h.2 a)) fun a₀ _ => ?_
  have p : 0 < lev 4 / (B + 1) := by simp
  refine ⟨_, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds a₀ (NNReal.coe_pos.2 p)), ?_⟩
  obtain ⟨δ, d⟩ := exists_matL_near i (.of fun l j => if j = .last m then a₀ l else 0) p
  obtain ⟨f, z, ψ, h⟩ := S.exists_acts δ
  obtain ⟨v, e⟩ := exists_lev (B := ‖embL i f‖₊) (by simpa)
  filter_upwards [S.mat_ev (f • δ) (lev_pos (v := v + 4)), tendsto_natCast_atTop_atTop.eventually_ge_atTop (v + 4)] with k N K a m x l b
  have o := (S.acts_int h).ev_lt l
  obtain ⟨w, E, -⟩ := S.toFormal.expansion o (S.lam i) (pivot i)
  have P : S.π (S.lam i) = algebraMap _ _ (embL i S.elt) := by rw [S.π_eq, S.base_lam]
  obtain ⟨u, U⟩ := exists_lev (B := ‖S.π (S.lam i) ^ k‖₊) (by simp [S.nnnorm_π])
  obtain ⟨w, E⟩ := E.smul (a := embL i S.elt ^ k / embL i f) (v := u - v) (by simp [lev_sub, ← U, e, P])
  rw [S.kind_lam] at E
  refine ⟨w, E.congr (fun _ => by linarith [lev_le.1 (U ▸ S.π_le _ k)]) fun j => ?_⟩
  rw [seq, seq, mul_left_comm, ← mul_sub, nnnorm_mul, nnnorm_ell_zpow, lev_add]; gcongr; generalize idx j = r
  rw [← sub_add_sub_cancel _ ((S.mat (S.lam i) k x * (baseChangeMatrixHom i δ * (S.V i).1)) r r)]; apply add_le <;> rw [← nnnorm_neg, neg_sub]
  · have : ‖baseChangeMatrixHom i δ * (S.V i).1 - .of fun l _ => algebraMap _ Cl (a l)‖₊ ≤ lev 4 / (B + 1) := nnnorm_le_iff.2 fun l j => by
      convert sub_le (nnnorm_le_iff.1 ((nnnorm_mul_le d.le (S.V_le i)).trans_eq (mul_one _)) l j)
        ((nnnorm_algebraMap' Cl _).trans_le (pi_nnnorm_le_iff.1 (mem_closedBall_iff_norm.1 m) l)) using 2
      rw [sub_mul, Matrix.sub_apply, Matrix.sub_apply, sub_sub]; simp [Matrix.mul_apply, apply_ite, (S.isEigen i).bounds.1]
    have := nnnorm_le_iff.1 (nnnorm_mul_le (le_add_right b (c := 1)) this) r r
    rwa [mul_div_cancel₀ _ (by simp), mul_sub] at this
  obtain ⟨c, one, -, V⟩ := S.val_lam o i k r (pivot i)
  rw [one rfl, sub_add_cancel, one_mul] at V
  have := nnnorm_le_iff.1 (nnnorm_mul_le (A := S.mat (S.lam i) k (ψ.ev x) - S.mat (S.lam i) k x * S.act (S.lam i) 0 (f • δ)) (r := lev (v + 4))
    (nnnorm_le_iff.2 fun r j => by simpa only [act_lam, Matrix.sub_apply] using N ψ h x l (S.lam i) r j) (S.V_le i)) r r
  rw [sub_mul, Matrix.sub_apply, ← V, act_smul, act_lam, S.base_lam, mul_one, lev_add] at this
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ this) lev_pos
  rw [← e, ← nnnorm_algebraMap' Cl, ← nnnorm_mul, mul_sub, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ (by simpa), map_pow, ← P, mul_smul_comm, smul_mul_assoc,
    mul_assoc]; rfl

theorem exists_pow_le (k B) : ∃ Q > 0, ∀ x, ‖x‖₊ < 1 → S.Rest k x → (∀ i, ‖S.mat (S.lam i) k x‖₊ ≤ B) → ∀ b, ‖x b‖₊ ^ Q ≤ lev 1 := by
  obtain ⟨C, c⟩ := Finite.exists_le fun a : S.Pr × Fin n => B * ‖(S.P a.1 a.2).1‖₊ / ‖S.π a.1 ^ k‖₊
  obtain ⟨j, h, t⟩ := ((S.proper C).and (eventually_ge_atTop k)).exists
  refine ⟨_, S.q_pos j, fun x l r m b => ?_⟩
  obtain o | ⟨i, o⟩ := (S.block b).eq_none_or_eq_some
  · exact (pow_le_pow_of_le_one zero_le (pi_nnnorm_le_iff.1 l.le b) (pow_le_pow_right₀ S.one_lt_q.le t)).trans ((r b o).trans (lev_le.2 one_lt_cyclo.le))
  refine h x l b i (S.kind_eq.1 o) fun j d => le_trans ?_ (c (S.lam i, j - d + pivot i))
  rw [le_div_iff₀' (by simp [S.nnnorm_π]), ← nnnorm_mul]
  refine le_trans ?_ (nnnorm_le_iff.1 (nnnorm_mul_le (m i) le_rfl) (j - d + pivot i) d)
  rw [← S.val_eq l]; simp [Frobenius.val]

theorem rest_le {k x} (l : ‖x‖₊ < 1) (z : ∀ b, S.block b = none → ‖x b‖₊ ^ S.q ^ k ≤ lev 1) {p} (e : S.kind p = none) (j c) :
    ‖S.val k x p j c‖₊ ≤ lev (-1) := by
  obtain ⟨μ, w, E, N, W⟩ := S.toFrobenius.expansion l k p c
  have s := isStair none
  simp only [e, stair] at E N W
  specialize N j; rw [idx_coe] at N
  rw [← mul_le_mul_iff_right₀ lev_pos, ← N, ← lev_add]
  refine E.le (by linarith [k.cast_nonneg (α := ℝ)]) fun i => ((E.term_le (v := polygon (stair none ·) (i + 1)) _).2 ?_).trans (lev_le.2 ?_)
  · obtain ⟨b, u, v, y⟩ := S.exists_eq (p := p) (j := idx i) c (by simp [e, InType, stair])
    rw [← (E.roots _).le_iff i, W b i u v y, nnnorm_pow]; refine (z b (by rw [Formal.block, u, e])).trans (lev_le.2 ?_)
    have := s.mean_le (i + 1)
    rw [mean, zpow_add_one₀ pos.ne'] at this; nlinarith [two_le]
  · have := (s.rising.le_mean j).trans (s.rising.mean_le_term j (i + 1))
    simp only [stair] at this ⊢; push_cast at this ⊢; linarith

theorem rest_of_lt {k h z x} (l : ‖x‖₊ < 1) (t : 3 ≤ k) (e : ∀ b, ‖ev (S.equations.eqn k h z b) x‖₊ ≤ lev 3) (r : ∀ b, S.block b = none → ‖x b‖₊ ^ S.q ^ k < lev 1) :
    S.Rest k x := fun b (o : S.kind _ = _) => by
  obtain a | a := S.torsion l t (S.pr b) (S.col b) fun j _ => by
    rw [← sub_add_cancel j (S.col b), S.val_rest l o]; simpa [o, frame, filt] using nnnorm_le_iff.1 (S.filt_le l e (S.pr b)) (j - S.col b) (S.col b)
  · simpa only [o, excess_none] using a.1 b rfl rfl
  · cases (r b o).not_ge (a.1 b rfl rfl)

theorem ser_le {k x} {h : LocalGL₂} {B} (l : ‖x‖₊ < 1) (o : lev (-1) ≤ B) (r : ∀ b, S.block b = none → ‖x b‖₊ ^ S.q ^ k ≤ lev 1)
    (y : ∀ i, ‖S.mat (S.lam i) k x * twist i (h i)‖₊ ≤ B) {A : Mat Cl} (m : ∀ j k, ‖A j k‖₊ ≤ 1) (b) : ‖ev (S.ser k b (frame (S.block b) h * A)) x‖₊ ≤ B := by
  rw [S.ev_ser l, ← mul_assoc, ← mul_one B]; refine nnnorm_le_iff.1 (nnnorm_mul_le ?_ (nnnorm_le_iff.2 m)) ..
  obtain e | ⟨i, e⟩ := (S.kind (S.pr b)).eq_none_or_eq_some <;> rw [Formal.block, e]
  · rw [frame, MonoidHom.one_apply, mul_one, nnnorm_le_iff]; intro i j
    rw [← S.val_rest l e]; exact (S.rest_le l r e _ _).trans o
  · rw [S.kind_eq.1 e]; exact y i

theorem locally : ∀ᶠ 𝕜 : Coef in atTop, ∀ R h, IsFrame R h → ∀ᶠ k in atTop, ∃ M > 0, ∀ z₀ ∈ region (Fin 2 → Hs m) R,
    ∃ c < 1, ∃ u : Finset (MvPolynomial ι Cl), (∀ i, (ℓ : Cl)⁻¹ • .X i ^ M ∈ u) ∧ (∀ p ∈ u, ∀ d, p.coeff d ∈ 𝕜) ∧
      (∀ x, (∀ p ∈ u, ‖p.eval x‖₊ ≤ 1) → ∀ b, ‖ev (S.equations.const k h b) x‖₊ ≤ lev (-(3 * R + 5)) ∧ ∀ v, ‖ev (S.equations.slope k h b v) x‖₊ ≤ lev (-(3 * R + 5))) ∧
      ∀ z ∈ region (Fin 2 → Hs m) R, (∀ j, Lam.spread (z j) (z₀ j) ≤ lev (-(room / 8))) → S.equations.Selects R k h z c u := by
  classical
  obtain ⟨ε, p, e₁, e₂⟩ : ∃ ε > 0, ε ≤ room / 4 ∧ ε ≤ cyclo - 1 := ⟨_, lt_min (div_pos room_pos four_pos) (sub_pos.2 one_lt_cyclo), le_min_iff.1 le_rfl⟩
  filter_upwards [S.eventually_ser, eventually_finset (ι := ι) (α := {b // S.block b = none} ⊕ Fin 2 × Fin n × Fin n) p] with 𝕜 O U R h f
  obtain ⟨K, hK⟩ := Finite.exists_le fun i => lev (-(3 * R + 5)) * ‖twist i (h i)⁻¹‖₊
  have bd {i} {Y : Mat Cl} (l : ‖Y * twist i (h i)‖₊ ≤ lev (-(3 * R + 5))) : ‖Y‖₊ ≤ K := by
    simpa only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] using (nnnorm_mul_le l le_rfl).trans (hK i)
  filter_upwards [eventually_ge_atTop 3, eventually_all.2 fun i => S.eventually_expands i (‖twist i (h i)‖₊ * lev (-(3 * R + 1))) K] with k t E
  obtain ⟨Q, p, q⟩ := S.exists_pow_le k K
  have M : 0 < Q * 2 := by omega
  refine ⟨_, M, fun z₀ r₀ => ?_⟩
  rw [mem_region_pi] at r₀
  choose g₀ b₀ A₀ using fun i => exists_adapted (z₀ i) (h i)
  obtain ⟨c, c₁, u, u₀, u₁, u₂, u₃⟩ := U (Sum.elim (fun b => .X b.1 ^ S.q ^ k)
    fun a => S.π (S.lam a.1) ^ k • comb (twist a.1 (h a.1 * (g₀ a.1)⁻¹)) (S.Y (S.lam a.1) a.2.1) a.2.2) (by
      rintro (b | a) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · exact ⟨pow_mem (X_mem_analytic _) _, pow_mem (mem_over.2 fun d => by rw [MvPowerSeries.coeff_X]; split_ifs <;> simp) _⟩
      · exact ⟨Subalgebra.smul_mem _ (by unfold comb; exact sum_mem fun _ _ => Subalgebra.smul_mem _ (S.Y_mem ..) _) _,
          O _ _ _ _ _ fun i j => 𝕜.algebraMap_mem (flipMat a.1 (h a.1 * (g₀ a.1)⁻¹).1 i j)⟩)
    (Sum.elim (fun _ => cyclo) fun a => rad a.1 (b₀ a.1) a.2.1 a.2.2 - (0 + 2 * (room / 8))) _ M
  have ev₁ {x} (l : ‖x‖₊ < 1) (i r j) : ev (S.π (S.lam i) ^ k • comb (twist i (h i * (g₀ i)⁻¹)) (S.Y (S.lam i) r) j) x =
      (S.mat (S.lam i) k x * twist i (h i) * twist i (g₀ i)⁻¹) r j := by rw [ev_smul, S.ev_comb l, map_mul, mul_assoc]
  have ev₂ {x : ι → Cl} (l : ‖x‖₊ < 1) (b) : ‖ev (.X b ^ S.q ^ k) x‖₊ = ‖x b‖₊ ^ S.q ^ k := by rw [ev_pow (X_mem_analytic b) l, ev_X, nnnorm_pow]
  have box {x} (a : ∀ p ∈ u, ‖p.eval x‖₊ ≤ 1) : ‖x‖₊ < 1 ∧ (∀ b, S.block b = none → ‖x b‖₊ ^ S.q ^ k < lev 1) ∧
      ∀ i, Box i (g₀ i) (b₀ i) (room / 2) (S.mat (S.lam i) k x * twist i (h i)) := by
    obtain ⟨l, a⟩ := u₂ x a
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall, ev₁ l, ev₂ l] at a
    exact ⟨l, fun b e => (a.1 b e).trans_le (lev_le.2 (by linarith)), fun i r j => (a.2 i r j).le.trans (lev_le.2 (by linarith))⟩
  have le {i Y} (B : Box i (g₀ i) (b₀ i) (room / 2) Y) := (A₀ i).le_of_box (r₀ i) (f i) (B.mono (by linarith [room_lt]))
  refine ⟨c, c₁, u, u₀, u₁, fun x a b => ?_, fun z r s => ⟨fun x a e => ?_, fun x m => ?_⟩⟩
  · obtain ⟨l, v, B⟩ := box a
    have k {A} := S.ser_le (A := A) l (lev_le.2 (by linarith [R.cast_nonneg (α := ℝ)])) (fun b e => (v b e).le) fun i => le (B i)
    exact ⟨k (fun i j => (filt_int ⊥ _ i j).1.2) b, fun v => k (fun i j => ((filt_int ⊥ _ i j).2 v.1 v.2).2) b⟩
  · obtain ⟨l, v, B⟩ := box a
    refine S.mem_inner.2 ⟨l, S.rest_of_lt l t (fun b => (e b).trans (lev_le.2 (by linarith [R.cast_nonneg (α := ℝ)]))) v, fun i => ?_⟩
    obtain ⟨g, b, A⟩ := exists_adapted (z i) (h i)
    have k := S.filt_le l e (S.lam i)
    rw [S.kind_lam] at k
    exact ⟨g, b, A, A.jump (mem_region_pi.1 r i) (f i) (E i x l (bd (le (B i)))).mul k (by linarith [room_pos])
      ((A₀ i).box A ((Lam.spread_comm ..).trans_le (s i)) (B i))⟩
  obtain ⟨l, rest, B⟩ := S.mem_inner.1 m.1
  choose g b A B using B
  refine u₃ x (fun i => ?_) ?_
  · grw [pow_mul, q x l rest fun i => bd ((A i).le_of_box (mem_region_pi.1 r i) (f i) ((B i).mono zero_le_one)), lev_pow]; simp
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall, ev₁ l, ev₂ l]
  exact ⟨rest, fun i => (A i).box (A₀ i) (s i) (B i)⟩

end Dieudonne

end SteinbergForms.Deform.Shell
