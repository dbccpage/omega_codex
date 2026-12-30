import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Basic
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.ThreeCircles

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MulOpposite Matrix
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H κ κ' : Type} [Leaf P] {α : Type*} {𝕜 𝕜' : Coef}
  {R R' : ℕ} {t u : ℝ} {a b : Bop K} {z : P}

namespace Jets

variable (J : Jets K P) {S : Finset P} {c : ℝ}

structure Detects (S : Finset P) (R : ℕ) (c u : ℝ) : Prop where
  mem : ∀ y ∈ S, y ∈ region P R
  le (t : ℝ) : ∀ᶠ i in σ.𝒰, ∀ 𝕜, ∀ f ∈ Sec 𝕜 (region P (R + 1)) fun _ => size t i,
    (∀ y ∈ S, ‖J.jetMap i y f‖₊ ≤ size (t - c) i) → ∀ z ∈ region P R, ‖f z‖₊ ≤ size (t - u) i

private theorem detects_of (m : ∀ y ∈ S, y ∈ region P R) {v} (p : u < v) (h : ∀ᶠ i in σ.𝒰, ∀ 𝕜, ∀ f ∈ Integral 𝕜 (region P (R + 1)),
    (∀ y ∈ S, ∀ d : Var P →₀ ℕ, d.degree < σ.N i → ‖(taylor y f).coeff d‖₊ ≤ size (-c) i) → ∀ z ∈ region P R, ‖f z‖₊ ≤ size (-v) i) :
    J.Detects S R c u := .mk m fun t => by
  filter_upwards [h, mul_size_le ℓ (neg_lt_neg p)] with i h p 𝕜 f a b z m
  obtain ⟨r, k, -, l, l'⟩ := exists_norm_near (inv_pos.2 (size_pos t i))
  have n : IsFn 𝕜 (r • f) := (isFn_const (k 𝕜)).mul a.1
  have := h 𝕜 (r • f) ⟨n, fun z y => by grw [Pi.smul_apply, nnnorm_smul, l, a.2 z y]; simp⟩ (fun y m d e => by
    obtain ⟨d, rfl⟩ := J.exists_deg i e
    refine (nnnorm_le_pi_nnnorm (J.jet i y (r • f)) d).trans ?_
    grw [J.jet_eq n, map_smul, nnnorm_smul, l, b y m]; simp [sub_eq_add_neg, size_add]) z m
  grw [sub_eq_add_neg, size_add, ← inv_mul_le_iff₀ (size_pos ..), l', ← p, ← this, Pi.smul_apply, nnnorm_smul]; exact le_of_eq (by ring)

private theorem inv_pow_le_size {n : ℕ} {i : σ} (h : u * σ.N i ≤ n) : (ℓ : ℝ≥0)⁻¹ ^ n ≤ size (-u) i := by
  rw [size_neg, inv_pow, ← NNReal.rpow_natCast]; exact inv_anti₀ (size_pos ..) (NNReal.rpow_le_rpow_of_exponent_le one_lt_ell.le h)

theorem exists_detects_near (m : z ∈ region P R) (e : R ≤ R') (u) :
    ∃ S c, J.Detects S R' c u ∧ ∀ y ∈ S, y ∈ region P R ∧ ∀ 𝕜 : Coef, 𝕜.Has z → 𝕜.Has y := by
  obtain ⟨n, l⟩ := exists_nat_gt u
  obtain ⟨C, w⟩ := Half.three_circles (region_mono e m) (inv_pos.2 (pow_pos ell_pos (R + 1)))
  obtain ⟨δ, p, S, k, h⟩ := exists_small_of_jets m (C * n)
  obtain ⟨c, b⟩ := NNReal.exists_pow_lt_of_lt_one p (inv_lt_one_of_one_lt₀ one_lt_ell)
  refine ⟨S, c, J.detects_of (fun y m => region_mono e (k y m).1) l (.of_forall fun i 𝕜 f a s => w 𝕜 _ f a fun x r => ?_), k⟩
  rw [size_pow, mul_neg]
  refine (h 𝕜 (σ.N i) f (Integral_anti (region_mono (by omega)) a) (fun y m d e => ?_) x (disc_subset_of_region m r)).trans (inv_pow_le_size (by simp))
  grw [s y m d e, ← b, size_neg, size_natCast, pow_mul, inv_pow, inv_pow]

theorem exists_detects (R u) : ∃ S c, J.Detects S R c u := by
  obtain e | ⟨z, m⟩ := (region P R).eq_empty_or_nonempty
  · exact ⟨∅, 0, by simp, by simp [e]⟩
  · obtain ⟨S, c, h, -⟩ := J.exists_detects_near m le_rfl u; exact ⟨S, c, h⟩

theorem detects_point (m : z ∈ region P R) : ∃ c > (0 : ℝ), ∀ u ∈ Set.Ioc (0 : ℝ) 1, J.Detects {z} R u (c * u) := by
  obtain ⟨C, h⟩ := small_of_taylor m
  obtain ⟨c, p, l⟩ := exists_pos_mul_lt one_pos (3 * C : ℝ)
  refine ⟨c, p, fun u ⟨q, k⟩ => J.detects_of (by simpa) (v := 2 * (c * u)) (by nlinarith) ?_⟩
  have := mul_pos p q
  filter_upwards [eventually_mul_lt_exponent (s := 2 * (c * u)) (t := 5 / 2 * (c * u)) (by linarith),
    eventually_exponent_lt_mul (s := 5 / 2 * (c * u)) (t := 3 * (c * u)) (by linarith) (by linarith)] with i a b 𝕜 f n s y m
  generalize expo _ i = e at a b
  have b : (C * e : ℕ) ≤ u * σ.N i := by push_cast; grw [b, ← mul_assoc]; gcongr; nlinarith
  refine (h 𝕜 e f n (fun d r => (s z (by simp) d (r.trans_le ?_)).trans ?_) y m).trans (inv_pow_le_size a.le)
  · exact_mod_cast b.trans (mul_le_of_le_one_left (by positivity) k)
  · rw [size_neg, inv_pow]; refine inv_anti₀ (pow_pos ell_pos _) ?_
    rw [← NNReal.rpow_natCast]; exact NNReal.rpow_le_rpow_of_exponent_le one_lt_ell.le b

theorem jetMap_mem {f : P → Cl} (h : IsFn 𝕜 f) (k : 𝕜.Has z) (i u) : J.jetMap i z f u ∈ 𝕜 := by rw [J.jetMap_eq h]; exact h.coeff_mem k _

variable {J} {M : σ → Submodule 𝕜.int (κ → P → Cl)} {s : κ → P → Bop K} {k : κ}

private theorem sec_of_span {Λ : Set (κ → P → Cl)} {f Y ρ} (m : f ∈ Submodule.span 𝕜.int Λ) (h : ∀ f ∈ Λ, f k ∈ Sec 𝕜 Y ρ) : f k ∈ Sec 𝕜 Y ρ :=
  (Submodule.span_le (p := (Sec 𝕜 Y ρ).comap (LinearMap.proj (φ := fun _ : κ => P → Cl) k))).2 h m

set_option maxHeartbeats 400000 in
theorem Lies.small (h : J.Lies (M ·) s) (n : ∀ᶠ i in σ.𝒰, ∀ f ∈ M i, ∀ k, IsFn 𝕜 (f k)) (C : J.Detects S R c u)
    (b : ∀ᶠ i in σ.𝒰, ∀ f ∈ M i, ∀ z ∈ region P (R + 1), ‖f k z‖₊ ≤ size t i) (l : ∀ y ∈ S, ‖s k y‖ ≤ (ℓ : ℝ) ^ (t - c)) :
    J.Lies (fun i => {f ∈ M i | ∀ z ∈ region P R, ‖f k z‖₊ ≤ size (t - u) i}) s := fun A q o w => by
  obtain ⟨𝕜', e, hS, hA⟩ := ((eventually_ge_atTop 𝕜).and ((S.eventually_all.2 fun y _ => Coef.eventually_has y).and
    (A.eventually_all.2 fun p m => (Coef.eventually_has p.2).and (o p m).eventually_coef))).exists
  obtain ⟨_, x, d⟩ := exists_descends P 𝕜 𝕜'
  let φ (i : σ) : (κ → P → Cl) →ₗ[Cl] J.Idx i → Cl := ∑ p ∈ A, (q p i).mulVecLin ∘ₗ J.jetMap i p.2 ∘ₗ .proj p.1
  have hφ (i f) : φ i f = ∑ p ∈ A, q p i *ᵥ J.jetMap i p.2 (f p.1) := by simp [φ]
  obtain ⟨q', D, o', r⟩ := exists_ordinary (fun i => .span 𝕜'.int (M i)) S (fun y i => J.jetMap i y ∘ₗ .proj k) φ (t := t - c) (C := ∑ j, ‖x j‖₊) <| by
    filter_upwards [n, b, C.le t, w, A.eventually_all.2 fun p m => (hA p m).2] with i n b c w hq
    refine ⟨size t i * size (Fintype.card (Var P) * (↑(R + 1) + 1)) i, fun f m => ?_⟩
    have g {k Y ρ} (h : ∀ f ∈ M i, ∀ z ∈ Y, ‖f k z‖₊ ≤ ρ z) : f k ∈ Sec 𝕜' Y ρ := sec_of_span m fun f m => ⟨(n f m k).mono e, h f m⟩
    have a (k) : IsFn 𝕜' (f k) := (g (Y := ∅) (ρ := 0) (by simp)).1
    refine ⟨fun y m => ⟨J.jetMap_mem (a k) (hS y m) i, ?_⟩, fun u => ?_, fun h => ?_⟩
    · simpa [J.jetMap_eq (a k)] using J.jet_le (i := i) (g b) (region_mono R.le_succ (C.mem y m))
    · rw [hφ, Finset.sum_apply]; exact sum_mem fun p m => Entries.mulVec (hq p m) (J.jetMap_mem (a _) (hA p m).1 i) u
    have := c _ _ (g b) h
    obtain ⟨v, m', rfl⟩ := d.of_span m
    grw [map_sum, nnnorm_sum_le]; gcongr with j
    rw [map_smul, nnnorm_smul, hφ]; simp only [J.jetMap_eq (n _ (m' j) _)]
    exact mul_le_of_le_one_right' (w _ ⟨_, ⟨m' j, fun z r => d.le (f := (v · k)) (fun j => n _ (m' j) k) (fun y c => by simpa using this y (c.mem r)) j⟩, rfl⟩)
  have a := (Spanned.comp h (Sum.elim id (k, ·)) (.of_forall fun _ _ => Set.mem_image_of_mem (· ∘ Sum.elim id (k, ·)))).size_le
    (A := A.disjSum S) (q := Sum.elim q fun y i => -q' y i) (t := 0) (by rintro (p | y) m; exacts [o p (by simpa using m), (o' y).neg]) D <| by
      filter_upwards [r, n] with i r n; rintro _ ⟨_, ⟨f, m, rfl⟩, rfl⟩
      simpa [hφ, J.jetMap_eq (n f m _), neg_mulVec, sub_eq_add_neg] using r.2 f (Submodule.subset_span m)
  have b : ‖∑ y ∈ S, ordOp K J.chart (q' y) * s k y‖ ≤ 1 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun y m => by
    have : ‖ordOp K J.chart (q' y)‖ ≤ (ℓ : ℝ) ^ (-(t - c)) :=
      norm_ordOp_le_of_mul _ (by positivity) (D * ℓ) (r.mono fun i r u v => by rw [← coe_size_eq_pow]; exact r.1 y u v)
    grw [norm_mul_le, this, l y m, ← Real.rpow_add ell_pos_real]; simp
  rw [Real.rpow_zero] at a
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)

theorem Bdd.small {s} (h : J.Bdd (R + 1) t s) (C : J.Detects S R c u) (l : ∀ y ∈ S, ‖s y‖ ≤ (ℓ : ℝ) ^ (t - c)) : J.Bdd R (t - u) s := by
  have := Lies.small (M := fun i => (Sec ⊥ (region P (R + 1)) fun _ => size t i).comap (.proj ())) (k := ())
    ((In.lies h).mono (.of_forall fun _ => Set.forall_mem_image.2 fun _ m => m)) (.of_forall fun _ _ m _ => m.1) C (.of_forall fun _ _ m => m.2) l
  exact (this.apply ()).mono (.of_forall fun _ => Set.forall_mem_image.2 fun _ m => ⟨m.1.1, m.2⟩)

variable (J) in
theorem exists_jets (m : z ∈ region P R) (u : ℝ) : ∃ (S : Finset P) (c : ℝ), (∀ y ∈ S, y ∈ region P R ∧ ∀ 𝕜 : Coef, 𝕜.Has z → 𝕜.Has y) ∧
    ∀ s t, J.Bdd (R + 1) t s → (∀ y ∈ S, ‖s y‖ ≤ (ℓ : ℝ) ^ (t - c)) → J.Bdd R (t - u) s :=
  let ⟨S, c, C, k⟩ := J.exists_detects_near m le_rfl u; ⟨S, c, k, fun _ _ h => h.small C⟩

variable (J) in
theorem three_circles (m : z ∈ region P R) : ∃ c > (0 : ℝ), ∀ s t, ∀ u ∈ Set.Icc (0 : ℝ) 1,
    J.Bdd (R + 1) t s → ‖s z‖ ≤ (ℓ : ℝ) ^ (t - u) → J.Bdd R (t - c * u) s := by
  obtain ⟨c, p, C⟩ := J.detects_point m
  refine ⟨c, p, fun s t u k h l => ?_⟩
  obtain rfl | q := k.1.eq_or_lt
  exacts [h.mono R.le_succ (by simp), h.small (C u ⟨q, k.2⟩) (by simpa)]

theorem apply_eq_zero_of_bdd {s} (m : z ∈ region P R) (h : ∀ t, J.Bdd R t s) : s z = 0 :=
  eq_zero_of_forall_rpow fun t => ((h (t - _)).norm_le m).trans_eq (by rw [sub_add_cancel])

theorem eq_zero_of_bdd {s : J.Fun} (m : z ∈ region P R) (h : ∀ t, J.Bdd R t s) : s = 0 := Fun.ext fun y =>
  apply_eq_zero_of_bdd (J := J) (level_le.1 (le_sup_right (a := R))) fun t => by
    obtain ⟨u, b⟩ := s.exists_bdd (R ⊔ level y + 1)
    obtain ⟨S, c, C, k⟩ := J.exists_detects_near m (le_sup_left (b := level y)) (u - t)
    simpa using b.small C fun x m => by rw [apply_eq_zero_of_bdd (k x m).1 h, norm_zero]; positivity

private theorem Lies.inter_one {τ : σ → P → ℝ≥0} (h : J.Lies (M ·) s) (n : ∀ᶠ i in σ.𝒰, ∀ f ∈ M i, ∀ k, IsFn 𝕜 (f k))
    (b : ∀ᶠ i in σ.𝒰, ∀ z ∈ region P (R + 1), τ i z ≤ size c i ∧ ∀ f ∈ M i, ‖f k z‖₊ ≤ size c i) (l : J.In (fun i => Sec 𝕜 (region P (R + 1)) (τ i)) (s k)) (t) :
    J.Lies (fun i => {f ∈ M i | f k ∈ Sec 𝕜 (region P R) fun z => τ i z ⊔ size t i}) s := by
  let π (j : Option κ) : (Option κ → P → Cl) →ₗ[𝕜.int] P → Cl := .proj j
  let N (i : σ) : Submodule 𝕜.int (Option κ → P → Cl) := (M i).comap (LinearMap.funLeft 𝕜.int _ some) ⊓
    (Sec 𝕜 (region P (R + 1)) (τ i)).comap (π none - π (some k))
  have x : J.Lies (κ := Option κ) (N ·) (s ∘ (Option.elim · k id)) :=
    (h.comp _).mono (.of_forall fun i => by rintro _ ⟨f, m, rfl⟩; exact ⟨m, by simp [π]⟩)
  let Λ (j : Option κ) (i : σ) : Set (P → Cl) := j.elim (Sec 𝕜 (region P (R + 1)) (τ i)) fun _ => {0}
  have y : J.Lies (κ := Option κ) (N ·) (Option.elim · (s k) 0) := by
    refine (Lies.pi (Λ := Λ) (Option.rec l fun _ => Spanned.zero) (by rintro (_ | _) <;> simp [Λ])).mono (.of_forall fun i f m => ⟨?_, ?_⟩)
    · exact show f ∘ some ∈ M i from (funext fun j => m (some j) : f ∘ some = 0) ▸ zero_mem _
    · simpa [π, Λ, show f (some k) = 0 from m (some k)] using m none
  obtain ⟨S, d, C⟩ := J.exists_detects R (c - t)
  have w : J.Lies (κ := Option κ) (N ·) (Option.elim · 0 s) := by unfold Lies; convert Spanned.sub x y using 1; ext1 ⟨_ | _, _⟩ <;> simp
  have := w.small (k := none) (t := c) (n.mono fun i n f m => by rintro (_ | j); exacts [by simpa [π] using m.2.1.add (n _ m.1 k), n _ m.1 j]) C
    (b.mono fun i b f m z r => by
      simpa [π] using (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ((m.2.2 z r).trans (b z r).1) ((b z r).2 _ m.1)))
    fun _ _ => norm_zero.trans_le (by positivity)
  refine (this.comp some).mono (n.mono fun i n => Set.forall_mem_image.2 fun f m => ⟨m.1.1, n _ m.1.1 k, fun z r => ?_⟩)
  simpa [π] using (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le_max ((nnnorm_neg _).trans_le (m.1.2.2 z (region_mono R.le_succ r))) (m.2 z r))

theorem Lies.inter (h : J.Lies (M ·) s) (n : ∀ᶠ i in σ.𝒰, ∀ f ∈ M i, ∀ k, IsFn 𝕜 (f k)) (E : Finset α) (k : α → κ) (R : α → ℕ) (τ : α → σ → P → ℝ≥0) (t : α → ℝ)
    (b : ∀ e ∈ E, ∃ c, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P (R e + 1), τ e i z ≤ size c i ∧ ∀ f ∈ M i, ‖f (k e) z‖₊ ≤ size c i)
    (l : ∀ e ∈ E, J.In (fun i => Sec 𝕜 (region P (R e + 1)) (τ e i)) (s (k e))) :
    J.Lies (fun i => {f ∈ M i | ∀ e ∈ E, f (k e) ∈ Sec 𝕜 (region P (R e)) fun z => τ e i z ⊔ size (t e) i}) s := by
  induction E using Finset.cons_induction generalizing M with
  | empty => simpa using h
  | cons e E _ ih =>
    simp only [Finset.forall_mem_cons] at b l ⊢
    obtain ⟨⟨c, a⟩, b⟩ := b
    exact (ih (M := fun i => M i ⊓ (Sec 𝕜 (region P (R e)) fun z => τ e i z ⊔ size (t e) i).comap (.proj (k e))) (h.inter_one n a l.1 _)
      (n.mono fun _ n f m => n f m.1) (fun e m => (b e m).imp fun _ b => b.mono fun _ b z r => (b z r).imp_right fun b f m => b f m.1) l.2).mono
      (.of_forall fun _ _ m => ⟨m.1.1, m.1.2, m.2⟩)

theorem Fun.isIn (s : J.Fun) (E : Finset α) {R : α → ℕ} {t : α → ℝ} (h : ∀ e ∈ E, J.Bdd (R e + 1) (t e) s) :
    J.In (fun i => {f | IsFn ⊥ f ∧ ∀ e ∈ E, f ∈ Sec ⊥ (region P (R e)) fun _ => size (t e) i}) s := by
  obtain ⟨c, b⟩ := s.exists_bdd (E.sup R + 1)
  have := Lies.inter (M := fun i => (Sec ⊥ (region P (E.sup R + 1)) fun _ => size c i).comap (.proj ()))
    ((In.lies b).mono (.of_forall fun _ => Set.forall_mem_image.2 fun _ m => m)) (.of_forall fun _ _ m _ => m.1) E (fun _ => ()) R (fun e i _ => size (t e) i) t
    (fun e m => ⟨t e ⊔ c, .of_forall fun i z r => ⟨by simp, fun f k => (k.2 z (region_mono (by simpa using E.le_sup m) r)).trans (by simp)⟩⟩) h
  exact (this.apply ()).mono (.of_forall fun _ => Set.forall_mem_image.2 fun _ m => ⟨m.1.1, by simpa using m.2⟩)

end Jets

end SteinbergRankThree.Lam
