import Gln.GaussianModel.SteinbergForms.Theta.Adic.Family

noncomputable section
namespace SteinbergForms.Theta.Polarised
open Filter Topology Maass Abelian Matrix MvPowerSeries
open SteinbergRankThree.Half (Cl)
open Fintype (card)
open scoped ComplexOrder

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} (y : Polarised A) {H : Matrix ι ι ℂ} {C ν : ℝ}
  {f s : V → MvPowerSeries ι Qbar} {a : V}

theorem square_mem (h : H.IsHermitian) {j : ℕ} (m : f ∈ y.Sec (j • H)) (n : s ∈ y.Sec H) (e) : (fun a => square (-j) e (f a) (s a)) ∈ y.Sec (H + j • H) := by
  classical
  obtain ⟨P, p⟩ := mulVec_injective_iff_isUnit.1 y.injective
  have inv (P : (Matrix ι ι Qbar)ˣ) z : P.1.map toC *ᵥ P⁻¹.1.map toC *ᵥ z = z := by rw [mulVec_mulVec, ← Matrix.map_mul, P.mul_inv]; simp
  let T := (P⁻¹.1.map toC).mulVecLin.restrictScalars ℝ
  let B : Torus V ι := { A with
    emb := T.restrictScalars ℚ ∘ₗ A.emb
    span_eq := by
      rw [LinearMap.coe_comp, Set.range_comp, LinearMap.coe_restrictScalars, Submodule.span_image, A.span_eq, Submodule.map_top]
      exact LinearMap.range_eq_top.2 fun z => ⟨_, inv P⁻¹ z⟩ }
  let φ : B.Hom A := ⟨.id, y.frame, fun _ => p ▸ (inv P _).symm⟩
  let ψ : A.Hom B := ⟨.id, P⁻¹.1, fun _ => rfl⟩
  obtain ⟨f, m, rfl⟩ := m
  obtain ⟨s, n, rfl⟩ := n
  have c : φ.cls (j • H) = j • φ.cls H := by simp only [Torus.Hom.cls, Matrix.mul_smul, Matrix.smul_mul]
  have h : (φ.cls H).IsHermitian := isHermitian_conjTranspose_mul_mul _ h
  have k := ψ.pull_mem_Θ (Λ := y.Λ) (fun _ => id) <| B.slice_mem_Θ (Λ := y.Λ) h (c ▸ h.smul (.all j)) (φ.pull_mem_Θ (fun _ => id) n) (φ.pull_mem_Θ (fun _ => id) m)
    (P := (-j : Qbar) • 1) (Q := (1 : Qbar) • 1) (by rw [c, smul_one_eq_diagonal, one_smul, diagonal_map (map_zero _)]; ext; simp [-nsmul_eq_mul]; simp [mul_comm]) e
  rw [← along_eq, ← along_eq] at k
  have t X : ψ.cls (φ.cls X) = X := by
    simp only [Torus.Hom.cls, mul_assoc, φ, ψ, ← p, ← Matrix.map_mul, P.mul_inv]; simp only [← mul_assoc, ← conjTranspose_mul, ← Matrix.map_mul, P.mul_inv]; simp
  rw [show φ.cls H + φ.cls (j • H) = φ.cls (H + j • H) by simp only [Torus.Hom.cls, mul_add, add_mul], t] at k
  refine ⟨_, k, funext fun a => ?_⟩
  change y.pull (ψ.pull _ a) = _
  simp only [Torus.Hom.pull_apply]
  rw [pull, ← Abelian.Germ.comp_pull, Abelian.Germ.ofMatrix_comp, show ψ.mat * y.frame = 1 from p ▸ P.inv_mul, Abelian.Germ.ofMatrix_one, Abelian.Germ.id_pull]; rfl

variable [A.Algebraic]

theorem exists_jet_of_deep (h : A.Ample y.Λ H) (m : f ∈ y.Sec H) {Z : ℝ} (n : f a ∉ above y.weight Z)
    (deep : ∀ (d : ι →₀ ℕ) k, Finsupp.weight y.weight d < Z → d k * y.weight k < ν → coeff d (f a) = 0) (t) : ∃ F ∈ y.Sec (H + H), F a - t ∈ above y.weight ν := by
  let _ : LinearOrder ι := .lift' _ (Fintype.equivFin ι).injective
  let key (d : ι →₀ ℕ) := toLex (Finsupp.weight y.weight d, toLex d)
  have add d e : key (d + e) = key d + key e := by simp only [key, map_add]; rfl
  have mono : StrictMono key := fun d e l => Prod.Lex.toLex_lt_toLex'.2 ⟨weight_mono y.weight_pos l.le, fun _ => (Finsupp.toLex_monotone l.le).lt_of_ne l.ne⟩
  obtain ⟨β, ⟨l, nz⟩, min⟩ := Set.exists_min_image _ key ((finite_weight_lt y.weight_pos Z).inter_of_left {d | coeff d (f a) ≠ 0}) (by_contra fun e => n fun d l => by_contra fun z => e ⟨d, l, z⟩)
  have zero {d} (k : key d < key β) : coeff d (f a) = 0 := by_contra fun n => (min d ⟨(Prod.Lex.toLex_lt_toLex'.1 k).1.trans_lt l, n⟩).not_gt k
  obtain ⟨s, sec, u⟩ := A.exists_Θ_unit h.1 h.even {a}
  let F d := (constantCoeff (y.pull (s a)) * (binom d (β - d) * coeff β (f a)))⁻¹ • fun b => square (-(1 : ℕ)) (β - d) (f b) (y.pull (s b))
  let S := (finite_weight_lt y.weight_pos ν).toFinset
  have sub {d} (m : d ∈ S) : d + (β - d) = β := add_tsub_cancel_of_le fun k => not_lt.1 fun b => nz (deep β k l (by
    have := y.weight_pos k; grw [b.le, le_weight y.weight_pos]; simpa [S] using m))
  obtain ⟨c, -, e⟩ := exists_triangular key S (s := fun d e => coeff e (F d a)) (t := (coeff · t)) (fun _ => ⊤)
    (fun d m => by
      simp only [F, Pi.smul_apply, coeff_smul]
      rw [coeff_square_leading _ fun _ l => zero (mono (sub m ▸ l)), sub m]
      exact inv_mul_cancel₀ (by simpa [pull, binom, Finset.prod_eq_zero_iff, Nat.choose_eq_zero_iff] using ⟨u a (by simp), nz⟩))
    (fun d m e _ n l => by
      have k := add_lt_add_left (l.lt_of_ne fun h => n congr(ofLex (ofLex $h).2)) (key (β - d))
      rw [← add, ← add, sub m] at k
      simp only [F, Pi.smul_apply, coeff_smul]
      rw [coeff_square_leading _ fun _ l => zero ((mono l).trans k), zero k]; simp) (by simp) (by simp)
  refine ⟨∑ d ∈ S, c d • F d, sum_mem fun d _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_), fun d l => ?_⟩
  · simpa only [one_nsmul] using! y.square_mem (j := 1) h.1.1 (by rwa [one_nsmul]) ⟨s, sec, rfl⟩ (β - d)
  simpa only [map_sub, Finset.sum_apply, map_sum, Pi.smul_apply, coeff_smul, sub_eq_zero] using e d (by simpa [S])

variable [Nonempty ι]

variable (ι) in
def liftableJetThickness (C : ℝ) : ℝ := (8 * card ι * C * (64 * radius ι C + 2) ^ (card ι - 1))⁻¹

theorem liftableJetThickness_pos (h : 0 < C) : 0 < liftableJetThickness ι C := by unfold liftableJetThickness radius; positivity

variable {y}

theorem Round.eventually_jet (r : y.Round C) {σ : Scale} {H : σ → Matrix ι ι ℂ} (h : Classes A y.Λ y.pol H) (a) :
    ∀ᶠ i in σ.𝒰, ∀ t, ∃ F ∈ y.Sec (H i + H i), F a - t ∈ above y.weight (liftableJetThickness ι C * σ.N i) := by
  classical
  obtain ⟨W, w⟩ := Finite.exists_le y.weight
  have C0 := r.pos
  have c0 := liftableJetThickness_pos (ι := ι) C0
  have R0 : 0 < radius ι C := by unfold radius; positivity
  have W0 := (y.weight_pos (Classical.arbitrary ι)).trans_le (w _)
  filter_upwards [h.ample y.posDef, h.eventually_le (w := 2) y.posDef.1 (by simpa [two_smul] using y.posDef),
    (h.tendsto_finrank y.posDef).eventually_const_le (half_lt_self (A.vol_pos y.posDef)), σ.tendsto_cast.eventually_ge_atTop W,
    (σ.tendsto_cast.const_mul_atTop c0).eventually_ge_atTop W] with i amp le dim big big'
  have N : (0 : ℝ) < σ.N i := mod_cast σ.N_pos i
  let Z := (64 * radius ι C + 1) * σ.N i
  let S (k : ι) := {d ∈ (finite_weight_lt y.weight_pos Z).toFinset | d k * y.weight k < liftableJetThickness ι C * σ.N i}
  let T : A.Θ y.Λ (H i) →ₗ[Qbar] (Σ k, S k) → Qbar := .pi fun d => coeff d.2.1 ∘ₗ y.pull.toLinearMap ∘ₗ .proj a ∘ₗ Submodule.subtype _
  have := A.finite_Θ amp.1 amp.even
  have P : 0 < ∏ i, y.weight i := Finset.prod_pos fun i _ => y.weight_pos i
  obtain ⟨F, z, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <| LinearMap.ker_ne_bot_of_finrank_lt (f := T) <| by
    have c k := card_mul_prod_le (Z := Z) (δ := liftableJetThickness ι C * σ.N i) y.weight_pos w (by positivity) (by positivity) (S k) k (· k * y.weight k)
      (fun d m => by simp [S] at m; exact ⟨m.1.le, mul_nonneg (by simp) (y.weight_pos k).le, m.2.le⟩) fun _ _ _ => add_comm ..
    rw [Module.finrank_pi, Fintype.card_sigma, ← Nat.cast_lt (α := ℝ), ← mul_lt_mul_iff_left₀ P, Nat.cast_sum, Finset.sum_mul]
    simp only [Fintype.card_coe]
    calc _ ≤ ∑ _ : ι, 2 * (liftableJetThickness ι C * σ.N i) * ((64 * radius ι C + 2) * σ.N i) ^ (card ι - 1) :=
          Finset.sum_le_sum fun k _ => (c k).trans (by gcongr ?_ * ?_ ^ _ <;> linarith)
      _ = 1 / (4 * C) * σ.N i ^ card ι := by simp only [← mul_pow_sub_one Fintype.card_ne_zero (σ.N i : ℝ), mul_pow, liftableJetThickness, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field
      _ < y.size / 2 * σ.N i ^ card ι := by gcongr 1; field_simp; linarith [r.le_size]
      _ ≤ _ := by grw [size, mul_div_right_comm, dim]; exact le_of_eq (by field)
  refine y.exists_jet_of_deep (Z := Z) amp ⟨F, F.2, rfl⟩ (fun k => n (Subtype.ext ?_)) fun d k l m => congrFun z ⟨k, d, by simpa [S] using ⟨l, m⟩⟩
  refine r.covers.eq_zero (ν := Z) (by positivity) le F.2 (by linarith) a fun b m => ?_
  obtain ⟨t, e⟩ := exists_smul_jet amp.rational (Λ := y.Λ) (a := a) (b := a + b) (by simpa)
  exact e _ F.2 ▸ Submodule.smul_mem _ t (y.pull_mem_above.1 k)

variable (y) in
def Lifts (C : ℝ) : Prop := ∀ [SteinbergRankThree.Datum] {σ : Scale} {num : Qbar →+* Cl} {ν w : ℝ} {H : σ → Matrix ι ι ℂ}, 0 < ν → C * ν < w → Classes A y.Λ (w • y.pol) H →
  ∀ (a : V) {κ : σ → Type} {t : ∀ i, κ i → MvPowerSeries ι Qbar}, Mild num t → ∃ s, y.Sections num H s ∧ ∀ᶠ i in σ.𝒰, ∀ u, s i u a - t i u ∈ above y.weight (ν * σ.N i)

omit [Nonempty ι] in
theorem exists_leading [SteinbergRankThree.Datum] (σ : Scale) (num) (h : A.Ample y.Λ H) {n : ℝ} (n0 : 0 < n) (w : ∀ i, y.weight i ≤ n) (v : 0 < ν)
    (onto : ∀ t, ∃ F ∈ y.Sec H, F a - t ∈ above y.weight ((2 * card ι + 1) * n)) : ∃ p : σ → (ι →₀ ℕ) → V → MvPowerSeries ι Qbar,
    y.Sections num (fun i => ⌈ν / n * σ.N i⌉₊ • H) p ∧ ∀ᶠ B : SteinbergRankThree.Half.Coef × ℕ in atTop, ∀ i d, Finsupp.weight y.weight d < ν * σ.N i →
      p i d a - monomial d 1 ∈ above y.weight (Finsupp.weight y.weight d + n) ∧ p i d a ∈ grows num B.1 ((B.2 : ℝ) • y.weight) (-(B.2 * Finsupp.weight y.weight d)) := by
  classical
  have pos := y.weight_pos
  let B : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => ⌈n / y.weight i⌉₊
  choose F m near using fun d => onto (monomial d 1)
  have conv d b : Converges num (F d b) := let ⟨_, m, e⟩ := m d; e ▸ (converges_jet num h m b).pull (.ofMatrix _)
  replace near {d} (l : d ≤ B) : F d a - monomial d 1 ∈ above y.weight (Finsupp.weight y.weight d + n) := above_anti (by
    have := Finset.univ.sum_le_card_nsmul (fun i => B i * y.weight i) (2 * n) fun i _ => by
      have := pos i; change (⌈n / y.weight i⌉₊ : ℝ) * y.weight i ≤ _; grw [Nat.ceil_lt_add_one (by positivity)]; field_simp; linarith [w i]
    grw [weight_mono pos l, weight_eq, this]; simp; linarith) (near d)
  refine ⟨fun i d => ∏ k ∈ .range ⌈ν / n * σ.N i⌉₊, F ((d - k • B) ⊓ B), ⟨.of_forall fun i d => ?_, fun b => ?_⟩, ?_⟩
  · induction ⌈ν / n * σ.N i⌉₊ with
    | zero => exact ⟨1, by simpa using one_mem_Θ, map_one (y.pull.compLeft V)⟩
    | succ k ih => rw [Finset.prod_range_succ, succ_nsmul]; exact y.mul_mem_sec ih (m _)
  · refine .prod (Set.finite_Iic B) (fun d _ => conv d b) (ν / n + 1) (.of_forall fun i d =>
      ⟨(Multiset.range ⌈ν / n * σ.N i⌉₊).map fun k => (d - k • B) ⊓ B, by simp, ?_, by rw [Finset.prod_apply, Multiset.map_map]; rfl⟩)
    grw [Multiset.card_map, Multiset.card_range, Nat.ceil_lt_add_one (by positivity), add_one_mul]; gcongr; exact mod_cast σ.N_pos i
  filter_upwards [(Set.finite_Iic B).eventually_all.2 fun d l => ((conv d a).sub (.monomial d 1)).eventually_small (m := Finsupp.weight y.weight d) pos
    (fun e k => near l e (by linarith)) 0] with T small i d l
  have key (m : ℕ) : let p := ∏ k ∈ .range m, F ((d - k • B) ⊓ B) a; let e := d ⊓ m • B
      p - monomial e 1 ∈ above y.weight (Finsupp.weight y.weight e + n) ∧ p ∈ grows num T.1 ((T.2 : ℝ) • y.weight) (-(T.2 * Finsupp.weight y.weight e)) := by
    induction m with
    | zero => simpa [show d ⊓ 0 = 0 from inf_bot_eq d] using grows_one
    | succ k ih =>
      rw [Finset.prod_range_succ, show d ⊓ (k + 1) • B = d ⊓ k • B + (d - k • B) ⊓ B by ext; simp [add_mul]; omega]
      have l : (d - k • B) ⊓ B ≤ B := inf_le_right
      generalize (d - k • B) ⊓ B = b at l
      have s : F b a ∈ above y.weight (Finsupp.weight y.weight b) := by simpa using add_mem (above_anti (by linarith) (near l)) (monomial_above b 1)
      constructor
      · convert add_mem (above_anti (ν := Finsupp.weight y.weight (d ⊓ k • B + b) + n) (by rw [map_add]; linarith) (mul_mem_above ih.1 s))
          (above_anti (by rw [map_add]; linarith) (mul_mem_above (monomial_above (d ⊓ k • B) 1) (near l))) using 1
        simp [sub_mul, mul_sub, monomial_mul_monomial]
      exact grows_mono (grows_mul ih.2 (sub_add_cancel (F b a) _ ▸ add_mem (small b l) (grows_monomial (by simpa using disc_one)))) (by rw [map_add]; linarith)
  have : d ≤ ⌈ν / n * σ.N i⌉₊ • B := fun k => by
    have := pos k
    change d k ≤ ⌈ν / n * σ.N i⌉₊ * ⌈n / y.weight k⌉₊; rify; grw [← Nat.le_ceil, ← Nat.le_ceil]; field_simp; exact (le_weight pos d k).trans l.le
  simpa only [inf_of_le_left this, Finset.prod_apply] using key ⌈ν / n * σ.N i⌉₊

theorem Round.lifts (r : y.Round C) : y.Lifts (4 * (2 * card ι + 1) / liftableJetThickness ι C) := by
  intro _ σ num ν w H v big h a κ t mild
  have c0 := liftableJetThickness_pos (ι := ι) r.pos
  obtain ⟨X, x⟩ := exists_classes A y.Λ σ y.real
  obtain ⟨j, onto, amp, le, wide⟩ := ((r.eventually_jet x a).and <| (x.ample y.posDef).and <|
    (x.eventually_le (w := 2) y.posDef.1 (by simpa [two_smul] using y.posDef)).and <| eventually_all.2 fun k =>
    ((σ.tendsto_cast.const_mul_atTop c0).atTop_div_const (show (0 : ℝ) < 2 * card ι + 1 by positivity)).eventually_ge_atTop (y.weight k)).exists
  have N := σ.N_pos j
  set n := liftableJetThickness ι C * σ.N j / (2 * card ι + 1) with en
  have n0 : 0 < n := by positivity
  obtain ⟨p, P, lead⟩ := exists_leading (a := a) σ num (amp.add amp) n0 wide v (by rwa [en, mul_div_cancel₀ _ (by positivity)])
  have c : Classes A y.Λ ((ν / n) • (X j + X j)) fun i : σ => ⌈ν / n * σ.N i⌉₊ • (X j + X j) :=
    ⟨.of_forall fun _ => nsmul_mem (by exact ⟨(amp.add amp).1.1, (amp.add amp).2⟩) _,
      (((tendsto_nat_ceil_mul_div_atTop (a := ν / n) (by positivity)).comp σ.tendsto_cast).smul_const _).congr fun _ => by dsimp only [Function.comp]; module⟩
  obtain ⟨u, U, inv⟩ := (h.sub c).exists_invertible (by
    convert (y.posDef.smul (sub_pos.2 big)).add_posSemidef (le.smul (show 0 ≤ 2 * (ν / n) by positivity)) using 1
    rw [en]; match_scalars <;> field) num (Set.finite_singleton a)
  obtain ⟨z, m, inv⟩ := inv a rfl
  obtain ⟨⟨𝕜, D⟩, g⟩ := ((m.comp fun _ _ => ()).mul mild).exists
  obtain ⟨B, lead, l⟩ := (lead.and (eventually_all.2 fun k => eventually_large 𝕜 (D / y.weight k))).exists
  let S (i : σ) := (finite_weight_lt y.weight_pos (ν * σ.N i)).toFinset
  have mem {i d} : d ∈ S i ↔ Finsupp.weight y.weight d < ν * σ.N i := Set.Finite.mem_toFinset _
  obtain ⟨c, k⟩ := Filter.skolem.1 <| g.mono fun i g => Classical.skolem.1 fun k : κ i =>
    exists_triangular (Finsupp.weight y.weight) (S i) (s := fun d e => coeff e (p i d a)) (t := (coeff · (z i * t i k)))
      (fun d => disc num B.1 (D * σ.N i + Finsupp.weight ((B.2 : ℝ) • y.weight) d))
      (fun d m => by simpa [sub_eq_zero] using (lead i d (mem.1 m)).1 d (by linarith))
      (fun d m e _ ne l => by simpa [coeff_monomial_ne ne] using (lead i d (mem.1 m)).1 e (by linarith))
      (fun d m e c k => disc_mono (disc_mul k ((lead i d (mem.1 m)).2 e)) (by simp only [weight_smul]; linarith))
      (grows_mono (g k) le_rfl (fun k => (div_le_iff₀ (y.weight_pos k)).1 (l k).2) (l (Classical.arbitrary ι)).1)
  have T := (U.comp fun _ _ => ()).mul <| ((P.comp fun i (q : κ i × (ι →₀ ℕ)) => q.2).smul (𝕜 := B.1) (C := D + B.2 * ν)
    (c := fun i q => (S i : Set _).indicator (c i q.1) q.2) (k.mono fun i k q => by
      by_cases m : q.2 ∈ S i <;> simp only [Set.indicator, Finset.mem_coe, m, ↓reduceIte, zero_mem]
      exact disc_mono ((k _).1 _) (by grw [weight_smul, mem.1 m]; linarith))).sum (fun i (_ : κ i) => S i) fun _ k d => (k, d)
  simp only [sub_add_cancel] at T
  refine ⟨_, T, ?_⟩
  filter_upwards [k, inv] with i k inv q
  convert mul_above y.weight_pos (u i a) (f := ∑ d ∈ S i, c i q d • p i d a - z i * t i q) fun d l => by simpa [sub_eq_zero] using (k q).2 d (mem.2 l)
  rw [mul_sub, ← mul_assoc, mul_comm _ (z i), inv]; simp +contextual

end SteinbergForms.Theta.Polarised
