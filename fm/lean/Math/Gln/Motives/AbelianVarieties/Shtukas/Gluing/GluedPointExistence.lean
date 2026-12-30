import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Pairs

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Gluing
open Filter TensorProduct Theta MeasureTheory Finset

theorem one_le_height' {m : ℕ} (x : Fin m → Qbar) : 1 ≤ height x := by
  refine le_add_of_nonneg_right (sum_nonneg fun k _ => Real.log_nonneg ?_)
  unfold NumberField.absMulHeight₁
  split_ifs
  exacts [Real.one_le_rpow (@Height.one_le_mulHeight₁ _ _ (_) _) (by positivity), le_rfl]

theorem Close.weaken {m : ℕ} {v : AlgebraicPrime} {Δ Δ' : ℝ} {x y : Fin m → Qbar} (h : Close v Δ x y) (le : Δ' ≤ Δ) : Close v Δ' x y :=
  fun k => ⟨(h k).1, (h k).2.1, (h k).2.2.trans (by gcongr)⟩

theorem Close.then {m : ℕ} {v : AlgebraicPrime} {Δ : ℝ} {x y z : Fin m → Qbar} (h : Close v Δ x y) (h' : Close v Δ y z) (hv : v.p.Prime) :
    Close v Δ x z := fun k => ⟨(h k).1, (h' k).2.1, sub_add_sub_cancel (x k) (y k) (z k) ▸
      (AlgebraicPrime.isNonarchimedean hv _ _).trans (max_le (h k).2.2 (h' k).2.2)⟩

theorem Passage.card_le {m X p₀ P y ν Γ} (s : Passage (m := m) X p₀ P y ν Γ) : s.Z₀.card ≤ ν :=
  le_trans (by simpa using sum_le_sum (s := s.Z₀) fun z _ => one_le_height' z) s.small

theorem Passage.height_le {m X p₀ P y ν Γ} (s : Passage (m := m) X p₀ P y ν Γ) {z} (h : z ∈ s.Z₀) : height z ≤ ν :=
  (single_le_sum (fun z _ => zero_le_one.trans (one_le_height' z)) h).trans s.small

variable {W : HeightedPlaceSystem} in
theorem HoldsOnMeasureAtLeast.mono {P Q : W.Place → Prop} {x y : ℝ} : HoldsOnMeasureAtLeast W P x → (∀ ω, P ω → Q ω) → y ≤ x → HoldsOnMeasureAtLeast W Q y
  | ⟨E, m, l, h⟩, k, le => ⟨E, m, le.trans l, fun ω e => k ω (h ω e)⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] {n : ℕ}
  {X : Family ℓ ι} {G : Subgroup GalQ} {ρ : GalQ → Module.End ℤ_[ℓ] M} {D : Rational X} {a : IsAction G ρ} (W : HeightedPlaceSystem)

def Linkage (Fit : W.Place → Pair D a κ n → Prop) (Δ Γ : ℝ) (t : Pair D a κ n) : Prop :=
  ∃ b : Pair D a κ n, HoldsOnMeasureAtLeast W (fun ω => ∃ b₁, Fit ω b₁ ∧ Pair.Rel Δ (W.pri ω) b₁ b) (X.h b.x) ∧
    HoldsOnMeasureAtLeast W (fun ω => Pair.Rel Γ (W.pri ω) b t) Γ⁻¹

theorem exists_pair {P y ν Γ r} {c Δ C : ℝ} (s : Passage (zeros D.ideal) D.p₀ P y ν Γ) (g : Gen (ResiduePairHom ℓ ι M n) r)
    (v : ℕ → Spot) (π : ℕ → Pair D a κ n) (Fit : W.Place → Pair D a κ n → Prop) (hΔ : 0 < Δ) (hν : Δ ≤ ν⁻¹) (hΓ : 0 < Γ)
    (hc : 0 < c) (hC : 0 ≤ C) (hh : ∀ x, X.h x ≤ C * height (D.coord x))
    (le₁ : ((ℓ : ℝ) ^ n) ^ (r * Fintype.card κ) * C ≤ Γ * c) (le₂ : ((ℓ : ℝ) ^ n) ^ (r * Fintype.card κ) * ν ≤ Γ)
    (hv : ∀ p ∈ P, (v p).p = p ∧ p.Prime ∧ D.p₀ ≤ p ∧ Close (v p).pri Δ (D.coord (π p).x) (fun k => y p k) ∧
      HoldsOnMeasureAtLeast W (fun ω => W.char ω = p ∧ ∃ σ : G, σ = W.mover (v p) ω ∧ Fit ω (σ • π p)) (2 * c)) :
    ∃ p ∈ P, ∃ (b₀ : Pair D a κ n) (u : _) (T : Finset (Pair D a κ n)), D.coord b₀.x ∈ s.Z₀ ∧
      (∀ k, b₀.c k = tw u 1 ((π p).c k)) ∧ c * (stab G b₀).index ≤ T.card ∧
      ∀ t ∈ T, D.coord t.x ∈ s.Z₀ ∧ Linkage W Fit Δ Γ t := by
  classical
  have : Nonempty (Pair D a κ n) := ⟨π 0⟩
  obtain ⟨Z, mZ, sZ⟩ := Pair.exists_over κ n D a g s.Z
  obtain ⟨Z₀, mZ₀, sZ₀⟩ := Pair.exists_over κ n D a g s.Z₀
  choose! vp prime large close A mA big hA using fun p (h : p ∈ s.Q) => hv p (s.subset h)
  have ex (p) (h : p ∈ s.Q) : ∃ b ∈ Z, Pair.Rel Δ (v p).pri (π p) b := by
    have e : (v p).pri.p = p := by rw [Spot.pri, AlgebraicPrime.smul_p, vp p h, AlgebraicPrime.base_p (.inr (prime p h))]
    obtain ⟨z, m, cl⟩ := s.near (v p).pri (by rwa [e])
    obtain ⟨x, rfl⟩ := D.range.superset (s.mem z m)
    have pr : (v p).pri.p.Prime := by rw [e]; exact prime p h
    rw [e] at cl
    obtain ⟨b, rfl, r⟩ := (π p).exists_rel ⟨pr, (large p h).trans e.ge, hΔ, (close p h).then (cl.weaken hν) pr⟩
    exact ⟨b, (mZ b).2 m, r⟩
  choose! π' mπ rπ using ex
  have h0 (z : Fin D.m → Qbar) : 0 ≤ height z := zero_le_one.trans (one_le_height' z)
  obtain ⟨p, hp, share⟩ := exists_weight_bound₂ W s.nonempty (v := v) (π := π') (A := A) (Z := Z) (h := fun b => X.h b.x) (c := c)
    Pair.isOpen_stab (fun p h => by rw [vp p h]; exact prime p h) (fun p h q k e => by simpa [vp p h, vp q k] using e) mA
    (fun p h ω m => let ⟨e, σ, k, _⟩ := hA p h ω m; ⟨e.trans (vp p h).symm, k ▸ σ.2⟩) big
    (fun p h σ => (mZ _).2 (by rw [Pair.smul_x, D.coord_conj]; exact s.stable _ _ ((mZ _).1 (mπ p h))))
    (fun b => zero_le_one.trans (X.one_le_h _)) (by
      have h1 := sZ _ fun z => mul_nonneg hC (h0 z)
      rw [← mul_sum s.Z, ← mul_assoc] at h1
      have h2 := mul_le_mul_of_nonneg_right le₁ (sum_nonneg (s := s.Z) fun z _ => h0 z)
      linarith [sum_le_sum (s := Z) fun b _ => hh b.x, mul_le_mul_of_nonneg_right s.gain hc.le])
  obtain ⟨b₀, m₀, ⟨w, r₀⟩, link⟩ := exists_linked W (G := G) s.prime (Z₀ := Z₀) (Rel := Pair.Rel Γ) (b := π' p)
    Pair.isOpen_stab (fun σ _ _ _ h => h.smul σ) fun w e => by
      obtain ⟨z, m, cl⟩ := s.deep w e _ ((mZ _).1 (mπ p hp))
      obtain ⟨x, rfl⟩ := D.range.superset (s.mem₀ z m)
      obtain ⟨b, rfl, r⟩ := (π' p).exists_rel ⟨e ▸ s.prime, e ▸ s.le, hΓ, cl⟩
      exact ⟨b, (mZ₀ b).2 m, r⟩
  have card : (Z₀.card : ℝ) ≤ Γ := by
    have := sZ₀ (fun _ => 1) fun _ => zero_le_one
    simp only [sum_const, nsmul_one] at this
    exact this.trans ((mul_le_mul_of_nonneg_left s.card_le (by positivity)).trans le₂)
  refine ⟨p, s.subset hp, b₀, X.carry w (π' p).x b₀.x * X.carry (v p).pri (π p).x (π' p).x, {t ∈ Z₀ | Linkage W Fit Δ Γ t},
    (mZ₀ _).1 m₀, fun k => by rw [r₀.eq, (rπ p hp).eq, tw_tw, mul_one], ?_, fun t m => (mem_filter.1 m).imp_left (mZ₀ _).1⟩
  refine mul_le_of_le_mul_inv₀ (by positivity) (by positivity) <|
    share.trans ((measureReal_mono ?_).trans (haar_into_le b₀.isOpen_stab _))
  rintro _ ⟨σ, h, rfl⟩
  refine ⟨σ, mem_filter.2 ⟨(mZ₀ _).2 ?_, σ • π' p, HoldsOnMeasureAtLeast.mono h ?_ le_rfl,
    (link σ).mono (fun _ h => h) (inv_anti₀ (Nat.cast_pos.2 (card_pos.2 ⟨_, m₀⟩)) card)⟩, rfl⟩
  · rw [Pair.smul_x, D.coord_conj]; exact s.stable₀ _ _ ((mZ₀ _).1 m₀)
  · rintro ω ⟨q, hq, m, τ, e, k⟩
    obtain ⟨ch, τ', k', fit⟩ := hA q hq ω m
    obtain rfl : τ = τ' := Subtype.ext (k.trans k'.symm)
    rw [Preworld.prime_eq_mover_smul (ch.trans (vp q hq).symm), ← k, ← show τ • π' q = σ • π' p from e]
    exact ⟨_, fit, (rπ q hq).smul τ⟩

theorem card_pairs {T : Finset (Pair D a κ n)} {Z : Finset (Fin D.m → Qbar)} {B : ℝ} (m : ∀ t ∈ T, D.coord t.x ∈ Z)
    (h0 : 0 ≤ B) (h : ∀ x k (F : Finset (ResiduePairHom ℓ ι M n)), (∀ c ∈ F, ∃ t ∈ T, t.x = x ∧ t.c k = c) → F.card ≤ B) :
    T.card ≤ Z.card * B ^ Fintype.card κ := by
  classical
  rw [card_eq_sum_card_fiberwise (s := T) (t := Z) (f := fun t : Pair D a κ n => D.coord t.x) m, Nat.cast_sum, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun z _ => ?_
  set F := {t ∈ T | D.coord t.x = z}
  rcases F.eq_empty_or_nonempty with e | ⟨t₀, m₀⟩
  · rw [e, card_empty, Nat.cast_zero]; positivity
  have e (t) (m : t ∈ F) : t.x = t₀.x := D.injective ((mem_filter.1 m).2.trans (mem_filter.1 m₀).2.symm)
  have : F.card ≤ (Fintype.piFinset fun k => F.image (·.c k)).card :=
    card_le_card_of_injOn (·.c) (fun t m => Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ m)
      fun t m t' m' k => Pair.ext ((e t m).trans (e t' m').symm) k
  refine (Nat.cast_le.2 this).trans ?_
  rw [Fintype.card_piFinset, Nat.cast_prod, ← card_univ, ← prod_const]
  gcongr with k
  exact h t₀.x k _ (forall_mem_image.2 fun t m => ⟨t, (mem_filter.1 m).1, e t m, rfl⟩)

theorem exists_glued (D : Rational X) (a : IsAction G ρ) : ∃ C : ℝ, ∀ {n P y ν Γ u} {ν' : ℝ} {c : κ → TensorLinearMaps ℓ ι ι M}
    (s : Passage (zeros D.ideal) D.p₀ P y ν Γ) {b : Pair D a κ n}, D.coord b.x ∈ s.Z₀ →
    (∀ k, b.c k = tw u 1 (Res.map n (c k))) → (stab G b).index ≤ ν' → ν + |C| ≤ ν' → Nonempty (Glued D G ρ c n ν') := by
  obtain ⟨S, hS⟩ := a.unramified
  refine ⟨∑ p ∈ S ∪ range D.p₀, Real.log p, fun {n P y ν Γ u ν' c} s b m e ix le => ?_⟩
  have out {p} (h : p ∉ s.S ∪ (S ∪ range D.p₀)) : p ∉ s.S ∧ p ∉ S ∧ D.p₀ ≤ p := by simpa using h
  refine ⟨b.x, u, stab G b, s.S ∪ (S ∪ range D.p₀), b.isOpen_stab, Subgroup.map_subtype_le _, ix,
    (s.height_le m).trans (le_of_add_le_of_nonneg_left le (abs_nonneg _)), ?_, ?_,
    fun v pr h => ⟨(out h).2.2, (s.good v pr (out h).1 _ m).1⟩, fun v h σ i => ?_, ?_⟩
  · linarith [sum_union_inter (s₁ := s.S) (s₂ := S ∪ range D.p₀) (f := fun p : ℕ => Real.log p), s.sum_log,
      sum_nonneg (s := s.S ∩ (S ∪ range D.p₀)) fun p _ => Real.log_natCast_nonneg p,
      le_abs_self (∑ p ∈ S ∪ range D.p₀, Real.log p)]
  · rintro _ ⟨σ, h, rfl⟩
    exact congrArg Pair.x h
  · obtain ⟨int, fix⟩ := s.good v i.1 (out h).1 _ m
    obtain ⟨g, r⟩ := hS v (out h).2.1 σ i
    have k : D.conj σ b.x = b.x := D.injective ((D.coord_conj ..).trans (fix σ i))
    exact ⟨⟨σ, g⟩, Pair.ext k (funext fun _ => by simp [r, D.unramified (out h).2.2 int i k, tw_one]), rfl⟩
  · rintro _ k μ ⟨σ, h, rfl⟩
    have := congrArg (fun b : Pair D a κ n => tw u⁻¹ 1 (b.c k)) (show σ • b = b from h)
    simp only [Pair.smul_c, e, tw_tw, mul_one, one_mul, inv_mul_cancel, tw_one, ← mul_assoc] at this
    rw [tw_map] at this
    rw [modN_mul (entry _ _), ← modN_entry this μ, ← modN_mul, twist, entry_lTensor, entry_sandwich]
    exact congrArg _ (Units.inv_mul_cancel_right _ _).symm

end ShtukaTheory.Gluing
