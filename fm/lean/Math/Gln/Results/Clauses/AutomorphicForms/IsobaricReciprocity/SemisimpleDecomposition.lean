import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Steps

set_option autoImplicit false

open Matrix

namespace MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums

namespace SemiLin

variable {G E : Type} [Field E] {r : ℕ}

def Stable (T : G → Matrix (Fin r) (Fin r) E) (W : Submodule E (Fin r → E)) : Prop := ∀ g, ∀ v ∈ W, T g *ᵥ v ∈ W

theorem ext_mulVec {m n : ℕ} {M N : Matrix (Fin m) (Fin n) E} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.toLin'.injective (LinearMap.ext h)

theorem one_ne {n : ℕ} (h : 0 < n) : (1 : Matrix (Fin n) (Fin n) E) ≠ 0 := fun e => by
  simpa using congrFun (congrFun e ⟨0, h⟩) ⟨0, h⟩

theorem exists_proj {T : G → Matrix (Fin r) (Fin r) E} {W W' : Submodule E (Fin r → E)} (hW : Stable T W) (hW' : Stable T W')
    (h : IsCompl W W') :
    ∃ q : Matrix (Fin r) (Fin r) E, (∀ v, q *ᵥ v ∈ W) ∧ (∀ v ∈ W, q *ᵥ v = v) ∧ ∀ g, q * T g = T g * q := by
  refine ⟨LinearMap.toMatrix' (W.projection W' h), fun v => ?_, fun v hv => ?_, fun g => ext_mulVec fun v => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]; exact Submodule.projection_apply_mem h v
  · rw [LinearMap.toMatrix'_mulVec]; exact Submodule.projection_apply_of_mem_left h hv
  · obtain ⟨a, b, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl h v
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, mulVec_add, map_add, map_add,
      Submodule.projection_apply_of_mem_left h a.2, Submodule.projection_apply_of_mem_left h (hW g _ a.2),
      (Submodule.projection_apply_eq_zero_iff h).2 b.2, (Submodule.projection_apply_eq_zero_iff h).2 (hW' g _ b.2), add_zero, add_zero]

theorem exists_idem {T : G → Matrix (Fin r) (Fin r) E} (hs : ∀ W, Stable T W → ∃ W', Stable T W' ∧ IsCompl W W')
    (U : Submodule E (Fin r → E)) :
    ∀ f : Matrix (Fin r) (Fin r) E, LinearMap.range f.mulVecLin = U → f * f = f → (∀ g, f * T g = T g * f) →
      ∃ (k : ℕ) (e : Fin k → Matrix (Fin r) (Fin r) E), ∑ i, e i = f ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧
        ∀ i, e i * e i = e i ∧ (∀ g, e i * T g = T g * e i) ∧ e i ≠ 0 ∧
          ∀ W, Stable T W → W ≤ LinearMap.range (e i).mulVecLin → W = ⊥ ∨ W = LinearMap.range (e i).mulVecLin := by
  induction U using WellFoundedLT.induction with
  | ind U ih =>
  rintro f rfl hf hT
  by_cases h0 : f = 0
  · exact ⟨0, Fin.elim0, by simp [h0], fun i => i.elim0, fun i => i.elim0⟩
  have hfix : ∀ v ∈ LinearMap.range f.mulVecLin, f *ᵥ v = v := by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, hf]
  have hU : Stable T (LinearMap.range f.mulVecLin) := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨T g *ᵥ x, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, hT]⟩
  have hU0 : LinearMap.range f.mulVecLin ≠ ⊥ := fun h => h0 (ext_mulVec fun v => by
    have : f.mulVecLin v ∈ (⊥ : Submodule E (Fin r → E)) := h ▸ LinearMap.mem_range_self _ v
    simpa using this)
  obtain ⟨W, ⟨hW, hWU, hW0⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun W : Submodule E (Fin r → E) => Stable T W ∧ W ≤ LinearMap.range f.mulVecLin ∧ W ≠ ⊥) ⟨_, hU, le_rfl, hU0⟩
  obtain ⟨W', hW', hc⟩ := hs W hW
  obtain ⟨q, hq, hq1, hqT⟩ := exists_proj hW hW' hc
  have hfq : f * q = q := ext_mulVec fun v => by rw [← mulVec_mulVec, hfix _ (hWU (hq v))]
  have hqq : q * q = q := ext_mulVec fun v => by rw [← mulVec_mulVec, hq1 _ (hq v)]
  obtain ⟨a, ha⟩ : ∃ a, a = q * f := ⟨_, rfl⟩
  have hfa : f * a = a := by rw [ha, ← mul_assoc, hfq]
  have haf : a * f = a := by rw [ha, mul_assoc, hf]
  have haa : a * a = a := by
    calc a * a = q * (f * a) := by rw [← mul_assoc, ← ha]
      _ = a := by rw [hfa, ha, ← mul_assoc, hqq]
  have haT : ∀ g, a * T g = T g * a := fun g => by rw [ha, mul_assoc, hT, ← mul_assoc, hqT, mul_assoc]
  have ha1 : ∀ v ∈ W, a *ᵥ v = v := fun v hv => by rw [ha, ← mulVec_mulVec, hfix _ (hWU hv), hq1 _ hv]
  have haW : LinearMap.range a.mulVecLin = W := by
    refine le_antisymm ?_ fun v hv => ⟨v, ha1 v hv⟩
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ha, ← mulVec_mulVec]
    exact hq _
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  have hl : a * (f - a) = 0 := by rw [mul_sub, haf, haa, sub_self]
  have hr : (f - a) * a = 0 := by rw [sub_mul, hfa, haa, sub_self]
  have hlt : LinearMap.range (f - a).mulVecLin < LinearMap.range f.mulVecLin := by
    refine lt_of_le_of_ne ?_ fun h => hw0 ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨(f - a) *ᵥ x, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mul_sub, hf, hfa]⟩
    · have hw' : w ∈ LinearMap.range (f - a).mulVecLin := by rw [h]; exact hWU hw
      obtain ⟨x, hx⟩ := hw'
      rw [← ha1 w hw, ← hx, mulVecLin_apply, mulVec_mulVec, hl, zero_mulVec]
  obtain ⟨k, e, hsum, horth, he⟩ := ih _ hlt (f - a) rfl (by rw [mul_sub, hr, sub_zero, sub_mul, hf, haf])
    (fun g => by rw [sub_mul, mul_sub, hT, haT])
  have h1 : ∀ i, a * e i = 0 := fun i => by
    have : (f - a) * e i = e i := by
      rw [← hsum, Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => horth j i hj) (by simp), (he i).1]
    rw [← this, ← mul_assoc, hl, zero_mul]
  have h2 : ∀ i, e i * a = 0 := fun i => by
    have : e i * (f - a) = e i := by
      rw [← hsum, Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => horth i j hj.symm) (by simp), (he i).1]
    rw [← this, mul_assoc, hr, mul_zero]
  refine ⟨k + 1, Fin.cons a e, by simp [Fin.sum_univ_succ, hsum], fun i j => ?_, fun i => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd rfl hij
    · simpa using h1 j
    · simpa using h2 i
    · simpa using horth i j fun h => hij (congrArg _ h)
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, haW]
      refine ⟨haa, haT, fun h => hw0 ?_, fun X hX hXW => ?_⟩
      · rw [← ha1 w hw, h, zero_mulVec]
      · by_cases hX0 : X = ⊥
        · exact Or.inl hX0
        · exact Or.inr (le_antisymm hXW (hmin ⟨hX, hXW.trans hWU, hX0⟩ hXW))
    · rw [Fin.cons_succ]; exact he i

theorem exists_factor (e : Matrix (Fin r) (Fin r) E) (he : e * e = e) :
    ∃ (n : ℕ) (p : Matrix (Fin n) (Fin r) E) (s : Matrix (Fin r) (Fin n) E), p * s = 1 ∧ s * p = e := by
  let b := (Module.finBasis E (LinearMap.range e.mulVecLin)).equivFun
  refine ⟨_, LinearMap.toMatrix' (b.toLinearMap ∘ₗ e.mulVecLin.rangeRestrict),
    LinearMap.toMatrix' ((LinearMap.range e.mulVecLin).subtype ∘ₗ b.symm.toLinearMap), ext_mulVec fun v => ?_, ext_mulVec fun v => ?_⟩
  · rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
    obtain ⟨⟨_, x, rfl⟩, rfl⟩ := b.surjective v
    change b (e.mulVecLin.rangeRestrict (b.symm (b _)).1) = _
    rw [b.symm_apply_apply]
    congr 1
    refine Subtype.ext ?_
    change e *ᵥ e *ᵥ x = e *ᵥ x
    rw [mulVec_mulVec, he]
  · rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    change (b.symm (b (e.mulVecLin.rangeRestrict v))).1 = _
    rw [b.symm_apply_apply]
    rfl

variable {k : ℕ} {n : Fin k → ℕ}

theorem on_sum (D : Split E r n) (Ms : ∀ i, Matrix (Fin (n i)) (Fin (n i)) E) : D.IsMatrixDirectSum (∑ i, D.s i * Ms i * D.p i) Ms := fun i => by
  constructor
  · rw [Matrix.mul_sum, Finset.sum_eq_single i _ (by simp), ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.one, Matrix.one_mul]
    intro j _ hj
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, D.zero i j hj.symm, Matrix.zero_mul, Matrix.zero_mul]
  · rw [Matrix.sum_mul, Finset.sum_eq_single i _ (by simp), Matrix.mul_assoc, D.one, Matrix.mul_one]
    intro j _ hj
    rw [Matrix.mul_assoc, D.zero j i hj, Matrix.mul_zero]

theorem nonempty_split (h : ∑ i, n i = r) : Nonempty (Split E r n) := by
  subst h
  let u : ((i : Fin k) × Fin (n i)) ≃ Fin (∑ i, n i) := finSigmaFinEquiv
  have key : ∀ i j (a : Fin (n i)) (c : Fin (n j)),
      (∑ b, (if u ⟨i, a⟩ = b then (1 : E) else 0) * if u ⟨j, c⟩ = b then (1 : E) else 0) =
        if (⟨j, c⟩ : (i : Fin k) × Fin (n i)) = ⟨i, a⟩ then 1 else 0 := by
    intro i j a c
    rw [Finset.sum_eq_single (u ⟨i, a⟩) (fun b _ hb => by rw [if_neg hb.symm, zero_mul]) (by simp), if_pos rfl, one_mul]
    simp only [u.apply_eq_iff_eq]
  refine ⟨⟨fun i => Matrix.of fun a b => if u ⟨i, a⟩ = b then 1 else 0, fun i => Matrix.of fun b a => if u ⟨i, a⟩ = b then 1 else 0,
    fun i => ?_, fun i j hij => ?_, ?_⟩⟩
  · ext a c
    simp only [Matrix.mul_apply, Matrix.of_apply, key, Matrix.one_apply]
    simp [eq_comm]
  · ext a c
    simp only [Matrix.mul_apply, Matrix.of_apply, key, Matrix.zero_apply]
    exact if_neg fun h => hij (congrArg Sigma.fst h).symm
  · ext b c
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← Fintype.sum_sigma (fun x => (if u x = b then (1 : E) else 0) * if u x = c then (1 : E) else 0),
      u.sum_comp (fun x => (if x = b then (1 : E) else 0) * if x = c then (1 : E) else 0),
      Finset.sum_eq_single b (fun x _ hx => by rw [if_neg hx, zero_mul]) (by simp), if_pos rfl, one_mul]

theorem sum_mulVec_eq (D : Split E r n) (v : Fin r → E) : ∑ i, D.s i *ᵥ D.p i *ᵥ v = v := by
  simp only [mulVec_mulVec]
  rw [← sum_mulVec, D.sum, one_mulVec]

theorem p_s (D : Split E r n) (i : Fin k) (x : Fin (n i) → E) : D.p i *ᵥ D.s i *ᵥ x = x := by
  rw [mulVec_mulVec, D.one, one_mulVec]

theorem s_ne (D : Split E r n) (i : Fin k) (h : 0 < n i) : ¬∀ x, D.s i *ᵥ x = 0 := fun h0 =>
  one_ne (E := E) h (ext_mulVec fun x => by rw [← D.one, ← mulVec_mulVec, h0, mulVec_zero, zero_mulVec])

end SemiLin

open SemiLin

theorem st_decompose : St_decompose := by
  intro G E _ _ r τ hτ
  obtain ⟨k, e, hsum, horth, he⟩ := exists_idem (T := fun g => (τ g).val) hτ _ 1 rfl (mul_one _) fun g => by rw [one_mul, mul_one]
  choose n p s hps hsp using fun i => exists_factor (e i) (he i).1
  have hpe : ∀ i, p i * e i = p i := fun i => by rw [← hsp, ← Matrix.mul_assoc, hps, Matrix.one_mul]
  have hes : ∀ i, e i * s i = s i := fun i => by rw [← hsp, Matrix.mul_assoc, hps, Matrix.mul_one]
  have hl : ∀ i g, p i * (τ g).val = p i * (τ g).val * s i * p i := fun i g => by
    rw [Matrix.mul_assoc _ (s i), hsp, Matrix.mul_assoc, ← (he i).2.1 g, ← Matrix.mul_assoc, hpe]
  have hr : ∀ i g, (τ g).val * s i = s i * (p i * (τ g).val * s i) := fun i g => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hsp, (he i).2.1 g, Matrix.mul_assoc, hes]
  let φ : ∀ i, G →* Matrix (Fin (n i)) (Fin (n i)) E := fun i =>
    { toFun := fun g => p i * (τ g).val * s i
      map_one' := by rw [map_one, Units.val_one, Matrix.mul_one, hps]
      map_mul' := fun g h => by
        rw [map_mul, Units.val_mul, Matrix.mul_assoc (p i * (τ g).val) (s i), ← hr]
        simp only [Matrix.mul_assoc] }
  refine ⟨k, n, ⟨p, s, hps, fun i j hij => ?_, by simp only [hsp, hsum]⟩, fun i => (φ i).toHomUnits, fun g i => ⟨hl i g, hr i g⟩,
    fun i => ⟨?_, fun W hW => ?_⟩⟩
  · rw [← hpe, ← hes, Matrix.mul_assoc, ← Matrix.mul_assoc (e i), horth i j hij, Matrix.zero_mul, Matrix.mul_zero]
  · refine Nat.pos_of_ne_zero fun h => (he i).2.2.1 ?_
    have : IsEmpty (Fin (n i)) := by rw [h]; infer_instance
    rw [← hsp]
    ext a b
    simp [Matrix.mul_apply]
  · have hinv : ∀ x, p i *ᵥ s i *ᵥ x = x := fun x => by rw [mulVec_mulVec, hps, one_mulVec]
    have hmem : ∀ x, s i *ᵥ x ∈ LinearMap.range (e i).mulVecLin := fun x =>
      ⟨s i *ᵥ x, by rw [mulVecLin_apply, mulVec_mulVec, hes]⟩
    refine ((he i).2.2.2 (W.map (s i).mulVecLin) ?_ ?_).imp (fun h => ?_) fun h => ?_
    · rintro g _ ⟨x, hx, rfl⟩
      refine ⟨_, hW g x hx, ?_⟩
      change s i *ᵥ (p i * (τ g).val * s i) *ᵥ x = (τ g).val *ᵥ s i *ᵥ x
      rw [mulVec_mulVec, mulVec_mulVec, ← hr]
    · rintro _ ⟨x, -, rfl⟩
      exact hmem x
    · refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      have : s i *ᵥ x = 0 := (Submodule.eq_bot_iff _).1 h _ ⟨x, hx, rfl⟩
      rw [← hinv x, this, mulVec_zero]
    · refine Submodule.eq_top_iff'.2 fun x => ?_
      have hx := hmem x
      rw [← h] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      rw [← hinv x, ← hyx, mulVecLin_apply, hinv]
      exact hy

theorem st_assemble : St_assemble := by
  intro G E _ _ r k n τs h
  obtain ⟨D⟩ := nonempty_split (E := E) h
  let φ : G →* Matrix (Fin r) (Fin r) E :=
    { toFun := fun g => ∑ i, D.s i * (τs i g).val * D.p i
      map_one' := by simp only [map_one, Units.val_one, Matrix.mul_one, D.sum]
      map_mul' := fun g h => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_assoc (D.s i * (τs i g).val), (on_sum D (fun i => (τs i h).val) i).1, map_mul, Units.val_mul]
        simp only [Matrix.mul_assoc] }
  exact ⟨D, φ.toHomUnits, fun g => on_sum D _⟩

theorem st_semisimple : St_semisimple := by
  intro G E _ _ r k n D τ τs hD hirr
  have hs : ∀ g i x, (τ g).val *ᵥ D.s i *ᵥ x = D.s i *ᵥ (τs i g).val *ᵥ x := fun g i x => by
    rw [mulVec_mulVec, mulVec_mulVec, (hD g i).2]
  have hcomap : ∀ X : Submodule E (Fin r → E), (∀ g, ∀ v ∈ X, (τ g).val *ᵥ v ∈ X) → ∀ i,
      (∀ x, D.s i *ᵥ x ∈ X → x = 0) ∨ ∀ x, D.s i *ᵥ x ∈ X := fun X hX i =>
    ((hirr i).2 (X.comap (D.s i).mulVecLin) fun g x hx => by
      change D.s i *ᵥ _ ∈ X
      rw [← hs]
      exact hX g _ hx).imp (fun h x hx => (Submodule.eq_bot_iff _).1 h x hx) fun h x => Submodule.eq_top_iff'.1 h x
  have hrange : ∀ i g, ∀ v ∈ LinearMap.range (D.s i).mulVecLin, (τ g).val *ᵥ v ∈ LinearMap.range (D.s i).mulVecLin := by
    rintro i g _ ⟨x, rfl⟩
    exact ⟨_, (hs g i x).symm⟩
  have hsup : ∀ X Y : Submodule E (Fin r → E), (∀ g, ∀ v ∈ X, (τ g).val *ᵥ v ∈ X) → (∀ g, ∀ v ∈ Y, (τ g).val *ᵥ v ∈ Y) →
      ∀ g, ∀ v ∈ X ⊔ Y, (τ g).val *ᵥ v ∈ X ⊔ Y := fun X Y hX hY g v hv => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [mulVec_add]
    exact Submodule.add_mem_sup (hX g a ha) (hY g b hb)
  refine ⟨fun W hW => ?_, fun h => ?_, ?_⟩
  · obtain ⟨W', ⟨hW', hd⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
      (fun X : Submodule E (Fin r → E) => (∀ g, ∀ v ∈ X, (τ g).val *ᵥ v ∈ X) ∧ Disjoint W X)
      ⟨⊥, fun g v hv => by rw [(Submodule.mem_bot E).1 hv, mulVec_zero]; exact Submodule.zero_mem _, disjoint_bot_right⟩
    refine ⟨W', hW', hd, codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun v => ?_)⟩
    rw [← sum_mulVec_eq D v]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases hcomap _ (hsup W W' hW hW') i with h | h
    · have hd' : Disjoint W (W' ⊔ LinearMap.range (D.s i).mulVecLin) := by
        refine Submodule.disjoint_def.2 fun w hw hw' => ?_
        obtain ⟨a, ha, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw'
        have hx : x = 0 := h x (by
          have := Submodule.sub_mem _ (Submodule.mem_sup_left (T := W') hw) (Submodule.mem_sup_right (S := W) ha)
          rwa [add_sub_cancel_left] at this)
        rw [hx, map_zero, add_zero] at hw ⊢
        exact Submodule.disjoint_def.1 hd a hw ha
      exact Submodule.mem_sup_right
        (hmax ⟨hsup _ _ hW' (hrange i), hd'⟩ le_sup_left (Submodule.mem_sup_right ⟨_, rfl⟩))
    · exact h _
  · have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by
      subst h0
      exact one_ne (E := E) h.1 (by rw [← D.sum, Fin.sum_univ_zero])
    by_contra h1
    have h2 : 1 < k := by omega
    rcases h.2 _ (hrange ⟨0, hk⟩) with hb | ht
    · exact s_ne D ⟨0, hk⟩ (hirr _).1 fun x => (Submodule.eq_bot_iff _).1 hb _ ⟨x, rfl⟩
    · refine s_ne D ⟨1, h2⟩ (hirr _).1 fun x => ?_
      obtain ⟨y, hy⟩ := Submodule.eq_top_iff'.1 ht (D.s ⟨1, h2⟩ *ᵥ x)
      have hx : x = 0 := by
        rw [← p_s D _ x, ← hy, mulVecLin_apply, mulVec_mulVec, D.zero _ _ (by simp), zero_mulVec]
      rw [hx, mulVec_zero]
  · rintro rfl
    have hv : ∀ v, D.s 0 *ᵥ D.p 0 *ᵥ v = v := fun v => by
      have := sum_mulVec_eq D v
      rwa [Fin.sum_univ_one] at this
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, fun W hW => (hcomap W hW 0).imp (fun h => ?_) fun h => ?_⟩
    · subst h0
      exact s_ne D 0 (hirr 0).1 fun x => Subsingleton.elim _ _
    · refine (Submodule.eq_bot_iff _).2 fun v hvW => ?_
      rw [← hv v, h (D.p 0 *ᵥ v) (by rwa [hv]), mulVec_zero]
    · exact Submodule.eq_top_iff'.2 fun v => by rw [← hv v]; exact h _

end MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums
