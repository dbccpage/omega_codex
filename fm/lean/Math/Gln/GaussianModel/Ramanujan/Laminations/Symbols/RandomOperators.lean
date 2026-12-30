import Gln.GaussianModel.Ramanujan.Field.LengthCategories
import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct
import Gln.GaussianModel.Ramanujan.LengthCategory.ColourMeasures
import Gln.GaussianModel.Ramanujan.Labels.Statement

noncomputable section

namespace RamanujanBound.Symbols

open CategoryTheory Filter MeasureTheory Labels

variable {Ω α A Γ : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} (all : ∀ B, MeasurableSet B → B ∈ 𝒞.sets) [Ring A]
  [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ]

def fibre (x : SimpleFunc Ω α) (a : α) : 𝒞 := ⟨x ⁻¹' {a}, all _ (x.measurableSet_fiber a)⟩

theorem disjoint_fibre (x : SimpleFunc Ω α) {a b : α} (n : a ≠ b) : Disjoint (fibre all x a) (fibre all x b) :=
  Colours.disjoint_coe.1 (Set.disjoint_left.2 fun _ h h' => n (Eq.trans (Eq.symm h) h'))

theorem integral_step (x : SimpleFunc Ω α) (f : α → ℝ) : ∫ ω, f (x ω) ∂𝒞.μ = ∑ a ∈ x.range, 𝒞.mass (fibre all x a) * f a := by
  classical
  have (ω : Ω) : f (x ω) = ∑ a ∈ x.range, (x ⁻¹' {a}).indicator (fun _ => f a) ω := by simp [Set.indicator_apply]
  rw [funext this, integral_finsetSum _ fun a _ => (integrable_const _).indicator (x.measurableSet_fiber a)]
  exact Finset.sum_congr rfl fun a _ => integral_indicator_const _ (x.measurableSet_fiber a)

section
variable {D : Type} [SmallCategory D] [Abelian D] {W W' : D} {e : 𝒞 → (W ⟶ W)} (r : SetRules e) (ρ : A →+* End W)

variable (e) in
def integral (x : SimpleFunc Ω A) : W ⟶ W := ∑ a ∈ x.range, e (fibre all x a) ≫ (ρ a).asHom

include r

theorem sum_fibre (x : SimpleFunc Ω α) : ∑ a ∈ x.range, e (fibre all x a) = 𝟙 _ := by
  rw [← r.sum fun _ _ _ _ => disjoint_fibre all x, ← r.top]
  exact congrArg e (top_unique fun ω _ => Finset.le_sup (f := fibre all x) (x.mem_range_self ω) (rfl : x ω = x ω))

theorem ext_fibre (x : SimpleFunc Ω α) {f g : W ⟶ W'} (h : ∀ a, e (fibre all x a) ≫ f = e (fibre all x a) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← sum_fibre all r x]; simp only [Preadditive.sum_comp, h]

@[reassoc] theorem comp_integral {x : SimpleFunc Ω A} {B : 𝒞} {a : A} (h : ∀ ω ∈ B.1, x ω = a) : e B ≫ integral all e ρ x = e B ≫ (ρ a).asHom := by
  rw [← Category.id_comp (ρ a).asHom, ← sum_fibre all r x, integral, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain rfl | n := eq_or_ne a b
  · rfl
  · simp only [r.disjoint_assoc ((disjoint_fibre all x n).mono_left (show B ≤ fibre all x a from h)), Limits.zero_comp]

def integralHom (c : ∀ B a, e B ≫ (ρ a).asHom = (ρ a).asHom ≫ e B) : SimpleFunc Ω A →+* End W :=
  have l (x y : SimpleFunc Ω A) (f : A × A → A) (a) := comp_integral all r ρ (x := (x.pair y).map f) (B := fibre all (x.pair y) a) fun _ => congrArg f
  .mk' ⟨⟨integral all e ρ, by simpa [r.top] using comp_integral all r ρ (x := 1) (B := ⊤) (a := 1) fun _ _ => rfl⟩,
    fun x y => ext_fibre all r (x.pair y) (g := integral all e ρ y ≫ integral all e ρ x) fun a => by
      have h₁ : _ ≫ integral all e ρ x = _ := l x y Prod.fst a
      have h₂ : _ ≫ integral all e ρ y = _ := l x y Prod.snd a
      rw [reassoc_of% h₂, reassoc_of% c, h₁, ← reassoc_of% c]
      exact (l x y (fun a => a.1 * a.2) a).trans (by rw [map_mul]; rfl)⟩
    fun x y => ext_fibre all r (x.pair y) (g := integral all e ρ x + integral all e ρ y) fun a => by
      have h₁ : _ ≫ integral all e ρ x = _ := l x y Prod.fst a
      have h₂ : _ ≫ integral all e ρ y = _ := l x y Prod.snd a
      rw [Preadditive.comp_add, h₁, h₂, ← Preadditive.comp_add]
      exact (l x y (fun a => a.1 + a.2) a).trans (by rw [map_add])

end

include all in
theorem smulInvariant [MeasurableConstSMul Γ Ω] : SMulInvariantMeasure Γ Ω 𝒞.μ :=
  ⟨fun γ B m => by rw [Set.preimage_smul]; exact Colours.Invariant.measure_smul _ B (all B m)⟩

theorem exists_op_action {K : Type} [Field K] {p : ℕ} {F F' : Fld p} {D : LenCat K} (l : F ≤ F') (h : D.Over F') :
    ∃ (E : LenCat K) (J : LenFunctor K D E 1) (ρ : ∀ W, GaussianFoundations.Laurent.Op F.L →+* End (J.obj W)), E.Over F' ∧
      (∀ {W W' : D} (f : W ⟶ W') a, J.map f ≫ (ρ W' a).asHom = (ρ W a).asHom ≫ J.map f) ∧
        ∀ a {W W' : D} (f : W ⟶ W'), rank (J.map f ≫ (ρ W' a).asHom) = ‖a‖ * rank f := by
  obtain ⟨E, J, ρ, o, rk⟩ := h.exists_action
  obtain ⟨j⟩ := l
  refine ⟨E, J, fun W => .comp (.mk' ⟨⟨fun t : End J.toFunctor => NatTrans.app t W, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl)
    (ρ.comp (GaussianFoundations.Laurent.Op.mapHom j.toHom)), o, fun f _ => NatTrans.naturality (ρ _) f, fun a _ _ f => (rk _ f).trans ?_⟩
  simp [← GaussianFoundations.Laurent.Op.rk_range]

include all in
theorem exists_random_action [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω 𝒞.μ] {K I : Type} [Field K] {p : ℕ} {F F' : Fld p} {D : LenCat K}
    (l : F ≤ F') (h : D.Over F') (𝒰 : Ultrafilter I) : ∃ (D' : LenCat K) (S : LenFunctor K D D' 1)
      (σ : ∀ W : Coloured 𝒞 D, (Random 𝒞.μ (𝒰 : Filter I) fun _ => opRank F.L) →+* End (S.obj W.obj)), D'.Over F' ∧
        (∀ W (B : 𝒞), σ W (.colour B) = S.map (W.e B)) ∧
          ∀ (γ : Γ) W W' f, W.IsMap γ W' f → ∀ x, σ W x ≫ S.map f = S.map f ≫ σ W' (Random.pull γ⁻¹ x) := by
  obtain ⟨E, J, ρ, o, nat, rk⟩ := exists_op_action l h
  have r (W : Coloured 𝒞 D) := W.rules.map J.toFunctor
  let i (W : Coloured 𝒞 D) := integralHom all (r W) (ρ W.obj) fun _ => nat _
  let S := LenFunctor.toFamily 𝒰 (fun _ => J) tendsto_const_nhds
  let τ (W : Coloured 𝒞 D) : (I → SimpleFunc Ω (GaussianFoundations.Laurent.Op F.L)) →+* End (S.obj W.obj) :=
    .mk' ⟨⟨fun x => BddFamily.homMk fun j => (i W (x j)).asHom, BddFamily.hom_ext fun _ => (i W).map_one⟩,
      fun _ _ => BddFamily.hom_ext fun _ => (i W).map_mul ..⟩ fun _ _ => BddFamily.hom_ext fun _ => (i W).map_add ..
  let q (W : D) : End (S.obj W) →+* End ((NullSerreQuotient.Q _).obj (S.obj W)) := .mk' ((NullSerreQuotient.Q _).mapEnd _) fun _ _ => (NullSerreQuotient.Q _).map_add
  refine ⟨LenCat.ultra 𝒰 fun _ => E, LenFunctor.ulim _ (fun _ => J) tendsto_const_nhds, fun W => RingLim.lift ((q W.obj).comp (τ W)) fun x t => ?_,
    .ultra _ fun _ => o, fun W B => congrArg (NullSerreQuotient.Q _).map (BddFamily.hom_ext fun _ => ?_), fun γ W W' f m x => ?_⟩
  · obtain ⟨c, b⟩ := W.bounded
    refine Ultra.map_eq_zero_iff.2 (squeeze_zero (fun _ => rank_nonneg _) (fun j => ?_) (by simpa using t.const_mul c))
    have : (opRank F.L).mean 𝒞.μ (x j) = ∑ a ∈ (x j).range, 𝒞.mass (fibre all (x j) a) * opRank F.L a := integral_step all (x j) (opRank F.L)
    rw [this, Finset.mul_sum]
    refine (rank_sum_le (C := E) _ _).trans (Finset.sum_le_sum fun a _ => (rk a (W.e _)).trans_le ?_)
    rw [← opRank_apply]
    nlinarith [b (fibre all (x j) a), (opRank F.L).nonneg a]
  · change integral all (fun B => J.map (W.e B)) (ρ W.obj) (SimpleFunc.restrict 1 B) = J.map (W.e B)
    have h₁ := comp_integral all (r W) (ρ W.obj) (x := .restrict 1 B) (B := B) (a := 1) fun ω h => by simp [Colours.measurableSet B, h]
    have h₂ := comp_integral all (r W) (ρ W.obj) (x := .restrict 1 B) (B := Bᶜ) (a := 0) fun ω (h : ω ∉ B.1) => by simp [Colours.measurableSet B, h]
    rw [map_zero] at h₂
    replace h₂ := h₂.trans Limits.comp_zero
    simpa [(r W).compl, h₁, sub_eq_zero] using h₂
  · obtain ⟨x, rfl⟩ := RingLim.mk_surjective _ _ x
    have c (x : SimpleFunc Ω (GaussianFoundations.Laurent.Op F.L)) : integral all (fun B => J.map (W.e B)) (ρ W.obj) x ≫ J.map f =
        J.map f ≫ integral all (fun B => J.map (W'.e B)) (ρ W'.obj) (x.comp (γ⁻¹ • ·) (measurable_const_smul _)) := by
      have n B : J.map (W.e B) ≫ J.map f = J.map f ≫ J.map (W'.e (γ • B)) := by rw [← J.map_comp, m B, J.map_comp]
      refine ext_fibre all (r W) x fun a => ?_
      rw [comp_integral_assoc all (r W) (ρ W.obj) (a := a) (B := fibre all x a) fun _ => id, reassoc_of% n,
        comp_integral all (r W') (ρ W'.obj) (a := a) fun _ h => Set.mem_smul_set_iff_inv_smul_mem.1 h, ← nat, reassoc_of% n]
    refine ((NullSerreQuotient.Q _).map_comp ..).symm.trans (.trans (congrArg (NullSerreQuotient.Q _).map ?_) ((NullSerreQuotient.Q _).map_comp ..))
    exact BddFamily.hom_ext fun j => c (x j)

end RamanujanBound.Symbols
