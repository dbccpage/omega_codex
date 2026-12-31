import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.BoundedPoles
import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.ReadingByIntersection

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree Lin.Sub Split
open GaussianFoundations.Fibres (corank)

variable [SteinbergRankThree.Datum] {L K : Lin} [World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {ι : Type} [Finite ι] {σ : Scale}
  [Tensor K] [ValuedField K] [AdicField σ K] {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦} {T U : Set Site} {ε : ℝ}

theorem Sheet.const {e φ} (s : Sheet (K := K) N e φ 𝒦) (F : Fibre P) {C : L.Sub ι} (n : Neutral C) : s.leg F C = P.diag (e C) := by
  have m := N.act.constants_le n
  have := s.type F (e C) m
  simp only [N.act.const _ n, inf_idem, tendsto_const_nhds_iff, e.rk_eq m] at this
  exact (eq_of_le_of_rk_le inf_le_right (by rw [← this, (s.leg F).rk_eq m])).symm.trans (eq_of_le_of_rk_le inf_le_left (by rw [← this, Emb.rk_eq, e.rk_eq m]))

theorem Sheet.flat {e φ} (s : Sheet (K := K) N e φ 𝒦) (F : Fibre P) (h : Flat N e) : Flat N (s.leg F).toPPoint := fun _ _ _ _ f C n => by
  simpa only [PartialFieldEmb.toPPoint_apply, s.const F n, (P.V.isScalingEmbedding₂ one_pos).rk_map_red] using h f n

theorem Fibre.isTransport_refl (F : Fibre P) : F.IsTransport F (.refl _) := ⟨fun _ => rfl, fun _ => rfl⟩

namespace Split
variable {e : Maass.PPoint Θ.cover.field K} {φ₀ : GaussianFoundations.Flow.line} (s : Sheet Θ.cover e φ₀ 𝒦)

variable (N) in
structure Lift (F : Fibre P) where
  Ω : Lin
  [tensor : Tensor Ω]
  [valued : ValuedField Ω]
  j : SitedFieldEmbedding P.V.K Ω
  scales : IsScalingEmbedding j 1
  leg : PartialFieldEmb N.field Ω
  base {ι : Type} [Finite ι] {X : L.Sub ι} : Θ.field X → leg X = j (s.leg F X)

attribute [instance] Lift.tensor Lift.valued

theorem Lift.const {s : Sheet Θ.cover e φ₀ 𝒦} {F : Fibre P} (l : Lift N s F) {C : L.Sub ι} (n : Neutral C) : l.leg C = l.j (P.diag (e C)) := by
  rw [l.base (Θ.constants_le n), s.const F n]

namespace Divisor
variable (Δ : Divisor e)

structure Within (𝒦 : Ultrafilter ℕ) (T : Set Site) : Prop where
  countable : T.Countable
  X : On T Δ.X
  range {P : Power K 𝒦} (F : Fibre P) : On T (Δ.range F)

theorem exists_within (𝒦) : ∃ T, Δ.Within 𝒦 T := by
  choose S c o using fun k => (holo_le_terms (Δ.form k).2).2
  obtain ⟨T, t, x⟩ := exists_on Δ.X
  exact ⟨T ∪ ⋃ k, S k, t.union (Set.countable_iUnion c), On.inl x, fun F => On.inr (Class.HasMap.image
    (on_limOp _ (F.sample Δ.form) (.of_forall fun i => (o i.1 ⟨_, F.level_mem ..⟩).mono (Set.subset_iUnion S _))) (Class.top _))⟩

theorem exists_near [GaussianFoundations.Integers.Large L] (flat : Flat Θ.cover e) (F₀ : Fibre P) (ne : rk (s.leg F₀ Δ.X ⊔ Δ.range F₀) < 1) (w : Δ.Within 𝒦 T) (u : U.Countable)
    (d : Disjoint T U) {A Y Q Q' C : L.Sub Unit} {φ : ℕ → Z} (mem : ∀ B ∈ [A, Y, Q, Q'], N.field B ∧ On Tᶜ B) (n : Neutral C) (oC : On (T ∪ U)ᶜ C) (lt : rk C < 1)
    (pos : ∀ j, 0 ≤ Z.pos (φ j)) (low : ∀ j g, Z.pos g = 0 → A ⊓ N.act (φ j) Q' ≤ N.act g (Y ⊔ N.act (φ j) Q)) (p : 0 < ε) :
    ∃ D : (ℕ → ℕ) → P.V.K.Sub Unit, (∀ n, F₀.field (D n)) ∧ ∀ {P' : Power K 𝒦} {F : Fibre P'} {τ}, F₀.IsTransport F τ → ∀ (l : Lift N s F) B, On U B →
      (∀ θ > 0, Tendsto (fun j => excMod θ (l.leg (Y ⊔ N.act (φ j) Q)) (B ⊔ l.leg C)) atTop (𝓝 0)) →
      (∀ j, (rk B - ε ^ 2 / 18) * (1 - rk C) ≤ exc (red (l.leg (A ⊓ N.act (φ j) Q'))) (red (l.leg C))) →
      ∀ᶠ n in slowly 𝒦, dist (l.j (τ (D n))) B ≤ 2 * ε + ε ^ 2 := by
  obtain ⟨z, z0, hz⟩ : ∃ z > 0, rk (s.leg F₀ Δ.X ⊔ Δ.range F₀) = 1 - z := ⟨_, sub_pos.2 ne, by simp⟩
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, rk C = 1 - m := ⟨_, sub_pos.2 lt, by simp⟩
  choose R cR oR using fun X : L.Sub Unit => exists_on X
  obtain ⟨S, k, K₀, cS, fresh, mK, oK, μ0, W⟩ := exists_wide N (T := T ∪ U ∪ R C ∪ ⋃ X ∈ [Δ.X, Δ.C, A, Y, Q, Q'], R X) (ε := ε ^ 2 * z * m / 432)
    (((w.countable.union u).union (cR C)).union ((List.finite_toSet _).countable.biUnion fun X _ => cR X)) Δ.mem Δ.neutral Δ.top Δ.bundleDivisor
    (fun B h => ⟨by
      obtain rfl | rfl | h := (List.mem_cons.1 h).imp_right List.mem_cons.1
      exacts [N.le Δ.mem, N.act.constants_le Δ.neutral, (mem B h).1], On.inr (On.mono (oR B) (Set.subset_biUnion_of_mem (u := R) h))⟩) pos low (by positivity)
  simp only [Set.disjoint_union_right] at fresh
  simp only [List.forall_mem_cons] at mem
  obtain ⟨⟨mA, oA⟩, ⟨mY, oY⟩, ⟨mQ, oQ⟩, ⟨mQ', oQ'⟩, -⟩ := mem
  have off (B) (h : B ∈ [Δ.X, Δ.C, A, Y, Q, Q'] := by simp) : On Sᶜ B := On.mono (oR B) ((Set.subset_biUnion_of_mem (u := R) h).trans fresh.2.subset_compl_left)
  have mI (j) := Class.inf _ mA (N.act.mem (φ j) mQ')
  have mD (j) := Class.sup _ mY (N.act.mem (φ j) mQ)
  obtain ⟨a, h⟩ := Δ.exists_forms (𝒦 := 𝒦) (δ := ε ^ 2 / 18 * z * m) flat (fun j => (W j).some) (off _ (by simp))
    (fun j => ⟨mI j, Class.inf _ (off A (by simp)) (N.act.on _ mQ' (off _ (by simp)))⟩)
    (fun j => ⟨mD j, Class.sup _ (off Y (by simp)) (N.act.on _ mQ (off _ (by simp)))⟩) (by positivity) (by positivity)
  have oZ {P : Power K 𝒦} (F : Fibre P) : On T (s.leg F Δ.X ⊔ Δ.range F) := Class.sup _ ((s.leg F).toPPoint.on Δ.mem w.X) (w.range F)
  have mC := Θ.constants_le n
  have oC' {P : Power K 𝒦} (F : Fibre P) : On (T ∪ U)ᶜ (s.leg F C) := (s.leg F).toPPoint.on mC oC
  have oV {P : Power K 𝒦} (F : Fibre P) : On Sᶜ (s.leg F Δ.X ⊔ Δ.range F ⊔ s.leg F C) :=
    Class.sup _ (On.mono (oZ F) fresh.1.1.1.subset_compl_left) ((s.leg F).toPPoint.on mC (On.mono (oR C) fresh.1.2.subset_compl_left))
  have f₁ := s.mem F₀ mK; have f₂ := s.mem F₀ Δ.mem; have f₃ := s.mem F₀ mC
  have f₄ : F₀.field (Δ.range F₀) := Class.HasMap.image (value_mem F₀ _) (Class.top _)
  have f₅ (n) := (eval_mem (P' := P) F₀ (diagonal a n)).1
  have oK₀ : On S (s.leg F₀ K₀) := (s.leg F₀).toPPoint.on mK oK
  have co : Nat.card (Fin k) - rk (s.leg F₀ K₀ ⊔ (s.leg F₀ Δ.X ⊔ Δ.range F₀ ⊔ s.leg F₀ C).pow _) = corank K₀ * z * m := by
    rw [rk_sup_pow (On.indep_compl oK₀ (oV F₀)), (On.indep_compl (On.inl (oZ F₀)) (oC' F₀)).rk_sup, hz, (s.leg F₀).rk_eq mC, hm, (s.leg F₀).rk_eq mK, corank]; ring
  choose D mem read using fun n => exists_forall_dist_le_two_mul_add_sq (k := F₀.field) (P.diag.rich_range.packings.mono le_sup_left)
    (Q := s.leg F₀ K₀ ⊔ (s.leg F₀ Δ.X ⊔ Δ.range F₀ ⊔ s.leg F₀ C).pow _) (by in_class)
    (Y := (eval F₀ (diagonal a n)).range ⊔ (s.leg F₀ K₀ ⊔ (s.leg F₀ Δ.X ⊔ Δ.range F₀ ⊔ s.leg F₀ C).pow _)) (Class.sup _ (f₅ n) (by in_class)) u
    (Class.sup _ (On.mono oK₀ fresh.1.1.2.subset_compl_right) (Class.pow _ (Class.sup _ (On.mono (oZ F₀) d.subset_compl_right) (On.mono (oC' F₀) (by simp)))))
    (sub_pos.1 (by rw [co]; positivity)) p
  refine ⟨D, mem, fun {P' F τ} t l B oB conv fill => ?_⟩
  have tR : τ (Δ.range F₀) = Δ.range F := by
    have := value_mem F₀ Δ.form
    simp (disch := in_class) only [range, Lin.Map.range, Lin.Map.image, relImage, PHom.map_map, PHom.map_inf, PHom.map_comap, PHom.map_top, t.value]
  have tZ : τ (s.leg F₀ Δ.X ⊔ Δ.range F₀) = s.leg F Δ.X ⊔ Δ.range F := by rw [τ.map_sup f₂ f₄, tR, s.transport t Δ.mem]
  rw [← τ.rk_eq (Class.sup _ f₂ f₄), tZ, ← l.j.rk_eq] at hz
  have eZ : l.leg Δ.X ⊔ l.j (Δ.range F) = l.j (s.leg F Δ.X ⊔ Δ.range F) := by rw [Hom.map_sup, l.base Δ.mem]
  have eV : l.j (s.leg F Δ.X ⊔ Δ.range F ⊔ s.leg F C) = l.j (s.leg F Δ.X ⊔ Δ.range F) ⊔ l.leg C := by rw [Hom.map_sup, l.base mC]
  have o₁ := l.j.on (oZ F)
  have o₂ : On _ (l.leg C) := l.leg.toPPoint.on (N.le mC) oC
  have on {S} {X : L.Sub Unit} (m : N.field X) (o : On S X) : On S (red (l.leg X)) := ((red (K := l.Ω)).toPPoint ⊤).on trivial (l.leg.toPPoint.on m o)
  refine (h F (x := l.leg) (Y := l.j (s.leg F Δ.X ⊔ Δ.range F ⊔ s.leg F C) ⊔ B) l.scales l.const (l.base mK).symm (oV F)
    (Class.sup _ (l.j.on (oV F)) (On.mono oB fresh.1.1.2.subset_compl_left)) (by rw [eZ, eV]; exact le_sup_left) le_sup_left
    (On.mono (w.range F) fresh.1.1.1.subset_compl_left) (fun θ p => ?_) fun j => ?_).mono fun n near => read n ((l.j.toPartialFieldEmb ⊤).comp τ fun _ _ _ _ => trivial) B oB ?_
  · refine squeeze_zero (fun _ => excMod_nonneg _ _) (fun j => ?_) (conv θ p)
    have := excMod_sup_pow (On.indep_compl o₁ (l.leg.toPPoint.on (mD j) (Class.sup _ oY (N.act.on _ mQ oQ)))) (B ⊔ l.leg C) p
    rw [sup_right_comm, eZ, eV, sup_assoc _ (l.leg C), sup_comm _ B]
    simpa only [pow_unit, Nat.card_unique, Nat.cast_one, one_mul, PartialFieldEmb.toPPoint_apply] using this
  · have one := red_sup_pow (On.indep_compl (On.inl o₁) o₂)
    have two := excess_pow_sup_pow_eq_corank_mul (K := red _) (((red (K := l.Ω)).toPPoint ⊤).on trivial o₁) (on (mI j) (Class.inf _ oA (N.act.on _ mQ' oQ')))
      (on (N.le mC) (On.mono oC (by simp)))
    simp only [pow_unit] at one two
    rw [← l.j.rk_eq (_ ⊔ _), eV, one, two, corank, Spec.rk_eq, (On.indep_compl oB (Class.sup _ (On.mono o₁ d.subset_compl_right) (On.mono o₂ (by simp)))).symm.rk_sup,
      (On.indep_compl (On.inl o₁) o₂).rk_sup, hz, l.leg.rk_eq (N.le mC), Nat.card_unique]
    have := mul_le_mul_of_nonneg_left (fill j) z0.le
    rw [hm] at this ⊢; push_cast; linarith
  · have := f₅ n
    rw [co]
    refine (le_of_eq ?_).trans (near.trans_eq (by ring))
    show dist (l.j (τ _)) (l.j (τ _) ⊔ _) = _
    simp (disch := in_class) only [PHom.map_sup, PHom.map_pow, (eval_mem F₀ _).2 t, tR, s.transport t mK, s.transport t Δ.mem, s.transport t mC]
    simp only [Hom.map_sup, Lax.map_pow, l.base mK, pow_sup, sup_assoc]

end Divisor
end Split
end SteinbergForms.Sheets
