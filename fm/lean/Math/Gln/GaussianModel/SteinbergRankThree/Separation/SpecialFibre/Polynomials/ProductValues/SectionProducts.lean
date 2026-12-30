import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Basic

namespace SteinbergRankThree.Separation.ProductValueBounds
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Real

variable [Datum] {K : Lin} [Tensor K] {Q I : Type*} (𝒥 : Jets K) (J A : Q → K.Sub Unit) (S : Set Site)

def Splits (w α η : ℝ) : Prop := ∀ T : Set Site, T.Countable → ∃ (F : Set Site) (M : K.Map Unit Unit) (X : K.Sub Unit),
  F.Countable ∧ Disjoint F (T ∪ 𝒥.sites) ∧ On (S ∪ F ∪ 𝒥.sites) M.graph ∧ On (S ∪ F) X ∧ rk X ≤ α ∧ 𝒥.IsPoly w M ∧
    ∀ q, ∃ C, On (S ∪ F) C ∧ rk C ≤ η ∧ A q ⊓ J q ≤ M.image (X ⊓ J q) ⊔ C ⊓ J q

def Covers (k w a b : ℝ) : Prop := ∀ (r : ℝ) (T : Set Site), T.Countable → Disjoint T (S ∪ 𝒥.sites) → ∃ Z, On Tᶜ Z ∧
  (∀ w' > 0, exc Z (𝒥.null w') ≤ exp (k * r) * a * 𝒥.unit * (w' + w) ^ 3) ∧ ∀ q, exc (A q ⊓ J q) Z ≤ exp (-r) * b * rk (J q)

variable {𝒥 J A S} {P : Q → K.Sub Unit} {S' : Set Site} {k w w₀ a b α η : ℝ}

theorem covers_top (p : 0 ≤ k) : Covers 𝒥 J (fun _ => ⊤) S k 0 1 1 := fun r T _ _ => by
  have := 𝒥.unit_pos
  obtain l | l := le_total 0 r
  · refine ⟨⊤, Class.top _, fun w' h => ?_, fun q => ?_⟩
    · grw [← one_le_exp (mul_nonneg p l)]; simpa [excess_of_ge₂] using 𝒥.rk_null h
    · have := rk_nonneg (J q); rw [excess_eq_zero₂.2 le_top]; positivity
  · refine ⟨⊥, Class.bot _, fun w' h => by rw [excess_eq_zero₂.2 bot_le]; positivity, fun q => ?_⟩
    simpa using le_mul_of_one_le_left (rk_nonneg (J q)) (one_le_exp (neg_nonneg.2 l))

omit [Datum] in
theorem excess_inf_left₅ {X Y Z : K.Sub Unit} (h : Indep Y X) (i : Indep Z X) : exc (X ⊓ Y) (X ⊓ Z) = rk X * exc Y Z := by
  rw [inf_comm X, inf_comm X, mul_comm]; exact isProduct_inf.excess_tensor_eq h i

theorem Covers.step (h : Covers 𝒥 J P S' k w₀ a b) (s : Splits 𝒥 J A S w α η) (hw : 0 ≤ w) (hη : 0 ≤ η) (c : S.Countable) (c' : S'.Countable)
    (d : Disjoint S S') (j : Disjoint (S ∪ S') 𝒥.sites) (oJ : ∀ q, On 𝒥.sites (J q)) (oP : ∀ q, On S' (P q)) :
    Covers 𝒥 J (fun q => A q ⊓ P q) (S ∪ S') k (w + w₀) (a * (α + exp (-k))) (b * (α + exp 1 * η)) := fun r T cT dT => by
  obtain ⟨F, M, X, cF, dF, oM, oX, rX, poly, split⟩ := s _ (cT.union c')
  have hα := (rk_nonneg X).trans rX
  have dis : Disjoint (T ∪ S ∪ F) (S' ∪ 𝒥.sites) := by sites
  obtain ⟨Z, oZ, small, near⟩ := h r _ ((cT.union c).union cF) dis
  obtain ⟨Z', oZ', small', near'⟩ := h (r - 1) _ ((cT.union c).union cF) dis
  refine ⟨M.image (X ⊓ Z) ⊔ Z', by sites, fun w' p => ?_, fun q => ?_⟩
  · have := 𝒥.on_null (w' + w)
    have e : exc (X ⊓ Z) (𝒥.null (w' + w)) ≤ α * exc Z (𝒥.null (w' + w)) :=
      (excess_mono₃ le_rfl (inf_le_right (a := X))).trans <| (excess_inf_left₅ (by sites) (by sites)).trans_le (mul_le_mul_of_nonneg_right rX (exc_nonneg ..))
    grw [excess_sup_le₂, poly.excess_image_null_le p, e, small _ (by linarith), ← 𝒥.null_anti (le_add_of_nonneg_right (a := w') hw), small' _ (by linarith)]
    rw [show k * (r - 1) = k * r + -k by ring, exp_add]; apply le_of_eq; ring
  · obtain ⟨C, oC, rC, le⟩ := split q
    have := oJ q; have := oP q
    have l : A q ⊓ P q ⊓ J q ≤ M.image (X ⊓ (P q ⊓ J q)) ⊔ C ⊓ (P q ⊓ J q) := by
      rw [inf_right_comm]; grw [le]
      rw [Indep.sup_inf (by sites) (by sites), ← image_inf_of_indep (by sites) (by sites)]; simp only [inf_assoc, inf_comm (J q), le_rfl]
    grw [l, excess_sup_sup, Lin.Map.excess_image_le₄, ← inf_le_right (a := C) (b := Z')]
    rw [excess_inf_left₅ (X := X) (by sites) (by sites), excess_inf_left₅ (X := C) (by sites) (by sites)]
    refine (add_le_add (mul_le_mul rX (near q) (exc_nonneg ..) hα) (mul_le_mul rC (near' q) (exc_nonneg ..) hη)).trans_eq ?_
    rw [show -(r - 1) = -r + 1 by ring, exp_add]; ring

theorem covers_inf {A : I → Q → K.Sub Unit} {S : I → Set Site} (s : ∀ i, Splits 𝒥 J (A i) (S i) w α η) (hk : 0 ≤ k) (hw : 0 ≤ w) (hη : 0 ≤ η)
    (c : ∀ i, (S i).Countable) (d : Pairwise fun i j => Disjoint (S i) (S j)) (j : ∀ i, Disjoint (S i) 𝒥.sites) (oJ : ∀ q, On 𝒥.sites (J q))
    (oA : ∀ i q, On (S i) (A i q)) (F : Finset I) :
    Covers 𝒥 J (fun q => F.inf (A · q)) (⋃ i ∈ F, S i) k (F.card * w) ((α + exp (-k)) ^ F.card) ((α + exp 1 * η) ^ F.card) := by
  classical
  induction F using Finset.induction with
  | empty => simpa using covers_top hk
  | insert i F n h =>
    have := h.step (s i) hw hη (c i) (F.countable_toSet.biUnion fun i _ => c i)
      (Set.disjoint_iUnion₂_right.2 fun _ m => d (ne_of_mem_of_not_mem m n).symm) (by simp [j]) oJ
      fun q => Class.finsetInf _ fun i m => On.mono (oA i q) (Finset.subset_set_biUnion_of_mem m)
    simpa [n, pow_succ, add_mul, add_comm w] using this

end SteinbergRankThree.Separation.ProductValueBounds
