import Gln.GaussianModel.RankTwo.Descent.DirectImage.PureBoxTests

noncomputable section
namespace RankTwoForms.Descent.Image.Core
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {T₀ T₂ T₃ T R : Set Site} {t l : Finset (Sys Ω)}
  {τ a' ε θ γ δ η c d z : ℝ} {D : ThickenedDiagonal S T₀ t τ a' ε} {Y : Presented k S} {f : SitedFieldEmbedding S.const.lin k} {P : Set Site → k.Sub Unit → ℝ → k.Sub Unit → Prop} {N A B A₀ : Ω.Sub Unit}
  (C : Core D Y f P T₂ A₀ c γ θ)

structure Common (l : Finset (Sys Ω)) (N A : Ω.Sub Unit) (h δ : ℝ) (J : (Fun k).Sub Unit) : Prop where
  le : J ≤ C.U ⊓ up f D.N ⊓ up f (D.N' l ⊓ N)
  on : On T₂ᶜ J
  right : Obeys Y f J (D.B l ⊔ A) (δ * D.ρ l * exc N A)
  left : exc J (C.ker ⊔ up f (D.A' l ⊔ A)) ≤ δ * (D.expect Y * (1 - rk A₀)) * (exc (D.N' l) (D.A' l) * exc N A)
  corank : exc (C.U ⊓ up f D.N ⊓ up f (D.N' l ⊓ N)) J ≤ h * D.expect Y * (D.κ' l * exc (D.N' l) (D.A' l) * exc N A)

theorem exists_common (rel : D.Relates Y f d η δ) (c₀ : T₀.Countable) (s : Y.sites ⊆ T₀) (sR : R ⊆ T₀ \ Y.sites) (s₂ : T₂ ⊆ R) (s₃ : T₃ ⊆ T₀ \ (Y.sites ∪ R))
    (b : On T₃ B) (cT : T.Countable) (dT : Disjoint (Y.sites ∪ C.T ∪ D.T ∪ D.T' ∪ R ∪ T₃) T) (n : On T N) (a : On T A) (z1 : 1 ≤ z)
    (even : IsEvenLe S z η (sys N (A ⊔ B))) (holds : C.Holds R (A ⊔ B) (δ * exc N (A ⊔ B))) (pure : D.Pure B γ θ)
    (spec : Spectates S (sys (D.N' l) (D.A' l)) (sys D.N D.A * sys ⊤ B) ((1 + γ) * D.κ' l / D.κ) γ (γ * D.κ' l)) (δ0 : 0 ≤ δ) (small : θ ≤ δ * exc N A) :
    ∃ J, C.Common l N (A ⊔ B) ((1 + γ) * ((z + d) ^ 2 + δ * z ^ 2) + δ) (3 * δ) J := by
  obtain ⟨_, _, _, _, _, _, _⟩ := D.facts l
  obtain ⟨_, _, -, -, -, _⟩ := C.facts
  obtain ⟨K, -, kK, oK, lK, bK, rK⟩ := rel.exists (R := R) (c₀.mono (by placed)) (by placed) (by placed) (by placed) z1 even
  obtain ⟨T₄, _, c₄, oK⟩ := On.exists_countable oK
  have kN := (Sys.over_sys.1 even.over).1
  have e₀ := sys_mul (N' := ⊤) (A' := B) D.on_N D.on_A (by simp) (by placed)
  rw [inf_top_eq] at e₀
  obtain ⟨J, U, kJ, kU, lJ, lU, oJ, oU, rU, sJ, span⟩ := spec (D.T ∪ T₃) D.T' ((T₀ ∪ C.T ∪ T ∪ T₄) \ (D.T ∪ T₃ ∪ D.T')) _ _ _ _
    (D.countable.union (c₀.mono (by placed))) D.countable' ((((c₀.union C.countable).union cT).union c₄).mono Set.sdiff_subset) (by placed)
    Set.disjoint_sdiff_left (by placed) (by placed) (D.on_N' l) (D.on_A' l) e₀.symm rfl
  simp only [Sys.rank_mul, Sys.rank_sys, excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one] at rU sJ span
  have e₁ : exc N (A ⊔ B) = _ := rankModulo_sup_eq_mul_corank (by placed) (by placed)
  have ⟨E0, a1, κ0, κ1⟩ := And.intro (D.expect_pos Y) (And.intro (D.rank_pos' l) (And.intro D.pos (D.later l).pos))
  have ⟨v0, v1, v2⟩ := And.intro (sub_nonneg.2 (rk_le_one A₀)) (And.intro (sub_nonneg.2 (rk_le_one B)) (exc_nonneg N A))
  have θδ : θ ≤ δ := small.trans (mul_le_of_le_one_right δ0 ((excess_le_rk₂ ..).trans (rk_le_one _)))
  have rk₁ := C.rk_U.trans (mul_le_mul_of_nonneg_right θδ E0.le)
  have rk₂ := C.rk_U.trans (mul_le_mul_of_nonneg_right small E0.le)
  have kF := Class.inf _ C.const_free kK
  replace rK := rK.mono kF inf_le_right le_rfl
  have lJ' := (up f).le_iff.2 lJ
  have lW := C.U_le
  rw [Hom.map_inf] at lJ' lK bK
  refine ⟨C.U ⊓ up f D.N ⊓ K ⊓ up f (D.N' l) ⊔ up f J ⊓ C.U ⊓ up f N, by rw [Hom.map_inf]; order, by placed, ?_, (excess_sup_le₂ ..).trans ?_, ?_⟩
  · have := ((Obeys.const (Y := Y) (f := f) (A := D.B l ⊔ B) kJ (by placed) (by placed)).mono (Class.inf _ (up_mem f kJ) C.const_U) (by order)
      (pure l J kJ lJ (by rw [sup_right_comm]; linarith))).mul (by placed) (by placed) (by placed) kN n a
    refine ((rK l).sup (this.congr (by ac_rfl) le_rfl)).congr rfl ?_
    have p : 0 ≤ D.ρ l * (1 - rk B) * exc N A := by have : 0 ≤ D.ρ l := exc_nonneg ..; positivity
    rw [e₁]; linarith [mul_le_mul_of_nonneg_right θδ p, mul_nonneg δ0 p]
  · have h₁ := holds _ _ (mul_nonneg δ0 (exc_nonneg ..)) kF inf_le_left (by placed) rK
    have h₂ := excess_inf_sup_of_on_compl₂ (S := D.T'ᶜ) (N := C.U ⊓ up f D.N ⊓ K) (A := C.ker ⊔ up f (A ⊔ B)) (N' := up f (D.N' l)) (A' := up f (D.A' l))
      (by placed) (by placed) (by placed) (by placed)
    have _ := C.on_A₀
    have h₃ : exc (up f J ⊓ C.U ⊓ up f N) (C.ker ⊔ up f (D.A' l ⊔ (A ⊔ B))) ≤ exc (up f J ⊓ C.U ⊓ up f N) (up f (D.A ⊔ B ⊔ D.A' l ⊔ A₀) ⊔ up f A) :=
      excess_mono₃ le_rfl (by simp only [ker, Hom.map_sup]; order)
    rw [excess_inf_sup_of_on_compl₂ (S := Tᶜ) (A' := up f A) (by placed) (by placed) (by placed) (by placed), rankModulo_inf_eq_mul_rk (U := C.U) (by placed) (by placed), Emb.excess_hom_eq, Emb.excess_hom_eq,
      rankModulo_sup_eq_mul_corank (B := A₀) (by placed) (by placed)] at h₃
    rw [sup_assoc, ← Hom.map_sup, sup_comm (A ⊔ B), Emb.excess_hom_eq] at h₂
    rw [e₁] at h₁ ⊢
    linarith [mul_le_mul_of_nonneg_right h₁ a1.le, mul_le_mul_of_nonneg_right sJ (mul_nonneg (mul_nonneg v0 (rk_nonneg C.U)) v2),
      mul_le_mul_of_nonneg_right rk₁ (by positivity : 0 ≤ (1 - rk B) * exc (D.N' l) (D.A' l) * (1 - rk A₀) * exc N A)]
  · have h₁ := rankModulo_inf_inf_eq_rk_mul (U := C.U ⊓ up f N) (N := up f (D.N ⊓ D.N' l)) (A := up f (D.N ⊓ U ⊔ J)) (by placed) (by placed)
    have h₂ := rankModulo_inf_inf_eq_rk_mul (U := up f U) (N := C.U ⊓ up f D.N ⊓ up f N) (A := C.U ⊓ up f D.N ⊓ K) (by placed) (by placed)
    rw [Emb.excess_hom_eq, Hom.map_sup, Indep.inf_sup (by placed) (by placed)] at h₁
    rw [Emb.rk_eq, excess_inf_right_of_le₂ (c := C.U ⊓ up f D.N) inf_le_left] at h₂
    replace h₁ := h₁.trans_le (mul_le_mul (rk_mono inf_le_left) span (exc_nonneg ..) (rk_nonneg _))
    replace h₂ := h₂.trans_le (mul_le_mul rU ((excess_mono₃ (by order) le_rfl).trans bK) (exc_nonneg ..) ((rk_nonneg _).trans rU))
    have lU' := (up f).le_iff.2 lU
    simp only [Hom.map_inf] at h₁ ⊢
    refine (excess_triangle₄ ..).trans ((add_le_add ((excess_mono₃ (by order) le_rfl).trans h₁)
      ((excess_mono₃ (sup_le_sup (by order) (by order)) (sup_le_sup_right (by order) _)).trans ((excess_sup_right_le ..).trans h₂))).trans ?_)
    rw [e₁, show ∀ x y, (1 + γ) * D.κ' l / D.κ * exc (D.N' l) (D.A' l) * (D.expect Y * D.κ * x * y) = (1 + γ) * D.κ' l * exc (D.N' l) (D.A' l) * D.expect Y * x * y
      from fun _ _ => by field_simp]
    linarith [mul_le_mul_of_nonneg_right rk₂ (by positivity : 0 ≤ D.κ' l * (1 - rk B) * exc (D.N' l) (D.A' l))]

end RankTwoForms.Descent.Image.Core
