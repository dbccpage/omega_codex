import Gln.GaussianModel.SteinbergForms.Descent.Shadows.Angles
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.CutAdditivity

noncomputable section
namespace SteinbergForms.Descent.CoinSiteAssignment
open GaussianFoundations Maass SteinbergRankThree.Picard.Slices Triangles Real Finset Filter Topology Weight Shadow

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {I : Type} [DecidableEq I] [Fintype I] {w : Weight I} {C : CoinSiteAssignment Ω I} {P : Class Ω} {r ε : ℝ} {k : I}
  (s : w.IsStable)
include s

theorem gaps (p : ∀ k, Movable (C.sites k) P) (X : QuasiIsoClass (C.within P)) (θ) (e : 0 < ε) :
    ∃ A Q, Tri A X Q ∧ (C.σ P w).h θ A ≤ ε ∧ (C.σ P w).h (θ - π) Q ≤ ε := by
  obtain ⟨G, g, rfl⟩ := X.exists_eq
  obtain ⟨D, h, o, -⟩ := exists_steady_datum (J := univ) (S₀ := ∅) s C (θ - π) (by simp) (by simp) G G
  have v := h.valid Nat.hyperfilter_le_atTop 1 (fun i k => (p k).inf (h.movable i _)) fun _ _ _ _ => And.right
  obtain ⟨Q, q, a, b⟩ := v.good.gap 0 (.const fun i n S => ⟨(g n S).1, (g n S).2, o i n S⟩) (half_pos e)
  obtain ⟨i, a, b⟩ := (((h.tendsto_rank v 0 Q).eventually_le_const (a.trans_lt (half_lt_self e))).and
    ((h.tendsto_rank v 0 q.cone).eventually_le_const (b.trans_lt (half_lt_self e)))).exists
  have m : (Q.cx i).In (C.within P) := fun n S => (Q.isIn i n S).imp_right And.left
  exact ⟨_, _, ((q i).tri g m).prev, by rw [Angles.h_unshift, σ_h s (g.cone m _)]; simpa [Obj.Hom.cone] using b, by simpa [σ_h s m] using a⟩

theorem rank_face (E : Cx Ω (Finset I)) {X x y z} (g : E.In C.cls) (g' : Cx.In ⟨E.ι, E.d, X, E.dd, x, y, z⟩ C.cls) (b b' : Bool) (pos : 0 ≤ r)
    (t : ∀ S T, (k ∈ S ↔ b) → (k ∈ T ↔ b') → S.erase k = T.erase k → (∀ θ, C.table w θ T = r * C.table w θ S) ∧ ∀ n, X n T = E.sub n S) (θ) :
    C.rank (w.face k b') θ ⟨E.ι, E.d, X, E.dd, x, y, z⟩ = r * C.rank (w.face k b) θ E := by
  let R (b : Bool) : Finset I := {i | i = k ∧ b}
  have d b : Disjoint (R b) {k}ᶜ := by simp +contextual [R, disjoint_left]
  have e b S : S \ {k}ᶜ = R b ↔ (k ∈ S ↔ b) := by simp [R, Finset.ext_iff]; grind
  obtain ⟨D, h, o, o'⟩ := exists_steady_datum (stable_face s k b) C θ (d b) (fun S n => ite_eq_right (mt (e b S).2 n)) E ⟨E.ι, E.d, X, E.dd, x, y, z⟩
  have h' : Steady C (w.face k b') θ D (.mk r pos * (1 : ℕ → NNReal) ·) {k}ᶜ 0 (R b') :=
    ⟨h.μ_eq, fun _ => stable_face s .., (Finite.exists_le fun S => (w.face k b' S).1).imp fun _ h _ => h, h.sound, h.natural.mul _, h.window, d b', fun T => by
      by_cases m : k ∈ T ↔ b'
      · have n : k ∈ T.erase k ∪ R b ↔ b := by simp [R]
        refine ((h.table (T.erase k ∪ R b)).mul r).congr fun i j => ?_
        have := (t _ T n m (by ext; simp [R]; tauto)).1 (θ + j * π)
        simp only [Datum.table, table, face, e, m, n, ite_true, show {k}ᶜ \ (T.erase k ∪ R b) = {k}ᶜ \ T by ext; simp [R]; tauto] at this ⊢
        rw [this]; simp; ring
      · simpa only [Datum.table, table, face, e, m, ite_false, mul_zero, zero_mul, zero_div, sub_zero] using Null.zero⟩
  obtain ⟨_, sound⟩ := h.sound
  have same i : (D i).h {k}ᶜ 0 (R b') 0 ⟨E.ι, E.d, X, E.dd, x, y, z⟩ = (D i).h {k}ᶜ 0 (R b) 0 E := h_same _ _ E fun n S l => by
    rw [(sound i).test_coins] at l ⊢
    have : k ∉ S := by simpa using l
    exact (t _ _ (by simp [R, this]) (by simp [R, this]) (by ext; simp [R]; tauto)).2 n
  simpa using tendsto_nhds_unique (h'.tendsto g' o' 0) (((h.tendsto g o 0).const_mul r).congr fun i => by simp [same i])

variable (pos : 0 < r) (eq : ∀ S, k ∉ S → w (insert k S) = (r * (w S).1, (w S).2))
include pos eq

local notation "σ₀" => C.σ P (w.face k false)
local notation "σ₁" => C.σ P (w.face k true)

theorem glue {A E Q : QuasiIsoClass (C.within P)} (t : Tri A E Q) : ∃ E', ∀ B R, Tri B E' R → ∃ A' Q', Tri A' E Q' ∧ ∀ θ,
    (σ₀ + σ₁).h θ A' ≤ (1 + r / C.μ k) * (σ₀).h θ A + (σ₁).h θ B ∧ (σ₀ + σ₁).h θ Q' ≤ (1 + r / C.μ k) * (σ₀).h θ Q + (σ₁).h θ R := by
  obtain ⟨A, E, f, a, e, rfl, rfl, rfl⟩ := QuasiIsoClass.exists_hom t
  have a' : (tails A k).In (C.within P) := fun n S => (a n _).imp_left (C.cls_mono (S.erase_subset k) ·)
  let f' : (tails A k).Hom E := ⟨f.mat, f.comm, fun h => f.mem (A.mono _ (erase_subset ..) h)⟩
  refine ⟨cl _ f'.cone, fun _ _ t => ?_⟩
  obtain ⟨B, G, g, b, m, rfl, same, rfl⟩ := QuasiIsoClass.exists_hom t
  have b' := isIn_upper b k
  let g' : (upper B k).Hom G := ⟨g.mat, g.comm, fun h => g.mem (by dsimp only at h; split_ifs at h; exacts [h, by simp [Lin.Sub.mem_bot.1 h]])⟩
  obtain ⟨A', u, v⟩ := coassoc (f'.tri a' e) (same ▸ g'.tri b' m)
  refine ⟨A', _, v, fun θ => ?_⟩
  have st := stable_face s k
  have z := (div_pos pos (C.μ_pos k)).le
  have key (E : Cx Ω (Finset I)) {X x y z} (g : E.In (C.within P)) (g' : Cx.In ⟨E.ι, E.d, X, E.dd, x, y, z⟩ (C.within P)) (b : Bool)
      (t : ∀ S, (k ∈ S ↔ b) → ∀ n, X n S = E.sub n S) : (C.σ P (w.face k b)).h θ (cl _ ⟨E.ι, E.d, X, E.dd, x, y, z⟩) = (C.σ P (w.face k b)).h θ (cl _ E) := by
    rw [σ_h (st b) g, σ_h (st b) g', rank_face s E (isIn_cls g) (isIn_cls g') b b zero_le_one, one_mul]
    intro S T p q e
    obtain rfl : S = T := by ext i; have := Finset.ext_iff.1 e i; simp at this; by_cases i = k <;> simp [*]
    exact ⟨by simp, t S p⟩
  have e₁ : (σ₀).h θ (cl _ (tails A k)) = _ := key A a a' false (by simp +contextual)
  have e₂ : (σ₀).h θ (cl _ f'.cone) = _ := key f.cone (a.cone e f) (a'.cone e f') false (by simp +contextual)
  have e₃ : (σ₁).h θ (cl _ (upper B k)) = _ := key B b b' true (by simp +contextual)
  have e₄ : (σ₁).h θ (cl _ g'.cone) = _ := key g.cone (b.cone m g) (b'.cone m g') true (by simp +contextual)
  have e₅ θ : (σ₀).h θ (cl _ (upper B k)) = 0 := (σ_h (st _) b' θ).trans <|
    rank_eq_zero (st _) (isIn_cls b') (fun S => by by_cases c : k ∈ S <;> simp [face, h_upper, c]) θ
  have e₆ : (σ₁).h θ (cl _ (tails A k)) = r / C.μ k * (σ₀).h θ (cl _ A) := by
    rw [σ_h (st _) a, σ_h (st _) a']
    refine rank_face s A (isIn_cls a) (isIn_cls a') false true z (fun S T p q e => ?_) θ
    replace p : k ∉ S := by simpa using p
    obtain rfl : insert k S = T := by rw [← erase_eq_of_notMem p, e, insert_erase (by simpa using q)]
    exact ⟨fun θ => by simp only [table, unit, eq S p, prod_insert p]; ring, by simp [p]⟩
  have t := (σ₀).h_le (g'.tri b' m).next θ
  rw [Angles.h_shift, e₅, same] at t
  simp only [Angles.add_h]
  exact ⟨by linarith [(σ₀).h_le u θ, (σ₁).h_le u θ, e₅ θ], by linarith [mul_nonneg z ((σ₀).h_nonneg θ (cl _ f.cone))]⟩

omit pos eq in
theorem le_faces (k) : C.σ P w ≤ C.σ P (w.face k false) + C.σ P (w.face k true) := by
  have st := stable_face s k
  refine ⟨fun X => ?_, fun θ X => ?_⟩ <;> obtain ⟨E, e, rfl⟩ := X.exists_eq
  · simp only [Angles.add_Z, σ_Z s e, σ_Z (st _) e, charge, ← sum_add_distrib]
    exact sum_congr rfl fun S _ => by by_cases c : k ∈ S <;> simp [Weight.val, face, c]
  · simpa only [Angles.add_χ, σ_χ s e, σ_χ (st _) e] using χ_faces s (isIn_cls e) k θ

theorem eq_faces (p : ∀ k, Movable (C.sites k) P) : C.σ P w = σ₀ + σ₁ := by
  have l := le_faces (C := C) (P := P) s k
  refine l.antisymm ⟨fun E => (l.1 E).symm, fun θ E => le_of_forall_pos_le_add fun ε e => ?_⟩
  have z := (div_pos pos (C.μ_pos k)).le
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (3 * (2 + r / C.μ k))
  obtain ⟨_, _, t, a, q⟩ := gaps (stable_face s k false) p E θ d
  obtain ⟨E', h⟩ := glue s pos eq t
  obtain ⟨_, _, t, b, u⟩ := gaps (stable_face s k true) p E' θ d
  obtain ⟨A, Q, t, h⟩ := h _ _ t
  have x := (h θ).1
  have y := (h (θ - π)).2
  grw [a, b] at x; grw [q, u] at y
  generalize σ₀ + σ₁ = ρ, C.σ P w = τ at *
  have := τ.χ_add_le_left t θ; have := τ.h_nonneg θ A; have := τ.h_nonneg (θ - π) Q
  simp only [Angles.h, sub_add_cancel] at *
  linarith [ρ.χ_le t θ, l.2 θ A, l.2 (θ + π) A, l.2 (θ - π) Q]

theorem cuts_faces (c₀ : (σ₀).HasCuts) (c₁ : (σ₁).HasCuts) : (σ₀ + σ₁).HasCuts := fun E θ ε e => by
  have z := (div_pos pos (C.μ_pos k)).le
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (2 + r / C.μ k)
  have le : δ ≤ ε := by nlinarith
  obtain ⟨_, _, t, a, q⟩ := c₀ E θ δ d
  obtain ⟨E', h⟩ := glue s pos eq t
  obtain ⟨_, _, t, b, u⟩ := c₁ E' θ δ d
  obtain ⟨A, Q, t, h⟩ := h _ _ t
  have int {X Y Z} {U : Set ℝ} (h : ∀ θ, (σ₀ + σ₁).h θ X ≤ (1 + r / C.μ k) * (σ₀).h θ Y + (σ₁).h θ Z) (a : ∫ θ in U, (σ₀).h θ Y ≤ δ)
      (b : ∫ θ in U, (σ₁).h θ Z ≤ δ) : ∫ θ in U, (σ₀ + σ₁).h θ X ≤ ε := by
    have i (ρ : Angles (QuasiIsoClass (C.within P))) X := (ρ.integrable_h X).integrableOn (s := U)
    refine (MeasureTheory.integral_mono (i _ X) (((i _ Y).const_mul _).fun_add (i _ Z)) h).trans ?_
    grw [MeasureTheory.integral_add ((i _ Y).const_mul _) (i _ Z), MeasureTheory.integral_const_mul, a, b]; linarith
  exact ⟨A, Q, t, (Angles.above_anti _ A (by linarith)).trans (int (h · |>.1) a b), (Angles.below_mono _ Q (by linarith)).trans (int (h · |>.2) q u)⟩

end SteinbergForms.Descent.CoinSiteAssignment
