import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.FiniteDepthLengths
import Gln.GaussianModel.SteinbergForms.Theta.Types

noncomputable section
namespace SteinbergForms.Local.Slow
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Set Theta Sections
open scoped Topology
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {σ : Scale} {n : ℕ} {H Δ A I J : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]}
  (𝒮 : Sections σ A toH mat) {k K L : Lin} [Tensor k] [Tensor L] [Tensor K] [ValuedField K] [AdicField σ K] [Finite J] {e η w w' ε b B : ℝ} {N : Set H} {q q' : J → A × ℝ}

variable (K e η w w' N q q') in
def Weaker : Prop := N ∈ 𝓝 1 ∧ ∀ C ≥ 1, ∀ᶠ θ in atTop, ∀ {D g g' U U' S S' y y'} {M : 𝒮.Reader _ S g w} {M' : 𝒮.Reader _ S' g' w'}, 2 * θ / η ≤ D →
  M.Good y id U C D → M'.Good y' id U' C D → Covers toH mat N C D g U g' U' → ∀ Y : J → K.Sub Unit,
    Local.test (fun j => M'.mat y' (q' j)) Y θ ≤ Local.test (fun j => M.mat y (q j)) Y θ + e

variable (K) in
theorem weaker (p : 0 < e) : ∃ h > 0, ∀ {J : Type} [Finite J] (a : J → A), ∃ N, N ∈ 𝓝 1 ∧ ∀ {w w' η} {q q' : J → A × ℝ}, 0 < w → w' ∈ Icc w ((1 + h) * w) → η ∈ Ioc 0 1 →
    (∀ j, (q j).1 = a j ∧ (q' j).1 = a j ∧ (q' j).2 ≤ (q j).2 - η) → ∀ {α : Type} [Finite α] (f : α → J), Weaker 𝒮 K e η w w' N (fun j => q (f j)) fun j => q' (f j) := by
  have z : 0 < e / 4 := by positivity
  obtain ⟨h, h0, X⟩ := 𝒮.cong _ z
  refine ⟨h, h0, fun a => ⟨_, X a, fun {w w' η q q'} w0 ⟨w1, w2⟩ ⟨η0, η1⟩ o α _ f => ⟨X a, fun C C1 => ?_⟩⟩⟩
  obtain ⟨ν, rfl⟩ : ∃ ν : _ → ℝ, q = fun j => (a j, ν j) := ⟨_, funext fun j => Prod.ext (o j).1 rfl⟩
  obtain ⟨ν', rfl⟩ : ∃ ν : _ → ℝ, q' = fun j => (a j, ν j) := ⟨_, funext fun j => Prod.ext (o j).2.1 rfl⟩
  obtain ⟨B, L, B0⟩ := ((eventually_all.2 fun j => eventually_ge_atTop (ν j)).and (eventually_ge_atTop 0)).exists
  have E : 0 ≤ 6 * B * C := by positivity
  filter_upwards [eventually_gt_atTop (6 * B * C), (tendsto_const_nhds.div_atTop tendsto_id (a := 6 * B * C)).eventually_le_const z]
  rintro θ l s D g g' U U' S S' y y' M M' d G G' ⟨δ, ⟨u, m, rfl⟩, sh⟩ Y
  have t := E.trans_lt l
  rw [div_le_iff₀ η0] at d
  have D0 : 0 < D := by nlinarith
  refine (((m _ δ w0 (by nlinarith) w2 C1 (fun j => G.reads (a j, ν j)) (fun j => G'.reads (a j, ν' j)) (fun r ⟨i, j⟩ => ⟨G'.periodic r j,
    G'.bdd.imp fun _ => .imp_right fun k x m => k x (G'.anti (by linarith) m), (G'.anti (by linarith)).trans (sh _ ⟨by linarith, by linarith⟩)⟩) t (by nlinarith)
    fun j => .inr (by dsimp only [id]; refine ⟨?_, ?_, ?_⟩ <;> nlinarith [L j, (o j).2.2])).comap f).test_le Y (fun _ => (G.reads _).int) (fun _ => (G'.reads _).int) t E).trans ?_
  grw [test_add_le _ _ t E]; rw [id] at s; linarith

namespace Weaker
variable {𝒮} {𝒱 : Ultrafilter I} {V : ValuedPow 𝒱 1 K} {g : I → H} {U : I → Tubes n} {x : Family V.K A} (h : Weaker 𝒮 K e η w w' N q q') (p : 0 < e)
  (c : 𝒮.Converges V g U x) {Y : I → J → K.Sub Unit} {Z : J → V.K.Sub Unit} (m : ∀ j, ∃ _ : HasLim (K := fun _ => K) (Y · j), V.lim (Y · j) = Z j)
include h p c m

theorem upper : ∀ᶠ C in atTop, ∀ᶠ θ in atTop, ∀ D ≥ 2 * θ / η, ∀ᶠ i in 𝒱, ∀ {g' U' S y} {M : 𝒮.Reader _ S g' w'}, M.Good y id U' C D →
    Covers toH mat N C D (g i) (U i) g' U' → Local.test (fun j => M.mat y (q' j)) (Y i) θ ≤ 1 - ((x w).comap q).count Z + 2 * e := by
  obtain ⟨C, M, -, G, L⟩ := c w
  choose _ m using m
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 1] with C a b
  filter_upwards [h.2 C b, eventually_gt_atTop 0] with θ h t D d
  filter_upwards [G D, (limTest_le_iff (a := fun i j => (M i).mat () (q j)) (Y := Y)).1 le_rfl θ t _ (lt_add_of_pos_right _ p)] with i G T g' U' S y M' G' cov
  rw [← funext m, L q Y]; linarith [h d (G.mono a le_rfl) G' cov (Y i)]

theorem lower : ∀ᶠ C in atTop, ∀ᶠ θ in atTop, ∀ D ≥ 2 * θ / η, ∀ᶠ i in 𝒱, ∀ {g' U' S y} {M : 𝒮.Reader _ S g' w}, M.Good y id U' C D →
    Covers toH mat N C D g' U' (g i) (U i) → 1 - ((x w').comap q').count Z ≤ Local.test (fun j => M.mat y (q j)) (Y i) θ + 2 * e := by
  obtain ⟨C, M, -, G, L⟩ := c w'
  choose _ m using m
  obtain ⟨s, s0, T⟩ := (le_limTest_iff (𝒱 := 𝒱) (a := fun i j => (M i).mat () (q' j)) (Y := Y)).1 le_rfl _ (sub_lt_self _ p)
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 1] with C a b
  filter_upwards [h.2 C b, eventually_ge_atTop s] with θ h t D d
  filter_upwards [G D, T] with i G T g' U' S y M' G' cov
  rw [← funext m, L q' Y]; linarith [h d G' (G.mono a le_rfl) cov (Y i), T.trans (test_mono _ _ s0 t)]

theorem self (C) {θ} (t : 0 < θ) : ∀ᶠ D in atTop, ∀ᶠ i in 𝒱, ∀ {S y} {M : 𝒮.Reader _ S (g i) w'}, M.Good y id (U i) C D →
    Local.test (fun j => M.mat y (q' j)) (Y i) θ ≤ 1 - ((x w).comap q).count Z + 2 * e := by
  obtain ⟨C', X, a, z⟩ := ((h.upper p c m).and ((eventually_ge_atTop C).and (eventually_ge_atTop 0))).exists
  obtain ⟨Θ, X, b⟩ := (X.and (eventually_ge_atTop θ)).exists
  exact (eventually_ge_atTop _).mono fun D d => (X D d).mono fun i X _ _ _ G => (test_mono _ _ t b).trans (X (G.mono a le_rfl) ((Shift.refl G.anti z).covers h.1))

end Weaker

omit [SteinbergRankThree.Datum] in
theorem countIn_eq {K : Lin} [Tensor K] {j : SitedFieldEmbedding k L} {j' : SitedFieldEmbedding k K} {x x'} (h : HaveSameType j j' (fun _ : Unit => x) fun _ => x') (p : Pattern k A) {t} (l : 0 ≤ t) (ν W) :
    ((p.map j').config x' t ν).countIn (p.map j').mark (j' W) = ((p.map j).config x t ν).countIn (p.map j).mark (j W) := by
  convert (h.sameCounts () (add_pos_of_pos_of_nonneg p.degree_pos l) (fun a : Option _ => a.elim (p.probe, ν) fun a => (p.site a, p.order a - t)) (·.elim W p.mark)).symm using 1 <;>
    exact congrArg _ (funext fun a => by cases a <;> rfl)

structure Compared (e θ : ℝ) (Y : J → K.Sub Unit) (Z : K.Sub Unit) (a b c : Config K (Option J)) : Prop where
  bot : c.countIn Y ⊥ ≤ b.countIn Y ⊥ + 4 * e
  mass : b.mass ≤ c.mass + 4 * e
  le (X) : c.mass * ValuedField.excMod θ X Z ≤ b.countIn Y ⊥ + b.countIn Y ⊤ - a.countIn Y Z - c.countIn Y X + c.mass * rk X + 12 * e

variable {𝒮} in
theorem compared {𝒱 : Ultrafilter I} {V : ValuedPow 𝒱 1 K} {q q₀ q₁ q₂ : Option J → A × ℝ} {w₁ w₂ g U y} (h₀ : Weaker 𝒮 K e η w w₁ N q₀ q₁)
    (h₁ : ∀ {α : Type} [Finite α] (f : α → _), Weaker 𝒮 K e η w w₁ N (fun j => q (f j)) fun j => q₁ (f j))
    (h₂ : ∀ {α : Type} [Finite α] (f : α → _), Weaker 𝒮 K e η w₁ w₂ N (fun j => q₁ (f j)) fun j => q₂ (f j)) (e0 : 0 < e) (cy : 𝒮.Converges V g U y) (M T) :
    ∀ᶠ C in atTop, ∀ᶠ θ in atTop, ∀ {g' U' x}, 𝒮.Converges V g' U' x → (∀ᶠ i in 𝒱, 𝒮.Readable (U' i) C ∧
      Covers toH mat N C (2 * θ / η) (g i) (U i) (g' i) (U' i) ∧ Covers toH mat N C (2 * θ / η) (g' i) (U' i) (g i) (U i)) →
        Compared e θ M T ((y w).comap q₀) ((y w₂).comap q₂) ((x w).comap q) := by
  choose Y hY eY using fun a => V.exists_lim (M a)
  have mk {X : I → K.Sub Unit} {Z} (h : HasLim (K := fun _ => K) X) (e : V.lim X = Z) (a : Option J) :
      ∃ _ : HasLim (K := fun _ => K) fun m => a.elim (X m) (Y · m), (V.lim fun m => a.elim (X m) (Y · m)) = a.elim Z M := by
    cases a; exacts [⟨h, e⟩, ⟨hY _, eY _⟩]
  have mass (x : Config V.K (A × ℝ)) (q : Option J → A × ℝ) : 1 - ((x.comap fun _ : Unit => q none).count fun _ => ⊥) = (x.comap q).mass := by
    simp [Config.mass, Config.count_unique]
  obtain ⟨Z, hZ, eZ⟩ := V.exists_lim T
  have bot := mk (X := fun _ => ⊥) inferInstance V.lim_bot
  filter_upwards [h₀.upper e0 cy (Y := fun m a => a.elim (Z m) (Y · m)) (mk hZ eZ), (h₂ id).lower e0 cy (Y := fun m a => a.elim ⊥ (Y · m)) bot,
    (h₂ id).lower e0 cy (Y := fun m a => a.elim ⊤ (Y · m)) (mk inferInstance V.lim_top),
    (h₂ fun _ : Unit => none).lower e0 cy (Y := fun _ _ => ⊥) fun _ => ⟨inferInstance, V.lim_bot⟩] with C a₁ a₂ a₃ a₆
  filter_upwards [a₁, a₂, a₃, a₆, eventually_gt_atTop 0] with θ a₁ a₂ a₃ a₆ θ0 g' U' x cx near
  suffices key : ∀ X, ((x w).comap q).countIn M ⊥ ≤ ((y w₂).comap q₂).countIn M ⊥ + 4 * e ∧ ((y w₂).comap q₂).mass ≤ ((x w).comap q).mass + 4 * e ∧ _ from
    ⟨(key ⊥).1, (key ⊥).2.1, fun X => (key X).2.2⟩
  intro W
  obtain ⟨X, hX, eX⟩ := V.exists_lim W
  have probe {θ} := (h₁ fun _ : Unit => none).self e0 cx (Y := fun _ _ => ⊥) (fun _ => ⟨inferInstance, V.lim_bot⟩) C (θ := θ)
  obtain ⟨D, a₄, a₅, a₇, a₈, cD⟩ := (((h₁ id).self e0 cx (Y := fun m a => a.elim (X m) (Y · m)) (mk hX eX) C θ0).and ((probe (div_pos θ0 e0)).and
    ((probe θ0).and (((h₁ id).self e0 cx (Y := fun m a => a.elim ⊥ (Y · m)) bot C θ0).and (eventually_ge_atTop (2 * θ / η)))))).exists
  obtain ⟨m, ⟨R, c₁, c₂⟩, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, lim⟩ := (near.and <| (a₁ _ le_rfl).and <| (a₂ _ le_rfl).and <| (a₃ _ le_rfl).and <| a₄.and <| a₅.and <|
    (a₆ _ le_rfl).and <| a₇.and <| a₈.and <| ((V.tendsto_rk X).sub (tendsto_excMod V θ0 X Z)).eventually_le_const (lt_add_of_pos_right _ e0)).exists
  obtain ⟨S, Q, v, G⟩ := R (g' m) w₁ D
  have G' := G.mono le_rfl cD
  simp only [mass] at a₅ a₆ a₇
  have P := le_test_add_test_add_rank_sub (fun a => Q.mat v (q₁ a)) (Y · m) (X m) (Z m) θ0 e0 (add_le_add_left (a₅ G) e)
  have u₁ : _ ≤ 1 - ((y w).comap q₀).countIn M T + _ := a₁ G' c₁
  have u₂ : 1 - ((y w₂).comap q₂).countIn M ⊥ ≤ _ := a₂ G' c₂
  have u₃ : 1 - ((y w₂).comap q₂).countIn M ⊤ ≤ _ := a₃ G' c₂
  have u₄ : _ ≤ 1 - ((x w).comap q).countIn M W + _ := a₄ G
  have u₅ : _ ≤ 1 - ((x w).comap q).countIn M ⊥ + _ := a₈ G
  simp only [id, eX, eZ] at u₂ u₃ u₄ u₅ lim
  have one : rk (X m) - ValuedField.excMod θ (X m) (Z m) ≤ 1 := (sub_le_self _ (ValuedField.excMod_nonneg _ _)).trans (rk_le_one _)
  exact ⟨by linarith only [u₂, u₅], by linarith only [a₆ G' c₂, a₇ G], by
    linarith only [P, u₁, u₂, u₃, u₄, mul_le_mul_of_nonneg_left lim ((x w).comap q).mass_nonneg, mul_le_mul_of_nonneg_left one e0.le,
      mul_le_mul_of_nonneg_left ((x w).comap q).mass_le_one e0.le]⟩

end SteinbergForms.Local.Slow
