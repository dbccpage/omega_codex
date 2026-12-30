import Gln.GaussianModel.RankTwo.Descent.DirectImage.ImageTerm

noncomputable section
namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls
set_option linter.unusedSectionVars false
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {T₀ T₂ T R : Set Site} {t : Finset (Sys Ω)}
  {τ a' ε θ γ δ c e : ℝ} {D : ThickenedDiagonal S T₀ t τ a' ε} {Y : Presented k S} {f : SitedFieldEmbedding S.const.lin k} {P : Set Site → k.Sub Unit → ℝ → k.Sub Unit → Prop} {A B A₀ : Ω.Sub Unit} {K : (Fun k).Sub Unit}

variable (D Y f) in
def ThickenedDiagonal.Tests (T : Set Site) (A : Ω.Sub Unit) (γ θ : ℝ) : Prop := ∃ (M : Y.Meaning f) (Z : _) (U : _) (z : ℝ) (l : _), On T Z ∧ rk Z < 1 ∧ 0 < z ∧
  M.SpansAt T Z U z ((1 - θ) * z) ∧ D.Pure (A ⊔ Z) (2 * γ) θ ∧ (1 - γ) * (z * D.κ' l) ≤ (sys (D.N' l) (D.A' l) * sys ⊤ Z).hull S.const (z * D.κ' l) ∧
    (sys D.N D.A * sys ⊤ A * (sys (D.N' l) (D.A' l) * sys ⊤ Z)).hull S.const (2 * (z * D.κ' l)) ≤ (1 + γ) * (z * D.κ' l)

theorem ThickenedDiagonal.Pure.mono (h : D.Pure A c θ) (l : γ ≤ c) : D.Pure A γ θ := fun _ _ m i s =>
  h _ _ m i (s.trans (mul_le_mul_of_nonneg_right l (mul_nonneg (mul_nonneg (exc_nonneg ..) (exc_nonneg ..)) (sub_nonneg.2 (rk_le_one _)))))

namespace Core
variable (C : Core D Y f P T₂ A₀ c γ θ)

def I : (Fun k).Sub Unit := C.U ⊓ up f D.N ⊓ (Fun.const k Y.source ⊓ C.G ⊔ C.L)

def ker : (Fun k).Sub Unit := up f (D.A ⊔ A₀) ⊔ C.K

theorem I_sup : C.I ⊔ C.L = Fun.const k Y.source ⊓ C.G ⊔ C.L := by
  rw [I, inf_comm, inf_sup_assoc_of_le _ le_sup_right]
  exact inf_eq_left.2 (sup_le C.span le_sup_right)

theorem const_free : consts k (C.U ⊓ up f D.N) := Class.inf _ C.const_U (up_mem f D.const)
theorem const_I : consts k C.I := Class.inf _ C.const_free (Class.sup _ (Class.inf _ (by simp) C.mem_G) C.mem_L)

theorem facts : Disjoint (T₀ ∪ D.T ∪ D.T') C.T ∧ On (Y.sites ∪ C.T) C.U ∧ On D.T C.G ∧ On (Y.sites ∪ C.T ∪ D.T) C.L ∧
    On (Y.sites ∪ C.T ∪ D.T) C.I ∧ On (Y.sites ∪ C.T ∪ D.T ∪ T₂) C.ker :=
  have ⟨u, g, l, _⟩ := C.on
  ⟨C.off, u, g, l, by unfold I; placed [D.on_N, Y.on_source], by unfold ker; placed [D.on_A, C.on_A₀]⟩

theorem le_share (h : D.NearlyGeneratesRight c θ) (l) : (1 - θ) * D.ρ l ≤ exc (C.G ⊓ up f (D.N' l)) (up f (D.B l)) := by
  obtain ⟨G, e⟩ := (SitedFieldEmbedding.range_apply _).1 C.mem_G
  simpa only [e, fn_eq] using h l f (C := G) (On.mono (by simpa [← e] using C.on.2.1) (Set.disjoint_union_left.1 D.off').2.subset_compl_right) (by rw [e, fn_eq]; exact C.G_le) (by simpa [← e] using C.rk_G)

theorem lower (h : D.Tests Y f T A γ θ) (firm : D.NearlyGeneratesRight c θ) (le : ε ≤ θ) (θ0 : 0 ≤ θ) (γ0 : 0 ≤ γ) (δ0 : 0 ≤ δ) (s : Y.sites ⊆ T₀) (sT : T ⊆ T₀ \ Y.sites)
    (a : On (T₀ \ (Y.sites ∪ T)) A) (kK : consts k K) (lK : K ≤ C.U ⊓ up f D.N) (oK : On (T ∪ D.T')ᶜ K) (rel : D.Rel Y f K A (δ * (1 - rk A))) :
    (1 - δ - 7 * θ) * (D.expect Y * (1 - rk A)) ≤ exc C.I (up f (D.A ⊔ A) ⊔ K) := by
  have E0 := D.expect_pos Y
  obtain v0 | v0 := (sub_nonneg.2 (rk_le_one A)).eq_or_lt
  · simp [← v0]
  obtain big | big := le_total (1 - δ - 7 * θ) 0
  · exact (mul_nonpos_of_nonpos_of_nonneg big (by positivity)).trans (exc_nonneg ..)
  obtain ⟨M, Z, _, z, l, oZ, w0, z0, spans, pure, flat, up'⟩ := h
  obtain ⟨_, _, _, _, _, _, _⟩ := D.facts l
  obtain ⟨_, _, _, _, _, -⟩ := C.facts
  have ⟨a0, a1, κ0⟩ := And.intro D.rank_pos (And.intro (D.rank_pos' l) (D.later l).pos)
  rw [← sub_pos] at w0
  have Λ0 : 0 < z * D.κ' l := by positivity
  have e₁ : exc D.N (D.A ⊔ A) = _ := rankModulo_sup_eq_mul_corank (by placed) (by placed)
  have e₂ : exc (D.N' l) (D.A' l ⊔ Z) = _ := rankModulo_sup_eq_mul_corank (by placed) (by placed)
  have ⟨o₁, o₂, o₃, o₄⟩ : On (T ∪ D.T')ᶜ D.N ∧ On (T ∪ D.T')ᶜ (D.A ⊔ A) ∧ On (T ∪ D.T')ᶜᶜ (D.N' l) ∧ On (T ∪ D.T')ᶜᶜ (D.A' l ⊔ Z) :=
    ⟨by placed, by placed, by placed, by placed⟩
  rw [sys_mul (D.on_N' l) (D.on_A' l) (by simp) (by placed), inf_top_eq] at flat up'
  rw [sys_mul D.on_N D.on_A (by simp) (by placed), inf_top_eq, sys_mul o₁ o₂ o₃ o₄, Sys.hull_sys, excess_inf_sup_of_on_compl₂ o₁ o₂ o₃ o₄, e₁, e₂, div_le_iff₀ (by positivity)] at up'
  rw [Sys.hull_sys, e₂, le_div_iff₀ (by positivity)] at flat
  obtain ⟨J, oJ, m⟩ : ∃ J, On (Y.sites ∪ C.T)ᶜ J ∧ IsMinimiser S.const (2 * (z * D.κ' l)) (D.N ⊓ D.N' l) (D.A ⊔ A ⊔ (D.A' l ⊔ Z)) J :=
    ⟨_, on_minimiser (by positivity) (by placed) (by placed), isMinimiser (Class.inf _ D.const (D.const' l)) (by positivity) _⟩
  have low := (le_unnormalisedHull_inf_sup S.rich Λ0.le (D.const' l) D.const o₃ o₄ (by simpa using o₁) (B := D.A ⊔ A) (by simpa using o₂)).trans (rawHull_le Λ0.le m.mem)
  rw [inf_comm, sup_comm _ (D.A ⊔ A), e₁] at low
  rw [m.eq] at up'
  have e₃ : 1 - rk (A ⊔ Z) = (1 - rk A) * (1 - rk Z) := by rw [Indep.rk_sup (by placed)]; ring
  have small := pure l J m.mem m.le (le_of_mul_le_mul_left (by rw [sup_sup_sup_comm, e₃]; linarith [mul_le_mul_of_nonneg_right flat (mul_pos a0 v0).le]) Λ0)
  have kN := up_mem f (D.const' l)
  have left := count (Fun.const k).rich_range Λ0.le C.const_U (up_mem f D.const) kN C.const_I kK (up_mem f m.mem) inf_le_left lK (by placed) ((up f).on o₁)
    ((up f).on o₂) (by placed) oK ((up f).on o₃) ((up f).on o₄) (by placed) (by placed) (by placed) (flat.trans (rawHull_up f (D.const' l) Λ0.le _).ge)
  rw [← Hom.map_inf (up f).toHom, ← Hom.map_sup (up f).toHom (D.A ⊔ A), Emb.excess_hom_eq, Emb.excess_hom_eq, Emb.excess_hom_eq, e₁] at left
  have rL := C.rel_L.mul (by placed) (by placed) (by simp) a
  rw [bot_sup_eq] at rL
  have right := (((Obeys.const (Y := Y) (f := f) (A := D.B l ⊔ (A ⊔ Z)) m.mem (by placed) (by placed)).mono (Class.inf _ C.const_U (up_mem f m.mem))
    (inf_le_inf_right _ C.U_le) small).sup ((rel.sup rL (by placed) (by placed)).mul (by placed) (by placed) (by placed) oZ l)).congr
    (B := Z ⊔ (D.B l ⊔ A)) (by ac_rfl) le_rfl |>.spans spans (Class.inf _ C.mem_G kN) (by placed) (by placed)
  have same : exc (Fun.const k Y.source ⊓ (C.G ⊓ up f (D.N' l))) (C.U ⊓ up f J ⊔ (K ⊔ C.L) ⊓ up f (D.N' l)) ≤
      exc (C.I ⊓ up f (D.N' l)) (C.U ⊓ up f J ⊔ K ⊓ up f (D.N' l)) := by
    refine (excess_mono₃ ?_ ?_).trans (excess_sup_right_le _ _ (C.L ⊓ up f (D.N' l)))
    · rw [← Indep.sup_inf (by placed) (by placed), C.I_sup, ← inf_assoc]; exact inf_le_inf_right _ le_sup_left
    · rw [Indep.sup_inf (by placed) (by placed), sup_assoc]
  have all := right.trans (same.trans left)
  rw [Hom.map_sup _ (D.B l), rankModulo_sup_eq_mul_corank (by placed) (by placed), Emb.rk_eq, e₃] at all
  have g := C.le_share firm l
  have q := (mul_le_mul_of_nonneg_right (by linarith : 1 - θ ≤ 1 - ε) (by have := D.mass_pos; positivity)).trans (D.ρ_mem l).1
  have ⟨u0, r0, ρ0⟩ := And.intro Y.pos (And.intro (exc_nonneg C.I (up f (D.A ⊔ A) ⊔ K)) (exc_nonneg _ _ : 0 ≤ D.ρ l))
  have p : 0 < z * D.κ' l * exc (D.N' l) (D.A' l) * (1 - rk Z) := by positivity
  have t₁ := mul_le_mul_of_nonneg_left up' (rk_nonneg C.U)
  have t₂ := mul_le_mul_of_nonneg_left C.rk_U (mul_pos p v0).le
  have t₃ := mul_le_mul_of_nonneg_left g (mul_nonneg (by linarith : 0 ≤ 1 - θ) (by positivity : 0 ≤ Y.unit * z * (1 - rk Z) * (1 - rk A)))
  have t₄ := mul_le_mul_of_nonneg_left q (mul_nonneg (by linarith : 0 ≤ 1 - δ - 4 * θ) (by positivity : 0 ≤ Y.unit * z * (1 - rk Z) * (1 - rk A)))
  have t₅ : 0 ≤ θ * θ * (Y.unit * z * (1 - rk Z) * (1 - rk A)) * D.ρ l := by positivity
  have t₆ := mul_nonneg p.le (by positivity : 0 ≤ γ * exc C.I (up f (D.A ⊔ A) ⊔ K) + θ * (δ + 4 * θ) * D.expect Y * (1 - rk A))
  refine le_of_mul_le_mul_left ?_ p
  unfold ThickenedDiagonal.expect at t₂ t₆ ⊢
  linarith only [all, t₁, t₂, t₃, t₄, t₅, t₆]

def Holds (R : Set Site) (A : Ω.Sub Unit) (e : ℝ) : Prop := ∀ K δ, 0 ≤ δ → consts k K → K ≤ C.U ⊓ up f D.N → On (R ∪ D.T')ᶜ K → D.Rel Y f K A δ →
  exc K (C.ker ⊔ up f A) ≤ (δ + e) * (D.expect Y * (1 - rk A₀))

theorem holds (h : D.Tests Y f T (A₀ ⊔ A) γ θ) (firm : D.NearlyGeneratesRight c θ) (le : ε ≤ θ) (θ0 : 0 ≤ θ) (γ0 : 0 ≤ γ) (s : Y.sites ⊆ T₀) (sT : T ⊆ T₀ \ Y.sites)
    (s₂ : T₂ ⊆ T₀ \ (Y.sites ∪ T)) (a : On (T₀ \ (Y.sites ∪ T ∪ T₂)) A) (v0 : rk A < 1) :
    C.Holds (T ∪ T₂) A (11 * θ * (1 - rk A)) ∧ (1 - 8 * θ) * (D.expect Y * (1 - rk A₀)) ≤ exc C.I C.ker := by
  rw [← sub_pos] at v0
  obtain ⟨_, _, _, _, -⟩ := D.facts ∅
  obtain ⟨_, _, -, -, _, _⟩ := C.facts
  have ⟨_, a₀⟩ := And.intro C.on.2.2.2 C.on_A₀
  have e : 1 - rk (A₀ ⊔ A) = (1 - rk A₀) * (1 - rk A) := by rw [Indep.rk_sup (by placed)]; ring
  have ek : up f (D.A ⊔ (A₀ ⊔ A)) ⊔ C.K = C.ker ⊔ up f A := by simp only [ker, Hom.map_sup]; ac_rfl
  have rK := C.rel_K.mul (by placed) (by placed) (by placed) a
  refine ⟨fun K δ δ0 kK lK oK rel => ?_, le_of_mul_le_mul_right ?_ v0⟩
  · obtain ⟨δ, δ1, rfl⟩ : ∃ x, 0 ≤ x ∧ x * (1 - rk A) = δ := ⟨_, div_nonneg δ0 v0.le, div_mul_cancel₀ _ v0.ne'⟩
    have r := rel.mul (by placed) (by placed) (by placed) a₀
    rw [sup_comm] at r
    have kS := Class.sup _ C.const_K kK
    have low := (C.lower h firm le θ0 γ0 (add_nonneg θ0 δ1) s sT (by placed) kS (sup_le C.K_le lK) (by placed)
      ((rK.sup r (by placed) (by placed)).mono kS le_rfl (by rw [e]; linarith))).trans (excess_mono₃ inf_le_left le_rfl)
    rw [← sup_assoc _ C.K, ek, exc_sup_eq_sub_of_le lK, rankModulo_sup_eq_mul_corank (by placed) (by placed), Emb.rk_eq, e] at low
    have : exc _ C.ker * _ ≤ _ := mul_le_mul_of_nonneg_right C.rank v0.le
    linarith
  · have low := C.lower h firm le θ0 γ0 θ0 s sT (by placed) C.const_K C.K_le (by placed) (by rwa [e, ← mul_assoc])
    rw [ek, rankModulo_sup_eq_mul_corank (by placed) (by placed), Emb.rk_eq, e] at low
    linarith

variable {C}

theorem Holds.move {e'} (h : C.Holds R A e) (θ1 : 3 * θ ≤ 1) (s : Y.sites ⊆ T₀) (a : On (Y.sites ∪ C.T ∪ D.T ∪ D.T' ∪ T₂)ᶜ A)
    (b : On (Y.sites ∪ C.T ∪ D.T ∪ D.T' ∪ T₂)ᶜ B) (le : e + 2 * dist A B ≤ e') : C.Holds R B e' := by
  intro K δ δ0 kK lK oK rel
  obtain ⟨-, _, -, -, -, _⟩ := C.facts
  have h₁ := h K _ (add_nonneg δ0 (exc_nonneg B A)) kK lK oK (rel.move (lK.trans inf_le_right) s (by placed) (by placed))
  have h₂ := excess_kernel_inf_sup (N := ⊤) (M := C.U ⊓ up f D.N) (B := C.ker) (by simp) ((up f).on a) ((up f).on b) (by placed [D.on_N]) (by placed)
  have h₃ := excess_triangle₄ K (C.U ⊓ up f D.N ⊓ (C.ker ⊔ up f A)) (C.ker ⊔ up f B)
  rw [top_inf_eq, top_inf_eq, sup_comm, sup_comm (up f B), Emb.excess_hom_eq] at h₂
  rw [excess_inf_right_of_le₂ lK, h₂] at h₃
  have p := mul_nonneg (D.expect_pos Y).le (sub_nonneg.2 (rk_le_one A₀))
  have r : exc _ C.ker ≤ 2 * _ := C.rank.trans (mul_le_mul_of_nonneg_right (by linarith) p)
  rw [dist_eq_excess_add_excess] at le
  linarith [mul_le_mul_of_nonneg_left r (exc_nonneg A B), mul_le_mul_of_nonneg_right le p, mul_nonneg (exc_nonneg B A) p]

end Core
end RankTwoForms.Descent.Image
