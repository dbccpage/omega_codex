import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Model.RelationMultiplication
import Gln.GaussianModel.RankTwo.Descent.Pairing.LowerBoundTransport

noncomputable section
namespace RankTwoForms.Same.Cuts.Model
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Descent Image Presented

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {Y : Presented k S}
  {M : Y.Meaning f} {R T T₀ : Set Site} {A Z : Ω.Sub Unit} {U J K Γ : k.Sub Unit} {a c e z δ ε μ : ℝ} {X : Sys (Fun k)} {t : Finset (Sys Ω)} {C : Y.Copy X T₀}

structure Late (O : C.Side f t a e) (R T : Set Site) (Z : Ω.Sub Unit) (z ε : ℝ) : Prop where
  countable : T₀.Countable
  sites : Y.sites ⊆ R ∧ R ⊆ T₀ ∧ T ⊆ T₀ ∧ Disjoint R T ∧ On T Z
  pos : 0 < X.rank
  le : e ≤ ε ∧ 0 ≤ ε ∧ ε ≤ 1 / 6 ∧ 1 ≤ z
  «over» : (sys ⊤ Z).Over S.const ⊤
  mem : sys ⊤ Z ∈ t
  hull : (1 - ε) * z ^ 2 ≤ S.hull (sys ⊤ Z) (fun _ => a) (z ^ 2)

theorem excess_top₃ {L : Lin} [Sited L] (A : L.Sub Unit) : exc ⊤ A = 1 - rk A := by simp [excess_of_ge₂]

namespace Late
variable {O : C.Side f t a e} (h : Late O R T Z z ε)
include h

theorem unit : Y.unit * O.ρ ∈ Set.Icc ((1 - ε) * (O.κ * exc O.N O.A * X.rank)) ((1 + ε) * (O.κ * exc O.N O.A * X.rank)) := by
  have p := mul_pos (mul_pos O.pos (Sys.over_sys.1 O.over).2.2) h.pos
  exact ⟨(le_div_iff₀ p).1 (by linarith [O.unit.1, h.le.1]), (div_le_iff₀ p).1 (by linarith [O.unit.2, h.le.1])⟩

theorem flat {N B : (Fun k).Sub Unit} (m : consts k N) (n : On (R ∪ C.T) N) (b : On (R ∪ C.T) B) :
    (1 - 3 * ε) * z ^ 2 * O.κ * (exc O.N O.A * (1 - rk Z)) * exc N B ≤ rawHull (consts k) (z ^ 2 * O.κ) (N ⊓ up f O.N) (B ⊔ up f (O.A ⊔ Z)) := by
  have ⟨_, _, _, _, _⟩ := h.sites; have ⟨e₁, ε0, _, z1⟩ := h.le; have ⟨kN, _, r⟩ := Sys.over_sys.1 O.over
  have := O.off; have := C.off; have := O.on_N; have := O.on_A; have κ := O.pos
  rw [inf_comm, sup_comm]
  refine le_trans ?_ (le_unnormalisedHull_inf_sup (S := O.T ∪ T) (Fun.const k).rich_range (by positivity) (up_mem f kN) m (by placed) (by placed) (by placed) (by placed))
  rw [rawHull_up f kN (by positivity), ← inf_top_eq O.N, ← Sys.raw_sys_eq_unnormalisedHull, ← sys_mul O.on_N O.on_A (Class.top _) (by sites), (O.over.mul h.over).raw_eq_rank_mul_hull, inf_top_eq,
    Sys.rank_mul, Sys.rank_sys, Sys.rank_sys, ← excess_top₃, mul_comm _ (exc _ _ * _)]
  have := exc_nonneg N B; have := exc_nonneg ⊤ Z
  gcongr
  rw [← le_div_iff₀ κ]
  linear_combination (abs_le.1 (O.hull _ h.mem h.over _ (sq_nonneg z))).1 + h.hull + (1 + z ^ 2) * e₁ + ε * one_le_pow₀ (n := 2) z1

theorem share_le (mul : M.Multiplies) (sp : M.SpansAt T Z U (z ^ 2) ((1 - ε) * z ^ 2)) (c : O.Common M.Takes ⊤ (Z ⊔ A) ((1 + 2 * ε) * z ^ 2) ε K)
    (tk : M.Takes J A δ) (oj : On R J) (oa : On R A) (q : rk A < 1) :
    (1 - 3 * ε) * exc (Fun.const k (J ⊓ C.G)) (C.𝒜 ⊔ up f A) ≤ (6 * ε + (1 + ε) * δ) * X.rank := by
  have ⟨_, _, _, _, oz⟩ := h.sites; have ⟨_, ε0, ε1, z1⟩ := h.le; have ⟨kN, _, r⟩ := Sys.over_sys.1 O.over
  have := O.off; have := C.off; have := O.on_N; have := O.on_A; have := O.on_B; have := C.on_G; have := C.on_𝒜; have := M.off tk
  have κ := O.pos; have x := h.pos; have δ0 := M.nonneg tk; have rz := excess_top₃ Z ▸ (Sys.over_sys.1 h.over).2.2
  obtain ⟨G, eG⟩ : ∃ G, Fun.const k G = Fun.const k C.G ⊓ up f O.N := ⟨_, by rw [up_const f kN, Hom.map_inf]⟩
  have og : On (C.T ∪ O.T) G := (Fun.const k).on_iff.1 (by rw [eG]; placed)
  have ρ : exc (Fun.const k G) (up f O.B) = O.ρ := by rw [eG, ← fn_eq, ← fn_eq]; exact O.rank
  have rank : exc ⊤ (Z ⊔ A) = (1 - rk Z) * (1 - rk A) := by
    simpa [excess_top₃] using excess_inf_sup_of_on_compl₂ (N := ⊤) (N' := ⊤) (A' := A) (Class.top _) oz (Class.top _) (by sites)
  have both := M.sup c.right (sup_comm A Z ▸ mul (G := G) (B := O.B) (M.mul_top tk (by sites) (by sites) (by sites) oz) h.countable (by sites) (by sites) (by sites)
    (by sites) (by sites))
  rw [sup_assoc] at both
  have low := (sp (Y.sites ∪ T)ᶜ _ G _ _ disjoint_compl_right (by sites) (by sites) both).trans (excess_mono₃ (inf_le_inf_right _ inf_le_left) le_rfl)
  have e := excess_inf_sup_of_on_compl₂ (S := T₀) (N := ⊤) (A := up f A) (N' := Fun.const k G) (A' := up f O.B) (Class.top _) (by placed) (by placed) (by placed)
  rw [top_inf_eq, ← Hom.map_sup, ρ, excess_top₃, Emb.rk_eq] at e
  simp only [show ∀ A, Fun.map f (S.toFun A) = up f A from fn_eq f, e, ρ, exc_sup_eq_sub_of_le (inf_le_inf_right G (M.le_source tk))] at low
  have co := c.corank; have left := c.left
  rw [inf_top_eq, Hom.map_inf, inf_assoc, fn_eq, ← eG, ← Hom.map_inf, Emb.excess_hom_eq] at co
  have flat := (h.flat (N := Fun.const k (J ⊓ C.G)) (B := C.𝒜 ⊔ up f A) ⟨_, trivial, rfl⟩ (by placed) (by placed)).trans
    (rawHull_le (by positivity) ((Fun.const k).range_self K))
  rw [show Fun.const k (J ⊓ C.G) ⊓ up f O.N = Fun.const k (J ⊓ G) by simp only [Hom.map_inf, eG, inf_assoc], Emb.excess_hom_eq,
    show C.𝒜 ⊔ up f A ⊔ up f (O.A ⊔ Z) = C.𝒜 ⊔ fn S f (O.A ⊔ (Z ⊔ A)) by simp only [fn_eq, Hom.map_sup]; ac_rfl] at flat
  rw [rank] at low co left
  have p : 0 ≤ (1 - 2 * ε) * (1 - rk A) := mul_nonneg (by linarith) (by linarith)
  have a0 := rk_nonneg A
  rw [← sub_pos] at q
  refine le_of_mul_le_mul_left (a := z ^ 2 * O.κ * exc O.N O.A * (1 - rk Z)) ?_ (by positivity)
  linear_combination flat + low + co + z ^ 2 * O.κ * left + z ^ 2 * (1 - rk Z) * (mul_le_mul_of_nonneg_left h.unit.1 p + δ * h.unit.2 +
    O.κ * exc O.N O.A * X.rank * (6 * ε * a0 + 2 * ε ^ 2 * q.le))

theorem hull_of_codimension (sp : M.SpansAt T Z U (z ^ 2) ((1 - ε) * z ^ 2)) (ou : On T U) (ru : rk U ≤ z ^ 2 / μ * (1 - rk Z)) (μ0 : 0 < μ)
    (cm : O.Common M.Takes ⊤ Z ((1 + 2 * ε) * z ^ 2) ε K) (le : J ≤ Y.source) (oj : On R J) (codim : exc Y.source J ≤ Y.unit * c) :
    (μ * (1 - 9 * ε) - (1 + ε) * c) * (O.κ * exc O.N O.A * X.rank) ≤ rawHull (consts k) (μ * O.κ) (Fun.const k (J ⊓ C.G) ⊓ up f O.N) (C.𝒜 ⊔ up f O.A) := by
  have ⟨_, _, _, _, oz⟩ := h.sites; have ⟨_, ε0, ε1, z1⟩ := h.le; have ⟨kN, _, r⟩ := Sys.over_sys.1 O.over
  have := O.off; have := C.off; have := O.on_N; have := O.on_A; have := O.on_B; have := C.on_G; have := C.on_𝒜; have := Y.on_source
  have κ := O.pos; have x := h.pos; have rz := excess_top₃ Z ▸ (Sys.over_sys.1 h.over).2.2
  have c0 := nonneg_of_mul_nonneg_right ((exc_nonneg ..).trans codim) Y.pos
  obtain ⟨G, eG⟩ : ∃ G, Fun.const k G = Fun.const k C.G ⊓ up f O.N := ⟨_, by rw [up_const f kN, Hom.map_inf]⟩
  have eq (J) : Fun.const k (J ⊓ C.G) ⊓ up f O.N = Fun.const k (J ⊓ G) := by simp only [Hom.map_inf, eG, inf_assoc]
  have og : On (C.T ∪ O.T) G := (Fun.const k).on_iff.1 (by rw [eG]; placed)
  obtain ⟨H, lh, oh, rh, eh⟩ := exists_section (G := G) (B := O.B) f h.countable (by sites) (by sites)
  replace rh : rk H = O.ρ := rh.trans (by rw [eG, ← fn_eq]; exact O.rank)
  have low := (sp T₀ᶜ _ H _ _ (by sites) (by sites) oh cm.right).trans (excess_triangle₄ _ (J ⊓ G ⊓ U) _)
  have few : exc (Y.source ⊓ U ⊓ H) (J ⊓ G ⊓ U) ≤ Y.unit * c * (z ^ 2 / μ * (1 - rk Z) * O.ρ) := by
    have := rk_nonneg H; have := rk_nonneg U; have := Y.pos
    rw [show exc _ (J ⊓ G ⊓ U) = exc (Y.source ⊓ (U ⊓ H)) J by rw [inf_assoc, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; clear * - lh; order,
      excess_inf_eq_mul_rk₂ (S := R) (by sites) oj (by sites), Indep.rk_inf (by sites), ← rh]
    gcongr
  have co := cm.corank; have left := cm.left
  rw [inf_top_eq, fn_eq, eq] at co
  have flat := h.flat (N := Fun.const k (Y.source ⊓ C.G)) (B := C.𝒜) ⟨_, trivial, rfl⟩ (by placed) (by placed)
  rw [eq, ← Sys.rank_sys _ C.𝒜, C.sys] at flat
  have key := rawHull_add_rankModulo_le ((Fun.const k).mono (inf_le_of_left_le (b := U) (inf_le_inf_right G le))) ((Fun.const k).range_self K)
    (show 0 ≤ z ^ 2 * O.κ by positivity) (C.𝒜 ⊔ up f (O.A ⊔ Z))
  have small : rawHull (consts k) (z ^ 2 * O.κ) (Fun.const k (J ⊓ G ⊓ U)) (C.𝒜 ⊔ up f (O.A ⊔ Z)) ≤
      z ^ 2 / μ * (1 - rk Z) * rawHull (consts k) (μ * O.κ) (Fun.const k (J ⊓ G)) (C.𝒜 ⊔ up f O.A) := by
    rw [Hom.map_inf, Hom.map_sup, ← sup_assoc, ← Sys.raw_sys_eq_unnormalisedHull, ← Sys.raw_sys_eq_unnormalisedHull, ← sys_mul (S := Tᶜ) (by placed) (by placed) (by placed) (by placed)]
    have mem (N B) := (Sys.source_mem_sys (A := B)).2 ((Fun.const k).range_self N)
    obtain ⟨P, sub, e, -⟩ := Sys.exists_minimiser (mem (J ⊓ G) (C.𝒜 ⊔ up f O.A)) (mul_pos μ0 κ).le
    grw [(sub.mul_right (mem U (up f Z))).cost_raw_le_size_sub_add_mul_rank (by positivity), e]
    simp only [Sys.size_mul, Sys.rank_mul, ← sub_mul, Sys.size_sys (Fun.const k U), Sys.rank_sys, Emb.rk_eq]
    have := sub_nonneg.2 sub.size_le; have := P.rank_nonneg
    grw [ru, le_top (a := Fun.const k U), excess_top₃, Emb.rk_eq]; apply le_of_eq; field_simp
  rw [eh, rh] at low
  simp only [excess_top₃, fn_eq, Emb.excess_hom_eq] at low co left key
  rw [eq]
  obtain ⟨y, y0, e⟩ : ∃ y > 0, z ^ 2 = y * μ := ⟨z ^ 2 / μ, by positivity, by field_simp⟩
  simp only [e, mul_div_cancel_right₀ _ μ0.ne'] at low co left key small few flat
  have p : 0 ≤ 1 - 2 * ε := by linarith only [ε1]
  refine le_of_mul_le_mul_left (a := y * (1 - rk Z)) ?_ (by positivity)
  linear_combination flat + low + few + co + key + small + y * μ * O.κ * left + y * (1 - rk Z) * (μ * mul_le_mul_of_nonneg_left h.unit.1 p + c * h.unit.2 +
    2 * μ * O.κ * exc O.N O.A * X.rank * sq_nonneg ε)

theorem le_raw_sys_inf {Γ'} (sp : M.SpansAt T Z U (z ^ 2) ((1 - ε) * z ^ 2)) (ou : On T U) (ru : rk U ≤ z ^ 2 / μ * (1 - rk Z)) (μ0 : 0 < μ)
    (cm : O.Common M.Takes ⊤ Z ((1 + 2 * ε) * z ^ 2) ε K) (le : J ≤ Y.source) (oj : On R J) (i : IsCompl Γ Γ') (og : On Y.sitesᶜ Γ) (og' : On (R \ Y.sites) Γ')
    (codim : exc (Y.source ⊓ Γ) J ≤ Y.unit * c) : (μ * (rk Γ - 9 * ε) - (1 + ε) * c) * (O.κ * exc O.N O.A * X.rank) ≤
      (sys (up f O.N) (up f O.A) * sys (Fun.const k (J ⊓ C.G)) C.𝒜).raw (consts k) (μ * O.κ) := by
  have ⟨_, _, _, _, oz⟩ := h.sites; have ⟨kN, _, r⟩ := Sys.over_sys.1 O.over
  have := O.off; have := C.off; have := O.on_N; have := O.on_A; have := C.on_G; have := C.on_𝒜; have := Y.on_source; have l := (mul_pos μ0 O.pos).le
  have low := h.hull_of_codimension (J := J ⊔ Y.source ⊓ Γ') sp ou ru μ0 cm (sup_le le inf_le_left) (by sites) (le_trans (by
    grw [← excess_sup_right_le (Y.source ⊓ Γ) J (Y.source ⊓ Γ'), ← Indep.inf_sup (by sites) (by sites), i.sup_eq_top, inf_top_eq]) codim)
  have e : exc (Fun.const k (Y.source ⊓ Γ' ⊓ C.G) ⊓ up f O.N) (C.𝒜 ⊔ up f O.A) = X.rank * rk Γ' * exc O.N O.A := by
    rw [excess_inf_sup_of_on_compl₂ (S := R ∪ C.T) (by placed) (by placed) (by placed) (by placed), inf_right_comm, Hom.map_inf,
      excess_inf_eq_mul_rk₂ (S := Y.sites ∪ C.T) (by placed) (by placed) (by placed), ← Sys.rank_sys _ C.𝒜, C.sys, Emb.rk_eq, Emb.excess_hom_eq]
  have split : Fun.const k ((J ⊔ Y.source ⊓ Γ') ⊓ C.G) ⊓ up f O.N = Fun.const k (J ⊓ C.G) ⊓ up f O.N ⊔ Fun.const k (Y.source ⊓ Γ' ⊓ C.G) ⊓ up f O.N := by
    simp only [Hom.map_inf (Y := C.G), inf_assoc _ _ (up f O.N), inf_comm _ (Fun.const k C.G ⊓ _), Hom.map_sup]
    exact Indep.inf_sup (On.indep_compl (S := C.T ∪ O.T) (by placed) (by placed)) (On.indep_compl (S := C.T ∪ O.T) (by placed) (by placed))
  grw [split, unnormalisedHull_sup_le l, unnormalisedHull_le_mul ((consts k).inf ((Fun.const k).range_self (Y.source ⊓ Γ' ⊓ C.G)) (up_mem f kN)) l, e] at low
  rw [mul_comm (sys _ _), sys_mul (S := R ∪ C.T) (by placed) (by placed) (by placed) (by placed), Sys.raw_sys_eq_unnormalisedHull]
  have sum : rk Γ + rk Γ' = 1 := by simpa using rk_add_of_isCompl i
  linear_combination low + μ * (O.κ * exc O.N O.A * X.rank) * sum

end RankTwoForms.Same.Cuts.Model.Late
