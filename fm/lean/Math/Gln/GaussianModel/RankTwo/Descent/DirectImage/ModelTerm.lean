import Gln.GaussianModel.RankTwo.Descent.DirectImage.CommonRelations

noncomputable section
namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls
set_option linter.unusedSectionVars false
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {T₀ T₂ T₃ T : Set Site} {t t₁ l : Finset (Sys Ω)}
  {τ a a' ε θ γ δ δ' c e h h' Λ : ℝ} {D : ThickenedDiagonal S T₀ t τ a' ε} {Y : Presented k S} {f : SitedFieldEmbedding S.const.lin k} {P : Set Site → k.Sub Unit → ℝ → k.Sub Unit → Prop} {N A B A₀ : Ω.Sub Unit} {J : (Fun k).Sub Unit}

theorem unnormalizedHull_sys_sup_mul_eq {F : SubField Ω} {M : Sys Ω} (b : F B) (m : F M.source) (l : 0 ≤ Λ) (le : B ≤ A) : (sys (N ⊔ B) A * M).raw F Λ = (sys N A * M).raw F Λ := by
  obtain ⟨X, Z, R, _, _, _, -, x, z, rfl⟩ := M.exists_apart₄ N A B B
  rw [sys_mul (by sites) ‹_› x z, sys_mul ‹_› ‹_› x z, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, Indep.sup_inf (by sites) (by sites)]
  exact unnormalisedHull_sup_of_le (F.inf b (by simpa using m)) l (by order)

variable (D Y f P T₂ A₀ c γ θ) in
structure Term extends Core D Y f P T₂ A₀ c γ θ where
  g : Ω.Sub Unit
  mem_g : S.const g
  on_g : On T₂ g
  compl : IsCompl A₀ g
  sites : T₀.Countable ∧ Y.sites ⊆ T₀ ∧ T₂ ⊆ T₀ \ Y.sites
  firm : D.NearlyGeneratesRight c θ
  small : ε ≤ θ ∧ 0 ≤ θ ∧ 16 * θ ≤ 1 ∧ 0 < 1 - rk A₀
  le_rank : (1 - 8 * θ) * (D.expect Y * (1 - rk A₀)) ≤ exc toCore.I toCore.ker

namespace Term
variable (C : Term T₂ θ γ c D Y f P A₀)

def Q : Sys (Fun k) := sys (C.U ⊓ up f D.N ⊓ up f C.g) C.ker
def source : (Fun k).Sub Unit := Fun.const k Y.source ⊓ C.G ⊓ up f C.g
def 𝒜 : (Fun k).Sub Unit := C.U ⊓ up f D.N ⊓ C.ker ⊔ C.L
def X : Sys (Fun k) := sys C.source (C.source ⊓ C.𝒜)

theorem on_X : On (Y.sites ∪ D.T ∪ T₂) C.source ∧ On (Y.sites ∪ C.T ∪ D.T ∪ T₂) C.𝒜 := by
  obtain ⟨-, _, _, _, -, _⟩ := C.facts
  exact ⟨by unfold source; placed [Y.on_source, C.on_g], by unfold 𝒜; placed [D.on_N]⟩

theorem const_source : consts k C.source := Class.inf _ (Class.inf _ (by simp) C.mem_G) (up_mem f C.mem_g)

theorem rk_g : rk C.g = 1 - rk A₀ := by have := rk_add_of_isCompl C.compl; simp at this; linarith
theorem rankModulo_g_eq_corank : exc C.g A₀ = 1 - rk A₀ := by rw [excess_eq_rank_sub_rank_inf₂, C.compl.symm.inf_eq_bot, rk_bot, sub_zero, rk_g]

theorem rankModulo_inf_up_ker (o : On T₂ᶜ J) : exc (J ⊓ up f C.g) C.ker = exc J C.ker := by
  have e := Indep.inf_sup (R := J) (Q := up f C.g) (Q' := up f A₀) (by placed [C.on_g]) (by placed [C.on_A₀])
  rw [← Hom.map_sup, C.compl.symm.sup_eq_top, Lax.map_top, inf_top_eq] at e
  refine (excess_mono₃ inf_le_left le_rfl).antisymm ((excess_mono₃ e.le le_rfl).trans ((excess_sup_le₂ ..).trans ?_))
  rw [excess_eq_zero₂.2 (by simp only [Core.ker, Hom.map_sup]; order : J ⊓ up f A₀ ≤ C.ker), add_zero]

theorem source_sup : C.source ⊔ C.L = C.I ⊓ up f C.g ⊔ C.L := by
  obtain ⟨_, _, _, _, _, -⟩ := C.facts
  have ⟨_, _, _, _⟩ := And.intro C.sites.2.2 (And.intro C.on_g (And.intro D.off Y.on_source))
  have := congrArg (· ⊓ up f C.g ⊔ C.L) C.I_sup.symm
  rwa [Indep.sup_inf (by placed) (by placed), Indep.sup_inf (R := C.I) (by placed) (by placed), sup_assoc, sup_assoc, sup_of_le_right (b := C.L) inf_le_left] at this

theorem L_le : C.L ≤ C.𝒜 := le_sup_right

theorem inf_𝒜 (l : J ≤ C.U ⊓ up f D.N) : J ⊓ C.𝒜 = J ⊓ C.ker := by
  rw [← inf_of_le_left l, inf_assoc J, 𝒜, inf_sup_miss C.miss inf_le_left, inf_assoc J]

theorem rank_X : C.X.rank = exc C.I C.ker := by
  have e (Z) : exc (Z ⊔ C.L) C.𝒜 = exc Z C.𝒜 := by rw [excess_sup_eq_add₅, excess_eq_zero₂.2 C.L_le, zero_add, sup_of_le_left C.L_le]
  rw [X, Sys.rank_sys, excess_self_inf₃, ← e, source_sup, e, ← excess_self_inf₃, C.inf_𝒜 (J := C.I ⊓ _) (inf_le_of_left_le inf_le_left), excess_self_inf₃]
  exact C.rankModulo_inf_up_ker (by placed [C.facts.2.2.2.2.1, C.sites.2.2, C.off, D.off])

theorem rank_Q : C.Q.rank = exc (C.U ⊓ up f D.N) C.ker := (Sys.rank_sys ..).trans (C.rankModulo_inf_up_ker (by placed [C.on.1, C.sites.2.2, C.off, D.off, D.on_N]))

theorem ranks : 0 < D.expect Y * (1 - rk A₀) ∧ (1 - 8 * θ) * (D.expect Y * (1 - rk A₀)) ≤ C.X.rank ∧ D.expect Y * (1 - rk A₀) ≤ 2 * C.X.rank ∧
    C.X.rank ≤ C.Q.rank ∧ C.Q.rank ≤ (1 + 3 * θ) * (D.expect Y * (1 - rk A₀)) := by
  have p := mul_pos (D.expect_pos Y) C.small.2.2.2
  rw [rank_X, rank_Q]
  exact ⟨p, C.le_rank, by nlinarith [C.le_rank, C.small.2.2.1], excess_mono₃ inf_le_left le_rfl, C.rank⟩

theorem pos : 0 < C.X.rank := by linarith [C.ranks.1, C.ranks.2.2.1]

theorem covers : Sys.Covers (consts k) (22 * θ) C.Q C.X := by
  intro M m Λ l
  have kQ := Class.inf _ C.const_free (up_mem f C.mem_g)
  have : (C.X * M).raw (consts k) Λ ≤ (C.Q * M).raw (consts k) Λ := by
    rw [X, Q, Sys.unnormalizedHull_mul_congr C.const_source m.source l (inf_left_idem ..), ← unnormalizedHull_sys_sup_mul_eq C.mem_L m.source l C.L_le, source_sup,
      unnormalizedHull_sys_sup_mul_eq C.mem_L m.source l C.L_le, ← Sys.unnormalizedHull_mul_congr kQ m.source l (C.inf_𝒜 inf_le_left)]
    exact Sys.unnormalizedHull_mul_mono l (inf_le_inf_right _ inf_le_left) le_rfl M
  have q : consts k C.Q.source := Sys.source_mem_sys.2 kQ
  replace this := div_le_div_of_nonneg_right this m.pos.le
  rw [← Sys.rank_mul_hull_mul (X := C.X) (Sys.source_mem_sys.2 C.const_source) m l, ← Sys.rank_mul_hull_mul q m l] at this
  obtain ⟨p, r₁, r₂, r₃, r₄⟩ := C.ranks
  refine le_of_mul_le_mul_left ?_ C.pos
  linarith [mul_le_mul_of_nonneg_left (Sys.hull_le (Sys.source_mem_mul q m.source) l) (sub_nonneg.2 r₃),
    mul_le_mul_of_nonneg_right (by nlinarith [C.small.2.1] : C.Q.rank - C.X.rank ≤ 22 * θ * C.X.rank) l]

def G₀ : k.Sub Unit := ((SitedFieldEmbedding.range_apply _).1 C.mem_G).choose
theorem const_G₀ : Fun.const k C.G₀ = C.G := ((SitedFieldEmbedding.range_apply _).1 C.mem_G).choose_spec

@[simps T 𝒜] def copy : Y.Copy C.X Y.sites where
  T := C.T ∪ D.T ∪ T₂
  countable := (C.countable.union D.countable).union (C.sites.1.mono (C.sites.2.2.trans Set.sdiff_subset))
  off := by placed [C.sites.2.1, C.sites.2.2, C.off, D.off]
  G := C.G₀ ⊓ f (S.const.toLin C.g)
  on_G := (Fun.const k).on_iff.1 (by rw [Hom.map_inf, const_G₀, ← up_const f C.mem_g]; placed [C.on.2.1, C.on_g])
  𝒜 := C.source ⊓ C.𝒜
  on_𝒜 := by placed [C.on_X.1, C.on_X.2]
  sys := by rw [Hom.map_inf, Hom.map_inf, const_G₀, ← up_const f C.mem_g, ← inf_assoc]; rfl

theorem copy_G : Fun.const k C.copy.G = C.G ⊓ up f C.g := by rw [← const_G₀, up_const f C.mem_g, ← Hom.map_inf]; rfl
theorem copy_source : Fun.const k (Y.source ⊓ C.copy.G) = C.source := by rw [Hom.map_inf, copy_G, ← inf_assoc]; rfl

theorem right_rank {k' : Lin} [Tensor k'] [Complete k'] [IsRich k'] (f' : SitedFieldEmbedding S.const.lin k') {G : (Fun k').Sub Unit} (s : T₃ ⊆ T₀ \ T₂) (o : On (T₂ ∪ T₃)ᶜ G) (b : On T₃ B) :
    exc (G ⊓ up f' C.g ⊓ up f' (D.N' l)) (up f' (D.B l ⊔ A₀ ⊔ B)) = exc (G ⊓ up f' (D.N' l)) (up f' (D.B l)) * (1 - rk A₀) * (1 - rk B) := by
  obtain ⟨_, _, -, -, _, -, _⟩ := D.facts l
  have ⟨_, _, _⟩ := And.intro C.sites.2.2 (And.intro C.on_g C.on_A₀)
  rw [inf_right_comm, Hom.map_sup, rankModulo_sup_eq_mul_corank (by placed) (by placed), Hom.map_sup,
    excess_inf_sup_of_on_compl₂ (S := T₂ᶜ) (by placed) (by placed) (by placed) (by placed), Emb.excess_hom_eq, rankModulo_g_eq_corank, Emb.rk_eq]

include C in
theorem unit_mem {x v : ℝ} (lo : (1 - θ) * D.ρ l ≤ x) (hi : x ≤ D.ρ l) (v0 : 0 < v) (le : 18 * θ ≤ e) :
    Y.unit * (x * (1 - rk A₀) * v) / (D.κ' l * (exc (D.N' l) (D.A' l) * v) * C.X.rank) ∈ Set.Icc (1 - e) (1 + e) := by
  obtain ⟨p, r₁, r₂, r₃, r₄⟩ := C.ranks
  obtain ⟨s₁, s₂, s₃, s₄⟩ := C.small
  have ⟨a0, a1, κ0, m0, u0, x0⟩ := And.intro D.rank_pos (And.intro (D.rank_pos' l) (And.intro (D.later l).pos (And.intro D.mass_pos (And.intro Y.pos C.pos))))
  obtain ⟨q₁, q₂⟩ := D.ρ_mem l
  have w0 : 0 < D.mass * D.κ' l * exc D.N D.A * exc (D.N' l) (D.A' l) := by positivity
  obtain ⟨y, rfl⟩ : ∃ y, y * (D.mass * D.κ' l * exc D.N D.A * exc (D.N' l) (D.A' l)) = x := ⟨_, div_mul_cancel₀ _ w0.ne'⟩
  convert_to y * (D.expect Y * (1 - rk A₀)) / C.X.rank ∈ _
  · unfold ThickenedDiagonal.expect; field_simp
  generalize D.mass * D.κ' l * exc D.N D.A * exc (D.N' l) (D.A' l) = w at *
  generalize D.expect Y * (1 - rk A₀) = E at *
  have q : (1 - θ) * w ≤ D.ρ l := by nlinarith
  have y₁ : 1 - 2 * θ ≤ y := le_of_mul_le_mul_right (by nlinarith [mul_nonneg (mul_nonneg s₂ s₂) w0.le]) w0
  have y₂ : y ≤ 1 + θ := le_of_mul_le_mul_right (by nlinarith) w0
  have ⟨_, _, _⟩ := And.intro (mul_le_mul_of_nonneg_right le x0.le) (And.intro (mul_le_mul_of_nonneg_left r₂ s₂) (mul_nonneg s₂ p.le))
  exact ⟨(le_div_iff₀ x0).2 (by linarith [mul_le_mul_of_nonneg_right y₁ p.le]), (div_le_iff₀ x0).2 (by linarith [mul_le_mul_of_nonneg_right y₂ p.le])⟩

variable (s₃ : T₃ ⊆ T₀ \ (Y.sites ∪ T₂)) (b : On T₃ B) (pad : IsPadAt S t₁ a e (sys (D.N' l) (D.A' l ⊔ B)) (D.κ' l)) (le : 18 * θ ≤ e)

include s₃ b in
theorem pad_rank : exc (D.N' l) (D.A' l ⊔ B) = exc (D.N' l) (D.A' l) * (1 - rk B) := rankModulo_sup_eq_mul_corank (by placed [D.on_N' l, D.off']) (by placed [D.on_A' l, D.off'])

def side : C.copy.Side f t₁ a e where
  T := D.T' ∪ T₃
  countable := D.countable'.union (C.sites.1.mono (s₃.trans Set.sdiff_subset))
  off := by rw [copy_T]; placed [C.sites.2.1, C.sites.2.2, C.off, D.off, D.off']
  N := D.N' l
  A := D.A' l ⊔ B
  on_N := by placed [D.on_N' l]
  on_A := by placed [D.on_A' l]
  κ := D.κ' l
  pos := pad.pos
  box := pad.box
  tilt := pad.tilt
  hull := pad.hull
  B := D.B l ⊔ A₀ ⊔ B
  on_B := by rw [copy_T]; placed [D.on_B l, C.on_A₀]
  ρ := exc (C.G ⊓ up f (D.N' l)) (up f (D.B l)) * (1 - rk A₀) * (1 - rk B)
  rank := by rw [copy_G, fn_eq, fn_eq, C.right_rank f (by placed) (by placed [C.on.2.1, C.sites.2.2, D.off]) b]
  unit := by
    have v := (Sys.over_sys.1 pad.over).2.2
    rw [pad_rank s₃ b] at v ⊢
    exact C.unit_mem (C.le_share C.firm l) ((excess_mono₃ (inf_le_inf_right _ C.G_le) le_rfl).trans (by rw [← Hom.map_inf, Emb.excess_hom_eq]))
      (pos_of_mul_pos_right v (exc_nonneg ..)) le
  firm {k'} _ _ _ f' x h := by
    have v := (Sys.over_sys.1 pad.over).2.2
    have o : On D.T C.G₀ := (Fun.const k).on_iff.1 (C.const_G₀ ▸ C.on.2.1)
    have og : On T₂ (f (S.const.toLin C.g)) := (Fun.const k).on_iff.1 (up_const f C.mem_g ▸ (up f).on C.on_g)
    have oN : On D.T (f (S.const.toLin D.N)) := (Fun.const k).on_iff.1 (up_const f D.const ▸ (up f).on D.on_N)
    rw [copy_T] at h
    have ⟨_, _, _⟩ := And.intro C.sites.2.2 (And.intro D.off D.off')
    have ox : On (D.T' ∪ T₂ ∪ T₃)ᶜ (x C.G₀) := by placed [h.on (by placed) o]
    have lG : Fun.const k' (x C.G₀) ≤ up f' D.N := by
      rw [up_const f' D.const, Emb.le_iff, ← h.comm (f.on_iff.1 (by placed))]
      exact h.mono (by placed) (by placed) ((Fun.const k).le_iff.1 (by rw [const_G₀, ← up_const f D.const]; exact C.G_le))
    have := C.firm l f' (C := x C.G₀) (by placed) (by rwa [fn_eq]) (by rw [h.rk_eq (by placed)]; simpa [← const_G₀] using C.rk_G)
    rw [pad_rank s₃ b] at v ⊢
    simp only [fn_eq] at this ⊢
    have og' := f.on_iff.1 og
    rw [show x C.copy.G = _ from h.map_inf (U := D.T) (by placed) o (by placed), Hom.map_inf, ← up_const f' C.mem_g,
      C.right_rank f' (T₃ := T₃) (by placed) (by placed) b]
    exact (C.unit_mem this ((excess_mono₃ (inf_le_inf_right _ lG) le_rfl).trans (by rw [← Hom.map_inf, Emb.excess_hom_eq])) (pos_of_mul_pos_right v (exc_nonneg ..)) le).1

variable (J' : C.Common l N (A ⊔ B) h δ J) (dT : Disjoint (Y.sites ∪ C.T ∪ D.T ∪ D.T' ∪ T₂ ∪ T₃) T) (kN : S.const N) (n : On T N) (oA : On T A)
  (h0 : 0 ≤ h') (hh : h ≤ (1 - 8 * θ) * h') (θδ : θ ≤ δ) (δδ : 4 * δ ≤ δ')
include s₃ b J' dT n oA h0 hh θδ δδ

theorem bounds : exc J (C.ker ⊔ up f (D.A' l ⊔ B ⊔ A)) ≤ δ' * exc (D.N' l) (D.A' l ⊔ B) * C.X.rank * exc N A ∧
    exc (C.U ⊓ up f D.N ⊓ up f C.g ⊓ up f (D.N' l ⊓ N)) J ≤ D.κ' l * exc (D.N' l) (D.A' l ⊔ B) * C.X.rank * exc N A * h' := by
  obtain ⟨p, r₁, r₂, -⟩ := C.ranks
  obtain ⟨_, _, _, -, _, -⟩ := D.facts l
  obtain ⟨-, _, -, left, corank⟩ := J'
  have ⟨_, _, _, _⟩ := And.intro C.sites.2.2 (And.intro C.on_g (And.intro C.off C.on.1))
  have w := mul_nonneg (mul_nonneg (D.rank_pos' l).le (sub_nonneg.2 (rk_le_one B))) (exc_nonneg N A)
  rw [rankModulo_sup_eq_mul_corank (N := N) (by placed) (by placed)] at left corank
  rw [pad_rank s₃ b, sup_assoc, sup_comm B, inf_right_comm _ (up f C.g), rankModulo_inf_eq_mul_rk (U := up f C.g) (by placed) (by placed), Emb.rk_eq, rk_g]
  have δ0 := C.small.2.1.trans θδ
  exact ⟨by linarith [mul_le_mul_of_nonneg_right (by nlinarith [C.pos] : δ * (D.expect Y * (1 - rk A₀)) ≤ δ' * C.X.rank) w],
    by linarith [mul_le_mul_of_nonneg_right corank C.small.2.2.2.le,
      mul_le_mul_of_nonneg_right (by nlinarith : h * (D.expect Y * (1 - rk A₀)) ≤ h' * C.X.rank) (mul_nonneg (D.later l).pos.le w)]⟩

include kN in
theorem exists_side : ∃ J, ∀ M : Y.Meaning f, (C.side s₃ b pad le).Common M.Takes N A h' δ' J := by
  obtain ⟨left, corank⟩ := C.bounds s₃ b J' dT n oA h0 hh θδ δδ
  obtain ⟨_, _, _, _, _, _, _⟩ := D.facts l
  obtain ⟨_, _, _, _, -, _⟩ := C.facts
  obtain ⟨-, _, _⟩ := C.sites
  have ⟨⟨_, _⟩, _, _⟩ := And.intro C.on_X (And.intro C.on_g J'.on)
  have r := (J'.right.sup (((C.rel_L l).mul (T := T ∪ T₃) (B := A ⊔ B) (by placed) (by placed) (by placed) kN (by placed) (by placed)).congr (by simp) le_rfl)).mul
    (by placed) (by placed) (by placed) C.mem_g C.on_g C.on_A₀
  have mod := sup_inf_assoc_of_le C.L (J'.le.trans inf_le_right)
  obtain ⟨K, eK, takes⟩ := (r.mono (Class.inf _ (Class.inf _ C.const_source (up_mem f (Class.inf _ (D.const' l) kN))) (Class.sup _ J'.right.mem C.mem_L))
    (by rw [inf_assoc C.L, ← Hom.map_inf, ← mod, source]; order) le_rfl).congr (B := A ⊔ (D.B l ⊔ A₀ ⊔ B)) (by ac_rfl) le_rfl
  refine ⟨K, fun M => ⟨?_, M.mono_err (takes M) ?_, ?_, ?_⟩⟩ <;> simp only [side, fn_eq, copy_source, copy_𝒜, eK]
  · exact inf_le_left
  · have ⟨_, _, _, v⟩ := C.small
    have ρ0 : 0 ≤ D.ρ l := exc_nonneg ..
    have g : D.ρ l ≤ 2 * exc (C.G ⊓ up f (D.N' l)) (up f (D.B l)) := by nlinarith [C.le_share C.firm l]
    have : (δ + θ) * D.ρ l ≤ δ' / 2 * _ := mul_le_mul (by linarith) g ρ0 (by linarith)
    rw [rankModulo_g_eq_corank, rankModulo_sup_eq_mul_corank (N := N) (by placed) (by placed)]
    linarith [mul_le_mul_of_nonneg_right this (mul_nonneg (mul_nonneg v.le (sub_nonneg.2 (rk_le_one B))) (exc_nonneg N A))]
  · rw [rankModulo_inf_sup_of_indep (inf_le_of_left_le inf_le_left) (by placed) (by placed), 𝒜, sup_right_comm _ C.L]
    rw [← rankModulo_inf_sup_of_indep (J'.le.trans inf_le_left) (by placed) (by placed)] at left
    exact (excess_mono₃ inf_le_right le_rfl).trans ((excess_sup_right_le ..).trans left)
  · rw [excess_self_inf₃]
    refine (excess_mono₃ ((inf_le_inf_right _ (inf_le_inf_right _ C.span)).trans ?_) le_rfl).trans ((excess_sup_right_le ..).trans corank)
    rw [inf_assoc, Indep.sup_inf (by placed) (by placed), ← inf_assoc]
    exact sup_le_sup_left inf_le_left _

theorem cost (Λ0 : 0 ≤ Λ) : (C.Q * sys (up f (D.N' l)) (up f (D.A' l ⊔ B)) * sys (up f N) (up f A)).hull (consts k) (Λ * D.κ' l) ≤ (h' + δ' * Λ) * D.κ' l := by
  obtain ⟨left, corank⟩ := C.bounds s₃ b J' dT n oA h0 hh θδ δδ
  obtain ⟨_, _, _, _, _, _, -⟩ := D.facts l
  obtain ⟨_, _, -, -, -, _⟩ := C.facts
  have ⟨⟨_, _, _⟩, _, κ0⟩ := And.intro C.sites (And.intro C.on_g (D.later l).pos)
  have δ0 : 0 ≤ δ' := by linarith [C.small.2.1]
  refine div_le_of_le_mul₀ (Sys.rank_nonneg _) (by positivity) ?_
  change Sys.raw _ _ _ ≤ _
  rw [Sys.rank_mul, Sys.rank_mul, Sys.rank_sys, Sys.rank_sys, Emb.excess_hom_eq, Emb.excess_hom_eq]
  conv_lhs => rw [Q, sys_mul (S := (D.T' ∪ T₃)ᶜ) (by placed) (by placed) (by placed) (by placed), sys_mul (S := Tᶜ) (by placed) (by placed) (by placed) (by placed),
    Sys.raw_sys_eq_unnormalisedHull, inf_assoc, sup_assoc, ← Hom.map_inf, ← Hom.map_sup]
  refine (rawHull_le (by positivity) J'.right.mem).trans ?_
  linarith [mul_le_mul_of_nonneg_left left (mul_nonneg Λ0 κ0.le), mul_le_mul_of_nonneg_left C.ranks.2.2.2.1
    (mul_nonneg (by positivity : 0 ≤ (h' + δ' * Λ) * D.κ' l) (mul_nonneg (exc_nonneg (D.N' l) (D.A' l ⊔ B)) (exc_nonneg N A)))]

end Term
end RankTwoForms.Descent.Image
