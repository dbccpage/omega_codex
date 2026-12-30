import Gln.GaussianModel.Foundations.CurveSquare.Profile

noncomputable section
namespace GaussianFoundations.Rules
open Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {A B X : L.Sub Unit} {S : Set Site} {φ ψ : Z → ℝ} {w : ℝ}

namespace Square

theorem const_reg (h : C.Const X) : C.Reg X := C.alg_reg (C.const_alg h)
theorem subbundle_of_const (h : C.Const X) : Bdl X := (C.const_neutral h).1
theorem const_ht (h : C.Const X) : ht X = 0 := (C.const_neutral h).2

theorem reg_peak (h : C.Reg A) (w : ℝ) : C.Reg (peak A w) :=
  (C.copious_reg.closed _).mem_of_tendsto (tendsto_smoothing A w) (.of_forall fun _ => C.reg_smoothing h ..)

variable (C) [C.Wide]

theorem exists_factor_eq (c : S.Countable) {n : ℕ} (p : 0 < n) : ∃ F : Factor C, F.width = n ∧ Disjoint S F.sites := by
  obtain ⟨F, e, k⟩ := Wide.out (C := C) p
  obtain ⟨g, d⟩ := Site.exists_disjoint F.countable c
  exact (k g).elim fun G k => ⟨G, k.width.trans e, k.sites ▸ d⟩

theorem exists_factor (c : S.Countable) (w : ℝ) : ∃ F : Factor C, w ≤ F.width ∧ Disjoint S F.sites :=
  (C.exists_factor_eq c (Nat.succ_pos ⌊w⌋₊)).elim fun F h => ⟨F, h.1 ▸ (Nat.lt_succ_floor w).le, h.2⟩

end Square

namespace Factor
variable (F : Factor C)

structure Off (A : L.Sub Unit) : Prop where
  reg : C.Reg A
  on : On F.sitesᶜ A

theorem on_Γ (l : F.sites ⊆ S) (h : On S A) : On S (F.Γ A) := by
  obtain ⟨T, s, c, e⟩ := h
  exact ⟨_, Set.union_subset l s, F.countable.union c, fun g h => by rw [F.perm_Γ fun s m => h s (.inl m), e g fun s m => h s (.inr m)]⟩

theorem on_T' (l : F.sites ⊆ S) : On S (F.T w) := On.mono (F.on_T w) l
theorem on_K' (l : F.sites ⊆ S) : On S (F.K φ) := On.mono (F.on_K φ) l
theorem on_van' {J} (l : F.sites ⊆ S) : On S (F.van J) := On.mono (F.on_van J) l
theorem reg_K (φ) : C.Reg (F.K φ) := C.alg_reg (F.alg_K φ)
theorem neutral_T (w) : Neutral (F.T w) := C.const_neutral (F.const_T w)
theorem neutral_Γ (A) : Neutral (F.Γ A) := C.const_neutral (F.const_Γ A)
theorem neutral_van (J) : Neutral (F.van J) := C.const_neutral (F.const_van J)
@[simp] theorem ht_T : ht (F.T w) = 0 := (F.neutral_T w).2
@[simp] theorem ht_Γ : ht (F.Γ A) = 0 := (F.neutral_Γ A).2
@[simp] theorem ht_van {J} : ht (F.van J) = 0 := (F.neutral_van J).2

end Factor

macro "const_atom" : tactic => `(tactic| with_reducible first
  | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)

macro "neutral_atom" : tactic => `(tactic| first
  | with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..
  | (refine Square.const_neutral ‹_› ?_; const_atom))

macro "member" : tactic => `(tactic| repeat' first
  | with_reducible first
    | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup
    | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro)
    | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak
    | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr
    | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right
    | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption)
    | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)
  | const_atom | neutral_atom
  | ((with_reducible show Bdl _); refine Neutral.bdl ?_; neutral_atom)
  | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; const_atom)
  | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))

namespace Factor
variable (F : Factor C)

theorem indep (h : On F.sites A := by member) (h' : On F.sitesᶜ B := by member) : Indep A B := On.indep_compl h h'
theorem indep' (h : On F.sitesᶜ A := by member) (h' : On F.sites B := by member) : Indep A B := (On.indep_compl h' h).symm

attribute [simp] T_width
@[simp] theorem Γ_top : F.Γ ⊤ = ⊤ := F.Γ_const (by simp) (by simp)
@[simp] theorem Γ_bot : F.Γ ⊥ = ⊥ := F.Γ_const (by simp) (by simp)
@[gcongr] theorem Γ_mono (l : A ≤ B) : F.Γ A ≤ F.Γ B := by rw [← inf_eq_left, ← Γ_inf, inf_eq_left.2 l]
theorem Γ_eq (X) (h : C.Const X := by member) (o : On F.sitesᶜ X := by member) : F.Γ X = X := F.Γ_const h o

theorem Γ_finsetInf {β : Type*} (s : Finset β) (A : β → L.Sub Unit) : F.Γ (s.inf A) = s.inf fun i => F.Γ (A i) :=
  Finset.apply_inf_eq_inf_comp F.Γ F.Γ_inf F.Γ_top

@[simp] theorem _root_.GaussianFoundations.Rules.h0_bot_top (w : ℝ) : h0 (⊥ : L.Sub Unit) ⊤ w = max w 0 := by simp [h0_neutral]

theorem rk_van_T (J) (l : w ≤ F.width) : F.width * rk (F.van J ⊓ F.T w) = max (w - C.degree J) 0 := by
  simpa using F.rk_sections (A := ⊤) (by simp) (by simp) l J

theorem rk_van (J) : F.width * rk (F.van J) = max (F.width - C.degree J) 0 := by simpa using F.rk_van_T J le_rfl

@[simp] theorem van_zero : F.van 0 = ⊤ :=
  eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left (by simp [rk_van]) F.width_pos)

theorem rk_T (l : w ≤ F.width) : F.width * rk (F.T w) = max w 0 := by simpa using F.rk_van_T 0 l
theorem rk_Γ_T (A) (l : w ≤ F.width) (h : F.Off A := by member) : F.width * rk (F.Γ A ⊓ F.T w) = h0 ⊥ A w := by simpa using F.rk_sections h.1 h.2 l 0
theorem rk_Γ (A) (h : F.Off A := by member) : F.width * rk (F.Γ A) = h0 ⊥ A F.width := by simpa using F.rk_Γ_T A le_rfl

theorem eq_of_le (l : A ≤ B) (h : F.width * rk B ≤ F.width * rk A) : A = B := eq_of_le_of_rk_le l (le_of_mul_le_mul_left h F.width_pos)

theorem Γ_peak (A) (h : F.Off A := by member) : F.Γ (peak A F.width) = F.Γ A :=
  F.eq_of_le (F.Γ_mono (peak_le ..)) (by rw [F.rk_Γ A, F.rk_Γ (peak A _), h0_peak _ le_rfl])

theorem Γ_sup_const (i : Indep X A) (h : F.Off A := by member) (c : C.Const X := by member) (o : On F.sitesᶜ X := by member) :
    F.Γ (X ⊔ A) = X ⊔ F.Γ A := by
  refine (F.eq_of_le (sup_le ((F.Γ_eq X).ge.trans (F.Γ_mono le_sup_left)) (F.Γ_mono le_sup_right)) ?_).symm
  have n := C.const_neutral c
  have j : Indep X (F.Γ A) := by
    obtain ⟨S, a, x⟩ := i.symm
    exact (On.indep_compl (F.on_Γ Set.subset_union_left (On.inr a)) (Set.compl_union .. ▸ On.inter o x)).symm
  have h₁ := h0_subadd' (isSubbundlePair_bot n.1) (bot_le (a := X ⊔ A)) F.width
  have h₂ := SmoothingHypothesisPrice.h0_le C.prices (isSubbundlePair_top n.1) i .top_left le_sup_left le_top le_rfl 0 F.width
  rw [inf_eq_right.2 le_sup_left, sup_eq_left.2 (le_sup_left : X ≤ X ⊔ A), h0_neutral (by simp) n bot_le, max_eq_left F.width_pos.le] at h₁
  simp [h0_neutral n] at h₁ h₂
  rw [← F.rk_Γ A] at h₂; rw [F.rk_Γ (X ⊔ A), j.rk_sup]; linarith

theorem rk_sections_K (A J) (p : IsProfile φ) (l : w ≤ F.width) (h : F.Off A := by member) :
    F.width * rk (F.Γ A ⊓ F.van J ⊓ F.K φ ⊓ F.T w) = h0 ⊥ A (w - C.degree J - mass φ) := by
  have c : C.Const (F.Γ A ⊓ F.van J ⊓ F.T w) := by member
  obtain ⟨y, k, d, e, a⟩ := (F.val_K.and <| (C.eventually_dom (C.const_alg c)).and <| (C.val_const c).and (F.van_add_graph J)).exists
  rw [inf_right_comm, ← (C.val y).rk_eq (Class.inf _ d (k φ p).1), (C.val y).map_inf d (k φ p).1, e, (k φ p).2, inf_right_comm,
    inf_assoc (F.Γ A), ← a φ p, F.rk_sections h.1 h.2 l, map_add, C.degree_graph y p, sub_sub]

theorem rk_Γ_K (A) (p : IsProfile φ) (l : w ≤ F.width) (h : F.Off A := by member) :
    F.width * rk (F.Γ A ⊓ F.K φ ⊓ F.T w) = h0 ⊥ A (w - mass φ) := by simpa using F.rk_sections_K A 0 p l

theorem rk_K_T (p : IsProfile φ) (l : w ≤ F.width) : F.width * rk (F.K φ ⊓ F.T w) = max (w - mass φ) 0 := by simpa using F.rk_Γ_K ⊤ p l
theorem rk_K (p : IsProfile φ) : F.width * rk (F.K φ) = max (F.width - mass φ) 0 := by simpa using F.rk_K_T p le_rfl

theorem rk_van_K (J) (p : IsProfile φ) (l : w ≤ F.width) : F.width * rk (F.van J ⊓ F.K φ ⊓ F.T w) = max (w - C.degree J - mass φ) 0 := by
  simpa using F.rk_sections_K ⊤ J p l

theorem K_inf_T_eq_bot (p : IsProfile φ) (l : w ≤ F.width) (m : w ≤ mass φ) : F.K φ ⊓ F.T w = ⊥ :=
  (F.eq_of_le bot_le (by simpa [F.rk_K_T p l])).symm

@[simp] theorem K_zero : F.K 0 = ⊤ := F.eq_of_le le_top (by simp [F.rk_K .zero])
theorem T_of_nonpos (l : w ≤ 0) : F.T w = ⊥ := by simpa using F.K_inf_T_eq_bot .zero (l.trans F.width_pos.le) (by simpa)
theorem K_anti (p : IsProfile φ) (q : IsProfile ψ) (l : φ ≤ ψ) : F.K ψ ≤ F.K φ := by rw [← inf_eq_right, ← F.K_sup p q, sup_eq_right.2 l]

theorem width_mul_excess_kernel_le (p : IsProfile φ) (q : IsProfile ψ) : F.width * exc (F.K φ) (F.K ψ) ≤ mass (φ ⊔ ψ) - mass φ := by
  rw [excess_eq_rank_sub_rank_inf₂, ← F.K_sup p q, mul_sub, F.rk_K p, F.rk_K (p.sup q)]; have := mass_mono p (p.sup q) le_sup_left; grind

theorem dist_K_le (p : IsProfile φ) (q : IsProfile ψ) : F.width * dist (F.K φ) (F.K ψ) ≤ Z.dist₁ φ ψ := by
  have : Z.dist₁ φ ψ = mass (φ ⊔ ψ) - mass (φ ⊓ ψ) := dist₁_eq p.2 q.2
  rw [dist_eq_excess_add_excess]; linarith [F.width_mul_excess_kernel_le p q, sup_comm ψ φ ▸ F.width_mul_excess_kernel_le q p, mass_sup_add_inf p q]

theorem K_inf (p : IsProfile φ) (q : IsProfile ψ) (l : mass (φ ⊔ ψ) ≤ F.width) : F.K (φ ⊓ ψ) = F.K φ ⊔ F.K ψ := by
  refine (F.eq_of_le (sup_le (F.K_anti (p.inf q) p inf_le_left) (F.K_anti (p.inf q) q inf_le_right)) ?_).symm
  have h := congrArg (F.width * ·) (rk_sup_add_inf (F.K φ) (F.K ψ))
  simp only [mul_add, ← F.K_sup p q, F.rk_K p, F.rk_K q, F.rk_K (p.sup q)] at h
  have := mass_mono p (p.sup q) le_sup_left; have := mass_mono q (p.sup q) le_sup_right; have := mass_sup_add_inf p q
  rw [F.rk_K (p.inf q)]; grind

theorem exists_elementary (h : IsOpenProfile ψ) {ε : ℝ} (hε : 0 < ε) : ∃ χ, C.Elementary χ ∧ Within χ ψ ∧ exc (F.K χ) (F.K ψ) ≤ ε := by
  obtain ⟨φ, w, m, -⟩ := h.exists_within (mul_pos F.width_pos hε)
  obtain ⟨χ, e, w₁, w₂⟩ := C.exists_elementary w h
  refine ⟨χ, e, w₂, le_of_mul_le_mul_left ((F.width_mul_excess_kernel_le w₂.1 h.profile).trans ?_) F.width_pos⟩
  rw [sup_eq_right.2 (w₂.le h)]; linarith [mass_mono w.1 w₂.1 (w₁.le w₂.isOpen)]

theorem subbundle_K_of_elementary (e : C.Elementary ψ) : Bdl (F.K ψ) := by
  induction e with
  | zero => simp
  | bump u b _ _ _ h => simpa using (F.ht_bump b h F.width_pos.le le_rfl u).1
  | sup e e' h h' => rw [F.K_sup e.isOpen.profile e'.isOpen.profile]; member

theorem excess_sections_upperSemicontinuous (A) {ε : ℝ} (hε : 0 < ε) (h : F.Off A := by member) : ∃ δ > 0, ∀ B, F.Off B → exc B A ≤ δ → exc (F.Γ B) (F.Γ A) ≤ ε := by
  have p := half_pos (mul_pos F.width_pos hε)
  obtain ⟨b, hb⟩ := exists_hp_le A F.width p
  obtain ⟨δ, hδ, l⟩ := exists_pos_mul_lt p |b|
  refine ⟨δ, hδ, fun B o e => (excess_mono₃ (F.Γ_mono (le_sup_left : B ≤ B ⊔ A)) le_rfl).trans (le_of_mul_le_mul_left ?_ F.width_pos)⟩
  rw [excess_of_ge₂ (F.Γ_mono le_sup_right), mul_sub, F.rk_Γ A, F.rk_Γ (B ⊔ A)]
  have := (excess_sup_le₂ B A A).trans (by simpa : _ ≤ δ)
  nlinarith [h0_le_hp b (B ⊔ A) F.width, hp_le_hp_add_mul_exc b (B ⊔ A) A F.width, abs_nonneg b]

end Factor
end GaussianFoundations.Rules
