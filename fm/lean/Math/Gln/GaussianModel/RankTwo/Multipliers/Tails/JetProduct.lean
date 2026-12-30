import Gln.GaussianModel.RankTwo.Multipliers.Tails.MatrixInequality

noncomputable section
namespace RankTwoForms.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv

variable {Ω L : Lin} [Tensor Ω] [Tensor L] {k F : SubField Ω} {p : Pt k F} {N A M B C C' D E X P W K K' R a b c : Ω.Sub Unit} {S T U : Set Site}
  {ε η α β : ℝ} {𝒳 : Set (Sys Ω)} {d : ℕ}

theorem excess_le_of_inf (l : X ⊓ D ≤ E) : exc X E ≤ exc X D := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; exact sub_le_sub_left (rk_mono (le_inf inf_le_left l)) _

structure Rig (p : Pt k F) (ε : ℝ) (S T U : Set Site) (D E c W K K' R : Ω.Sub Unit) : Prop where
  sites : U.Countable ∧ Disjoint p.sites U ∧ S ⊆ U ∧ T ⊆ U \ S ∧ On S D ∧ On S E ∧ On S c ∧ On T W ∧ On T K ∧ On T K' ∧ On U R
  mem : k D ∧ F E ∧ k c ∧ k W ∧ F K' ∧ k R
  basis : Basis k c D E
  le : R ≤ D ⊓ W
  span : exc (D ⊓ (W ⊓ K)) (E ⊔ R) ≤ ε * (exc D E * rk W)
  null : exc (p.part ⊓ R) (p.value D E ⊔ K') ≤ ε * p.mass * (exc D E * rk W)
  quot : W ⊓ K ≤ K'

namespace Rig
variable (h : Rig p ε S T U D E c W K K' R)
include h

theorem span_mul (oN : On Uᶜ N) (oA : On Uᶜ A) : exc (N ⊓ W ⊓ (A ⊔ K) ⊓ c) (A ⊔ E ⊔ N ⊓ R) ≤ exc N A * (ε * (exc D E * rk W)) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := h.sites
  have := exc_nonneg N A
  grw [← h.span]
  rw [← Cut.excess_inf_sup_of_indep (by apart), ← excess_sup_self₅ (A ⊔ (E ⊔ R))]
  refine (excess_le_of_inf ?_).trans (excess_mono₃ ?_ le_rfl)
  · have := Degree.kernel_mul (N' := ⊤) (A' := E ⊔ R) oN oA (by apart) (by apart)
    rw [inf_top_eq, top_inf_eq, Indep.inf_sup (Q := E) (by apart) (by apart)] at this
    exact le_trans (by order) (this.le.trans (by order))
  · rw [Degree.kernel_mul oN oA (by apart) (by apart), Indep.sup_inf (by apart) (by apart)]
    exact sup_le_sup (by order) (by have := h.basis.le; order)

theorem null_mul (g : p.Gen ε (sys N A * sys D E * sys W ⊥)) (kN : k N) (fA : F A) (oN : On (p.sites ∪ U)ᶜ N) (oA : On (p.sites ∪ U)ᶜ A) :
    exc (p.part ⊓ (N ⊓ R)) (p.value (N ⊓ D) (A ⊔ E) ⊔ K') ≤ 3 * ε * (p.mass * (exc N A * exc D E * rk W)) := by
  have ⟨⟨u, _, _, _, _, _, _, _, _, _, _⟩, ⟨kD, fE, _, kW, _, kR⟩, _, l, _, null, _⟩ := h
  obtain ⟨a, x, _⟩ := p.exists_basis kN fA (p.countable.union u)
  rw [Cut.sys_mul (by apart), Cut.sys_mul (by apart), sup_bot_eq] at g
  have la := x.le
  have one := g.excess_le_of_constant_le (k.inf kN kR) (k.inf x.mem kR) (by order) (by order)
  rw [Cut.excess_inf_of_indep (M := W) (by apart) (by apart), Cut.excess_inf_sup_of_indep (M := D) (by apart), excess_eq_zero₂.2 (show N ⊓ R ≤ _ from
    (inf_le_inf_right _ x.span).trans (by rw [Indep.sup_inf (by apart) (by apart)]; order))] at one
  have two : exc (p.part ⊓ (a ⊓ R)) (p.value (N ⊓ D) (A ⊔ E) ⊔ K') ≤ rk a * exc (p.part ⊓ R) (p.value D E ⊔ K') :=
    excess_tensor_le (by apart) (by apart) (by order) <| by
      rw [Indep.sup_inf (by apart) (by apart), inf_comm N, sup_comm A]; exact sup_le_sup (p.value_le kD fE kN fA la) inf_le_left
  have := rk_nonneg a
  grw [null, x.rk] at two
  refine (exc_le_add_of_le_sup _ _ (sup_le_sup_right (le_sup_of_le_left ?_) _) le_rfl).trans ((add_le_add one two).trans (by linarith))
  exact p.value_mono (by member p) (by member p) (by member p) (by member p) (by apart) (by apart) inf_le_left inf_le_right

theorem excess_le_of_generic_product (g₁ : p.Gen ε (sys N A)) (g₂ : p.Gen ε (sys N A * sys D E)) (g₃ : p.Gen ε (sys N A * sys D E * sys W ⊥)) (e0 : 0 ≤ ε) (kC : k C) (kC' : k C')
    (l : C ≤ N ⊓ W) (l' : C' ≤ N ⊓ W) (oN : On (p.sites ∪ U)ᶜ N := by apart) (oA : On (p.sites ∪ U)ᶜ A := by apart) (oC : On (p.sites ∪ S)ᶜ C := by apart)
    (oC' : On (p.sites ∪ S)ᶜ C' := by apart) :
    exc (p.part ⊓ C) (p.value N A ⊔ K' ⊔ p.part ⊓ C') ≤ p.mass * (exc C (A ⊔ K ⊔ C') + 8 * ε * exc N A * rk W) := by
  have ⟨⟨u, _, _, _, _, _, _, _, _, _, _⟩, ⟨kD, fE, kc, kW, _, kR⟩, ⟨⟨_, lc, tc⟩, rc⟩, lR, _, _, _⟩ := h
  have ⟨kN, fA, rN⟩ := Sys.over_sys.1 g₁.over
  have rD : 0 < exc D E := pos_of_mul_pos_right (by simpa only [Sys.rank_mul, Sys.rank_sys] using g₂.over.pos) rN.le
  have null := h.null_mul g₃ kN fA oN oA
  rw [Cut.sys_mul (by apart)] at g₂ g₃
  rw [Cut.sys_mul (by apart), sup_bot_eq] at g₃
  have generic : exc (C ⊓ c) (A ⊔ E ⊔ (C' ⊓ c ⊔ N ⊓ R)) ≤ exc D E * exc C (A ⊔ K ⊔ C') + exc N A * (ε * (exc D E * rk W)) := by
    refine (exc_le_add_of_le_sup (D₁ := (C' ⊔ N ⊓ W ⊓ (A ⊔ K)) ⊓ c) _ _ ?_ (by order)).trans (add_le_add ?_ (h.span_mul (by apart) (by apart)))
    · rw [Indep.sup_inf (by apart) (by apart)]; order
    · rw [exc_inf_inf_of_indep (by apart) (by apart), rc]
      exact mul_le_mul_of_nonneg_left (excess_le_of_inf (by rw [inf_comm (N ⊓ W), ← sup_inf_assoc_of_le _ l']; order)) rD.le
  have kept := g₃.excess_le_of_constant_le (C := C ⊓ c) (C' := C' ⊓ c ⊔ N ⊓ R) (by member p) (by member p) (by order) (by order)
  rw [Cut.excess_inf_of_indep (M := W) (by apart) (by apart), Cut.excess_inf_sup_of_indep (M := D) (by apart), Indep.inf_sup (by apart) (by apart), ← inf_assoc] at kept
  have v : p.value (N ⊓ D ⊓ W) (A ⊔ E) ≤ p.value (N ⊓ D) (A ⊔ E) :=
    p.value_mono (by member p) (by member p) (by member p) (by member p) (by apart) (by apart) inf_le_left inf_le_right
  have mixed := (exc_le_add_of_le_sup (D := p.value (N ⊓ D) (A ⊔ E) ⊔ K' ⊔ p.part ⊓ C' ⊓ c) _ _ (by rw [inf_assoc p.part]; order) le_sup_left).trans (add_le_add kept null)
  have inj := exc_sup_add_exc_le (E := p.part ⊓ N ⊓ W ⊓ c) (U := (p.value N A ⊔ K') ⊓ c) (V := p.value (N ⊓ D) (A ⊔ E) ⊔ K') (Y := p.part ⊓ C ⊓ c) (Y' := p.part ⊓ C' ⊓ c)
    (by rw [Indep.sup_inf (by apart) (by apart)]; exact sup_le_sup (p.value_le kN fA kD fE lc) inf_le_left) (by order) (by order)
  have x : exc (p.part ⊓ N ⊓ W ⊓ c) (p.value (N ⊓ D) (A ⊔ E) ⊔ K') = exc (p.part ⊓ (N ⊓ c)) (p.value (N ⊓ D) (A ⊔ E)) * exc W K' := by
    rw [inf_right_comm, inf_assoc p.part, Cut.excess_inf_sup_of_indep (by apart)]
  rw [x, ← Indep.sup_inf (by apart) (by apart), exc_inf_inf_of_indep (by apart) (by apart), exc_inf_inf_of_indep (by apart) (by apart), Cut.excess_inf_sup_of_indep (M := W) (by apart), rc] at inj
  have lo := (g₂.bounds (k.inf kN kc) (by order)).2
  rw [Cut.excess_inf_sup_of_indep (N := N) (by apart), Cut.excess_inf_sup_of_indep (N := N) (by apart), tc, rc] at lo
  have := p.mass_pos
  have := exc_nonneg W K'
  refine le_of_mul_le_mul_left ?_ rD
  linear_combination inj + mixed + p.mass * generic + exc W K' * (lo + exc D E * (g₁.bounds kN le_rfl).1) + 2 * ε * p.mass * exc N A * exc D E * excess_le_rk₂ W K'

theorem le_image [Complete Ω] {S₁ S₂ : Set Site} {Z Z' : L.Sub Unit} (e : PartialFieldEmb F L) (g : p.Deep ε 𝒳 d) (η0 : 0 < η) (η1 : η ≤ 1) (e0 : 0 ≤ ε)
    (small : 1000 * ε ≤ η ^ 3) (deep : 64 ≤ d * η ^ 3) (iN : sys N A ∈ 𝒳) (iM : sys M B ∈ 𝒳) (iD : sys M B * sys D E ∈ 𝒳) (iW : sys M B * sys D E * sys W ⊥ ∈ 𝒳)
    (x : Basis k a N A) (y : Basis k b M B) (tP : Triv k P N A) (kX : k X) (lX : X ≤ M ⊓ W)
    (o : S₁.Countable ∧ S₂.Countable ∧ Disjoint (p.sites ∪ U) S₁ ∧ Disjoint (p.sites ∪ U ∪ S₁) S₂ ∧ On S₁ N ∧ On S₁ A ∧ On S₁ a ∧ On S₂ M ∧ On S₂ B ∧ On S₂ b ∧
      On (p.sites ∪ U ∪ S₂)ᶜ P ∧ On (p.sites ∪ S ∪ S₁)ᶜ X)
    (α0 : 0 ≤ α) (β0 : 0 ≤ β) (right : exc M B * ((α + ε) * rk W + exc W K - exc W K') ≤ exc X (B ⊔ K)) (left : (α + β) * (exc N A * rk W) ≤ rk P * exc W K')
    (l : Z ≤ e (p.part ⊓ N)) (l' : Z' ≤ e p.part) (oZ : On (p.sites ∪ S₁) Z) (oZ' : On p.sites Z') :
    exc M B * rk W * (α * exc Z (e (p.value N A)) + β * exc N A * exc Z' (e (p.value ⊤ ⊥)) - 21 * η * p.mass * exc N A) ≤
      exc (Z ⊓ e X ⊔ Z' ⊓ e (P ⊓ M ⊓ W)) (e (p.value (N ⊓ M) (A ⊔ B) ⊔ K')) := by
  have ⟨⟨u, _, _, _, _, _, _, _, _, _, _⟩, ⟨kD, fE, kc, kW, fK, kR⟩, z, lR, _, _, _⟩ := h
  obtain ⟨s₁, s₂, _, _, _, _, oa, _, _, _, _, _⟩ := o
  have ⟨kN, fA, rN⟩ := Sys.over_sys.1 (g.gen iN).over
  have ⟨kM, fB, rM⟩ := Sys.over_sys.1 (g.gen iM).over
  have ⟨kP, _, _⟩ := tP
  have ⟨⟨kb, lb, _⟩, rb⟩ := y
  have ⟨⟨_, lc, tc⟩, rc⟩ := z
  have rD : 0 < exc D E := pos_of_mul_pos_right (by simpa only [Sys.rank_mul, Sys.rank_sys] using (g.gen iD).over.pos) rM.le
  have rW : 0 < rk W := pos_of_mul_pos_right (by simpa only [Sys.rank_mul, Sys.rank_sys, excess_bot₂] using (g.gen iW).over.pos) (mul_pos rM rD).le
  have null := h.null_mul (N := N ⊓ M) (A := A ⊔ B) (by rw [← Cut.sys_mul (by apart)]; simpa only [mul_assoc] using g.two iN iW) (by member p) (by member p)
    (by apart) (by apart)
  obtain ⟨Y, ⟨⟨kY, lY, tY⟩, rY⟩, _⟩ := p.exists_basis (N := X ⊓ c ⊔ M ⊓ R) (A := B ⊔ E) (by member p) (by member p) (p.countable.union s₁)
  obtain ⟨U', u', _, _⟩ := Sys.exists_sites Y P
  rw [Cut.sys_mul (by apart)] at iD iW
  rw [Cut.sys_mul (by apart), sup_bot_eq] at iW
  have rMD : exc (M ⊓ D) (B ⊔ E) = _ := Cut.excess_inf_sup_of_indep (by apart)
  have m : Matrices k 𝒳 S₁ ((U ∪ S₁ ∪ S₂ ∪ U') \ p.sites) α β N A P (M ⊓ D) (B ⊔ E) (b ⊓ c) W K' Y := by
    refine ⟨⟨S₂ ∪ S, T, (((u.union s₁).union s₂).union u').mono Set.sdiff_subset, by and_intros <;> apart⟩, ⟨a, x, oa⟩,
      ⟨y.toTriv.mul z.toTriv, by rw [rMD, Indep.rk_inf (by apart), rb, rc]⟩, tP, ⟨kY, lY.trans (by order), tY⟩, kW, ⟨iN, iD, iW⟩, ⟨α0, β0⟩, ?_, left⟩
    have one : exc ((X ⊔ M ⊓ W ⊓ (B ⊔ K)) ⊓ c) (B ⊔ E) = (exc X (B ⊔ M ⊓ W ⊓ (B ⊔ K)) + (exc M B * rk W - exc M B * exc W K)) * exc D E := by
      rw [Cut.excess_inf_sup_of_indep (by apart), tc, rc, exc_sup_left_eq_add, Cut.excess_inf_left_of_le le_sup_left, Cut.excess_inf_of_indep (M := W) (A := B) (by apart) (by apart), Cut.excess_inf_sup_of_indep (by apart)]
    have two := excess_le_excess_sup_add₂ ((X ⊔ M ⊓ W ⊓ (B ⊔ K)) ⊓ c) (X ⊓ c ⊔ M ⊓ R) (B ⊔ E)
    rw [one, ← rY, Indep.sup_inf (by apart) (by apart)] at two
    grw [excess_sup_le₂ (X ⊓ c), excess_eq_zero₂.2 (show X ⊓ c ≤ _ from le_sup_of_le_right le_sup_left)] at two
    rw [rMD]
    linear_combination two + (excess_mono₃ le_rfl (sup_le_sup_left (le_sup_right (a := X ⊓ c)) _)).trans (h.span_mul (N := M) (A := B) (by apart) (by apart)) +
      exc D E * (right + excess_mono₃ (le_refl X) (show B ⊔ M ⊓ W ⊓ (B ⊔ K) ≤ B ⊔ K by order))
  have main := (g.map e).le_image (X := Z) (X' := Z') η0 η1 e0 small deep (m.map (p := p) e kN fA (by member p) (by member p) fK) Set.disjoint_sdiff_right
    (l.trans (e.map_inf (by member p) (by member p)).le) l' oZ oZ'
  have v₀ := p.map_value e (N := ⊤) (A := ⊥) k.top (Class.bot _)
  rw [e.map_top, e.map_bot] at v₀
  simp (disch := member p) only [Pt.share, ← e.map_inf, ← e.map_sup, Pt.map_value, v₀, e.exc_apply_apply, e.rk_eq, Pt.map_mass, excess_bot₂, rk_top, Nat.card_unique, Nat.cast_one, rMD] at main
  have μ0 := p.mass_pos
  rw [le_div_iff₀ (by positivity)] at main
  have on {S X} (o : On S X) (f : F X) : On S (e X) := (on_emb (X := X) e f).2 o
  have := on (S := S) (X := c) ‹_› (by member p)
  have := on (S := (p.sites ∪ S ∪ S₁)ᶜ) (X := X) ‹_› (by member p)
  have := on (S := (p.sites ∪ S₁)ᶜ) (X := M ⊓ R) (by apart) (by member p)
  have := on (S := Sᶜ) (X := P ⊓ M ⊓ W) (by apart) (by member p)
  have := on (S := Sᶜ) (X := p.value (N ⊓ M) (A ⊔ B) ⊔ K') (by apart) (by member p)
  have le : Z ⊓ e Y ⊔ Z' ⊓ e (P ⊓ (b ⊓ c) ⊓ W) ≤ (Z ⊓ e X ⊔ Z' ⊓ e (P ⊓ M ⊓ W)) ⊓ e c ⊔ e (p.part ⊓ (N ⊓ M ⊓ R)) := by
    grw [e.mono (by member p) (by member p) lY]
    rw [e.map_sup (by member p) (by member p), e.map_inf (X := X) (by member p) (by member p), Indep.inf_sup (by apart) (by apart)]
    have := e.mono (by member p) (by member p) lb
    simp (disch := member p) only [e.map_inf] at l ⊢
    clear * - l this
    exact sup_le (sup_le_sup (le_inf (le_sup_of_le_left (by order)) (by order)) (by order)) (le_sup_of_le_left (le_inf (le_sup_of_le_right (by order)) (by order)))
  have tens := excess_tensor_le (X := Z ⊓ e X ⊔ Z' ⊓ e (P ⊓ M ⊓ W)) (a := e c) (D := e (p.value (N ⊓ M) (A ⊔ B) ⊔ K')) (D' := e (p.value (N ⊓ M ⊓ D) (A ⊔ B ⊔ E) ⊔ K'))
    (by apart) (by apart) le_rfl <| by
      rw [← e.map_inf (by member p) (by member p), e.le_iff (by member p) (by member p), Indep.sup_inf (by apart) (by apart)]
      exact sup_le_sup (p.value_le (by member p) (by member p) kD fE lc) inf_le_left
  grw [le, excess_sup_le₂, ← inf_assoc N, ← sup_assoc A, tens, e.exc_apply_apply (X := p.part ⊓ (N ⊓ M ⊓ R)) (by member p) (by member p), null, e.rk_eq (by member p), rc] at main
  refine le_of_mul_le_mul_left ?_ rD
  have ε1 : 3 * ε ≤ η := by linarith [pow_le_of_le_one η0.le η1 three_ne_zero]
  linear_combination (norm := (apply le_of_eq; field_simp; ring)) main + p.mass * exc N A * exc M B * exc D E * rk W * ε1 +
    3 * ε * p.mass * exc D E * rk W * Cut.excess_inf_sup_of_indep (N := N) (M := M) (A := A) (B := B) (by apart)

end Rig
end RankTwoForms.Tails
