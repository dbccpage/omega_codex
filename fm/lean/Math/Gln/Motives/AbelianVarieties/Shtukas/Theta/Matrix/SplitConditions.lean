import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.SmallMatrices
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.BoundedLeftInverse
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Theta.Mx
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Finset

variable {L R : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice R] [GaussianFoundations.RankLattice R] [CompleteSpace R] {sh : Formula L → ℝ} {𝒰 : Ultrafilter ℕ} {v : AlgebraicPrime} {Δ : ℝ}

namespace Split
variable {X : Space} {κ κ' : Type} [Fintype κ] [Fintype κ']

variable (v) in
def Follows (C : κ → Cond X) (P : κ → L) (B : Cond X) (p : L) : Prop :=
  ∃ M : ∀ c, Mat (C c).Y B.Y, (∀ c, Small v B.fee (M c)) ∧ (∀ c, P c ≤ p ∨ M c = 0) ∧
    ∀ᶠ D in atTop, B.mat D = ∑ c, M c D * (C c).mat D

theorem Follows.single {C : κ → Cond X} {P : κ → L} {B : Cond X} {p : L} (c : κ) (M : Mat (C c).Y B.Y)
    (s : Small v B.fee M) (le : P c ≤ p) (e : ∀ D, M D * (C c).mat D = B.mat D) : Follows v C P B p := by
  classical
  refine ⟨Pi.single c M, fun d => ?_, fun d => ?_, .of_forall fun D => ?_⟩
  · rcases eq_or_ne d c with rfl | h
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]; exact .zero
  · rcases eq_or_ne d c with rfl | h
    exacts [.inl le, .inr (Pi.single_eq_of_ne h _)]
  · rw [Fintype.sum_eq_single c fun d h => by simp [Pi.single_eq_of_ne h], Pi.single_eq_same, e]

def Bounds (v : AlgebraicPrime) (X : Space) (Q : ∀ D, (X.ix D → Qbar) → ℝ → Prop) : Prop :=
  ∃ M : ℝ, ∀ᶠ D in atTop, ∀ x r, 0 < r → Q D x r → ∀ j, v.abs (x j) ≤ M * r

theorem Follows.id {C : κ → Cond X} {P : κ → L} {p : L} (s : ∀ c, (C c).Small v)
    (b : Bounds v X fun D x r => ∀ c, P c ≤ p → ∀ i, v.abs (((C c).mat D).mulVec x i) ≤ r) : Follows v C P (.id X) p := by
  classical
  choose K fd hK using fun c => (s c).field
  obtain ⟨M, b⟩ := b
  let A (D) : Matrix (Σ c, (C c).Y.ix D) (X.ix D) Qbar := .of fun i j => if P i.1 ≤ p then (C i.1).mat D i.2 j else 0
  have : ∀ᶠ D in atTop, ∃ l : Matrix (X.ix D) (Σ c, (C c).Y.ix D) Qbar,
      l * A D = 1 ∧ ∀ j i, l j i ∈ ⨆ c, K c ∧ v.abs (l j i) ≤ M := by
    filter_upwards [b, eventually_all.2 hK] with D b k
    refine exists_left_inverse _ _ _ (fun i j => ?_) fun x r pos h => b x r pos fun c le i => ?_
    · exact ite_mem.2 ⟨fun _ => le_iSup K i.1 (k _ _ _), fun _ => zero_mem _⟩
    · simpa [A, Matrix.mulVec, le] using h ⟨c, i⟩
  obtain ⟨l, hl⟩ := skolem.1 this
  refine ⟨fun c D => .of fun j i => if P c ≤ p then l D j ⟨c, i⟩ else 0, fun c => ?_, fun c => ?_, ?_⟩
  · refine .of_le (⨆ c, K c) M (hl.mono fun D h j i => ?_)
    have := h.2 j ⟨c, i⟩
    by_cases le : P c ≤ p <;> simp [le, this, (v.abs.nonneg _).trans this.2]
  · exact or_iff_not_imp_left.2 fun h => by ext; simp [h]
  · refine hl.mono fun D h => h.1.symm.trans ?_
    ext j k
    simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma, A]

theorem derive (S : MatrixConditionReduction L sh 𝒰 v Δ) {C : κ → Cond X} {C' : κ' → Cond X} {P : κ → L} {P' : κ' → L}
    (s : ∀ c, (C c).Small v) (s' : ∀ c, (C' c).fee = 0 ∧ (C' c).Small v) (h : ∀ c, Follows v C' P' (C c) (P c)) :
    S.sol C' (fun c => .var (P' c)) ≤ S.sol C fun c => .var (P c) := by
  choose M a b e using h
  simpa using S.transfer (X₀ := X) (t := 0) (fun _ => 1) M (fun _ => 1) (fun _ => 1) s s' .one a b
    (fun c => .of_eq_zero ((e c).mono fun D e => by rw [Matrix.mul_one, ← e, sub_self])) le_rfl .one .one (by simp)

def cons {α : Type*} (a : α) (f : κ → α) : Option κ → α := fun o => o.elim a f

section
variable {ρ : L → R} (S : MatrixConditionReduction L (fun p => GaussianFoundations.rk (p.eval ρ)) 𝒰 v Δ) (C : κ → Cond X)

theorem sol_mono {P Q : κ → Formula L} (h : ∀ c, (P c).eval ρ ≤ (Q c).eval ρ) : S.sol C P ≤ S.sol C Q := by
  simpa [Formula.eval, inf_of_le_left (h _)] using S.lip C P Q

def within (P : κ → Formula L) (a : L) : ℝ := S.sol (cons (.id X) C) (cons (.var a) P)

theorem within_var (P : κ → L) (a : L) :
    within S C (fun c => .var (P c)) a = S.sol (cons (.id X) C) fun c => .var (cons a P c) :=
  congrArg _ (funext fun c => by cases c <;> rfl)

theorem within_mono {P Q : κ → Formula L} (a) (h : ∀ c, (P c).eval ρ ≤ (Q c).eval ρ) : within S C P a ≤ within S C Q a :=
  sol_mono S _ (Option.forall.2 ⟨le_rfl, h⟩)

end

section
variable {ρ : GaussianFoundations.Flag.Map L R} (S : MatrixConditionReduction L (fun p => GaussianFoundations.rk (p.eval ρ)) 𝒰 v Δ) (C : κ → Cond X) (gr : GaussianFoundations.Flag.Map.IsSpec ρ)
include gr

theorem within_le (P a) : within S C P a ≤ X.dim 𝒰 * GaussianFoundations.rk a := by
  simpa [cons, Formula.eval, gr.rk_eq, within] using S.le_of_id (C := cons (.id X) C) (cons (.var a) P) (c := none) rfl

theorem within_add (P Q : κ → Formula L) {a b lo hi : L} (l : ρ a ⊓ ρ b ≤ ρ lo) (ha : a ≤ hi) (hb : b ≤ hi) :
    within S C P a + within S C Q b ≤
      within S C (fun c => (P c).inf (Q c)) lo + within S C (fun c => (P c).sup (Q c)) hi :=
  (S.add_le _ _ _).trans (add_le_add (sol_mono S _ (Option.forall.2 ⟨l, fun _ => le_rfl⟩))
    (sol_mono S _ (Option.forall.2 ⟨sup_le (ρ.mono ha) (ρ.mono hb), fun _ => le_rfl⟩)))

variable {C} (tot : GaussianFoundations.rk (⊤ : L) = 1) (s : ∀ c, (C c).Small v)
include tot s

theorem le_within (a : L) : X.dim 𝒰 * GaussianFoundations.rk a ≤ within S C (fun _ => .var a) a := by
  have l := S.lip (fun _ : Unit => Cond.id X) (fun _ => .var ⊤) fun _ => .var a
  have t : GaussianFoundations.rk (⊤ : L) = 1 := tot
  simp only [S.top, Formula.eval, inf_of_le_right (ρ.mono le_top), gr.rk_eq, t, Fintype.sum_unique] at l
  have s' : ∀ c, (cons (.id X) C c).Small v := Option.forall.2 ⟨.one, s⟩
  rw [within_var]
  refine le_trans (by linarith) (derive S (C' := fun _ : Unit => .id X) (P' := fun _ => a) s' (fun _ => ⟨rfl, .one⟩) fun c => ?_)
  exact .single () _ (s' c) (by cases c <;> rfl) fun _ => Matrix.mul_one _

theorem within_cut (P : κ → Formula L) {a b : L} (le : b ≤ a) : within S C P a + X.dim 𝒰 * GaussianFoundations.rk b ≤
    within S C (fun c => (P c).inf (.var b)) b + within S C (fun c => (P c).sup (.var b)) a :=
  (add_le_add le_rfl (le_within S gr tot s b)).trans (within_add S C gr _ _ inf_le_right le_rfl le)

theorem within_step (z : ∀ c, (C c).fee = 0) (P : κ → L) {a b : L} (le : b ≤ a) {B : Cond X} (zB : B.fee = 0) (sB : B.Small v)
    (h : Bounds v X fun D x r =>
      (∀ i, v.abs ((B.mat D).mulVec x i) ≤ r) ∧ ∀ c, P c ≤ b → ∀ i, v.abs (((C c).mat D).mulVec x i) ≤ r) :
    within S C (fun c => .var (P c)) a ≤
      within S C (fun c => .inf (.var (P c)) (.var b)) b + B.Y.dim 𝒰 * (GaussianFoundations.rk a - GaussianFoundations.rk b) := by
  have s₁ : ∀ c, (cons (.id X) C c).fee = 0 ∧ (cons (.id X) C c).Small v := Option.forall.2 ⟨⟨rfl, .one⟩, fun c => ⟨z c, s c⟩⟩
  have s₂ : ∀ c, (cons B (cons (.id X) C) c).fee = 0 ∧ (cons B (cons (.id X) C) c).Small v := Option.forall.2 ⟨⟨zB, sB⟩, s₁⟩
  have h₁ := derive S (P' := cons a P) (P := cons a (cons a P)) (fun c => (s₂ c).2) s₁ (Option.forall.2
    ⟨.single none B.mat sB le_rfl fun _ => Matrix.mul_one _,
      fun c => .single c (fun _ => (1 : Matrix ((cons (.id X) C c).Y.ix _) _ _)) (Small.one.mono (s₁ c).1.ge) le_rfl fun _ => Matrix.one_mul _⟩)
  have h₂ := S.lip (cons B (cons (.id X) C)) (fun c => .var (cons a (cons a P) c)) fun c => .var (cons b (cons a P) c)
  rw [Fintype.sum_option, sum_eq_zero fun c _ => by simp [cons, Formula.eval]] at h₂
  change _ ≤ _ + (B.Y.dim 𝒰 * (GaussianFoundations.rk (ρ a) - GaussianFoundations.rk (ρ a ⊓ ρ b)) + 0) at h₂
  rw [inf_of_le_right (ρ.mono le), gr.rk_eq, gr.rk_eq] at h₂
  have h₃ := derive S (P' := cons b (cons a P)) (P := cons b P) (fun c => (s₁ c).2) s₂ (Option.forall.2
    ⟨.id (fun c => (s₂ c).2) (h.imp fun _ h => h.mono fun _ h x r p k => h x r p ⟨k none le_rfl, fun c => k (some (some c))⟩),
      fun c => .single (some (some c)) (Cond.id (C c).Y).mat (Small.one.mono (z c).ge) le_rfl fun _ => Matrix.one_mul _⟩)
  rw [← within_var] at h₁ h₃
  linarith [within_cut S gr tot s (fun c => .var (P c)) (le_refl b), within_le S C gr (fun c => .sup (.var (P c)) (.var b)) b]

end

theorem sup_succ (E : ℕ → L) (k : ℕ) : (range (k + 1)).sup E = (range k).sup E ⊔ E k := by
  rw [range_add_one, sup_insert, sup_comm]

theorem len_succ (E : ℕ → L) (k : ℕ) : GaussianFoundations.rk ((range (k + 1)).sup E) ≤ GaussianFoundations.rk ((range k).sup E) + GaussianFoundations.rk (E k) := by
  rw [sup_succ]
  linarith [GaussianFoundations.rk_sup_add_inf ((range k).sup E) (E k), GaussianFoundations.rk_nonneg ((range k).sup E ⊓ E k)]

theorem splits_inf {W : HeightedPlaceSystem} {Ω : Type} [Finite Ω] [Nonempty Ω] {n k : ℕ} {E : ℕ → W.L Ω} (h : Splits W n E) (lt : k < n) (ω Δ) :
    (W.red ω Δ).sub ((range k).sup E) ⊓ (W.red ω Δ).sub (E k) = ⊥ := by
  have ht : W.ht ((range k).sup E) = 0 := sup_induction (p := fun a => W.ht a = 0) (W.ht_bot Ω)
    (fun a ha b hb => by simpa [ha, hb] using le_add_self.trans (W.ht_submod a b))
    fun j hj => h.neutral j ((mem_range.1 hj).trans lt)
  have e (n) : ∑ k ∈ range n, GaussianFoundations.rk ((range k).sup E ⊓ E k) = ∑ k ∈ range n, GaussianFoundations.rk (E k) - GaussianFoundations.rk ((range n).sup E) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, sum_range_succ, sup_succ]; linarith [GaussianFoundations.rk_sup_add_inf ((range n).sup E) (E n)]
  have z := (sum_eq_zero_iff_of_nonneg fun k _ => GaussianFoundations.rk_nonneg _).1
    ((e n).trans (by rw [h.sum, h.sup]; exact sub_eq_zero.2 (W.total_eq Ω).symm)) k (mem_range.2 lt)
  by_contra ne
  exact (GaussianFoundations.rk_strictMono (bot_lt_iff_ne_bot.2 ne)).ne' (((W.meet_neutral ω Δ ht (h.neutral k lt)).trans z).trans GaussianFoundations.rk_bot.symm)

theorem exists_more {A : Type} [Fintype A] {G : Germs A} {g : Grid} (ok : g.HasPositiveParameters) (reg : G.Regular v)
    (u : ↑𝒰 ≤ (atTop : Filter ℕ)) (o : A → ℕ) {δ : ℝ} (hδ : max (G.D * g.κ - g.η * ∑ a, (o a : ℝ)) 0 < δ) :
    ∃ B : Cond (polys G.D g.κ), B.fee = 0 ∧ B.Small v ∧ B.Y.dim 𝒰 ≤ δ ∧ Bounds v (polys G.D g.κ) fun D x r =>
      (∀ i, v.abs ((B.mat D).mulVec x i) ≤ r) ∧ ∀ a, ∀ j < o a, ∀ i, v.abs ((tay G g.κ g.η a j D).mulVec x i) ≤ r := by
  classical
  rw [max_lt_iff] at hδ
  rcases isEmpty_or_nonempty A with _ | ⟨⟨a₀⟩⟩
  · refine ⟨.id _, rfl, .one, (dim_polys u _ ok.1.le).trans_le (by simpa using hδ.1.le), 1, .of_forall fun D x r _ h j => ?_⟩
    simpa using h.1 j
  obtain ⟨K, _, hK⟩ := G.field
  obtain ⟨M₀, -, hM⟩ := G.bound
  obtain ⟨c, M, zeros⟩ := reg.zeros
  refine ⟨⟨jets δ, fun D => .of fun r i => (PowerSeries.X ^ (i.2 : ℕ) * G.f i.1 a₀).coeff (o a₀ * num g.η D + r), 0⟩, rfl,
    .of_le K (Real.exp (M₀ v)) (.of_forall fun D r i => ?_), (dim_jets u hδ.2.le).le, M, ?_⟩
  · simp only [Matrix.of_apply, PowerSeries.coeff_X_pow_mul']
    split_ifs
    · exact ⟨hK _ _ _, (hM v _ _ _).trans (by simp [reg.b_eq])⟩
    · simp [(Real.exp_pos _).le]
  have t₁ := ((tendsto_num ok.1.le).const_mul (G.D : ℝ)).add (tendsto_sq.const_div_atTop (c : ℝ))
  have t₂ := ((tendsto_num ok.2.le).const_mul (∑ a, (o a : ℝ))).add (tendsto_num hδ.2.le)
  filter_upwards [t₁.eventually_lt t₂ (by linarith [hδ.1]), tendsto_sq.eventually_gt_atTop 0] with D lt pos x r hr h j
  simp only [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right pos] at lt
  let P (i : Fin G.D) : Polynomial Qbar := ∑ k : Fin (num g.κ D), .C (x (i, k)) * .X ^ (k : ℕ)
  have co (a m) : (G.taylor (.id _) P a).coeff m = ∑ i, (PowerSeries.X ^ (i.2 : ℕ) * G.f i.1 a).coeff m * x i := by
    rw [Germs.taylor, map_sum]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (Fintype.sum_prod_type _).symm
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, sum_mul, map_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.map_id]
    exact mul_comm _ _
  have := zeros (num g.κ D) (fun a => o a * num g.η D + if a = a₀ then num δ D else 0) P r hr
    (by simp only [sum_add_distrib, ← sum_mul, sum_ite_eq', mem_univ, ite_true]; exact_mod_cast lt.le)
    (fun i => Polynomial.natDegree_le_of_degree_le (Polynomial.degree_sum_fin_lt _).le) (fun a m hm => by
      rw [co]
      rcases lt_or_ge m (o a * num g.η D) with l | l
      · have := h.2 a (m / num g.η D) (Nat.div_lt_of_lt_mul (mul_comm (o a) _ ▸ l))
          ⟨m % num g.η D, Nat.mod_lt _ (Nat.pos_of_lt_mul_left l)⟩
        simpa only [tay, Matrix.mulVec, dotProduct, Matrix.of_apply, Nat.div_add_mod'] using this
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
        have k' := Nat.lt_of_add_lt_add_left hm
        split_ifs at k' with e
        · subst e; exact h.1 ⟨k, k'⟩
        · omega) j.1 j.2
  simpa [P, Fin.val_inj] using this

end Split

namespace MatrixConditionReduction
open Split
variable {A : Type} [Fintype A] {G : Germs A} {g : Grid}

theorem loc_le (S : MatrixConditionReduction L sh 𝒰 v Δ) (P Q : A → ℕ → Formula L) (ok : g.HasPositiveParameters) :
    S.loc G g P ≤ S.loc G g Q + g.η * ∑ a, ∑ j ∈ range g.m, (sh (P a j) - sh ((P a j).inf (Q a j))) := by
  refine (S.lip _ _ fun c => Q c.1 c.2).trans_eq (congrArg _ ?_)
  simp only [dim_jets S.le_atTop ok.2.le, ← mul_sum, Fintype.sum_prod_type, sum_range]

theorem loc_add_le (S : MatrixConditionReduction L sh 𝒰 v Δ) (P Q : A → ℕ → Formula L) : S.loc G g P + S.loc G g Q ≤
    S.loc G g (fun a j => (P a j).inf (Q a j)) + S.loc G g fun a j => (P a j).sup (Q a j) := S.add_le _ _ _

variable {W : HeightedPlaceSystem} {Ω : Type} [Finite Ω] [Nonempty Ω] {ω : W.Place} {n : ℕ} {E : ℕ → W.L Ω}
  (S : MatrixConditionReduction (W.L Ω) (share W ω Δ) 𝒰 (W.pri ω) Δ)

theorem loc_graded (P : A → ℕ → Formula (W.L Ω)) (ok : g.HasPositiveParameters) (sp : Splits W n E) :
    S.loc G g P ≤ S.loc G g fun a j => graded W E (P a j) n := by
  change MatrixConditionReduction (W.L Ω) (fun p => GaussianFoundations.rk (p.eval ⇑((W.red ω Δ).subFlagMap₂ (Ω := Ω)))) 𝒰 (W.pri ω) Δ at S
  have gr := (W.red ω Δ).grade Ω
  have cut := @within_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ gr (W.total_eq Ω) (conds_small G ok (W.pri ω))
  set C := conds G g (W.pri ω)
  have key (k) (le : k ≤ n) : within (ρ := ⇑((W.red ω Δ).subFlagMap₂ (Ω := Ω))) S C (fun c => (P c.1 c.2).inf (.var ((range k).sup E))) ((range k).sup E) ≤
      within (ρ := ⇑((W.red ω Δ).subFlagMap₂ (Ω := Ω))) S C (fun c => graded W E (P c.1 c.2) k) ((range k).sup E) := by
    induction k with
    | zero => exact within_mono S C _ fun _ => inf_le_right
    | succ k ih =>
      have l₁ : (range k).sup E ≤ (range (k + 1)).sup E := le_sup_left.trans (sup_succ E k).ge
      have l₂ : E k ≤ (range (k + 1)).sup E := le_sup_right.trans (sup_succ E k).ge
      have ln := mul_le_mul_of_nonneg_left (len_succ E k) ((polys G.D g.κ).dim_nonneg 𝒰)
      simp only [graded]
      set a := (range (k + 1)).sup E
      set b := (range k).sup E
      linarith [ih (by omega), cut (fun c => (P c.1 c.2).inf (.var a)) l₁,
        cut (fun c => ((P c.1 c.2).inf (.var a)).sup (.var b)) l₂,
        within_le S C gr (fun c => (((P c.1 c.2).inf (.var a)).sup (.var b)).sup (.var (E k))) a,
        within_mono (ρ := ⇑((W.red ω Δ).subFlagMap₂ (Ω := Ω))) S C (P := fun c => ((P c.1 c.2).inf (.var a)).inf (.var b)) (Q := fun c => (P c.1 c.2).inf (.var b)) b
          fun _ => inf_le_inf_right _ inf_le_left,
        within_add S C gr (fun c => graded W E (P c.1 c.2) k) (fun c => (((P c.1 c.2).inf (.var a)).sup (.var b)).inf (.var (E k)))
          (lo := ⊥) ((splits_inf sp le ω Δ).trans_le bot_le) l₁ l₂,
        (within_le S C gr (fun c => (graded W E (P c.1 c.2) k).inf ((((P c.1 c.2).inf (.var a)).sup (.var b)).inf (.var (E k)))) ⊥).trans_eq
          (mul_eq_zero_of_right _ GaussianFoundations.rk_bot)]
  have := key n le_rfl
  rw [sp.sup] at this
  exact (S.option (cons (.id _) C) (cons (.var ⊤) fun c => P c.1 c.2) rfl).ge.trans
    ((within_mono (ρ := ⇑((W.red ω Δ).subFlagMap₂ (Ω := Ω))) S C ⊤ fun _ => le_inf le_rfl (le_top.trans (W.red ω Δ).subFlagMap₂.top.ge)).trans (this.trans (S.option _ _ rfl).le))

theorem loc_split (o : A → ℕ → ℕ) (ok : g.HasPositiveParameters) (sp : Splits W n E) (reg : G.Regular (W.pri ω))
    (ho : ∀ a k, o a k ≤ g.m) : S.loc G g (fun a j => .var ({k ∈ range n | o a k ≤ j}.sup E)) ≤
      ∑ k ∈ range n, GaussianFoundations.rk (E k) * max (G.D * g.κ - g.η * ∑ a, (o a k : ℝ)) 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  change MatrixConditionReduction (W.L Ω) (fun p => GaussianFoundations.rk (p.eval ⇑((W.red ω Δ).subFlagMap₂ (Ω := Ω)))) 𝒰 (W.pri ω) Δ at S
  have gr := (W.red ω Δ).grade Ω
  have sm := conds_small G ok (W.pri ω)
  have z (c) : (conds G g (W.pri ω) c).fee = 0 := mul_eq_zero_of_right _ reg.b_eq
  set C := conds G g (W.pri ω)
  let P (n) (c : A × Fin g.m) := {k ∈ range n | o c.1 k ≤ c.2}.sup E
  have Ple (n c) : P n c ≤ (range n).sup E := sup_mono (filter_subset _ _)
  have Ps (n c) : P (n + 1) c = if o c.1 n ≤ c.2 then P n c ⊔ E n else P n c := by
    simp only [P, range_add_one, filter_insert]
    split_ifs <;> simp [sup_comm]
  have key (k) (le : k ≤ n) : within (ρ := ⇑((W.red ω Δ).subFlagMap₂ (Ω := Ω))) S C (fun c => .var (P k c)) ((range k).sup E) ≤
      ∑ k ∈ range k, GaussianFoundations.rk (E k) * (max (G.D * g.κ - g.η * ∑ a, (o a k : ℝ)) 0 + ε) := by
    induction k with
    | zero => exact (within_le S C gr _ ⊥).trans_eq (mul_eq_zero_of_right _ GaussianFoundations.rk_bot)
    | succ k ih =>
      have l₁ : (range k).sup E ≤ (range (k + 1)).sup E := le_sup_left.trans (sup_succ E k).ge
      obtain ⟨B, zB, sB, dB, bd⟩ := exists_more ok reg S.le_atTop (o · k) (lt_add_of_pos_right _ hε)
      refine (within_step S gr (W.total_eq Ω) sm z (P (k + 1)) l₁ zB sB (bd.imp fun _ h => h.mono fun _ h x r p e =>
        h x r p ⟨e.1, fun a j lt => e.2 (a, ⟨j, lt.trans_le (ho a k)⟩) ?_⟩)).trans ?_
      swap
      · simp only [Ps, not_le.2 lt, ite_false]; exact Ple _ _
      rw [sum_range_succ, mul_comm (GaussianFoundations.rk (E k))]
      refine add_le_add ((within_mono (ρ := ⇑((W.red ω Δ).subFlagMap₂ (Ω := Ω))) S C _ fun c => ?_).trans (ih (by omega)))
        (mul_le_mul dB (by linarith [len_succ E k]) (sub_nonneg.2 (FiniteCoverTheory.Flags.rk_monotone l₁)) (by positivity))
      set ρ : GaussianFoundations.Flag.Map (W.L Ω) _ := (W.red ω Δ).subFlagMap₂
      have up : P (k + 1) c ≤ P k c ⊔ E k := by rw [Ps]; split_ifs <;> simp
      set Z := ρ (P k c ⊔ E k) ⊓ ρ ((range k).sup E)
      have lo : ρ (P k c) ≤ Z := le_inf (ρ.mono le_sup_left) (ρ.mono (Ple k c))
      refine (inf_le_inf_right _ (ρ.mono up)).trans (lo.eq_of_not_lt fun lt => ?_).ge
      have a := GaussianFoundations.rk_sup_add_inf Z (ρ (E k))
      have b := FiniteCoverTheory.Flags.rk_monotone (sup_le inf_le_left (ρ.mono le_sup_right) : Z ⊔ ρ (E k) ≤ ρ (P k c ⊔ E k))
      have d := GaussianFoundations.rk_strictMono lt
      rw [le_bot_iff.1 ((inf_le_inf_right _ inf_le_right).trans (splits_inf sp le ω Δ).le : Z ⊓ ρ (E k) ≤ ⊥), GaussianFoundations.rk_bot] at a
      simp only [gr.rk_eq] at a b d
      linarith [GaussianFoundations.rk_sup_add_inf (P k c) (E k), GaussianFoundations.rk_nonneg (P k c ⊓ E k)]
  have := key n le_rfl
  simp only [sp.sup, mul_add, sum_add_distrib, ← sum_mul, sp.sum, one_mul] at this
  exact (S.option (cons (.id _) C) (cons (.var ⊤) fun c => .var (P n c)) rfl).ge.trans this

end MatrixConditionReduction
end ShtukaTheory.Theta.Mx
