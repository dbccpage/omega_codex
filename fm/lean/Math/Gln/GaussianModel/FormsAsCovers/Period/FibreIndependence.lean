import Gln.GaussianModel.FormsAsCovers.SheafTests.SumOverPatches

namespace FormsAsCovers.Period

open FormsAsCovers.Tests Filter Space Sheaves Polynomial

variable {P P' : Type} {i : P' → P} {T : Sheaves P} {T' : Sheaves P'} {B D u : P → ℝ} {ρ : T.Ob → T'.Ob} {M : T.Ob} {χ : T'.Ob → ℝ}

theorem op_X_eq {Q χ} (q : T.IsThick Q) (a : T.Additive Q χ) (m : Q M) {n : ℕ} (l : 2 * T.C ≤ n) :
    T.op (.X u) χ M = T.act (aeval (1 - T.shift (-u)) (X * (exists_logPoly n).choose)) χ M := by
  obtain ⟨p, e⟩ : X ^ (2 * T.C) ∣ X * (exists_logPoly (2 * T.C)).choose - X * (exists_logPoly n).choose := by
    have z : AdjoinRoot.root (X ^ (2 * T.C) : ℝ[X]) ^ (2 * T.C) = 0 := by rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
    simpa [← AdjoinRoot.mk_eq_mk] using ((exists_logPoly _).choose_spec _ _ z).symm.trans ((exists_logPoly n).choose_spec _ _ (pow_eq_zero_of_le l z))
  have := q.act_triv (x := aeval (1 - T.shift (-u)) (X ^ (2 * T.C) * p)) (by simpa using Ideal.mul_mem_right _ _ (T.pow_mem_triv (-u))) a m
  rw [← e, map_sub, map_sub] at this
  simpa [op_X, Sheaves.log, todd] using sub_eq_zero.1 this

variable (i T T' B ρ) in
structure Restricts : Prop where
  div {u : P → ℝ} : u ∈ T.Div → u ∘ i ∈ T'.Div
  ext {A M C : T.Ob} : T.Ext A M C → T.LiesOn B A → T.LiesOn B C → T'.Ext (ρ A) (ρ M) (ρ C)
  liesOn {D : P → ℝ} {M : T.Ob} : T.LiesOn B M → T.LiesOn D M → T'.LiesOn (D ∘ i) (ρ M)
  twist {u : P → ℝ} {M : T.Ob} : u ∈ T.Div → T.LiesOn B M → ρ (T.twist u M) = T'.twist (u ∘ i) (ρ M)

theorem restricts_cone (e : T.Eff D) : Restricts id T T B (T.cone D) :=
  ⟨id, fun t _ _ => T.cone_ext e t, fun _ => (thick_liesOn _).cone e, fun d _ => T.cone_twist e d _⟩

namespace Restricts

variable (h : Restricts i T T' B ρ)
include h

theorem additive (a : T'.Additive (T'.LiesOn (B ∘ i)) χ) : T.Additive (T.LiesOn B) (χ ∘ ρ) :=
  fun _ _ _ t x y z => a (h.ext t x z) (h.liesOn x x) (h.liesOn y y) (h.liesOn z z)

theorem op_X (d : u ∈ T.Div) (a : T'.Additive (T'.LiesOn (B ∘ i)) χ) (m : T.LiesOn B M) : T'.op (.X (u ∘ i)) χ (ρ M) = T.op (.X u) (χ ∘ ρ) M := by
  rw [op_X_eq (thick_liesOn _) a (h.liesOn m m) (le_max_right (2 * T.C) _), op_X_eq (thick_liesOn _) (h.additive a) m (le_max_left _ (2 * T'.C))]
  generalize X * (exists_logPoly _).choose = p
  induction p using Polynomial.induction_on generalizing M with
  | C c => simp [T.twist_zero, T'.twist_zero]
  | add p q x y => simp [x m, y m]
  | monomial n c x =>
    rw [pow_succ', mul_left_comm]
    generalize C c * X ^ n = p at x
    have e : T'.twist (-(u ∘ i)) (ρ M) = _ := (h.twist (neg_mem d) m).symm
    simp [act_shift (neg_mem d), act_shift (neg_mem (h.div d)), e, x m, x ((thick_liesOn _).twist _ m)]

end Restricts

variable {Y : Space P} {Y' : Space P'} (lift : ∀ u ∈ Y'.Div, ∃ v ∈ Y.Div, v ∘ i = u)
include lift

theorem exists_op {ζ' : Poly P'} (m : ζ' ∈ Algebra.adjoin ℝ (MvPolynomial.X '' Y'.Div)) : ∃ ζ, ∀ᶠ T in Y.rich, ∀ ⦃T' ρ χ M⦄, Restricts i T T' B ρ →
    T'.Additive (T'.LiesOn (B ∘ i)) χ → T.LiesOn B M → T'.op ζ' χ (ρ M) = T.op ζ (χ ∘ ρ) M := by
  induction m using Algebra.adjoin_induction with
  | mem _ m =>
    obtain ⟨u, m, rfl⟩ := m
    obtain ⟨u, d, rfl⟩ := lift u m
    exact ⟨_, (eventually_div d).mono fun _ d _ _ _ _ h => h.op_X d⟩
  | algebraMap c => exact ⟨.C c, by simp⟩
  | add _ _ _ _ x y =>
    obtain ⟨⟨ζ, x⟩, ξ, y⟩ := And.intro x y
    exact ⟨ζ + ξ, by filter_upwards [x, y] with _ x y _ _ _ _ h a m using by simp [x h a m, y h a m]⟩
  | mul _ _ _ _ x y =>
    obtain ⟨⟨ζ, x⟩, ξ, y⟩ := And.intro x y
    refine ⟨ζ * ξ, ?_⟩
    filter_upwards [x, y] with _ x y _ _ _ _ h a m
    rw [op_mul, op_mul, x h ((thick_liesOn _).additive_op a _) m]
    exact (thick_liesOn B).op_congr (fun _ => y h a) _ m

theorem eventually_cover_comp {ι : Type} [Fintype ι] [Inhabited ι] {F : ι → P' → ℝ} (d : B ∈ Y.Div) (k : ∀ x, F x ∈ Y'.Div) {c : ℝ} (hc : 0 ≤ c)
    (l : ∀ p, 0 < B (i p) → ∃ x, B (i p) ≤ c * F x p) : ∀ᶠ T in Y.rich, ∀ t, T.Additive (T.LiesOn B) t →
      (∀ x G N, (∀ p, 0 < G (i p) → G (i p) ≤ F x p) → T.LiesOn B N → T.LiesOn G N → t N = 0) → ∀ M, T.LiesOn B M → t M = 0 := by
  choose G g e using fun x => lift _ (k x)
  obtain rfl := funext e
  filter_upwards [eventually_cover (Option.elim · (B - c • ∑ x, G x ⊔ 0) G) d (by rintro (_ | x) <;> dsimp <;> divisor) (1 + c * Fintype.card ι) fun p q => by
    by_contra! n
    have s := Finset.sum_le_card_nsmul .univ (fun x => (1 + c * Fintype.card ι) * max (G x p) 0) (B p) fun x _ => by
      rw [mul_max_of_nonneg _ _ (by positivity)]; exact max_le (n (some x)).le (by simpa using q.le)
    have := n none
    simp [← Finset.mul_sum] at s this
    nlinarith] with T cov t a z
  refine cov t a fun x N m => z (x.getD default) _ N (fun p q => ?_) (m.mono fun _ _ => min_le_left ..) (m.mono fun _ _ => min_le_right ..)
  obtain _ | x := x
  swap; rfl
  replace q : c * ∑ x, max (G x (i p)) 0 < B (i p) := by simpa using q
  obtain ⟨x, l⟩ := l p (q.trans_le' (by positivity))
  refine (q.not_ge (l.trans ?_)).elim
  grw [← Finset.single_le_sum (fun x _ => le_max_right (G x (i p)) 0) (Finset.mem_univ x), ← le_max_left]; rfl

variable {Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ}

theorem patch_fibres (π : Patch Y' k Λ) (w : Weight Λ) (d : B ∈ Y.Div) (d' : B ∘ i ∈ Y'.Div) : ∀ᶠ T in Y.rich, ∀ ⦃T₁ T₂ ρ₁ ρ₂ χ₁ χ₂ t₁ t₂⦄ ⦃c : ℝ⦄,
    Restricts i T T₁ B ρ₁ → Restricts i T T₂ B ρ₂ → π.IsFar T₁ w (B ∘ i) χ₁ t₁ → π.IsFar T₂ w (B ∘ i) χ₂ t₂ →
      T₁.Additive (T₁.LiesOn (B ∘ i)) χ₁ → T₂.Additive (T₂.LiesOn (B ∘ i)) χ₂ →
        (∀ M, T.LiesOn B M → χ₁ (ρ₁ M) = c * χ₂ (ρ₂ M)) → ∀ M, T.LiesOn B M → t₁ (ρ₁ M) = c * t₂ (ρ₂ M) := by
  have form (r s) : π.form w r s ∈ Algebra.adjoin ℝ (MvPolynomial.X '' Y'.Div) := by
    have x {u} (d : u ∈ Y'.Div) : (.X u : Poly P') ∈ Algebra.adjoin ℝ (MvPolynomial.X '' Y'.Div) := Algebra.subset_adjoin ⟨u, d, rfl⟩
    have b (n : ℕ) := pow_mem (neg_mem (x (π.right.div s))) n
    exact sub_mem (mul_mem (x (π.weigh_a w r)) (sum_mem fun _ _ => mul_mem (pow_mem (x (π.left.div r)) _) (b _))) (mul_mem (x (π.weigh_b w s)) (b _))
  choose ζ e using fun r s => exists_op (B := B) lift (form r s)
  filter_upwards [eventually_all.2 fun r => eventually_all.2 (e r), eventually_countable_forall.2 fun n =>
    eventually_cover_comp lift d (π.part_div d' n) (by positivity) (π.exists_part (B ∘ i) n)] with T e cov T₁ T₂ ρ₁ ρ₂ χ₁ χ₂ t₁ t₂ c h₁ h₂ f₁ f₂ a₁ a₂ eq M m
  obtain ⟨n, a, b⟩ := (f₁.eventually_main.and f₂.eventually_main).exists
  refine sub_eq_zero.1 (cov n _ ((h₁.additive f₁.1).sub ((h₂.additive f₂.1).smul c)) (fun x G N l m g => sub_eq_zero.2 ?_) M m)
  have l₁ := (h₁.liesOn m g).mono l
  have l₂ := (h₂.liesOn m g).mono l
  obtain _ | x := x
  · simp [a _ l₁, b _ l₂]
  change t₁ (ρ₁ N) = c * t₂ (ρ₂ N)
  rw [f₁.cycle (h₁.liesOn m m) l₁, f₂.cycle (h₂.liesOn m m) l₂, e _ _ h₁ a₁ m, e _ _ h₂ a₂ m, (thick_liesOn B).op_congr (χ := χ₁ ∘ ρ₁) (χ' := c • χ₂ ∘ ρ₂) eq _ m]
  simp

variable {A : Atlas Y' k Λ ι L} (N : A.Net) (f : L → ℝ)

def HasFarTests (T' : Sheaves P') (B : P' → ℝ) (χ : T'.Ob → ℝ) : Prop :=
  T'.Additive (T'.LiesOn B) χ ∧ ∀ l, (A.patch (N.chart l)).IsFar T' (A.weight (N.chart l) (N.part l * f)) B χ (N.term T' f B χ l)

theorem test_fibres (d : B ∈ Y.Div) (d' : B ∘ i ∈ Y'.Div) : ∀ᶠ T in Y.rich, ∀ ⦃T₁ T₂ ρ₁ ρ₂ χ₁ χ₂⦄ ⦃c : ℝ⦄,
    Restricts i T T₁ B ρ₁ → Restricts i T T₂ B ρ₂ → HasFarTests N f T₁ (B ∘ i) χ₁ → HasFarTests N f T₂ (B ∘ i) χ₂ →
      (∀ M, T.LiesOn B M → χ₁ (ρ₁ M) = c * χ₂ (ρ₂ M)) → ∀ M, T.LiesOn B M → N.test T₁ f (B ∘ i) χ₁ (ρ₁ M) = c * N.test T₂ f (B ∘ i) χ₂ (ρ₂ M) := by
  filter_upwards [eventually_countable_forall.2 fun l => patch_fibres lift (A.patch (N.chart l)) (A.weight (N.chart l) (N.part l * f)) d d']
    with T e T₁ T₂ ρ₁ ρ₂ χ₁ χ₂ c h₁ h₂ f₁ f₂ eq M m
  exact (tsum_congr fun l => e l h₁ h₂ (f₁.2 l) (f₂.2 l) f₁.1 f₂.1 eq M m).trans tsum_mul_left

end FormsAsCovers.Period
