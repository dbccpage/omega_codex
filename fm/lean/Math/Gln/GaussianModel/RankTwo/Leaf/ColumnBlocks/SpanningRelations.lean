import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.TubeLattices
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.HighPowerGeneration
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Defs

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Congruence Rows Column Setting Filter Topology MeasureTheory Finset
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A E : G × Pt → K.Sub Unit}
  {R C R' C' : Samp K (G × Pt)} {U : Set Lattices.Lat} {t : ℚ} {a b c h s x ε ε' γ γ' π π' η : ℝ}

variable (T) in
def Spread (R C : Samp K (G × Pt)) (h ε γ π : ℝ) : Prop := ∃ (A B : _) (_ : HasLim A) (_ : HasLim B) (S : Set Site), (∀ z, On S (A z) ∧ On Sᶜ (B z)) ∧
  sampledSystem₂ ⊤ A = R ∧ sampledSystem₂ ⊤ B = C ∧ ∃ J ≤ ball 0, gap (level T T.ρ) (fun z => A z ⊔ B z) J (ball 1) ≤ ε * level T T.ρ (R * C).rank ∧
    (level T T.ρ).prob {z | γ * (R * C).rank z < omitted h J (A z)} ≤ π

instance [a : HasLim A] [e : HasLim E] : HasLim (Sum.elim A E) :=
  have ⟨⟨_, s, a⟩, _, t, e⟩ := And.intro a.out e.out
  .of_on (s.union t) (Sum.forall.2 ⟨fun z => On.inl (a z), fun z => On.inr (e z)⟩)

omit [ValuedField K] in
theorem sample_top_mul [HasLim A] [HasLim E] {S} (o : ∀ z, On S (A z) ∧ On Sᶜ (E z)) : sampledSystem₂ ⊤ A * sampledSystem₂ ⊤ E = sampledSystem₂ ⊤ fun z => A z ⊔ E z := by
  rw [sampledSystem_mul (Class.top _) (o · |>.1) (Class.top _) (o · |>.2), inf_idem]

theorem Based.target [HasLim A] (p : Based T b (sampledSystem₂ ⊤ A)) : Target (level T T.ρ) A (level T T.ρ (sampledSystem₂ ⊤ A).rank) := by
  simpa only [part, Set.preimage_univ, Weight.restrict_univ] using p.rebased.target T.ρ .univ

theorem Based.eq_top [HasLim A] {N} (p : Based T b (sampledSystem₂ N A)) : N = ⊤ := by
  obtain ⟨_, -, _, -, e⟩ := p
  obtain ⟨_, rfl, -⟩ := sample_eq_iff.1 e
  simp

theorem Spans.spread (k : Spans (level T T.ρ) R C h ε) (p : Based T a R) (q : Based T b C) (h₀ : 0 < h) (h₁ : h ≤ 2⁻¹) (γ₀ : 0 < γ) :
    Spread T R C h ε (1 + γ) (3 * ε / γ) := by
  obtain ⟨S, N, M, A, B, _, _, -, -, o, rfl, rfl, J, j, deep, full⟩ := k
  obtain rfl := p.eq_top; obtain rfl := q.eq_top
  replace o z := And.intro (o z).1 (o z).2.1
  simp only [inf_idem, lat_top] at j full
  refine ⟨A, B, ‹_›, ‹_›, S, o, rfl, rfl, J, j, deep, ?_⟩
  have u := (sample_top_mul o ▸ p.mul q).target
  rw [sample_top_mul o] at deep full ⊢
  generalize level T T.ρ (sampledSystem₂ ⊤ fun z => A z ⊔ B z).rank = x at *
  have b₁ := bdd_len A (ball 0) (J ⊔ ball h); have b₂ := bdd_len (fun z => A z ⊔ B z) J (ball 1)
  set W := {z | _ < omitted h J (A z)}
  have k := (level T T.ρ).mono (f := fun z => exc ⊤ (A z ⊔ B z) * (h + W.indicator (fun _ => h * γ) z))
    (g := fun z => len (ball 0) (J ⊔ ball h ⊔ sub (A z)) + 2 * h * len J (ball 1 ⊔ sub (A z ⊔ B z))) fun z => by
      have a : h * omitted h J (A z) ≤ len (ball 0) (J ⊔ ball h ⊔ sub (A z)) := by
        simpa [gens_ball, omitted, exc, sup_right_comm] using le_len_sup_twist (ball 0) (J ⊔ sub (A z)) h₀.le
      have b : omitted h J (A z ⊔ B z) ≤ omitted h J (A z) := by unfold omitted; gcongr; exact le_sup_left
      have c := val_le_len j h₀.le (show h ≤ 1 by linarith) (A z ⊔ B z)
      have d : 0 ≤ val h J (A z ⊔ B z) := exc_nonneg _ _
      replace c : val h J (A z ⊔ B z) ≤ 2 * len J (ball 1 ⊔ sub (A z ⊔ B z)) := by nlinarith only [c, d, h₁]
      rw [omitted_eq] at b
      by_cases m : z ∈ W <;> simp only [m, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true]
      · replace m : _ * Samp.rank _ z < _ := m
        rw [Samp.rank_sampledSystem] at m; nlinarith only [a, c, d, m, h₀]
      · nlinarith only [a, b, c, h₀]
  rw [u.mul (by fun_prop), Weight.map_add, Weight.map_add, Weight.const_mul, Weight.indicator_const] at k
  grw [full, deep] at k
  rw [le_div_iff₀ γ₀]
  exact le_of_mul_le_mul_left (by rw [Weight.const, show (level T T.ρ).mass = 1 by simp] at k; linarith only [k]) (mul_pos u.pos h₀)

namespace Spread

theorem one (p : Based T a R) : Spread T R 1 h 0 1 0 := by
  obtain ⟨A, -, _, -, rfl⟩ := p
  exact ⟨A, fun _ => ⊥, ‹_›, inferInstance, .univ, by simp, rfl, rfl, ⊥, bot_le, by simp, by simp [omitted, exc]⟩

theorem «at» [HasLim E] (k : Spread T R (sampledSystem₂ ⊤ E) h ε γ π) : ∃ (A : _) (_ : HasLim A) (S : Set Site), (∀ z, On S (A z) ∧ On Sᶜ (E z)) ∧
    sampledSystem₂ ⊤ A = R ∧ ∃ J ≤ ball 0, gap (level T T.ρ) (fun z => A z ⊔ E z) J (ball 1) ≤ ε * level T T.ρ (R * sampledSystem₂ ⊤ E).rank ∧
    (level T T.ρ).prob {z | γ * (R * sampledSystem₂ ⊤ E).rank z < omitted h J (A z)} ≤ π := by
  obtain ⟨A, B, _, _, S, o, rfl, e, J, j, d, f⟩ := k
  obtain ⟨g, rfl⟩ := exists_perm_of_eq e
  exact ⟨_, inferInstance, g '' S, fun z => ⟨On.image (o z).1 g, by sites [(o z).2]⟩, sample_top_perm g A, move g J, by simpa,
    by simpa only [← Hom.map_sup, gap_move_ball] using d, by simpa only [omitted_move] using f⟩

theorem mul (k : Spread T R C h ε γ π) (k' : Spread T R' C' h ε' γ' π') (p : Based T a (R * C)) (q : Based T b (R' * C')) :
    Spread T (R * R') (C * C') h (ε + ε') (γ * γ') (π + π') := by
  obtain ⟨⟨A, B, _, _, S, o, rfl, rfl, J, j, d, f⟩, A', B', _, _, S', o', rfl, rfl, J', j', d', f'⟩ := And.intro k k'
  obtain ⟨g, V, -, v, l, v', l', -⟩ := exists_apart (Sum.elim A B) (Sum.elim A' B') (fun _ : Unit => J) fun _ => J'
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, forall_const] at v v' l l'
  have x z : On V (A z ⊔ B z) := by sites [v.1 z, v.2 z]
  have x' z : On Vᶜ (perm g (A' z ⊔ B' z)) := by rw [Hom.map_sup]; sites [v'.1 z, v'.2 z]
  rw [Spread, mul_mul_mul_comm]
  simp only [sample_top_mul o, sample_top_mul o'] at p q d d' f f' ⊢
  refine ⟨fun z => A z ⊔ perm g (A' z), fun z => B z ⊔ perm g (B' z), inferInstance, inferInstance, V ∩ S ∪ Vᶜ ∩ g '' S', fun z => ?_,
    by rw [← sample_top_mul fun z => ⟨v.1 z, v'.1 z⟩, sample_top_perm], by rw [← sample_top_mul fun z => ⟨v.2 z, v'.2 z⟩, sample_top_perm],
    J ⊔ move g J', by simp [j, j'], ?_, (Weight.prob_mono _ fun z m => ?_).trans ((Weight.prob_union_le ..).trans (add_le_add f f'))⟩
  · constructor <;> sites [v.1 z, v.2 z, v'.1 z, v'.2 z, (o z).1, (o z).2, (o' z).1, (o' z).2]
  · have i := move_le_ball (g := g).2 j'
    have e := p.target.gap_sup (S := Vᶜ) (by simpa only [compl_compl]) x' l' (lies_ball _ 1)
    simp only [sup_comm (perm g (_ ⊔ _))] at e
    simp only [sup_sup_sup_comm (A _), ← Hom.map_sup]
    have := p.target.pos; have := q.target.pos
    grw [gap_sup_le J (move g J') (ball 1), e, (q.target.copy g).gap_sup x' x l (lies_ball _ 1), gap_move_ball, d, d', p.rebased.rank_mul]
    linarith
  · by_contra n
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at n
    refine not_le.2 m (le_trans ?_ ((mul_le_mul n.1 n.2 (exc_nonneg _ _) ((exc_nonneg _ _).trans n.1)).trans_eq (by rw [Samp.rank_mul]; ring)))
    have := v.1 z; have := v'.1 z
    rw [← omitted_move g J', ← excess_inf_sup_of_on_compl₂ (S := V) (Class.top _) (by sites) (Class.top _) (by sites), inf_idem]
    exact excess_mono₃ le_rfl ((lead_sup_le ..).trans_eq (by rw [Hom.map_sup, sup_sup_sup_comm]))

theorem pow (k : Spread T R C h ε γ π) (p : Based T a (R * C)) {m : ℕ} (l : 0 < m) : Spread T (R ^ m) (C ^ m) h (m * ε) (γ ^ m) (m * π) := by
  induction m, l using Nat.le_induction with
  | base => simpa
  | succ m l ih => simpa only [pow_succ, Nat.cast_succ, add_one_mul] using ih.mul k (mul_pow R C m ▸ p.pow l) p

end Spread

theorem exists_aux [i : HasLim E] [HasLim A] {S} (r : T.Rebased A x a) (o : ∀ z, On S (A z) ∧ On Sᶜ (E z)) (l : T.Lifts E A x (ball 0) U t s c η) :
    ∃ R ϱ Λ S, T.Aux R ϱ a Λ S ∧ (∀ z, On Sᶜ (E z)) ∧ T.Lifts E R ϱ Λ U t s c η := by
  obtain ⟨⟨C, Φ, k, j, e, w⟩, ⟨V, v, p⟩, Y, y, l⟩ := And.intro r.exists_iso (And.intro i.out l)
  obtain ⟨g, f, d⟩ := exists_move_off (A := A) (v.mono (Set.inter_subset_left (t := Sᶜ))) (fun z => by sites [(o z).1]) fun _ : Unit => sub Φ
  obtain ⟨-, W, c, u', u, -⟩ := exists_apart A A (fun _ : Unit => sub (perm g Φ)) ⊥
  replace j : GraphIso (perm g Φ) ⊥ ⊤ ⊥ ⊤ := by simpa using j.hom (perm g).toHom
  replace e z : (perm g Φ).relImage (A z) = perm g (C z) := by simp [← e, f]
  replace w : (sub (perm g Φ)).relImage (ball 0) ≋ ball 0 := by simpa using lattice_move w g
  simp only [move_sub, lies_sub, forall_const] at d u
  generalize perm g Φ = Φ at *
  let β : Basis ((sub Φ).relImage (ball 0)) (⊤ : K.Sub Unit) := ⟨Φ, j.1, j.2, rfl⟩
  have off z : On (W ∩ (V ∩ Sᶜ)ᶜ)ᶜ (E z) := by sites [p z, (o z).2]
  have fix z : Φ.relImage (E z ⊔ A z) = E z ⊔ perm g (C z) := by
    rw [j.relImage_sup le_top, e]; congr
    simpa [j.relImage_source] using relImage_inf_pow j (On.indep_compl (On.inter u d) (off z)) ⊤
  have up P (B : G × Pt → _) {L M} (w : L ≲ M) : tubeLen P B L M = tubeLen P (fun z => Φ.relImage (B z)) (β.up L) (β.up M) :=
    funext fun _ => Weight.congr _ fun _ => by rw [← β.len_up (by simp), β.up_sup (by simp), β.up_sub]
  refine ⟨_, x, _, _, ⟨k.copy g, c.mono Set.inter_subset_left, fun z => by rw [← e]; sites [(o z).1, u' z], by sites, w⟩, off,
    β.up Y, β.up_mono y, ?_⟩
  rw [up _ A (by within), up _ (fun z => E z ⊔ A z) (by within), β.up_sup (by simp)] at l
  simpa only [e, fix, β.up_twist, β.up_ball, twist_zero] using l

end RankTwoForms.Leaf.Near
