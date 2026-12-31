import Gln.GaussianModel.SteinbergForms.ConstantLabels.GaussianModel.Charts
import Gln.GaussianModel.Foundations.Motives.Readings.Basic
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section

namespace SteinbergForms.Labels

open GaussianFoundations.Motives RamanujanBound RamanujanBound.Entropy RamanujanBound.Gauss Real Filter Topology Function MeasureTheory
open scoped BigOperators

variable {I A X α β κ : Type} [Fintype A] [Nontrivial A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype X] {T : Finset I} {ρ ρ' : (I → A) → X}
  {k : (I → A) → α} {k' : (I → A) → β} {k'' : (I → A) → κ}

structure Register (T : Finset I) (ρ : (I → A) → X) : Prop where
  eq_iff (x y) : ρ x = ρ y ↔ Set.EqOn x y T
  surjective : Surjective ρ

def infoDist (k : (I → A) → α) (k' : (I → A) → β) : ℝ := bits A * condEntropy k k' + bits A * condEntropy k' k

namespace Register

variable (h : Register T ρ)

include h

theorem law (z) : unif.real {x | ρ x = z} = (Fintype.card X : ℝ)⁻¹ := by
  obtain ⟨x, rfl⟩ := h.surjective z
  have r := Reads.of_digits h.eq_iff
  rw [r.fibre, show Fintype.card X = Fintype.card A ^ T.card by simpa [h.surjective.range_eq] using r.card_range]; simp

theorem integral_eq (F : X → ℝ) : ∫ x, F (ρ x) ∂unif = 𝔼 z, F z := by
  simp [(Reads.of_digits h.eq_iff).finitary.integral_eq (fun _ => Finset.mem_univ _), h.law, Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]

theorem unif_eq (p : X → Prop) : unif.real {x | p (ρ x)} = pr p := by
  rw [← integral_indicator_one ((Reads.of_digits h.eq_iff).finitary.map p).measurableSet, pr, ← h.integral_eq]; rfl

theorem condEntropy_eq (f : X → α) (f' : X → β) : bits A * condEntropy (fun x => f (ρ x)) (fun x => f' (ρ x)) = given f f' := by
  rw [given_eq_expect, ← h.integral_eq, condEntropy, ← integral_const_mul]
  have : log (Fintype.card A) ≠ 0 := (log_pos (Nat.one_lt_cast.2 Fintype.one_lt_card)).ne'
  congr with x; simp only [← h.unif_eq, bits, logb]; field_simp

theorem infoDist_eq (f : X → α) (f' : X → β) : infoDist (fun x => f (ρ x)) (fun x => f' (ρ x)) = gap f f' := by
  rw [infoDist, h.condEntropy_eq, h.condEntropy_eq, gap]

theorem exists_gate (h' : Register T ρ') : ∃ γ : Gate I A, GateOn T γ.1 ∧ ∀ x, ρ (γ.1 x) = ρ' x :=
  GaussianFoundations.Motives.exists_gate_of_law_eq (fun _ _ e => (h.eq_iff ..).2 e) (fun _ _ e => (h'.eq_iff ..).2 e) fun _ => by rw [h.law, h'.law]

end Register

theorem register_comp (j : X ↪ I) : Register (Finset.univ.map j) fun (x : I → A) t => x (j t) :=
  ⟨fun _ _ => by simp [funext_iff, Set.EqOn], j.injective.surjective_comp_right⟩

theorem exists_register (h : Finitary k) (h' : Finitary k') (h'' : Finitary k'') : ∃ (X : Type) (_ : Fintype X) (T : Finset I) (ρ : _ → X) (f : X → α) (f' : X → β)
    (f'' : X → κ), Register T ρ ∧ (k = fun x => f (ρ x)) ∧ (k' = fun x => f' (ρ x)) ∧ k'' = fun x => f'' (ρ x) := by
  classical
  obtain ⟨T, d⟩ := h.pair (h'.pair h'')
  have : Nonempty (α × β × κ) := Nonempty.map (fun x => (k x, k' x, k'' x)) inferInstance
  obtain ⟨f, e⟩ := dependsOn_iff_exists_comp.1 d
  exact ⟨T → A, inferInstance, _, _, (f · |>.1), (f · |>.2.1), (f · |>.2.2), register_comp (.subtype (· ∈ T)),
    congr(fun x => ($e x).1), congr(fun x => ($e x).2.1), congr(fun x => ($e x).2.2)⟩

theorem infoDist_le (h : Finitary k) (h' : Finitary k') (h'' : Finitary k'') : infoDist k k' ≤ infoDist k k'' + infoDist k' k'' := by
  obtain ⟨X, _, T, ρ, f, f', f'', r, rfl, rfl, rfl⟩ := exists_register h h' h''
  rw [r.infoDist_eq, r.infoDist_eq, r.infoDist_eq, gap_comm f']; exact gap_triangle ..

theorem condEntropy_nonneg (h : Finitary k) (h' : Finitary k') : 0 ≤ condEntropy k k' := by
  obtain ⟨X, _, T, ρ, f, f', _, r, rfl, rfl, -⟩ := exists_register h h' h'
  exact nonneg_of_mul_nonneg_right ((given_nonneg ..).trans (r.condEntropy_eq f f').ge) (bits_pos A)

abbrev Coding (A : Type) := ℕ → Gate (ℕ × ℕ) A × Finset (ℕ × ℕ)

def reading (r : Gate I A × Finset I) (x : I → A) : r.2 → A := r.2.restrict (r.1.1 x)

def Codes (r : Coding A) (k : (ℕ → A) → α) : Prop :=
  ∀ ε > 0, ∀ᶠ c : ℕ in atTop, infoDist (reading (r c)) (fun x (n : Fin c) => k fun i => x (n, i)) ≤ ε * c

theorem Codes.near {r r' : Coding A} {k : (ℕ → A) → α} (h : Codes r k) (h' : Codes r' k) (f : Finitary k) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ c : ℕ in atTop, infoDist (reading (r c)) (reading (r' c)) ≤ ε * c := by
  obtain ⟨T, d⟩ := f
  filter_upwards [h _ (half_pos pos), h' _ (half_pos pos)] with c a b
  have f (r : Gate (ℕ × ℕ) A × _) : Finitary (reading r) := (Finitary.digits r.2).gate r.1
  linarith [infoDist_le (f (r c)) (f (r' c)) (k'' := fun (x : ℕ × ℕ → A) (n : Fin c) => k fun i => x (n, i))
    ⟨Finset.range c ×ˢ T, fun x y e => funext fun n => d fun i m => e (n, i) (by simpa)⟩]

theorem exists_codes [AddCommGroup A] {σ E : Type} [Fintype σ] [DecidableEq σ] [Fintype E] (j : σ ↪ ℕ) {e : E → Inc (σ → A)} (h : IsFrame e ⊤) :
    ∃ (γ : ℕ → Gate (ℕ × ℕ) A) (t : ∀ c, (Σ k, Fin (digits A c (e k))) ↪ ℕ × ℕ), (∀ c, GateOn (Prod.snd ⁻¹' .range j) (γ c).1) ∧
      (∀ c p, (t c p).2 ∈ Set.range j) ∧ ∀ (s : Finset E) {α : Type} (k : _ → α), Builds (e '' s) (.of k) →
        Codes (fun c => (γ c, (s.sigma fun _ => .univ).map (t c))) fun x => k fun i => x (j i) := by
  have t (c) : (Σ k, Fin (digits A c (e k))) ↪ Fin c × σ := Nonempty.some <| Embedding.nonempty_of_card_le <| by
    have := Finset.sum_le_sum (s := .univ) fun k _ => digits_le A c (e k)
    simp only [← Finset.mul_sum, h.sum, Var.H_top, Fintype.card_fun, Nat.cast_pow, logb_pow] at this
    exact Nat.cast_le.1 (le_of_mul_le_mul_left (by simp [bits] at this ⊢; linarith) (bits_pos A))
  let J (c) : Fin c × σ ↪ ℕ × ℕ := Fin.valEmbedding.prodMap j
  have r (c) := register_comp (A := A) (J c)
  have r' (c) {X} (f : (Fin c → σ → A) ≃ X) : Register (Finset.univ.map (J c)) fun x => f fun n i => x (n, j i) :=
    ⟨fun x y => ((Equiv.curry ..).trans f).injective.eq_iff.trans ((r c).eq_iff x y), ((Equiv.curry ..).trans f).surjective.comp (r c).surjective⟩
  let Γ := {γ : Gate (ℕ × ℕ) A // GateOn (Prod.snd ⁻¹' .range j) γ.1}
  have : Nonempty Γ := ⟨1, .one⟩
  obtain ⟨γ, near⟩ := GaussianFoundations.exists_diagonal_nat (l := atTop) (A := fun _ : ℕ => Γ) (p := fun m c γ => ∀ (s : Finset E) (α : Type) (k : _ → α), Builds (e '' s) (.of k) →
      infoDist (reading (γ.1, (s.sigma fun _ => .univ).map ((t c).trans (J c)))) (fun x (n : Fin c) => k fun i => x (n, j i)) ≤ 1 / (m + 1) * c) fun m => by
    filter_upwards [eventually_chart A h (Nat.one_div_pos_of_nat (n := m))] with c chart
    obtain ⟨f, near⟩ := chart _ (t c) (Fintype.card_congr (Equiv.curry ..).symm)
    obtain ⟨γ, lies, eq⟩ := (r c).exists_gate (r' c f)
    refine ⟨⟨γ, lies.mono (by simp [Set.subset_def, J])⟩, fun m' l s α k b => le_trans ?_ ((near s _ b).trans (by gcongr))⟩
    rw [← (r' c (.refl _)).infoDist_eq]
    simp only [infoDist, condEntropy, Equiv.refl_apply, ← eq, reading, funext_iff, Var.val_of, Finset.restrict, Subtype.forall, Finset.forall_mem_map,
      Finset.mem_sigma, Finset.mem_univ, and_true, Finset.mem_coe, Embedding.trans_apply, le_refl]
  refine ⟨(γ ·), fun c => (t c).trans (J c), fun c => (γ c).2, fun c p => ⟨_, rfl⟩, fun s α k b ε pos => ?_⟩
  obtain ⟨m, l⟩ := exists_nat_one_div_lt pos
  exact (near m).mono fun c h => (h s α k b).trans (by gcongr)

end SteinbergForms.Labels
