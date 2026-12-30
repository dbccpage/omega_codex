import Gln.GaussianModel.Foundations.Motives.Readings.Values.DigitLists

noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Set Function Equiv
variable {ℓ : ℕ}

theorem exists_powers (two : 1 < ℓ) {δ : ℝ} (pos : 0 < δ) (n : ℕ) : ∃ N ≥ n, ∃ c, ℓ ^ c ≤ 2 ^ N ∧ 1 - (ℓ : ℝ) ^ c / 2 ^ N ≤ δ := by
  have near (θ : ℝ) : ∃ k > (0 : ℕ), ∃ N : ℤ, k * θ ≤ N ∧ N ≤ k * θ + δ := by
    obtain ⟨m, l⟩ := exists_nat_one_div_lt (lt_min pos one_pos)
    obtain ⟨k, p, -, h⟩ := Real.exists_nat_abs_mul_sub_round_le θ m.succ_pos
    replace h := h.trans (l.le.trans' (by gcongr; simp))
    generalize round (k * θ) = N at h; rw [le_min_iff, abs_le, abs_le] at h
    obtain l | l := le_or_gt (k * θ) N
    · exact ⟨k, p, N, l, by linarith⟩
    rw [← sub_pos] at l
    have a := (le_div_iff₀ l).1 (Nat.floor_le (one_div_pos.2 l).le)
    have b := (div_lt_iff₀ l).1 (Nat.lt_floor_add_one (1 / (k * θ - N)))
    exact ⟨⌊1 / (k * θ - N)⌋₊ * k, mul_pos (Nat.floor_pos.2 ((one_le_div l).2 h.2.2)) p, ⌊1 / (k * θ - N)⌋₊ * N + 1, by push_cast; constructor <;> linarith⟩
  obtain ⟨k, p, N, a, b⟩ := near (n * Real.logb 2 ℓ)
  have one : 1 ≤ Real.logb 2 ℓ := (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2 (mod_cast two)
  have big : (n : ℝ) ≤ N := by grw [← a, ← one, ← Nat.one_le_cast.2 p]; simp
  lift N to ℕ using mod_cast big.trans' n.cast_nonneg
  have e : (ℓ : ℝ) ^ (k * n) / 2 ^ N = 2 ^ (k * (n * Real.logb 2 ℓ) - N) := by
    rw [Real.rpow_sub two_pos, ← mul_assoc, ← Nat.cast_mul, ← Real.logb_pow, Real.rpow_logb two_pos (by simp) (by positivity), Real.rpow_natCast]
  push_cast at a b
  refine ⟨N, mod_cast big, k * n, mod_cast (div_le_one (α := ℝ) (by positivity)).1 (e.trans_le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))), ?_⟩
  grw [e, Real.rpow_def_of_pos two_pos, ← Real.add_one_le_exp]; nlinarith [Real.log_two_lt_d9]

def block {I : Type} (site : ℕ × ℕ ↪ I) (N : ℕ) (T : Finset ℕ) : Finset I := (T ×ˢ .range N).map site

theorem exists_stage {I : Type} [NeZero ℓ] (site : ℕ × ℕ ↪ I) (U : Finset ℕ) {N c : ℕ} (le : ℓ ^ c ≤ 2 ^ N) :
    ∃ (G : Gate ℕ (Fin ℓ) → Gate I Bool) (E : (I → Bool) → Prop), (∀ γ δ, GateOn U γ.1 → GateOn U δ.1 → G (γ * δ) = G γ * G δ) ∧
      Finitary E ∧ unif.real {x | E x} ≤ U.card * (1 - ℓ ^ c / 2 ^ N) ∧ ∀ γ, GateOn U γ.1 → ∀ S ⊆ U, ∀ T ⊆ U,
      (∀ x y, EqOn x y S ↔ EqOn (γ.1 x) (γ.1 y) T) → ∀ x y, ¬E x → ¬E y → (EqOn x y (block site N S) ↔ EqOn ((G γ).1 x) ((G γ).1 y) (block site N T)) := by
  classical
  obtain ⟨code⟩ := Embedding.nonempty_of_card_le (α := Fin c → Fin ℓ) (β := Fin N → Bool) (by simpa)
  let π (x : I → Bool) (i : U) (j : Fin N) := x (site (i, j))
  have eqOn {T} (l : T ⊆ U) x y : EqOn x y (block site N T) ↔ ∀ i : U, i.1 ∈ T → π x i = π y i := by
    simp only [EqOn, Finset.mem_coe, block, Finset.forall_mem_map]; simp [π, funext_iff, Fin.forall_iff]; grind
  obtain ⟨e, he⟩ : ∃ e : (block site N U → Bool) ≃ (U → Fin N → Bool), ∀ x, e (Finset.restrict _ x) = π x := by
    refine ⟨.ofBijective (fun z i j => z ⟨site (i, j), by simp [block]⟩) (Injective.bijective_of_nat_card_le (fun a b h => funext fun ⟨s, m⟩ => ?_)
      (by rw [Nat.card_fun, Nat.card_fun, Nat.card_fun, Nat.card_eq_finsetCard (block ..)]; simp [block, pow_mul'])), fun _ => rfl⟩
    obtain ⟨p, k, rfl⟩ := Finset.mem_map.1 m; simp at k; exact congrFun₂ h ⟨_, k.1⟩ ⟨_, k.2⟩
  let codes : (Fin c → U → Fin ℓ) ↪ (U → Fin N → Bool) := ⟨fun z i => code (z · i), fun _ _ h => funext₂ fun j i => congrFun (code.injective (congrFun h i)) j⟩
  let Φ : Perm (U → Fin ℓ) →* Gate I Bool := (Gate.ofPerm _).comp <|
    (Perm.viaEmbeddingHom (codes.trans e.symm.toEmbedding)).comp (.mk' (fun σ => piCongrRight fun _ => σ) fun _ _ => rfl)
  have act σ {x z} (h : codes z = π x) : π ((Φ σ).1 x) = codes fun j => σ (z j) := by
    rw [← he, ← e.symm_apply_eq] at h; rw [← he, ← e.eq_symm_apply]
    exact (Gate.restrict_ofPerm ..).trans (h ▸ Perm.viaEmbedding_apply _ (codes.trans e.symm.toEmbedding) z)
  have inj : Injective (Gate.ofPerm (A := Fin ℓ) U) := fun σ τ h => Equiv.ext fun z => by simpa using congrArg (fun γ => U.restrict (γ.1 (updateFinset 0 U z))) h
  have s : Samples π := by simpa only [he] using (Samples.digits _).comp (.equiv e)
  refine ⟨extend (Gate.ofPerm U) Φ 1, fun x => ∃ i, π x i ∉ range code, fun γ δ h k => ?_, s.finitary.map (∃ i, · i ∉ range code), ?_, fun γ h S l T l' same x y a b => ?_⟩
  · obtain ⟨σ, rfl⟩ := h.exists_perm; obtain ⟨τ, rfl⟩ := k.exists_perm
    simp only [← map_mul, inj.extend_apply]
  · refine (s.pr (∃ i, · i ∉ range code)).trans_le ((prob_exists_le_sum _).trans_eq ?_)
    refine (Finset.sum_eq_card_nsmul (b := (1 - ℓ ^ c / 2 ^ N : ℝ)) fun i _ => ?_).trans (by simp)
    refine (Uniform.fst.comp (.equiv (funSplitAt i _)) (· ∉ range code)).trans ?_
    rw [prob_not₄, pr, Nat.card_range_of_injective code.injective]; simp
  obtain ⟨σ, rfl⟩ := h.exists_perm
  have valid {x} (h : ¬∃ i, π x i ∉ range code) : ∃ z : Fin c → ℕ → Fin ℓ, codes (fun j => U.restrict (z j)) = π x := by
    push Not at h; choose z h using h
    exact ⟨fun j => updateFinset 0 U (z · j), by simp only [restrict_update]; exact funext h⟩
  obtain ⟨u, a⟩ := valid a; obtain ⟨v, b⟩ := valid b
  have cols {T} (l : T ⊆ U) (u v : Fin c → ℕ → Fin ℓ) :
      (∀ i : U, i.1 ∈ T → codes (fun j => U.restrict (u j)) i = codes (fun j => U.restrict (v j)) i) ↔ ∀ j, EqOn (u j) (v j) T :=
    ⟨fun h j i m => congrFun (code.injective (h ⟨i, l m⟩ m)) j, fun h i m => congrArg code (funext (h · m))⟩
  rw [eqOn l, eqOn l', inj.extend_apply, act σ a, act σ b, ← a, ← b]; simp only [← Gate.restrict_ofPerm]
  rw [cols l, cols l']; simp only [same]

end GaussianFoundations.Motives.Readings.Values
