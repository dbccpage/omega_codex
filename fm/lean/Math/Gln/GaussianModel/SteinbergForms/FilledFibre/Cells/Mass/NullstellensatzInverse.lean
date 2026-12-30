import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.TateAlgebra

noncomputable section
namespace SteinbergForms.Filling.Cells.Mass
open SteinbergRankThree.Half Set MvPolynomial SteinbergForms.Local
open Filter hiding map
open SteinbergForms.Leaf (toC norm_toC)
open SteinbergRankThree.Datum (ℓ)
open scoped Topology

variable [SteinbergRankThree.Datum] {S T α β μ κ : Type} [Fintype κ] {Y : Set S} {Z : Set T} {u : α → S → Cl} {v : β → T → Cl} {ε c : ℝ}

theorem saturated_prod (h : Saturated Y u) (k : Saturated Z v) : Saturated (Y ×ˢ Z) fun (j : β ⊕ α) p => Sum.elim (v · p.2) (u · p.1) j where
  le := Sum.rec (fun j _ m => k.le j _ m.2) fun j _ m => h.le j _ m.1
  near s ε p := by
    classical
    obtain ⟨⟨Q, a, h⟩, R, b, k⟩ := And.intro (h.near s.toRight ε p) (k.near s.toLeft ε p)
    refine ⟨Q.image (rename .inr) ∪ R.image (rename .inl), ?_⟩
    simp only [Finset.forall_mem_union, Finset.forall_mem_image, eval_rename]
    refine ⟨⟨fun q o _ m => a q o _ m.1, fun q o _ m => b q o _ m.2⟩, fun w l z => ?_⟩
    obtain ⟨⟨y, a, h⟩, x, b, k⟩ := And.intro (h (w ∘ .inr) (fun _ => l _) z.1) (k (w ∘ .inl) (fun _ => l _) z.2)
    exact ⟨(y, x), ⟨a, b⟩, Sum.rec (fun j m => k j (by simpa)) fun j m => h j (by simpa)⟩

theorem saturated_polydisc : Saturated (cube μ) fun j x => x j := ⟨fun j _ m => m j, fun _ ε p => ⟨∅, by simp, fun w l _ => ⟨w, l, by simp [p.le]⟩⟩⟩

theorem near_evals (h : Saturated Y u) (t : Finset (MvPolynomial α Cl)) (p : 0 < ε) : ∃ Q : Finset (MvPolynomial α Cl), (∀ q ∈ Q, ∀ y ∈ Y, eval (u · y) q = 0) ∧
    ∀ w : α → Cl, (∀ a, ‖w a‖ ≤ 1) → (∀ q ∈ Q, eval w q = 0) → ∃ y ∈ Y, ∀ f ∈ t, ‖eval (u · y) f - eval w f‖ ≤ ε := by
  classical
  choose s L q k using exists_lipschitz (α := α)
  obtain ⟨δ, l, o⟩ := ((t.eventually_all.2 fun f _ => Ioo_mem_nhdsGT (div_pos p (q f))).and eventually_mem_nhdsWithin).exists
  refine (h.near (t.biUnion s) δ o).imp fun Q => .imp_right fun H w b z => (H w b z).imp fun y ⟨m, e⟩ => ⟨m, fun f i => ?_⟩
  exact ((k f w b).2 _ (h.le · y m) δ (le_of_lt o) fun a j => e a (Finset.mem_biUnion.2 ⟨f, i, j⟩)).trans ((le_div_iff₀' (q f)).1 (l f i).2.le)

theorem saturated_cut (h : Saturated Y u) {E : κ → S → Cl} (m : ∀ j, E j ∈ ring u) : Saturated {y ∈ Y | ∀ j, ‖E j y‖ ≤ 1} (Sum.elim E u) where
  le := Sum.rec (fun j _ m => m.2 j) fun j _ m => h.le j _ m.1
  near s ε p := by
    classical
    choose F e using fun j => exists_of_mem_ring (m j)
    obtain ⟨Q, a, h⟩ := near_evals h (s.image (Sum.elim F X) ∪ Finset.univ.image F) (lt_min p one_pos)
    refine ⟨Q.image (rename .inr) ∪ Finset.univ.image fun j => rename .inr (F j) - X (.inl j), ?_⟩
    simp only [Finset.forall_mem_union, Finset.forall_mem_image, eval_rename, map_sub, eval_X, sub_eq_zero, Finset.mem_univ, true_implies, le_min_iff] at h ⊢
    refine ⟨⟨fun q o _ m => a q o _ m.1, fun j y _ => e j y⟩, fun w l z => ?_⟩
    obtain ⟨y, m, a, b⟩ := h (w ∘ .inr) (fun _ => l _) z.1
    simp only [e, z.2] at b
    exact ⟨y, ⟨m, fun j => le_of_near (@b j).2 (l _)⟩, fun j m => by cases j <;> simpa [e, z.2] using (a m).1⟩

theorem exists_inv_cut (h : Saturated Y u) {E : κ → S → Cl} (m : ∀ j, E j ∈ ring u) {d} (i : d ∈ ring u) (p : 0 < c) (q : 0 < ε)
    (l : ∀ y ∈ Y, (∀ j, ‖E j y‖ ≤ 1) → c ≤ ‖d y‖) : ∃ g ∈ ring u, ∀ y ∈ Y, (∀ j, ‖E j y‖ ≤ 1) → ‖1 - d y * g y‖ ≤ ε := by
  obtain ⟨F, e⟩ := exists_of_mem_ring (ring_comp (φ := id) i fun j => mem_ring (Sum.elim E u) (.inr j))
  obtain ⟨g, k⟩ := (saturated_cut h m).exists_inv (f := F) p (fun y o => e y ▸ l y o.1 o.2) q
  simp only [e] at k
  exact ⟨_, eval_mem_alg (v := Sum.elim E u) (Sum.rec m (mem_ring u)) g, fun y a b => k y ⟨a, b⟩⟩

theorem inv_p_le_half : (ℓ : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos (mod_cast Leaf.ell_prime.two_le)

theorem exists_denominator (𝕜 : Coef) (f : MvPolynomial μ 𝕜.field) : ∀ᶠ M in atTop, ∃ g : MvPolynomial μ 𝕜.int, ∀ x : μ → Cl, aeval x g = ℓ ^ M * aeval x f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have l : ∀ᶠ m : ℕ in atTop, ‖(ℓ : Cl) ^ m * c‖ ≤ 1 :=
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((norm_p Cl).trans_lt inv_p_lt)).mul_const c.1).norm.eventually_le_const (by simp)
    exact l.mono fun M l => ⟨C ⟨_, mul_mem (s := 𝕜) (pow_mem (natCast_mem _ _) _) c.2, l⟩, fun x => by rw [aeval_C, aeval_C]; rfl⟩
  | add _ _ a b => filter_upwards [a, b] with z ⟨f, a⟩ ⟨g, b⟩ using ⟨f + g, by simp only [map_add, a, b, mul_add, implies_true]⟩
  | mul_X _ j h => filter_upwards [h] with z ⟨f, h⟩ using ⟨f * X j, fun x => by simp only [map_mul, h, aeval_X, mul_assoc]⟩

theorem exists_inv_coef [Finite μ] {𝕜 : Coef} (E : κ → MvPolynomial μ 𝕜.field) (d : MvPolynomial μ 𝕜.field) (h : ∀ x ∈ zone fun j x => aeval x (E j), aeval x d ≠ 0) :
    ∃ g : MvPolynomial μ 𝕜.field, ∀ x ∈ zone fun j x => aeval x (E j), ‖1 - aeval x d * aeval x g‖ ≤ 1 / 2 := by
  let I : Ideal (MvPolynomial (μ ⊕ κ) 𝕜.int) :=
    { carrier := {f | ∃ g : MvPolynomial μ 𝕜.field, ∀ x : μ → Cl, aeval (Sum.elim x fun j => aeval x (E j)) f = aeval x d * aeval x g}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨f, a⟩ ⟨g, b⟩ => ⟨f + g, fun x => by simp only [map_add, a, b, mul_add]⟩
      smul_mem' r f m := by
        induction r using MvPolynomial.induction_on with
        | C c => exact m.elim fun g a => ⟨C ⟨c, c.2.1⟩ * g, fun x => by simp only [smul_eq_mul, map_mul, a, aeval_C]; exact mul_left_comm ..⟩
        | add _ _ a b => exact a.elim fun f a => b.elim fun g b => ⟨f + g, fun x => by simp only [add_smul, map_add, a, b, mul_add]⟩
        | mul_X r j a => exact a.elim fun g a => ⟨g * Sum.elim X E j, fun x => by
            rw [smul_eq_mul, mul_right_comm, map_mul, ← smul_eq_mul r, a]; cases j <;> simp [mul_assoc]⟩ }
  have z (M : ℕ) : (ℓ : Cl) ^ M ≠ 0 := NeZero.ne _
  obtain ⟨v, m, k, g, e⟩ := nullstellensatz 𝕜 I _ (Ideal.mem_span_singleton_self _) (h := 1) fun φ l _ o => by
    have ev (g : MvPolynomial μ 𝕜.int) : φ (rename .inl g) = aeval (fun j => φ (X (.inl j))) g := by nth_rw 1 [aeval_unique φ]; exact aeval_rename ..
    refine (h (fun j => φ (X (.inl j))) ⟨fun _ => l _, fun j => ?_⟩ ?_).elim
    · obtain ⟨M, g, e⟩ := (exists_denominator 𝕜 (E j)).exists
      have := o (rename .inl g - (ℓ ^ M : ℕ) • X (.inr j)) ⟨0, fun x => by simp [aeval_rename, e]⟩
      rw [map_sub, sub_eq_zero, ev, e, map_nsmul, nsmul_eq_mul, Nat.cast_pow] at this
      exact (congrArg _ (mul_left_cancel₀ (z M) this)).trans_le (l _)
    · obtain ⟨M, g, e⟩ := (exists_denominator 𝕜 d).exists
      have := o (rename .inl g) ⟨(ℓ ^ M : ℕ), fun x => by simp [aeval_rename, e, mul_comm]⟩
      rwa [ev, e, mul_eq_zero_iff_left (z M)] at this
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.1 m
  refine ⟨g * C ((ℓ : 𝕜.field) ^ k)⁻¹, fun x m => ?_⟩
  rw [map_mul, ← mul_assoc, ← e, aeval_C]
  simp only [map_mul, map_sub, map_one, map_pow, map_natCast, map_inv₀, mul_one, mul_inv_cancel_right₀ (z k), sub_sub_cancel]
  grw [norm_mul, Residue.aeval_le (w := Sum.elim x _) (Sum.rec m.1 m.2), mul_one, norm_ell, inv_p_le_half]

end SteinbergForms.Filling.Cells.Mass
