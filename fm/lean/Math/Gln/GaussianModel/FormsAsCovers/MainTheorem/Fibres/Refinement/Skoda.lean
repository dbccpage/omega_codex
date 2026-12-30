import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Defs

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open Grand.Limit RamanujanBound Finset

@[simps] def plane {M : Type} [AddCommGroup M] [Module ℝ M] (z z' : M) : ℝ × ℝ →ₗ[ℝ] M :=
  ⟨⟨fun g => g.1 • z + g.2 • z', fun _ _ => by dsimp; module⟩, fun _ _ => by dsimp; module⟩

variable {P A : Type} [Divisors P] [Ring A] {d : ℕ} {F : Tests.Filtration (convex P) d A} {D D' Q U V u : P → ℝ} {s : A}

theorem sec_mono (m : s ∈ F.sec D) (l : D ≤ D') : s ∈ F.sec D' := by simpa using F.mul m (F.one (sub_nonneg.2 l))

theorem sec_congr (m : s ∈ F.sec D) (e : D = D' := by module) : s ∈ F.sec D' := e ▸ m

theorem _root_.Grand.Limit.IsConvex.nsmul' (c : IsConvex U) (n : ℕ) : IsConvex (n • U) := nsmul_mem (mem_convex.2 c) n

theorem _root_.Grand.Limit.IsConvex.plus (a : IsConvex U) (b : IsConvex V) : IsConvex (U + V) := Divisors.add_mem a b

theorem convex_pos (m : u ∈ units P) : IsConvex u⁺ := Divisors.sup_mem (Divisors.unit_mem m) (Divisors.unit_mem (zero_mem _))

variable (zero : F.X = 0)
include zero

theorem skoda_one (q : IsConvex Q) (x : IsConvex U) (y : IsConvex V) (m : s ∈ F.sec (Q + (d + 1) • (U ⊔ V))) :
    ∃ a ∈ F.sec (Q + U + d • (U ⊔ V)), ∃ b ∈ F.sec (Q + V + d • (U ⊔ V)), a + b = s := by
  obtain ⟨W, c, rfl⟩ : ∃ W, IsConvex W ∧ (d + 1) • W = Q :=
    ⟨_, Divisors.smul_mem (inv_nonneg.2 (d + 1).cast_nonneg) q, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)]⟩
  have := F.skoda (s := s) (c.plus x) (c.plus y)
  rw [← add_sup] at this
  obtain ⟨a, i, b, j, _, -, rfl⟩ := this (sec_congr m)
  exact ⟨a, sec_congr i, b, sec_congr j, by simp [zero]⟩

theorem skoda (q : IsConvex Q) (x : IsConvex U) (y : IsConvex V) (n k : ℕ) (m : s ∈ F.sec (Q + (n + k + d) • (U ⊔ V))) :
    ∃ a ∈ F.sec (Q + n • U + (k + d) • (U ⊔ V)), ∃ b ∈ F.sec (Q + k • V + (n + d) • (U ⊔ V)), a + b = s := by
  induction n generalizing k Q s with
  | zero => exact ⟨s, sec_congr m, 0, zero_mem _, add_zero s⟩
  | succ n first =>
  induction k generalizing Q s with
  | zero => exact ⟨0, zero_mem _, s, sec_congr m, zero_add s⟩
  | succ k second =>
    obtain ⟨a, i, b, j, rfl⟩ := skoda_one zero (q.plus (IsConvex.nsmul' (Divisors.sup_mem x y) (n + k + 1))) x y (sec_congr m)
    obtain ⟨a₁, i₁, b₁, j₁, rfl⟩ := first (q.plus x) (k + 1) (sec_congr i)
    obtain ⟨a₂, i₂, b₂, j₂, rfl⟩ := second (q.plus y) (sec_congr j)
    exact ⟨_, add_mem (sec_congr i₁) (sec_congr (sec_mono i₂ (le_add_of_nonneg_right (sub_nonneg.2 (le_sup_right (a := U) (b := V)))))), _,
      add_mem (sec_congr (sec_mono j₁ (le_add_of_nonneg_right (sub_nonneg.2 (le_sup_left (a := U) (b := V)))))) (sec_congr j₂), by abel⟩

theorem exists_exact (c : IsConvex U) : ∃ x : Fin (d + 1) → Subring.center A, (∀ i, (x i).1 ∈ F.sec U) ∧ ∀ Q, IsConvex Q → ∀ c : _ → A,
    (∀ T, c T ∈ F.sec (Q + #T • U)) → Koszul.d x c = 0 → ∃ b : _ → A, (∀ T, b T ∈ F.sec (Q + #T • U)) ∧ Koszul.d x b = c :=
  (F.params c).imp fun x h => ⟨h.2.1, fun Q q c m z => let ⟨b, _, m, _, e⟩ := h.2.2 Q q c 0 m (fun _ => zero_mem _) (by simpa); ⟨b, m, by simpa [zero] using e⟩⟩

theorem sec_inf (q : IsConvex Q) (x : IsConvex U) (y : IsConvex V) (e : U ⊓ V = 0) (a : s ∈ F.sec (Q + U)) (b : s ∈ F.sec (Q + V)) : s ∈ F.sec Q := by
  have sum : U ⊔ V = U + V := by simpa [e] using inf_add_sup U V
  have pos : 0 ≤ (d + 1) • (U ⊔ V) := nsmul_nonneg (e.ge.trans inf_le_sup) _
  obtain ⟨t, m, exact⟩ := exists_exact zero (IsConvex.nsmul' (Divisors.sup_mem x y) (d + 1))
  have k (i) : t i • s ∈ F.sec (Q + (d + 1) • (U ⊔ V)) := by
    obtain ⟨_, i, _, j, _, -, e⟩ := F.skoda x y (m i)
    rw [Subring.smul_def, ← e, zero, zero_smul, add_zero, smul_eq_mul, add_mul]
    rw [sum] at i j ⊢
    exact add_mem (sec_congr (F.mul i b)) (sec_congr (F.mul j a))
  obtain ⟨c, m, e'⟩ := exact Q q (Koszul.d t (Pi.single ∅ s)) (fun T => by
    refine sum_mem fun i h => zsmul_mem ?_ _
    rw [Pi.single_apply]; split
    exacts [sec_mono (k i) (add_le_add le_rfl (le_self_nsmul pos (card_ne_zero_of_mem h))), by simp]) (Koszul.d_d ..)
  obtain ⟨_, -, e⟩ := exact _ (q.plus x) (c - Pi.single ∅ s) (fun T => sub_mem (sec_mono (m T) (by simpa using (le_inf_iff.1 e.ge).1)) (by
    rw [Pi.single_apply]; split <;> simp [*])) (by rw [map_sub, e', sub_self])
  have : c ∅ = s := by simpa [Koszul.d_apply, sub_eq_zero] using congrFun e.symm ∅
  simpa [this] using m ∅

theorem spread (m : u ∈ units P) (q : IsConvex Q) {n : ℕ} (h : s ∈ F.sec (Q + n • u⁺)) {N : AddSubgroup A} (l : ∀ k ≤ n, F.sec (Q + k • u + (d + 1) • u⁺) ≤ N) : s ∈ N := by
  replace h : s ∈ F.sec (Q + (n + d) • u⁺) := sec_mono h (by gcongr; omega)
  induction n generalizing Q s with
  | zero => exact l 0 le_rfl (sec_mono h (by rw [zero_smul, add_zero]; gcongr 2; omega))
  | succ n ih =>
    obtain ⟨a, i, b, j, rfl⟩ := skoda zero q (Divisors.unit_mem m) (Divisors.unit_mem (zero_mem _)) 1 n (by rwa [add_comm 1])
    rw [← posPart_def] at i j
    exact add_mem (ih (q.plus (Divisors.unit_mem m)) (fun k le _ x => l (k + 1) (by omega) (sec_congr x)) (sec_congr i)) (l 0 (by omega) (sec_congr j))

end FormsAsCovers.Summit.Fibres.Finer
