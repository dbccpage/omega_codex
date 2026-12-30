import Gln.GaussianModel.Varieties.Contraction.Defect

noncomputable section
namespace GaussianVarieties.Contract
open RamanujanBound Function Finset Module
open Jets (rlen kos kos_apply kos_kos kos_add kos_comp gap gap_trans gap_comap gap_le gap_mono loss loss_pos)
open Fintype (card)
open RamanujanBound.Koszul (sign)
set_option linter.unusedSectionVars false

variable {Λ M Γ σ σ' τ Φ : Type} [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] [SeminormedAddCommGroup Γ]
  [Fintype σ] [LinearOrder σ] [Fintype σ'] [LinearOrder σ'] [Fintype τ] [LinearOrder τ] {ε r : ℝ}

theorem Axes.defect_mul₂ {N : Γ → Submodule Λ M} [∀ g, FinLen Λ (N g)] {v : Φ → End Λ M} {d} (A : Axes N v d) (z : σ → Φ) (j) (a b c : Φ)
    (val : v c = v a * v b) (deg : d c = d a + d b) (g) : koszulHomologyLength₄ N (v ∘ update z j c) (d ∘ update z j c) g ≤
      koszulHomologyLength₄ N (v ∘ update z j b) (d ∘ update z j b) (g + d a) + koszulHomologyLength₄ N (v ∘ update z j a) (d ∘ update z j a) g := by
  have B (z : σ → Φ) : Axes N (v ∘ z) (d ∘ z) := ⟨fun _ => A.mem _, fun _ _ => A.comm ..⟩
  simp only [(B _).defect_eq₂]
  refine ENNReal.toReal_le_add (show gap _ _ ≤ gap _ _ + gap _ _ from ?_) (gap_ne_top _ _) (gap_ne_top _ _)
  clear B
  let ε := kos (Pi.single j (1 : End Λ M))
  let y := update (v ∘ z) j 0
  let κ := kos y
  let π : End Λ (Finset σ → M) := .pi fun T => if j ∈ T then 0 else .proj T
  let x a : End Λ (Finset σ → M) := (v a).compLeft _
  have hε (c T) : ε c T = if j ∈ T then sign j T • c (T.erase j) else 0 := by simp [ε, kos_apply, Pi.single_apply, DFunLike.ite_apply]
  have hπ (c T) : π c T = if j ∈ T then 0 else c T := by simp [π, DFunLike.ite_apply]
  have hx (a c T) : x a c T = v a (c T) := rfl
  have K (a c) : kos (v ∘ update z j a) c = κ c + x a (ε c) := by
    have : v ∘ update z j a = y + Pi.single j (v a) := by funext i; by_cases h : i = j <;> simp [h, y]
    rw [this, kos_add]
    ext; simp [κ, hx, hε, kos_apply, Pi.single_apply, DFunLike.ite_apply, apply_ite (v a)]
  have yx (a i) : Commute (v a) (y i) := by by_cases h : i = j <;> simp [y, h, A.comm]
  have yy (i l) : Commute (y i) (y l) := by by_cases h : i = j <;> by_cases k : l = j <;> simp [y, h, k, A.comm]
  have εε (c) : ε (ε c) = 0 := by ext; simp [hε]
  have εκ (c) : ε (κ c) = -κ (ε c) := by
    have := kos_kos (x := y + Pi.single j 1) (fun i l => by by_cases h : i = j <;> by_cases k : l = j <;> simp [y, h, k, A.comm]) c
    simp only [kos_add, map_add, kos_kos yy] at this
    rw [εε] at this
    exact eq_neg_of_add_eq_zero_left (by simpa using this)
  have κx (a c) : κ (x a c) = x a (κ c) := (kos_comp (fun i => LinearMap.congr_fun (yx a i)) c).symm
  have εx (a c) : ε (x a c) = x a (ε c) := by ext T; by_cases h : j ∈ T <;> simp [hε, hx, h]
  have πx (a c) : π (x a c) = x a (π c) := by ext T; by_cases h : j ∈ T <;> simp [hπ, hx, h]
  have ππ (c) : π (π c) = π c := by ext T; by_cases h : j ∈ T <;> simp [hπ, h]
  have πε (c) : π (ε c) = 0 := by ext T; by_cases h : j ∈ T <;> simp [hπ, hε, h]
  have επ (c) : ε (π c) = ε c := by ext T; simp [hπ, hε]
  have κπ (c) : κ (π c) = π (κ c) := by
    ext T
    simp only [κ, hπ, kos_apply]
    split
    · exact sum_eq_zero fun i _ => by by_cases h : j = i <;> simp [y, *]
    · simp [*]
  have xx (m) : x c m = x a (x b m) ∧ x c m = x b (x a m) := ⟨by ext; simp [hx, val], by ext; simp [hx, val, (A.comm a b).eq]⟩
  have S (a) (T : Finset σ) : ∑ i ∈ T, (d ∘ update z j a) i = (if j ∈ T then d a else 0) + ∑ i ∈ T.erase j, d (z i) := by
    rw [← sum_congr rfl fun i (m : i ∈ T.erase j) => congrArg d (update_of_ne (ne_of_mem_erase m) a z)]
    split <;> simp [*]
  have mem (a g c) : c ∈ Contract.chains N (d ∘ update z j a) g ↔ ∀ T, c T ∈ N (g + (if j ∈ T then d a else 0) + ∑ i ∈ T.erase j, d (z i)) := by
    simp only [Submodule.mem_pi, S, add_assoc, Set.mem_univ, true_imp_iff]
  clear_value ε κ π x
  let α := π + x b * (1 - π)
  let β := x a * π + (1 - π)
  refine (gap_trans (((Contract.chains N (d ∘ update z j b) (g + d a)).map (kos (v ∘ update z j b))).comap β)).trans (add_le_add ?_ ?_)
  · rw [gap_comap]
    refine gap_le ?_ le_rfl
    rintro _ ⟨c, ⟨m, z : _ = _⟩, rfl⟩
    refine ⟨(mem ..).2 fun T => ?_, Eq.trans ?_ ((congrArg β z).trans (map_zero _))⟩
    · have := (mem ..).1 m T
      by_cases h : j ∈ T
      · simpa [β, hx, hπ, h, deg, add_assoc] using this
      · rw [show β c T = v a (c T) by simp [β, hx, hπ, h]]
        exact A.mem a this (by simp only [h, ite_false]; abel)
    · simp [β, K, κx, εx, πx, πε, επ, κπ, (xx _).1]
      rw [← (xx _).1, ← (xx _).2]; abel
  · refine (gap_mono (A' := (Contract.chains N (d ∘ update z j a) g ⊓ (kos (v ∘ update z j a)).ker).map α) ?_ le_rfl).trans ?_
    · rintro c ⟨⟨m, z : _ = _⟩, w, n, q⟩
      replace m := (mem ..).1 m
      replace n := (mem ..).1 n
      have z' : π (κ c) = 0 := by simpa [K, πx, πε] using congrArg π z
      have q₁ : π (κ w) = x a (π c) := by simpa [K, β, πx, πε, ππ] using congrArg π q
      have q₂ : -κ (ε w) = x a (ε c) := by simpa [επ, εκ, εx] using congrArg ε q₁
      refine Submodule.mem_sup.2 ⟨_, ⟨π c + ε w, ⟨(mem ..).2 fun T => ?_, ?_⟩, rfl⟩, _, ⟨w - π w, (mem ..).2 fun T => ?_, rfl⟩, ?_⟩
      · by_cases h : j ∈ T
        · simpa [hπ, hε, h] using zsmul_mem (n (T.erase j)) (sign j T)
        · simpa [hπ, hε, h] using m T
      · simp [K, κπ, z', επ, εε, ← q₂]
      · by_cases h : j ∈ T
        · simpa [hπ, h, deg, add_assoc] using n T
        · simp [hπ, h]
      · simp [K, β] at q
        simp [α, K, ππ, πε, κπ, επ, q₁]
        linear_combination (norm := abel) q
    rw [← gap_comap]
    refine gap_le le_rfl ?_
    rintro _ ⟨c, m, rfl⟩
    refine ⟨α c, (mem ..).2 fun T => ?_, ?_⟩
    · have := (mem ..).1 m T
      by_cases h : j ∈ T
      · rw [show α c T = v b (c T) by simp [α, hx, hπ, h]]
        exact A.mem b this (by simp only [h, ite_true, deg]; abel)
      · simpa [α, hx, hπ, h] using this
    · simp [α, K, κx, εx, πx, πε, επ, κπ, (xx _).2]
      abel

def segre (x : σ → End Λ M) (y : σ' → End Λ M) (t : σ ×ₗ σ') : End Λ M := x (ofLex t).1 * y (ofLex t).2

variable (σ σ') in
def segreC : ℝ := card σ + card σ' + 2 * card (σ ×ₗ σ') + 2 ^ card (σ ×ₗ σ') * ((loss σ 1 + loss σ' 1) * 2 ^ card (σ ×ₗ σ'))

theorem segreC_pos : 0 < segreC σ σ' := by have := loss_pos (σ := σ) 1; have := loss_pos (σ := σ') 1; unfold segreC; positivity

section
variable {N : Γ → Submodule Λ M} {x : σ → End Λ M} {y : σ' → End Λ M} {d e g : Γ} (X : Axes N x fun _ => d) (Y : Axes N y fun _ => e) (xy : ∀ i j, Commute (x i) (y j))
include X Y xy

theorem Axes.segre : Axes N (segre x y) fun _ => d + e :=
  ⟨fun _ => (X.mem _).mul (Y.mem _), fun _ _ => .mul_left (.mul_right (X.comm ..) (xy ..)) (.mul_right (xy ..).symm (Y.comm ..))⟩

theorem Reg.segre [∀ g, FinLen Λ (N g)] (hd : ‖d‖ ≤ 1) (he : ‖e‖ ≤ 1) (rx : Reg N x d g (r + segreC σ σ') ε) (ry : Reg N y e g (r + segreC σ σ') ε) :
    Reg N (segre x y) (d + e) g r (segreC σ σ' * ε) := fun h b => by
  have := loss_pos (σ := σ) 1
  have := loss_pos (σ := σ') 1
  have ε0 := X.nonneg.trans (rx h (by grw [b, ← segreC_pos, add_zero]))
  have le : (card σ + card σ' + 2 * card (σ ×ₗ σ') : ℝ) ≤ segreC σ σ' := le_add_of_nonneg_right (by positivity)
  let v := Sum.elim (Sum.elim x y) (Contract.segre x y)
  let D := Sum.elim (Sum.elim (fun _ : σ => d) fun _ : σ' => e) fun _ : σ ×ₗ σ' => d + e
  have cx i j : Commute (x i) (v j) := by rcases j with (j | j) | j; exacts [X.comm .., xy .., .mul_right (X.comm ..) (xy ..)]
  have cy i j : Commute (y i) (v j) := by rcases j with (j | j) | j; exacts [(xy ..).symm, Y.comm .., .mul_right (xy ..).symm (Y.comm ..)]
  have A : Axes N v D := ⟨Sum.rec (Sum.rec X.mem Y.mem) (X.segre Y xy).mem, Sum.rec (Sum.rec cx cy) fun _ _ => .mul_left (cx ..) (cy ..)⟩
  suffices ∀ (s : Finset (σ ×ₗ σ')) (w : σ ×ₗ σ' → _) (h : Γ), ‖h‖ + #s ≤ r + card (σ ×ₗ σ') → (∀ t ∈ s, w t = Sum.inr t) →
      (∀ t ∉ s, w t = .inl (.inl (ofLex t).1) ∨ w t = .inl (.inr (ofLex t).2)) →
      koszulHomologyLength₄ N (v ∘ w) (D ∘ w) (g + h) ≤ 2 ^ #s * ((loss σ 1 + loss σ' 1) * (2 ^ card (σ ×ₗ σ') * ε)) from
    (this univ .inr h (by simpa) (by simp) (by simp)).trans <| by
      rw [segreC, add_mul _ _ ε]; exact le_add_of_nonneg_of_le (by positivity) (by simp [mul_assoc])
  intro s
  induction s using Finset.induction with
  | empty =>
    intro w h l _ hw
    have B : Axes N (v ∘ w) (D ∘ w) := ⟨fun _ => A.mem _, fun _ _ => A.comm ..⟩
    have k t : ‖D (w t)‖ ≤ 1 := by obtain c | c := hw t (by simp) <;> rwa [c]
    have := (card σ).cast_nonneg (α := ℝ)
    have := (card σ').cast_nonneg (α := ℝ)
    have one : Shifts N N 0 1 := fun _ _ _ m q => by simpa [← q]
    rw [card_empty, Nat.cast_zero] at l
    rw [card_empty, pow_zero, one_mul]
    by_cases all : ∀ j, ∃ t, w t = .inl (.inl j)
    · exact (defect_le_of_dvd X B hd k (fun _ _ => cx ..) (fun j => (all j).imp fun t e => ⟨1, by simp [e, D, v, one]⟩)
        (rx.move h (by linarith))).trans (by gcongr; linarith)
    · obtain ⟨i, n⟩ := not_forall.1 all
      refine (defect_le_of_dvd Y B he k (fun _ _ => cy ..) (fun j => ⟨toLex (i, j), 1, ?_⟩) (ry.move h (by linarith))).trans (by gcongr; linarith)
      simp [(hw (toLex (i, j)) (by simp)).resolve_left (n ⟨_, ·⟩), D, v, one]
  | insert t s n ih =>
    intro w h l a b
    rw [card_insert_of_notMem n] at l ⊢
    push_cast at l
    have := A.defect_mul₂ w t (.inl (.inl (ofLex t).1)) (.inl (.inr (ofLex t).2)) (.inr t) rfl rfl (g + h)
    rw [← a t (by simp), update_eq_self, add_assoc] at this
    have := this.trans (add_le_add (ih _ (h + d) (by linarith [norm_add_le h d]) (by clear * - a n; grind) (by clear * - b; grind))
      (ih _ _ (by linarith) (by clear * - a n; grind) (by clear * - b; grind)))
    exact this.trans_eq (by ring)

end

abbrev Deg := ℤ × ℤ × ℤ

structure Split (C : Subring (End Λ M)) (N : ℕ → Deg → Submodule Λ M) (x : σ → End Λ M) (y : σ' → End Λ M) (c : ℕ) (f g : End Λ M) : Prop where
  X (p) : Axes (N p) x fun _ => (1, 0, 0)
  Y (p) : Axes (N p) y fun _ => (0, 1, 0)
  cx : ∀ u ∈ C, ∀ i, Commute u (x i)
  cy : ∀ u ∈ C, ∀ j, Commute u (y j)
  mx (i) : x i ∈ C
  my (j) : y j ∈ C
  mf : f ∈ C
  mg : g ∈ C
  left : Shifts (N 2) (N 1) 0 f
  right : Shifts (N 1) (N 0) 0 g
  zero : g * f = 0
  out (i j) : ∃ h ∈ C, ∃ h' ∈ C, Shifts (N 0) (N 1) (c • (1, 1, 0)) h ∧ Shifts (N 1) (N 2) (c • (1, 1, 0)) h' ∧
    ∀ a, N 1 a ≤ (h * g + f * h' - (x i * y j) ^ c).ker

variable (σ σ' τ)

theorem Split.exists_exact (c : ℕ) : ∃ K > 0, ∀ {Λ M : Type} [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] {C N} [∀ p a, FinLen Λ (N p a : Submodule Λ M)] {x y f g a ε},
    Split (σ := σ) (σ' := σ') C N x y c f g → (∀ p ≤ 2, Reg (N p) x (1, 0, 0) a K ε ∧ Reg (N p) y (0, 1, 0) a K ε) → exc (N 1 a ⊓ g.ker) ((N 2 a).map f) ≤ K * ε := by
  have := segreC_pos (σ := σ) (σ' := σ')
  have := loss_pos (σ := σ ×ₗ σ') c
  refine ⟨card (σ ×ₗ σ') * c + segreC σ σ' + loss (σ ×ₗ σ') c * segreC σ σ', by positivity, @fun Λ M _ _ _ _ C N _ x y f g a ε s r => ?_⟩
  have xy i := s.cy _ (s.mx i)
  have A p := (s.X p).segre (s.Y p) xy
  have R p l := Reg.segre (r := card (σ ×ₗ σ') * c) (s.X p) (s.Y p) xy (by simp) (by simp)
    ((r p l).1.mono (le_add_of_nonneg_right (by positivity)) le_rfl) ((r p l).2.mono (le_add_of_nonneg_right (by positivity)) le_rfl)
  have k u m t : Commute u (segre x y t) := .mul_right (s.cx u m _) (s.cy u m _)
  have ε0 := (s.X 0).nonneg.trans ((r 0 (by simp)).1 0 (by rw [norm_zero]; positivity))
  refine (exact_le (A 2) (A 1) (A 0) s.left s.right (fun t => ⟨k _ s.mf t, k _ s.mg t⟩) (LinearMap.congr_fun s.zero) (by simp) (fun t => ?_) (R 2 le_rfl) (R 1 (by simp))).trans ?_
  · obtain ⟨h, m, h', m', u, v, e⟩ := s.out (ofLex t).1 (ofLex t).2
    exact ⟨h, h', u, v, fun t => ⟨k _ m t, k _ m' t⟩, fun a _ m => sub_eq_zero.1 (e a m)⟩
  · rw [← mul_assoc]; gcongr ?_ * _; exact le_add_of_nonneg_left (by positivity)

theorem Split.exists_regular (c : ℕ) : ∃ K > 0, ∀ {Λ M : Type} [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] {C N} [∀ p a, FinLen Λ (N p a : Submodule Λ M)] {x y z f g a ε},
    Split (σ := σ) (σ' := σ') C N x y c f g → (∀ p, Axes (N p) z fun _ : τ => (0, 0, 1)) → (∀ u ∈ C, ∀ k, Commute u (z k)) →
    (∀ p ≤ 2, Reg (N p) x (1, 0, 0) a K ε ∧ Reg (N p) y (0, 1, 0) a K ε ∧ Reg (N p) z (0, 0, 1) a K ε) → koszulHomologyLength₄ (N 1 · ⊓ g.ker) z (fun _ => (0, 0, 1)) a ≤ K * ε := by
  have p₁ := segreC_pos (σ := σ) (σ' := σ')
  have p₂ := segreC_pos (σ := σ ×ₗ σ') (σ' := τ)
  have := loss_pos (σ := (σ ×ₗ σ') ×ₗ τ) (c + 1)
  let r₀ : ℝ := card ((σ ×ₗ σ') ×ₗ τ) * (c + 1 : ℕ) + card τ
  let K := loss ((σ ×ₗ σ') ×ₗ τ) (c + 1) * (2 ^ card τ * (segreC (σ ×ₗ σ') τ * (segreC σ σ' + 1)))
  have p₃ : 0 < K := by positivity
  have p₄ : 0 ≤ r₀ := by positivity
  refine ⟨r₀ + segreC (σ ×ₗ σ') τ + segreC σ σ' + K, by positivity, @fun Λ M _ _ _ _ C N _ x y z f g a ε s Z cz r => ?_⟩
  have ε0 := (s.X 0).nonneg.trans ((r 0 (by simp)).1 0 (by rw [norm_zero]; positivity))
  have xy i := s.cy _ (s.mx i)
  have ms t : segre x y t ∈ C := mul_mem (s.mx _) (s.my _)
  have A p := (s.X p).segre (s.Y p) xy
  let D (_ : τ) : Deg := (0, 0, 1)
  have B p := ((A p).segre (Z p) fun t => cz _ (ms t)).chains D
  have R p l := (Reg.segre (r := r₀) (ε := (segreC σ σ' + 1) * ε) (A p) (Z p) (fun t => cz _ (ms t)) (by simp) (by simp)
    ((Reg.segre (s.X p) (s.Y p) xy (by simp) (by simp) ((r p l).1.mono (by linarith) le_rfl) ((r p l).2.1.mono (by linarith) le_rfl)).mono le_rfl (by linarith))
    ((r p l).2.2.mono (by linarith) (by nlinarith))).chains (d := D) (by simp [D]) le_rfl
  let L (u : End Λ M) := u.compLeft (Finset τ)
  let S := segre (segre x y) z
  have k u (m : u ∈ C) t : Commute (L u) (L (S t)) := commute_pi (.mul_right (.mul_right (s.cx u m _) (s.cy u m _)) (cz u m _))
  have kz j t : Commute (z j) (S t) := .mul_right (cz _ (ms _) _).symm ((Z 0).comm ..)
  have ke t := commute_kos fun j => (kz j t).symm
  have fe u (m : u ∈ C) v : kos z (L u v) = L u (kos z v) := LinearMap.congr_fun (commute_kos (cz u m)) v
  have Z' : Axes (N 1 · ⊓ g.ker) z D := ⟨fun j _ _ m h q => ⟨(Z 1).mem j h.1 q, (LinearMap.congr_fun (cz g s.mg j) m).trans (by simp [show g m = 0 from h.2])⟩, (Z 0).comm⟩
  have := exact_le (c := c + 1) (f := kos z * L f) (f' := .pi ![L g, kos z]) (B 2) (B 1) (.pi fun p : Fin 2 => B p) ((Z 1).shifts.mul s.left.chains)
    (fun _ _ _ m q p _ => by fin_cases p; exacts [s.right.chains m q, (Z 1).shifts m q])
    (fun t => ⟨(ke t).mul_left (k f s.mf t), LinearMap.ext fun m => funext <| Fin.forall_fin_two.2 ⟨LinearMap.congr_fun (k g s.mg t) m, LinearMap.congr_fun (ke t) m⟩⟩)
    (fun m => funext <| Fin.forall_fin_two.2 ⟨(congrArg (L g) (fe f s.mf m)).trans (funext fun _ => LinearMap.congr_fun s.zero _), kos_kos (Z 0).comm _⟩)
    (by simp) (fun t => ?_) (R 2 le_rfl) (R 1 (by simp))
  · refine Z'.defect_eq₂.trans_le (((lengthExcess_mono ?_ ?_).trans this).trans (le_trans (b := K * ε) (le_of_eq (by simp only [K]; ring)) (by gcongr; linarith)))
    · exact fun m h => ⟨fun T _ => (h.1 T trivial).1, funext <| Fin.forall_fin_two.2 ⟨funext fun T => (h.1 T trivial).2, h.2⟩⟩
    · rintro _ ⟨m, h, rfl⟩
      exact ⟨L f m, fun T _ => ⟨s.left (h T trivial) (add_zero _), LinearMap.congr_fun s.zero _⟩, rfl⟩
  obtain ⟨⟨i, j⟩, l⟩ := t
  obtain ⟨h, m, h', m', u, v, e⟩ := s.out i j
  let w := x i * y j * z l ^ c
  have kw t : Commute (L w) (L (S t)) := (k _ (ms (toLex (i, j))) t).mul_left (commute_pi ((kz l t).pow_left c))
  have sw p : Shifts (chains (N p) D) (chains (N p) D) _ (L w) := ((((s.X p).mem i).mul ((s.Y p).mem j)).mul (((Z p).mem l).pow c)).chains
  have k₀ t := ((kw t).mul_left (commute_pi (kz l t))).mul_left (k h m t)
  have k₁ t := ((kw t).mul_left (k h' m' t)).mul_left (commute_contract l _)
  have s₁ := ((sw 2).mul v.chains).mul (shifts_contract l)
  refine ⟨(L w * L (z l) * L h :) ∘ₗ .proj 0 + (L f * (L w * L h' * contract l) :) ∘ₗ .proj 1, L w * L h' * contract l, fun _ _ _ n q => ?_,
    fun _ _ _ n q => s₁ n (by rw [← q]; ext <;> simp [D] <;> ring), fun t => ⟨LinearMap.ext fun n => ?_, k₁ t⟩, fun a n mem => ?_⟩
  · exact add_mem ((((sw 1).mul ((Z 1).mem l).chains).mul u.chains) (n 0 trivial) (by rw [← q]; ext <;> simp <;> ring))
      ((s.left.chains.mul s₁) (n 1 trivial) (by rw [← q]; ext <;> simp [D] <;> ring))
  · exact (congrArg₂ (· + ·) (LinearMap.congr_fun (k₀ t) (n 0)) (LinearMap.congr_fun ((k f s.mf t).mul_left (k₁ t)) (n 1))).trans ((L (S t)).map_add ..).symm
  have fw : Commute f w := .mul_right (.mul_right (s.cx f s.mf i) (s.cy f s.mf j)) ((cz f s.mf l).pow_right c)
  have := LinearMap.congr_fun (commute_kos (f := f * w * h') fun t =>
    ((cz f s.mf t).mul_left ((cz _ (ms (toLex (i, j))) t).mul_left (((Z 0).comm l t).pow_left c))).mul_left (cz h' m' t)) (contract (Λ := Λ) l n)
  change L (w * z l * h * g) n + L (f * w * h') (contract (Λ := Λ) l (kos z n)) + (kos z * L (f * w * h')) (contract (Λ := Λ) l n) = (L (x i * y j * z l) ^ (c + 1)) n
  rw [this, End.mul_apply, add_assoc, ← map_add, contract_apply, contract_apply, kos_contract, fw.eq, show ∀ u n, L u ^ n = L (u ^ n) from fun u n => by
    induction n; rfl; simp only [pow_succ, *]; rfl]
  have q : (x i * y j * z l) ^ (c + 1) = w * z l * (x i * y j) ^ c := by
    have k : Commute (x i * y j) (z l) := cz _ (ms (toLex (i, j))) l
    rw [k.mul_pow, pow_succ' (x i * y j), mul_assoc (x i * y j), (k.pow_pow ..).eq, pow_succ]; simp only [w, mul_assoc]
  rw [q]; ext T
  refine (congrArg (_ + w ·) (LinearMap.congr_fun (cz _ (mul_mem s.mf m') l) (n T))).trans ?_
  exact ((w * z l).map_add ..).symm.trans (congrArg (w * z l) (sub_eq_zero.1 (e _ (mem T trivial))))

end GaussianVarieties.Contract
