import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.Defs

noncomputable section
namespace FormsAsCovers.Blur.Periods
open Grand Grand.Toric QuaternionForms Submodule

variable {E : Type} [AddCommGroup E] {D D' P W k K : Val E → ℝ}

def Persists (p : (Val E → ℝ) → Prop) : Prop := ∀ ⦃P⦄, IsPolytope P → p P → ∀ φ, p (P + seg φ) ∨ p (P + seg (-φ))

namespace Persists
variable {p : (Val E → ℝ) → Prop} (h : Persists p) (i : IsPolytope P) (b : p P)
include h i b

theorem edge (φ ψ : E) : ∃ Q, IsPolytope Q ∧ p Q ∧ P ≤ Q ∧ ((∀ G : Val E, G φ + P G ≤ G ψ + Q G) ∨ ∀ G : Val E, G ψ + P G ≤ G φ + Q G) := by
  obtain q | q := h i b (φ - ψ) <;> refine ⟨_, by fun_prop, q, le_add_of_nonneg_right (seg_nonneg _), ?_⟩
  · exact .inl fun G => by have := lin_le_seg (φ - ψ) G; simp only [lin_apply, map_sub, Pi.add_apply, Pi.sub_apply] at *; linarith
  · exact .inr fun G => by have := lin_le_seg (-(φ - ψ)) G; simp only [lin_apply, map_neg, map_sub, Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at *; linarith

theorem vertex (q : IsPolytope D) : ∃ Q, IsPolytope Q ∧ p Q ∧ P ≤ Q ∧ ∃ φ, ∀ G : Val E, G φ ≤ D G ∧ D G + P G ≤ G φ + Q G := by
  refine q.induction (fun φ => ⟨P, i, b, le_rfl, φ, by simp⟩) ?_
  rintro D φ - ⟨Q, j, c, l, ψ, k⟩
  obtain ⟨Q', j', c', l', e | e⟩ := h.edge j c φ ψ
  · exact ⟨Q', j', c', l.trans l', ψ, fun G => by have := l G; have := l' G; have := k G; have := e G; simp only [Pi.sup_apply, lin_apply]; grind⟩
  · exact ⟨Q', j', c', l.trans l', φ, fun G => by have := l G; have := l' G; have := k G; have := e G; simp only [Pi.sup_apply, lin_apply]; grind⟩

theorem pair (q : IsPolytope D) (q' : IsPolytope D') : ∃ Q, IsPolytope Q ∧ p Q ∧ P ≤ Q ∧ ((∀ G, D G + P G ≤ D' G + Q G) ∨ ∀ G, D' G + P G ≤ D G + Q G) := by
  obtain ⟨Q, j, c, l, φ, k⟩ := h.vertex i b q
  obtain ⟨Q', j, c, l', ψ, k'⟩ := h.vertex j c q'
  obtain ⟨Q'', j, c, l'', e⟩ := h.edge j c φ ψ
  refine ⟨Q'', j, c, l.trans (l'.trans l''), e.imp ?_ ?_⟩ <;> exact fun e G => by linarith [l G, l' G, k G, k' G, e G]

theorem least {s : Set (Val E → ℝ)} (f : s.Finite) (n : s.Nonempty) (q : ∀ D ∈ s, IsPolytope D) :
    ∃ Q, IsPolytope Q ∧ p Q ∧ P ≤ Q ∧ ∃ D ∈ s, ∀ D' ∈ s, ∀ G, D G + P G ≤ D' G + Q G := by
  induction s, f using Set.Finite.induction_on with
  | empty => simp at n
  | @insert D s _ _ ih =>
    obtain rfl | n := s.eq_empty_or_nonempty
    · exact ⟨P, i, b, le_rfl, D, by simp, by simp⟩
    obtain ⟨Q, j, c, l, F, m, k⟩ := ih n fun _ m => q _ (.inr m)
    obtain ⟨Q', j, c, l', e | e⟩ := h.pair j c (q D (.inl rfl)) (q F (.inr m))
    · exact ⟨Q', j, c, l.trans l', D, .inl rfl, Set.forall_mem_insert.2 ⟨fun G => by linarith [l G, l' G], fun D' m G => by linarith [e G, k D' m G]⟩⟩
    · exact ⟨Q', j, c, l.trans l', F, .inr m, Set.forall_mem_insert.2 ⟨fun G => by linarith [l G, e G], fun D' m G => by linarith [l' G, k D' m G]⟩⟩

end Persists

namespace Total
variable {R : Type} [Ring R] {S : Set (Val E)} {d : ℕ} (X : Total R S d) (𝔅 : Point S) {σ τ : R} {M : ℚ}

theorem Γ_le (p : IsPolytope D) (q : IsPolytope D') (l : ∀ G, D G ≤ D' G) : X.Γ D ≤ X.Γ D' := X.mono p q fun G _ => l G

theorem mem_of_forall {s : Set (Val E → ℝ)} {ξ} (f : s.Finite) (n : s.Nonempty) (m : ∀ D ∈ s, IsPolytope D ∧ ξ ∈ X.Γ D) (p : IsPolytope k)
    (l : ∀ G ∈ S, ∃ D ∈ s, D G ≤ k G) : ξ ∈ X.Γ k := by
  by_contra b
  have h : Persists (ξ ∉ X.Γ ·) := fun P i b φ => not_and_or.1 fun m => b (X.inf φ i m)
  obtain ⟨Q, j, c, -, D, i, le⟩ := h.least p b f n fun D i => (m D i).1
  exact c (X.mono (m D i).1 j (fun G g => let ⟨D', i, l⟩ := l G g; by linarith [le D' i G]) (m D i).2)

def V (k : Val E → ℝ) : Submodule X.Λ X.Amb where
  carrier := {ξ | ∃ s : Set (Val E → ℝ), s.Finite ∧ s.Nonempty ∧ (∀ D ∈ s, IsPolytope D ∧ ξ ∈ X.Γ D) ∧ ∀ c, ∃ D ∈ s, D (𝔅 c) ≤ k (𝔅 c)} ∪ {0}
  zero_mem' := .inr rfl
  add_mem' := by
    rintro ξ η (⟨s, f, n, m, l⟩ | rfl) h
    · obtain ⟨s', f', n', m', l'⟩ | rfl := h
      · refine .inl ⟨.image2 (· ⊔ ·) s s', f.image2 _ f', n.image2 n', ?_, fun c => ?_⟩
        · rintro _ ⟨D, i, D', j, rfl⟩
          have p := (m D i).1.sup (m' D' j).1
          exact ⟨p, add_mem (X.Γ_le (m D i).1 p (fun _ => le_sup_left) (m D i).2) (X.Γ_le (m' D' j).1 p (fun _ => le_sup_right) (m' D' j).2)⟩
        · obtain ⟨⟨D, i, l⟩, D', j, l'⟩ := And.intro (l c) (l' c)
          exact ⟨_, ⟨D, i, D', j, rfl⟩, sup_le l l'⟩
      · rw [add_zero]; exact .inl ⟨s, f, n, m, l⟩
    · rwa [zero_add]
  smul_mem' := by
    rintro a ξ (⟨s, f, n, m, l⟩ | rfl)
    exacts [.inl ⟨s, f, n, fun D i => (m D i).imp_right (smul_mem _ a), l⟩, .inr (smul_zero a)]

variable {X 𝔅} {ξ : X.Amb}

theorem Γ_le_V (p : IsPolytope D) (l : ∀ c, D (𝔅 c) ≤ k (𝔅 c)) : X.Γ D ≤ X.V 𝔅 k :=
  fun _ m => .inl ⟨{D}, by simp, by simp, by simpa using ⟨p, m⟩, by simpa⟩

theorem mem_V_min (h : ξ ∈ X.V 𝔅 D) (h' : ξ ∈ X.V 𝔅 D') (le : ∀ c, D (𝔅 c) ≤ k (𝔅 c) ∨ D' (𝔅 c) ≤ k (𝔅 c)) : ξ ∈ X.V 𝔅 k := by
  obtain ⟨s, f, n, m, l⟩ | z := h
  swap; exact .inr z
  refine Or.imp_left (fun ⟨s', f', _, m', l'⟩ => ⟨s ∪ s', f.union f', n.inl, fun D i => i.elim (m D) (m' D), fun c => ?_⟩) h'
  obtain ⟨⟨F, i, l⟩, F', j, l'⟩ := And.intro (l c) (l' c)
  exact (le c).elim (fun h => ⟨F, .inl i, l.trans h⟩) fun h => ⟨F', .inr j, l'.trans h⟩

theorem V_le (l : ∀ c, D (𝔅 c) ≤ k (𝔅 c)) : X.V 𝔅 D ≤ X.V 𝔅 k := fun _ m => mem_V_min m m fun c => .inl (l c)

theorem IsSection.mem_V (h : X.IsSection σ W) (m : ξ ∈ X.V 𝔅 D) (le : ∀ c, W (𝔅 c) + D (𝔅 c) ≤ k (𝔅 c)) : σ • ξ ∈ X.V 𝔅 k := by
  obtain ⟨s, f, n, m, l⟩ | rfl := m
  · refine .inl ⟨(W + ·) '' s, f.image _, n.image _, Set.forall_mem_image.2 fun F i => ⟨h.1.add (m F i).1, h.2 (m F i).1 (m F i).2⟩, fun c => ?_⟩
    obtain ⟨F, i, l⟩ := l c
    exact ⟨_, ⟨F, i, rfl⟩, (add_le_add le_rfl l).trans (le c)⟩
  · simp

theorem IsSection.map_le (h : X.IsSection σ W) (le : ∀ c, W (𝔅 c) + D (𝔅 c) ≤ k (𝔅 c)) : (X.V 𝔅 D).map (X.act σ) ≤ X.V 𝔅 k :=
  map_le_iff_le_comap.2 fun _ m => h.mem_V m le

variable (X) in
theorem isSection_x (φ : E) : X.IsSection (X.x φ) (lin φ) := ⟨by fun_prop, X.unit_mem φ⟩

variable (X) in
theorem isSection_one : X.IsSection 1 0 := by simpa using X.isSection_x 0

theorem IsSection.mul (h : X.IsSection σ W) (k : X.IsSection τ D) : X.IsSection (σ * τ) (W + D) :=
  ⟨h.1.add k.1, fun p m => by rw [mul_smul, add_assoc]; exact h.2 (k.1.add p) (k.2 p m)⟩

theorem mem_of_x {φ} (m : X.x φ • ξ ∈ X.V 𝔅 D) : ξ ∈ X.V 𝔅 (D - lin φ) := by
  simpa [← mul_smul, ← AddChar.map_add_eq_mul] using (X.isSection_x (-φ)).mem_V (k := D - lin φ) m fun c => by simp

variable [Module ℚ E]

theorem inf_V_le (p : IsPolytope k) (z : 0 ≤ M) : X.Γ (k + (M : ℝ) • 𝔅.A) ⊓ X.V 𝔅 (k + (M : ℝ) • 𝔅.B) ≤ X.Γ (k + (M : ℝ) • 𝔅.B) := by
  rintro ξ ⟨h, ⟨s, f, -, m, l⟩ | rfl⟩
  swap; exact zero_mem _
  refine X.mem_of_forall (f.insert _) (Set.insert_nonempty ..) (Set.forall_mem_insert.2 ⟨⟨p.add (𝔅.isPolytope_A.ratCast_smul z), h⟩, m⟩)
    (p.add (𝔅.isPolytope_B.ratCast_smul z)) fun G g => ?_
  obtain ⟨c, rfl⟩ | e := 𝔅.cases g
  exacts [(l c).imp fun _ => .imp_left .inr, ⟨_, .inl rfl, by simp [e]⟩]

theorem V_le_sup (p : IsPolytope k) (z : 0 ≤ M) : X.V 𝔅 k ≤ X.Γ (k + (M : ℝ) • 𝔅.A) ⊔ X.V 𝔅 (k + (M : ℝ) • 𝔅.B) := by
  rintro ξ (⟨s, f, n, m, l⟩ | rfl)
  swap; exact zero_mem _
  have pA := 𝔅.isPolytope_A.ratCast_smul z
  have pB := 𝔅.isPolytope_B.ratCast_smul z
  have BA (G) : (M : ℝ) * 𝔅.B G ≤ M * 𝔅.A G := mul_le_mul_of_nonneg_left (𝔅.B_le_A G) (mod_cast z)
  have h : Persists fun P => ξ ∉ X.Γ (P + (M : ℝ) • 𝔅.A) ⊔ X.V 𝔅 (P + (M : ℝ) • 𝔅.B) := fun P i b φ => not_and_or.1 fun ⟨h, h'⟩ => b <| by
    obtain ⟨a, ma, b, mb, e⟩ := mem_sup.1 h
    obtain ⟨a', ma', b', mb', e'⟩ := mem_sup.1 h'
    have s (φ : E) (G) : 0 ≤ seg φ G := seg_nonneg φ G
    have j : IsPolytope (P + seg φ + seg (-φ)) := by fun_prop
    have ab : a - a' = b' - b := by rw [sub_eq_sub_iff_add_eq_add, e, add_comm, e']
    have := inf_V_le (X := X) (𝔅 := 𝔅) j z (x := a - a') ⟨sub_mem (X.Γ_le (by fun_prop) (j.add pA) (by simp [s]) ma) (X.Γ_le (by fun_prop) (j.add pA) (by simp [s]) ma'),
      ab ▸ sub_mem (V_le (by simp [s]) mb') (V_le (by simp [s]) mb)⟩
    obtain ⟨c, mc, c', mc', q⟩ := mem_sup.1 (X.sup φ (i.add pB) (by convert this using 2; abel))
    have one : a - c = a' + c' := by rw [eq_sub_of_add_eq' q]; abel
    have two : b + c = b' - c' := by rw [eq_sub_of_add_eq' q, ab]; abel
    refine mem_sup.2 ⟨a - c, X.inf φ (i.add pA) ⟨?_, one ▸ ?_⟩, b + c, ?_, by rw [← e]; abel⟩
    · exact sub_mem (by rwa [add_right_comm]) (X.Γ_le (by fun_prop) (by fun_prop) (by simp [BA]) mc)
    · exact add_mem (by rwa [add_right_comm]) (X.Γ_le (by fun_prop) (by fun_prop) (by simp [BA]) mc')
    · rw [add_right_comm] at mc mc'
      refine mem_V_min (add_mem mb (Γ_le_V (by fun_prop) (fun _ => le_rfl) mc)) (two ▸ sub_mem mb' (Γ_le_V (by fun_prop) (fun _ => le_rfl) mc')) fun c => ?_
      simpa [seg] using le_total ..
  by_contra b
  obtain ⟨P, i, b, -, D, j, le⟩ := h.least p b f n fun D i => (m D i).1
  obtain ⟨q, m⟩ := m D j
  have le (c) : D (𝔅 c) ≤ P (𝔅 c) := let ⟨D', i, l⟩ := l c; by linarith [le D' i (𝔅 c)]
  obtain ⟨Q, j, b, PQ, e | e⟩ := h.pair i b (q.add pB) ((i.add pA).add pA) <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
  · refine b (mem_sup_left (X.mono q (j.add pA) (fun G g => ?_) m))
    obtain ⟨c, rfl⟩ | q := 𝔅.cases g
    · simpa using (le c).trans (PQ _)
    · have := e G; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q] at this ⊢; linarith
  · refine b (mem_sup_right (Γ_le_V q (fun c => ?_) m))
    have := e (𝔅 c); simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, 𝔅.A_val] at this ⊢; linarith [le c]

theorem IsSection.image_eq (h : X.IsSection σ W) (p : IsPolytope D) (q : IsPolytope K) (l : ∀ G, W G + D G ≤ K G) (z : 0 ≤ M) :
    X.G ((X.V 𝔅 D).map (X.act σ)) (X.V 𝔅 (K + (M : ℝ) • 𝔅.B)) = X.G ((X.Γ (D + (M : ℝ) • 𝔅.A)).map (X.act σ)) (X.Γ (K + (M : ℝ) • 𝔅.B)) := by
  have pA := 𝔅.isPolytope_A.ratCast_smul z
  have pB := 𝔅.isPolytope_B.ratCast_smul z
  refine le_antisymm ?_ ?_
  · grw [V_le_sup (X := X) (𝔅 := 𝔅) p z, Submodule.map_sup, X.G.sup_le_add, X.G.eq_zero (h.map_le fun c => by simp only [Pi.add_apply]; linarith [l (𝔅 c)]), add_zero]
    exact X.G.anti_right (Γ_le_V (q.add pB) fun _ => le_rfl)
  · refine le_trans ?_ (X.G.mono_left (map_mono (Γ_le_V (p.add pA) (by simp))))
    rw [← X.G.self_inf _ (X.V ..)]
    refine X.G.anti_right (le_trans (inf_le_inf_right _ (map_le_iff_le_comap.2 fun ξ m => ?_)) (inf_V_le q z))
    exact X.Γ_le (h.1.add (p.add pA)) (q.add pA) (fun G => by simp only [Pi.add_apply]; linarith [l G]) (h.2 (p.add pA) m)

end Total
end FormsAsCovers.Blur.Periods
