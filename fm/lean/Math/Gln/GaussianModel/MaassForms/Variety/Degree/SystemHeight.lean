import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.Variety.Degree.TiltedHeight

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub
noncomputable section

section World
variable {L : Lin} [World L] {κ : Type} [Finite κ] {A N : L.Sub κ} {D t η : ℝ}

theorem IsEven.perm (e : IsEven N A D t η) (n : Bdl N) (g) : IsEven (perm g N) (perm g A) D t η := by
  obtain ⟨B, b, l, d, s, m⟩ := e
  refine ⟨GaussianFoundations.perm g B, by simpa, by simpa, ?_, by simpa using s.perm (isSubbundlePair_bot b) g, ?_⟩
  · rwa [← Hom.map_inf, Emb.dist_eq, Emb.excess_hom_eq]
  · rwa [h0_perm g ⟨b, n, l⟩, h1_perm g ⟨b, n, l⟩, Emb.excess_hom_eq]

theorem isEven_perm (n : Bdl N) (g) : IsEven (perm g N) (perm g A) D t η ↔ IsEven N A D t η :=
  ⟨fun e => by simpa using e.perm (by simpa) g⁻¹, fun e => e.perm n g⟩

end World

namespace Height
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} (h : Height k F) {X Y K : Sys Ω} {N A A' C Q : Ω.Sub Unit} {Λ Λ' D t η ε : ℝ} {S : Set Site}

protected theorem on {κ : Type} [Finite κ] {A : Ω.Sub κ} (a : F A) (o : On S A) : On S (h.emb A) := h.emb.toPPoint.on a o

protected theorem indep {κ κ' : Type} [Finite κ] [Finite κ'] {A : Ω.Sub κ} {B : Ω.Sub κ'} (a : F A) (b : F B) (i : Indep A B) :
    Indep (h.emb A) (h.emb B) := h.emb.toPPoint.indep a b i

theorem tilt_sys (n : F N) (a : F A) (Λ : ℝ) : h.tilt (sys N A) Λ = tiltHt Λ (h.emb N ⊓ h.emb A) / exc N A := by
  obtain ⟨g, p, q⟩ := Sys.exists_perm N A
  rw [tilt, p, q, ← Hom.map_inf, h.emb.map_perm g (F.inf n a), tiltHt_perm, Sys.rank_sys, h.emb.map_inf n a]

theorem even_sys (n : k N) (a : F A) : h.Even (sys N A) D t η ↔ IsEven (h.emb N) (h.emb A) D t η := by
  obtain ⟨g, p, q⟩ := Sys.exists_perm N A
  rw [Even, p, q, h.emb.map_perm g (h.le n), h.emb.map_perm g a, isEven_perm (h.neutral n).1]

theorem tilt_nonneg (X : Sys Ω) (l : 0 ≤ Λ) : 0 ≤ h.tilt X Λ := div_nonneg (tiltHt_nonneg l _) X.rank_nonneg
@[simp] theorem tilt_zero (X : Sys Ω) : h.tilt X 0 = 0 := by simp [tilt]
theorem tilt_mono (X : Sys Ω) (l : 0 ≤ Λ) (l' : Λ ≤ Λ') : h.tilt X Λ ≤ h.tilt X Λ' := div_le_div_of_nonneg_right (tiltHt_mono l l' _) X.rank_nonneg

theorem tiltHt_le_mul_excess (n : k N) (a : F A) (l : 0 ≤ Λ) : tiltHt Λ (h.emb N ⊓ h.emb A) ≤ Λ * exc N A := by
  have := tiltHt_le_dist l (h.neutral n) (h.emb N ⊓ h.emb A)
  rwa [dist_comm, dist_of_le inf_le_left, ← excess_eq_rank_sub_rank_inf₂, h.emb.exc_apply_apply (h.le n) a] at this

theorem excess_mul_tilt_eq_tiltHt (n : k N) (a : F A) (l : 0 ≤ Λ) : exc N A * h.tilt (sys N A) Λ = tiltHt Λ (h.emb N ⊓ h.emb A) := by
  rw [h.tilt_sys (h.le n) a]
  exact mul_div_cancel_of_imp' fun z => le_antisymm (by simpa only [z, mul_zero] using h.tiltHt_le_mul_excess n a l) (tiltHt_nonneg l _)

theorem tilt_le_self (x : X.Over k F) (l : 0 ≤ Λ) : h.tilt X Λ ≤ Λ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x
  rw [h.tilt_sys (h.le n) a, div_le_iff₀ p]
  exact h.tiltHt_le_mul_excess n a l

theorem tilt_const (n : k N) (a : k A) (l : 0 ≤ Λ) : h.tilt (sys N A) Λ = 0 := by
  rw [h.tilt_sys (h.le n) (h.le a), tiltHt_neutral l (Neutral.inf (h.neutral n) (h.neutral a)), zero_div]

theorem tilt_one (l : 0 ≤ Λ) : h.tilt 1 Λ = 0 := h.tilt_const (Class.top _) (Class.bot _) l

theorem tilt_move (n : k N) (a : F A) (a' : F A') (l : 0 ≤ Λ) :
    exc N A * h.tilt (sys N A) Λ ≤ exc N A' * h.tilt (sys N A') Λ + Λ * dist (N ⊓ A) (N ⊓ A') := by
  have f := h.le n
  rw [h.excess_mul_tilt_eq_tiltHt n a l, h.excess_mul_tilt_eq_tiltHt n a' l, ← h.emb.dist_eq (F.inf f a) (F.inf f a'), ← h.emb.map_inf f a, ← h.emb.map_inf f a']
  exact tiltHt_le_add l ..

theorem tilt_pieces (n : k N) (a : F A) (c : k C) (le : C ≤ N) (l : 0 ≤ Λ) :
    exc C A * h.tilt (sys C A) Λ + exc N (A ⊔ C) * h.tilt (sys N (A ⊔ C)) Λ ≤ exc N A * h.tilt (sys N A) Λ := by
  have m := h.emb.mono (h.le c) (h.le n) le
  rw [h.excess_mul_tilt_eq_tiltHt n a l, h.excess_mul_tilt_eq_tiltHt c a l, h.excess_mul_tilt_eq_tiltHt n (Class.sup _ a (h.le c)) l, h.emb.map_sup a (h.le c)]
  have := tiltHt_pieces l (h.neutral c) (h.emb N ⊓ h.emb A)
  rwa [inf_right_comm, inf_eq_right.2 m, inf_sup_assoc_of_le _ m] at this

theorem tilt_sub (n : k N) (a : F A) (c : k C) (le : C ≤ N) (l : 0 ≤ Λ) : exc C A * h.tilt (sys C A) Λ ≤ exc N A * h.tilt (sys N A) Λ :=
  (le_add_of_nonneg_right (mul_nonneg (exc_nonneg ..) (h.tilt_nonneg _ l))).trans (h.tilt_pieces n a c le l)

theorem tilt_isSub (s : K.IsSub k X) (x : X.Over k F) (l : 0 ≤ Λ) : K.rank * h.tilt K Λ ≤ X.rank * h.tilt X Λ := by
  obtain ⟨C, N, A, c, le, rfl, rfl⟩ := s
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 x
  simpa using h.tilt_sub n a c le l

section Mix
variable {α : Type*} [Fintype α] {p : α → ℝ} {Y : α → Sys Ω}

theorem _root_.Maass.Degree.over_of_isMix (m : X.IsMix k p Y) (le : k ≤ F) (y : ∀ a, (Y a).Over k F) : X.Over k F := by
  obtain ⟨Q, N, A, q, rfl, m⟩ := m
  have y a := Sys.over_sys.1 ((m a).2.2.1 ▸ y a)
  obtain ⟨a, z⟩ := Q.exists_ne_bot
  refine Sys.over_sys.2 ⟨q.mix fun a => (y a).1, Partition.In.mix (P := F.toClass) (fun a => le (q a)) fun a => (y a).2.1, ?_⟩
  rw [Q.excess_mix₂ (fun a => (m a).1) fun a => (m a).2.1]
  exact Finset.sum_pos' (fun _ _ => mul_nonneg (rk_nonneg _) (exc_nonneg ..)) ⟨a, by simp, mul_pos ((rk_nonneg _).lt_of_ne' (by simpa)) (y a).2.2⟩

theorem tilt_mix (m : X.IsMix k p Y) (y : ∀ a, (Y a).Over k F) (l : 0 ≤ Λ) : h.tilt X Λ = ∑ a, p a * h.tilt (Y a) Λ := by
  have x := Degree.over_of_isMix m h.le y
  obtain ⟨Q, N, A, q, rfl, m⟩ := m
  choose n a _ using fun a => Sys.over_sys.1 ((m a).2.2.1 ▸ y a)
  obtain ⟨n', a', r⟩ := Sys.over_sys.1 x
  have f j := F.inf (h.le (n j)) (a j)
  have g j := h.le (q j)
  let R : Partition h.L α := ⟨fun a => h.emb (Q a), by rw [← h.emb.map_finsetSup fun a _ => g a]; simp, by simp [h.emb.rk_eq (g _)]⟩
  rw [h.tilt_sys (h.le n') a', ← h.emb.map_inf (h.le n') a', ← Q.mix_inf, h.emb.toPHom.map_mix (Q' := R) g (fun _ => rfl) f,
    tiltHt_mix l (fun j => h.neutral (q j)) fun j i => h.indep (f j) (g i) (((m j).1 i).inf_left ((m j).2.1 i)), div_eq_iff r.ne', Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨-, -, e, r⟩ := m j
  rw [← e, Sys.rank_sys, Sys.rank_sys] at r
  rw [h.emb.map_inf (h.le (n j)) (a j), ← h.excess_mul_tilt_eq_tiltHt (n j) (a j) l, e, show rk (R j) = _ from h.emb.rk_eq (g j)]
  linear_combination h.tilt (Y j) Λ * r

end Mix

variable [Complete Ω]

theorem tilt_mul_const (r : k.Rich) (x : X.Over k F) (q : k Q) (z : Q ≠ ⊥) (l : 0 ≤ Λ) : h.tilt (X * sys Q ⊥) Λ = h.tilt X Λ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x
  obtain ⟨S, s, o, o'⟩ := Sys.exists_sites N A
  wlog u : On Sᶜ Q generalizing Q
  · obtain ⟨g, u⟩ := exists_on_compl s Q
    rw [← sys_perm g Q, show perm g (⊥ : Ω.Sub Unit) = ⊥ by simp]
    exact this (k.perm_mem g q) (by rwa [Ne, ← rk_eq_zero, Emb.rk_eq, rk_eq_zero]) u
  obtain ⟨E, e, v, c⟩ := r.exists_isCompl_off (le_baseConstantPart q) s u
  have f := F.inf (h.le n) a
  have := tiltHt_inf_pow l (h.neutral q) (h.neutral e)
    (.of_eq (by simp [← h.emb.map_inf (h.le q) (h.le e), c.inf_eq_bot]) (by simp [← h.emb.map_sup (h.le q) (h.le e), c.sup_eq_top]))
    (h.indep f (h.le q) (On.indep_compl ((On S).inf o o') u)) (h.indep f (h.le e) (On.indep_compl ((On S).inf o o') v))
  rw [pow_unit, h.emb.map_inf (h.le n) a, h.emb.rk_eq (h.le q)] at this
  rw [sys_mul o o' u (Class.bot _), h.tilt_sys (h.le (k.inf n q)) (Class.sup _ a (Class.bot _)), excess_inf_sup_of_on_compl₂ o o' u (Class.bot _), sup_bot_eq,
    h.emb.map_inf (h.le n) (h.le q), inf_right_comm, this, h.tilt_sys (h.le n) a, excess_bot₂, mul_comm, mul_div_mul_right _ _ (by simpa)]

theorem tilt_incl (r : k.Rich) (i : Sys.Incl k ε X Y) (x : X.Over k F) (y : Y.Over k F) (l : 0 ≤ Λ) : h.tilt X Λ ≤ h.tilt Y Λ + 3 * ε * Λ := by
  obtain ⟨Q, N, A, N', A', q, z, e, rfl, le, d, g⟩ := i
  have x' := x.mul (Y := sys Q ⊥) (Sys.over_sys.2 ⟨q, Class.bot _, (exc_nonneg ..).lt_of_ne' (by simpa)⟩)
  rw [← h.tilt_mul_const r x q z l]
  rw [← e] at x' ⊢
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 x'
  obtain ⟨n', a', p⟩ := Sys.over_sys.1 y
  rw [Sys.rank_sys] at d g
  have u : exc N' A' ≤ exc N A + 2 * (ε * exc N' A') := by
    have := excess_triangle₄ N' (N ⊔ A') A'
    have s := excess_sup_le₂ N A' A'
    linarith [excess_eq_rank_sub_rank_inf₂ N A, excess_eq_rank_sub_rank_inf₂ N A', le_of_abs_le (abs_rk_sub_le (N ⊓ A) (N ⊓ A')), excess_self₃ A']
  refine le_of_mul_le_mul_left ?_ p
  linarith [h.tilt_move n a a' l, h.tilt_sub n' a' n le l, mul_le_mul_of_nonneg_left d l, mul_le_mul_of_nonneg_left u (h.tilt_nonneg (sys N A) l),
    mul_le_mul_of_nonneg_left (h.tilt_le_self x' l) (dist_nonneg.trans d)]

end Height
end
end Maass
