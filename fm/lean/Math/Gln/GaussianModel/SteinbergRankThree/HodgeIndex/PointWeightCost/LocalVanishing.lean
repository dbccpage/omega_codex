import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.Defs

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hulls

variable {Ω : Lin} [Tensor Ω]

namespace IsNew
variable {Pt : Type} {k : SubField Ω} {Y Z : Pt → Ω.Sub Unit} {C : Ω.Sub Unit}

theorem const (c : k C) : IsNew k fun _ : Pt => C := ⟨fun _ => c, (exists_on C).imp fun _ h => ⟨h.1, fun _ => h.2⟩⟩

theorem sup (y : IsNew k Y) (z : IsNew k Z) : IsNew k (Y ⊔ Z) := by
  obtain ⟨S, s, a⟩ := y.sites
  obtain ⟨T, t, b⟩ := z.sites
  exact ⟨fun p => Class.sup _ (y.mem p) (z.mem p), S ∪ T, s.union t, fun p => Class.sup _ (On.inl (a p)) (On.inr (b p))⟩

theorem inf (y : IsNew k Y) (z : IsNew k Z) : IsNew k (Y ⊓ Z) := by
  obtain ⟨S, s, a⟩ := y.sites
  obtain ⟨T, t, b⟩ := z.sites
  exact ⟨fun p => Class.inf _ (y.mem p) (z.mem p), S ∪ T, s.union t, fun p => Class.inf _ (On.inl (a p)) (On.inr (b p))⟩

theorem copy (y : IsNew k Y) (g) : IsNew k fun p => perm g (Y p) := by
  obtain ⟨S, s, a⟩ := y.sites
  exact ⟨fun p => k.perm_mem g (y.mem p), g '' S, s.image g, fun p => On.image (a p) g⟩

end IsNew

theorem Polarised.old (V : Polarised Ω) {ι : Type} [_root_.Finite ι] {A : Ω.Sub ι} (a : V.field A) : old V.const A := le_baseConstants_of_swaps V.swaps a

theorem rk_pos_of_ne {Q : Ω.Sub Unit} (z : Q ≠ ⊥) : 0 < rk Q := (rk_nonneg Q).lt_of_ne' (by simpa)

namespace Points
variable {V : Polarised Ω} (P : Points V.const V.field) {X Y : Sys Ω} {N N' A A' B C M Q : Ω.Sub Unit} {Z : P.Pt → Ω.Sub Unit}
  {s s' l l' Λ Λ' c c' ε : ℝ} {S : Set Site}

def Has (s l Λ : ℝ) (N A : Ω.Sub Unit) (c : ℝ) : Prop :=
  ∃ A' Y, V.field A' ∧ IsNew V.const Y ∧ ∀ᶠ y in P.generic, exc N (Y y) + l * exc A' A + Λ * P.defect s A' Y < c

def HasVanishingWithCodimCost (s l Λ : ℝ) (X : Sys Ω) (c : ℝ) : Prop := ∃ N A, sys N A = X ∧ P.Has s l Λ N A c

variable {P}

theorem defect_le {Y : P.Pt → Ω.Sub Unit} (p : 0 < s) (a : V.field A) (a' : V.field A') (y : IsNew V.const Y) (z : IsNew V.const Z) (l : Y ≤ Z)
    (le : A' ≤ A) : P.defect s A Y ≤ P.defect s A' Z := by
  simpa [excess_eq_zero₂.2 le] using P.mono p le_rfl a a' y z (.of_forall l)

theorem defect_inf_const (p : 0 < s) (a : V.field A) (z : IsNew V.const Z) (c : V.const C) :
    P.defect s (A ⊓ C) (Z ⊓ fun _ => C) ≤ P.defect s A Z := by
  have n := z.inf (.const c)
  linarith [P.inf p a (V.le c) n, defect_le p a a n z inf_le_left le_rfl, P.old p c,
    defect_le p (V.le c) (V.le c) n (.const c) inf_le_right le_rfl]

theorem defect_sup_const (p : 0 < s) (a : V.field A) (z : IsNew V.const Z) (c : V.const C) :
    P.defect s (A ⊔ C) (Z ⊔ fun _ => C) ≤ P.defect s A Z := by
  have m : V.field (A ⊔ C) := Class.sup _ a (V.le c)
  have n : IsNew V.const fun _ : P.Pt => C := .const c
  linarith [P.sup p m z n, defect_le p m a z z le_rfl le_sup_left, P.old p c, defect_le p m (V.le c) n n le_rfl le_sup_right]

namespace Has

theorem mono (h : P.Has s' l' Λ' N A c) (p : 0 < s) (o : s ≤ s') (a : l ≤ l') (z : 0 ≤ Λ) (b : Λ ≤ Λ') (le : c ≤ c') : P.Has s l Λ N A c' := by
  obtain ⟨A', Y, f, n, h⟩ := h
  refine ⟨A', Y, f, n, h.mono fun y h => lt_of_le_of_lt ?_ (h.trans_le le)⟩
  have := P.mono p o f f n n (.of_forall fun _ => le_rfl)
  rw [excess_self₃, add_zero] at this
  have := P.nonneg p f n
  have := z.trans b
  have := exc_nonneg A' A
  gcongr

theorem pos (h : P.Has s l Λ N A c) (p : 0 < s) (l0 : 0 ≤ l) (z : 0 ≤ Λ) : 0 < c := by
  obtain ⟨A', Y, f, n, h⟩ := h
  obtain ⟨y, h⟩ := h.exists
  linarith [mul_nonneg z (P.nonneg p f n), mul_nonneg l0 (exc_nonneg A' A), exc_nonneg N (Y y)]

theorem copy (h : P.Has s l Λ N A c) (p : 0 < s) (z : 0 ≤ Λ) (g) : P.Has s l Λ (perm g N) (perm g A) c := by
  obtain ⟨A', Y, f, n, h⟩ := h
  refine ⟨perm g A', _, V.field.perm_mem g f, n.copy g, h.mono fun y h => lt_of_le_of_lt ?_ h⟩
  simpa using mul_le_mul_of_nonneg_left (P.copy g p f n) z

theorem restrict (h : P.Has s l Λ N A c) (p : 0 < s) (l0 : 0 ≤ l) (z : 0 ≤ Λ) (m : V.const M) (le : M ≤ N) (b : M ⊓ A ≤ B) : P.Has s l Λ M B c := by
  obtain ⟨A', Y, f, n, h⟩ := h
  refine ⟨A' ⊓ M, _, Class.inf _ f (V.le m), n.inf (.const m), h.mono fun y h => lt_of_le_of_lt ?_ h⟩
  refine add_le_add_three ?_ (mul_le_mul_of_nonneg_left ?_ l0) (mul_le_mul_of_nonneg_left (defect_inf_const p f n m) z)
  · simpa using excess_mono₃ le (le_refl (Y y))
  · exact (excess_mono₃ le_rfl (by rwa [inf_comm])).trans (excess_inf_right_le A' A M)

end Has

theorem cost_sys_vanishing_bound_iff_has (p : 0 < s) (z : 0 ≤ Λ) : P.HasVanishingWithCodimCost s l Λ (sys N A) c ↔ P.Has s l Λ N A c := by
  refine ⟨fun ⟨N', A', e, h⟩ => ?_, fun h => ⟨N, A, rfl, h⟩⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  exact h.copy p z g

theorem not_vanishingCodimGe_iff : ¬P.VanishingCodimGe X s l Λ c ↔ ∃ Q, V.const Q ∧ Q ≠ ⊥ ∧ P.HasVanishingWithCodimCost s l Λ (X * sys Q ⊥) (c * (X.rank * rk Q)) := by
  have r {N A Q} (e : sys N A = X * sys Q ⊥) : exc N A = X.rank * rk Q := by simpa using congrArg Sys.rank e
  simp only [VanishingCodimGe, not_forall, ← Ultrafilter.eventually_not, not_le]
  exact ⟨fun ⟨Q, N, A, A', Y, q, z, e, f, n, h⟩ => ⟨Q, q, z, N, A, e, A', Y, f, n, r e ▸ h⟩,
    fun ⟨Q, q, z, N, A, e, A', Y, f, n, h⟩ => ⟨Q, N, A, A', Y, q, z, e, f, n, r e ▸ h⟩⟩

theorem VanishingCodimGe.mono (h : P.VanishingCodimGe X s l Λ c) (p : 0 < s) (o : s ≤ s') (a : l ≤ l') (z : 0 ≤ Λ) (b : Λ ≤ Λ') (le : c' ≤ c) : P.VanishingCodimGe X s' l' Λ' c' := by
  contrapose h
  obtain ⟨Q, q, n, N, A, e, h⟩ := not_vanishingCodimGe_iff.1 h
  exact not_vanishingCodimGe_iff.2 ⟨Q, q, n, N, A, e, h.mono p o a z b (mul_le_mul_of_nonneg_right le (mul_nonneg X.rank_nonneg (rk_nonneg Q)))⟩

theorem HasVanishingSubspace.not_vanishingCodimGe_of_lt (h : P.HasVanishingSubspace X s c ε) (x : X.Over V.const V.field) (z : 0 ≤ Λ) (lt : c + Λ * ε < c') : ¬P.VanishingCodimGe X s l Λ c' := by
  obtain ⟨Q, N, A, Y, q, n, e, y, -, d, h⟩ := h
  have o := e ▸ x.mul (Sys.over_const q n)
  intro k
  obtain ⟨y, h, k⟩ := (h.and (k Q N A A Y q n e (by simpa using o.kernel) y)).exists
  rw [excess_self₃] at k
  nlinarith [mul_le_mul_of_nonneg_left d z, show 0 < exc N A by simpa using o.pos]

theorem small_codim_of_not_vanishingCodimGe (h : ¬P.VanishingCodimGe X s l l c) (x : X.Over V.const V.field) (p : 0 < s) (z : 0 < l) (le : c ≤ l * ε) : P.HasVanishingSubspace X s c ε := by
  obtain ⟨Q, q, n, N, A, e, A', Y, f, y, h⟩ := not_vanishingCodimGe_iff.1 h
  have o := e ▸ x.mul (Sys.over_const q n)
  have r : exc N A = X.rank * rk Q := by simpa using congrArg Sys.rank e
  have new := y.inf (.const (show V.const N by simpa using o.source))
  rw [← r] at h
  refine ⟨Q, N, A, _, q, n, e, new, fun _ => inf_le_right, ?_, h.mono fun w h => ?_⟩
  · obtain ⟨w, h⟩ := h.exists
    refine (P.mono p le_rfl (by simpa using o.kernel) f new y (.of_forall fun _ => inf_le_left)).trans (le_of_mul_le_mul_left ?_ z)
    nlinarith [exc_nonneg N (Y w), exc_nonneg N A]
  · rw [Pi.inf_apply, excess_inf_self₂]
    linarith [mul_nonneg z.le (P.nonneg p f y), mul_nonneg z.le (exc_nonneg A' A)]

variable [Complete Ω]

theorem defect_multiple (p : 0 < s) (a : V.field A) (z : IsNew V.const Z) (m : V.const M) (b : V.field B) (oA : On S A) (oZ : ∀ y, On S (Z y))
    (oM : On Sᶜ M) (oB : On Sᶜ B) (cS : S.Countable) : P.defect s ((A ⊔ B) ⊓ M) (Z ⊓ fun _ => M) ≤ P.defect s A Z * exc M B := by
  obtain ⟨C, c, oC, i⟩ := V.polarised_const_rich.exists_isCompl_off (V.old (Class.sup _ (V.le m) b)) cS (Class.sup _ oM oB)
  have f : V.field (B ⊔ C) := Class.sup _ b (V.le c)
  have e : M ⊓ (B ⊔ C) = M ⊓ B := by
    have : (B ⊔ C) ⊓ (M ⊔ B) = B := by rw [sup_inf_assoc_of_le C le_sup_right, i.symm.inf_eq_bot, sup_bot_eq]
    conv_rhs => rw [← this]
    order
  have r : exc ⊤ (B ⊔ C) = exc M B := by
    rw [← excess_self_inf₃ M B, ← e, excess_self_inf₃, exc, exc, top_sup_eq, ← sup_assoc, i.sup_eq_top]
  have k : (A ⊔ (B ⊔ C)) ⊓ M = (A ⊔ B) ⊓ M := by
    have u := kernel_inf_sup (Class.top (On S)) oA oM (Class.sup _ oB oC)
    rw [e, ← kernel_inf_sup (Class.top (On S)) oA oM oB] at u
    simpa only [top_inf_eq, inf_comm M] using u
  rw [← r, ← k]
  exact (defect_inf_const p (Class.sup _ a f) z m).trans (P.multiple p a f z oA oZ (Class.sup _ oB oC))

theorem HasVanishingWithCodimCost.mul_const (h : P.HasVanishingWithCodimCost s l Λ X c) (p : 0 < s) (z : 0 ≤ Λ) (q : V.const Q) (n : Q ≠ ⊥) : P.HasVanishingWithCodimCost s l Λ (X * sys Q ⊥) (c * rk Q) := by
  obtain ⟨N, A, rfl, A', Y, f, y, h⟩ := h
  obtain ⟨T, t, oT⟩ := y.sites
  obtain ⟨S, cS, sub, oN, oA, oA'⟩ := Site.exists_large ((Site.eventually_subset t).and ((eventually_on N).and ((eventually_on A).and (eventually_on A'))))
  obtain ⟨g, o⟩ := exists_on_compl cS Q
  have oY y : On S (Y y) := On.mono (oT y) sub
  have q' := V.const.perm_mem g q
  refine ⟨N ⊓ perm g Q, A, ?_, A' ⊓ perm g Q, _, Class.inf _ f (V.le q'), y.inf (.const q'), h.mono fun x h => ?_⟩
  · rw [show sys Q ⊥ = sys (perm g Q) ⊥ from sys_eq_iff.2 ⟨g, rfl, by simp⟩, sys_mul oN oA o (Class.bot _), sup_bot_eq]
  · have d := defect_multiple p f y q' (Class.bot _) oA' oY o (Class.bot _) cS
    have r : rk (perm g Q) = rk Q := by simp
    rw [sup_bot_eq, excess_bot₂, r] at d
    have e : exc (N ⊓ perm g Q) (Y x ⊓ perm g Q) = exc N (Y x) * rk Q := by
      rw [inf_comm (Y x), excess_inf_right_of_le₂ inf_le_right, excess_inf_eq_mul_rk₂ oN (oY x) o, r]
    rw [Pi.inf_apply, e, excess_inf_eq_mul_rk₂ oA' oA o, r]
    nlinarith [mul_le_mul_of_nonneg_left d z, mul_lt_mul_of_pos_right h (rk_pos_of_ne n)]

theorem VanishingCodimGe.cost_not_vanishing_bound_sys_mul (d : P.VanishingCodimGe Y s l Λ c) (y : V.const Y.source) (p : 0 < s) (l0 : 0 ≤ l) (z : 0 ≤ Λ) (n : V.const N) (a : V.field A) :
    ¬P.HasVanishingWithCodimCost s l Λ (sys N A * Y) (c * (Y.rank * exc N A)) := by
  intro h
  obtain ⟨G, g, le, triv, -, r⟩ := V.polarised_const_rich.exists_compl_in (V.old a) n
  obtain ⟨M, B, S, oN, oA, oG, -, oM, oB, rfl⟩ := Y.exists_apart₄ N A G G
  rw [sys_mul oN oA oM oB, cost_sys_vanishing_bound_iff_has p z, ← r] at h
  have ne : G ≠ ⊥ := by rintro rfl; simpa [rk_bot] using h.pos p l0 z
  refine not_vanishingCodimGe_iff.2 ⟨G, g, ne, G ⊓ M, B, ?_, h.restrict p l0 z (Class.inf _ g (by simpa using y)) (by gcongr) ?_⟩ d
  · rw [mul_comm, sys_mul oG (Class.bot _) oM oB, bot_sup_eq]
  · rw [kernel_inf_sup oG oA oM oB, inf_comm G A, triv]; order

theorem VanishingCodimGe.mul (d : P.VanishingCodimGe Y s l Λ c) (y : V.const Y.source) (p : 0 < s) (l0 : 0 ≤ l) (z : 0 ≤ Λ) (x : X.Over V.const V.field) :
    P.VanishingCodimGe (Y * X) s l Λ c := by
  by_contra h
  obtain ⟨Q, q, n, h⟩ := not_vanishingCodimGe_iff.1 h
  have o := x.mul (Sys.over_const q n)
  obtain ⟨N, A, e⟩ := (X * sys Q ⊥).exists_rep
  have r : exc N A = X.rank * rk Q := by simpa using congrArg Sys.rank e
  rw [← e] at o
  refine d.cost_not_vanishing_bound_sys_mul (N := N) (A := A) y p l0 z (by simpa using o.source) (by simpa using o.kernel) ?_
  rw [e, r, mul_comm _ Y]
  simpa [mul_assoc] using h

end Points
end SteinbergRankThree.Hodge
