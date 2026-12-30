import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.ApproximateInclusions

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {α β ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {S T U : Set Site} {ε ε' : ℝ}
  {y : FinModule K α ι} {y' : FinModule K α κ} {y'' : FinModule K α μ} {Γ : K.Mod (ι ⊕ κ)} {Z : K.Sub Unit}

theorem map_inf_spectator (f : Mat ι κ) (Y : K.Mod ι) (a : Apart (sub Z) Y := by sites) : (Y ⊓ (sub Z).pow ι).map f = Y.map f ⊓ (sub Z).pow κ := by
  rw [← lat_smul, ← lat_smul, smul_map f]

theorem relImage_inf_spectator (Γ : K.Mod (ι ⊕ κ)) (Y : K.Mod ι) (a : Apart (sub Z) Γ := by sites) (b : Apart (sub Z) Y := by sites) :
    (Γ ⊓ (sub Z).pow _).relImage Y = Γ.relImage Y ⊓ (sub Z).pow κ := by rw [relImage, ← inf_assoc, map_inf_spectator _ _, relImage]

theorem relSymm_inf_pow {L : Lin} (Γ : L.Sub (ι ⊕ κ)) (Z : L.Sub Unit) : (Γ ⊓ Z.pow _).relSymm = Γ.relSymm ⊓ Z.pow _ :=
  rel_ext fun x y => by simp only [rel_relSymm, rel_inf]; simp [Lin.Sub.Rel, and_comm]

namespace FinModule

theorem Lies.mono (h : y.Lies S) (l : S ⊆ T) : y.Lies T := ⟨ValuedField.Lies.mono h.1 l, fun i => ValuedField.Lies.mono (h.2 i) l⟩
theorem Lies.times (h : y.Lies S) (z : On S Z) : (y.times Z).Lies S := ⟨by rw [times_lattice]; sites [h.1], h.2⟩

theorem Lies.exists_countable [Countable α] (h : y.Lies S) : ∃ T ⊆ S, T.Countable ∧ y.Lies T :=
  let ⟨T, l, c, o⟩ := ValuedField.Lies.exists_countable_family (X := fun i : Option α => i.elim y.lattice y.rel) (S := S) (Option.rec h.1 h.2)
  ⟨T, l, c, o none, fun i => o (some i)⟩

theorem exists_lies [Countable α] (y : FinModule K α ι) : ∃ T : Set Site, T.Countable ∧ y.Lies T :=
  (Lies.exists_countable (y := y) ⟨lies_univ _, fun _ => lies_univ _⟩).imp fun _ h => h.2

@[simp] theorem times_top : y.times ⊤ = y := by cases y; simp [times]

theorem times_times {Z' : K.Sub Unit} (i : Indep Z Z' := by sites) : (y.times Z).times Z' = y.times (Z ⊓ Z') := by
  simp only [times, mk.injEq, true_and]
  exact ⟨by ext; simp [forall_and, and_assoc], by rw [i.rk_inf]; ring⟩

namespace Matches
variable (h : Matches ε y y' Γ)
include h

theorem mono (l : ε ≤ ε') : Matches ε' y y' Γ := ⟨h.le, h.fst.mono, h.snd.mono, fun i => (h.image i).mono, fun i => (h.preimage i).mono⟩

theorem symm : Matches ε y' y Γ.relSymm where
  le := rel_le_iff.2 fun _ _ m => rel_prod.2 (rel_prod.1 (h.le (rel_relSymm.1 m))).symm
  fst := by simpa only [← relImage_top, ← relPreimage_top, relPreimage_relSymm] using h.snd
  snd := by simpa only [← relImage_top, ← relPreimage_top, relImage_relSymm] using h.fst
  image := by simpa using h.preimage
  preimage := by simpa using h.image

theorem relImage_le (Y) : Γ.relImage Y ≤ y'.lattice := fun _ m => let ⟨_, _, r⟩ := mem_relImage.1 m; (rel_prod.1 (h.le r)).2
theorem relPreimage_le (Y) : Γ.relPreimage Y ≤ y.lattice := by simpa using h.symm.relImage_le Y

theorem relImage_inf (Y) : Γ.relImage (y.lattice ⊓ Y) = Γ.relImage Y := le_antisymm (relImage_mono le_rfl inf_le_right) fun _ m =>
  let ⟨x, m, r⟩ := mem_relImage.1 m; mem_relImage.2 ⟨x, ⟨(rel_prod.1 (h.le r)).1, m⟩, r⟩

theorem onto : LenLe ε y'.lattice (Γ.relImage y.lattice) := by rw [← inf_top_eq y.lattice, h.relImage_inf, relImage_top]; exact h.snd

theorem trans {Δ} (k : Matches ε' y' y'' Δ) : Matches (ε + ε') y y'' (Δ.relComp Γ) where
  le := rel_le_iff.2 fun _ _ m => let ⟨_, a, b⟩ := rel_relComp.1 m; rel_prod.2 ⟨(rel_prod.1 (h.le a)).1, (rel_prod.1 (k.le b)).2⟩
  fst := (h.symm.onto.trans (k.fst.relImage _)).trans_le (by simp [← relPreimage_top])
  snd := ((k.onto.trans (h.snd.relImage _)).trans_le (by simp [← relImage_top])).mono
  image i := by rw [relImage_relComp]; exact ((h.image i).relImage _).trans (k.image i)
  preimage i := by rw [relPreimage_relComp]; exact (((k.preimage i).relPreimage _).trans (h.preimage i)).mono

theorem times (a : y.Lies S) (b : y'.Lies S) (g : ValuedField.Lies S Γ) (z : On Sᶜ Z) :
    Matches (rk Z * ε) (y.times Z) (y'.times Z) (Γ ⊓ (sub Z).pow _) where
  le := rel_le_iff.2 fun _ _ m => have n := rel_prod.1 (h.le m.1)
    rel_prod.2 ⟨⟨n.1, mem_pow.2 fun i => mem_pow.1 m.2 (.inl i)⟩, n.2, mem_pow.2 fun i => mem_pow.1 m.2 (.inr i)⟩
  fst := by rw [map_inf_spectator _ _]; exact h.fst.lenLe_inf_pow a.1 (by sites) z
  snd := by rw [map_inf_spectator _ _]; exact h.snd.lenLe_inf_pow b.1 (by sites) z
  image i := by
    have := a.2 i
    rw [times_rel, times_rel, relImage_inf_spectator _ _]; exact ((h.image i).lenLe_inf_pow (by sites) (b.2 i) z).trans_le inf_le_left
  preimage i := by
    have := b.2 i
    have := (ValuedField.Lies S).relSymm g
    rw [times_rel, times_rel, ← relImage_relSymm, relSymm_inf_pow, relImage_inf_spectator _ _]
    exact ((h.symm.image i).lenLe_inf_pow (by sites) (a.2 i) z).trans_le inf_le_left

theorem alike (t : ValuedField.Lies Tᶜ Γ) (p : 0 < y.unit) (u : y.unit = y'.unit) (l : ε ≤ ε' * y.unit) : Alike T ε' y y' :=
  ⟨.univ, ⊤, ⊤, Γ, by simp, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, Class.top _, Class.top _, t, by simpa, by rw [u], by simpa using h.mono l⟩

end Matches

theorem matches_of_near {y' : FinModule K α ι} (a : LenLe ε y.lattice y'.lattice) (b : LenLe ε y'.lattice y.lattice)
    (c : ∀ i, LenLe ε (y.lattice ⊓ y.rel i) (y'.rel i)) (d : ∀ i, LenLe ε (y'.lattice ⊓ y'.rel i) (y.rel i)) :
    Matches ε y y' (relOfMat 1 ⊓ y.lattice.prod y'.lattice) where
  le := inf_le_right
  fst := a.inf_self.trans_le fun x m => mem_map_fst.2 ⟨x, by simpa using m⟩
  snd := b.inf_self.trans_le fun x m => mem_map_snd.2 ⟨x, by simpa [and_comm] using m⟩
  image i := (c i).of_le_left fun x m => by simp at m ⊢; tauto
  preimage i := (d i).of_le_left fun x m => by simp at m ⊢; tauto

namespace Alike
variable (h : Alike T ε y y')
include h

theorem mono (l : ε ≤ ε') : Alike T ε' y y' :=
  let ⟨S, Z, Z', Γ, t, a, b, z, z', g, p, e, m⟩ := h; ⟨S, Z, Z', Γ, t, a, b, z, z', g, p, e, m.mono (by gcongr)⟩

theorem subset (l : U ⊆ T) : Alike U ε y y' :=
  let ⟨S, Z, Z', Γ, t, a, b, z, z', g, m⟩ := h; ⟨S, Z, Z', Γ, l.trans t, a, b, z, z', by sites, m⟩

theorem symm : Alike T ε y' y :=
  let ⟨S, Z, Z', Γ, t, a, b, z, z', g, p, e, m⟩ := h; ⟨S, Z', Z, _, t, b, a, z', z, Class.relSymm _ g, e ▸ p, e.symm, e ▸ m.symm⟩

theorem comp (f : β → α) : Alike T ε ⟨y.lattice, y.rel ∘ f, y.unit⟩ ⟨y'.lattice, y'.rel ∘ f, y'.unit⟩ :=
  let ⟨S, Z, Z', Γ, t, a, b, z, z', g, p, e, m⟩ := h
  ⟨S, Z, Z', Γ, t, ⟨a.1, fun _ => a.2 _⟩, ⟨b.1, fun _ => b.2 _⟩, z, z', g, p, e, m.le, m.fst, m.snd, fun _ => m.image _, fun _ => m.preimage _⟩

theorem fresh [Countable α] (cT : T.Countable) (cU : U.Countable) (a : y.Lies S) (b : y'.Lies S) :
    ∃ (Z Z' : K.Sub Unit) (Γ : K.Mod (ι ⊕ κ)), On Uᶜ Z ∧ On Uᶜ Z' ∧ ValuedField.Lies Tᶜ Γ ∧ ValuedField.Lies (S ∪ Uᶜ) Γ ∧
      0 < rk Z * y.unit ∧ rk Z * y.unit = rk Z' * y'.unit ∧ Matches (ε * (rk Z * y.unit)) (y.times Z) (y'.times Z') Γ := by
  obtain ⟨R, Z, Z', Γ, t, a', b', z, z', o, p, e, m⟩ := h
  obtain ⟨A, la, ca, a⟩ := Lies.exists_countable (y := y) ⟨ValuedField.Lies.inter a.1 a'.1, fun i => ValuedField.Lies.inter (a.2 i) (a'.2 i)⟩
  obtain ⟨B, lb, cb, b⟩ := Lies.exists_countable (y := y') ⟨ValuedField.Lies.inter b.1 b'.1, fun i => ValuedField.Lies.inter (b.2 i) (b'.2 i)⟩
  obtain ⟨Q, cQ, d, q⟩ := exists_lies_union (A ∪ B) (Γ.prod ((sub Z).prod (sub Z')))
  obtain ⟨g, f, n⟩ := exists_perm_disjoint (A := (U ∪ T) \ (A ∪ B)) (ca.union cb) cQ ((cU.union cT).mono Set.sdiff_subset) Set.disjoint_sdiff_left
  have k {ν : Type} [Finite ν] {X : K.Mod ν} {V : Set Site} (x : ValuedField.Lies ((A ∪ B) ∩ V ∪ Q) X) :
      ValuedField.Lies ((A ∪ B) ∩ V ∪ (U ∪ T)ᶜ) (move g X) := ValuedField.Lies.mono (ValuedField.Lies.copy x fun s h => f s h.1) <|
    Set.union_subset_union_right _ fun s ⟨r, m, e⟩ u => n.le_bot ⟨⟨u, fun v => d.le_bot ⟨v, g.injective (e.trans (f s v).symm) ▸ m⟩⟩, r, m, e⟩
  have ⟨q, q'⟩ := ValuedField.Lies.summands q
  have ⟨q₁, q₂⟩ := ValuedField.Lies.summands q'
  have k₁ := k (X := sub Z) (V := ∅) (by sites)
  have k₂ := k (X := sub Z') (V := ∅) (by sites)
  have k₃ := k (X := Γ) (V := Tᶜ) (by sites)
  rw [move_sub, lies_sub] at k₁ k₂
  have fa {X : K.Mod ι} (x : ValuedField.Lies A X) := ValuedField.Lies.fixed x fun s h => f s (.inl h)
  have fb {X : K.Mod κ} (x : ValuedField.Lies B X) := ValuedField.Lies.fixed x fun s h => f s (.inr h)
  refine ⟨perm g Z, perm g Z', move g Γ, On.mono k₁ (by simp), On.mono k₂ (by simp), ValuedField.Lies.mono k₃ (by grind), ValuedField.Lies.mono k₃ (by grind),
    by simpa, by simpa using e, ?_, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · simpa [fa a.1, fb b.1] using (move g).mono m.le
  · simpa [fa a.1] using m.fst.move g
  · simpa [fb b.1] using m.snd.move g
  · simpa [fa (a.2 i), fb (b.2 i)] using (m.image i).move g
  · simpa [fa (a.2 i), fb (b.2 i)] using (m.preimage i).move g

theorem trans [Countable α] (k : Alike T ε' y' y'') (cT : T.Countable) : Alike T (ε + ε') y y'' := by
  obtain ⟨S, cS, t, a, b, c⟩ : ∃ S : Set Site, S.Countable ∧ T ⊆ S ∧ y.Lies S ∧ y'.Lies S ∧ y''.Lies S := by
    obtain ⟨⟨A, p, a⟩, ⟨B, q, b⟩, C, r, c⟩ := And.intro y.exists_lies (And.intro y'.exists_lies y''.exists_lies)
    exact ⟨T ∪ A ∪ B ∪ C, ((cT.union p).union q).union r, by grind, a.mono (by grind), b.mono (by grind), c.mono (by grind)⟩
  obtain ⟨Z₁, Z₂, Γ, z₁, z₂, g, -, p, e, m⟩ := h.fresh cT cS a b
  obtain ⟨Q, cQ, d, q⟩ := exists_lies_union S (Γ.prod ((sub Z₁).prod (sub Z₂)))
  obtain ⟨Z₃, Z₄, Δ, z₃, z₄, g', o, p', e', m'⟩ := k.fresh cT (cS.union cQ) b c
  have ⟨q, q'⟩ := ValuedField.Lies.summands q
  have ⟨q₁, q₂⟩ := ValuedField.Lies.summands q'
  rw [lies_sub] at q₁ q₂
  have l : S ⊆ S ∪ Q := by simp
  have l' : S ⊆ Qᶜ := by sites
  have m₁ := m.times ((a.mono l).times q₁) ((b.mono l).times q₂) q z₃
  have m₂ := m'.times (Z := Z₂) ((b.mono l').times (by sites)) ((c.mono l').times (by sites)) (by sites) (by sites)
  rw [times_times, times_times] at m₁ m₂
  rw [inf_comm Z₃] at m₂
  have r₁ : rk (Z₁ ⊓ Z₃) = rk Z₁ * rk Z₃ := Indep.rk_inf (by sites)
  have r₂ : rk (Z₄ ⊓ Z₂) = rk Z₄ * rk Z₂ := Indep.rk_inf (by sites)
  have : 0 < rk Z₃ := (rk_nonneg _).lt_of_ne' fun z => by simp [z] at p'
  refine ⟨S, Z₁ ⊓ Z₃, Z₄ ⊓ Z₂, _, t, a, c, by sites, by sites, Class.relComp _ ?_ ?_, by rw [r₁]; nlinarith, ?_, (m₁.trans m₂).mono ?_⟩
  · sites
  · sites
  · rw [r₁, r₂]; linear_combination rk Z₃ * e + rk Z₂ * e'
  · rw [r₁]; linear_combination -ε' * rk Z₃ * e

end Alike
end FinModule
end RankTwoForms.Heights
