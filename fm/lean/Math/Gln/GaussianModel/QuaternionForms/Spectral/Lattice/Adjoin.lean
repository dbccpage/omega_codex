import Gln.GaussianModel.QuaternionForms.Rings.Action.CommutingActions

namespace QuaternionForms.Act
open GaussianFoundations.Laurent Set Function

variable {R B ι : Type} [NRing R] [Ring B] [MulSemiringAction 𝔖 B] {ρ : Act R B} {f : Frame} {a b : ι → R} {d e : B} {g : 𝔖}

structure MadeFrom (ρ : Act R B) (f : Frame) (a : ι → R) (d : B) : Prop where
  lies : Lies (range f) ρ
  away : a ⫫ f
  left : ρ 1 * d = d
  fixed (g : 𝔖) : g • f = f → g • a = a → g • d = d
  commute (t) : Commute t (ρ 1) → (∀ i, Commute t (ρ (a i))) → Commute t d

theorem fixed_of_frame (l : Lies (range f) ρ) (k : g • f = f) : g • ρ = ρ := l.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 k))

namespace MadeFrom

theorem commute_one (h : ρ.MadeFrom f a d) : Commute (ρ 1) d := h.commute _ (.refl _) fun _ => by simp [commute_iff_eq]

theorem smul (h : ρ.MadeFrom f a d) (k : g • f = f) : ρ.MadeFrom f (g • a) (g • d) := by
  have k' := inv_smul_eq_iff.2 k.symm
  have c {t x} (c : Commute t (ρ (g • x))) : Commute (g⁻¹ • t) (ρ x) := by
    simpa [smul_eq_iff.1 (fixed_of_frame h.lies k)] using c.map (MulSemiringAction.toRingHom 𝔖 B g⁻¹)
  refine ⟨h.lies, k ▸ h.away.smul g, ?_, fun t p q => ?_, fun t p q => ?_⟩
  · simpa [← smul_eq_iff.1 (fixed_of_frame h.lies k)] using congrArg (g • ·) h.left
  · simpa [mul_smul, inv_smul_eq_iff] using h.fixed (g⁻¹ * t * g) (by simp [mul_smul, k, p, k']) (by simp [mul_smul, q])
  · simpa using (h.commute _ (c (by simpa using p)) fun i => c (q i)).map (MulSemiringAction.toRingHom 𝔖 B g)

theorem commute_of_lies [Countable ι] (h : ρ.MadeFrom f a d) (k : ρ.MadeFrom f b e) {S} (m : Lies (range f ∪ S) d) (n : Lies (range f ∪ Sᶜ) e) :
    Commute d e := by
  obtain ⟨T, t, c, n⟩ := n.exists_countable
  obtain ⟨g, i, u⟩ := Lies.exists_copy (T := T \ range f) (lies_pair (f.lies.mono (by grind)) (m.mono (by grind (ematch := 9)))) (c.mono (by grind)) (Nominal.lies a)
  replace h : ρ.MadeFrom f (g • a) d := (show g • d = d from (Prod.mk.inj i).2) ▸ h.smul (Prod.mk.inj i).1
  obtain ⟨g', j, w⟩ := ((lies_pair (f.lies.mono subset_union_left) (n.mono subset_union_right)).apart
    (u.inter (apart_frame_iff.1 h.away)) (by grind)).exists_copy b
  replace k : ρ.MadeFrom f (g' • b) e := (show g' • e = e from (Prod.mk.inj j).2) ▸ k.smul (Prod.mk.inj j).1
  exact k.commute _ h.commute_one.symm fun j => .symm <| h.commute _ (by simp [commute_iff_eq]) fun i => ((w.apply j).symm.apply i).symm.comm.map ρ

end MadeFrom

theorem exists_adjoin [Nominal B] [Countable ι] [Inhabited ι] (ρ : Act R B) (p : a ⫫ ρ) (left : ρ 1 * d = d)
    (fixed : ∀ g : 𝔖, g • ρ = ρ → g • a = a → g • d = d) (commute : ∀ t, Commute t (ρ 1) → (∀ i, Commute t (ρ (a i))) → Commute t d) :
    ∃ (Q : Type) (_ : NRing Q) (χ : Act Q B) (φ : R →ᵣ Q) (q : Q), Injective χ ∧ (χ.comp φ.toAct).Agrees ρ ∧ a ⫫ χ ∧ q ⫫ χ ∧ χ q = d := by
  obtain ⟨f, w, l⟩ := p.symm.exists_frame
  have h : ρ.MadeFrom f a d := ⟨l, w.symm, left, fun g k => fixed g (fixed_of_frame l k), commute⟩
  have m (x) (p : x ⫫ f) : ∃ a : ι → R, ρ.MadeFrom f a (ρ x) := ⟨fun _ => x, l, pi_apart_frame.2 fun _ => p, by simp,
    fun g k e => (smul_eq_iff.1 (fixed_of_frame l k) x).symm.trans (congrArg ρ (congrFun e default)), fun _ _ c => c default⟩
  obtain ⟨H, rfl, o, s⟩ : ∃ H : Family B, H.f = f ∧ ρ 1 = H.e ∧ ∀ d, (∃ a : ι → R, ρ.MadeFrom f a d) → d ∈ H.s :=
    ⟨⟨f, {d | ∃ a : ι → R, ρ.MadeFrom f a d}, ρ 1, by lies_on, m 1 one_apart, fun _ ⟨_, h⟩ => ⟨h.left, h.commute_one.symm.trans h.left⟩,
      fun _ k _ ⟨_, h⟩ => ⟨_, h.smul k⟩, fun _ _ ⟨_, h⟩ _ ⟨_, k⟩ => h.commute_of_lies k⟩, rfl, rfl, fun _ => id⟩
  obtain ⟨χ, p, j, -, fix, out, c⟩ := H.exists_act w
  replace fix : ∀ s ∈ range H.f, j s = s := forall_mem_range.2 fix
  obtain ⟨φ, e⟩ : ∃ φ : R →ᵣ H.Hull, (χ.comp φ.toAct).Agrees ρ := by
    choose F k using fun a : R => H.exists_val (s _ (m (moveHom H.out a) (apart_frame_iff.2 (by simpa [H.range_out] using lies_move H.out (Nominal.lies a)))))
    refine ⟨⟨.mk' ⟨⟨F, H.injective (by rw [k, _root_.map_one, o]; rfl)⟩, fun _ _ => H.injective (by simp [-moveHom_apply, k])⟩
      fun _ _ => H.injective (by simp [-moveHom_apply, k]), fun g a => H.injective ?_⟩, agrees_of_apart p fun a d => (c (F a)).trans ?_⟩
    · change H.val (F _) = H.val (g • F _)
      rw [H.val_smul, k, k, ← smul_eq_iff.1 (l.fixed (by simp))]; exact congrArg ρ (move_smul _ (by simp) a)
    · rw [k, ← map_move₂ j (fun (ρ : Act R B) a => ρ a) (by simp), move_eq_self j l fix, moveHom_apply, move_move, move_eq_self (H.out.trans j) (apart_frame_iff.1 d) out]
  obtain ⟨g, k, u⟩ := h.away.exists_away (p, χ)
  rw [apart_prod] at u
  suffices ∃ q, q ⫫ χ ∧ χ q = g • d by
    obtain ⟨q, x, y⟩ := this
    exact ⟨_, _, g⁻¹ • χ, φ, g⁻¹ • q, fun _ _ e => by simpa only [smul_apply, c, smul_left_cancel_iff, (move_injective j).eq_iff, H.injective.eq_iff] using e,
      by simpa [inv_smul_eq_iff.2 (fixed_of_frame l k).symm] using e.smul g⁻¹, by simpa using u.2.smul g⁻¹, x.smul _, by simp [y]⟩
  replace h := h.smul k
  generalize g • a = a, g • d = d at h u ⊢
  obtain ⟨g, k, e⟩ : ∃ g : 𝔖, g • H.f = H.f ∧ g • a = move H.out a := by
    obtain ⟨g, e⟩ := exists_move_eq H.out a
    simpa [e, and_comm] using h.away.exists_glue (g := g) (h := 1) (by simpa [apart_frame_iff, H.range_out, e] using lies_move H.out (Nominal.lies a))
  obtain ⟨q, i⟩ := H.exists_val (s _ ⟨_, h.smul k⟩)
  refine ⟨q, u.2.of fun t r => H.injective ?_, ?_⟩
  · rw [H.val_smul, i, (h.smul k).fixed _ (H.twist_smul t)]; rw [e, ← move_smul (g := t) _ (by simp), r]
  obtain ⟨t, r⟩ := exists_move_eq j (H.f, g • a, g • d)
  simp only [move_pair, Prod.smul_mk, Prod.mk.injEq] at r
  rw [c, i, r.2.2, smul_smul, h.fixed]
  · rw [mul_smul, k, ← r.1, move_eq_self j H.f.lies fix]
  · rw [mul_smul, ← r.2.1, e, move_move, move_eq_self (H.out.trans j) (apart_frame_iff.1 u.1) out]

end QuaternionForms.Act
