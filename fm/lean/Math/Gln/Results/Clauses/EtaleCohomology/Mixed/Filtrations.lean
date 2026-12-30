import Gln.Results.Clauses.EtaleCohomology.Mixed.AlgebraicSteps

set_option autoImplicit false

noncomputable section

open Function

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Filt

variable {G K : Type} [Field K] {A B C T : OperatorSpace G K} {P : ℤ → OperatorSpace G K → Prop}

theorem factor {S X Y : Type} [AddCommGroup S] [Module K S] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (a : S →ₗ[K] X) (b : S →ₗ[K] Y) (h : ∀ s, b s = 0 → a s = 0) : ∃ p : Y →ₗ[K] X, ∀ s, p (b s) = a s := by
  obtain ⟨r, hr⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  obtain ⟨p, hp⟩ := LinearMap.exists_extend (a ∘ₗ r)
  refine ⟨p, fun s => ?_⟩
  have h1 : p (b s) = a (r ⟨b s, s, rfl⟩) := LinearMap.congr_fun hp ⟨b s, s, rfl⟩
  have h2 : b (r ⟨b s, s, rfl⟩) = b s := congrArg Subtype.val (LinearMap.congr_fun hr ⟨b s, s, rfl⟩)
  rw [h1, ← sub_eq_zero, ← map_sub]
  exact h _ (by rw [map_sub, h2, sub_self])

theorem ofRel {S : Type} [AddCommGroup S] [Module K S] (a : S →ₗ[K] A.V) (b : S →ₗ[K] B.V) (ha : Surjective a)
    (h : ∀ s, b s = 0 → a s = 0) (hg : ∀ g s, ∃ t, a t = A.act g (a s) ∧ b t = B.act g (b s)) : A.IsSubquotient B := by
  obtain ⟨p, hp⟩ := factor a b h
  refine ⟨LinearMap.range b, _, p, eq_top_iff.2 fun x _ => ?_, rfl, ?_⟩
  · obtain ⟨s, rfl⟩ := ha x
    exact ⟨b s, ⟨s, rfl⟩, hp s⟩
  · rintro g _ ⟨s, rfl⟩
    obtain ⟨t, h1, h2⟩ := hg g s
    exact ⟨⟨t, h2⟩, by rw [← h2, hp, hp, h1]⟩

theorem graded (W W' : Submodule K A.V) (h : W' ≤ W) (hW : ∀ g, ∀ x ∈ W, A.act g x ∈ W) (hW' : ∀ g, ∀ x ∈ W', A.act g x ∈ W') :
    ∃ T, A.IsQuotient T W W' := by
  obtain ⟨p, hp⟩ := LinearMap.exists_extend (W'.comap W.subtype).mkQ
  have hp' : ∀ x (hx : x ∈ W), p x = (W'.comap W.subtype).mkQ ⟨x, hx⟩ := fun x hx => LinearMap.congr_fun hp ⟨x, hx⟩
  refine ⟨⟨.of K (W ⧸ W'.comap W.subtype), fun g => Submodule.mapQ _ _ ((A.act g).restrict (hW g)) fun x hx => hW' g _ hx⟩,
    p, eq_top_iff.2 fun y _ => ?_, ?_, fun g x hx => ⟨hW g x hx, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := (W'.comap W.subtype).mkQ_surjective y
    exact ⟨x, x.2, hp' _ x.2⟩
  · ext x
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : p x = 0 := h2
      rw [hp' x h1] at h3
      exact (Submodule.Quotient.mk_eq_zero (W'.comap W.subtype)).1 h3
    · intro hx
      refine ⟨h hx, ?_⟩
      change p x = 0
      rw [hp' x (h hx)]
      exact (Submodule.Quotient.mk_eq_zero _).2 hx
  · exact (hp' _ (hW g x hx)).trans (Eq.trans rfl (congrArg
      (Submodule.mapQ (W'.comap W.subtype) (W'.comap W.subtype) ((A.act g).restrict (hW g)) fun x hx => hW' g _ hx) (hp' x hx).symm))

theorem step (U : Submodule K B.V) (p : B.V →ₗ[K] A.V) (hU : ∀ g, ∀ x ∈ U, B.act g x ∈ U ∧ p (B.act g x) = A.act g (p x))
    {F F' : Submodule K B.V} (h : B.IsQuotient T F F') :
    ∃ T', A.IsQuotient T' ((U ⊓ F).map p) ((U ⊓ F').map p) ∧ T'.IsSubquotient T := by
  obtain ⟨q, -, rfl, hq⟩ := h
  obtain ⟨T', r, h1, h2, h3⟩ := graded ((U ⊓ F).map p) ((U ⊓ (F ⊓ LinearMap.ker q)).map p)
    (Submodule.map_mono (inf_le_inf_left _ inf_le_left))
    (by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨(hU g x hx.1).1, (hq g x hx.2).1⟩, (hU g x hx.1).2⟩)
    (by
      rintro g _ ⟨x, hx, rfl⟩
      refine ⟨_, ⟨(hU g x hx.1).1, (hq g x hx.2.1).1, ?_⟩, (hU g x hx.1).2⟩
      have h0 : q x = 0 := hx.2.2
      change q _ = 0
      rw [(hq g x hx.2.1).2, h0, map_zero])
  refine ⟨T', ⟨r, h1, h2, h3⟩, ofRel (r ∘ₗ p ∘ₗ (U ⊓ F).subtype) (q ∘ₗ (U ⊓ F).subtype) (fun y => ?_) (fun s hs => ?_) fun g s => ?_⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := h1.ge (Submodule.mem_top (x := y))
    exact ⟨⟨x, hx⟩, rfl⟩
  · exact (h2.ge (⟨s.1, ⟨s.2.1, s.2.2, hs⟩, rfl⟩ : p s.1 ∈ (U ⊓ (F ⊓ LinearMap.ker q)).map p)).2
  · refine ⟨⟨B.act g s.1, (hU g _ s.2.1).1, (hq g _ s.2.2).1⟩, ?_, (hq g _ s.2.2).2⟩
    change r (p (B.act g s.1)) = T'.act g (r (p s.1))
    rw [(hU g _ s.2.1).2]
    exact (h3 g _ ⟨s.1, s.2, rfl⟩).2

theorem mono {W : ℤ → Submodule K A.V} (h : A.IsFiltration P W) : Monotone W :=
  monotone_int_of_le_succ fun w => by
    obtain ⟨T, ⟨p, -, h2, -⟩, -⟩ := h.2.2 (w + 1)
    rw [add_sub_cancel_right] at h2
    exact h2.ge.trans inf_le_left

theorem ext (hP : IsClass P) {b : ℤ} (φ : A.V →ₗ[K] B.V) (ψ : B.V →ₗ[K] C.V) (hφ : A.IsMap B φ) (hψ : B.IsMap C ψ) (he : Exact φ ψ)
    (hA : IsMixed P (b - 1) A) (hC : P b C) : IsMixed P b B := by
  obtain ⟨F, hF, hb⟩ := hA
  obtain ⟨a, ha⟩ := hF.1
  refine ⟨fun w => if w < b then (⊤ ⊓ F w).map φ else ⊤, ⟨⟨min a (b - 1), ?_⟩, ⟨b, ite_eq_right (lt_irrefl b)⟩, fun w => ?_⟩, ite_eq_right (lt_irrefl b)⟩
  · have h0 : F (min a (b - 1)) = ⊥ := le_bot_iff.1 ((mono hF (min_le_left _ _)).trans ha.le)
    have h1 : min a (b - 1) < b := by omega
    simp only [ite_eq_left h1, h0, inf_bot_eq, Submodule.map_bot]
  · rcases lt_trichotomy w b with h | rfl | h
    · obtain ⟨T, h1, h2⟩ := hF.2.2 w
      obtain ⟨T', h3, h4⟩ := step ⊤ φ (fun g x _ => ⟨trivial, hφ g x⟩) h1
      have h5 : w - 1 < b := by omega
      simp only [ite_eq_left h, ite_eq_left h5]
      exact ⟨T', h3, hP.sq h4 h2⟩
    · have h5 : w - 1 < w := by omega
      simp only [ite_eq_right (lt_irrefl w), ite_eq_left h5, hb]
      obtain ⟨T, r, h1, h2, h3⟩ := graded (A := B) ⊤ ((⊤ ⊓ ⊤ : Submodule K A.V).map φ) le_top (fun _ _ _ => trivial) (by
        rintro g _ ⟨x, -, rfl⟩
        exact ⟨_, ⟨trivial, trivial⟩, hφ g x⟩)
      refine ⟨T, ⟨r, h1, h2, h3⟩, hP.sq (ofRel r ψ (fun y => ?_) (fun s hs => ?_) fun g s => ⟨_, (h3 g s trivial).2, hψ g s⟩) hC⟩
      · obtain ⟨x, -, hx⟩ := h1.ge (Submodule.mem_top (x := y))
        exact ⟨x, hx⟩
      · obtain ⟨x, rfl⟩ := (he s).1 hs
        exact (h2.ge (⟨x, ⟨trivial, trivial⟩, rfl⟩ : φ x ∈ (⊤ ⊓ ⊤ : Submodule K A.V).map φ)).2
    · have h4 : ¬ w < b := by omega
      have h5 : ¬ w - 1 < b := by omega
      simp only [ite_eq_right h4, ite_eq_right h5]
      obtain ⟨T, r, h1, h2, h3⟩ := graded (A := B) ⊤ ⊤ le_top (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      refine ⟨T, ⟨r, h1, h2, h3⟩, hP.zero (subsingleton_of_forall_eq 0 fun y => ?_)⟩
      obtain ⟨x, -, rfl⟩ := h1.ge (Submodule.mem_top (x := y))
      exact (h2.ge (Submodule.mem_top (x := x))).2

theorem finite (hP : IsClass P) {b : ℤ} (hA : IsMixed P b A) : Module.Finite K A.V := by
  obtain ⟨F, hF, hb⟩ := hA
  obtain ⟨a, ha⟩ := hF.1
  have key : ∀ n : ℕ, (F (a + n)).FG := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero, ha]; exact Submodule.fg_bot
    | succ n ih =>
      obtain ⟨T, ⟨p, h1, h2, -⟩, h3⟩ := hF.2.2 (a + (n + 1 : ℕ))
      refine Submodule.fg_of_fg_map_of_fg_inf_ker p ?_ ?_
      · rw [h1]; exact (hP.finite h3).1
      · rw [h2, show a + ((n + 1 : ℕ) : ℤ) - 1 = a + n by omega]; exact ih
  have h : F (a + ((b - a).toNat : ℕ)) = ⊤ := top_le_iff.1 (hb.ge.trans (mono hF (by omega)))
  exact ⟨h ▸ key _⟩

end Filt

theorem filt : St_Filt where
  inj φ h hi := Filt.ofRel LinearMap.id φ surjective_id (fun s hs => hi (hs.trans (map_zero φ).symm)) fun g s => ⟨_, rfl, h g s⟩
  surj φ h hs := Filt.ofRel φ LinearMap.id hs (fun s hs => (congrArg φ hs).trans (map_zero φ)) fun g s => ⟨_, h g s, rfl⟩
  trans := by
    rintro G K _ A B C ⟨U, -, p, h1, -, h2⟩ ⟨V, -, q, h3, -, h4⟩
    refine ⟨V ⊓ U.comap q, _, p ∘ₗ q, eq_top_iff.2 fun a _ => ?_, rfl, fun g x hx => ⟨⟨(h4 g x hx.1).1, ?_⟩, ?_⟩⟩
    · obtain ⟨y, hy, rfl⟩ := h1.ge (Submodule.mem_top (x := a))
      obtain ⟨x, hx, rfl⟩ := h3.ge (Submodule.mem_top (x := y))
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
    · change q _ ∈ U
      rw [(h4 g x hx.1).2]
      exact (h2 g _ hx.2).1
    · change p (q _) = A.act g (p (q x))
      rw [(h4 g x hx.1).2]
      exact (h2 g _ hx.2).2
  graded := Filt.graded
  sq := by
    rintro G K _ P hP b A B ⟨U, -, p, h1, -, h2⟩ ⟨F, ⟨⟨a, ha⟩, -, hF⟩, hb⟩
    have ht : (U ⊓ F b).map p = ⊤ := by rw [hb, inf_top_eq, h1]
    refine ⟨fun w => (U ⊓ F w).map p, ⟨⟨a, ?_⟩, ⟨b, ht⟩, fun w => ?_⟩, ht⟩
    · simp only [ha, inf_bot_eq, Submodule.map_bot]
    · obtain ⟨T, h3, h4⟩ := hF w
      obtain ⟨T', h5, h6⟩ := Filt.step U p h2 h3
      exact ⟨T', h5, hP.sq h6 h4⟩
  zero := fun hP _ A h => ⟨fun _ => ⊤, ⟨⟨0, Subsingleton.elim _ _⟩, ⟨0, rfl⟩, fun _ =>
    ⟨A, ⟨LinearMap.id, Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ _ _ => ⟨trivial, rfl⟩⟩, hP.zero h⟩⟩, rfl⟩
  ext := fun hP _ _ _ _ φ ψ => Filt.ext hP φ ψ
  finite := fun hP _ _ => Filt.finite hP

end MainClauses.ArithmeticGeometry.Mixed
