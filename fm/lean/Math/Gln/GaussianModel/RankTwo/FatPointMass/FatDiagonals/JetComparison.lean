import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.PaddingExtension

noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Tails

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k E : SubField Ω} {p q : Pt k E} {S T T' W R : Set Site} {ρ α θ η δ : ℝ}

theorem share_le {N A K Q Y C : Ω.Sub Unit} (s : S.Countable) (t : T.Countable) (w : (W ∪ R).Countable) (sub : q.sites ⊆ T ∪ W)
    (o : Disjoint S T ∧ Disjoint (S ∪ T) W ∧ Disjoint (S ∪ T ∪ W) R ∧ On S N ∧ On S A ∧ On T q.part ∧ On T Q ∧ On R Y) (oK : On (S ∪ W) K) (θ0 : 0 < θ) (θ1 : θ ≤ 1)
    (spans : Spans k ρ (θ / 8) δ (sys N A) (sys q.part Q)) (gen : q.Gen (θ / 8) (sys N A))
    (rel : ∀ J, k J → J ≤ q.part ⊓ N → exc J (Q ⊔ A) ≤ δ * (exc N A * exc q.part Q) → exc J (q.value N A) ≤ θ / 8 * (q.mass * exc N A))
    (later : exc (K ⊓ q.part) (q.value N A) ≤ θ / 8 * (q.mass * exc N A)) (rank : ρ * exc q.part Q * exc N K ≤ (1 + θ / 8) * (q.mass * exc N A))
    (pure : ∀ {C}, On Tᶜ C → k C → C ≤ N → exc C (A ⊔ Y) ≤ α → exc (q.part ⊓ C) (q.value N A ⊔ Y) ≤ θ * (q.mass * exc N A * exc ⊤ Y))
    (c : k C) (le : C ≤ N) (small : exc C (A ⊔ Y) ≤ α) : exc C (K ⊔ Y) ≤ 4 * θ * (exc N K * exc ⊤ Y) := by
  obtain ⟨d, _, _, n, a, oP, oQ, _⟩ := o
  wlog oC : On Tᶜ C generalizing C
  · obtain ⟨g, fix, o⟩ := exists_perm_off_family t (X := ![N, A ⊔ Y, K ⊔ Y]) (ι := fun _ => Unit)
      (by simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]; and_intros <;> sites) fun _ : Unit => C
    have e (i) := (congrArg (exc (perm g C)) (fix i)).symm.trans (excess_perm₂ ..)
    exact (e 2).ge.trans (this (k.perm_mem g c) (((perm g).mono le).trans (fix 0).le) ((e 1).le.trans small) (o ()))
  obtain ⟨V, v, dV, _, _⟩ : ∃ V : Set Site, V.Countable ∧ Disjoint V (S ∪ T) ∧ W ∪ R ⊆ V ∧ On (S ∪ V) C := by
    obtain ⟨V, v, _⟩ := Site.exists_large (eventually_on C)
    exact ⟨W ∪ R ∪ V \ (S ∪ T), w.union (v.mono Set.sdiff_subset), by and_intros <;> sites⟩
  obtain ⟨P, U, J, ⟨kP, -, kJ⟩, ⟨lP, lU, lJ⟩, ⟨_, _, -⟩, sum, rU, rP, rJ⟩ := spans S T V rfl rfl s t v d dV n a oP oQ
  have main := excess_le_of_span₃ (K := K) (B := Y) (U := U) (V := q.value N A) le (by and_intros <;> apart)
  replace pure := (excess_mono₃ (a := C ⊓ U) (by order) le_rfl).trans (pure oC c le small)
  replace later := (excess_mono₃ (inf_le_inf_left _ lU) le_rfl).trans later
  have lo := (gen.bounds kP lP).2
  have := q.mass_pos; have := gen.pos; have := exc_nonneg ⊤ Y; have := exc_nonneg N K
  have pos := mul_pos q.mass_pos gen.pos
  grw [inf_comm _ P, sum, excess_sup_le₂, rel J kJ (by order) (by rwa [sup_comm]), ← rP] at lo
  have low := (excess_triangle₄ (N ⊓ U) _ _).trans (add_le_add (exc_inf_inf_of_indep (by sites) (by sites)).le later)
  have sq := mul_le_mul_of_nonneg_left θ1 pos.le
  refine le_of_mul_le_mul_left ?_ ((rk_nonneg U).lt_of_ne' fun e => by rw [e] at low; linarith)
  have : 0 ≤ θ * (q.mass * exc N A) * exc ⊤ Y := by positivity
  linear_combination main + pure + exc ⊤ Y * (exc N K * rU + (1 + θ / 8) * rank + lo + later + 4 * θ * (lo + low) + (2 + 1 / 64) * θ * sq) + 15 / 64 * this

theorem covers_aux {w m a a' b b' h h' e Λ : ℝ} (w0 : 0 < w) (m0 : 0 < m) (η0 : 0 < η) (η1 : η ≤ 1) (i : h ∈ Set.Icc 0 Λ) (j : h' ∈ Set.Icc 0 Λ)
    (main : a' * (b' * m * h') ≤ a * (b * m * h) + Λ * m * e) (lo : (1 - η) ^ 2 * w ≤ a' * b') (hi : a * b ≤ (1 + η) ^ 2 * w) (small : e ≤ 4 * η * w) :
    h' ≤ h + 9 * η * Λ := by
  have := i.1; have := j.1; have := i.1.trans i.2
  have k : (1 - η) ^ 2 * h' ≤ (1 + η) ^ 2 * h + 4 * η * Λ :=
    le_of_mul_le_mul_left (by linear_combination main + m * h' * lo + m * h * hi + Λ * m * small) (mul_pos w0 m0)
  linear_combination k + 2 * η * j.2 + η ^ 2 * j.1 + 3 * η * i.2 + η * h * η1

set_option maxHeartbeats 800000 in
theorem covers_jets {P' Q' : Ω.Sub Unit} {X Y F : Sys Ω} {J J'} (r : k.Rich) (cT : T.Countable) (cT' : T'.Countable) (cW : W.Countable) (fP : E P')
    (o : p.sites ⊆ T ∪ W ∧ T ∪ W ⊆ p.sites ∧ q.sites ⊆ T' ∪ W ∧ T' ∪ W ⊆ q.sites ∧ Disjoint T W ∧ Disjoint T' (T ∪ W) ∧ On T p.part ∧ On T P' ∧ On T' q.part ∧ On T' Q')
    (gp : p.Gives J) (gq : q.Gives J') (η0 : 0 < η) (η1 : η ≤ 1) (oX : X.Over k E) (oY : Y.Over k E) (oF : F.Over k E) (g₀ : p.Gen η (F * X)) (g₁ : q.Gen η (X * Y))
    (g₂ : q.Gen η (X * Y * (sys p.part P' * F))) (spans : Spans k ρ η δ (sys p.part P' * F) (sys q.part Q' * Y))
    (mass : q.mass * exc p.part P' = p.mass * (ρ * exc q.part Q'))
    (later : ∀ ⦃N A⦄, sys N A = F * X * Y → On (p.sites ∪ q.sites)ᶜ N → On (p.sites ∪ q.sites)ᶜ A →
      exc (p.value N A ⊓ q.part) (q.value (p.part ⊓ N) (P' ⊔ A)) ≤ η * (q.mass * (exc p.part P' * exc N A)))
    (rel : ∀ ⦃N A J⦄, sys N A = X * Y * (sys p.part P' * F) → On q.sitesᶜ N → On q.sitesᶜ A → k J → J ≤ q.part ⊓ N →
      exc J (Q' ⊔ A) ≤ δ * (exc N A * exc q.part Q') → exc J (q.value N A) ≤ η * (q.mass * exc N A)) : Sys.Covers k (9 * η) (J (F * X)) (J' (X * Y)) := by
  intro M m Λ Λ0
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := o
  have c := p.countable.union q.countable
  obtain ⟨N, A, S₁, s₁, _, _, _, rfl⟩ := X.exists_off c
  obtain ⟨G, G', S₂, s₂, _, _, _, rfl⟩ := F.exists_off (c.union s₁)
  obtain ⟨H, H', S₃, s₃, _, _, _, rfl⟩ := Y.exists_off ((c.union s₁).union s₂)
  simp (disch := sites) only [Cut.sys_mul, Sys.over_sys] at g₀ g₁ g₂ later rel spans oX oY oF ⊢
  replace later := later rfl (by clear later rel; sites) (by clear later rel; sites)
  replace rel (J) := @rel _ _ J rfl (by clear rel; sites) (by clear rel; sites)
  revert rel
  obtain ⟨P, U, J, ⟨kP, kU, kJ⟩, ⟨lP, lU, lJ⟩, ⟨_, _, _⟩, sum, rU, rP, rJ⟩ := spans (T ∪ S₂) (T' ∪ S₃) (W ∪ S₁) rfl rfl
    (cT.union s₂) (cT'.union s₃) (cW.union s₁) (by sites) (by sites) (by sites) (by sites) (by sites) (by sites)
  obtain ⟨b, t, _⟩ := p.exists_basis kP (Class.sup _ fP oF.2.1) ((q.countable.union s₁).union s₃)
  have lb := t.le
  have main := ruzsa_covering_le_of_span (K := q.value (N ⊓ H) (A ⊔ H')) (K' := p.value (G ⊓ N) (G' ⊔ A)) (V := q.value (N ⊓ H ⊓ (p.part ⊓ G)) (A ⊔ H' ⊔ (P' ⊔ G')))
    r m.source Λ0 (Class.inf _ q.part_mem g₁.source) (Class.inf _ p.part_mem g₀.source) t.mem kU (Class.inf _ kJ oX.1) (by apart) (by apart) <| by
      have := inf_le_inf_right N sum
      rw [Indep.sup_inf (by sites) (by sites)] at this; order
  intro rel
  replace rel := rel (J ⊓ N) (Class.inf _ kJ oX.1) (by order) <| by
    clear rel
    have := oX.2.2; have := exc_nonneg (p.part ⊓ G) (P' ⊔ G'); have := exc_nonneg (q.part ⊓ H) (Q' ⊔ H')
    rw [show Q' ⊔ (A ⊔ H' ⊔ (P' ⊔ G')) = P' ⊔ G' ⊔ (Q' ⊔ H') ⊔ A by order, Cut.excess_inf_sup_of_indep (by sites)]
    grw [rJ]
    simp (disch := sites) only [Cut.excess_inf_sup_of_indep]; linarith
  have v := p.value_le g₀.source g₀.kernel oY.1 oY.2.1 le_rfl
  replace later := (excess_mono₃ (a := p.part ⊓ (G ⊓ N) ⊓ U ⊓ p.value (G ⊓ N) (G' ⊔ A)) (by order) le_rfl).trans later
  rw [show p.part ⊓ (G ⊓ N ⊓ H) = N ⊓ H ⊓ (p.part ⊓ G) by order, show P' ⊔ (G' ⊔ A ⊔ H') = A ⊔ H' ⊔ (P' ⊔ G') by order] at later
  have inj := excess_tensor_le (X := q.part ⊓ (N ⊓ H)) (by apart) (by apart) le_rfl
    (le_inf (q.value_le g₁.source g₁.kernel (Class.inf _ p.part_mem oF.1) (Class.sup _ fP oF.2.1) (lb.trans lP)) inf_le_left)
  have b₀ := (g₀.bounds g₀.source le_rfl).1
  have b₁ := g₁.bounds g₁.source le_rfl
  have b₂ := (g₂.bounds (Class.inf _ g₁.source t.mem) (inf_le_inf_left _ (lb.trans lP))).2
  have rb := excess_mono₃ lP (le_refl (P' ⊔ G'))
  rw [Hulls.excess_inf_eq_add₂] at inj
  rw [← inf_assoc q.part, Cut.excess_inf_sup_of_indep (M := b) (by sites), t.eq] at b₂
  rw [← t.rk] at rP rb
  rw [gp g₀.source g₀.kernel (by sites) (by sites), gq g₁.source g₁.kernel (by sites) (by sites)]
  have src {N} (n : k N) (A) : k (sys N A * M).source := Sys.source_mem_mul (by simpa) m.source
  have h₀ := src (Class.inf _ p.part_mem g₀.source) (p.value (G ⊓ N) (G' ⊔ A))
  have h₁ := src (Class.inf _ q.part_mem g₁.source) (q.value (N ⊓ H) (A ⊔ H'))
  rw [← Sys.rank_mul_hull h₀ Λ0, ← Sys.rank_mul_hull h₁ Λ0] at main
  simp only [Sys.rank_mul, Sys.rank_sys] at main
  refine covers_aux (mul_pos q.mass_pos g₂.pos) m.pos η0 η1 ⟨Sys.hull_nonneg Λ0, Sys.hull_le h₀ Λ0⟩ ⟨Sys.hull_nonneg Λ0, Sys.hull_le h₁ Λ0⟩ main ?_ ?_ ?_
  · have := mul_le_mul rP (sub_le_iff_le_add.2 b₁.2) (by nlinarith [mul_pos q.mass_pos g₁.pos]) (rk_nonneg _)
    rw [Cut.excess_inf_sup_of_indep (by sites)]; linarith
  · refine (mul_le_mul rU b₀ (exc_nonneg ..) ((rk_nonneg _).trans rU)).trans_eq ?_
    simp (disch := sites) only [Cut.excess_inf_sup_of_indep]
    linear_combination -(1 + η) ^ 2 * exc N A * exc G G' * exc H H' * mass
  · have a := mul_le_mul_of_nonneg_left b₁.1 (rk_nonneg b)
    have c := mul_le_mul_of_nonneg_left rb (mul_pos η0 (mul_pos q.mass_pos g₁.pos)).le
    simp (disch := sites) only [Cut.excess_inf_sup_of_indep] at a c b₂ rel later ⊢
    linarith

end RankTwoForms.Diagonals
