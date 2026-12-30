import Gln.Results.AllFields.WeightFiltration.RepresentationStatements
import Gln.Results.Clauses.EtaleCohomology.Mixed.Filtrations
import Gln.Results.Clauses.EtaleCohomology.Automorphy.HasseWeil
import Gln.Results.Clauses.EtaleCohomology.Automorphy.CommonIsobaricSum

set_option autoImplicit false

noncomputable section

open Function Polynomial NumberField

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Strict

section

variable {G K : Type} [Field K] {A S T T' : OperatorSpace G K}

theorem stable {F F' : Submodule K A.V} (h : A.IsQuotient T F F') :
    F' ≤ F ∧ (∀ g, ∀ x ∈ F, A.act g x ∈ F) ∧ ∀ g, ∀ x ∈ F', A.act g x ∈ F' := by
  obtain ⟨p, -, rfl, hp⟩ := h
  refine ⟨inf_le_left, fun g x hx => (hp g x hx).1, fun g x hx => ⟨(hp g x hx.1).1, ?_⟩⟩
  have h0 : p x = 0 := hx.2
  change p _ = 0
  rw [(hp g x hx.1).2, h0, map_zero]

theorem sq_of_le {F F' E E' : Submodule K A.V} (h : A.IsQuotient T F F') (hS : A.IsQuotient S E E') (le : E ≤ F) (le' : E ⊓ F' ≤ E') :
    S.IsSubquotient T := by
  obtain ⟨p, -, rfl, hp⟩ := h
  obtain ⟨r, h1, rfl, hr⟩ := hS
  refine Filt.ofRel (r ∘ₗ E.subtype) (p ∘ₗ E.subtype) (fun y => ?_) (fun s hs => (le' ⟨s.2, le s.2, hs⟩).2)
    fun g s => ⟨⟨A.act g s.1, (hr g _ s.2).1⟩, (hr g _ s.2).2, (hp g _ (le s.2)).2⟩
  obtain ⟨x, hx, rfl⟩ := h1.ge (Submodule.mem_top (x := y))
  exact ⟨⟨x, hx⟩, rfl⟩

theorem butterfly {F F' E E' : Submodule K A.V} (h : A.IsQuotient T F F') (h' : A.IsQuotient T' E E')
    (d : ∀ S : OperatorSpace G K, S.IsSubquotient T → S.IsSubquotient T' → Subsingleton S.V) : F ⊓ E ≤ F' ⊓ E ⊔ F ⊓ E' := by
  obtain ⟨a1, a2, a3⟩ := stable h
  obtain ⟨b1, b2, b3⟩ := stable h'
  obtain ⟨S, hS⟩ := Filt.graded (A := A) (F ⊓ E) (F' ⊓ E ⊔ F ⊓ E') (sup_le (inf_le_inf_right _ a1) (inf_le_inf_left _ b1))
    (fun g x hx => ⟨a2 g x hx.1, b2 g x hx.2⟩) (by
      intro g x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact Submodule.add_mem_sup ⟨a3 g y hy.1, b2 g y hy.2⟩ ⟨a2 g z hz.1, b3 g z hz.2⟩)
  have := d S (sq_of_le h hS inf_le_left fun x hx => Submodule.mem_sup_left ⟨hx.2, hx.1.2⟩)
    (sq_of_le h' hS inf_le_right fun x hx => Submodule.mem_sup_right ⟨hx.1.1, hx.2⟩)
  obtain ⟨r, -, h2, -⟩ := hS
  exact fun x hx => h2.le ⟨hx, Subsingleton.elim (r x) 0⟩

variable {P Q : ℤ → OperatorSpace G K → Prop} {F E : ℤ → Submodule K A.V}

theorem mono (h : ∀ w, ∃ T, A.IsQuotient T (F w) (F (w - 1)) ∧ P w T) : Monotone F :=
  monotone_int_of_le_succ fun w => by
    obtain ⟨T, h1, -⟩ := h (w + 1)
    rw [add_sub_cancel_right] at h1
    exact (stable h1).1

theorem le (d : ∀ w w' T T', P w T → Q w' T' → w ≠ w' → ∀ S : OperatorSpace G K, S.IsSubquotient T → S.IsSubquotient T' → Subsingleton S.V)
    (hF : ∀ w, ∃ T, A.IsQuotient T (F w) (F (w - 1)) ∧ P w T) (hE : ∀ w, ∃ T, A.IsQuotient T (E w) (E (w - 1)) ∧ Q w T)
    {a b : ℤ} (ha : F a = ⊥) (w : ℤ) (hb : F w ≤ E b) : F w ≤ E w := by
  have key : ∀ m : ℕ, a + m ≤ w → ∀ n : ℕ, F (a + m) ⊓ E (w + n) ≤ E w := fun m => by
    induction m with
    | zero => intro _ n; rw [Nat.cast_zero, add_zero, ha, bot_inf_eq]; exact bot_le
    | succ m ih =>
      intro hm n
      induction n with
      | zero => rw [Nat.cast_zero, add_zero]; exact inf_le_right
      | succ n ih' =>
        obtain ⟨T, h1, h2⟩ := hF (a + (m + 1 : ℕ))
        obtain ⟨T', h3, h4⟩ := hE (w + (n + 1 : ℕ))
        refine (butterfly h1 h3 (d _ _ _ _ h2 h4 (by omega))).trans (sup_le ?_ ?_)
        · rw [show a + ((m + 1 : ℕ) : ℤ) - 1 = a + m by omega]
          exact ih (by omega) _
        · rw [show w + ((n + 1 : ℕ) : ℤ) - 1 = w + n by omega]
          exact ih'
  rcases le_total w a with h | h
  · exact ((mono hF h).trans ha.le).trans bot_le
  · have := key (w - a).toNat (by omega) (b - w).toNat
    rw [show a + ((w - a).toNat : ℤ) = w by omega] at this
    exact (le_inf le_rfl (hb.trans (mono hE (by omega)))).trans this

theorem eq (d : ∀ w w' T T', P w T → Q w' T' → w ≠ w' → ∀ S : OperatorSpace G K, S.IsSubquotient T → S.IsSubquotient T' → Subsingleton S.V)
    (hF : ∀ w, ∃ T, A.IsQuotient T (F w) (F (w - 1)) ∧ P w T) (hE : ∀ w, ∃ T, A.IsQuotient T (E w) (E (w - 1)) ∧ Q w T)
    {a b a' b' : ℤ} (ha : F a = ⊥) (ha' : E a' = ⊥) (w : ℤ) (hb : F w ≤ E b) (hb' : E w ≤ F b') : F w = E w :=
  (le d hF hE ha w hb).antisymm (le (fun _ _ _ _ x y n S s t => d _ _ _ _ y x n.symm S t s) hE hF ha' w hb')

theorem aeval_eq_zero (h : S.IsSubquotient T) (g : G) {q : K[X]} (hq : aeval (T.act g) q = 0) : aeval (S.act g) q = 0 := by
  obtain ⟨W, -, p, h1, -, hp⟩ := h
  have pow : ∀ (n : ℕ), ∀ x ∈ W, p ((T.act g ^ n) x) = (S.act g ^ n) (p x) := fun n => by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro x hx
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih _ (hp g x hx).1, (hp g x hx).2]
  have key : ∀ q : K[X], ∀ x ∈ W, p (aeval (T.act g) q x) = aeval (S.act g) q (p x) := fun q x hx => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | monomial n a =>
      rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, map_smul, pow n x hx]
  ext y
  obtain ⟨x, hx, rfl⟩ := h1.ge (Submodule.mem_top (x := y))
  rw [← key q x hx, hq, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem isRoot {L : Type} [Field L] [Algebra K L] {n n' : ℕ} (h : S.IsSubquotient T) (g : G) (b : Module.Basis (Fin (n + 1)) K S.V) (b' : Module.Basis (Fin n') K T.V)
    {α : L} (hα : ((LinearMap.toMatrix b b (S.act g)).map (algebraMap K L)).charpoly.IsRoot α) :
    ((LinearMap.toMatrix b' b' (T.act g)).map (algebraMap K L)).charpoly.IsRoot α := by
  have := Module.Finite.of_basis b'
  rw [Matrix.charpoly_map, LinearMap.charpoly_toMatrix]
  have h1 := aeval_eq_zero h g (LinearMap.aeval_self_charpoly (T.act g))
  have h2 : aeval ((Algebra.ofId K L).mapMatrix (LinearMap.toMatrixAlgEquiv b (S.act g))) (T.act g).charpoly = 0 := by
    rw [aeval_algHom_apply, aeval_algHom_apply, h1, map_zero, map_zero]
  have h3 : aeval ((LinearMap.toMatrix b b (S.act g)).map (algebraMap K L)) ((T.act g).charpoly.map (algebraMap K L)) = 0 := by
    rw [aeval_map_algebraMap]
    exact h2
  have h4 := spectrum.subset_polynomial_aeval _ ((T.act g).charpoly.map (algebraMap K L)) ⟨α, Matrix.mem_spectrum_iff_isRoot_charpoly.2 hα, rfl⟩
  rw [h3, spectrum.zero_eq] at h4
  exact h4

end

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) {w w' : ℤ} {S T : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]}

theorem isPureSpace (gr : St_Gr) (h : IsMotivic w T) : IsPureSpace σ w T := by
  obtain ⟨c⟩ := Etale.nonempty_equiv (k := k)
  obtain ⟨⟨n, τ, hτ⟩, h2⟩ := gr k ℓ w T h
  exact ⟨n, τ, hτ, (h2 n τ c σ hτ).2⟩

theorem subsingleton (gr : St_Gr) (h : IsMotivic w S) (h' : IsPureSpace σ w' T) (ne : w ≠ w') (sq : S.IsSubquotient T) : Subsingleton S.V := by
  obtain ⟨c⟩ := Etale.nonempty_equiv (k := k)
  obtain ⟨⟨n, τ, hτ⟩, h2⟩ := gr k ℓ w S h
  have pure := (h2 n τ c σ hτ).1.pure
  obtain ⟨b, hb⟩ := hτ
  obtain ⟨n', τ', ⟨b', hb'⟩, pure'⟩ := h'
  rcases n with _ | n
  · exact b.repr.toEquiv.subsingleton
  obtain ⟨v, p', p⟩ := (pure'.and_eventually pure).exists
  have : IsGalois k CharactersWithLocalConditions.Qb := Etale.isGalois k
  obtain ⟨𝔓, g, max, lies, frob⟩ := Etale.exists_frobenius CharactersWithLocalConditions.Qb v
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (τ g⁻¹).val.charpoly (by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
    exact_mod_cast n.succ_ne_zero)
  have e := (p g ⟨𝔓, max, lies, frob⟩ α hα).2 σ.toRingHom
  have e' := p' 𝔓 max lies g frob α (by
    rw [hb] at hα
    rw [hb']
    exact isRoot sq _ b b' hα)
  have big : (1 : ℝ) < Ideal.absNorm v.asIdeal := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  exact (ne (zpow_right_injective₀ (one_pos.trans big) big.ne' (e.symm.trans e'))).elim

end Strict

theorem strict (filt : St_Filt) (cls : St_Class) (gr : St_Gr) : St_Strict := by
  refine ⟨fun k _ ℓ _ H H' W W' φ ⟨⟨a, ha⟩, ⟨b, hb⟩, hW⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩, hW'⟩ hφ w => ?_, fun k _ ℓ _ H => ⟨fun w w' h h' ne => ?_, fun W hW σ W' => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
    have := Strict.eq (A := H') (P := IsMotivic) (Q := IsMotivic) (F := fun w => (⊤ ⊓ W w).map φ)
      (E := fun w => (LinearMap.range φ ⊓ W' w).map LinearMap.id) (a := a) (a' := a') (b := b') (b' := b)
      (fun _ _ _ _ x y n _ s t => Strict.subsingleton σ gr ((cls k ℓ).1.sq s x) (Strict.isPureSpace σ gr y) n t)
      (fun w => by
        obtain ⟨T, h1, h2⟩ := hW w
        obtain ⟨T', h3, h4⟩ := Filt.step ⊤ φ (fun g x _ => ⟨trivial, hφ g x⟩) h1
        exact ⟨T', h3, (cls k ℓ).1.sq h4 h2⟩)
      (fun w => by
        obtain ⟨T, h1, h2⟩ := hW' w
        obtain ⟨T', h3, h4⟩ := Filt.step (A := H') (LinearMap.range φ) LinearMap.id (by
          rintro g _ ⟨x, rfl⟩
          exact ⟨⟨_, hφ g x⟩, rfl⟩) h1
        exact ⟨T', h3, (cls k ℓ).1.sq h4 h2⟩)
      (by simp only [ha, inf_bot_eq, Submodule.map_bot]) (by simp only [ha', inf_bot_eq, Submodule.map_bot]) w
      (by simp only [hb', inf_top_eq, Submodule.map_id]; exact LinearMap.map_le_range)
      (by simp only [hb, inf_top_eq, Submodule.map_id, Submodule.map_top]; exact inf_le_left)
    simpa only [top_inf_eq, Submodule.map_id] using this
  · obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
    exact Strict.subsingleton σ gr h (Strict.isPureSpace σ gr h') ne (filt.inj LinearMap.id (fun _ _ => rfl) injective_id)
  · rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩, hW'⟩
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hW⟩ := hW
    exact funext fun w => (Strict.eq (fun _ _ _ _ x y n _ s t => Strict.subsingleton σ gr ((cls k ℓ).1.sq s x) y n t) hW hW' ha ha' w
      (le_top.trans hb'.ge) (le_top.trans hb.ge)).symm
  · rintro rfl
    exact ⟨hW.1, hW.2.1, fun w => (hW.2.2 w).imp fun _ h => ⟨h.1, Strict.isPureSpace σ gr h.2⟩⟩

end MainClauses.ArithmeticGeometry.Mixed
