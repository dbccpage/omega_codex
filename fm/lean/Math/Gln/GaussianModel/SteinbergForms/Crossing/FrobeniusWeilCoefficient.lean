import Gln.GaussianModel.SteinbergForms.Crossing.GramMatrix

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations GaussianFoundations.Ideles Maass Filter Topology Matrix

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} {N : ℕ} {a : Place F → ℂ} {φ : (Full D)ˣ → ℂ}

variable (C) in
def NearFrobenius (Λ : LanglandsGroupTheory.Labels C.N F) (U : Subgroup C.Z) (R : ∀ ⦃p⦄ [Fact p.Prime], SplitPrime D p → C.Z → Prop) : Prop :=
  ∀ Γ : Finset (weil C),
    ∀ᶠ 𝔭 in cofinite, (pnorm 𝔭).Prime → ∃ (p : ℕ) (_ : Fact p.Prime) (P : SplitPrime D p) (z : C.Z) (u : Λ.group),
      P.place = 𝔭 ∧ P.full.Integral ∧ Λ.IsFrob 𝔭 u ∧ z * u.1⁻¹ ∈ U ∧ ∀ γ ∈ Γ, R P (γ * z * γ⁻¹)

section
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] {H : Classes C N} {e : Smoothing N φ} {P : SplitPrime D p} {P' : SplitPrime D p'} {z z' : C.Z}

variable (H e P z) in
structure FarClasses where
  artin : (z⁻¹, offset P 1) ∈ C.pairs
  far : (Fin 2 → ℝ) → Fin 2 → H.ι → ℂ
  gram : ∀ᶠ w in atTop, ∃ κ ≠ 0, ∀ i j, H.dot (far w i) (far w j) = κ * (cross p i j * e.gram (offset P i) (offset P j))

def FarClasses.Agree (T : Cosets C N) (A : FarClasses H e P z) (B : FarClasses H e P' z') : Prop := ∀ (i j : Fin 2), ∀ s ∈ T.set, ∀ u v : levelPairs C N,
  s.1.1 * u.1.1 = (z ^ i.1)⁻¹ → s.1.1 * v.1.1 = (z' ^ j.1)⁻¹ → ∀ᶠ w in atTop, ∃ t > (0 : ℝ), H.ρ u *ᵥ A.far w i = (t : ℂ) • H.ρ v *ᵥ B.far w j

end

theorem coefficientIn (pos : N ≠ 0) {H : Classes C N} {e : Smoothing N φ} {T : Cosets C N} (sees : T.Sees e) (f : IsForm a φ) (ne : φ 1 ≠ 0)
    {Λ : LanglandsGroupTheory.Labels C.N F} (eq : Λ.group = weil C) : ∃ V ∈ 𝓝 (1 : C.Z), ∀ U : Subgroup C.Z, U.Normal → ↑U ⊆ V →
    ∀ good : ∀ ⦃p⦄ [Fact p.Prime] ⦃P : SplitPrime D p⦄ ⦃z⦄, FarClasses H e P z → Prop, (∀ b, NearFrobenius C Λ U fun p _ P z => b < p ∧ ∃ A : FarClasses H e P z, good A) →
    (∀ {p p'} [Fact p.Prime] [Fact p'.Prime] {P : SplitPrime D p} {P' : SplitPrime D p'} {z z'} {A : FarClasses H e P z} {B : FarClasses H e P' z'},
      good A → good B → p ≠ p' → A.Agree T B) → CoefficientIn O.codes.Θ a := by
  obtain ⟨V, nhd, k⟩ := exists_coefficient_of_crosses H e T pos sees f ne
  obtain ⟨V, nhd, sub⟩ := (mem_nhds_subtype ..).1 nhd
  refine ⟨_, inter_mem nhd ((C.W.artin CM.baseFieldEmbedding₂).isOpen_group.mem_nhds (one_mem _)), fun U normal small good h agree => ?_⟩
  have this (s : C.pairs) : ∃ (b : ℕ) (Z : _ → H.ι → ℂ), ∀ (p) [Fact p.Prime] (P : SplitPrime D p) (z) (A : FarClasses H e P z) (j : Fin 2), b < p → good A → s ∈ T.set →
      ∀ u : levelPairs C N, s.1.1 * u.1.1 = (z ^ j.1)⁻¹ → ∀ᶠ w in atTop, ∃ t > (0 : ℝ), H.ρ u *ᵥ A.far w j = (t : ℂ) • Z w := by
    by_cases some : ∃ (p : ℕ) (_ : Fact p.Prime) (P : SplitPrime D p) (z : _) (A : FarClasses H e P z) (j : Fin 2) (u : levelPairs C N), good A ∧ s.1.1 * u.1.1 = (z ^ j.1)⁻¹
    · obtain ⟨p, _, _, _, B, j, v, b, eq⟩ := some
      exact ⟨p, _, fun _ _ _ _ _ i l a m u e => agree a b l.ne' i j s m u v e eq⟩
    · exact ⟨0, 0, fun p _ P z A j _ a _ u e => (some ⟨p, _, P, z, A, j, u, a, e⟩).elim⟩
  choose b Z same using this
  obtain ⟨ψ, c, inv, val⟩ := k atTop (Function.swap Z)
  obtain ⟨Γ, span⟩ := c.exists_finset
  refine ⟨_, _, Λ, _, c.comp ⟨Subgroup.inclusion eq.le, continuous_inclusion eq.le⟩, ?_⟩
  filter_upwards [h (T.finite.toFinset.sup b) Γ, f.trace] with 𝔭 h trace one
  obtain ⟨p, _, P, z, u, pl, int, frob, m, cross⟩ := h one
  refine ⟨u, frob, fun g => span (Subgroup.inclusion eq.le u) _ (fun γ l => ?_) (Subgroup.inclusion eq.le g)⟩
  rw [← inv (U.subgroupOf _) (fun _ m => sub (small m).1) _ (γ * ⟨_, (small m).2⟩ * γ⁻¹) (normal.conj_mem _ m γ)]
  obtain ⟨big, A, a⟩ := cross γ l
  refine val _ p P _ (trace p P pl int) int fun v => ?_
  rw [show (γ * ⟨_, (small m).2⟩ * γ⁻¹ * (γ * Subgroup.inclusion eq.le u * γ⁻¹) : weil C).1 = γ * z * γ⁻¹ by simp [mul_assoc]]
  filter_upwards [A.gram, eventually_all.2 fun j => T.finite.eventually_all.2 fun s m => (Set.toFinite {1, v}).eventually_all.2 fun u _ =>
    eventually_imp_distrib_left.2 (same s p P _ A j ((Finset.le_sup (by simpa)).trans_lt big) a m u)] with w ⟨κ, ne, gram⟩ k
  exact ⟨⟨⟨1, one_mem _, (mul_one (offset P 1)).symm ▸ A.artin⟩, _, κ, ne, gram, {1, v}, .inl rfl, fun j s u l m => k j s m u l⟩, .inr rfl⟩

end SteinbergForms.Crossing
