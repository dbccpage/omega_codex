import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep.AdmissibleSystemComparison
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix

theorem exists_iso (hser : St_series) (hflag : St_flag_charpoly) (huniq : St_split_unique) {G M : Type} [Group G] (n : M → ℕ)
    (U : ∀ m, G →* Mat (n m) ℂ) (hU : ∀ m, Irred (U m)) (s : Multiset M) {d e : ℕ} (T : G →* Mat d ℂ) (B : G →* Mat e ℂ) (hT : Irred T)
    (h : ∀ g, (T g).trace + (B g).trace = (s.map fun m => (U m g).trace).sum) : ∃ m, Iso T (U m) := by
  obtain ⟨r, V, c, W, P, Q, h0, h1, hW⟩ := hser G ℂ e B
  have hB (g) : (B g).trace = ∑ i, (W i g).trace :=
    (hflag ℂ e r (B g) V c (fun i => W i g) (fun i => (P i).mulVecLin) h0 h1 fun i =>
      ⟨(hW i).2.2.1 g, (hW i).2.2.2.1, (hW i).2.2.2.2.1 g, (hW i).2.2.2.2.2⟩).2
  induction s using Quotient.inductionOn with | h l => ?_
  obtain ⟨b, hb⟩ := huniq G ℂ (Option (Fin r)) (Fin l.length) (fun i => i.elim d c) (fun j => n l[j.1])
    (fun i => match i with | none => T | some i => W i) (fun j => U l[j.1])
    (fun i => match i with | none => hT | some i => (hW i).1) (fun j => hU _) fun g => by
      rw [Fintype.sum_option, Fin.sum_univ_fun_getElem l fun m => (U m g).trace]
      exact (congrArg _ (hB g).symm).trans (h g)
  exact ⟨_, hb none⟩

theorem charpoly_of_isConj {d : ℕ} {A B : Mat d ℂ} (h : IsConj A B) : A.charpoly = B.charpoly := by
  obtain ⟨u, hu⟩ := h
  have : B = u * A * (u⁻¹).1 := by rw [hu.eq, Units.mul_inv_cancel_right]
  rw [this, charpoly_mul_comm, Units.inv_mul_cancel_left]

theorem trace_of_reindex {A : Type} [AddCommMonoid A] {m n : ℕ} {M : Mat m A} {N : Mat n A} (e : Fin m ≃ Fin n) (h : N = reindex e e M) :
    N.trace = M.trace := h ▸ e.symm.sum_comp fun i => M i i

theorem charpoly_of_iso (hiso : St_iso_charpoly) {G : Type} {d e : ℕ} {T : G → Mat d ℂ} {U : G → Mat e ℂ} (h : Iso T U) (g : G) :
    (T g).charpoly = (U g).charpoly ∧ (T g).trace = (U g).trace := (hiso G ℂ d e T U h).2.1 g

theorem mem_roots_of_iso (hiso : St_iso_charpoly) {G : Type} {d e : ℕ} {T : G → Mat d ℂ} {U : G → Mat e ℂ} (h : Iso T U) {g : G} {z : ℂ}
    (hz : z ∈ (T g).charpoly.roots) : z ∈ (U g).charpoly.roots := (charpoly_of_iso hiso h g).1 ▸ hz

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ r r' d : ℕ} [Fact ℓ.Prime]

theorem occurs_of_map (hsub : St_sub) (R : k.fixingSubgroup →ₜ* Mat r ℚ_[ℓ]) (R' : k.fixingSubgroup →ₜ* Mat r' ℚ_[ℓ])
    (h : ∀ σ, (R' σ).trace = (R σ).trace) (ι : ℚ_[ℓ] →+* ℂ) (T : k.fixingSubgroup →* Mat d ℂ) (hT : Irred T) (A : Matrix (Fin r') (Fin d) ℂ)
    (h0 : A ≠ 0) (hA : ∀ σ, (R' σ).map ι * A = A * T σ) : (ofSub k).Occurs R ι T := by
  obtain ⟨e, B, hB⟩ := hsub _ ℂ r' d (ι.mapMatrix.toMonoidHom.comp R'.toMonoidHom) T A hT h0 hA
  exact ⟨hT, e, B, fun σ => by rw [← hB, ← h]; exact AddMonoidHom.map_trace ι _⟩

theorem small_of_trace (R : k.fixingSubgroup →ₜ* Mat r ℚ_[ℓ]) (R' : k.fixingSubgroup →ₜ* Mat r' ℚ_[ℓ])
    (h : ∀ σ, (R' σ).trace = (R σ).trace) {β : ℝ} (hR : (ofSub k).Small R β) : (ofSub k).Small R' β := by
  simpa only [Datum.Small, h] using hR

theorem eq_one_of_inertQ (hs : St_sub_facts) (R : k.fixingSubgroup →ₜ* Mat r ℚ_[ℓ]) {p : ℕ} (hp : p.Prime)
    (hR : ∀ v, (ofSub k).Over v p → ∀ σ, (ofSub k).Inert v σ → R σ = 1) (σ : k.fixingSubgroup) (hσ : IsInertiaRat p σ.1) : R σ = 1 := by
  obtain ⟨v, hv, hi⟩ := ((hs k).inertQ hp).1 hσ
  exact hR v hv σ hi

theorem unramified_comp (hpl : St_places) (hs : St_sub_facts) {k' : IntermediateField ℚ Qbar} [NumberField k'] (h : k ≤ k')
    (R : k.fixingSubgroup →ₜ* Mat r ℚ_[ℓ]) (hR : (ofSub k).Admissible R) :
    ∀ᶠ v in cofinite, ∀ σ, (ofSub k').Inert v σ → R.comp (incl h) σ = 1 := by
  choose p hp using fun v => ((hpl k).prime v).exists
  refine eventually_cofinite.2 (((eventually_cofinite.1 hR.1).biUnion fun v _ => ((hpl k').finite_over (p v) (hp v).1).1).subset ?_)
  intro v' hv'
  obtain ⟨σ, hσ, hne⟩ := not_forall₂.1 hv'
  obtain ⟨v, hv, ho⟩ := (hs k).inert h v' σ hσ
  exact Set.mem_biUnion (x := v) (fun H => hne (H _ hv)) ((ho _).1 (hp v).2)

theorem norm_eq_of_pow (hpl : St_places) {K : Type} [Field K] [NumberField K] (v : Place K) {p : ℕ} (hp : p.Prime) (hv : LiesOver v p)
    (h : ∀ x, x - x ^ p ∈ v.asIdeal) : norm v = p := by
  classical
  obtain ⟨f, hf, e⟩ := (hpl K).pow v p hp hv
  refine le_antisymm ?_ (e ▸ Nat.le_self_pow hf.ne' p)
  let _ := Ideal.Quotient.field v.asIdeal
  have hc : norm v = Nat.card (𝓞 K ⧸ v.asIdeal) := rfl
  have : Finite (𝓞 K ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by have := (hpl K).two_le v; omega)
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [hc, Nat.card_eq_fintype_card, ← FiniteField.X_pow_card_sub_X_natDegree_eq (𝓞 K ⧸ v.asIdeal) hp.one_lt]
  refine card_le_degree_of_subset_roots fun x _ => (mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hp.one_lt)).2 ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa [sub_eq_zero] using (Ideal.Quotient.eq.2 (h x)).symm

theorem exists_place (hpl : St_places) {p : ℕ} (hp : p.Prime) (σ : k.fixingSubgroup) (h : IsFrobeniusRat p σ.1) :
    ∃ v : Place k, norm v = p ∧ (ofSub k).Frob v σ := by
  obtain ⟨𝔓, h𝔓, hm, hσ⟩ := h
  have hv : (p : 𝓞 k) ∈ 𝔓.under (𝓞 k) := by rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hm
  let v : Place k := ⟨𝔓.under (𝓞 k), inferInstance, fun e => hp.ne_zero (by simpa [e] using hv)⟩
  have hn : norm v = p := norm_eq_of_pow hpl v hp hv fun x => by
    have e : σ.1 • algebraMap (𝓞 k) (𝓞 Qbar) x = algebraMap (𝓞 k) (𝓞 Qbar) x := RingOfIntegers.ext (σ.2 x.1)
    have := hσ (algebraMap (𝓞 k) (𝓞 Qbar) x)
    rwa [e, ← map_pow, ← map_sub] at this
  exact ⟨v, hn, 𝔓, h𝔓, ⟨rfl⟩, hn ▸ hσ⟩

theorem dense_frob (hpl : St_places) (s : Set (Place k)) {X : Set AbsoluteGaloisRat} (hX : Dense X)
    (h : ∀ σ ∈ X, ∃ p : ℕ, p.Prime ∧ (∀ v : Place k, norm v = p → v ∈ s) ∧ IsFrobeniusRat p σ) :
    Dense {σ | ∃ v ∈ s, ((ofSub k).norm v).Prime ∧ (ofSub k).Frob v σ} := by
  refine (hX.preimage (IntermediateField.fixingSubgroup_isOpen k).isOpenMap_subtype_val).mono fun σ hσ => ?_
  obtain ⟨p, hp, hs, hf⟩ := h _ hσ
  obtain ⟨v, rfl, hv⟩ := exists_place hpl hp σ hf
  exact ⟨v, hs v rfl, hp, hv⟩

theorem isPartialLWithoutPole_compl_weight_zero {P : Type} (f : P → ℂ → ℂ) (X : Set P) {m : ℕ} (F : ℂ → ℂ)
    (h₁ : ∀ s : ℂ, 1 < s.re → HasProd (fun v : X => f v s) (F s / (s - 1) ^ m)) (h₂ : DifferentiableOn ℂ F {s | 0 < s.re})
    (h₃ : ∀ s : ℂ, 0 < s.re → F s = 0 → s.re = 1 / 2) (h₄ : ∃ C : ℝ, ∀ (t : ℝ) (T : Finset ℝ), (∀ γ ∈ T, |γ - t| ≤ 1) →
      ∑ γ ∈ T, (analyticOrderNatAt F (1 / 2 + γ * .I) : ℝ) ≤ C * Real.log (2 + |t|)) : IsPartialLForFactors f Xᶜ 0 m F := by
  refine ⟨fun s hs => ?_, by simpa using h₂, by simpa using h₃, by simpa using h₄⟩
  rw [compl_compl]
  simpa using h₁ s (by simpa using hs)

def unitaryFactor (U : k.fixingSubgroup →* Mat d ℂ) (φ : Place k → k.fixingSubgroup) (v : Place k) : ℂ → ℂ :=
  factorOf ((U (φ v)).charpoly.roots.map fun z : ℂ => z / (‖z‖ : ℂ)) (norm v)

open scoped Classical in
theorem unitary_of_iso (hpl : St_places) (hfin : St_finite_change) (hiso : St_iso_charpoly) (ι : ℚ_[ℓ] →+* ℂ) {e : ℕ}
    (T : k.fixingSubgroup →* Mat d ℂ) (U : k.fixingSubgroup →* Mat e ℂ) (h : Iso T U) (S X : Set (Place k)) (hS : S.Finite)
    (hX : ∀ v ∉ S, v ∈ X) (φ : Place k → k.fixingSubgroup) (hφ : ∀ v ∉ S, ∀ σ, (ofSub k).Frob v σ → IsConj (U σ) (U (φ v)))
    (Q : Prop) {_ : Decidable Q} (hQ : Q ↔ ∃ j : ℤ, ∀ σ, U σ = ι ((ofSub k).cyc ℓ σ) ^ j • 1) (F : ℂ → ℂ)
    (hF : IsPartialLForFactors (unitaryFactor U φ) Xᶜ 0 (if Q then 1 else 0) F) : ∃ (α : Place k → Multiset ℂ) (F : ℂ → ℂ),
    (∀ v ∉ S, ∀ σ, (ofSub k).Frob v σ → α v = (T σ).charpoly.roots.map fun z : ℂ => z / (‖z‖ : ℂ)) ∧
    IsPartialLForFactors (fun v => factorOf (α v) (norm v)) S 0 (if ∃ j : ℤ, ∀ σ, T σ = ι ((ofSub k).cyc ℓ σ) ^ j • 1 then 1 else 0) F := by
  obtain ⟨-, hc, -, h', hs⟩ := hiso _ ℂ d e T U h
  have hQ' : Q ↔ ∃ j : ℤ, ∀ σ, T σ = ι ((ofSub k).cyc ℓ σ) ^ j • 1 :=
    hQ.trans (exists_congr fun j => ⟨(hiso _ ℂ e d U T h').2.2.2.2 _, hs _⟩)
  obtain ⟨F', hF'⟩ := hfin (Place k) norm (fun v => (U (φ v)).charpoly.roots.map fun z : ℂ => z / (‖z‖ : ℂ)) Xᶜ S 0 _ F
    (fun v hv => by_contra fun hn => hv (hX v hn)) (hS.subset fun _ hv => hv.1) (fun v _ => ⟨(hpl k).two_le v, fun z hz => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hz
      simpa using div_self_le_one ‖z‖⟩) hF
  rw [if_congr hQ' rfl rfl] at hF'
  exact ⟨_, F', fun v hv σ hσ => by rw [(hc σ).1, charpoly_of_isConj (hφ v hv σ hσ)], hF'⟩

end MainClauses.IntegralRep.AdmissibleSystemComparison
