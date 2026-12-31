import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.Main

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree.Half Filter Set SteinbergForms.Leaf Mass
open SteinbergForms.Local (ring polyAlg form)
open SteinbergRankThree.Datum (ℓ)
open scoped Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {n k : ℕ} {S α ι ι' : Type} [Fintype ι] [Fintype ι'] {Y : Set S} {u : α → S → Cl}

section
variable {m : ℕ} {P : Set (Pt n)} {ρ : ι → Pt n → ℝ} {Z : ι → Pt n → Cl} {μ : ℚ}

theorem Mass.analytic_transpose {s : Stage} {f} (a : s.Analytic (Shtuka.transpose ⁻¹' P) f) : s.Analytic P fun z => f z.transpose :=
  a.comp (φ := Shtuka.transpose) (fun _ m => Stage.comp_mem Shtuka.transpose m (fun _ o => Stage.const_mem_polys o) fun i j _ o => Stage.entry_mem_polys j i o)
    fun _ m => by simpa using m

theorem HasDegree.flip (h : HasDegree P Z k m) {τ : Pt n → Pt n} (inv : ∀ z, τ (τ z) = z) (swap : ∀ p z, zeta k p (τ z) = zeta k p.swap z)
    (le : ∀ z, ‖z.entry‖ ≤ ‖(τ z).entry‖) (an : ∀ (s : Stage) f, s.Analytic (τ ⁻¹' P) f → s.Analytic P fun z => f (τ z)) :
    HasDegree (τ ⁻¹' P) (fun i z => Z i (τ z)) k m := by
  obtain ⟨ν, _, β, c, C, h⟩ := h
  obtain ⟨d, e⟩ : ∃ d : ν → (ι →₀ ℕ) → (Pt n → Cl) →ₗ[Cl] Cl, ∀ a J f, d a J f = c a J fun z => f (τ z) := ⟨fun a J => c a J ∘ₗ LinearMap.funLeft Cl Cl τ, fun _ _ _ => rfl⟩
  have poly {f} (m : f ∈ ring (zeta k)) : (fun z => f (τ z)) ∈ ring (zeta k) := ring_comp m fun p => by simpa only [swap] using mem_ring (zeta k) p.swap
  have lev {f} (a : f ∈ ofLevel k (τ ⁻¹' P)) : (fun z => f (τ z)) ∈ ofLevel k P := mem_ofLevel.2 ((mem_ofLevel.1 a).imp fun _ => an _ f)
  refine ⟨ν, ‹_›, fun a z => β a (τ z), d, C, ⟨fun z m w e => h.periodic (τ z) m (τ w) fun p => by rw [swap, swap, e],
    h.bdd.imp fun _ => .imp_right fun b z m => (le z).trans (b (τ z) m), fun i => poly (h.Z_mem i), fun a => poly (h.β_mem a), fun i z => h.Z_le i (τ z),
    fun a z => h.β_le a (τ z), h.one_le, fun a p o q l => ?_, fun a => ?_, fun F a p z o => ?_, fun a i I J => ?_, h.rational.mono fun _ r f a => ?_,
    h.fixes.mono fun _ f σ y z e => @f σ (τ y) (τ z) fun p => by simpa only [swap] using e p.swap⟩, ?_⟩ <;> simp only [e]
  · exact h.le (lev a) p o q fun z m => l (τ z) (by simpa [inner, inv] using m)
  · exact h.tendsto (lev a)
  · simpa only [inv] using h.rest F (lev a) p (τ z) o
  · exact Eq.trans (congrArg (c i J) (funext fun z => by simp [power_apply, inv])) (h.shift (lev a) i I J)
  · exact r _ (an _ f a)
  · simpa only [inv] using h.trace

theorem HasDegree.transpose (h : HasDegree P Z k m) : HasDegree (Shtuka.transpose ⁻¹' P) (fun i z => Z i z.transpose) k m :=
  h.flip (τ := Shtuka.transpose) (by simp) (by simp [zeta]) (fun z => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by simpa using entry_le (z := z.transpose) le_rfl j i) fun _ _ => analytic_transpose

theorem HasDegree.reindex (h : HasDegree P Z k m) (e : ι' ≃ ι) : HasDegree P (fun i => Z (e i)) k m := by
  obtain ⟨ν, _, β, c, C, h⟩ := h
  have pw {M : Type} [CommMonoid M] (x : ι → M) (J) : power x (.equivMapDomain e J) = power (fun i => x (e i)) J := by simp [power, ← e.prod_comp]
  let E := Finsupp.equivCongrLeft (M := ℕ) e
  have hE (J) : E J = .equivMapDomain e J := rfl
  refine ⟨ν, ‹_›, β, fun a J => c a (E J), C, ⟨h.periodic, h.bdd, fun _ => h.Z_mem _, h.β_mem, fun _ => h.Z_le _, h.β_le, h.one_le, fun {f ε r B} a p o q l i J => ?_,
    fun a i => (h.tendsto a i).comp E.injective.tendsto_cofinite, fun F a p z o l => ?_, fun a i I J => ?_, h.rational.mono fun _ r f a i _ => r f a i _, h.fixes⟩,
    by simpa [hE] using h.trace⟩
  · simpa [hE, pw] using h.le (r := fun i => r (e.symm i)) a p (fun _ => o _) q (fun z m => l z ⟨m.1, fun i => by simpa using m.2 (e i)⟩) i (E J)
  · simpa only [Finset.sum_map, Equiv.coe_toEmbedding, hE, pw] using h.rest (F.map E.toEmbedding) a p z o fun i => E.surjective.forall.2 fun J n => by
      simpa only [hE, pw] using l i J (mt (Finset.mem_map_of_mem E.toEmbedding) n)
  · have le : E I ≤ E J ↔ I ≤ J := by simp [hE, Finsupp.le_def, e.surjective.forall]
    rw [← pw, ← hE, h.shift a, show E J - E I = E (J - I) by ext; simp [hE]]
    split_ifs <;> simp_all

theorem HasMass.transpose (h : HasMass P ρ μ) : HasMass (Shtuka.transpose ⁻¹' P) (fun i z => ρ i z.transpose) μ := fun ε p =>
  let ⟨Z, a, d⟩ := h ε p; ⟨fun i z => Z i z.transpose, fun i _ => a i _, d.mono fun _ => .imp fun _ => .imp_left .transpose⟩

theorem HasMass.reindex (h : HasMass P ρ μ) (e : ι' ≃ ι) : HasMass P (fun i => ρ (e i)) μ := fun ε p =>
  let ⟨Z, a, d⟩ := h ε p; ⟨fun i => Z (e i), fun _ => a _, d.mono fun _ => .imp fun _ => .imp_left (·.reindex e)⟩

theorem HasMass.of_near (h : ∀ ε ∈ Ioo 0 1, ∃ (σ : ι → _) (μ : _), HasMass P σ μ ∧ ∀ i, ∀ z ∈ P, max (σ i z) ε = max (ρ i z) ε) : ∃ μ, HasMass P ρ μ := by
  obtain ⟨σ, μ, a, e⟩ := h _ ⟨one_half_pos, one_half_lt_one⟩
  refine ⟨μ, fun ε p => ?_⟩
  obtain ⟨δ, p, l⟩ := exists_between (lt_min p one_half_pos)
  rw [lt_min_iff] at l
  obtain ⟨τ, _, b, e'⟩ := h δ ⟨p, l.2.trans one_half_lt_one⟩
  obtain ⟨Z, A, d⟩ := b δ p
  have key {ε} (l : δ ≤ ε) : Agrees P ρ ε Z := fun i z m => by simpa [max_assoc, l] using congr(max $((A i z m).trans (e' i z m)) ε)
  exact ⟨Z, key l.1.le, d.mono fun _ => .imp fun _ d => ⟨d.1, a.degree one_half_lt_one (fun i z m => (key l.2.le i z m).trans (e i z m).symm) d.1⟩⟩

end

theorem Mass.isSize_norm (h : Local.Saturated Y u) {F} (m : F ∈ both n u) : IsSize Y u fun y z => ‖F (y, z)‖ := fun R l =>
  let ⟨_, r⟩ := (eventually_regular (P := fun _ => {z | ‖z.entry‖ ≤ R}) h.le l (fun _ _ _ => id) m).exists
  let ⟨_, _, b⟩ := (regular.closed r).1
  (Local.isAbs_norm (Local.limits.of_mem m b)).congr fun _ _ => norm_toC _

theorem Mass.snd_both {f} (m : f ∈ polyAlg n) : (fun p => f p.2) ∈ both n u := Algebra.subset_adjoin (.inr ⟨f, m, rfl⟩)

variable [NeZero n] {P : S → Set (Pt n)} {ρ : S → ι → Pt n → ℝ} {y : S}

namespace Pieces
variable (h : Pieces Y u P ρ) (m : y ∈ Y)
include h m

theorem affinoid_of_bounded (b : Leaf.Bounded (P y)) : Affinoid (P y) := by
  obtain ⟨V, a, sub⟩ := b.exists_affinoid
  obtain ⟨R, o, bdd⟩ := a.bounded.inside
  obtain ⟨J, _, φ, size, sel⟩ := h.select
  choose E mem same using fun j => (show IsSize Y u (Sum.elim φ (fun i y => ρ y i) j) from j.rec size h.size).exists_coords h.saturated o one_pos
  have key (z) (o : z ∈ V) : (∀ j, ‖E j (y, z)‖ ≤ ‖(1 : Cl)‖) ↔ z ∈ P y := by
    simp only [norm_one, le_iff_of_max (same _ y m z (bdd z o)) le_rfl]; rw [(sel y m).1]; exact Sum.forall
  convert a.sep (f := 1) (g := fun j z => E j (y, z)) (analytic V).one_mem (fun j => (mem j).exists.elim fun k i =>
    (eventually_polys (fibre_mem i y)).exists.elim fun _ i => ⟨_, .of_polys i⟩) one_pos (by simp) using 1
  exact ext fun z => ⟨fun o => ⟨sub o, (key z (sub o)).2 o⟩, fun o => (key z o.1).1 o.2⟩

theorem transposed (γ : SL(n, ℚ_[ℓ])) (b : Leaf.Bounded (γ • Shtuka.transpose ⁻¹' P y))
    (smooth : ∃ j, ∃ c > 0, ∀ z ∈ γ • Shtuka.transpose ⁻¹' P y, c ≤ ‖form (.of z.log) j‖) :
    Pieces Y u (fun _ => γ • Shtuka.transpose ⁻¹' P y) fun _ i z => ρ y i (γ⁻¹ • z).transpose := by
  have pull {σ : S → Pt n → ℝ} (a : IsSize Y u σ) : IsSize Y u fun _ z => σ y (γ⁻¹ • z).transpose := fun R l ε p => by
    obtain ⟨Q, b, Q₀, Q₁⟩ := ((eventually_all.2 fun p : Fin n × Fin n => Local.eventually_smul_bdd Cl l (γ⁻¹.1 p.1 p.2)).and (Ioo_mem_nhdsLT one_pos)).exists
    obtain ⟨G, i, e⟩ := a.exists_coords h.saturated Q₁ p
    obtain ⟨k, i⟩ := i.exists
    have E (z : Pt n) (i j) : (γ⁻¹ • z).transpose.entry i j = ∑ a, γ⁻¹.1 j a • z.entry a i := z.site_apply ..
    have i := ring_comp (A := polyAlg n) (φ := fun z => (γ⁻¹ • z).transpose) (fibre_mem i y) fun q => by
      simpa only [zeta, E, Roots.sum_apply, Roots.smul_apply, Finset.prod_fn] using
        (polyAlg n).prod_mem (t := .univ) fun a _ => Local.entry_mem_polyAlg a q.1 (γ⁻¹.1 q.2 a * (ℓ : ℚ_[ℓ])⁻¹ ^ k)
    refine (isSize_norm h.saturated (snd_both i) R l ε p).imp fun _ => .imp_right fun k q o => (k q o).trans (e y m _ ?_)
    simp only [pi_norm_le_iff_of_nonempty, E]
    exact fun i j => sum_le Q₀.le fun a => (b (j, a) (q.2.entry a i) (entry_le (z := q.2) o.2 a i) :)
  obtain ⟨J, _, φ, size, sel⟩ := h.select
  exact ⟨h.saturated, h.card, fun _ _ _ => h.nonneg .., fun i => pull (h.size i), b.inside.imp fun _ => .imp_right fun k _ _ => k,
    smooth.imp fun _ => .imp fun _ => .imp_right fun k _ _ => k, J, ‹_›, _, fun j => pull (size j), fun _ _ =>
      ⟨ext fun z => mem_smul_set_iff_inv_smul_mem.trans (Set.ext_iff.1 (sel y m).1 _), fun z o => (sel y m).2 _ (mem_smul_set_iff_inv_smul_mem.1 o)⟩⟩

theorem inside (b : Leaf.Bounded (P y)) {σ : ι' → Pt n → ℝ} (card : Nat.card ι' + 1 = 2 * n)
    (size : ∀ i, ∀ ε > 0, ∃ g, Analytic (P y) g ∧ ∀ z ∈ P y, max ‖g z‖ ε = max (σ i z) ε) (lt : ∀ z ∈ {z ∈ P y | ∀ i, σ i z ≤ 1}, ∀ i, ρ y i z < 1) :
    Affinoid {z ∈ P y | ∀ i, σ i z ≤ 1} ∧ ∃ μ, HasMass {z ∈ P y | ∀ i, σ i z ≤ 1} σ μ := by
  have poly {k G} (i : G ∈ ring (coords n u k)) : IsSize Y u fun _ z => ‖G (y, z)‖ := by
    have l : ring (zeta k) ≤ polyAlg n := Algebra.adjoin_le (range_subset_iff.2 fun p => Local.entry_mem_polyAlg p.1 p.2 _)
    exact isSize_norm (F := fun p => G (y, p.2)) h.saturated (snd_both (f := fun z => G (y, z)) (l (fibre_mem i y)))
  have const {σ : S → Pt n → ℝ} (a : IsSize Y u σ) : IsSize Y u fun _ => σ y := fun R l ε p =>
    let ⟨_, i, e⟩ := a.exists_coords h.saturated l p; let ⟨_, i⟩ := i.exists
    (poly i R l ε p).imp fun _ => .imp_right fun k q o => (k q o).trans (e y m _ o.2)
  have key (ε) (o : ε ∈ Ioo 0 1) : ∃ τ : ι' → Pt n → ℝ, Pieces Y u (fun _ => {z ∈ P y | ∀ i, σ i z ≤ 1}) (fun _ => τ) ∧ ∀ i, ∀ z ∈ P y, max (τ i z) ε = max (σ i z) ε := by
    obtain ⟨J, _, φ, old, sel⟩ := h.select
    have one : Pieces Y u (fun _ => P y) fun _ => ρ y := ⟨h.saturated, h.card, fun _ => h.nonneg y, fun i => const (h.size i), h.bdd.imp fun _ => .imp_right fun k _ _ => k y m,
      h.smooth.imp fun _ => .imp fun _ => .imp_right fun k _ _ => k y m, J, ‹_›, _, fun j => const (old j), fun _ _ => sel y m⟩
    have (i : ι') : ∃ k, ∃ G ∈ ring (coords n u k), ∀ z ∈ P y, max ‖G (y, z)‖ ε = max (σ i z) ε := by
      obtain ⟨g, ⟨s, a⟩, e⟩ := size i ε o.1
      obtain ⟨k, le, H⟩ := ((eventually_ge_atTop s.2).and one.closed_snd).exists
      obtain ⟨G, i, l⟩ := (H g (mem_ofLevel.2 ⟨s.1, (a.mono (t := (s.1, k)) ⟨le_rfl, le⟩).subset (iUnion₂_subset fun _ _ => subset_rfl)⟩)).2 ε o.1
      exact ⟨k, G, i, fun z o => (Local.max_of_near (l (y, z) ⟨m, o⟩)).trans (e z o)⟩
    choose k G i e using this
    refine ⟨_, ⟨h.saturated, card, fun _ _ _ => norm_nonneg _, fun j => poly (i j), h.bdd.imp fun _ => .imp_right fun k _ _ z o => k y m z o.1,
      h.smooth.imp fun _ => .imp fun _ => .imp_right fun k _ _ z o => k y m z o.1, J ⊕ ι, inferInstance, Sum.elim (fun j _ => φ j y) fun i _ => ρ y i,
      Sum.rec (fun j => const (old j)) fun i => const (h.size i), fun _ _ => ⟨ext fun z => ?_, fun z o => Sum.rec ((sel y m).2 z o.1) (lt z o)⟩⟩, e⟩
    exact (and_congr_right fun a => forall_congr' fun i => (le_iff_of_max (e i z a) o.2.le).symm).trans
      (and_congr_left' ((Set.ext_iff.1 (sel y m).1 z).trans (by simp)))
  obtain ⟨_, a, -⟩ := key _ ⟨one_half_pos, one_half_lt_one⟩
  exact ⟨a.affinoid_of_bounded m (b.subset (sep_subset _ _)), HasMass.of_near fun ε o => let ⟨τ, a, e⟩ := key ε o; ⟨τ, _, a.hasMass m, fun i z o => e i z o.1⟩⟩

end Pieces
end SteinbergForms.Filling.Cells
