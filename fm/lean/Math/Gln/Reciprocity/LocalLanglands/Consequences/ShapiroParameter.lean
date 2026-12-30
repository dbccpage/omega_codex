import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions
import Gln.Reciprocity.LocalLanglands.Consequences.ShapiroCocycle

open NumberField Matrix
open scoped Classical ComplexConjugate Pointwise

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory.FunctorialityConsequences
open WeilDeligneTheory (WW)
open CharactersWithLocalConditions (Fld Gal)

theorem shapiro {D : Datum} (B : Base D) (k : Fld) {s : ℕ} (E : Fin s → Fld) [∀ i, NumberField (E i)] (n : Fin s → ℕ) (ρ : ∀ i, D.Z → Mat (n i))
    (hρ : ∀ i, D.IsRep (inc (E i)) (ρ i)) : ∃ Φ : (Gal k).comap D.gal →* LGroup k E n, (∀ h, ((Φ h).right : GQ) = D.gal h) ∧
      (Continuous fun h => ((Φ h).left, (Φ h).right)) ∧
      ∀ (h : (Gal k).comap D.gal) i (t : Gal k) z, D.gal z = t → (t : GQ)⁻¹ * D.gal h * t ∈ Gal (E i) → ((Φ h).left i t).val.trace = (ρ i (z⁻¹ * h * z)).trace := by
  have H : ∀ i g, D.H (inc (E i)) g ↔ D.gal g ∈ Gal (E i) := fun i => ((B.bridge (E i)).2 D).1
  have hm : ∀ i g h, D.gal g ∈ Gal (E i) → D.gal h ∈ Gal (E i) → ρ i (g * h) = ρ i g * ρ i h := fun i g h a b => (hρ i).mul g h ((H i g).2 a) ((H i h).2 b)
  have ex : ∀ i (t : Emb k (E i)), ∃ z, D.gal z = t.out := fun i t => D.onto _
  choose y hy using ex
  let U : (Gal k).comap D.gal → Dual k E n := fun h i t =>
    ⟨ρ i (cosetRepresentativeCocycle (y i) h t), Matrix.mem_unitaryGroup_iff'.2 ((hρ i).unitary _ ((H i _).2 (cosetCocycle_mem₂ (hy i) h t)))⟩
  refine ⟨MonoidHom.mk' (fun h => ⟨U h, D.gal.subgroupComap (Gal k) h⟩) fun h h' => ?_, fun h => rfl, ?_, fun h i t z hz ht => ?_⟩
  · refine SemidirectProduct.ext (funext fun i => funext fun t => Subtype.ext ?_) (map_mul _ _ _)
    change ρ i (cosetRepresentativeCocycle (y i) (h * h') t) = ρ i (cosetRepresentativeCocycle (y i) h t) * ρ i (cosetRepresentativeCocycle (y i) h' ((D.gal.subgroupComap (Gal k) h)⁻¹ • t))
    rw [cosetCocycle_mul₃, hm i _ _ (cosetCocycle_mem₂ (hy i) _ _) (cosetCocycle_mem₂ (hy i) _ _)]
  · refine Continuous.prodMk (continuous_pi fun i => continuous_pi fun t => Continuous.subtype_mk ?_ _)
      (Continuous.subtype_mk (B.weil.galCont.comp continuous_subtype_val) _)
    have ho : IsOpen {g | D.gal g ∈ Gal (E i)} := by simpa only [H i] using B.weil.isOpen (E i) (inc (E i))
    exact (hρ i).cont.comp_continuous (continuous_cosetCocycle (hy i) ho t) fun h => (H i _).2 (cosetCocycle_mem₂ (hy i) h t)
  · exact trace_coc_eq_trace_conj (hy i) (hρ i).one (hm i) h t z hz ht

theorem isRep {D : Datum} (B : Base D) (k : Fld) [NumberField k] {m : ℕ} (r : (Gal k).comap D.gal →* unitaryGroup (Fin m) ℂ) (hr : Continuous r) :
    ∃ R : D.Z → Mat m, D.IsRep (inc k) R ∧ ∀ h : (Gal k).comap D.gal, R h = (r h).val := by
  have H : ∀ g, D.H (inc k) g ↔ g ∈ (Gal k).comap D.gal := ((B.bridge k).2 D).1
  let R : D.Z → Mat m := fun g => if h : g ∈ (Gal k).comap D.gal then (r ⟨g, h⟩).val else 1
  have e : ∀ h : (Gal k).comap D.gal, R h = (r h).val := fun h => dif_pos h.2
  refine ⟨R, ⟨?_, fun g h a b => ?_, fun g a => ?_, ?_⟩, e⟩
  · exact (e 1).trans (by rw [map_one]; rfl)
  · refine (e (⟨g, (H g).1 a⟩ * ⟨h, (H h).1 b⟩)).trans ?_
    rw [map_mul, e ⟨g, (H g).1 a⟩, e ⟨h, (H h).1 b⟩]
    rfl
  · rw [e ⟨g, (H g).1 a⟩]
    exact Matrix.mem_unitaryGroup_iff'.1 (r _).2
  · have : {g | D.H (inc k) g} = ((Gal k).comap D.gal : Set D.Z) := Set.ext H
    rw [this, continuousOn_iff_continuous_restrict]
    exact (continuous_subtype_val.comp hr).congr fun h => (e h).symm

theorem conj_mem_weilGroup {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) {P : Ideal (𝓞 Qb)} (hP : P.IsMaximal) {t σ : GQ} (hP' : (t⁻¹ • P).IsMaximal) (ht : t ∈ Gal k)
    (hσ : σ ∈ WW k P) (hK : t⁻¹ * σ * t ∈ Gal K) : t⁻¹ * σ * t ∈ WW K (t⁻¹ • P) := by
  have e : WW K (t⁻¹ • P) = WW k (t⁻¹ • P) ⊓ Gal K := (LocalCoefficients.wlf.weil.sub (PolarisedDeformation.pt k _ hP') (PolarisedDeformation.pt K _ hP') ⟨h, rfl⟩).1
  rw [e]
  refine ⟨(LocalCoefficients.wlf.weil.conj (PolarisedDeformation.pt k P hP) t⁻¹ _ ((Gal k).inv_mem ht)).1.2 ?_, hK⟩
  have : t⁻¹⁻¹ * (t⁻¹ * σ * t) * t⁻¹ = σ := by group
  rw [this]
  exact hσ

theorem along_eq (D : Datum) (K : Fld) (x z : D.Z) : along (D.e.comp (D.gal x : Qb →+* Qb)) (D.gal z) K = D.emb (inc K) (x * z) := by
  ext a
  simp [along, Datum.emb]

theorem along_one (D : Datum) (K : Fld) (x : D.Z) : along (D.e.comp (D.gal x : Qb →+* Qb)) 1 K = D.emb (inc K) x := by
  rw [← map_one D.gal, along_eq, mul_one]

theorem conj_eq (D : Datum) (x : D.Z) (c : GQ) (hc : ∀ a, (D.e.comp (D.gal x : Qb →+* Qb)) (c a) = conj ((D.e.comp (D.gal x : Qb →+* Qb)) a)) :
    D.gal (x⁻¹ * D.j * x) = c := by
  have : D.gal D.j * D.gal x = D.gal x * c := AlgEquiv.ext fun a => D.e.injective ((D.j_gal (D.gal x a)).trans (hc a).symm)
  rw [map_mul, map_mul, map_inv, mul_assoc, this, inv_mul_cancel_left]

end LocalLanglandsTheory.FunctorialityConsequences
