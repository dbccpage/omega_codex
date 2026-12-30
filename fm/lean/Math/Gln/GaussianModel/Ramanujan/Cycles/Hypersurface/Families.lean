import Gln.GaussianModel.Ramanujan.Variety.Constructions
import Gln.GaussianModel.Ramanujan.Variety.LocalProperties

noncomputable section
namespace RamanujanBound.Variety
variable {k : Type} [CommRing k] {X V W : Variety k} {σ : Type}

@[simps] def System.pullback (S : V.System σ) (f : Map W V) : W.System σ where
  deg := f.deg S.deg
  val s := f.ring (S.val s)
  mem s := f.map_mem (S.mem s)
  irr_le := f.irr_le.trans <| Ideal.radical_le_radical_iff.2 <| (Ideal.map_mono S.irr_le).trans <| (Ideal.map_radical_le _).trans <| by
    rw [Ideal.map_span, ← Set.range_comp]; rfl

variable (V) in
structure Params where
  ι : Type
  τ : Type
  [blocks : Fintype ι]
  [eqns : Fintype τ]
  block : τ → ι
  deg : ι → V.G
  lead : ι → V.A
  eqn : τ → V.A
  lead_mem (j : ι) : lead j ∈ V.deg (deg j)
  eqn_mem (v : τ) : eqn v ∈ V.deg (deg (block v))
  free (x : V.Point) (j : ι) : lead j ∈ x.ideal → ∃ v, block v = j ∧ eqn v ∉ x.ideal

attribute [instance] Params.blocks Params.eqns

namespace Params
variable (B B' : V.Params)

variable (V) in
abbrev empty : V.Params := ⟨Empty, Empty, id, Empty.elim, Empty.elim, Empty.elim, nofun, nofun, nofun⟩

abbrev single [Fintype σ] (S : V.System (Option σ)) : V.Params where
  ι := Unit
  τ := σ
  block _ := ()
  deg _ := S.deg
  lead _ := S.val none
  eqn v := S.val v
  lead_mem _ := S.mem _
  eqn_mem _ := S.mem _
  free x _ h := by
    by_contra! n
    refine x.relevant (S.irr_le.trans (x.isPrime.radical_le_iff.2 (Ideal.span_le.2 ?_)))
    rintro _ ⟨_ | v, rfl⟩
    exacts [h, n v rfl]

abbrev sum : V.Params where
  ι := B.ι ⊕ B'.ι
  τ := B.τ ⊕ B'.τ
  block := Sum.map B.block B'.block
  deg := Sum.elim B.deg B'.deg
  lead := Sum.elim B.lead B'.lead
  eqn := Sum.elim B.eqn B'.eqn
  lead_mem := Sum.rec B.lead_mem B'.lead_mem
  eqn_mem := Sum.rec B.eqn_mem B'.eqn_mem
  free x := by simpa using ⟨B.free x, B'.free x⟩

abbrev comap (f : Map W V) : W.Params where
  ι := B.ι
  τ := B.τ
  block := B.block
  deg j := f.deg (B.deg j)
  lead j := f.ring (B.lead j)
  eqn v := f.ring (B.eqn v)
  lead_mem j := f.map_mem (B.lead_mem j)
  eqn_mem v := f.map_mem (B.eqn_mem v)
  free x j := by simpa only [f.mem_pt (B.lead_mem _), f.mem_pt (B.eqn_mem _)] using B.free (f.pt x) j

@[simps] def form (v : B.τ) : V.Form := ⟨_, _, B.eqn_mem v⟩

def forms : List V.Form := Finset.univ.toList.map B.form

def ideal : Ideal V.A := .span (.range B.eqn)

instance : V.Homog B.ideal := V.homog_span (Set.forall_mem_range.2 fun v => ⟨_, B.eqn_mem v⟩)

@[simp] theorem length_forms : B.forms.length = Fintype.card B.τ := by simp [forms]
@[simp] theorem ofList_forms : Ideal.ofList (B.forms.map Form.val) = B.ideal := by simp [forms, ideal, Ideal.ofList, Set.range]
theorem ideal_le {I : Ideal V.A} : B.ideal ≤ I ↔ ∀ v, B.eqn v ∈ I := Ideal.span_le.trans Set.range_subset_iff
theorem ideal_sum : (B.sum B').ideal = B.ideal ⊔ B'.ideal := by simp [ideal, Ideal.span_union]
theorem ideal_comap (f : Map W V) : (B.comap f).ideal = B.ideal.map f.ring := by rw [ideal, ideal, Ideal.map_span, ← Set.range_comp]; rfl
@[simp] theorem forms_empty : (empty V).forms = [] := by simp [forms]
theorem forms_comap (f : Map W V) : (B.comap f).forms = B.forms.map f.form := by rw [forms, forms, List.map_map]; rfl

theorem forms_perm {l : List B.τ} (n : l.Nodup) (h : ∀ v, v ∈ l) : B.forms.Perm (l.map B.form) :=
  .map _ ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) n).2 (by simpa))

theorem forms_sum : (B.sum B').forms.Perm (B.forms ++ B'.forms) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add]
  simp only [forms, ← Multiset.map_coe, Finset.coe_toList, ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum]
  rfl

def Regular : Prop := V.RegularSeq V.A (B.forms.map Form.val)

def Transverse (y : V.Point) : Prop := ∀ a : B.τ → V.A, ∑ v, a v * B.eqn v ∈ y.ideal ^ 2 → ∀ v, a v ∈ y.ideal

def Dominant (f : Map V X) : Prop :=
  ∀ (g : X.G) (d : B.ι →₀ ℕ) (G : MvPolynomial (B.ι ⊕ B.τ) X.A), (∀ m, G.coeff m ∈ X.deg g) →
    G.IsWeightedHomogeneous (fun v => Finsupp.single (Sum.elim id B.block v) 1) d →
    G.eval₂ f.ring (Sum.elim B.lead B.eqn) ∈ V.torsion V.A → ∀ m, G.coeff m ∈ X.torsion X.A

variable {B}

theorem transverse_of_derivation {y : V.Point} (l : B.ideal ≤ y.ideal)
    (h : ∀ v, ∃ D : Derivation k V.A y.ideal.ResidueField, ∀ u, D (B.eqn u) = 0 ↔ u ≠ v) : B.Transverse y := fun a ha v => by
  obtain ⟨D, hD⟩ := h v
  have z {b} (hb : b ∈ y.ideal) (r : y.ideal.ResidueField) : b • r = 0 := by simp [Algebra.smul_def, hb]
  have e : D (∑ v, a v * B.eqn v) = 0 := Submodule.mul_induction_on (C := (D · = 0)) (sq y.ideal ▸ ha)
    (fun b hb c hc => by simp [z hb, z hc]) (by simp +contextual)
  simp only [map_sum, Derivation.leibniz, z (B.ideal_le.1 l _), add_zero] at e
  rw [Fintype.sum_eq_single v fun u n => by simp [(hD u).2 n]] at e
  simpa [Algebra.smul_def, hD] using e

theorem dominant_of_point {f : Map V X} (y : V.Point)
    (h : ∀ G : MvPolynomial (B.ι ⊕ B.τ) X.A, G.eval₂ f.ring (Sum.elim B.lead B.eqn) ∈ y.ideal → ∀ m, G.coeff m ∈ X.torsion X.A) :
    B.Dominant f := fun _ _ G _ _ t => h G <| by
  obtain ⟨a, ha, n⟩ := SetLike.not_le_iff_exists.1 y.relevant
  obtain ⟨i, e⟩ := t a ha
  exact (y.isPrime.mem_or_mem_of_mul_eq_zero e).resolve_left fun m => n (y.isPrime.mem_of_pow_mem _ m)

end Params
end RamanujanBound.Variety
