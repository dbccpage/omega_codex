import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Model

noncomputable section
namespace SteinbergRankThree.GenericPointFieldData
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Coordinates Filter Topology

variable [Datum] {Z : GaussianFoundations.Flow} {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [IsRich M] [Tensor K] [ValuedField K] [AdicField σ K]
  {W : Weil Z} {ρ : Action Z M} {j : SitedFieldEmbedding M K} {S₀ : Surface K 𝔾 Lam.Point} (R : GenericPointFieldData W ρ j S₀) {ι : Type} [Finite ι]

def special (y : CMPoint) (a : R.Index) : M.Sub Unit := (R.isRational a.1).val y a.2

theorem emb_special (y a) : R.emb (R.special y a) = R.e.emb ((R.reader a).atPoint (CMPoint.toLam y)) :=
  R.e.emb.eq_iff.2 (((R.isRational a.1).map_val y a.2).trans (R.reader_atPoint_toLam a y).symm)

theorem act_special {φ y y'} (m : W.Moves φ y y') (a) : ρ φ.1 (R.special y a) = R.special y' (a.1, Scaled.move φ a.2) :=
  (R.isRational a.1).act_val m _

theorem eventually_near {A : R.Ω.Sub ι} {Y} (h : R.v.Values A Y) {n : ℕ} {p : Fin n → Equiv.Perm Site} {a : Fin n → R.Index} {N ε}
    (d : dist A ((R.emb N).relImage (.pi fun i => perm (p i) (R.gen (a i)))) < ε) :
    ∀ᶠ y in R.S.generic.comap R.cm, dist (Y (R.cm y)) (R.emb (N.relImage (.pi fun i => perm (p i) (R.special y (a i))))) ≤ ε := by
  have v : R.e.HasValue R.v (fun x => (j N).relImage (.pi fun i => perm (p i) ((R.reader (a i)).atPoint x))) ((R.emb N).relImage _) :=
    (((Surface.Ext.HasValue.pi fun i => (R.hasValue (a i)).copy (p i)).comap _).inf (R.under.hasValue _)).map _
  have t := ((R.e.tendsToType R.v).tendsto_dist (Surface.Ext.tracks_of_values h) v).eventually_le_const d
  rw [← R.e.comap_generic] at t
  refine ((t.comap CMPoint.toLam).filter_mono comap_comap.ge).mono fun y l => le_of_eq_of_le (congrArg _ ?_) l
  simp only [Hom.map_relImage, Lax.map_pi, SitedFieldEmbedding.map_perm, emb_special]; rfl

theorem values {A : R.Ω.Sub ι} {Y} (a : R.field A) (h : R.v.Values A Y) : ∀ ε > 0, ∃ᶠ x in R.S.generic, ∃ C, R.emb.range C ∧ dist (Y x) C ≤ ε := by
  intro ε pos
  obtain ⟨n, p, g, _, ⟨N, -, rfl⟩, d⟩ := SubField.exists_expr_pi a pos
  have := (R.isGeneric R.lam).neBot
  exact tendsto_comap.frequently ((R.eventually_near h d).mono fun y l => ⟨_, ⟨_, trivial, rfl⟩, l⟩).frequently

theorem moves {y y'} (φ : W.pairs) (m : W.Moves φ y y') (ι : Type) [Finite ι] (A : R.Ω.Sub ι) (Y Y') (a : R.field A) (h : R.v.Values A Y)
    (h' : R.v.Values (R.act φ A) Y') : ∀ s ∈ R.S.generic, ∀ ε > 0, ∃ (g : 𝔾) (C : R.Ω.Sub ι), R.emb.range C ∧ g • R.cm y ∈ s ∧
      (scaling φ.1).aut g • R.cm y' ∈ s ∧ dist (Y (g • R.cm y)) C ≤ ε ∧ dist (Y' ((scaling φ.1).aut g • R.cm y')) (R.act φ C) ≤ ε := by
  intro s mem ε pos
  obtain ⟨n, p, b, _, ⟨N, -, rfl⟩, d⟩ := SubField.exists_expr_pi a pos
  have gen i : R.field (R.gen (b i)) := SubField.adjoin_self _ R.gen _
  have copy i := R.field.perm_mem (p i) (gen i)
  have const : R.field (R.emb N) := SubField.adjoin_const ⟨N, trivial, rfl⟩
  have d' := ((R.act φ).dist_eq a (R.field.relImage const (R.field.pi copy))).trans_lt d
  simp only [(R.act φ).map_relImage const (R.field.pi copy), (R.act φ).map_pi copy, (R.act φ).map_perm _ (gen _), act_emb, act_gen] at d'
  obtain ⟨g, ⟨s, l, -⟩, s', -, l'⟩ := (R.isGeneric R.lam).exists_smul (Gt.conj φ.1.2⁻¹).toMulEquiv y y'
    (inter_mem (preimage_mem_comap mem) ((R.eventually_near h d).and (R.eventually_near h' d')))
  have k := R.act_special (m.smul (g := g) (g' := Gt.conj φ.1.2⁻¹ g) (by simp [mul_assoc]))
  simp only [← map_smul R.cm]
  refine ⟨g, _, ⟨_, trivial, rfl⟩, s, s', l, le_of_eq_of_le (congrArg _ ((R.act_emb ..).trans (congrArg _ ?_))) l'⟩
  simp only [Hom.map_relImage, Lax.map_pi, SitedFieldEmbedding.map_perm, k]; rfl

end SteinbergRankThree.GenericPointFieldData
