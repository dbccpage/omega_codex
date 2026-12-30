import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Constants
import Gln.GaussianModel.SteinbergRankThree.Frames.RationalField
import Gln.GaussianModel.SteinbergRankThree.Frames.Model
import Gln.GaussianModel.SteinbergRankThree.Shimura.FrobeniusFlow

noncomputable section
namespace SteinbergRankThree.GenericPointFieldData
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Coordinates Filter Topology

variable [Datum] {Z : GaussianFoundations.Flow} {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [IsRich M] [Tensor K] [ValuedField K] [AdicField σ K]
  {W : Weil Z} {ρ : Action Z M} {j : SitedFieldEmbedding M K} {S₀ : Surface K 𝔾 Lam.Point} (R : GenericPointFieldData W ρ j S₀) {ι : Type} [Finite ι]

omit [IsRich M] in
theorem const_le : R.emb.range ≤ R.v.const := by rintro _ _ _ ⟨X, -, rfl⟩; exact R.under.const ⟨j X, trivial, rfl⟩

omit [IsRich M] in
theorem gen_mem (a) : R.field (R.gen a) := (SubField.adjoin_le.1 le_rfl).2 a

omit [IsRich M] in
theorem field_le : R.field ≤ R.v.field := SubField.adjoin_le.2 ⟨R.const_le.trans R.v.const_le, fun a => (R.hasValue a).field⟩

theorem act_translate {g : 𝔾} {φ : W.pairs} (e : φ.1 = (1, g.1)) {X : R.Ω.Sub ι} (m : R.field X) : R.act φ X = R.v.act g X := by
  refine PartialFieldEmb.ext_adjoin (R.act φ) ((R.v.act g).restrict R.field_le) (fun X c => ?_) (fun a => ?_) m <;> show R.act φ _ = R.v.act g _
  · rw [R.v.act_const _ (R.const_le c)]
    obtain ⟨X, -, rfl⟩ := c
    simp [e, ρ.one_apply]
  · rw [act_gen, gen, gen, Presents.act_value R.presents R.under]
    simp [reader, e, Reader.translate_scale, Reader.translate_mul]

@[simps const field act scaling Fr] def symmetries : R.v.Symmetries W.pairs :=
  have aut s g : (scaling (W.Fr s).1).aut g = g := Subtype.ext (by simp [mul_assoc, ← W.Fr_snd_comm s g])
  let pair (g : 𝔾) : W.pairs := ⟨(1, g.1), Weil.one_mem_pairs.2 g.2⟩
  { const := R.emb.range
    field := R.field
    le := SubField.le_adjoin ..
    const_le := R.const_le
    field_le := R.field_le
    rich := R.emb.rich_range
    swaps := R.swaps
    act := R.act
    act_const := by rintro _ _ φ _ ⟨X, -, rfl⟩; simp
    scaling φ := scaling φ.1
    scale_mul := by simp [Real.exp_add]
    aut_mul _ _ _ := Subtype.ext (by simp [mul_assoc])
    flow {t} p := ⟨W.Fr (Real.log t), by simp [Real.exp_log p], aut _⟩
    translate g := ⟨pair g, Scaling.ext (by simp [pair]) (ContinuousMulEquiv.ext fun _ => Subtype.ext (by simp [pair]; rfl)), R.act_translate rfl⟩
    act_act φ g X m := by
      rw [← R.act_translate (φ := pair g) rfl m, ← R.act_translate (φ := pair _) rfl (R.act.mem φ m), ← R.act.mul_apply _ _ m, ← R.act.mul_apply _ _ m]
      exact congrArg (R.act · X) (Subtype.ext (Prod.ext (by simp [pair]) (by simp [pair, mul_assoc])))
    Fr := W.Fr
    Fr_add := W.Fr_add
    Fr_comm := W.Fr_comm
    scale_Fr := by simp
    aut_Fr := aut }

theorem _root_.SteinbergRankThree.Coordinates.Reader.atPoint_central (q : Reader K) (b : Eˣ) :
    (q.translate (central (Units.map (algebraMap E Scal).toMonoidHom b))).atPoint = q.atPoint := by
  let δ : Dˣ := Units.map (algebraMap E D).toMonoidHom b
  have e (g : Addrˣ) : g * central (Units.map (algebraMap E Scal).toMonoidHom b) = unitAddr δ * g := Units.ext (by simp [δ, Algebra.commutes])
  refine funext (Quotient.ind fun y => ?_)
  simp only [Reader.atPoint, Quotient.lift_mk]
  rw [← Reader.coord_mul, e, ← q.coord_units δ y.1.1⁻¹, (Half.Hs.mem_field_iff (δ := δ)).1 (y.2.field.algebraMap_mem b)]

theorem exists_compact_Fr (a : R.Index) : ∃ C, IsCompact C ∧ ∀ s, ∃ g ∈ C, R.act (W.Fr s) (R.gen a) = R.gen (a.1, a.2.1 + s, g) := by
  obtain ⟨C, c, k⟩ := Away.exists_compact_units Datum.lam
  refine ⟨(central · * a.2.2) '' C, c.image (continuous_central.mul continuous_const), fun s => ?_⟩
  obtain ⟨t, e⟩ := W.Fr_snd s
  obtain ⟨b, m⟩ := k t⁻¹
  refine ⟨_, Set.mem_image_of_mem _ m, ?_⟩
  rw [act_gen]
  simp only [gen, reader, ← Reader.translate_scale, Scaled.move, e, W.Fr_fst, Z.pos_real]
  rw [mul_comm t⁻¹, map_mul, mul_assoc, Reader.translate_mul _ (central _), Reader.atPoint_central, map_inv]

theorem bounded (a) : R.symmetries.Bounded (R.gen a) := by
  refine ⟨R.gen_mem a, fun φ => ?_⟩
  obtain ⟨𝒦, c, k⟩ := R.exists_compact_Fr (a.1, Scaled.move φ.1 a.2)
  obtain ⟨C, tame⟩ := Presents.tame R.presents R.under (a.1.1.map j) c
  refine ⟨Real.exp (a.2.1 + Z.pos φ.1.1) * C, fun s T m o => ?_⟩
  obtain ⟨g, n, e⟩ := k s
  replace o := (R.act (φ * W.Fr s)).on (R.gen_mem a) o
  show R.v.deficit T (R.act (φ * W.Fr s) _) ≤ _
  rw [R.act.mul_apply _ _ (R.gen_mem a), act_gen, e] at o ⊢
  exact ((tame g n).deficit_le _ m o).trans_eq (by simp [Real.exp_add _ s, mul_right_comm])

end SteinbergRankThree.GenericPointFieldData
