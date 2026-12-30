import Gln.GaussianModel.SteinbergForms.Descent.Classes.RowsOfLegs
import Gln.GaussianModel.LanglandsGroup.TransferCountabilityGerms
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.UltrapowerEmbedding
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.FlatExtensions

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Nullstellensatz Maass Filter LanglandsGroupTheory LanglandsGroupTheory.Constants
open SteinbergRankThree.Constants (Enlargement)

variable {L k K : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} [Tensor k] [Complete k] [IsRich k]
  [Tensor K] [Complete K]

theorem separablyClosed (abs : IsAbsolute N) (fin : ∀ t, RankTwoForms.finitary (Θ.A t)) (hard : LanglandsGroupTheory.Hard (constants L)) (𝓔 : Enlargement N k K)
    (cl : SeparablyClosed k) : SeparablyClosed K := by
  obtain ⟨𝔽, host, new, int, flat⟩ := ((HasNeutralRetraction.host abs fin).and_eventually ((no_new_covers abs fin hard).and
    ((eventually_interpolates N fin).and (SteinbergRankThree.Constants.Small.eventually_isFlat N)))).exists
  obtain ⟨ξ, x⟩ := HasNeutralRetraction.point 𝔽
  obtain ⟨H, e, h⟩ := host (𝓔.base.comp ξ fun _ _ _ m => (x m).1)
  have le : 𝔽.field ≤ N.field := fun _ _ _ => (extends_self (𝔽 := 𝔽)).mem
  have gen : 𝓔.const.range ⊔ (𝓔.old.restrict le).range = ⊤ := by
    have : N.field ≤ 𝓔.old.preimage (𝓔.const.range ⊔ (𝓔.old.restrict le).range) := by
      refine (new ⟨L, Θ, Z, N, abs, .refl _, .id _, extends_self, fun _ _ _ _ b => ⟨b, rfl⟩⟩).1.trans_le (sup_le ?_ ?_)
      · exact fun _ _ X n => ⟨N.act.constants_le n, SubField.sup_left ⟨_, trivial, (𝓔.eq_const_base n).symm⟩⟩
      · rintro _ _ _ ⟨X, m, rfl⟩; exact ⟨le m, SubField.sup_right ⟨X, m, rfl⟩⟩
    exact top_unique (𝓔.generate.ge.trans (sup_le le_sup_left (𝓔.old.range_le.2 fun _ _ _ m => (this m).2)))
  have hi : e.range ≤ constants H.L := e.range_le.2 fun ι _ => (@h ι _).1
  have mem {ι : Type} [Finite ι] (X : k.Sub ι) := And.intro (H.N.act.constants_le (hi (e.range_self X))) fun z => H.N.act.const z (hi (e.range_self X))
  choose s hs using H.contains.onto
  obtain ⟨i, c, o⟩ := flat.exists_of_conjugate (𝓔 := ⟨𝓔.base.restrict inf_le_right, 𝓔.old.restrict le, 𝓔.const, 𝓔.act, fun _ => 𝓔.eq_const_base, gen,
      fun z _ m => 𝓔.act_original z (le m), 𝓔.act_const⟩) (H.N.field.toLin.after e fun _ _ X => (mem X).1)
    (H.N.field.toLin.comp H.emb fun _ _ _ => H.contains.mem) (fun z => (H.N.field.toLin.comp (H.N.act (s z)) fun _ _ _ => H.N.act.mem _).toSitedFieldEmbedding)
    (fun _ _ X m n => congrArg (H.N.field.toLin ·) (((@h _ _).2 m n).trans (congrArg (e <| 𝓔.base ·) ((x m).2 n)))) (fun z X => H.N.field.incl.eq_iff.1 (by simp only [PartialFieldEmb.after_apply, PartialFieldEmb.toFEmb_apply, SubField.incl_toLin (mem X).1]; exact (congrArg (fun X => H.N.field.incl (H.N.field.toLin X)) ((mem X).2 _)).trans (SubField.incl_toLin (mem X).1)))
    fun z A m => congrArg (H.N.field.toLin ·) <|
      show H.N.act (s z) (H.N.field.incl (H.N.field.toLin (H.emb A))) = _ by rw [SubField.incl_toLin (H.contains.mem m), H.contains.act _ m, hs]
  have range : (H.N.field.incl.comp i).range = e.range ⊔ H.emb.range := by
    rw [SitedFieldEmbedding.range, ← gen, (SubField.gc _).l_sup]; congr 1 <;> ext ι _ Y
    · simp [c, mem]
    · have {A : L.Sub ι} (m : 𝔽.field A) : H.N.field.incl (i (𝓔.old A)) = H.emb A := (congrArg _ (o m)).trans (by simp [H.contains.mem m])
      exact ⟨by rintro ⟨_, ⟨A, m, rfl⟩, rfl⟩; exact ⟨A, m, (this m).symm⟩, by rintro ⟨A, m, rfl⟩; exact ⟨_, ⟨A, m, rfl⟩, this m⟩⟩
  obtain ⟨c', -, a, b⟩ := (int.isBase H.contains).exists_closure H.absolute (new H).1.le (c := e.range)
    (by rintro _ _ _ ⟨⟨X, m, rfl⟩, n⟩; exact ⟨_, trivial, ((@h _ _).2 m (neutral_of_extends H.contains m n)).symm⟩) hi e.rich_range
  obtain rfl : c' = e.range := le_antisymm
    (by intro ι _ X m; exact range_le_closure (Imaginaries.isClosure_range rich_top cl e) e.rich_range.packings a.1 e.rich_range (.refl _) (fun _ _ _ m => m) ⟨X, m, rfl⟩)
    (le_of_galois a.1)
  have := 𝓔.isRich_holds
  exact Remote.separablyClosed (.of_image (j := H.N.field.incl.comp i) (by rwa [← range] at b) rich_top)

end SteinbergForms.Legs
