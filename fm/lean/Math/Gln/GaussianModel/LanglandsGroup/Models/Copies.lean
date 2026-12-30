import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Limit.StrictConstants
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter
open RankTwoForms (IsPart finitary)

variable {Ω L L' L'' : Lin} [Tensor Ω] [World L] [World L'] [World L''] {k F : SubField Ω}

def HasCopy (k : SubField Ω) (L : Lin) [World L] : Prop := ∃ j : PartialFieldEmb k L, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, k X → Neutral (j X)

variable (L L') in
def Inherits : Prop := ∀ ⦃k : SubField L⦄, k ≤ constants L → IsPart k → HasCopy k L'

theorem Worlds.isPart_range [Complete Ω] {K : Lin} [Tensor K] (h : IsPart k) (e : PartialFieldEmb k K) : IsPart e.range := by
  obtain ⟨I, _, s, _, A, f, rfl⟩ := h
  have m := SubField.gen_le.1 (le_refl (SubField.gen A))
  refine ⟨I, ‹_›, s, _, fun i => e (A i), fun i => (f i).imp fun _ => .imp_right (e.on (m i)), le_antisymm ?_ (SubField.gen_le.2 fun i => e.range_self (m i))⟩
  let N : SubField Ω := ⟨e.toPHom.preimage (SubField.gen fun i => e (A i)).toClass, e.closed_preimage (SubField.closed _) (SubField.closed _),
    fun g _ x => ⟨SubField.perm_mem _ g x.1, show SubField.gen _ (e _) from e.map_perm g x.1 ▸ SubField.perm_mem _ g x.2⟩⟩
  exact (e.range_le).2 fun _ _ _ x => ((SubField.gen_le (F := N)).2 (fun i => ⟨m i, SubField.gen_le.1 le_rfl i⟩) x).2

theorem hasCopy_iff [Complete Ω] : HasCopy k L ↔ ∃ j : PartialFieldEmb k L, j.range ≤ constants L :=
  exists_congr fun j => (j.range_le (M := constants L)).symm

theorem hasCopy_ext (φ : Ext L L') : HasCopy (constants L) L' := ⟨φ.toFieldEmbedding.toPartialFieldEmb _, fun _ _ _ => φ.neutral_iff.2⟩

theorem hasCopy_self (L : Lin) [World L] : HasCopy (constants L) L := ⟨(SitedFieldEmbedding.id L).toPartialFieldEmb _, fun _ _ _ h => h⟩

namespace HasCopy

theorem mono : HasCopy F L → k ≤ F → HasCopy k L := fun ⟨j, h⟩ l => ⟨j.restrict l, fun _ _ _ x => h (l x)⟩

theorem trans : HasCopy k L → HasCopy (constants L) L' → HasCopy k L' := fun ⟨j, h⟩ ⟨i, n⟩ => ⟨i.comp j h, fun _ _ _ x => n (h x)⟩

theorem inherits (h : HasCopy (constants L) L') : Inherits L L' := fun _ l _ => h.mono l

theorem limit {L : ℕ → Lin} [∀ n, World (L n)] {𝒰 c} (Λ : ModelUltralimit 𝒰 L c L') (h : ∀ n, HasCopy k (L n)) : HasCopy k L' := by
  choose j n using h
  have (ι : Type) (_ : Finite ι) (X : Ω.Sub ι) (x : k X) : ∃ Y, Λ.To (j · X) Y :=
    Λ.exists_lim (.of_ht_le (C := 0) (.of_forall fun m => ⟨(n m x).1, by simp [(n m x).2]⟩))
  have (ι : Type) (_ : Finite ι) (X : Ω.Sub ι) : ∃ Y, k X → Λ.To (j · X) Y := by
    by_cases x : k X
    exacts [(this ι _ X x).imp fun _ h _ => h, ⟨⊥, (absurd · x)⟩]
  choose f h using this
  refine ⟨⟨⟨⟨f _ ‹_›, fun x y => (h _ _ _ (k.inf x y)).unique ?_, fun g _ x => (h _ _ _ (k.map x)).unique ?_, fun g _ x => (h _ _ _ (k.comap x)).unique ?_⟩,
    fun x => tendsto_nhds_unique (Λ.tendsto_rk (h _ _ _ x)) (by simp [x])⟩, fun g _ x => (h _ _ _ (k.perm_mem g x)).unique ?_⟩,
    fun _ _ _ x => (h _ _ _ x).neutral (n · x)⟩
  · simpa only [PHom.map_inf _ x y] using Λ.to_inf (h _ _ _ x) (h _ _ _ y)
  · simpa only [PHom.map_map _ g x] using Λ.to_map g (h _ _ _ x)
  · simpa only [PHom.map_comap _ g x] using Λ.to_comap g (h _ _ _ x)
  · simpa only [PartialFieldEmb.map_perm _ g x] using Λ.to_perm g (h _ _ _ x)

theorem exists_part [Complete Ω] (h : HasCopy k L) (p : IsPart k) :
    ∃ k' ≤ constants L, IsPart k' ∧ ∀ ⦃L' : Lin⦄ [World L'], HasCopy k' L' → HasCopy k L' :=
  have ⟨j, l⟩ := hasCopy_iff.1 h
  ⟨_, l, Worlds.isPart_range p j, fun _ _ ⟨i, n⟩ => ⟨i.comp j fun _ _ _ => j.range_self, fun _ _ _ x => n (j.range_self x)⟩⟩

theorem inherit [Complete Ω] (h : HasCopy k L) (p : IsPart k) (i : Inherits L L') : HasCopy k L' :=
  have ⟨_, l, p, f⟩ := h.exists_part p
  f (i l p)

end HasCopy

theorem Inherits.trans (h : Inherits L L') (i : Inherits L' L'') : Inherits L L'' := fun _ l p => (h l p).inherit p i

variable (L) in
def Reaches (P : ∀ ⦃L' : Lin⦄ [World L'], Integers.Theta L' → Prop) : Prop := ∀ ⦃k : SubField L⦄, k ≤ constants L → IsPart k →
  ∃ (L' : Lin) (_ : World L') (_ : Integers.Large L') (Θ' : Integers.Theta L'), HasCopy k L' ∧ P Θ'

variable {P Q : ∀ ⦃L' : Lin⦄ [World L'], Integers.Theta L' → Prop}

theorem reaches_self [Integers.Large L] {Θ : Integers.Theta L} (h : P Θ) : Reaches L P := fun _ l _ => ⟨L, _, ‹_›, Θ, (hasCopy_self L).mono l, h⟩

theorem Inherits.reaches (i : Inherits L L') (h : Reaches L' P) : Reaches L P := fun _ l p =>
  have ⟨_, l, p, f⟩ := (i l p).exists_part p
  have ⟨L, _, large, Θ, c, h⟩ := h l p
  ⟨L, _, large, Θ, f c, h⟩

theorem Reaches.mono (h : Reaches L P) (f : ∀ ⦃L' : Lin⦄ [World L'] [Integers.Large L'] ⦃Θ : Integers.Theta L'⦄, P Θ → Q Θ) : Reaches L Q := fun _ l p =>
  have ⟨L, _, large, Θ, c, h⟩ := h l p
  ⟨L, _, large, Θ, c, f h⟩

end LanglandsGroupTheory
