import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Vanishing
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.Lemmas
import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Ideals

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass Lin.Sub Nagata
variable {A B : Multi} {u : ℕ → ℕ} {n : ℕ} {Y : Type}

def Ideals.part (L : Ideals A u n Y) (y : Y) (i : ℕ) : SubsystemClass (MultiSurfaceFunctions n A.k) := subsystemClassMk (L.source y i) (L.whole i) (L.kernel i)

abbrev Multi.Hom.parts (f : A.Hom B) (X : ℕ → SubsystemClass (MultiSurfaceFunctions n A.k)) (i : ℕ) : SubsystemClass (MultiSurfaceFunctions n B.k) := (MultiSurfaceFunctions.map n f.emb).subsystemMap (X i)

@[simp] theorem Multi.parts_id (X : ℕ → SubsystemClass (MultiSurfaceFunctions n A.k)) : A.id.parts X = X := funext fun i => by
  obtain ⟨C, N, D, e⟩ := (X i).exists_rep
  simp [Multi.Hom.parts, ← e]

variable [NeZero n]

theorem Multi.Hom.carriesParts (f : A.Hom B) : Carries (A.scaled u n) (B.scaled u n) (MultiSurfaceFunctions.map n f.emb) f.ns where
  filter := rfl
  const _ C c := by
    obtain ⟨X, -, rfl⟩ := A.var_const n ▸ (show (A.var n).const C from c)
    exact (B.var_const n).ge ⟨f.emb X, trivial, (MultiSurfaceFunctions.map_const ..).symm⟩
  rational := (f.arrow u n).rational
  cls := f.numericalMap_cls

theorem Ideals.isIdeal (L : Ideals A u n Y) (y) : IsIdeal (A.scaled u n) (L.part y) :=
  ⟨isPart_of_le L.rational (.of_forall (L.const y)) (L.le y), limShare_eq <| tendsto_const_nhds.congr' <| L.rational.over.mono fun i o => by
    have : L.source y i ⊔ L.kernel i = L.whole i ⊔ L.kernel i := (sup_le_sup_right (L.le y i) _).antisymm (sup_le (L.generate y i) le_sup_right)
    simp only [Ideals.part, share_subsys]
    rw [exc, this]; exact (div_self (Sys.over_sys.1 o).2.2.ne').symm⟩

theorem exists_ideals [Finite Y] {X : Y → ℕ → SubsystemClass (MultiSurfaceFunctions n A.k)} {W : ℕ → Sys (MultiSurfaceFunctions n A.k)} {R : Set Site} (x : ∀ y, IsPart (A.scaled u n) (X y))
    (w : (A.scaled u n).Rational W) (e : ∀ y i, (X y i).whole = W i) (r : R.Countable) :
    ∃ L : Ideals A u n Y, Disjoint R L.sites ∧ (∀ᶠ i in 𝒩, sys (L.whole i) (L.kernel i) = W i) ∧ ∀ y, (∀ᶠ i in 𝒩, X y i ≤ L.part y i) ∧
      ∀ {B : Multi} (f : A.Hom B) {K}, IsIdeal (B.scaled u n) K → localShare (B.scaled u n) K (f.parts (L.part y)) ≤
        localShare (B.scaled u n) K (f.parts (X y)) + (1 - limShare (A.scaled u n) (X y)) • divisor (B.scaled u n) K := by
  let V := A.var n
  have (i : ℕ) : ∃ (C D : Y → _) (N H : _), (∀ y, (V.const (C y) ∧ C y ≤ N) ∧ (V.const (D y) ∧ D y ≤ N) ∧ N ≤ C y ⊔ D y ⊔ H) ∧
      ((∀ y, (X y i).Over V.const V.field) → sys N H = W i ∧ ∀ y, subsystemClassMk (C y) N H = X y i ∧ (subsystemClassMk (D y) N H).share ≤ 1 - (X y i).share) := by
    by_cases o : ∀ y, (X y i).Over V.const V.field
    swap; exact ⟨⊥, ⊥, ⊥, ⊥, by simp, fun h => (o h).elim⟩
    obtain ⟨N, H, eq⟩ := (W i).exists_rep
    choose C c using fun y => Label.exists_part ((e y i).trans eq.symm)
    replace o (y) := over_subsystemClassMk.1 (c y ▸ o y)
    choose D k l _ g rk using fun y => V.rich.exists_compl_in (le_baseConstants_of_swaps V.swaps (Class.sup _ (V.le (o y).1) (o y).2.2.2.1)) (o y).2.2.1
    refine ⟨C, D, N, H, fun y => ⟨⟨(o y).1, (o y).2.1⟩, ⟨k y, l y⟩, (g y).ge.trans ((sup_le_sup_right inf_le_left _).trans (sup_right_comm ..).le)⟩, fun _ => ⟨eq, fun y => ⟨c y, ?_⟩⟩⟩
    have p := (o y).2.2.2.2
    grw [← c, share_subsys, share_subsys, excess_le_rk₂, rk, one_sub_div p.ne']
    simp [exc, ← sup_assoc, sup_of_le_left (o y).2.1]
  choose C D N H all good using this
  let Z : ℕ ⊕ ℕ ⊕ ℕ × Y → (MultiSurfaceFunctions n A.k).Sub Unit := Sum.elim H (Sum.elim N fun p => C p.1 p.2 ⊔ D p.1 p.2)
  obtain ⟨g, -, off⟩ := exists_perm_off_family r (X := fun _ : Unit => (⊥ : (MultiSurfaceFunctions n A.k).Sub Unit)) (by simp) Z
  obtain ⟨-, -, S, s, on, -⟩ := Sys.exists_apart 1 fun a => perm g (Z a)
  replace on (a) := On.inter (on a) (off a)
  replace good := (eventually_all.2 fun y => (x y).isOver).mono good
  have rat : (A.scaled u n).Rational fun i => sys (N i) (H i) := w.congr (good.mono fun _ h => h.1.symm)
  refine ⟨⟨fun i => perm g (H i), fun i => perm g (N i), fun y i => perm g (C i y ⊔ D i y), by simpa using rat,
    fun y i => V.const.perm_mem g (Class.sup _ (all i y).1.1 (all i y).2.1.1), fun y i => (perm g).mono (sup_le (all i y).1.2 (all i y).2.1.2),
    fun y i => ((perm g).mono (all i y).2.2).trans_eq (Hom.map_sup ..), S ∩ Rᶜ, s.mono Set.inter_subset_left,
    fun i => ⟨on (.inl i), on (.inr (.inl i)), fun y => on (.inr (.inr (i, y)))⟩⟩, disjoint_compl_right.mono_right Set.inter_subset_right,
    good.mono fun _ h => by simpa using h.1, fun y => ?_⟩
  unfold Ideals.part
  simp only [subsystemClassMk_perm]
  refine ⟨good.mono fun _ h => (h.2 y).1 ▸ subsystemClassMk_le le_sup_left, fun {B} f K ideal => ?_⟩
  have c := isPart_of_le rat (.of_forall fun i => (all i y).1.1) fun i => (all i y).1.2
  have d := f.carriesParts.isPart (isPart_of_le rat (.of_forall fun i => (all i y).2.1.1) fun i => (all i y).2.1.2)
  have share := le_of_tendsto_of_tendsto d.tendsto ((x y).tendsto.const_sub 1) (good.mono fun _ h => (SitedFieldEmbedding.share_subsystemMap ..).trans_le (h.2 y).2)
  have le := (localShare_le_smul ideal d).trans (smul_le_smul_of_nonneg_right share (divisor_nonneg ideal.1))
  replace c := f.carriesParts.isPart c
  unfold Multi.Hom.parts
  simp only [SitedFieldEmbedding.subsystemMap_subsys, Hom.map_sup] at c d le ⊢
  refine (localShare_sup_le ideal c d).trans (add_le_add (localShare_congr (𝓕 := B.scaled u n) (.of_forall fun _ => rfl) (good.mono fun _ h => ?_)).le le)
  simp [← (h.2 y).1]

end RankTwoForms.Hybrid
