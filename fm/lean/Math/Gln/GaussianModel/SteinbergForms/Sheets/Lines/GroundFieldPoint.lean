import Gln.GaussianModel.SteinbergForms.Sheets.Lines.ReadingConditions
import Gln.GaussianModel.SteinbergForms.ConstantLabels.GroundFields
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Compactness

noncomputable section
namespace SteinbergForms.Sheets.Lines
open GaussianFoundations Maass RankTwoForms ValuedField Filter SteinbergRankThree Lin.Sub

variable {ι κ α β : Type} [Finite ι] [Finite κ] [Finite α] [Finite β] {L : Lin} [World L]

theorem exists_test (f : Mat ι κ) (g : Mat α β) {X : L.Sub ι} {Y : L.Sub α} (a : Bdl X) (b : Bdl Y) : ∃ t : RankTest L, Bdl t.2.2.2 ∧ ht t.2.2.2 = ht X + ht Y ∧
    ∀ {K : Lin} [Tensor K] [ValuedField K] (x : Galois.Point L K) {θ δ}, 0 < θ → rk (t.2.2.2.map t.2.2.1) ≤ test θ t.2.2.1 (x t.2.2.2) + δ →
      rk (X.map f) ≤ test θ f (x X) + δ ∧ rk (Y.map g) ≤ test θ g (x Y) + δ := by
  obtain ⟨m, ⟨d⟩⟩ := Finite.exists_equiv_fin (ι ⊕ α)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (κ ⊕ β)
  let h := (Mat.pull e.symm).comp (((Mat.inl.comp f).copair (Mat.inr.comp g)).comp (.pull d))
  have k {L : Lin} [Ranked L] (X : L.Sub ι) (Y) : rk (((X.prod Y).reindex d).map h) = rk (X.map f) + rk (Y.map g) := by
    rw [← Lin.Sub.map_map, ← reindex_eq_map, rk_reindex, ← Lin.Sub.map_map, show ((X.prod Y).reindex d).map (.pull d) = X.prod Y from
      (reindex_eq_map d.symm _).symm.trans (by ext; simp), map_copair_prod, ← Lin.Sub.map_map, ← Lin.Sub.map_map, ← prod_eq_sup, rk_prod]
  refine ⟨⟨m, n, h, (X.prod Y).reindex d⟩, Bdl.reindex (Bdl.prod a b), (ht_reindex d (Bdl.prod a b)).trans (ht_prod a b), fun x θ δ p l => ?_⟩
  simp only [test_eq_rk _ _ p, Lax.map_reindex, Lax.map_prod, k] at l ⊢
  have a : 0 ≤ rk _ - rk ((redMod θ (x X)).map f) := ((redMod θ).comp x).testLoss_nonneg f X
  have b : 0 ≤ rk _ - rk ((redMod θ (x Y)).map g) := ((redMod θ).comp x).testLoss_nonneg g Y
  constructor <;> linarith

variable [SteinbergRankThree.Datum] {O : Origin} {S : O.Stretch} {Λ : Type} [Fintype Λ]

variable (S) in
def keeping : Filter (Σ 𝒱, GroundField S 𝒱) := .ofCountableInter {p | ∃ s : Set (RankTest S.L), s.Countable ∧ ∀ x : Σ 𝒱, GroundField S 𝒱, KeepsRanks (fun Y => x.2.point Y) s → x ∈ p}
  (fun P c h => by
    choose s k h using h
    exact ⟨_, c.biUnion k, fun x keeps p m => h m x fun t n => keeps t (Set.mem_iUnion₂.2 ⟨p, m, n⟩)⟩)
  fun _ _ ⟨s, c, h⟩ l => ⟨s, c, fun x k => l (h x k)⟩

instance : CountableInterFilter (keeping S) := countableInter_ofCountableInter ..

def Kept (X : S.L.Sub ι) (A : ∀ x : Σ 𝒱, GroundField S 𝒱, x.2.K.Sub ι) : Prop := ∀ᶠ x in keeping S, x.2.point X = A x

namespace Kept
variable {X Y : S.L.Sub ι} {A B : ∀ x : Σ 𝒱, GroundField S 𝒱, x.2.K.Sub ι}

theorem self (X : S.L.Sub ι) : Kept X (·.2.point X) := .of_forall fun _ => rfl

protected theorem map (h : Kept X A) (f : Mat ι κ) : Kept (X.map f) fun x => (A x).map f :=
  let ⟨t, k⟩ := Line.rk_le_of_test f X
  Eventually.mp h ⟨{t}, by simp, fun x keeps e => (x.2.point.map_map_of_rk f (k _ keeps rfl)).trans (congrArg _ e)⟩

protected theorem sup (h : Kept X A) (k : Kept Y B) : Kept (X ⊔ Y) fun x => A x ⊔ B x := by
  simp only [Lin.Sub.sup_eq_map]
  exact .map ((Eventually.and h k).mono fun _ h => by rw [Lax.map_prod, h.1, h.2]) _

protected theorem inf (h : Kept X A) (k : Kept Y B) : Kept (X ⊓ Y) fun x => A x ⊓ B x := by
  filter_upwards [h, k, h.sup k] with x a b c
  rw [← a, ← b] at c ⊢
  have := rk_sup_add_inf (x.2.point X) (x.2.point Y)
  simp only [← c, Spec.rk_eq] at this
  exact x.2.point.map_inf_of_rk (by linarith [rk_sup_add_inf X Y])

protected theorem comap (h : Kept X A) (f : Mat κ ι) : Kept (X.comap f) fun x => (A x).comap f := by
  filter_upwards [h, ((self ⊤).map f).sup (self X)] with x a b
  rw [Lax.map_top] at b
  exact a ▸ x.2.point.map_comap_of_rk f (by simp only [rk_comap, exc, ← b, Spec.rk_eq, le_rfl])

protected theorem inter {X : α → S.L.Sub ι} {A : α → ∀ x : Σ 𝒱, GroundField S 𝒱, x.2.K.Sub ι} (h : ∀ a, Kept (X a) (A a)) : Kept (inter X) fun x => inter (A · x) := by
  unfold inter
  induction @Finset.univ α (.ofFinite α) using Finset.cons_induction with
  | empty => simpa using self (S := S) (ι := ι) ⊤
  | cons a s _ i => simpa only [Finset.inf_cons] using (h a).inf i

variable {l : Λ → S.L.Map Unit Unit} {l' : ∀ x : Σ 𝒱, GroundField S 𝒱, Λ → x.2.K.Map Unit Unit} (h : ∀ a, Kept (l a).graph fun x => (l' x a).graph) (M : Λ → S.L.Sub Unit)
include h

protected theorem sols : Kept (sols l M) fun x => sols (l' x) (x.2.point <| M ·) := .inter fun a => (((self _).comap _).inf (h a)).map _
protected theorem relation : Kept (relation l M) fun x => relation (l' x) (x.2.point <| M ·) := .inter fun a => ((h a).sup ((self _).map _)).comap _

end Kept
end SteinbergForms.Sheets.Lines
