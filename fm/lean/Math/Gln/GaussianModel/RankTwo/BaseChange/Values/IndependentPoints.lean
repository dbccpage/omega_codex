import Gln.GaussianModel.RankTwo.BaseChange.Values.GenericPoints
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Values

variable {E Ω Ω' : Lin} [Tensor E] [Tensor Ω] [Tensor Ω'] {ι α β : Type} [Finite ι] {m : ℕ}

def Fun.value (Ω : Lin) [Tensor Ω] (a : Fin m) : SitedFieldEmbedding (Fun Ω) (FieldUltrapower (tuples m) Ω) := FieldUltraproduct.reindex (fun _ => Ω) (tendsto_tuples a)

@[simp] theorem Fun.value_ultralimit (a : Fin m) (y : ℕ → Ω.Sub ι) : value Ω a (ulim _ y) = ulim _ fun t : Fin m → ℕ => y (t a) := FieldUltraproduct.reindex_ultralimit ..

@[simp] theorem Fun.value_const (a : Fin m) (X : Ω.Sub ι) : value Ω a (const Ω X) = udiag _ Ω X := by rw [← ulim_const_eq_ultrapowerDiagonal, value_ultralimit, ulim_const_eq_ultrapowerDiagonal]

theorem Fun.mean_pow_eq_mean_mean_pow (a : Fin m) (φ : (Fin m → ℕ) → ℕ → ℝ) (h : ∀ t t', (∀ b > a, t b = t' b) → φ t = φ t') :
    (mean.pow m fun t => φ t (t a)) = mean fun n => mean.pow m (φ · n) := by
  induction m with
  | zero => exact a.elim0
  | succ m ih =>
    obtain ⟨ψ, e⟩ : ∃ ψ : (Fin m → ℕ) → _, ∀ n t, φ (Fin.cons n t) = ψ t := ⟨_, fun n t => h _ (Fin.cons 0 t) (Fin.cases (by simp) (by simp))⟩
    induction a using Fin.cases with
    | zero => simp [Weight.pow_succ_apply, e]
    | succ a => simpa [Weight.pow_succ_apply, e] using ih a ψ fun t t' q => by simpa [e] using h (Fin.cons 0 t) (Fin.cons 0 t') (Fin.cases (by simp) (by simpa))

namespace Surf
variable [Complete E] [Complete Ω] [Complete Ω'] {S : Surf E} {j : SitedFieldEmbedding E Ω} {j' : SitedFieldEmbedding E Ω'} {F : SubField Ω} {F' : SubField Ω'}

variable (S j) in
theorem generic_moving : S.Generic ((Fun.const Ω).comp j) (Fun.const Ω).range ((Fun.map j).toPartialFieldEmb _) :=
  ⟨(SitedFieldEmbedding.range_le _).2 fun _ _ X => SitedFieldEmbedding.range_self _ (j X), by
    rintro ι _ _ Y ⟨C, -, rfl⟩ -
    rw [← Fun.map_map rfl, ← Fun.map_const (Fun.const Ω), ← Hom.map_inf, Emb.rk_eq]; rfl⟩

theorem Generic.map {z} (h : S.Generic j F z) (σ : SitedFieldEmbedding Ω Ω') : S.Generic (σ.comp j) (F.image σ) (σ.compPartialFieldEmb z) :=
  ⟨(SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, h.mem X, rfl⟩, by
    rintro ι _ _ Y ⟨C, c, rfl⟩ y
    change rk (σ C ⊓ σ (z Y)) = _
    rw [← Fun.map_map rfl, ← Fun.map_const σ, ← Hom.map_inf, ← Hom.map_inf, Emb.rk_eq, Emb.rk_eq, h.rk_eq c y]⟩

theorem Generic.extend {z z'} (h : S.Generic j F z) (h' : S.Generic j' F' z') (σ : PartialFieldEmb F Ω') (l : σ.range ≤ F') (b : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), σ (j X) = j' X) :
    ∃ τ : PartialFieldEmb (F ⊔ z.range) Ω', τ.range ≤ F' ⊔ z'.range ∧ (∀ {ι : Type} [Finite ι] {C : Ω.Sub ι}, F C → τ C = σ C) ∧
      ∀ {ι : Type} [Finite ι] {Y : (Fun E).Sub ι}, S.V.field Y → τ (z Y) = z' Y := by
  obtain ⟨τ, c, f⟩ := σ.exists_sup (z'.comp z.symm fun _ _ _ => z.symm_mem) (by
    rintro ι _ _ C ⟨Y, f, rfl⟩ c
    change rk (z' (z.symm (z Y)) ⊓ σ C) = rk (z Y ⊓ C)
    obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
    rw [z.symm_apply_apply f, inf_comm, inf_comm _ C]
    refine tendsto_nhds_unique (h'.tendsto (l (σ.range_self c)) f) ((h.tendsto c f).congr fun n => ?_)
    rw [← b, ← σ.rk_eq (F.inf c (h.mem _)), σ.map_inf c (h.mem _)])
  replace f {ι : Type} [Finite ι] {Y : (Fun E).Sub ι} (y : S.V.field Y) : τ (z Y) = z' Y := (f (z.range_self y)).trans (congrArg (z' ·) (z.symm_apply_apply y))
  exact ⟨τ, range_sup_le τ (fun _ _ _ x => c x ▸ SubField.sup_left (l (σ.range_self x))) (by rintro _ _ _ ⟨Y, y, rfl⟩; exact f y ▸ SubField.sup_right (z'.range_self y)), c, f⟩

namespace Independent
variable [LinearOrder α] {z : α → PartialFieldEmb S.V.field Ω} {z' : α → PartialFieldEmb S.V.field Ω'}

theorem generic (h : S.Independent j F z) (l : j.range ≤ F) (s : Finset α) {a} (n : a ∉ s) : S.Generic j (F ⊔ ⨆ b ∈ s, (z b).range) (z a) := by
  have lt {s : Finset α} {a} (p : ∀ b ∈ s, b < a) : S.Generic j (F ⊔ ⨆ b ∈ s, (z b).range) (z a) := (h a).mono (l.trans le_sup_left) (sup_le_sup_left (biSup_mono p) _)
  have e (a) (s : Finset α) : F ⊔ ⨆ b ∈ insert a s, (z b).range = (F ⊔ ⨆ b ∈ s, (z b).range) ⊔ (z a).range := by rw [Finset.iSup_insert]; ac_rfl
  induction s using Finset.induction_on_max with
  | empty => exact lt (by simp)
  | insert b s p ih =>
    obtain q | q := lt_or_ge b a
    · exact lt (by grind)
    · exact e b s ▸ (ih (by grind)).symm (e a s ▸ lt (by grind))

theorem comp [Finite β] [Preorder β] (h : S.Independent j F z) (l : j.range ≤ F) {π : β → α} (i : π.Injective) : S.Independent j F fun b => z (π b) := fun a =>
  (h.generic l ((Set.toFinite (.Iio a)).toFinset.image π) (by simp [i.eq_iff])).mono (l.trans le_sup_left)
    (sup_biSup_le F (fun a => (z a).range) π (by simp [i.eq_iff]))

theorem extend [Finite α] (h : S.Independent j F z) (h' : S.Independent j' F' z') (le : j.range ≤ F) (σ : PartialFieldEmb F Ω') (l : σ.range ≤ F')
    (b : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), σ (j X) = j' X) :
    ∃ τ : PartialFieldEmb (F ⊔ ⨆ a, (z a).range) Ω', τ.range ≤ F' ⊔ ⨆ a, (z' a).range ∧ (∀ {ι : Type} [Finite ι] {C : Ω.Sub ι}, F C → τ C = σ C) ∧
      ∀ a {ι : Type} [Finite ι] {Y : (Fun E).Sub ι}, S.V.field Y → τ (z a Y) = z' a Y := by
  have le' : j'.range ≤ F' := (SitedFieldEmbedding.range_le _).2 fun _ _ X => b X ▸ l (σ.range_self (le (j.range_self X)))
  suffices ∀ (s : Finset α) (G), F ⊔ ⨆ a ∈ s, (z a).range = G → ∃ τ : PartialFieldEmb G Ω', τ.range ≤ F' ⊔ ⨆ a ∈ s, (z' a).range ∧
      (∀ {ι : Type} [Finite ι] {C : Ω.Sub ι}, F C → τ C = σ C) ∧ ∀ a ∈ s, ∀ {ι : Type} [Finite ι] {Y : (Fun E).Sub ι}, S.V.field Y → τ (z a Y) = z' a Y by
    cases nonempty_fintype α
    simpa using this .univ (F ⊔ ⨆ a, (z a).range) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => intro G e; obtain rfl : F = G := (by simpa using e); exact ⟨σ, l.trans le_sup_left, by simp⟩
  | insert a s n ih =>
    intro G e
    obtain rfl : (F ⊔ ⨆ b ∈ s, (z b).range) ⊔ (z a).range = G := by rw [← e, Finset.iSup_insert]; ac_rfl
    obtain ⟨τ, r, c, f⟩ := ih _ rfl
    obtain ⟨υ, r', c', f'⟩ := (h.generic le s n).extend (h'.generic le' s n) τ r fun X => (c (le (j.range_self X))).trans (b X)
    exact ⟨υ, r'.trans_eq (by rw [Finset.iSup_insert]; ac_rfl), fun x => (c' (SubField.sup_left x)).trans (c x), (Finset.forall_mem_insert ..).2 ⟨f', fun b m _ _ _ y =>
      (c' (SubField.sup_right (le_iSup₂ (f := fun b (_ : b ∈ s) => (z b).range) b m ((z b).range_self y)))).trans (f b m y)⟩⟩

end Independent

variable (S j) in
theorem independent_value (m) :
    S.Independent ((udiag (Fun.tuples m) Ω).comp j) (udiag _ Ω).range fun a : Fin m => ((Fun.value Ω a).comp (Fun.map j)).toPartialFieldEmb _ := by
  have le : ((udiag (Fun.tuples m) Ω).comp j).range ≤ (udiag _ Ω).range := (SitedFieldEmbedding.range_le _).2 fun _ _ X => SitedFieldEmbedding.range_self _ (j X)
  refine Independent.comp (α := (Fin m)ᵒᵈ) (z := fun a => ((Fun.value Ω a.ofDual).comp (Fun.map j)).toPartialFieldEmb _) (OrderDual.forall.2 fun a => ?_) le OrderDual.toDual.injective
  let π (t : Fin m → ℕ) (b : {b // a < b}) := t b
  have t : Tendsto π (Fun.tuples m) ((Fun.tuples m).map π) := tendsto_map
  let e := FieldUltraproduct.reindex (fun _ => Ω) t
  refine Generic.mono (F := e.range) ⟨(SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨ulim _ fun _ => j X, trivial, (FieldUltraproduct.reindex_ultralimit ..).trans (by simp)⟩, ?_⟩ (le.trans le_sup_left)
    (sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨ulim _ fun _ => X, trivial, (FieldUltraproduct.reindex_ultralimit ..).trans (by simp)⟩) (iSup₂_le fun b p => (PartialFieldEmb.range_le _).2 fun _ _ Y _ => ?_))
  · rintro ι _ _ Y ⟨C, -, rfl⟩ -
    obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
    obtain ⟨x, _, rfl⟩ := exists_ultralimit_eq C
    change rk (e _ ⊓ Fun.value Ω a (Fun.map j _)) = rk (Fun.const _ (e _) ⊓ _)
    simp only [e, FieldUltraproduct.reindex_ultralimit, SitedFieldEmbedding.uprod_ultralimit, Fun.value_ultralimit, SitedFieldEmbedding.comp_apply, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf]
    have r (X : (Fin m → ℕ) → Ω.Sub ι) := rk_ultralimit_eq (Fun.tendsto_pow (Bdd.rk X))
    rw [r, ← ultrafilterLimitMean_eq (tendsto_rk_ultralimit ..)]
    simp only [r]
    exact Fun.mean_pow_eq_mean_mean_pow a (fun t n => rk (x (π t) ⊓ j (y n))) fun t t' h => by rw [show π t = π t' from funext fun b => h b b.2]
  · obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y
    exact ⟨ulim _ fun t => j (y (t ⟨b.ofDual, p⟩)), trivial, (FieldUltraproduct.reindex_ultralimit ..).trans (show _ = Fun.value Ω _ (Fun.map j _) by simp [π])⟩

end Surf
end RankTwoForms
