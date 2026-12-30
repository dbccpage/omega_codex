import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ExtensionToFibres
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableFamilies

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv ValuedField

variable {K : Lin} [Tensor K] {P ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {k : SubField K} {g : Perm Site}

variable (k) in
abbrev Swap := {Θ : K.Sub (Unit ⊕ Unit) // k Θ ∧ IsPacking Θ}

variable (k g) in
def imitatingSwaps : Filter (Swap k) := ⨅ (s : Finset (Σ n, {X : K.Sub (Fin n) // old k X})) (R : {R : Set Site // R.Countable ∧ ∀ s ∈ R, g s = s})
  (ε : Set.Ioi (0 : ℝ)), 𝓟 {Θ | On R.1ᶜ Θ.1 ∧ ∀ X ∈ s, dist (turn Θ.1 X.2.1) (perm g X.2.1) < ε}

theorem imitatingSwaps_neBot (h : k.Rich) (g) : (imitatingSwaps k g).NeBot := by
  classical
  have : Nonempty {R : Set Site // R.Countable ∧ ∀ s ∈ R, g s = s} := ⟨∅, by simp⟩
  simp only [imitatingSwaps, iInf_prod']
  refine iInf_neBot_of_directed' (fun a b => ⟨(a.1 ∪ b.1, ⟨_, a.2.1.2.1.union b.2.1.2.1, fun s m => m.elim (a.2.1.2.2 s) (b.2.1.2.2 s)⟩, min a.2.2 b.2.2),
    principal_mono.2 fun _ m => ⟨On.mono m.1 (by simp), fun X x => (m.2 X (by simp [x])).trans_le (min_le_left a.2.2 _)⟩,
    principal_mono.2 fun _ m => ⟨On.mono m.1 (by simp), fun X x => (m.2 X (by simp [x])).trans_le (min_le_right a.2.2 _)⟩⟩) fun a => principal_neBot_iff.2 ?_
  obtain ⟨Θ, t, o, p, d⟩ := h.exists_swap_family (X := fun X : a.1 => X.1.2.1) (·.1.2.2) g a.2.1.2.1 a.2.1.2.2 a.2.2.2
  exact ⟨⟨Θ, t, p⟩, o, fun X x => d ⟨X, x⟩⟩

variable (k g) in
def Imitated (A : P → K.Sub ι) : Prop := ∀ ε > 0, ∀ᶠ Θ in imitatingSwaps k g, ∀ z, dist (turn Θ.1 (A z)) (perm g (A z)) < ε

namespace Imitated

theorem const {X : K.Sub ι} (h : old k X) : Imitated k g fun _ : P => X := fun ε e =>
  mem_iInf_of_mem {⟨_, X.reindex (Finite.equivFin ι), Class.comap _ h⟩} <| mem_iInf_of_mem ⟨∅, by simp⟩ <| mem_iInf_of_mem ⟨ε, e⟩ fun Θ m _ => by
    simpa [← turnEmb_apply Θ.2.2] using m.2 _ (Finset.mem_singleton_self _)

theorem of_fixed {A : P → K.Sub ι} {R : Set Site} (c : R.Countable) (f : ∀ s ∈ R, g s = s) (o : ∀ z, On R (A z)) : Imitated k g A := fun ε e =>
  mem_iInf_of_mem ∅ <| mem_iInf_of_mem ⟨R, c, f⟩ <| mem_iInf_of_mem ⟨ε, e⟩ fun Θ m z => by
    have : On Rᶜ Θ.1 := m.1
    rwa [← turnEmb_apply Θ.2.2, turnEmb_of_indep _ (by sites), On.fixed (o z) f, dist_self]

theorem map₂ {A : P → K.Sub ι} {B : P → K.Sub κ} (a : Imitated k g A) (b : Imitated k g B) (f : K.Sub ι → K.Sub κ → K.Sub μ)
    (l : ∀ X X' Y Y', dist (f X Y) (f X' Y') ≤ dist X X' + dist Y Y') (h : ∀ (φ : Hom K K) X Y, φ (f X Y) = f (φ X) (φ Y) := by simp) :
    Imitated k g fun z => f (A z) (B z) := fun ε e => by
  filter_upwards [a _ (half_pos e), b _ (half_pos e)] with Θ a b z
  simp only [← turnEmb_apply Θ.2.2] at a b ⊢
  grw [h, h, l]; linarith [a z, b z]

theorem sup {A B : P → K.Sub ι} (a : Imitated k g A) (b : Imitated k g B) : Imitated k g fun z => A z ⊔ B z := a.map₂ b _ fun _ _ _ _ => dist_sup_sup ..

theorem finsetSup {α : Type} {A : α → P → K.Sub ι} (h : ∀ a, Imitated k g (A a)) (s : Finset α) : Imitated k g fun z => s.sup (A · z) := by
  induction s using Finset.cons_induction with
  | empty => exact .const (Class.bot _)
  | cons a s _ i => simpa only [Finset.sup_cons] using (h a).sup i

end Imitated

variable (k) in
def Carried (S : Set Site) (A : P → K.Sub Unit) : Prop := ∃ (u : Perm Site) (Θ : _), Disjoint S (u '' S) ∧ old k Θ ∧ ∀ z, relImage Θ (perm u (A z)) = A z

theorem Carried.imitated {A : P → K.Sub Unit} {S} (h : Carried k S A) (c : S.Countable) (o : ∀ z, On S (A z)) (p : Perm Site) {V : Set Site}
    (cV : V.Countable) (i : V.Infinite) (fix : ∀ s ∈ V, g s = s) (off : Disjoint (p '' S) V) :
    Imitated k g fun z => perm p (A z) := by
  obtain ⟨u, Θ, d, t, e⟩ := h
  obtain ⟨v, -, f⟩ := exists_perm_into Set.countable_empty (c.image u) i (by simp)
  rw [Set.empty_union] at f
  obtain ⟨w, a, b⟩ := Site.exists_glue₂ c (c.image u) p v d (off.mono_right f)
  have := (Imitated.const ((old k).perm_mem w t)).map₂ (.of_fixed cV fix fun z => On.mono (On.image (On.image (o z) u) v) f) relImage fun _ _ _ _ => dist_relImage ..
  convert this with z
  rw [← On.congr (On.image (o z) u) b, ← Hom.map_relImage, e, On.congr (o z) a]

variable [ValuedField K] {B : SubField K}

structure HasConstants (B k : SubField K) : Prop where
  le : k ≤ B
  rich : k.Rich
  leBasePart : B ≤ old k
  red_sup ⦃ι : Type⦄ [Finite ι] ⦃X Y : K.Sub ι⦄ : k X → k Y → red (X ⊔ Y) = red X ⊔ red Y

namespace HasConstants
variable (h : HasConstants B k)

def emb : PartialFieldEmb k K.Res := ((red (K := K)).toPPoint k).toPartialFieldEmb fun _ _ _ _ x y => (congrArg rk (h.red_sup x y)).le.trans_eq' (Spec.rk_eq ..)

include h

theorem fibres_isRich : B.fibres.Rich := (h.rich.range h.emb).hasPackingsAndSwaps_of_le_of_le (fun _ _ _ m => by obtain ⟨X, x, rfl⟩ := (PartialFieldEmb.range_apply _).1 m; exact B.fibres_red (h.le x)) <|
  SubField.fibres_le.2 fun _ _ _ x => h.rich.value_mem_overfield (y := (red (K := K)).toPPoint ⊤) (σ := h.emb) ⟨le_top, fun _ => rfl⟩
    (fun _ _ _ => h.emb.range_self) trivial (h.leBasePart x)

theorem dist_le (Θ : Swap k) (X : K.Sub ι) : dist (turn (red Θ.1) (red X)) (perm g (red X)) ≤ dist (turn Θ.1 X) (perm g X) := by
  have : _ = red (turn Θ.1 X) := turn_value (x := (red (K := K)).toPPoint ⊤) (σ := h.emb) ⟨le_top, fun _ => rfl⟩ Θ.2.1 Θ.2.2 trivial
  rw [← Point.map_perm]; exact (congrArg (dist · _) this).trans_le ((red (K := K)).dist_le ..)

theorem isPacking (Θ : Swap k) : IsPacking (red Θ.1) := by
  obtain ⟨Z, e⟩ := k.exists_incl Θ.2.1
  have : IsPacking (h.emb.toSitedFieldEmbedding Z) := (SubField.isPacking_of_emb k.incl (e ▸ Θ.2.2)).hom h.emb.toSitedFieldEmbedding.toHom
  rwa [PartialFieldEmb.toFEmb_apply, e] at this

theorem tendsto {Z : K.Res.Sub ι} (z : B.fibres Z) : Tendsto (fun Θ : Swap k => turn (red Θ.1) Z) (imitatingSwaps k g) (𝓝 (perm g Z)) := by
  have p := h.isPacking
  let D : Class K.Res := ⟨fun Z => Tendsto (fun Θ => turnEmb (p Θ) Z) (imitatingSwaps k g) (𝓝 (perm g Z)), by simp [tendsto_const_nhds], fun a b => by simpa using a.inf_nhds b,
    fun a => by simpa using! ((continuous_map _).tendsto _).comp a, fun a => by simpa using! ((continuous_comap _).tendsto _).comp a⟩
  have : D Z := Class.fibres_le (D := D) (fun _ _ => Equicontinuous.isClosed_setOfPred_tendsto
    (Metric.equicontinuous_of_continuity_modulus id tendsto_id _ (by simp)) (Emb.continuous _)) (fun _ _ X x => Metric.tendsto_nhds.2 fun ε e =>
      (Imitated.const (h.leBasePart x) ε e).mono fun Θ l => by rw [turnEmb_apply]; exact (h.dist_le Θ X).trans_lt (l ())) z
  exact Tendsto.congr (fun _ => turnEmb_apply _) this

theorem exists_swap {A : P → K.Sub κ} {S : Set Site} (s : S.Countable) (o : ∀ z, On S (A z))
    (a : ∀ (g : Perm Site) (V : Set Site), V.Countable → V.Infinite → (∀ s ∈ V, g s = s) → Disjoint S V → Imitated k g A) {Z : K.Res.Sub ι} (z : B.fibres Z)
    (g : Perm Site) {ε} (e : 0 < ε) : ∃ Θ, B.fibres Θ ∧ IsPacking Θ ∧ dist (turn Θ Z) (perm g Z) < ε ∧ ∀ z, dist (turn Θ (red (A z))) (perm g (red (A z))) < ε := by
  obtain ⟨T, t, o'⟩ := exists_on Z
  obtain ⟨V, c, i, d⟩ := exists_infinite_off ((s.union t).union ((s.union t).image g))
  rw [Set.disjoint_union_left] at d
  obtain ⟨u, eq, fix⟩ := Site.exists_glue₂ (s.union t) c g 1 d.1 (by simpa using d.2)
  have := imitatingSwaps_neBot h.rich u
  obtain ⟨Θ, x, y⟩ := ((Metric.tendsto_nhds.1 (h.tendsto z) ε e).and (a u V c i fix (Set.disjoint_union_left.1 d.1).1 ε e)).exists
  refine ⟨_, B.fibres_red (h.le Θ.2.1), h.isPacking Θ, On.congr (On.inr o') eq ▸ x, fun z => (h.dist_le ..).trans_lt ?_⟩
  exact On.congr (On.inl (o z)) eq ▸ y z

end RankTwoForms.Integers.HasConstants
