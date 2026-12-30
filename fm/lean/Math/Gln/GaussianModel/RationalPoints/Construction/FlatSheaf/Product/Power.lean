import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Sheaf
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.FiniteProduct
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Relabelling
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.IsomorphicStages
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sheaf

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub Filter Topology Product Equiv
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U U' I ι α β γ : Type} [Finite ι]
  [Fintype α] [Fintype β] [Fintype γ] [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [AddCommGroup U'] [Module ℝ U'] [ShiftRightModule c.spectrum U']
  {k : Type} [Field k] [Module k L.M] [Scalars k L] {W : Stages c U I} {𝒰 : Ultrafilter I} {K K' : Lin} [Ranked K] [Module k K.M] [Linear k K]
  [Ranked K'] [Module k K'.M] [Linear k K'] {Λ : W.Limit 𝒰 k K} {F : FlatSheaf k U K}

theorem Copy.factors_iff {W' : Stages c U I} {V : Stages c U' I} {g} (C : W.Copy W' g) {Λ' : V.Limit 𝒰 k K'} {π : ∀ n, (V n).J → (W' n).J}
    {φ : Emb K K'} : (C.limit Λ).Factors Λ' 1 π φ ↔ Λ.Factors Λ' g (fun n j => C.equiv n (π n j)) φ := by
  constructor <;> intro h ι _ X Y t
  · simpa only [perm_one, push] using h (C.to_limit t)
  · obtain ⟨A, rfl, t⟩ := t
    simpa only [perm_one, push] using h t

def Frame.raises (φ : W.Frame) : W.Raises φ.stages := ⟨fun _ => .refl _, rfl, fun _ _ => rfl, fun n j =>
  ⟨rfl, rfl, rfl, (eq_of_le_of_rk_le (le_inf (W n j).lo_le_hi (φ.le_lo n j))
    (by linarith [φ.hi_eq n j ▸ rk_sup_add_inf (W n j).hi (φ.lo n j), φ.rk_eq n j, Piece.size.eq_1 (W n j)])).symm, (φ.hi_eq n j).symm, fun x => (φ.deg_eq n j x).le⟩⟩

variable (W) in
def Takes (h : Perm Site) (g g' : α → Perm Site) : Prop := ∀ a, ∀ s ∈ W.sites, h (g a s) = g' a s

variable (W) in
abbrev Copies (g : α → Perm Site) : Prop := Pairwise fun a b => Disjoint (W.copy (g a)).sites (W.copy (g b)).sites

variable {g g' : α → Perm Site}

abbrev Copies.stages (d : W.Copies g) : Stages c (α → U) I := pi (fun a => W.copy (g a)) d

theorem Copies.exists_takes (d : W.Copies g) (d' : W.Copies g') : ∃ h, W.Takes h g g' :=
  (GaussianFoundations.Copies.exists_conj (S := ∅) (T := W.sites) ⟨by simp, by simp, d⟩ ⟨by simp, by simp, d'⟩ Set.countable_empty W.countable).imp
    fun _ e a s m => e.2 a s (.inr m)

def Takes.copy {h} (t : W.Takes h g g') (d : W.Copies g) (d' : W.Copies g') : d.stages.Copy d'.stages h :=
  ⟨fun _ => .refl _, (Set.iUnion_congr fun a => (Set.image_congr (t a)).symm.trans (Set.image_image ..).symm).trans Set.image_iUnion.symm,
    fun n j => Piece.IsCopy.pi (fun a => (W.lies n (j a)).isCopy (t a)) _ _, fun _ _ => rfl⟩

variable (W 𝒰 k α) in
structure Power where
  g : α → Perm Site
  copies : W.Copies g
  size : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1)
  lin : Lin
  [ranked : Ranked lin]
  [complete : Complete lin]
  [module : Module k lin.M]
  [linear : Linear k lin]
  limit : copies.stages.Limit 𝒰 k lin
  sheaf : FlatSheaf k (α → U) lin
  gives : limit.Gives sheaf

attribute [instance] Power.ranked Power.complete Power.module Power.linear
variable [FiniteDimensional ℝ U]

section
variable [c.C.toClass.HasScalars k] {B : ℝ≥0∞}

theorem Flattens.exists_isFlat (h : W.Flattens 𝒰) (G : Λ.Gives F) : ∃ (W' : Stages c U I) (Λ' : W'.Limit 𝒰 k K) (B : ℝ), W'.IsFlat 𝒰 (.ofReal B) ∧ Λ'.Gives F :=
  let ⟨φ, B, f⟩ := h; ⟨_, _, B, f.isFlat, (φ.raises.iso k).gives G⟩

variable [Unbounded (𝒰 : Filter I)]

variable (k) in
theorem Flattens.exists_sheaf (h : W.Flattens 𝒰) (sw : c.C.HasSwaps) :
    ∃ (K : Lin) (_ : Ranked K) (_ : Complete K) (_ : Module k K.M) (_ : Linear k K) (Λ : W.Limit 𝒰 k K) (F : FlatSheaf k U K), Λ.Gives F :=
  let ⟨φ, _, f⟩ := h; let ⟨K, _, c, _, _, _, F, G⟩ := f.isFlat.isWeaklyFlat_of_isFlat.exists_sheaf k sw; ⟨K, _, c, _, _, _, F, (φ.raises.iso k).symm.gives G⟩

theorem IsFlat.flattens_copies (h : W.IsFlat 𝒰 B) (b : B ≠ ∞) (d : W.Copies g) : d.stages.Flattens 𝒰 := flattens_pi _ d fun _ => (h.copy _).flattens b

variable (k) in
theorem IsFlat.exists_power (h : W.IsFlat 𝒰 B) (b : B ≠ ∞) (sw : c.C.HasSwaps) (d : W.Copies g) : ∃ P : W.Power α k 𝒰, P.g = g :=
  let ⟨K, _, _, _, _, Λ, F, G⟩ := (h.flattens_copies b d).exists_sheaf k sw; ⟨⟨g, d, h.size, K, Λ, F, G⟩, rfl⟩

variable (α k) in
theorem IsFlat.nonempty_power (h : W.IsFlat 𝒰 B) (b : B ≠ ∞) (sw : c.C.HasSwaps) : Nonempty (W.Power α k 𝒰) :=
  let ⟨_, d, _⟩ := GaussianFoundations.exists_copies α Set.countable_empty W.countable Set.countable_empty (by simp); (h.exists_power k b sw d.pairwise).nonempty

end

namespace Power
variable (P : W.Power α k 𝒰) (Q : W.Power β k 𝒰) (R : W.Power γ k 𝒰)

theorem copies_comp (i : α ↪ β) : W.Copies fun a => Q.g (i a) := Q.copies.comp_of_injective i.injective

theorem exists_emb (i : α ↪ β) : ∃ φ : Emb P.lin Q.lin, φ.KeepsScalars k ∧
    ∀ h, W.Takes h P.g (fun a => Q.g (i a)) → P.limit.Factors Q.limit h (fun _ j a => j (i a)) φ := by
  classical
  obtain ⟨h, t⟩ := P.copies.exists_takes (Q.copies_comp i)
  obtain ⟨φ, s, f⟩ := (piProd _ Q.copies i _ (bijective_compl i)).exists_emb Q.limit ((t.copy P.copies (Q.copies_comp i)).limit P.limit)
    (tendsto_size_pi _ _ fun _ => P.size.congr fun n => (W n).sum_congr fun j => ((W n j).isCopy_copy _).size_eq.symm)
  refine ⟨φ, s, fun h' t' => ((Copy.factors_iff _).1 f).congr fun _ u => ?_⟩
  obtain ⟨a, s, m, rfl⟩ := Set.mem_iUnion.1 u
  rw [t a s m, t' a s m]

def emb (i : α ↪ β) : Emb P.lin Q.lin := (P.exists_emb Q i).choose

instance (i : α ↪ β) : (P.emb Q i).KeepsScalars k := (P.exists_emb Q i).choose_spec.1

theorem factors_emb (i : α ↪ β) {h} (t : W.Takes h P.g fun a => Q.g (i a)) : P.limit.Factors Q.limit h (fun _ j a => j (i a)) (P.emb Q i) :=
  (P.exists_emb Q i).choose_spec.2 h t

variable (Λ)

theorem exists_factor (a : α) : ∃ φ : Emb K P.lin, φ.KeepsScalars k ∧ Λ.Factors P.limit (P.g a) (fun _ j => j a) φ := by
  classical
  obtain ⟨φ, s, f⟩ := (piSplit _ P.copies a _ (bijective_compl (.punit a))).exists_emb P.limit ((W.toCopy (P.g a)).limit Λ)
    (tendsto_size_pi _ _ fun _ => ((W.toCopy _).limit Λ).tendsto_size)
  exact ⟨φ, s, (W.toCopy (P.g a)).factors_iff.1 f⟩

def factor (a : α) : Emb K P.lin := (P.exists_factor Λ a).choose

instance (a : α) : (P.factor Λ a).KeepsScalars k := (P.exists_factor Λ a).choose_spec.1

theorem factors_factor (a : α) : Λ.Factors P.limit (P.g a) (fun _ j => j a) (P.factor Λ a) := (P.exists_factor Λ a).choose_spec.2

private theorem hi_le (i : α ↪ β) {h} (t : W.Takes h P.g fun a => Q.g (i a)) (n j) :
    (Q.copies.stages n j).hi ≤ perm h (P.copies.stages n fun a => j (i a)).hi :=
  le_trans (Finset.le_inf fun a _ => Finset.inf_le (Finset.mem_univ (i a))) ((t.copy P.copies (Q.copies_comp i)).piece n fun a => j (i a)).hi.le

@[simp] theorem emb_factor (i : α ↪ β) (a) (Y : K.Sub ι) : P.emb Q i (P.factor Λ a Y) = Q.factor Λ (i a) Y :=
  let ⟨h, t⟩ := P.copies.exists_takes (Q.copies_comp i)
  (P.factors_factor Λ a).comp (P.factors_emb Q i t) ((Q.factors_factor Λ (i a)).congr fun s m => (t a s m).symm) (P.hi_le Q i t) Y

@[simp] theorem emb_emb (i : α ↪ β) (j : β ↪ γ) (Y : P.lin.Sub ι) : Q.emb R j (P.emb Q i Y) = P.emb R (i.trans j) Y :=
  let ⟨g, t⟩ := P.copies.exists_takes (Q.copies_comp i); let ⟨h, u⟩ := Q.copies.exists_takes (R.copies_comp j)
  (P.factors_emb Q i t).comp (Q.factors_emb R j u) (P.factors_emb R (i.trans j) fun a s m => (congrArg h (t a s m)).trans (u _ s m)) (Q.hi_le R j u) Y

@[simp] theorem emb_refl (Y : P.lin.Sub ι) : P.emb P (.refl α) Y = Y :=
  let ⟨_, t⟩ := P.limit.exists_to Y
  ((P.factors_emb P (.refl α) (h := 1) fun _ _ _ => rfl).apply t).unique (t.of_eq fun n j => (t.has.has n j).induced_eq.symm)

theorem isProduct (i : α ↪ γ) (j : β ↪ γ) (b : Function.Bijective (Sum.elim i j)) :
    R.sheaf.IsProduct P.sheaf Q.sheaf (select (c := c) U i) (select (c := c) U j) (P.emb R i) (Q.emb R j) :=
  let ⟨_, t⟩ := P.copies.exists_takes (R.copies_comp i); let ⟨_, u⟩ := Q.copies.exists_takes (R.copies_comp j)
  (piProd _ R.copies i j b).isProduct R.gives ((t.copy P.copies (R.copies_comp i)).gives P.gives) ((u.copy Q.copies (R.copies_comp j)).gives Q.gives)
    ((Copy.factors_iff _).2 (P.factors_emb R i t)) ((Copy.factors_iff _).2 (Q.factors_emb R j u))

variable {Λ} in
theorem isProduct_factor (G : Λ.Gives F) (a : γ) (j : β ↪ γ) (b : Function.Bijective (Sum.elim (fun _ : Unit => a) j)) :
    R.sheaf.IsProduct F Q.sheaf (.proj a) (select (c := c) U j) (R.factor Λ a) (Q.emb R j) :=
  let ⟨_, u⟩ := Q.copies.exists_takes (R.copies_comp j)
  (piSplit _ R.copies a j b).isProduct R.gives ((W.toCopy (R.g a)).gives G) ((u.copy Q.copies (R.copies_comp j)).gives Q.gives)
    ((Copy.factors_iff _).2 (R.factors_factor Λ a)) ((Copy.factors_iff _).2 (Q.factors_emb R j u))

end Power
end GaussianFoundations.Points.Construction.Flat.Stages
