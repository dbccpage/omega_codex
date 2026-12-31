import Gln.GaussianModel.MaassForms.Reduction.Defs
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants

namespace Maass.Reduction.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {F k : Lin} {ι κ : Type} [Finite ι] [Finite κ]

section
variable [Ranked F] [Ranked k] {R : F.Sub (ι ⊕ κ)} {A' A X Y : F.Sub ι} {B' B : F.Sub κ}

theorem graphIso_bounds (h : GraphIso R A' A B' B) : A'.prod B' ≤ R ∧ R ≤ A.prod B :=
  ⟨rel_le_iff.2 fun x y m => by simpa using (h.mem_kernel.1 (rel_prod.1 m).1).add (h.mem_slack.1 (rel_prod.1 m).2),
    rel_le_iff.2 fun x y m => rel_prod.2 ⟨h.mem_source.2 ⟨y, m⟩, h.mem_target.2 ⟨x, m⟩⟩⟩

theorem graphIso_rk (h : GraphIso R A' A B' B) : rk R = rk A + rk B' ∧ rk R = rk B + rk A' :=
  ⟨by rw [← rk_map_fst_add, h.source, h.slack], by rw [← rk_map_snd_add, h.target, h.kernel]⟩

theorem graphIso_of_rk (lo : A'.prod B' ≤ R) (hi : R ≤ A.prod B) (r : rk R = rk A + rk B' ∧ rk R = rk B + rk A')
    (a : rk A ≤ rk (R.map .fst)) (b : rk B ≤ rk (R.map .snd)) : GraphIso R A' A B' B where
  source := eq_of_le_of_rk_le (map_le_iff.2 (hi.trans inf_le_left)) a
  target := eq_of_le_of_rk_le (map_le_iff.2 (hi.trans inf_le_right)) b
  kernel := (eq_of_le_of_rk_le (fun x m => mem_comap_inl.2 (rel_le_iff.1 lo _ _ (by simpa))) (by linarith [rk_map_snd_add R, r.2])).symm
  slack := (eq_of_le_of_rk_le (fun x m => mem_comap_inr.2 (rel_le_iff.1 lo _ _ (by simpa))) (by linarith [rk_map_fst_add R, r.1])).symm

theorem excess_relImage_eq (φ : Spec F k) (h : GraphIso R A' A B' B) (a : rk A ≤ rk ((φ R).map .fst)) (b : rk B ≤ rk ((φ R).map .snd))
    (x : X ∈ Set.Icc A' A) (y : Y ∈ Set.Icc A' A) : exc (φ (R.relImage X)) (φ (R.relImage Y)) = exc (φ X) (φ Y) := by
  have g : GraphIso (φ R) (φ A') (φ A) (φ B') (φ B) := graphIso_of_rk (by simpa using φ.mono (graphIso_bounds h).1)
    (by simpa using φ.mono (graphIso_bounds h).2) (by simpa using graphIso_rk h) (by simpa) (by simpa)
  have e {X} (x : X ∈ Set.Icc A' A) : φ (R.relImage X) = (φ R).relImage (φ X) := by
    refine φ.eq_of_ge (φ.relImage_le (h.source ▸ x.2) (by simp [g.slack, h.slack])) ?_
    rw [h.rk_relImage, g.rk_relImage, inf_of_le_left x.2, inf_of_le_left (φ.mono x.2), excess_of_ge₂ x.1, excess_of_ge₂ (φ.mono x.1)]; simp
  rw [e x, e y, g.excess_relImage (φ.mono x.2) (φ.mono y.1)]

theorem map_inf_of_sup (φ : Spec F k) (h : φ X ⊔ φ Y = ⊤) : φ (X ⊓ Y) = φ X ⊓ φ Y :=
  φ.map_inf_iff.2 (φ.map_sup_of_rk (by simpa [h] using rk_le_card _))

theorem map_sup_of_inf (φ : Spec F k) (h : φ X ⊓ φ Y = ⊥) : φ (X ⊔ Y) = φ X ⊔ φ Y := φ.map_inf_iff.1 (φ.map_inf_of_rk (by simp [h]))

end

variable [Tensor F] [Tensor k] {ρ : Point F k}

theorem exists_induces_of_le_iff (o : Onto ρ) {σ : SitedFieldEmbedding F F} (s : ∀ ⦃ι : Type⦄ [Finite ι] (Y : F.Sub ι), ∃ X, σ X = Y)
    (h : ∀ {ι : Type} [Finite ι] (X Y : F.Sub ι), ρ (σ X) ≤ ρ (σ Y) ↔ ρ X ≤ ρ Y) : ∃ σ', Induces ρ σ σ' := by
  choose up e using id o
  have key {ι : Type} [Finite ι] (X : F.Sub ι) : ρ (σ (up (ρ X))) = ρ (σ X) := by apply le_antisymm <;> simp [h, e]
  have graph {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : F.Sub ι) (Y : F.Sub κ) :
      ρ X ≤ (ρ Y).comap f ↔ ρ (X.comap .fst ⊓ relOfMat f) ≤ ρ (Y.comap .snd) := by
    have := (ρ.toPSpec ⊤).map_restrict (R := relOfMat f) (X := X) trivial trivial (fun x _ => mem_map_fst.2 (by simp))
      (by simp [Spec.map_relOfMat, ← relImage_bot])
    simp only [Spec.toPSpec_apply] at this
    rw [this, Spec.map_relOfMat, Spec.map_comap_snd, ← map_le_iff, ← map_le_iff, ← relImage, relImage_relOfMat]
  let x : Point k k := {
    toFun Y := ρ (σ (up Y))
    map_top := by intro ι _; simpa using key (⊤ : F.Sub ι)
    map_bot := by intro ι _; simpa using key (⊥ : F.Sub ι)
    le_comap {_ _ _ _ f X Y} l := (graph ..).2 (by simpa using (h ..).2 ((graph f (up X) (up Y)).1 (by rwa [e, e])))
    rk_eq Y := by rw [← congrArg rk (e Y)]; simp
    map_perm g Y := by simpa [e] using key (perm g (up Y)) }
  have key {ι : Type} [Finite ι] (X : F.Sub ι) : x (ρ X) = ρ (σ X) := key X
  refine ⟨x.toSitedFieldEmbedding fun ι _ X Y => ?_, fun _ _ X => (key X).symm⟩
  obtain ⟨X, rfl⟩ := o X; obtain ⟨Y, rfl⟩ := o Y
  obtain ⟨Z, z⟩ := o (ρ (σ X) ⊔ ρ (σ Y)); obtain ⟨Z, rfl⟩ := s Z
  rw [key, key, ← z]
  simpa using rk_mono (sup_le ((h X Z).1 (z ▸ le_sup_left)) ((h Y Z).1 (z ▸ le_sup_right)))

variable [Complete k] [IsRich k] {A' A : F.Sub ι} {B' B : F.Sub κ} {Y : k.Sub ι}

theorem exists_lift_le (o : Onto ρ) (l : Y ≤ ρ A) : ∃ X ≤ A, ρ X = Y := by
  obtain ⟨C, -, c⟩ := rich_top.exists_isCompl (auxiliaryOperator_top (X := ρ A))
  obtain ⟨D, d⟩ := o (Y ⊔ C)
  refine ⟨D ⊓ A, inf_le_right, ?_⟩
  rw [map_inf_of_sup _ (by simp [d, sup_assoc, c.symm.sup_eq_top]), d, sup_inf_assoc_of_le _ l, c.symm.inf_eq_bot, sup_bot_eq]

theorem exists_lift_between (o : Onto ρ) (l : A' ≤ A) (lo : ρ A' ≤ Y) (hi : Y ≤ ρ A) : ∃ X, A' ≤ X ∧ X ≤ A ∧ ρ X = Y := by
  obtain ⟨C, -, c⟩ := rich_top.exists_isCompl (auxiliaryOperator_top (X := ρ A'))
  obtain ⟨D, m, d⟩ := exists_lift_le o (inf_le_of_right_le (a := C) hi)
  refine ⟨A' ⊔ D, le_sup_left, sup_le l m, ?_⟩
  rw [map_sup_of_inf _ (by simp [d, ← inf_assoc, c.inf_eq_bot]), d, ← sup_inf_assoc_of_le _ lo, c.sup_eq_top, top_inf_eq]

theorem exists_unit (o : Onto ρ) (a : A' ≤ A) (b : B' ≤ B) (r : rk A - rk A' = rk B - rk B') :
    ∃ R, GraphIso R A' A B' B ∧ GraphIso (ρ R) (ρ A') (ρ A) (ρ B') (ρ B) := by
  obtain ⟨R, -, g⟩ := rich_top.exists_graphIso trivial trivial trivial trivial (ρ.mono a) (ρ.mono b) (by simpa)
  obtain ⟨R, lo, hi, rfl⟩ := exists_lift_between (A' := A'.prod B') (A := A.prod B) (Y := R) o
    (inf_le_inf (comap_mono _ a) (comap_mono _ b)) (by simpa using (graphIso_bounds g).1) (by simpa using (graphIso_bounds g).2)
  exact ⟨R, graphIso_of_rk lo hi (by simpa using graphIso_rk g) (by simpa [g.source] using rk_mono (ρ.map_le R .fst))
    (by simpa [g.target] using rk_mono (ρ.map_le R .snd)), g⟩

end Maass.Reduction.Valuation
