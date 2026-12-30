import Gln.GaussianModel.Ramanujan.Gaussian.Frames

noncomputable section

namespace RamanujanBound.Gauss
open GaussianFoundations GaussianFoundations.Galois MeasureTheory ProbabilityTheory Function Entropy

variable {L L' : Lin} {X Y κ : Type} [Fintype X] [Fintype Y] [Fintype κ]

namespace Chains
variable {P : κ → ℕ → Var X} {n : ℕ} (h : Chains P n)
include h

theorem builds {k : κ → ℕ} (l : ∀ ν, k ν ≤ n) : Builds ((fun e : κ × Fin n => (P e.1 e.2, P e.1 (e.2 + 1))) '' {e | e.2.1 < k e.1}) (⨆ ν, P ν (k ν)) := by
  classical
  have one ν m (l : m ≤ n) : Builds ((fun e : κ × Fin n => (P e.1 e.2, P e.1 (e.2 + 1))) '' {e | e.1 = ν ∧ e.2.1 < m}) (P ν m) := by
    induction m with
    | zero => simpa [h.zero] using .empty
    | succ m ih =>
      rw [show {e : κ × Fin n | e.1 = ν ∧ e.2.1 < m + 1} = insert (ν, ⟨m, l⟩) {e | e.1 = ν ∧ e.2.1 < m} by
        ext; simp [Prod.ext_iff, Fin.ext_iff, le_iff_eq_or_lt, and_or_left], Set.image_insert_eq]
      simpa only [sup_eq_right.2 (h.le ν m l)] using (ih (by omega)).insert (P ν m, P ν (m + 1)) le_rfl
  have all (s : Finset κ) : Builds ((fun e : κ × Fin n => (P e.1 e.2, P e.1 (e.2 + 1))) '' {e | e.1 ∈ s ∧ e.2.1 < k e.1}) (s.sup fun ν => P ν (k ν)) := by
    induction s using Finset.induction with
    | empty => simpa using .empty
    | insert ν s _ ih =>
      have := (one ν _ (l ν)).union ih
      rw [← Set.image_union] at this; rw [Finset.sup_insert]; convert this using 2; ext ⟨μ, i⟩; by_cases e : μ = ν <;> simp [e]
  simpa [Finset.sup_univ_eq_iSup] using all .univ

theorem isFrame : IsFrame (fun e : κ × Fin n => (P e.1 e.2, P e.1 (e.2 + 1))) (⨆ ν, P ν n) := by
  refine ⟨by simpa using h.builds fun _ => le_rfl, ?_⟩
  rw [h.indep, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun ν _ => ?_
  simpa [Inc.H, h.le, h.zero, Finset.sum_range] using Finset.sum_range_sub (P ν · |>.H) n

theorem comap {f : Y → X} (u : Uniform f) : Chains (fun ν i => (P ν i).comap f) n :=
  ⟨by simp [h.zero], fun ν i l => Var.comap_mono f (h.le ν i l), by simp only [← Var.comap_iSup, Var.H_comap u, h.indep]⟩

end Chains

theorem HasWeight.image [Ranked L] [Ranked L'] {T : Type*} [MeasurableSpace T] {u : Label L T} {y f} (h : HasWeight u y f) (φ : Emb L L') :
    HasWeight (u.image φ) (y.map (.ofEmb φ)) f := ⟨h.1, fun t => by simp [h.step]⟩

def Cubes.map [Ranked L] [Ranked L'] (C : Cubes L X) (φ : Emb L L') : Cubes L' X where
  pos A := (C.pos A).map (.ofEmb φ)
  neg A := (C.neg A).map (.ofEmb φ)
  congr R a b := by simp only [C.congr R a b, and_self]
  grading f := let ⟨u, a, b⟩ := C.grading f; ⟨u.image φ, a, fun A => ⟨(b A).1.image φ, (b A).2.image φ⟩⟩

@[simps] def Model.map [Ranked L] [Ranked L'] (M : Model L X) (φ : Emb L L') : Model L' X :=
  ⟨fun P => (M.flag P).map (.ofEmb φ), fun h => let ⟨u, a, b⟩ := M.chains h; ⟨u.image φ, a, fun k l => (b k l).image φ⟩⟩

@[simps] def Model.push [Ranked L] (M : Model L Y) {f : Y → X} (u : Uniform f) : Model L X :=
  ⟨fun P => M.flag (P.comap f), fun h => by simpa only [Var.H_comap u, Var.comap_iSup] using M.chains (h.comap u)⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)] [Sited L] [Sited L']

def ProductModel.map (M : ProductModel L Ω) (φ : SitedFieldEmbedding L L') : ProductModel L' Ω :=
  ⟨M.toModel.map φ.toEmb, M.sites, M.countable, M.disjoint, fun h t => φ.on (M.on_flag h t)⟩

def ProductModel.congr [DecidableEq κ] {Ω' : κ → Type} [∀ i, Fintype (Ω' i)] (M : ProductModel L Ω') (e : κ ≃ ι) (f : ∀ k, Ω' k ≃ Ω (e k)) : ProductModel L Ω := by
  refine ⟨M.toModel.push (uniform_equiv (e.piCongr f)), M.sites ∘ e.symm, fun _ => M.countable _, M.disjoint.comp_of_injective e.symm.injective, fun {P I} h t => ?_⟩
  refine On.mono (M.on_flag (I := e ⁻¹' I) (fun x y k => (Var.val_comap _).2 (h (e.surjective.forall.2 fun i m => by simp [k i m]))) t) ?_
  exact Set.iUnion₂_subset fun k m => Set.subset_iUnion₂_of_subset (e k) m (by simp)

variable (Ω) in
structure Numbered where
  I : Finset ι
  n : ℕ
  e : Fin n → Inc (∀ i, Ω i)
  is : IsFrame e (coords Ω I)

abbrev Numbered.frame (k : Numbered Ω) : Frame Ω := ⟨k.I, _, k.e, k.is⟩

omit [Sited L'] in
theorem nonempty_productModel (c : ι ↪ Site) (u : ∀ k : Numbered Ω, Label L (Fin k.n → ℝ))
    (h : ∀ k, (u k).law = normal (k.e · |>.H) ∧ (u k).In (On (c '' k.I)))
    (same : ∀ {k l : Numbered Ω} {A : Finset (Fin k.n)} {B : Finset (Fin l.n)} {P}, Builds (k.e '' A) P → Builds (l.e '' B) P →
      ∀ t, u k {x | t ≤ ∑ i ∈ A, x i} ≤ u l {x | t ≤ ∑ i ∈ B, x i}) : Nonempty (ProductModel L Ω) := by
  have full {E : Type} [Fintype E] {e : E → Inc (∀ i, Ω i)} {P I} (h : IsFrame e P) (l : P ≤ coords Ω I) :
      ∃ (k : Numbered Ω) (j : E ↪ Fin k.n), k.I = I ∧ ∀ i, k.e (j i) = e i :=
    ⟨⟨I, _, _, (h.extend l).comp (Fintype.equivFin _).symm⟩, .trans .inl (Fintype.equivFin _).toEmbedding, rfl, by simp [coe_inl]⟩
  have built {P I} (l : P ≤ coords Ω I) : ∃ (k : Numbered Ω) (A : Finset (Fin k.n)), k.I = I ∧ Builds (k.e '' A) P :=
    let ⟨k, j, a, b⟩ := full (.single P) l; ⟨k, {j ()}, a, by simpa [b] using .single P⟩
  have flag P : ∃ y, ∀ k (A : Finset (Fin k.n)), Builds (k.e '' A) P → HasWeight (u k) y (∑ i ∈ A, · i) := by
    obtain ⟨k, A, -, b⟩ := built (P := P) (I := .univ) (by simp)
    have m t : MeasurableSet {x : Fin k.n → ℝ | t ≤ ∑ i ∈ A, x i} := measurableSet_le measurable_const (by fun_prop)
    refine ⟨.ofVar (P := (u k).law) (X := (∑ i ∈ A, · i)) (fun t => u k {x | t ≤ ∑ i ∈ A, x i}) (fun _ _ l => (u k).mono (m _) fun _ => l.trans)
      (memLp_finsetSum _ fun i _ => ?_) (by simp) fun t => ((u k).rk_eq (m t)).symm, fun l B a => ⟨by fun_prop, fun t => (same b a t).antisymm (same a b t)⟩⟩
    rw [(h k).1]; exact (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval (fun i => gaussianReal 0 (k.e i).H.toNNReal) i)
  choose y w using flag
  refine ⟨⟨y, fun {κ _ P n} c => ?_⟩, fun i => {c i}, by simp, fun _ _ => by simp, fun {P I} d t => ?_⟩
  · obtain ⟨k, j, -, e⟩ := full c.isFrame (I := .univ) (by simp)
    refine ⟨(u k).map fun x i => x (j i), by simp [(h k).1, map_normal _ j.injective, e, Inc.H, c.le], fun m l => .map (by fun_prop) ?_⟩
    simpa only [Finset.sum_map] using w _ k (.map j {e | e.2.1 < m e.1}) (by simpa [Set.image_image, e] using c.builds l)
  · classical
    obtain ⟨k, A, e, b⟩ := built (P := P) (I := I.toFinset) (Var.le_def.2 fun x y h => d (by simpa [coords] using h))
    dsimp only; rw [(w P k A b).step]
    exact On.mono ((h k).2 _) (by simp only [e, Set.coe_toFinset, Set.image_eq_iUnion, subset_rfl])

end Gauss

open GaussianFoundations GaussianFoundations.Galois
variable {L L' : Lin}

theorem IsGaussian.map [Sited L] [Sited L'] [h : IsGaussian L] (φ : SitedFieldEmbedding L L') : IsGaussian L' := ⟨fun Ω _ _ => (h.product Ω).map (·.map φ)⟩

theorem HasGaussModels.map [Ranked L] [Ranked L'] [h : HasGaussModels L] (φ : Emb L L') : HasGaussModels L' := ⟨fun Ω _ _ => (h.model Ω).map (·.map φ)⟩

instance IsGaussian.hasGaussModels [Sited L] [h : IsGaussian L] : HasGaussModels L :=
  ⟨fun Ω _ _ => (h.product fun _ : Unit => Ω).map (·.toModel.push (Entropy.uniform_equiv (.funUnique ..)))⟩

end RamanujanBound
