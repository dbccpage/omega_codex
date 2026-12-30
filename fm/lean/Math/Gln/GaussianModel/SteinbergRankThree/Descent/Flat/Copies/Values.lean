import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.FieldMaps

noncomputable section

namespace SteinbergRankThree.Descent.Base.Over.Hom

open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {G : HaarGroup} {A : Base G} {B C : A.Over} (f : B.Hom C) {ι : Type} [Finite ι] {X : B.Ω.Sub ι} {U : Set Site}

theorem range_ground {X : A.Ω.Sub ι} (x : A.v.const X) : (C.const.comp f.emb).range (C.ground.emb X) := by
  obtain ⟨X, -, rfl⟩ := A.const_eq.le x
  exact ⟨B.base X, trivial, ((C.ground_const X).trans (by rw [← f.comm]; rfl)).symm⟩

def var : C.S.Var :=
  let F : C.S.Ground :=
    { C.v.toGround with
      const := (C.const.comp f.emb).range
      rich := SitedFieldEmbedding.rich_range _
      const_space h := by
        obtain ⟨T, m, rfl⟩ := C.frames_eq.le h
        exact C.ground.map_space m ▸ f.range_ground (A.v.const_space m)
      const_D {_ _ ψ} h h' d a b := by
        obtain ⟨T, m, rfl⟩ := C.frames_eq.le h
        obtain ⟨T', m', rfl⟩ := C.frames_eq.le h'
        have fits {T} (m : T ∈ A.v.frames) (a : C.S.Fits (C.ground.frame T) ψ) : A.S.Fits T ψ :=
          ⟨A.v.subset m, C.nhd_eq ▸ a.small, C.bound_eq ▸ a.wide.trans_eq ((C.ground.width_eq m).trans (one_mul _))⟩
        rw [C.ground.sites_eq m, C.ground.sites_eq m'] at d
        simpa only [C.ground.map_D m m' d (fits m a) (fits m' b), Scaling.one_app] using f.range_ground (A.v.const_D m m' d (fits m a) (fits m' b)) }
  ⟨F, C.v.pt, C.v.generic.anti ⟨(SitedFieldEmbedding.range_le _).2 fun _ _ _ => C.const_eq.ge (C.const.range_self _), le_rfl⟩⟩

theorem var_le : f.var.toGround.GroundLe C.v.toGround := ⟨(SitedFieldEmbedding.range_le _).2 fun _ _ _ => C.const_eq.ge (C.const.range_self _), le_rfl⟩

theorem var_field (x : B.v.field X) : f.var.field (f.fn.emb X) :=
  PartialFieldEmb.mem_of_adjoin f.fn.emb (M := f.var.field)
    (fun _ c => by obtain ⟨X, -, rfl⟩ := B.const_eq.le c; exact f.var.const_le ⟨X, trivial, (f.fn_const X).symm⟩)
    (fun ⟨⟨_, m⟩, ψ⟩ => by obtain ⟨T, t, rfl⟩ := B.frames_eq.le m; exact (f.fn_K t ψ).symm ▸ f.var.field_K (C.ground.mem t) ψ) x

instance {k : Lin} [Tensor k] [Complete k] [IsRich k] {j : SitedFieldEmbedding A.k k} (f : B.Hom (A.extend j)) : f.var.Pointed :=
  ⟨(A.change j).rational.mono fun _ h T m ψ => have ⟨X, _, e⟩ := h T m ψ; ⟨B.base X, trivial, congr((A.extend j).const ($f.comm X)).trans e⟩⟩

theorem exists_values (x : B.v.field X) (o : On U X) :
    ∃ Y, C.v.Values (f.fn.emb X) Y ∧ ∀ y, On U (Y y) ∧ (f.var.Rational y → f.var.const (Y y)) :=
  have ⟨Y, a, h⟩ := f.var.exists_values (f.var_field x) (f.fn.emb.on x o)
  ⟨Y, f.var.values_mono f.var_le C.v.generic a, fun y => ⟨(h y).2, fun r => r.adjoin_eq.le (h y).1⟩⟩

theorem over_sys {X : Sys B.Ω} (x : X.Over B.v.const B.v.field) : (f.sys X).Over C.v.const C.v.field :=
  x.map f.fn.emb B.v.const_le (fun _ => f.fn.const) fun _ => f.fn.field

theorem var_const {K : C.Ω.Sub ι} : f.var.const K ↔ ∃ X, B.v.const X ∧ f.fn.emb X = K :=
  ⟨fun ⟨X, _, e⟩ => ⟨B.const X, B.const_eq.ge (B.const.range_self X), (f.fn_const X).trans e⟩, fun ⟨_, c, e⟩ => by
    obtain ⟨X, -, rfl⟩ := B.const_eq.le c; exact ⟨X, trivial, (f.fn_const X).symm.trans e⟩⟩

theorem rawHull_fn {N : B.Ω.Sub ι} (n : B.v.const N) (x : B.v.field X) {Λ : ℝ} (l : 0 ≤ Λ) :
    rawHull C.v.const Λ (f.fn.emb N) (f.fn.emb X) = rawHull B.v.const Λ N X :=
  (f.var.rawHull_eq f.var_le C.v.generic (f.var_const.2 ⟨N, n, rfl⟩) (f.var_field x) l).trans
    (unnormalisedHull_emb f.fn.emb B.v.const_le (fun _ => f.var_const) (B.v.const_le n) x Λ)

theorem hull_sys {X : Sys B.Ω} (x : X.Over B.v.const B.v.field) {Λ : ℝ} (l : 0 ≤ Λ) : (f.sys X).hull C.v.const Λ = X.hull B.v.const Λ :=
  (f.var.hull_eq f.var_le C.v.generic (x.map f.fn.emb B.v.const_le (fun _ c => f.var_const.2 ⟨_, c, rfl⟩) fun _ => f.var_field) l).trans
    (Sys.hull_map f.fn.emb B.v.const_le (fun _ => f.var_const) x Λ)

end SteinbergRankThree.Descent.Base.Over.Hom
