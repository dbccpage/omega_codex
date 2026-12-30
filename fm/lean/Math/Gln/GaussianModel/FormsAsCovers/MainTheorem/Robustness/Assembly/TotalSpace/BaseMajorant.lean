import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.ModelExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.InscribedPolytopes

noncomputable section
namespace FormsAsCovers.Summit.Total
open Filter Topology Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers NumberField
open GaussianFoundations (Lin World)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n}
  [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (T : Total 𝓖 𝓗 S) (full : T.IsFull)

def innerBase : T.counted.Base 1 := T.tameBase full

variable {T}

def HasGauge (o : ℕ) : Prop := Graph.base n < o ∧ ∃ C ≥ 0, ∀ f p, |(T.place p).1.det.G f| ≤ f.gauge o * (C * (T.innerBase full).size p)

theorem eventually_hasGauge : ∀ᶠ o in atTop, HasGauge full o :=
  let ⟨C, z, h⟩ := (T.isTame full).ball; (eventually_gt_atTop _).and (h.mono fun _ h => ⟨C, z, h⟩)

theorem inner_dense : ∃ s : Set (T.innerBase full).counted.E, s.Countable ∧
    ∀ ψ, ∀ ε > 0, ∃ χ ∈ s, ∀ p, |(T.innerBase full).counted.val p χ - (T.innerBase full).counted.val p ψ| ≤ ε * majorant p := by
  obtain ⟨o, -, C, -, gauge⟩ := (eventually_hasGauge full).exists
  refine separable (T.innerBase full).counted.mem_units (n := fun _ : Unit => Graph.base n) (c := fun _ p => (T.place p.1).1.det)
    (fun _ => ⟨(T.places.dets.fixed ·.1), fun f => (T.exists_exp full f).imp fun _ e => funext (e ·.1), o, C, fun f p => (gauge f p.1).trans_eq (by rw [mul_left_comm, mul_assoc]; rfl)⟩)
    (Set.countable_range fun i (p : (T.innerBase full).Place) => (T.place p.1).2 i)
    (Set.range_subset_iff.2 fun i => ⟨T.lowExp full 0 (.single i 1), funext fun p => (T.val_lowExp ..).trans (by simp [Over.extra])⟩) ?_
  rintro _ ⟨ψ, rfl⟩
  obtain ⟨φ, χ, e⟩ := T.exists_lowExp full ψ
  refine Set.mem_of_eq_of_mem (funext (e ·.1)) (Submodule.add_mem _ (y := fun p : (T.innerBase full).Place => Over.extra (T.place p.1).2 χ) (Submodule.subset_span (.inr (Set.mem_iUnion.2 ⟨(), φ, rfl⟩)))
    (Submodule.span_mono Set.subset_union_left (Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨χ, funext fun p => ?_⟩)))
  simp [Over.extra, Finsupp.linearCombination_apply, Finsupp.sum]

theorem eventually_legs : ∀ᶠ A in (T.innerBase full).counted.models, ∃ v, Exact.IsBasePolytope (T.place · |>.1.det) 0 ((T.innerBase full).pull v) ∧ A.model.Pseudo (v - majorant) := by
  let B := T.innerBase full
  filter_upwards [eventually_all.2 fun j => B.counted.eventually_mem (full.holds.half j)] with A mem
  obtain ⟨k, mem⟩ := (eventually_all.2 mem).exists
  choose f e using exists_leg full
  have side (j) : IsPolytope fun G : Val (A.model.E k) => max (G ⟨_, mem j⟩) 0 := IsPolytope.sup (Toric.isPolytope_lin _) .zero
  have q := (side 0).add (side 1)
  have big : A.model.IsBig _ := ⟨A.model.isConvex q, fun _ => add_nonneg (le_max_right ..) (le_max_right ..), (Prime.Yoneda.vol_box full).trans_eq <| .symm <|
    (A.model.vol_eq q).symm.trans (((A.piece k).chart.vol_eq q).trans ((congrArg (Volume.vol · _) (A.piece k).numbers).trans (Powers.Vol.vol_comap _ _ q)))⟩
  obtain ⟨C, C0, h⟩ := big.exists_pseudo Divisors.majorant_mem
  refine ⟨_, (congrArg (Exact.IsBasePolytope _ 0) ?_).mp (.smul C0.le (.add (.sup (.unit (f 0)) (.line 0)) (.sup (.unit (f 1)) (.line 0)))), h⟩
  ext p
  refine B.cases p (fun q => ?_) fun p z => ?_
  · rw [Counted.Base.pull_val]; simp [← e]; exact .inl rfl
  have this (ψ) : T.val p (full.hom.exp ψ) = 0 := DFunLike.congr_fun (Counted.Base.val_zero z) ψ
  rw [Counted.Base.pull_zero z]; simp [← e, this]

end FormsAsCovers.Summit.Total
