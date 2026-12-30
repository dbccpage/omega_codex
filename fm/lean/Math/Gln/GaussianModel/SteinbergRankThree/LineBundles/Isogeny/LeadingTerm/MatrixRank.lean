import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.LatticeDimension
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.Homogeneous
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.StandardIsogenyData
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.LatticeGenerators

noncomputable section
namespace SteinbergRankThree.Isogeny.Leading
open GaussianFoundations GaussianFoundations.Laurent Maass RankTwoForms Half Lam Bundles World MulOpposite Submodule MeasureTheory
open scoped ENNReal NNReal

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {α β ι P Γ H : Type} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]

theorem toOp_apply (a : Bop K) (v) : toOp a v = Bop.val a (fun _ => v) () := congr($(asEnd.apply_symm_apply (Bop.val a)) (fun _ => v) ())

theorem dim_columns (M : Matrix α β (Bop K)) : dim (combine K M.col).range = .ofReal (marking₂ (M.map toOp)) := by
  rw [dim_eq_rk_colSpan, ← Submodule.map_top, colSpan_map (F := matMap (M.map toOp)), colSpan_top]; · rfl
  intro v; ext; simp [toOp_apply]

variable [Datum] [AdicField σ K] [Leaf P] {S : Set Site}

theorem dim_expansion_le {J : Jets K P} (d : Disjoint S J.chart.sites) (M : Matrix α α (Poly (Bop K) ι)) (o : ∀ r c n, ((M r c).coeff n).On S)
    (ν : (ι →₀ ℕ) → J.End) {t : J.Fun} (h : IsOff S t) [Nonempty α] :
    dim (combine K fun c r => ((M r c).coeff.sum fun n w => ν n * J.left w) t).range ≤ .ofReal (polyRank (M.map (polyMap toOp)) 0) := by
  classical
  let s := insert 0 (Finset.univ.biUnion fun a : α × α => (M a.1 a.2).coeff.support)
  have : Nonempty s := ⟨0, by simp [s]⟩
  let C : Matrix (α × s) α (Bop K) := .of fun r c => (M r.1 c).coeff r.2
  let F : (α × s → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] α → J.Fun := .pi fun r => (combine K fun n : s => ν n t) ∘ₗ .funLeft _ _ (r, ·)
  refine .trans (dim_mono ?_) ((dim_map_le F _).trans ((dim_columns C).trans_le (ENNReal.ofReal_le_ofReal ?_)))
  · simp only [range_combine, map_span, ← Set.range_comp]
    refine le_of_eq (congrArg (span _ <| Set.range ·) (funext₂ fun c r => ?_))
    have e (n) : J.left ((M r c).coeff n) t = op ((M r c).coeff n) • t := Jets.Fun.ext fun z =>
      ((Jets.Off.of_on (o ..) d).left_apply ..).trans ((o ..).commute (h z) disjoint_compl_right)
    rw [Finsupp.sum_of_support_subset (s := s) _ (fun n m => Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨(r, c), by simp, m⟩)) _ (by simp),
      ← Finset.sum_coe_sort]
    simp [F, C, e]
  · rw [← matrixRank_submatrix_of_surjective _ (Prod.fst_surjective (β := α)) (Prod.snd_surjective (α := α × s))]
    convert matrixRank_minor_le_polyRank (M.map (polyMap toOp)) (a := 0) (fun x : (α × s) × α => (x.1.1, x.1.2)) (c := fun x => (x.2, 0)) fun _ => le_rfl
    ext : 1; simp [minor, C, ← AddMonoidAlgebra.one_def]

variable [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H]

theorem exists_latticeDim_le (L : Label K P Γ H) (c : S.Countable) (d : Disjoint L.allSites S) {i : Bop K} {u : ι → Coeffs (Bop K)} (oi : i.On S)
    (ou : ∀ b, ∀ a ∈ (u b).entries, a.On S) (x : ι → Fin 2 → L.End) (h : ∀ a b m n, Commute (x a m) (x b n))
    (k : ∀ w, L.Off w → ∀ b n, Commute (L.left w) (x b n)) {j} {ρ : σ → H → P → ℝ≥0} (f : IsNefApproximable j ρ) : ∃ C : ℕ, ∀ {m} (p : Fin m → Pencil ι),
    latticeDim ((pi .univ fun _ => L.lat j ρ).map (act (kron fun j => segreAt (L.left i) (fun b => (u b).map L.left) x (p j)))) ≤
      C * .ofReal (polyRank (pencils (toOp i) (fun b => (u b).map toOp) p) 0) := by
  obtain ⟨n, t, o, e⟩ := L.exists_openLat f c d
  replace d : Disjoint S L.chart.sites := (d.mono_left Set.subset_union_right).symm
  let R : Subring (Bop K) := ⟨⟨⟨⟨{a | a.On S}, .mul⟩, .one⟩, .add, .zero⟩, .neg⟩
  have off (a : R) : L.Off a.1 := .of_on a.2 d
  let φ : R →+* L.End := .mk' ⟨⟨fun a => L.left a, Jets.left_one⟩, fun a b => (off a).left_mul (off b)⟩ fun a b => (off a).left_add (off b)
  obtain ⟨u, rfl⟩ : ∃ v : ι → Coeffs R, (fun b => (v b).map R.subtype) = u := by
    obtain ⟨u, rfl⟩ := coeffs_surjective.comp_left u
    exact ⟨fun b => coeffs fun v => ⟨u b v, ou b _ (by simp)⟩, rfl⟩
  refine ⟨n, fun {m} p => ?_⟩
  obtain ⟨ν, E⟩ := exists_expansion φ ⟨i, oi⟩ u x h (fun w => k _ (off w)) p
  have b (a) := dim_expansion_le d ((pencils ⟨i, oi⟩ u p).map (polyMap R.subtype)) (fun r c n => by rw [Matrix.map_apply, coeff_polyMap]; exact Subtype.prop (p := (· ∈ R)) _) ν (o a)
  conv at b => enter [a, 2]; rw [pencils_map, pencils_map]
  refine .trans (dim_mono ?_) ((dim_iSup_le _).trans ((Finset.sum_le_sum fun a _ => b a).trans (by simp)))
  refine span_le.2 (Set.forall_mem_image.2 fun s m => ?_)
  let M := kron fun j => segreAt (φ ⟨i, oi⟩) (fun b => (u b).map φ) x (p j)
  change act M s ∈ _
  rw [show act M s = ∑ c, LinearMap.pi (M · c) (s c) by ext1; simp]
  refine sum_mem fun c _ => (span_le (s := .range t) (p := comap (LinearMap.pi (M · c)) (iSup _))).2 (Set.range_subset_iff.2 fun a => mem_iSup_of_mem a ?_) ?_
  · rw [range_combine]; refine subset_span ⟨c, funext fun r => ?_⟩
    simp only [LinearMap.pi_apply, M, E]; exact LinearMap.congr_fun (Finsupp.sum_mapRange_index (f := R.subtype) (hf := rfl) (h := fun n w => ν n * L.left w) (by simp)) _
  · exact span_le_restrictScalars (UnitBallSubring₆ K) _ _ (submoduleInterior_le _ (e.ge (m c trivial)))

end SteinbergRankThree.Isogeny.Leading
