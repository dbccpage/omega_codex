import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.DeepListPositions
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.NoNarrowPeak
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.SpectralGapMixing

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory
open Filling hiding pw
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf (Roots Shtuka pw)
open Matrix.SpecialLinearGroup (transvection transvection_coe transvection_inv)
open scoped MatrixGroups Matrix

variable [Base] [SteinbergRankThree.Datum] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {P : SplitPrime B ℓ}

def flip : Pos P ≃ₜ* Pos P :=
  let f (z : Pos P) : Pos P := (z.1, z.2⁻¹.transpose)
  have i (z) : f (f z) = z := Prod.ext rfl (Subtype.ext ((congrArg Matrix.transpose (Matrix.adjugate_transpose z.2⁻¹.1).symm).trans (congrArg Subtype.val (inv_inv z.2))))
  have c : Continuous f := continuous_fst.prodMk (continuous_induced_rng.2 (continuous_matrix fun i j => (Ergodic.continuous_entry j i).comp (continuous_inv.comp continuous_snd)))
  ⟨⟨⟨f, f, i, i⟩, fun a b => Prod.ext rfl (Subtype.ext ((congrArg (fun s : SL(n, ℚ_[ℓ]) => s.1ᵀ) (mul_inv_rev a.2 b.2)).trans (Matrix.transpose_mul ..)))⟩, c, c⟩

@[simp] theorem flip_flip (z : Pos P) : flip (flip z) = z := flip.left_inv z
@[simp] theorem flip_fst (z : Pos P) : (flip z).1 = z.1 := rfl
theorem flip_snd (z : Pos P) : (flip z).2.1 = z.2⁻¹.1ᵀ := rfl
@[simp] theorem flip_inl (g : P.G) : flip (g, 1) = (g, 1) := Prod.ext rfl (Subtype.ext (by rw [flip_snd, inv_one]; exact Matrix.transpose_one))

variable (P) in
def leafLattice : Subgroup (Pos P) := (flip.toMonoidHom.comp P.diag).range

variable (P) in
def haar : Measure (Pos P) := (IsLattice.prob P.diag).map flip

instance : IsProbabilityMeasure (haar P) := by unfold haar; infer_instance

theorem isLattice_leaf : IsLattice (leafLattice P).subtype :=
  have l : IsLattice (flip.toMonoidHom.comp P.diag) := .map P.diag flip fun _ => rfl
  ⟨Subtype.val_injective, fun c => ((l.finite c).image (MonoidHom.rangeRestrict _)).subset (by rintro ⟨_, γ, rfl⟩ m; exact ⟨γ, m, rfl⟩),
    l.cocompact.imp fun _ h => ⟨h.1, fun x => (h.2 x).elim fun γ m => ⟨⟨_, γ, rfl⟩, m⟩⟩⟩

theorem faithful_leaf : ∀ γ ∈ leafLattice P, γ.1 = 1 → γ = 1 := by
  rintro _ ⟨γ, rfl⟩ e
  rw [show γ = 1 from Subtype.ext (Units.ext ((Alg.of (B := B) P.Scal).injective (congr(($e).1.1).trans (map_one _).symm))), map_one]

theorem spreads : Spreads (leafLattice P) (haar P) := fun U u ε e => by
  obtain ⟨W, l, o, m⟩ := mem_nhds_iff.1 ((map_continuous (flip (P := P))).tendsto' 1 1 (map_one _) u)
  obtain ⟨S, p, a, b, h⟩ := Ergodic.exists_walk (ι := .inl _ _) P.gap (π := Prod.fst) (continuous_fst.prodMk continuous_const) rfl
    (fun _ _ => Prod.ext (by simp) (by simp)) o m e
  refine ⟨S, p, a, b, fun A C o i s w => ?_⟩
  have M := (o.preimage flip.continuous).measurableSet
  have := h (fun z => C.indicator (fun _ => 1) (flip z)) ((flip ⁻¹' A).indicator 1) 0
    ⟨fun γ x => indicator_eq_indicator (by simpa using! i _ ⟨γ, rfl⟩ (flip x)) rfl, measurable_one.indicator M, fun x => by unfold indicator; split <;> simp⟩
    (fun x u m => indicator_apply_le' (fun k => by simp [s _ k _ (show flip u ∈ U from l m)]) fun _ => by simp [indicator_nonneg]) (flip w)
  rw [integral_indicator_one (s := flip ⁻¹' A) M, ← map_measureReal_apply (map_continuous flip).measurable o.measurableSet] at this
  simpa using! this

variable {I O : Type} {𝒰 : Ultrafilter I} {Ω K : Lin} [Tensor Ω] [Tensor K] [ValuedField K] {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl}

structure Covering (Y : Filled (leafLattice P) V out y) (k : SubField V.K) (φ : Y.Pt → SitedFieldEmbedding Ω V.K) where
  good : Set Y.Pt
  act : Pos P → SitedFieldEmbedding Ω Ω
  ae (r : Fin 2 → ℕ) : good ∈ (deep Y.toric (r ·)).mean.ae
  move (a) {x} : x ∈ good → Y.toric.move a x ∈ good ∧ φ (Y.toric.move a x) = (φ x).comp (act a)
  shift {γ x} : γ ∈ leafLattice P → x ∈ good → shift Y γ x ∈ good ∧ φ (shift Y γ x) = φ x
  limit : ∀ᵐ z, ∃ x ∈ good, (∀ ε > 0, Near Y ε x z) ∧ IsRational k (φ x) ∧ Tendsto φ (around Y z ⊓ 𝓟 good) (𝓝 (φ x))
  moves : ∃ g, ∃ E : Ω.Sub Unit, act (g, 1) E ≠ E

namespace Covering

variable {Y : Filled (leafLattice P) V out y} {k : SubField V.K} {φ : Y.Pt → SitedFieldEmbedding Ω V.K} (c : Covering Y k φ) {J : Finset ℕ} {C C' : Set (Pos P)}

def germs : Germs Ω k P :=
  have r {a} (z) (h) : Tendsto (·.comp (c.act a)) (map φ (around Y z ⊓ 𝓟 c.good)) (map φ (around Y (z * a) ⊓ 𝓟 c.good)) := tendsto_map'_iff.2 <|
    (tendsto_map.comp ((tendsto_move h z).inf (tendsto_principal_principal.2 fun _ m => (c.move a m).1))).congr' (mem_inf_of_right fun _ m => (c.move a m).2)
  { near z := map φ (around Y (flip z) ⊓ 𝓟 c.good)
    act a := c.act (flip a)
    eventually_mem h := ((flip.continuous.tendsto _).eventually (eventually_around (mem_inf_principal.1 h))).mono fun _ => mem_inf_principal.2
    left γ z := map_mul flip _ z ▸ (tendsto_map.comp ((tendsto_shift _ _).inf (tendsto_principal_principal.2 fun _ m => (c.shift ⟨γ, rfl⟩ m).1))).congr'
      (mem_inf_of_right fun _ m => (c.shift ⟨γ, rfl⟩ m).2)
    right g z := map_mul flip z _ ▸ r _ (by simp)
    levi {i j} d t z u v := map_mul flip z _ ▸ r _ (diag_translate fun a b => by
      rw [flip_snd, transvection_inv, transvection_coe]; simp [Matrix.one_apply, Matrix.single_apply]; grind)
    limit := ((tendsto_ae P flip).eventually c.limit).mono fun _ ⟨x, g, e, r, t⟩ => ⟨φ x, fun _ h =>
      let ⟨ε, p, h⟩ := mem_around.1 (mem_inf_principal.1 h); h.self_of_nhds x (e ε p) g, t, r⟩
    moves := by simpa using c.moves }

theorem separates (a : IsCompact C) (b : IsCompact C') (d : ∀ z ∈ C, ∀ w ∈ C', ¬Twin P (flip z) (flip w)) : ∃ l m, Separates k (1 / 2) l m ∧ ∀ U ∈ l, ∀ U' ∈ m,
    ∀ᶠ ε in 𝓝[>] 0, (∀ᶠ w in 𝓝ˢ C, ∀ x, Near Y ε x w → x ∈ c.good → φ x ∈ U) ∧ ∀ᶠ w in 𝓝ˢ C', ∀ x, Near Y ε x w → x ∈ c.good → φ x ∈ U' :=
  ⟨_, _, c.germs.separates (a.image (map_continuous flip)) (b.image (map_continuous flip)) (by simpa only [forall_mem_image]) one_half_pos one_half_lt_one.le, fun U u U' v => by
    simp only [iSup_image, mem_iSup, germs, flip_flip, Filter.mem_map, mem_inf_principal] at u v
    exact (near_compact a u).and (near_compact b v)⟩

variable (h : Tubular Y J)
include c h

theorem recognised {A} (i : OfLabels (leafLattice P) J (· ∈ A)) (z : haar P (frontier A) = 0) (t : ∀ z w, Twin P z w → flip w ∈ A → flip z ∈ A) :
    Recognised Y.toric (label Y J ⁻¹' A) k φ := fun η η0 => by
  obtain ⟨M, _, j, o, sub, small, cl, -⟩ := i.frontier.exists_open (μ := haar P) isClosed_frontier η0
  obtain ⟨Q, q, co⟩ := h.lattice.cocompact
  obtain ⟨l, m, s, u⟩ := c.separates ((q.diff o).diff (isOpen_interior (s := A))) ((q.diff o).inter_right (isClosed_closure (s := A))) fun z a w b e =>
    a.1.2 (sub ⟨subset_closure (by simpa using t _ _ e (by simpa using interior_subset (not_not.1 fun o => b.1.2 (sub ⟨b.2, o⟩)))), a.2⟩)
  refine ⟨l, m, s, fun U a U' b => ?_⟩
  obtain ⟨ε, ⟨a, b⟩, e, p⟩ := ((u U a U' b).and (h.eventually_at.and self_mem_nhdsWithin)).exists
  refine (tendsto_natCast_atTop_atTop.frequently (p := fun r => c.good ∈ (ray Y.toric r).mean.ae) (.of_forall fun r => c.ae fun _ => r)).mp ?_
  filter_upwards [(tendsto_atTop.2 fun r => eventually_all.2 fun k => eventually_ge_atTop (r k) : Tendsto (fun (r : ℝ) (_ : Fin 2) => r) atTop atTop).eventually
    (h.eventually_near p), eventually_gt_atTop 0] with r near r0 good
  have le := (h.prob_le spreads (r := fun _ => r) (.inr fun _ => r0) j.closure isClosed_closure).trans (((measureReal_mono (μ := haar P) cl).trans small).trans_eq (c := η) (by simp [measureReal_def, z]))
  refine ⟨le_trans (Weight.prob_mono_ae _ ?_) le, le_trans (Weight.prob_mono_ae _ ?_) le⟩ <;> filter_upwards [near, good] with x ⟨core, w, k⟩ g m <;>
    obtain ⟨γ, q⟩ := co w <;> refine subset_closure (by_contra fun o => m.2 (mem_preimage.2 ((c.shift γ.2 g).2 ▸ ?_))) <;>
    have E {A} (i : OfLabels (leafLattice P) J (· ∈ (A : Set _))) : (label Y J x ∈ A) = (γ.1 * w ∈ A) := (h.apply_eq i (h.at_label core) (e core k)).trans (i.left γ.2 w).symm
  · exact a.self_of_nhdsSet _ ⟨⟨q, E j ▸ o⟩, fun k => m.1 ((E i).mpr (interior_subset k))⟩ _ (k.shift γ) (c.shift γ.2 g).1
  exact b.self_of_nhdsSet _ ⟨⟨q, E j ▸ o⟩, subset_closure ((E i).mp m.1)⟩ _ (k.shift γ) (c.shift γ.2 g).1

end Covering

end SteinbergForms.Cover.Points
