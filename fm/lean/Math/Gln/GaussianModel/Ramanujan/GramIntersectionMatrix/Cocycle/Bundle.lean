import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Cocycle.Ratio
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.Rank
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactnessForms

noncomputable section
namespace RamanujanBound.Variety.Placing
open Matrix Function
variable {k Φ ι : Type} [Field k] [Fintype ι] {X : Variety k} {R : Subalgebra k (Φ → k)} (U : X.Placing R) (ρ : Φ → Φ → Matrix ι ι k)

structure IsVector (g : X.G) (c : Φ → ι → k) : Prop where
  regular (i) : (c · i) ∈ R
  move {w w'} : U.pt w = U.pt w' → c w' = U.scale w w' g • c w ᵥ* ρ w w'

structure Coords (E : X.Mod) where
  coord (w : Φ) : E →ₛₗ[(U.val w : X.A →+* k)] ι → k
  vector {g e} : e ∈ E.deg g → U.IsVector ρ g (coord · e)
  onto (w) : Surjective (coord w)

variable {U ρ} {E : X.Mod} {g : X.G} {w₀ : Φ} {c : Φ → ι → k}

theorem IsVector.zero : U.IsVector ρ g fun _ => 0 := ⟨fun _ => R.zero_mem, by simp⟩
theorem IsVector.add {c'} (h : U.IsVector ρ g c) (h' : U.IsVector ρ g c') : U.IsVector ρ g fun w => c w + c' w :=
  ⟨fun i => R.add_mem (h.regular i) (h'.regular i), fun e => by simp [h.move e, h'.move e, add_vecMul]⟩
theorem IsVector.smul {a l} (h : U.IsVector ρ g c) (d : a ∈ X.deg l) : U.IsVector ρ (l + g) fun w => U.val w a • c w :=
  ⟨fun i => R.mul_mem (U.regular a) (h.regular i), fun e => by rw [h.move e, val_move d e, AddChar.map_add_eq_mul, smul_vecMul]; module⟩

namespace Coords
variable (C : U.Coords ρ E)

def null : Submodule X.A E := .span _ {e | (∃ g, e ∈ E.deg g) ∧ ∀ w, C.coord w e = 0}
instance : E.Homog C.null := E.homog_span fun _ h => h.1
theorem null_le (w) : C.null ≤ (C.coord w).ker := Submodule.span_le.2 fun _ h => h.2 w
theorem mem_null {e} (d : e ∈ E.deg g) (z : ∀ w, C.coord w e = 0) : e ∈ C.null := Submodule.subset_span ⟨⟨g, d⟩, z⟩

def quot : U.Coords ρ (E.quot C.null) where
  coord w := C.null.liftQ _ (C.null_le w)
  vector := by rintro g _ ⟨e, d, rfl⟩; exact C.vector d
  onto w := .of_comp (g := C.null.mkQ) (C.onto w)

def Faithful : Prop := ∀ ⦃g e e'⦄, e ∈ E.deg g → e' ∈ E.deg g → (∀ w, C.coord w e = C.coord w e') → e = e'

theorem faithful_quot : C.quot.Faithful := by
  rintro g _ _ ⟨e, d, rfl⟩ ⟨e', d', rfl⟩ h
  exact (Submodule.Quotient.eq _).2 (C.mem_null (sub_mem d d') fun w => (map_sub ..).trans (sub_eq_zero.2 (h w)))

variable [X.Projective]

theorem exists_homog (w v) : ∃ g, ∃ e ∈ E.deg g, C.coord w e = v := by
  obtain ⟨e, rfl⟩ := C.onto w v
  refine E.induction (fun g e d => ⟨g, e, d, rfl⟩) ?_ e
  rintro x y ⟨g, e, d, h⟩ ⟨g', e', d', h'⟩
  obtain ⟨l, ⟨a, ha, n⟩, b, hb, n'⟩ := (U.pt w).exists_add_mem_cone (g - g')
  rw [mem_iff ha] at n
  rw [mem_iff hb] at n'
  refine ⟨l + g, _, add_mem (E.smul_mem (Submodule.smul_mem _ (U.val w a)⁻¹ ha) d) (E.smul_mem' (Submodule.smul_mem _ (U.val w b)⁻¹ hb) d'), ?_⟩
  simp [-smul_assoc, *]

theorem exists_sum [U.Covers] [DecidableEq ι] {d : ι → X.G} {e : ι → E} (hd : ∀ i, e i ∈ E.deg (d i)) (one : ∀ i, C.coord w₀ (e i) = (1 : Matrix ι ι k) i)
    (h : U.IsVector ρ g c) : ∃ (s : X.Form) (a : ι → X.A), U.val w₀ s.val ≠ 0 ∧ (∀ i, a i ∈ (U.pt w₀).ideal ↔ c w₀ i = 0) ∧
      (∀ i, U.val w₀ (a i) = U.val w₀ s.val * c w₀ i) ∧ ∑ i, a i • e i ∈ E.deg (s.deg + g) ∧ ∀ w, C.coord w (∑ i, a i • e i) = U.val w s.val • c w := by
  obtain ⟨σ, S⟩ := U.exists_slice w₀
  let M (w) : Matrix ι ι k := .of fun i => C.coord w (e i)
  have D := S.ratio (det_mem (M := M) fun i => (C.vector (hd i)).regular)
  have n : (M (σ w₀)).det ≠ 0 := by simp [S.self, show M w₀ = 1 from funext one]
  have N (i) := S.ratio (det_mem (M := fun w => (M w).updateRow i (c w)) fun j l => by
    by_cases z : j = i
    · simpa [z] using h.regular l
    · simpa [z, M] using (C.vector (hd j)).regular l)
  obtain ⟨s, a, z, p, ha, v⟩ := Ratio.common (g := fun i => g - d i) (fun i => (S.scale (g - d i)).smul ((D.inv n).mul (N i))) (S.pt.and (D.ne n))
  have key (w) : C.coord w (∑ i, a i • e i) = U.val w s.val • c w := by
    by_cases z : U.val w s.val = 0
    · simp [v, z]
    obtain ⟨p, n⟩ := p w z
    have := mulVec_cramer (M (σ w))ᵀ (c (σ w))
    rw [det_transpose, ← inv_smul_eq_iff₀ n, mulVec_transpose, vecMul_eq_sum] at this
    rw [h.move p, ← this]
    simp only [map_sum, Finset.smul_sum, sum_vecMul, smul_vecMul, cramer_transpose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, (C.vector (hd i)).move p, RingHom.coe_coe, v, AddChar.map_sub_eq_div]
    simp only [smul_smul]
    have := scale_ne (U := U) (σ w) w (d i)
    congr 1; field_simp
  have val (i) : U.val w₀ (a i) = U.val w₀ s.val * c w₀ i := by simpa [one, one_apply] using congr($(key w₀) i)
  exact ⟨s, a, z, fun i => by simp [mem_iff (ha i), val, z], val, Submodule.sum_mem _ fun i _ => E.smul_mem' (ha i) (hd i), key⟩

variable [U.Covers]

theorem surjOn {F : X.Mod} {D : U.Coords ρ F} (h : D.Faithful) (u : E ⟶ F) (c : ∀ w e, D.coord w (u e) = C.coord w e) : X.SurjOn .univ u.hom := by
  classical
  refine Mod.surjOn_of_deg u fun x _ g f hf => ?_
  obtain ⟨w, l⟩ := U.exists_le x
  choose d e hd one using fun i => C.exists_homog w ((1 : Matrix ι ι k) i)
  obtain ⟨s, a, n, -, -, m, q⟩ := C.exists_sum hd one (D.vector hf)
  exact ⟨s.val, fun m => n ((U.mem_pt w s).1 (l m)), _, h (u.map_mem m) (F.smul_mem s.mem hf) fun w => by rw [c, q]; simp⟩

variable {C} [X.Integral]

theorem Faithful.bundle [f : Module.Finite X.A E] (h : C.Faithful) : X.BundleOfRank E (Fintype.card ι) := by
  classical
  suffices ∀ x, ∃ u : (ι →₀ X.A) →ₗ[X.A] E, X.IsoOn {x} u by
    choose u i using this
    exact ⟨⟨f, fun x _ => (i x).flatOn_iff.1 flatOn_of_flat x rfl⟩, fun x => ((i x).stalkEquiv rfl).finrank_eq.symm.trans ((bundleOfRank_free ι).rank x)⟩
  intro x
  obtain ⟨w, l⟩ := U.exists_le x
  choose d e hd one using fun i => C.exists_homog w ((1 : Matrix ι ι k) i)
  obtain ⟨u, hu⟩ : ∃ u : X.free (-d) ⟶ E, ∀ a : ι →₀ X.A, u a = ∑ i, a i • e i :=
    ⟨E.freeDesc _ e (by simpa), fun a => Finsupp.sum_fintype _ _ (by simp)⟩
  refine ⟨u.hom, IsoOn.generise (S := {U.pt w}) (.mk (Mod.injOn_of_deg u ?_) (Mod.surjOn_of_deg u ?_)) (by simpa)⟩ <;> rintro _ rfl g a ha
  · intro z
    obtain ⟨σ, S⟩ := U.exists_slice w
    let M (w) : Matrix ι ι k := .of fun i => C.coord w (e i)
    have D := (S.ratio (det_mem (M := M) fun i => (C.vector (hd i)).regular)).ne (by simp [S.self, show M w = 1 from funext one])
    choose b n q using fun i => killed (U := U) (w₀ := w) (Mod.mem_free.1 ha i) <| by
      filter_upwards [S.pt, D] with v p n
      have := eq_zero_of_vecMul_eq_zero (v := fun i => U.val (σ v) ((a : ι →₀ X.A) i)) n <| by
        rw [vecMul_eq_sum, ← (C.coord (σ v)).map_zero, ← z, hu, map_sum]
        exact Finset.sum_congr rfl fun i _ => ((C.coord _).map_smulₛₗ ..).symm
      rw [val_move (Mod.mem_free.1 ha i) p, show U.val _ _ = 0 from congr($this i), mul_zero]
    refine ⟨∏ i, b i, (U.pt w).ideal.primeCompl.prod_mem fun i _ => n i, Finsupp.ext fun i => ?_⟩
    exact zero_dvd_iff.1 (q i ▸ mul_dvd_mul_right (Finset.dvd_prod_of_mem b (Finset.mem_univ i)) _)
  · obtain ⟨s, b, n, -, -, m, q⟩ := C.exists_sum hd one (C.vector ha)
    exact ⟨s.val, mt (U.mem_pt w s).1 n, Finsupp.equivFunOnFinite.symm b, (hu _).trans (h m (E.smul_mem s.mem ha) fun w => (q w).trans (by simp))⟩
end Coords
end RamanujanBound.Variety.Placing
