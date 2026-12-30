import Gln.GaussianModel.TensorProducts.Crossing.Sublattices
import Gln.GaussianModel.TensorProducts.CuspForms.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.SublatticeValues

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace GaussianTensorProducts.Cross
open Grand Grand.𝔸 FormsAsCovers.Tests NumberField Finset
open Grand.Chain (join)
open RamanujanBound.Cusp (GA global comp latFun)
open RamanujanBound.Statement (matrixAt HasSatake)
open RamanujanBound.Lat (std)
open Grand.Cusp (unitsOff mem_unitsOff mem_unitsOff_empty)
open GaussianFoundations.Ideles (Place)

variable {n ℓ j N : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {v : Place ℚ}

structure IsSub (ℓ : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (g : GL (Fin n) ℝ) (u : GL (Fin n) Zhat) : Prop where
  real : g.1 = A.map Int.cast
  finite {N : ℕ} : ¬ℓ ∣ N → ∀ i j, (u.1 i j).1 - A i j ∈ multiples N

theorem toGL_mem {h : GL (Fin n) 𝔸} : toGL h ∈ unitsOff n ∅ ↔ ∃ g u, join g u = h := by
  have : toGL h ∈ unitsOff n ∅ ↔ finiteGL h ∈ integralGL _ := by
    simp only [mem_unitsOff_empty, mem_integralGL, ← map_inv, val_toGL, Matrix.map_apply, toAdele_mem_integral, forall_and]; rfl
  rw [this]
  exact ⟨fun ⟨u, e⟩ => ⟨realGL h, u, (congrArg (joinGL _) e).trans (joinGL_parts h)⟩, fun ⟨g, u, e⟩ => ⟨u, e ▸ (finiteGL_joinGL g _).symm⟩⟩

theorem mem_place (p : v.asIdeal = .span {↑ℓ}) : ↑N ∈ v.asIdeal ↔ ℓ ∣ N := by
  rw [p, Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv, map_natCast, map_natCast, Int.natCast_dvd_natCast]

theorem exists_isSub (p : v.asIdeal = .span {↑ℓ}) (d : Associated A.det ((ℓ : ℤ) ^ j)) {h : GL _ (v.adicCompletion ℚ)} (l : h.1 = A.map Int.cast) :
    ∃ g u, IsSub ℓ A g u ∧ ∃ γ, toGL (join g u) = (matrixAt v h)⁻¹ * global γ := by
  obtain ⟨γ, e, m⟩ := Cusp.exists_unitsOff (M := A.map Int.cast) (j := j) p (by simpa [Int.cast_det] using d.map (Int.castRingHom (𝓞 ℚ)))
  replace e (i j) : (global γ).1 i j = A i j := by simp [e]
  obtain rfl : comp v (global γ) = h := Units.ext (Matrix.ext fun i j => by rw [RamanujanBound.Cusp.comp_apply, e, l, map_intCast]; rfl)
  obtain ⟨g, u, k⟩ := (toGL_mem (h := toGL.symm ((matrixAt v (comp v (global γ)))⁻¹ * global γ))).1 (by rwa [toGL.apply_symm_apply])
  rw [toGL.eq_symm_apply] at k
  have diff (i j) : toAdele (g.1 i j - A i j, u.1 i j - A i j) = ((matrixAt v (comp v (global γ)))⁻¹ * global γ).1 i j - (global γ).1 i j := by
    rw [← k, e, ← map_intCast toAdele (A i j)]; exact map_sub toAdele (_, _) (A i j)
  refine ⟨g, u, ⟨Matrix.ext fun i j => ?_, fun {N} o i j => ?_⟩, γ, k⟩
  · refine eq_of_abs_sub_eq_zero ((norm_arch_toAdele (g.1 i j - A i j, u.1 i j - A i j)).symm.trans ?_)
    have : GaussianFoundations.Ideles.arch (((matrixAt v (comp v (global γ)))⁻¹ * global γ).1 i j) = GaussianFoundations.Ideles.arch ((global γ).1 i j) :=
      congrArg (·.1 i j) (show RamanujanBound.Cusp.compArch ((matrixAt v (comp v (global γ)))⁻¹ * global γ) = RamanujanBound.Cusp.compArch (global γ) by simp)
    rw [diff, map_sub, this, sub_self]; classical exact norm_zero (E := mixedEmbedding.mixedSpace ℚ)
  refine (toAdele_mem_multiples (x := (g.1 i j - A i j, _)) (by rintro rfl; simp at o)).1 (GaussianFoundations.Ideles.mem_multiples.2 fun w => ?_)
  rw [diff]
  obtain rfl | ne := eq_or_ne w v
  · exact (GaussianFoundations.Ideles.mem_integral.1 (sub_mem (mem_unitsOff_empty.1 m i j).1 (e i j ▸ intCast_mem ..)) w).trans
      (by simpa using (Cusp.norm_eq_one (mt (mem_place p).1 o)).ge)
  rw [map_sub, ← RamanujanBound.Cusp.comp_apply, ← RamanujanBound.Cusp.comp_apply, map_mul, map_inv, RamanujanBound.Cusp.comp_matrixAt_ne ne, inv_one, one_mul, sub_self, norm_zero]
  exact norm_nonneg _

structure Frames (n ℓ j : ℕ) extends Subs n ℓ j where
  g : toSubs.ι → GL (Fin n) ℝ
  u : toSubs.ι → GL (Fin n) Zhat
  isSub (x) : IsSub ℓ (toSubs.mat x) (g x) (u x)

abbrev Frames.frame (L : Frames n ℓ j) (x : L.ι) : GL (Fin n) 𝔸 := join (L.g x) (L.u x)

def Frames.op (L : Frames n ℓ j) (F : GL (Fin n) 𝔸 → ℂ) (h : GL (Fin n) 𝔸) : ℂ := ∑ x with L.len x = j, L.ν x * F (h * L.frame x)

def power (ℓ j : ℕ) (α : Fin n → ℂ) : ℂ := (√ℓ : ℂ) ^ ((n - 1) * j) * ∑ i, α i ^ j

theorem exists_frames (pr : ℓ.Prime) (p : v.asIdeal = .span {↑ℓ}) (z : j ≠ 0) {F : GL (Fin n) 𝔸 → ℂ} {α} (c : RamanujanBound.Statement.IsCuspForm (GaussianTensorProducts.Cusp.old F))
    (s : HasSatake v (GaussianTensorProducts.Cusp.old F) α) : ∃ L : Frames n ℓ j, ∀ g u, L.op F (join g u) = power ℓ j α * F (join g u) := by
  have C : Completes (v.adicCompletionIntegers ℚ) (ℓ : ℤ) := ⟨Nat.prime_iff_prime_int.1 pr, by simpa using (completes p).irreducible, fun x => by
    obtain ⟨y, u, e⟩ := (completes p).dense x
    obtain ⟨y, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective y
    exact ⟨y, u, by simpa [eq_intCast] using e⟩⟩
  obtain ⟨L, h, e, sum⟩ := C.exists_sublattices (K := v.adicCompletion ℚ) (k := n) z
  choose g u sub γ k using fun x => exists_isSub (h := h x) p det_smith ((e x).trans (congrArg _ (funext (eq_intCast _))))
  refine ⟨⟨.of pr L, (g ·.1), (u ·.1), (sub ·.1)⟩, fun a b => ?_⟩
  have m := (toGL_mem (h := join a b)).2 ⟨a, b, rfl⟩
  have old (y) : F y = GaussianTensorProducts.Cusp.old F (toGL y)⁻¹ := by simp [GaussianTensorProducts.Cusp.old]
  simp only [Frames.op, old, map_mul toGL, k]
  generalize toGL (join a b) = y, GaussianTensorProducts.Cusp.old F = φ at m c s
  have val (h) : latFun v φ (h • std _ _ _) (y⁻¹ * matrixAt v (comp v y)) = φ (y * (matrixAt v h)⁻¹)⁻¹ := by
    rw [RamanujanBound.Cusp.latFun_smul_std s.1, ← s.1 _ (inv_mem (mem_unitsOff.1 m v (by simp)))]
    exact congrArg φ (GA.ext (by simp) fun w => by obtain rfl | ne := eq_or_ne w v; simp; simp [ne])
  have := sum α _ ((RamanujanBound.Cusp.isEigen_latFun c s).map (.proj (y⁻¹ * matrixAt v (comp v y))))
  refine .trans (sum_bij (fun x _ => x.1) (fun x o => mem_filter.2 ⟨mem_univ _, (mem_filter.1 o).2⟩) (fun _ _ _ _ => Subtype.ext)
    (fun x o => ⟨⟨x, (mem_filter.1 o).2.le⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 o).2⟩, rfl⟩) fun x _ => ?_) (this.trans ?_)
  · refine congrArg _ (.trans ?_ (val _).symm)
    rw [← mul_assoc, mul_inv_rev, ← map_inv]; exact c.left ..
  exact congrArg₂ _ (by simp [power, RamanujanBound.Cusp.residues_eq, p, Algebra.norm_natCast, RingOfIntegers.rank]) (by simpa using val 1)

end GaussianTensorProducts.Cross
