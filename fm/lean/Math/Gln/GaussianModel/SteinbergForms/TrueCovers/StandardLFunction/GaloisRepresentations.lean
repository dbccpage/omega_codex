import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.RealGammaFactor
import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.Main
import Gln.GaussianModel.SteinbergForms.TrueCovers.Infinity.GaloisRepresentations

namespace SteinbergForms.Actual
open Filter Analysis Analysis.Standard GaussianFoundations.Ideles

theorem Linear.IsTempered.hasGamma [Linear.Rank] [Fact (Module.finrank ℚ Linear.F = 1)] {φ : Linear.AdelicMatricesˣ → ℂ} {α e} (h : IsTempered φ α)
    (k : SteinbergForms.Statement.HasExponents corner.emb φ e) : Infinity.HasGamma α (Finset.univ.val.map (-e ·)) := by
  obtain ⟨B, z, level⟩ := h.exists_levels
  obtain ⟨S, -, f, level⟩ := level B z dvd_rfl
  obtain ⟨x, ne⟩ := Function.ne_iff.1 h.cusp.ne_zero
  obtain ⟨δ, p, steps⟩ := f.steps ne k
  obtain ⟨j, l, small⟩ := (level δ p).exists
  obtain ⟨η, χ, u, high⟩ := exists_deep Linear.F l.ne_zero
  replace u (v s) := u.ne_zero (l.coprime v s)
  obtain ⟨L, steps, val⟩ := steps l small u high
  have triv {z : Idele Linear.F} (e : ∀ v, ev v z.1 = 1) : (GaussianFoundations.HeckeCharacters₂.pull χ z : ℂ) = 1 := by
    refine (high z 0 (by simp [e]) ?_ ?_).trans (by simp) <;> intro v <;> simp only [map_sub, e, map_one, map_zero, sub_self, norm_zero, norm_nonneg]
  refine ⟨S, χ, L, fun z => ?_, steps, fun s l => ?_⟩
  · exact (triv (z := archIdele _) (ev_archIdele · _)).trans (by simp)
  · rw [val s l]; exact (hasProd_euler (f.twist u).norm l :)

open GaussianFoundations LanglandsGroupTheory FiniteCoverTheory.Statement in
theorem galois_of_cover {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {n a : ℕ} {f : SteinbergForms.Statement.CuspForm n} (world : Equipped L) (pos : 0 < n)
    (r : Represents Θ f.satake) (alg : f.IsAlgebraic a) : IsWeil f.satake a ∧ IsCompatible f.satake n a := by
  obtain ⟨h, le, exps⟩ := alg
  have gamma : Infinity.HasGamma f.α (Finset.univ.val.map fun i => -(h i - a / 2)) := by
    obtain _ | n := n; omega
    exact @Linear.IsTempered.hasGamma ⟨n, ℚ⟩ ⟨Module.finrank_self ℚ⟩ f.φ f.α _
      ⟨f.cusp, f.eigen, (isUnitary_of_represents r).choose_spec.mono fun v u i => u.2 _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i))⟩ exps
  exact gamma.galois (Multiset.forall_mem_map_iff.2 fun i _ => ⟨h i, le i, neg_sub ..⟩) world r

end SteinbergForms.Actual
