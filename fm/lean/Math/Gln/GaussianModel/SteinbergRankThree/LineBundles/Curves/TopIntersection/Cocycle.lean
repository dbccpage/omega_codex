import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.TopIntersection.LeadingForm

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.RegularModule
open NefGradedModule Function
universe u
variable {M : Weights} {R : Type u} [Ring R] [Length R] {T : NefGradedModule M R} {a b c : M.nef} {δ ε : M.Vert} {n : ℕ} {L L' L'' : polys M.Λ n}

theorem gap_add (h : 1 ∈ M.sec (b - a)) (k : 1 ∈ M.sec (c - b)) (i : Injective (T.act b c 1)) : gap T a c = gap T a b + gap T b c := by
  have e : LinearMap.range (T.act a c 1) = (LinearMap.range (T.act a b 1)).map (T.act b c 1) := by ext; simp [T.act_act k h]
  rw [gap, e, gap, gap]
  generalize LinearMap.range (T.act a b 1) = A
  rw [lenMod, ← len_ker_add_map (Submodule.factor (LinearMap.map_le_range (p := A))), ← Submodule.map_comp, Submodule.factor_comp_mk,
    lenMod, ← len_map (f := A.mapQ _ _ (A.le_comap_map (T.act b c 1))), ← Submodule.map_comp, Submodule.mapQ_mkQ]
  · simp [Submodule.factor, Submodule.ker_mapQ, LinearMap.range_comp, lenMod]
  · simp [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.comap_map_eq_of_injective i]

variable (T δ L) in
def Counts : Prop := ∀ a b : M.nef, b - a = M.wt δ → L.1 (mono a.1) = (gap T a b).toReal

theorem Counts.eq (h : Counts T δ L) (p : 0 ≤ δ) (e : b - a = M.wt δ) (c) : ((T.quot a b).length c).toReal = L.1 (mono (a.1 + c.1)) := by
  rw [length_quot (e ▸ M.one_mem_wt p), ← h _ _ (by simpa)]; rfl

theorem exists_counts (t : T.Flat) (p : 0 ≤ δ) (d : ∀ {a b : M.nef}, b - a = M.wt δ → (T.quot a b).Grows M.nef n) : ∃ L : polys M.Λ n, Counts T δ L := by
  have k {a b : M.nef} (e : b - a = M.wt δ) : ∃ L ∈ polys M.Λ n, ∀ c : M.nef, L (mono (a + c).1) = (gap T (a + c) (b + c)).toReal := by
    obtain ⟨X⟩ := (t.good p e).regular.model (t.good p e).finite
    obtain ⟨f, o⟩ : ∃ f : AddMonoidAlgebra ℝ M.Λ →ₐ[ℝ] X.A, ∀ x, f (mono x) = X.χ x := ⟨_, AddMonoidAlgebra.lift_of X.χ.toMonoidHom⟩
    refine ⟨_, polys_mul (L := X.l ∘ₗ f.toLinearMap) (fun μ q => ?_) (mono (-a.1)), fun c => ?_⟩
    · have z := (d e).prod_eq_zero X n.lt_succ_self (μ := μ) fun i => let ⟨x, y, e⟩ := exists_sub_eq (μ i)
        e ▸ sub_mem (AddSubgroup.subset_closure ⟨y.2, y.2⟩) (AddSubgroup.subset_closure ⟨x.2, x.2⟩)
      simp [o, z]
    · simp [o, ← AddChar.map_add_eq_mul, X.eq, hilbert, length_quot (e ▸ M.one_mem_wt p)]
  obtain ⟨a, b, e⟩ := exists_sub_eq (M.wt δ)
  obtain ⟨L, m, h⟩ := k e
  refine ⟨⟨L, m⟩, fun a' b' e' => ?_⟩
  obtain ⟨L', m', h'⟩ := k e'
  obtain rfl : L = L' := polys_ext M.exists_nef m m' (a + a').1 fun c => by
    rw [← AddSubmonoid.coe_add, add_assoc, h, add_left_comm a, h']; congr 2; ext; push_cast; grind
  simpa using h' 0

theorem Counts.cocycle (t : T.Flat) (p : 0 ≤ δ) (q : 0 ≤ ε) (h : Counts T δ L) (h' : Counts T ε L') (k : Counts T (δ + ε) L'') (x) :
    L''.1 x = L.1 x + L'.1 (mono (M.wt δ) * x) := by
  obtain ⟨a, b, e⟩ := exists_sub_eq (M.wt δ)
  obtain ⟨a', b', e'⟩ := exists_sub_eq (M.wt ε)
  have f {a b : M.nef} {δ} (p : 0 ≤ δ) (e : b - a = M.wt δ) : gap T a b ≠ ⊤ := by simpa [length_quot (e ▸ M.one_mem_wt p)] using t.finite p e
  have z (a b c : M.nef) (e : b - a = M.wt δ) (e' : c - b = M.wt ε) : L''.1 (mono a.1) = L.1 (mono a.1) + L'.1 (mono (M.wt δ) * mono a.1) := by
    rw [← AddChar.map_add_eq_mul, ← e, sub_add_cancel, h a b e, h' b c e', k a c (by simp [← e, ← e']),
      gap_add (e ▸ M.one_mem_wt p) (e' ▸ M.one_mem_wt q) (t.injective q e'), ENNReal.toReal_add (f p e) (f q e')]
  exact congr($(polys_ext M.exists_nef L''.2 (add_mem L.2 (polys_mul L'.2 (mono (M.wt δ)))) (a + a').1 fun c =>
    z (a + a' + c) (b + a' + c) (b + b' + c) (by simpa) (by simpa)) x)

end SteinbergRankThree.Bundles.Curves.RegularModule
