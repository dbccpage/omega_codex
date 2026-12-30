import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Forests.LevelFunctionsFactors
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Forests.FinitePoles
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Forests.CauchyBounds
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorAlongGraph

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Function Filter Flat
open scoped NNReal

variable [Datum] {σ : Scale} {P Δ H : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H]
  {𝕜 : Coef} {Y : Set P} {ω μ v : P → ℝ≥0} {θ f : P → Cl} {g : H}

theorem OnChart.of_local (d : Domain 𝕜 Y) (n : NefOn 𝕜 Y v) (l : 1 ≤ v) (c : IsFn 𝕜 θ) (b : ∀ z ∈ Y, ‖θ z‖₊ * v z ≤ ω z) (k : NefOn 𝕜 Y μ)
    (h : f ∈ Sec 𝕜 {z ∈ Y | v z = 1} μ) : OnChart 𝕜 Y ω θ μ f := fun ε p => (d.localise n l k h p).mono fun j m => by
  have k {ρ f} (m : f ∈ Sec 𝕜 Y (ρ * v ^ j)) : θ ^ j * f ∈ Sec 𝕜 Y (ρ * ω ^ j) := ⟨(c.pow j).mul m.1, fun z w => by
    simp only [Pi.mul_apply, Pi.pow_apply, nnnorm_mul]; grw [m.2 z w, ← b z w]; simp [mul_pow, mul_left_comm]⟩
  obtain ⟨x, a, y, b, rfl⟩ := Submodule.mem_sup.1 m
  exact mul_add _ x y ▸ Submodule.add_mem_sup (k a) (k (ρ := fun _ => ε) b)

namespace Map.Slide
variable {b : Map P Δ H Hs Γ G} (m : b.Slide)

def taylor (t : ℕ) (φ : P → Hs) (f : P → Cl) (z : P) : Cl := taylorPoly t (φ z) (fun y => f (m.toFun z y)) (b.leaf z)

theorem isLinear_taylor {φ : P → Hs} (h : IsFn 𝕜 φ) (t) : IsLinear 𝕜 (m.taylor t φ) := by
  have s {f : P → Cl} (k : IsFn 𝕜 f) (z) : ∀ᶠ 𝕜 in atTop, IsFn 𝕜 fun y => f (m.toFun z y) :=
    let ⟨_, k⟩ := m.exists_isFn k z; (eventually_ge_atTop _).mono fun _ => k.mono
  refine ⟨fun {f} k => .sum fun d _ => (isFn_coeff_taylor (F := fun z y => f (m.toFun z y)) (k.comp (m.isFn.mono bot_le)) h d.1).mul
    (.prod fun v _ => (((isFn_coord v).comp (b.isFn.mono bot_le)).sub ((isFn_coord v).comp h)).pow _), fun u v => funext fun z => ?_,
    fun {c _} _ u => funext fun z => ?_⟩
  · obtain ⟨_, l, u, v⟩ := ((Coef.eventually_has (φ z)).and ((s u z).and (s v z))).exists
    exact congrFun ((isLinear_taylorPoly l t).add u v) _
  · obtain ⟨_, l, m, u⟩ := ((Coef.eventually_has (φ z)).and ((Coef.eventually_mem c).and (s u z))).exists
    exact congrFun ((isLinear_taylorPoly l t).smul m u) _

end Map.Slide

namespace Branch
variable (e : Branch P Δ H) (i : σ)

theorem hasDivision_near {δ R} (m : e.ψ (Lam.shift (e.a.base g) (e.b.base g) δ) ≠ 0) (c : IsFn 𝕜 θ)
    (b : ∀ z ∈ region P R, ‖θ z‖₊ * spread (unitMat δ • e.a.leaf z) (e.b.leaf z) ≤ ω z) :
    HasDivision 𝕜 (region P R) ω θ e.slide.Level (e.weight i g) := by
  have a := Hs.isFn_smul e.a.isFn (unitMat δ)
  have o {μ f} := OnChart.of_local (μ := μ) (f := f) (domain_region 𝕜 R) ((toric_spread.nef.comp (a.prodMk e.b.isFn)).mono bot_le R)
    (fun _ => one_le_spread ..) c b
  obtain ⟨t, w⟩ : ∃ t : ℕ, ∀ z, spread (unitMat δ • e.a.leaf z) (e.b.leaf z) = 1 → e.weight i g z = logGap (unitMat δ • e.a.leaf z) (e.b.leaf z) ^ t :=
    ⟨_, fun z l => Nearest.logWeight (fun _ => far_of_near e.edge.sparse m (l.trans_lt (one_lt_pow₀ one_lt_ell (by simp)))) le_rfl i⟩
  have L := e.slide.isLinear_taylor (a.mono (bot_le (a := 𝕜))) t
  have s {x y z} (h : spread x y = 1) (k : spread x z = 1) : spread y z = 1 := by simp_all only [spread_eq_one, implies_true]
  refine ⟨_, L, fun B f h => o .zero ⟨L.isFn h.1, fun z ⟨r, l⟩ => ?_⟩, fun μ v x y f h => ?_⟩
  · obtain ⟨_, k⟩ := e.slide.exists_isFn h.1 z
    rw [Map.Slide.taylor, taylorPoly_eq_zero_of_logGap (B := B) k fun y n => (h.2 _ (e.mem_region r (s l n))).trans ?_]
    · simp
    rw [Pi.smul_apply, w] <;> simp [e.fixed, e.slide.leaf, n]
  have k {z} (r : z ∈ region P R) {x} (l : spread x (e.b.leaf z) = 1) (y) (n : spread x y = 1) : ‖f (e.slide.toFun z y)‖₊ ≤ μ z :=
    (h.2 _ (e.mem_region r (s l n))).trans_eq (v z y (s l n))
  refine ⟨o x ⟨L.isFn h.1, fun z ⟨r, l⟩ => ?_⟩, o y ⟨h.1.sub (L.isFn h.1), fun z ⟨r, l⟩ => ?_⟩⟩ <;> obtain ⟨_, c⟩ := e.slide.exists_isFn h.1 z
  · exact taylorPoly_le_of_logGap c (fun y n => k r l y (spread_of_logGap n)) _ _ l
  · simpa [w z l, e.slide.self, Map.Slide.taylor] using sub_taylorPoly_le_logGap c (k r l) t l

theorem hasDivision_off (b : θ ∈ Sec 𝕜 Y (ω * graphsOf e.a e.b (support e.ψ) logGap g)) (W) : HasDivision 𝕜 Y ω θ W (e.weight i g) := by
  have o (μ) : OnChart 𝕜 Y ω θ μ 0 := fun _ _ => by simp
  obtain ⟨t, l⟩ := (e.edge.finite.image (expo · i)).bddAbove
  refine ⟨0, ⟨fun _ => isFn_zero, by simp, by simp⟩, fun _ _ _ => o _, fun μ _ _ _ f h => ⟨o _, fun _ _ => (eventually_ge_atTop t).mono fun k n => ?_⟩⟩
  rw [Pi.zero_apply, sub_zero]
  refine Submodule.mem_sup_left (Sec_mono subset_rfl (fun z _ => ?_) (mul_mem_Sec (pow_mem_Sec b k) h))
  suffices graphsOf e.a e.b (support e.ψ) logGap g z ^ k ≤ e.weight i g z by
    simp only [Pi.mul_apply, Pi.pow_apply]; grw [← this]; exact le_of_eq (by ring)
  obtain ⟨δ, d⟩ := exists_nearest e.a e.b e.edge.sparse g z
  rw [d.graphsOf le_rfl logGap_of_far, weight, d.logWeight le_rfl]
  split_ifs with m
  · exact pow_le_pow_right_of_le_one' (logGap_le_one ..) ((l ⟨_, ⟨_, rfl⟩, rfl⟩).trans n)
  · simp [notMem_support.1 m]

end Branch
end SteinbergRankThree.Bundles
