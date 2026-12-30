import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.Arcs

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Separation.Tubes
open scoped NNReal ENNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {R : 𝓜.S.Laws} {k : Kernel R}
  {x : Place W σ} (𝓢 : Setting 𝓜 x)

def plain (A : 𝓜.Fn.Sub Unit) : Letters 𝓢.F := .single (sys ⊤ (𝓢.old A)) 1

theorem tendsto_frobenius (x : Place W σ) : Tendsto (x.frobenius ^ · : ℕ → _) atTop (large W) :=
  tendsto_comap_iff.2 (x.tendsto_degree.congr fun n => (x.exp_frobenius n).symm)

theorem exists_plain {A : 𝓜.Fn.Sub Unit} (s : A ∈ contactElements R) (p : 0 < exc ⊤ A) :
    ∃ C > 0, ∀ {x} (𝓢 : Setting 𝓜 x) (φ), Within 𝓢 (plain 𝓢 (𝓜.act φ A)) (C * Z.exp φ.1.1) := by
  obtain ⟨C, c, h⟩ := exists_forward (𝓜.v.variety.cls (sys ⊤ A))
  exact ⟨C, c, fun 𝓢 φ => by simpa [plain] using within_act 𝓢 (finite_top s p) h φ⟩

theorem Kernel.le_excess_top (k : Kernel R) : k.a ≤ exc ⊤ k.B := (𝓜.S.exc_K (k.fits.fits k.mem) _).ge.trans (excess_mono₃ le_top le_rfl)

theorem Kernel.finite_plain (k : Kernel R) (g) : (plain 𝓢 (tr 𝓜 g k.B)).Finite 𝓢.V :=
  let ⟨_, _, h⟩ := exists_plain k.isSlim (k.pos.trans_le k.le_excess_top); (h 𝓢 (translation W g)).1

theorem Kernel.isOrder (k : Kernel R) {r} (l : r ≤ k.a) (Y) : 𝓢.B.Order (plain 𝓢 k.B) (·.ord r (𝓢.old k.B) Y) :=
  .mono (.test (l.trans (by simpa [exc] using k.le_excess_top))) (Finsupp.single_mono (by simp [exc]))

namespace Kernel.Diagonal
variable (d : k.Diagonal (k.a / 100))

theorem le_excess_top : d.ρ ≤ exc ⊤ d.A := (𝓜.S.exc_K (d.fits.fits d.mem) _).ge.trans (excess_mono₃ le_top le_rfl)

theorem isOrder (j : SitedFieldEmbedding 𝓜.Fn 𝓜.Fn) (φ g Y) : 𝓢.B.Order (plain 𝓢 (j (𝓜.act φ d.A)) + plain 𝓢 (j (tr 𝓜 g k.B)))
    (·.ord (d.ρ * (k.a / 6)) (𝓢.old (j (𝓜.act φ d.A ⊔ tr 𝓜 g k.B))) Y) := by
  have a : d.ρ ≤ exc ⊤ (𝓢.old (j (𝓜.act φ d.A))) := by simpa [exc] using d.le_excess_top
  have b : k.a ≤ exc ⊤ (𝓢.old (j (tr 𝓜 g k.B))) := by simpa [exc] using k.le_excess_top
  have mul := sys_mul_of_disjoint d.sites (On _).top (𝓢.old.on (j.on ((𝓜.act φ).on (X := d.A) (d.T.on_K ..)))) (On _).top
    (𝓢.old.on (j.on ((tr 𝓜 g).on (X := k.B) (k.T.on_K ..))))
  have rank := congrArg Sys.rank mul
  simp only [Sys.rank_mul, Sys.rank_sys, inf_idem] at rank mul
  rw [j.map_sup, 𝓢.old.map_sup, ← zero_add (plain ..)]
  refine .split (Sys.over_sys.2 ⟨Class.top _, trivial, d.pos.trans_le a⟩) (Sys.over_sys.2 ⟨Class.top _, trivial, k.pos.trans_le b⟩)
    (.mono (.test (rank ▸ mul_le_mul a (by linarith [k.pos]) (by linarith [k.pos]) (exc_nonneg ..))) ?_)
  rw [zero_add, mul]; gcongr; simp [exc]

theorem exists_zeros (g) : ∃ U ∈ 𝓝 1, ∀ k' : Kernel R, k'.O ⊆ U → ∃ C C' : ℝ≥0, ∀ᶠ x in sound W σ, ∀ᶠ n : ℕ in atTop, ∀ (𝓢 : Setting 𝓜 x) (j : ℤ),
    let Φ := 𝓜.act (x.frobenius ^ j).1
    let A := 𝓢.old (Φ k'.B)
    ∃ e, 𝓢.B.Order (C • (plain 𝓢 (Φ (𝓜.act (x.frobenius ^ n).1 d.A)) + plain 𝓢 (Φ (tr 𝓜 g k.B)))) e ∧
      ∀ {γ y}, Periodic x.𝒟.emb x.s n γ y → dist (tr 𝓜 (G.toGt γ) k.B) (tr 𝓜 g k.B) ≤ k.a / 100 → ∀ w : 𝓢.B.Arc,
        w.ord (k'.a / 10) A ((𝓢.cm y).x A) ≠ 0 → e w ∈ Set.Icc (w.ord (k'.a / 10) A ((𝓢.cm y).x A)) (C' * w.ord (k'.a / 5) A ((𝓢.cm y).x A)) := by
  have a := k.pos
  obtain ⟨P, p, Q, q, h⟩ := eventually_prod_iff.1 (d.eventually_ordOf g)
  obtain ⟨𝒜, acc⟩ := exists_accuracy (p.and (eventually_gap (ε := k.a / 20) (tr_mem_slim k.isSlim g) (by positivity)))
  refine 𝒜.exists_fine.imp fun U => .imp_right fun fine k' sub => ?_
  have a' := k'.pos
  obtain ⟨C, -, lower⟩ := k'.exists_ordOf_le (ε := k.a / 20) 1 (tr_mem_slim k.isSlim g) (by positivity)
  obtain ⟨C', -, upper⟩ := k.exists_ordOf_le (ε := k'.a / 10) g k'.isSlim (by positivity)
  refine ⟨C.toNNReal * d.ρ⁻¹.toNNReal, C.toNNReal * C'.toNNReal, ?_⟩
  filter_upwards [eventually_path (eventually_move (acc.and ((fine k' sub).and (lower.and upper))))] with x all
  filter_upwards [(tendsto_frobenius x).eventually q] with n q 𝓢 j Φ A
  refine ⟨_, .smul _ (d.isOrder 𝓢 Φ _ g (𝓢.B.c (𝓢.old (Φ d.D)))), fun {γ y} per close w ne => ?_⟩
  obtain ⟨acc, fine, lower, upper⟩ := all 𝓢 w (𝓢.cm y) (x.frobenius ^ j).1
  have gap : ((path 𝓢 w (𝓢.cm y)).move (x.frobenius ^ j).1).gap k'.B < k'.a / 10 := Fibre.Arc.ord_ne_zero.1 ne
  obtain ⟨p, small⟩ := acc (fine (by linarith))
  have slip := per.cm_frobenius 𝓢 (mem_regular_of_mem_slim (mapsTo_slim_centre 𝓜 (x.frobenius ^ j) _ _ d.isSlim))
  rw [tr_centre, ← 𝓜.act.mul_apply, ← Subgroup.coe_mul, (((Commute.refl _).zpow_left j).pow_right n).eq, Subgroup.coe_mul, 𝓜.act.mul_apply] at slip
  obtain ⟨l, u⟩ := h p q (G.toGt γ) ((dist_eq_zero.2 (congrArg (fun X => w.j X) slip.symm)).trans_le (by have := d.pos; positivity)) close
  rw [Pi.smul_apply, ord_const 𝓢 w (𝓢.cm y) (const_act 𝓜 _ d.const), ENNReal.smul_def, ENNReal.coe_mul, ENNReal.coe_mul, smul_eq_mul, mul_assoc, mul_assoc]
  rw [Action.one_apply] at lower
  exact ⟨(lower (k'.a / 10) (by linarith) _ (by linarith)).trans (mul_le_mul' le_rfl l),
    mul_le_mul' le_rfl (u.trans (upper _ (by linarith) (k'.a / 5) (by linarith)))⟩

end Kernel.Diagonal

end SteinbergRankThree.Gauss.Count
