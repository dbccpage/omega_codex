import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.ThickSimpleZeros
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Main

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Fibre
open scoped NNReal ENNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {R : 𝓜.S.Laws}
  {x : Place W σ} (𝓢 : Setting 𝓜 x) (𝒜 : Accuracy R) (k : Kernel R)

def HasTwin (V : Set Gt) (𝒟 : Set (𝓢.F.Sub Unit)) (η : ℝ) (y : 𝓢.B.Rat) : Prop := ∃ z : 𝓢.B.Pt, 𝒜.half.Holds (z.gap y <| 𝓢.old ·) ∧
  ∀ u ∈ V, z.gap y (𝓢.old (tr 𝓜 u k.B)) ≤ k.a / 60 ∧ ∀ u' ∈ V, ∃ A ∈ 𝒟, η < exc (z.j (y.x (𝓢.ρ.toAction u A))) (z.x (𝓢.ρ.toAction u' A))

variable {𝓢 𝒜 k} (M : Multiplicity 𝓢.V) {V₀ : Set 𝔾} {V : Set Gt} {χ : Profile 𝔾} {𝒟 : Set (𝓢.F.Sub Unit)} {η : ℝ} {b : Letters 𝓢.F}

theorem le_of_forall_depth {C : ℝ} {a b : ℝ≥0∞} (p : 0 < C) (h : ∀ θ > 0, .ofReal (C * θ) ≤ a → .ofReal (C * θ) ≤ b) : a ≤ b :=
  ENNReal.le_of_forall_pos_nnreal_lt fun r q l => by simpa [mul_div_cancel₀ _ p.ne', l.le] using h (r / C) (by positivity)

variable (k) in
@[irreducible] def contact (N : Finset 𝔾) (r : ℝ) (y : 𝓢.B.Rat) : 𝓢.B.Arc → ℝ≥0∞ := ∑ u ∈ N, (·.ord r (𝓢.old k.B) (y.x (𝓢.old (tr 𝓜 u k.B))))

variable {N : Finset 𝔾} {r θ δ : ℝ} {y : 𝓢.B.Rat} {u : 𝔾}

theorem le_contact (m : u ∈ N) (w : 𝓢.B.Arc) : w.ord r (𝓢.old k.B) (y.x (𝓢.old (tr 𝓜 u k.B))) ≤ contact k N r y w := by
  rw [contact, Finset.sum_apply]
  exact Finset.single_le_sum (f := fun u => w.ord r (𝓢.old k.B) (y.x (𝓢.old (tr 𝓜 u k.B)))) (fun _ _ => bot_le) m

theorem exists_of_contact {C : ℝ≥0} {w} (n : (C • contact k N r y) w ≠ 0) : ∃ u ∈ N, w.ord r (𝓢.old k.B) (y.x (𝓢.old (tr 𝓜 u k.B))) ≠ 0 := by
  rw [contact, Pi.smul_apply, Finset.sum_apply] at n
  exact Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul n)

theorem isOrder_contact (l : r ≤ k.a) : 𝓢.B.Order (∑ _ ∈ N, plain 𝓢 k.B) (contact k N r y) := by
  rw [contact]; exact .sum fun _ _ => k.isOrder 𝓢 l _

theorem far_le_of_near {z : 𝓢.B.Pt} {y' : z.fibre.Rat} {w : z.fibre.Arc} {X : 𝓜.Fn.Sub Unit}
    (h : excMod θ (w.j (y'.x (𝓢.v.act u (𝓢.old X)))) (w.x (𝓢.old X)) ≤ δ) (p : 0 < θ) (Y Y' : 𝓜.Fn.Sub Unit) :
    excMod θ (w.down.j (y.x (𝓢.old Y))) (w.down.x (𝓢.old X)) ≤ dist Y' Y + exc (z.j (y.x (𝓢.old Y'))) (y'.x (𝓢.old Y')) + dist (tr 𝓜 u X) Y' + δ := by
  rw [← 𝓢.ρ_eq, 𝓢.ρ_tr] at h
  change excMod θ (w.j (z.j (y.x (𝓢.old Y)))) (w.x (𝓢.old X)) ≤ _
  grw [excMod_triangle _ (w.j (y'.x (𝓢.old (tr 𝓜 u X)))), h, reducedExcess_le_excess, w.j.excess_hom_eq, excess_triangle₄ _ (y'.x (𝓢.old Y')), y'.x.excess_spec_le,
    excess_triangle₄ (z.j (y.x (𝓢.old Y))) (z.j (y.x (𝓢.old Y'))), z.j.excess_hom_eq, y.x.excess_spec_le, 𝓢.old.excess_hom_eq, 𝓢.old.excess_hom_eq, excess_le_dist₂ Y, excess_le_dist₂ Y',
    dist_comm Y, dist_comm _ (tr 𝓜 u X)]

variable (fine : ∀ w y, (path 𝓢 w y).gap k.B < k.a / 2 → 𝒜.half.Holds (path 𝓢 w y).gap)
include fine

theorem Simple.le_contact {C E : ℝ≥0} {e t w} (simple : Simple 𝓢 𝒜 k C b V₀ e t y) (small : ∀ u ∈ N, ∀ X ∈ 𝒜.𝒳, dist (tr 𝓜 u X) X ≤ 𝒜.δ / 4)
    (n : (E • contact k N (k.a / 10) y) w ≠ 0) : ((C + 1) • contact k N (k.a / 5) y) w ≠ 0 ∧ e w ≤ ((C + 1) • contact k N (k.a / 5) y) w := by
  obtain ⟨u, m, ne⟩ := exists_of_contact n
  rw [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
  refine ⟨mul_ne_zero (by simp) (ne_bot_of_le_ne_bot (Arc.ord_ne_zero.2 ((Arc.ord_ne_zero.1 ne).trans (by linarith [k.pos]))) (Count.le_contact m w)), ?_⟩
  obtain ⟨y', eq⟩ : ∃ y' : 𝓢.B.Rat, ∀ X : 𝓜.Fn.Sub Unit, y.x (𝓢.old (tr 𝓜 u X)) = y'.x (𝓢.old X) :=
    ⟨y.move 𝓢.ρ u, fun X => by rw [Rat.move_x, 𝓢.ρ_tr]⟩
  have near : 𝒜.half.Holds fun X => dist (y'.x (𝓢.old X)) (y.x (𝓢.old X)) := fun X i => by
    dsimp only; grw [← eq, y.x.dist_le, 𝓢.old.dist_eq, small u m X i, 𝒜.half_δ]; linarith [𝒜.pos]
  rw [eq] at ne
  grw [← Count.le_contact m, eq, ← le_self_add (a := C)]
  have gap : (path 𝓢 w y').gap k.B < k.a / 10 := Arc.ord_ne_zero.1 ne
  refine simple.upper y' w (fun X i => (excess_le_dist₂ ..).trans ((near X i).trans (half_le_self 𝒜.pos.le)))
    (near.add (fine w y' (by linarith [k.pos])) fun X => (excess_triangle₄ _ (red ((path 𝓢 w y').y X)) _).trans (add_le_add ?_ le_rfl)) ne
  exact (excess_reduction_arc 𝓢 w (y.x (𝓢.old X)) (y'.x (𝓢.old X))).trans_le (by grw [excess_le_dist₂, dist_comm])

theorem exists_tile (sub : ∀ u ∈ tsupport χ, u ∈ V) (le : ∀ u, χ u ≤ 1)
    (small : ∀ u ∈ V, u ∈ V₀ ∩ interior 𝓜.S.nhd ∧ ∀ X ∈ 𝒜.𝒳, dist (tr 𝓜 u X) X ≤ 𝒜.δ / 4) (compact : IsCompact 𝒟) (pos : 0 < η) (C : ℝ≥0)
    (fin : b.Finite 𝓢.V) : ∃ d : Letters 𝓢.F, d.Finite 𝓢.V ∧ ∀ {a e t y}, 𝓢.B.Order a e → t ∈ Set.Icc 0 1 → Simple 𝓢 𝒜 k C b V₀ e t y →
      HasTwin 𝓢 𝒜 k V 𝒟 η y → ∃ g G, 𝓢.B.Order d g ∧ 𝓢.B.Order d G ∧ (∀ w, g w ≠ 0 → G w ≠ 0 ∧ e w ≤ G w) ∧
        (∀ w, G w ≠ 0 → ∃ u ∈ tsupport χ, w.ord (k.a / 5) (𝓢.old k.B) (y.x (𝓢.old (tr 𝓜 u k.B))) ≠ 0) ∧
        ∀ c : Letters 𝓢.F, c.Finite 𝓢.V → a + d + d ≤ c → 9 / 5 * (t ^ 2 * χ.area) ≤ M.mult c (e ⊓ g) := by
  have pa := k.pos; have pδ := 𝒜.pos
  obtain ⟨δ, p, l₁, l₂, l₃⟩ := ((eventually_le_nhds (half_pos pos)).and ((eventually_le_nhds (b := 𝒜.δ / 4) (by positivity)).and
    (eventually_le_nhds (b := k.a / 60) (by positivity)))).exists_gt
  have nhd : 𝓢.S.nhd ∈ 𝓝ˢ (tsupport χ) := 𝓢.ext.nhd_eq ▸ subset_interior_iff_mem_nhdsSet.1 fun u m => (small u (sub u m)).1.2
  obtain ⟨Λ, valid, vanishes, D, pD, close⟩ := Cell.exists_local 𝓢.v 𝓢.field_eq nhd
    (((𝒜.compact.insert k.B).image (Isometry.of_dist_eq (f := fun X => 𝓢.old X) 𝓢.old.dist_eq).continuous).union compact) p
  obtain ⟨X, finite, -, area⟩ := Cell.exists_area_le 𝓢.v 𝓢.field_eq (ε := 1 / 10) (by simp)
  obtain ⟨N, mem, cover⟩ := IsCompact.elim_nhds_subcover χ.hasCompactSupport (fun u => {v | dist (tr 𝓜 v k.B) (tr 𝓜 u k.B) ≤ k.a / 60}) fun u _ =>
    ((tr 𝓜).continuous k.B).tendsto u (Metric.closedBall_mem_nhds _ (by positivity))
  have net : (∑ _ ∈ N, plain 𝓢 k.B).Finite 𝓢.V := .sum fun _ _ => by simpa [Action.one_apply] using k.finite_plain 𝓢 1
  let E := (D / (k.a / 20)).toNNReal
  refine ⟨_, ((fin.add valid.finite_letters).add (.single finite 𝓢.S.bound.toNNReal)).add ((net.smul E).add (net.smul (C + 1))), ?_⟩
  rintro a e t y o ht simple ⟨z, near, twin⟩
  have og := (isOrder_contact (k := k) (N := N) (r := k.a / 10) (y := y) (by linarith)).smul E
  refine ⟨_, (C + 1) • contact k N (k.a / 5) y, og.mono (le_add_left le_self_add), ((isOrder_contact (by linarith)).smul _).mono (le_add_left le_add_self),
    fun w => simple.le_contact fine fun u m => (small u (sub u (mem u m))).2, fun w n => (exists_of_contact n).imp fun u => .imp_left (mem u), fun c fc big => ?_⟩
  obtain ⟨Δ, valid', letters, vanishes', low⟩ := simple.lower
  have below (y' : z.fibre.Rat) (gap : ∀ X, exc (z.j (y.x X)) (y'.x X) ≤ z.gap y X) (w) :
      Δ.order y' w ⊓ Λ.order y' w ≤ e w.down ⊓ .ofReal (D / (k.a / 20)) * contact k N (k.a / 10) y w.down := le_of_forall_depth pD fun θ q l => by
    obtain ⟨u, m, close⟩ := close y' w θ q (l.trans inf_le_right)
    refine le_inf (l.trans (inf_le_left.trans (low z y' w (fun X i => (gap _).trans ((near X i).trans (half_le_self pδ.le))) fun X i => ?_))) ?_
    · have key := far_le_of_near (y := y) (close _ (.inl ⟨X, .inr i, rfl⟩)) q X X
      grw [← red_le_excMod, dist_self, gap, (small u (sub u m)).2 X i, show z.gap y (𝓢.old X) ≤ 𝒜.δ / 2 from near X i] at key
      exact key.trans (by linarith)
    obtain ⟨v, i, d⟩ := Set.mem_iUnion₂.1 (cover m)
    have key := far_le_of_near (y := y) (close _ (.inl ⟨k.B, .inl rfl, rfl⟩)) q (tr 𝓜 v k.B) (tr 𝓜 u k.B)
    grw [dist_self, gap, (twin u (sub u m)).1, d.out, l₃] at key
    grw [← le_contact i, ← Arc.le_ord q, key, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring))
  let y₁ : z.fibre.Rat := ⟨z.j.toPoint.comp y.x, fun c => (congrArg (fun X => z.j X) (y.const c)).trans (z.const c).symm⟩
  have apart : Λ.order y₁ ⊓ Λ.order z.rat ≤ 0 := fun w => le_of_forall_depth pD fun θ q l => by
    obtain ⟨u, m, a⟩ := close y₁ w θ q (l.trans inf_le_left)
    obtain ⟨v, n, b⟩ := close z.rat w θ q (l.trans inf_le_right)
    obtain ⟨A, i, far⟩ := (twin u (sub u m)).2 v (sub v n)
    replace b := (excMod_swap _ _ q).trans_le (le_of_eq_of_le (by simp [← 𝓢.ρ_eq]) (b A (.inr i)) : excMod θ (w.j (z.x (𝓢.v.act v A))) (w.x A) + _ - _ ≤ _)
    rw [𝓢.ρ_eq, 𝓢.ρ_eq, ← w.centre.j.excess_hom_eq] at far
    exact (far.not_ge ((red_le_excMod _ _ q).trans ((excMod_triangle _ (w.x A) _).trans ((add_le_add (a A (.inr i)) b).trans (by linarith))))).elim
  have room : (Cell.inf Δ Λ).letters + .single X 𝓢.S.bound.toNNReal ≤ c :=
    le_trans (le_add_left (le_add_right (add_le_add (add_le_add letters le_rfl) le_rfl))) big
  have both : (Cell.inf Δ Λ).Valid 𝓢.V.toPolarised := ⟨valid', valid⟩
  have thin : t • χ ≤ χ := fun u => mul_le_of_le_one_left (χ.nonneg u) (max_le ht.2 zero_le_one)
  replace area (y' : z.fibre.Rat) := area M both (.inf (vanishes' χ (fun u m => (small u (sub u m)).1.1) le) (vanishes.mono thin))
    ((Divisor.tsupport_smul_subset t χ).trans (subset_of_mem_nhdsSet nhd))
    ((mul_le_of_le_one_right 𝓢.S.bound_pos.le (Divisor.peak_le.2 fun u => (thin u).trans (le u))).trans (Real.le_coe_toNNReal _)) fc room y'
  have cell (y' : z.fibre.Rat) := (both.isOrder y').mono (add_le_add letters le_rfl)
  replace og := (o.inf_add og).mono ((le_add_right (add_le_add le_rfl (le_add_left le_self_add))).trans big)
  have total := M.add_le_of_disjoint fc (cell y₁) (cell z.rat) (og.down z)
    ((add_le_add (le_add_left (le_add_right le_self_add)) (le_add_right le_self_add)).trans big) (bot_unique ((inf_le_inf inf_le_right inf_le_right).trans apart))
    (below y₁ fun _ => (excess_self₃ _).trans_le (exc_nonneg ..)) (below z.rat fun _ => le_rfl)
  rw [M.extend z fc og] at total
  rw [Divisor.area_smul, max_eq_left ht.1] at area
  exact le_trans (by linarith) ((add_le_add (area y₁) (area z.rat)).trans total)

end SteinbergRankThree.Gauss.Count
