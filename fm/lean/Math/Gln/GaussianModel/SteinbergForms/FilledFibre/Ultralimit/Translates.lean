import Gln.GaussianModel.SteinbergForms.FilledFibre.DiscFractions.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.WeightLimits

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Roots Shtuka)
open Divisor (deg)
open scoped NNReal MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {D : Divisor (m + 1)} {W W' : Finset (Wall (m + 1))} {z : Pt (m + 1)} {g : G}
  {β : SL(m + 1, ℚ_[ℓ])} {φ : L.Fun} {ψ : L'.Fun}

@[simp] theorem translate_inv (z : Pt (m + 1)) (β : SL(m + 1, ℚ_[ℓ])) : (z.translate β.1).translate β.1.adjugate = z := by
  simp [← Shtuka.translate_mul, Matrix.mul_adjugate]

@[simp] theorem inv_translate (z : Pt (m + 1)) (β : SL(m + 1, ℚ_[ℓ])) : (z.translate β.1.adjugate).translate β.1 = z := by
  simp [← Shtuka.translate_mul, Matrix.adjugate_mul]

@[simp] theorem base_translate (z : Pt (m + 1)) (β : SL(m + 1, ℚ_[ℓ])) : (z.translate β.1).base = z.base := by simp [Shtuka.base_translate]

@[simp] theorem deg_map (β : SL(m + 1, ℚ_[ℓ])) (D : Divisor (m + 1)) : deg (D.mapDomain (β • ·)) = deg D := Finsupp.linearCombination_mapDomain ..

theorem exists_apart_le (b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]) {r : ℝ} (p : 0 < r) :
    ∃ s > 0, ∀ y z : Pt (m + 1), Cells.apart y z ≤ s → Cells.apart (y.translate b) (z.translate b) ≤ r := by
  obtain ⟨⟨c, p, h⟩, C, k⟩ := And.intro (Roots.exists_le_height SteinbergRankThree.Half.Cl p) (Finite.exists_le fun j : _ × _ => ‖b j.1 j.2‖₊)
  obtain ⟨d, p, l⟩ := exists_pos_mul_lt p C
  obtain ⟨s, p, e⟩ := Roots.exists_le_norm SteinbergRankThree.Half.Cl p
  refine ⟨_, half_pos p, fun y z => ?_⟩
  simp only [Cells.apart, pi_norm_le_iff_of_nonempty, Pi.sub_apply, Shtuka.entry_translate, ← Finset.sum_sub_distrib, ← smul_sub]
  exact fun a i j => le_of_not_ge fun n => l.not_ge ((h _ n).trans (Roots.height_sum_le fun u _ => (Roots.height_smul _).trans_le
    (mul_le_mul' (k (u, j)) (le_of_not_ge fun n => (half_lt_self p).not_ge ((e _ n).trans (a i u))))))

def Covers (β : SL(m + 1, ℚ_[ℓ])) (W W' : Finset (Wall (m + 1))) : Prop :=
  MapsTo (β • ·) (W ∪ range (Function.uncurry (Wall.coord (n := m + 1)))) (W' ∪ range (Function.uncurry Wall.coord))

theorem eventually_covers (β : SL(m + 1, ℚ_[ℓ])) (W₀ : Finset (Wall (m + 1))) : ∀ᶠ W' in atTop, ∃ W, W₀ ⊆ W ∧ Covers β W W' ∧ Covers β⁻¹ W' W ∧
    ∀ l ∈ W', β⁻¹ • l ∈ W := by
  classical
  let c := Finset.univ.image (Function.uncurry (Wall.coord (n := m + 1)))
  have e : range (Function.uncurry Wall.coord) = (c : Set (Wall (m + 1))) := by simp [c]
  filter_upwards [eventually_ge_atTop ((W₀ ∪ c).image (β • ·))] with W' h
  replace h := Finset.image_subset_iff.1 h
  refine ⟨(W' ∪ c).map (MulAction.toPerm β).symm.toEmbedding, fun l k => by simp [h l (by simp [k])], ?_, ?_, by simp +contextual⟩ <;>
    simp +contextual [Covers, e, MapsTo, or_imp, h, mem_inv_smul_set_iff]

namespace Outline
variable (P : Outline)

theorem weight_eq (v : Norm m) (z D) : P.weight v z D = Finsupp.linearCombination ℝ (fun l => l.ord z + Real.logb ℓ ((P.vertex v).metric l.side z)) D := by
  simp only [weight, ordAt, deg, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; simp [-Fin.sum_univ_two, Pi.single_apply, mul_add, Finset.sum_add_distrib]

theorem weight_translate (v : Norm m) (o : Roots.log z.base ≠ 0) (p : ∀ l ∈ D.support, 0 < (β • l).abs z) :
    P.weight v (z.translate β.1) D = P.weight (β * v.1, v.2) z (D.mapDomain (β • ·)) := by
  rw [weight_eq, weight_eq, Finsupp.linearCombination_mapDomain]
  refine Finsupp.sum_congr fun l k => congrArg (D l * ·) ?_
  obtain ⟨c, q, e⟩ := Wall.abs_translate o β l.side
  have : (P.vertex v).metric l.side (z.translate β.1) = c * (P.vertex (β * v.1, v.2)).metric l.side z := by
    simp only [Leaf.Vertex.metric, NNReal.mul_finset_sup, wall_basis, e (v.1 • Wall.coord l.side _) rfl, mul_smul, mul_div_assoc]; rfl
  simp [Wall.ord, this, e l rfl, Real.logb_mul, q.ne', (p l k).ne', (Leaf.Grids.metric_pos _ o _).ne']

theorem zone_translate (h : Covers β W W') (Q') : ∀ᶠ Q in atTop, ∀ z ∈ P.zone W' Q', z.translate β.1 ∈ P.zone W Q := by
  obtain ⟨C, p, b⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j : Fin 2 × Fin (m + 1) => P.exists_abs_le (β • Wall.coord j.1 j.2))).exists
  obtain ⟨B, k⟩ := Finite.exists_le fun j : Fin (m + 1) × Fin (m + 1) => ‖β.1 j.1 j.2‖₊
  obtain ⟨R, l, e⟩ := exists_entry_le (n := m + 1) (sub_lt_self 1 (Nat.one_div_pos_of_nat (n := Q'))) B
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (sub_pos.2 l),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (show 0 < C⁻¹ * (1 / (Q' + 1)) by positivity)] with Q x y z i
  have o := Stokes.log_ne_of_mem (base_mem i) le_rfl
  rw [mem_zone] at i ⊢
  refine ⟨by simpa using i.1, fun l w => y.trans ?_, (e _ _ i.2.2 fun i j => k (i, j)).2.trans (le_sub_comm.1 x)⟩
  obtain ⟨c, -, e⟩ := Wall.abs_translate o β l.side
  obtain ⟨j, k⟩ := (Wall.isGreatest_abs (z := z.translate β.1) (by simpa) l.side).1
  exact (mul_le_mul' ((inv_le_iff_one_le_mul₀ p).2 (k.ge.trans ((e (.coord _ j) rfl).trans_le
    (mul_le_mul' le_rfl (b (_, j) z (Stokes.set_anti _ zero_le_one i.1)))))) (i.2.1 _ (h w))).trans (e l rfl).ge

end Outline

structure Shifted (g : G) (β : SL(m + 1, ℚ_[ℓ])) (φ : L.Fun) (ψ : L'.Fun) : Prop where
  le {Z Y w} : φ.IsBoundedByPow Z Y w → ψ.IsBoundedByPow ((· * g) ⁻¹' Z) ((·.translate β.1) ⁻¹' Y) fun z => w (z.translate β.1)
  isSection {Y θ} : φ.IsSection Y θ → ψ.IsSection ((·.translate β.1) ⁻¹' Y) θ
  cut {e : Bop K} : e.On L.sitesᶜ → L.left e φ = φ → L'.left e ψ = ψ

theorem shifted (e : L.Transport L' 1 g β) (φ) : Shifted g β φ (e.map φ) :=
  ⟨e.le_iff.2, e.isSection_iff.2, fun o h => by simpa [h] using (e.left φ o).symm⟩

theorem shifted_symm (e : L.Transport L' 1 g⁻¹ β⁻¹) (φ) : Shifted g β (e.map φ) φ :=
  ⟨fun h => e.le_iff.1 (by simpa [preimage_preimage] using h), fun h => e.isSection_iff.1 (by simpa [preimage_preimage] using h),
    fun o h => e.map.injective ((e.left φ (by simpa [e.sites_eq] using o)).trans (by rwa [one_smul]))⟩

theorem Outline.eventually_sharp (P : Outline) (h : Covers β W W') (w : D.support ⊆ W) (Q') : ∀ᶠ Q in atTop, ∀ {v q t e g} {φ : L.Fun} {ψ : L'.Fun},
    Shifted g β φ ψ → e.On L.sitesᶜ → P.Sharp v q Q W D t e φ → P.Sharp (β * v.1, v.2) q Q' W' (D.mapDomain (β • ·)) t e ψ := by
  filter_upwards [P.zone_translate h Q', eventually_ge_atTop Q'] with Q k l v q t e g φ ψ s o n
  refine ⟨s.cut o n.cut, (s.isSection n.isSection).mono k (by simpa), (s.le n.le).mono (by simp) k fun z i => le_of_eq ?_⟩
  rw [P.weight_translate v (Stokes.log_ne_of_mem (base_mem i) le_rfl) fun l k => ((mem_zone.1 i).2.1 _ (h (.inl (w k)))).trans_lt' (by positivity), rise,
    base_translate]; rfl

def _root_.SteinbergForms.Filling.Stage.Back.shift (b : Back L) (e : L.Transport L' 1 g β) : Back L' :=
  have := L.topGroup
  { home := (· * g) ⁻¹' b.home, room := (g⁻¹ * · * g) ⁻¹' b.room, moves := b.moves, elem h := b.elem (h * g), isCompact := b.isCompact
    isOpen := b.isOpen.preimage (by fun_prop)
    room_mem := Continuous.tendsto' (f := (g⁻¹ * · * g)) (by fun_prop) 1 1 (by simp) b.room_mem
    window := mul_subset_iff.2 fun _ x _ y => by simpa [e.window_eq, mul_assoc] using b.window (mul_mem_mul x y)
    mem_baseRegion _ := by simpa [e.toG_eq, mul_assoc] using b.mem_baseRegion _
    mem_moves _ := e.toSL_eq ▸ b.mem_moves _
    eq_one _ := b.eq_one _ }

theorem shift_rep (b : Back L) (e : L.Transport L' 1 g β) (x) : shift (g, β) ((b.shift e).rep x) = b.rep (shift (g, β) x) := by
  simp [shift, Back.rep, Back.shift, e.toG_eq, e.toSL_eq, mul_assoc, Shtuka.sl_smul, Shtuka.translate_smul]

variable {I : Type} {𝒰 : Ultrafilter I} {𝔸 : I → Set (Roots ℂ_[ℓ])} {t : ℝ} {x : I → G × Pt (m + 1)} (B : Based 𝒰 𝔸 t)
include B

theorem smul_mem_points (h : x ∈ points 𝒰 𝔸 W) {γ : I → SL(m + 1, ℚ_[ℓ])} {g : I → G} {C A} (c : IsCompact C) (a : IsCompact A)
    (k : ∀ᶠ i in 𝒰, γ i ∈ C ∧ g i ∈ A) : (fun i => (g i, γ i • (x i).2)) ∈ points 𝒰 𝔸 W := by
  obtain ⟨M, l⟩ := (c.image (f := fun g (i j) => g.1 i j) (by fun_prop)).isBounded.exists_norm_le
  obtain ⟨_, q, b⟩ := h.1.entry
  obtain ⟨R, q, e⟩ := exists_entry_le (n := m + 1) q M.toNNReal
  refine ⟨⟨⟨A, a, k.mono fun _ => And.right⟩, ⟨R, q, ?_⟩, by simpa using h.1.base⟩, fun l k =>
    (h.2 l k).imp fun _ p => ⟨p.1, p.2.mp ((B.off h.1).mono fun _ o h => h.trans (Wall.abs_sl_smul o ..).ge)⟩⟩
  filter_upwards [b, k] with i b k
  exact (e _ _ b fun u v => NNReal.le_toNNReal_of_coe_le ((norm_le_pi_norm _ v).trans ((norm_le_pi_norm _ u).trans (l _ ⟨_, k.1, rfl⟩)))).1

theorem rep_mem_points (b : Back L) (h : x ∈ points 𝒰 𝔸 W) : (fun i => b.rep (x i)) ∈ points 𝒰 𝔸 W :=
  smul_mem_points B h b.isCompact L.isCompact_window (.of_forall fun _ => ⟨b.mem_moves _, subset_closure (b.subset (b.mem_baseRegion _))⟩)

theorem shift_mem_points [IsTopologicalGroup G] {g : G × _} (c : Covers g.2 W W') (h : x ∈ points 𝒰 𝔸 W') : (fun i => shift g (x i)) ∈ points 𝒰 𝔸 W :=
  ⟨h.1.shift g, (B.avoids_shift h.1 h.2 g).mono c⟩

end SteinbergForms.Filling.Limit
