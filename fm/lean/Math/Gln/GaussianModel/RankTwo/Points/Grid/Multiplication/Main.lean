import Gln.GaussianModel.RankTwo.Points.Grid.Multiplication.OrdinaryGrid
import Gln.GaussianModel.RankTwo.MainComponent.Grid.Defs

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations Maass Filter Topology ValuedField Component
open scoped TensorProduct
open Module (finrank End)

variable {K : Lin} [Tensor K] [ValuedField K] {B : Base} {S S' S'' : Set Site} {V : B.J → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module (LocalRingAtPrime (B.p j)) (V j)]
  {n : ℕ} {row col : B.J → Side n} {ε μ η : ℝ}

theorem Plot.tendsto_row_order (P : Plot V row col ε μ) : Tendsto (fun j => ((row j).d : ℝ)) B.𝒱 atTop := by
  refine tendsto_atTop_mono' _ ?_ (P.ratio_row.pos_mul_atTop P.pos (tendsto_natCast_atTop_atTop.comp B.tendsto_N))
  filter_upwards [B.tendsto_N.eventually_gt_atTop 0, P.net] with j h ⟨N⟩
  simpa [h.ne'] using div_le_self (row j).d.cast_nonneg (Nat.one_le_cast (α := ℝ) |>.2 N.row.pos)

variable [∀ j, Module.Free (LocalRingAtPrime (B.p j)) (V j)] [∀ j, Module.Finite (LocalRingAtPrime (B.p j)) (V j)] {ψ : Rep K B V S}

theorem Rep.IsProd.mod_times {ψ' : Rep K B V S'} {χ} (h : IsProd (S'' := S'') χ ψ ψ') (d : Disjoint S S') (X Y : ∀ j, Submodule (LocalRingAtPrime (B.p j)) (V j)) :
    χ.mod (fun j => X j ⊠ Y j) = ψ.mod X * ψ'.mod Y := by
  simpa only [TensorProduct.range_map, range_onto] using h.mod_range d (fun j => onto _ (X j)) fun j => onto _ (Y j)

variable (ψ) in
theorem Rep.rk_map_range_le (a b : ∀ j, End (LocalRingAtPrime (B.p j)) (V j)) : rk (ψ.space fun j => (a j).range.map (b j)) ≤ rk (ψ.space fun j => (a j).range) := by
  have : rk (ψ.hom a).ker ≤ rk (ψ.hom (b * a)).ker := rk_mono fun _ => by simp +contextual
  simp only [← LinearMap.range_comp, space_range, Laurent.Op.rk_range, Laurent.Op.rk_ker, sub_le_sub_iff_left] at this ⊢; exact this

theorem Plot.multiplies (P : Plot V row col ε μ) (square : ψ.HasSquare) (countable : S.Countable) (C : Cone K ⟨n, ε, P.pos⟩ ⟨n, ε, P.pos⟩ S μ)
    (ker : ∀ r c, C.ker r c = ψ.space (P.Z r c)) (le : 10 * ε ≤ η) (lt : η < 1) (c) : C.Multiplies c η := by
  have := P.pos; have pos : 0 < η := by linarith
  obtain ⟨g, -, d⟩ := exists_perm_disjoint Set.countable_empty countable countable (Set.disjoint_empty _)
  obtain ⟨χ, prod⟩ := square g d
  have (j : B.J) : Nonempty {q : End (LocalRingAtPrime (B.p j)) (V j) // q * q = q} := ⟨0, mul_zero _⟩
  have large := P.tendsto_row_order.eventually_gt_atTop 0
  obtain ⟨q, h⟩ := skolem.1 <| (P.net.and large).mono fun j h =>
    h.1.some.exists_times (k := ⌊η * (row j).d⌋₊) c ((Nat.floor_lt (by positivity)).2 (mul_lt_of_lt_one_left h.2 lt))
  obtain ⟨π, hπ⟩ := skolem.1 (h.mono fun _ => And.right)
  let U j := (q j).1.range
  have idem : (fun j => (q j).1) * (fun j => (q j).1) = fun j => (q j).1 := funext fun j => (q j).2
  have rank : rk (ψ.space U) = η * μ := by
    rw [ψ.space_range, Laurent.Op.rk_range]
    refine tendsto_nhds_unique_of_eventuallyEq (ψ.rank idem) (((tendsto_nat_floor_mul_div_atTop pos.le).comp P.tendsto_row_order).mul P.ratio) ?_
    filter_upwards [h, large] with j h l
    simp only [h.1, Nat.cast_mul, Function.comp]; field_simp
  have nonneg : 0 ≤ η * μ := rank ▸ rk_nonneg _
  have plain : ψ.mod U = lat (ψ.space U) := ψ.mod_eq_lat idem
  have times := prod.mod_times d
  have on := ψ.on_space U
  refine ⟨g '' S, g, χ.hom π, perm g (ψ.space U), countable.image g, d, le_rfl, χ.on π, by sites, by rw [Emb.rk_eq, rank]; nlinarith, ?_, fun r => ?_⟩
  · simpa [χ.mod_range, times, plain, U] using χ.mod_mono (hπ.mono fun _ => And.left)
  obtain ⟨γ, hγ⟩ := skolem.1 (hπ.mono fun _ h => (h.2 r).right)
  obtain ⟨β, hβ⟩ := skolem.1 (hπ.mono fun _ h => (h.2 r).onto)
  rw [ker]
  refine ⟨?_, ?_, perm g (ψ.space fun j => (U j).map (β j)), On.image (ψ.on_space _) g, by simpa using ψ.rk_map_range_le _ β, ?_⟩
  · simpa [Rep.space, χ.mod_map, times, opImage] using χ.space_mono (hπ.mono fun _ h => (h.2 r).left)
  · let X := ψ.space fun j => (U j).map (γ j)
    have on' : On S X := ψ.on_space _
    calc _ ≤ exc (X ⊓ perm g (ψ.space U) ⊔ ψ.space (P.Z r c)) (ψ.space (P.Z r c)) := by
          gcongr; simpa [X, Rep.space, χ.mod_map, χ.mod_sup, times, opImage] using χ.space_mono hγ
      _ ≤ rk (X ⊓ perm g (ψ.space U)) := by simpa [exc] using excess_le_rk₂ (X ⊓ perm g (ψ.space U)) (ψ.space (P.Z r c))
      _ ≤ _ := by rw [Indep.rk_inf (by sites), Emb.rk_eq, rank]; nlinarith [(ψ.rk_map_range_le _ γ).trans rank.le]
  · have := χ.mod_mono hβ
    rw [χ.mod_sup, χ.mod_map, times, times, times, ψ.mod_scalar (w := 5 * (2 * ε)) (by
      simpa [Base.Ratio, mul_div_assoc] using (B.ratio_nat (w := 2 * ε)).const_mul 5), ψ.mod_copy, plain] at this
    simp only [Rep.mod_top, ball_mul_eq, mul_ball_eq, twist_zero, move_lat] at this
    refine (twist_le_twist (by linarith) le_rfl).trans (this.trans (sup_le_sup (opImage_mono ?_) (le_sub_span _)))
    rw [← ψ.space_copy]; exact le_lat_span (Rep.mod_le_ball _)

end RankTwoForms.Points.Grid
