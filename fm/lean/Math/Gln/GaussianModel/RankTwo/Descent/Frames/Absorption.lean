import Gln.GaussianModel.RankTwo.Descent.Frames.AuxiliarySystems

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Varieties

theorem Sys.exists_common_multiple {Ω : Lin} [Tensor Ω] (k F : SubField Ω) {α : Type} (s : Finset α) (X : α → Sys Ω) :
    ∃ Y : Sys Ω, Y.Over k F ∧ ∀ j ∈ s, (X j).Over k F → ∃ Z : Sys Ω, Z.Over k F ∧ X j * Z = Y := by
  classical
  exact ⟨∏ j ∈ s with (X j).Over k F, X j, .prod (by simp), fun j m o => ⟨_, .prod (by simp), Finset.mul_prod_erase _ _ (by simp [m, o])⟩⟩

namespace Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y : ∀ n, Sys (Ω n)} {κ : I → ℝ}

theorem Absorbed.factors (h : 𝓕.Absorbed (X * Y) κ) (p : ∀ n, 0 < κ n) (x : 𝓕.Over X) (y : 𝓕.Over Y) : 𝓕.Absorbed X κ ∧ 𝓕.Absorbed Y κ :=
  ⟨h.incl p (x.mul y) x (incl_mul x y), h.incl p (x.mul y) y (mul_comm X Y ▸ incl_mul y x)⟩

theorem exists_absorbed_all {α : Type} [Countable α] {X : α → ∀ n, Sys (Ω n)} (x : ∀ j, 𝓕.Over (X j)) :
    ∃ Y, 𝓕.Over Y ∧ ∀ {T κ a}, 𝓕.IsPad T κ a → 𝓕.Absorbed (T * Y) κ → ∀ j, 𝓕.Absorbed (T * X j) κ := by
  obtain ⟨f, tf⟩ := 𝓕.unbounded.out
  obtain ⟨s, ts⟩ := exists_seq_tendsto (atTop : Filter (Finset α))
  choose Y y d using fun n => Sys.exists_common_multiple (𝓕.const n) (𝓕.field n) (s (f n)) (X · n)
  refine ⟨Y, .of_forall y, fun t a j => a.incl t.unit_pos (t.box.even.over.mul (.of_forall y)) (t.box.even.over.mul (x j)) (incl_of_zero ?_)⟩
  filter_upwards [(ts.comp tf).eventually_ge_atTop {j}, x j] with n m o
  obtain ⟨Z, z, e⟩ := d n j (by simpa using m) o
  exact Sys.Incl.mul_left (e ▸ Sys.incl_mul (𝓕.term n).rich (𝓕.term n).swaps _ z) _

end Varieties

namespace Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) {z : ℝ}

theorem tendsto_unit_pads (p : 0 < z) : Tendsto Prod.snd (V.pads z) atTop := (atTop_basis' 1).tendsto_right_iff.2 fun c l =>
  V.pads_of_family (fun _ : Unit => .one) p fun T κ t a => by
    have e := ((a ()).factors t.unit_pos t.box.even.over .one).2.even (Λ := 1) t.unit_pos .one (by simp)
    filter_upwards [Stable.eventually_hull_le (c := (2 * c)⁻¹) .one t.unit_pos zero_le_one (e.trans_lt (by simp; positivity))] with n h
    have := t.unit_pos n
    rw [Pi.one_apply, Sys.hull_one (by positivity), le_inv_mul_iff₀ (by positivity)] at h
    change c ≤ κ n
    obtain ⟨e, -⟩ | ⟨e, -⟩ := min_cases 1 (1 * κ n) <;> rw [e] at h <;> nlinarith

theorem tendsto_rank_pads (p : 0 < z) : Tendsto (fun p => p.1.rank) (V.pads z) (𝓝 0) := by
  have t := (V.tendsto_pads_one p zero_le_one).pos_mul_atTop (by positivity) (V.tendsto_unit_pads p)
  refine (tendsto_atTop_mono' _ (f₂ := fun p => 1 / p.1.rank) ((V.pads_over z).mono fun p ⟨o, u⟩ => ?_) t).inv_tendsto_atTop.congr (by simp)
  have := o.pos
  dsimp only
  grw [div_mul_cancel₀ _ u.ne', Sys.hull_le_size (by positivity), Sys.size_le_one]

end Variety

theorem Varieties.exists_large_unit {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω (Fin 2)) (m : I → ℝ) :
    ∃ Y, 𝓕.Over Y ∧ ∀ {T κ a}, 𝓕.IsPad T κ a → 𝓕.Absorbed (T * Y) κ → ∀ᶠ n in 𝓕.𝒰, m n ≤ κ n := by
  obtain ⟨c, late, f⟩ := exists_auxiliarySystem_of_terms (𝓕 := 𝓕) (fun _ : Unit => .one) one_pos
  have ne (n) := (𝓕.term n).pads_neBot (mul_pos one_pos (𝓕.unit_pos n))
  choose q h big using fun n => ((late n).and ((((𝓕.term n).tendsto_unit_pads (mul_pos one_pos (𝓕.unit_pos n))).atTop_mul_const
    (pow_pos (𝓕.unit_pos n) 2)).eventually_ge_atTop (4 * m n))).exists
  obtain ⟨s, -⟩ := f (fun n => (q n).1) (fun n => (q n).2) h
  have o := s.box.even.over
  refine ⟨_, o, fun {T κ _} t a => ?_⟩
  have few := ((a.factors t.unit_pos t.box.even.over o).2.even (Λ := 4) t.unit_pos s.box.even (by simp)).trans_le (hullIn_le o t.unit_pos (by simp))
  filter_upwards [Stable.eventually_hull_le (c := 2) o t.unit_pos (by simp) (few.trans_lt (by simp)),
    Stable.eventually_le_hull (c := 2 / 3) o s.unit_pos (by simp) (s.full.ge.trans_lt' (by norm_num))] with n hi lo
  by_contra! lt
  have u := t.unit_pos n
  have v := s.unit_pos n
  replace big := big n
  simp only [Finset.prod_const_one, one_mul] at lo v
  generalize (q n).2 * 𝓕.unit n ^ 2 = w at *
  have := Sys.mul_hull_le (X := (q n).1) (k := 𝓕.const n) (t := 4 * κ n / w) v.le (by positivity) ((div_le_one v).2 (by linarith))
  grw [← lo, mul_left_comm, div_mul_cancel₀ _ v.ne'] at this
  linarith

end Maass
