import Gln.GaussianModel.SteinbergForms.Variety.Stars.Multiplicities
import Gln.GaussianModel.SteinbergForms.Variety.Stars.SmallSystems
noncomputable section
namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Stars Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
  {ι : Type} [Finite ι] {T : ι → Frame Ω G P} {ψ : ι → Cell G}

theorem few_const_pad (m : ∀ i, T i ∈ v.frames) (s : ∀ i, S.nhd ∈ 𝓝ˢ (ψ i).supp) (w : ∀ i j, S.bound * (ψ i).peak j < (T i).width j)
    (z : ∀ i, ψ i ≠ 0) : HasSubexponentialMultiplicity₂ v.const fun i => v.pad (T i) (ψ i) := by
  intro q p
  have b := S.bound_pos
  obtain ⟨r, r1, rfl⟩ : ∃ r, 0 < r - 1 ∧ r ^ (2 * G.m + 1) = q :=
    ⟨_, sub_pos.2 (Real.one_lt_rpow p (by positivity)), Real.rpow_inv_natCast_pow (by linarith) (Nat.succ_ne_zero _)⟩
  have r0 : 0 < r := by linarith
  have out i : ∃ χ, (ψ i).Inside χ ∧ S.Fits (T i) χ ∧ χ.area ≤ r * (ψ i).area := by
    have k : Width.Pos fun j => (T i).width j / S.bound - (ψ i).peak j := fun j => sub_pos.2 ((lt_div_iff₀' b).2 (w i j))
    obtain ⟨χ, a, c, d, e⟩ := (ψ i).exists_outside (s i) (lt_min k.least (mul_pos r1 (Cell.area_pos.2 (z i))))
    grw [min_le_right] at e
    refine ⟨χ, a, ⟨v.subset (m i), c, fun j => (le_div_iff₀' b).1 ?_⟩, by linarith⟩
    grw [d, min_le_left, Width.least_le _ j]; simp
  choose χ ins f ar using out
  have f' i := (f i).mono (ins i).le
  obtain ⟨β, g, β0, sm⟩ := ((eventually_all.2 fun i => (ins i).inGraphs).and (Cell.thin_ne_zero.and (Cell.thin_support S.nhd_mem))).exists
  obtain ⟨W, w1, w2⟩ := ((eventually_ge_atTop (S.bound • β.peak)).and (eventually_all.2 fun i => eventually_ge_atTop (T i).width)).exists
  have w0 := ((Cell.peak_pos.2 β0).smul b).mono w1
  refine ⟨(3 * (1 + (r - 1)⁻¹)) ^ (2 * G.m) * G.vol W / β.area, List.ofFnRec fun n u Λ l => ?_⟩
  have nw := nsmul_nonneg w0.le n
  obtain ⟨R, t, wr⟩ := v.exists_frame (w0.add nw)
  have fr : S.Fits R β := ⟨v.subset t, sm, wr ▸ le_add_of_le_of_nonneg w1 nw⟩
  have s₁ : ∑ j, (T (u j)).width ≤ n • W := by simpa using sum_le_card_nsmul univ _ _ fun j _ => w2 (u j)
  have s₂ : ∑ j, S.bound • (χ (u j)).peak ≤ n • W := (sum_le_sum fun j _ => (f _).wide).trans s₁
  have s₃ : jets (T ∘ u) (χ ∘ u) ≤ r ^ n * jets (T ∘ u) (ψ ∘ u) := by
    rw [jets, jets, ← Fin.prod_const, ← prod_mul_distrib]
    gcongr ∏ j, ?_ with j
    · exact fun j _ => mul_nonneg (T _).unit_pos.le (χ _).area_nonneg
    · exact (mul_le_mul_of_nonneg_left (ar _) (T _).unit_pos.le).trans_eq (mul_left_comm ..)
  have s₄ : n + 1 ≤ (1 + (r - 1)⁻¹) * r ^ n := by
    grw [← one_add_mul_sub_le_pow (by linarith) n]
    field_simp; nlinarith [show 0 ≤ n * (r - 1) ^ 2 by positivity]
  have := R.unit_pos; have := Cell.area_pos.2 β0; have := jets_pos (fun j => T (u j)) fun j => z (u j)
  rw [List.map_ofFn, List.prod_ofFn, List.length_ofFn]
  refine (Sys.hull_le_mul v.rich (v.source_prod_pad (fun j => m (u j)) _) (v.over_pad t fr β0) l).trans ?_
  rw [mul_comm, Sys.hull_eq_div, Sys.rank_mul, v.rank_pad fr, v.rank_prod_pad fun j => f' (u j), div_le_iff₀ (mul_pos (by positivity) this)]
  refine (v.star_le_width_mul_jets (fun j => m (u j)) (fun j => f (u j)) t (by rw [smul_sum, wr]; exact le_add_of_nonneg_of_le w0.le s₂) (fun j => g (u j)) l).trans ?_
  generalize 1 + (r - 1)⁻¹ = c at s₄
  have k : G.vol (R.width + ∑ j, ((T (u j)).width + S.bound • (χ (u j)).peak)) ≤ G.vol ((3 * c * r ^ n) • W) := by
    refine G.vol_mono (add_nonneg R.width_pos.le (sum_nonneg fun j _ => add_nonneg (T _).width_pos.le (smul_nonneg b.le (χ _).peak_nonneg))) ?_
    grw [sum_add_distrib, s₁, s₂, wr]
    intro j; simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul n (W j), smul_eq_mul]; nlinarith [w0 j]
  have c0 : 0 < 3 * c * r ^ n := by linarith [n.cast_nonneg (α := ℝ)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left k R.unit_pos.le) s₃ (jets_nonneg ..) (mul_pos R.unit_pos (G.vol_pos (w0.smul c0))).le).trans_eq ?_
  simp only [Function.comp_def, G.vol_smul]; field_simp; ring

theorem flatExt [IsRich Ω] {𝔽 : SubField Ω} (l : v.const ≤ 𝔽) (h : 𝔽 ≤ v.field) : Nullstellensatz.FlatExt (SubField.inclusion h) := by
  let V := {p : v.frames × Cell G // S.nhd ∈ 𝓝ˢ (p.2.supp) ∧ (∀ j, S.bound * p.2.peak j < p.1.1.width j) ∧ p.2 ≠ 0}
  refine flatExt_of_le_adjoin (v.rich.hasPackingsAndSwaps_of_le_of_le l (h.trans v.field_le_overfield_const)) (N := fun a : V => a.1.1.1.space) (A := fun a => a.1.1.1.K v.pt a.1.2)
    (fun a => (v.over_pad a.1.1.2 ⟨v.subset a.1.1.2, subset_of_mem_nhdsSet a.2.1, fun j => (a.2.2.1 j).le⟩ a.2.2.2).mono l le_top) (fun _ => Frame.K_le ..)
    (fun s q p => ?_) h (v.field_le_of_fits (l.trans (SubField.le_adjoin ..)) (interior_mem_nhds.2 S.nhd_mem) fun T m ψ f s => ?_)
  · rw [← prod_coe_sort]
    exact ((v.few_const_pad (fun a : s => a.1.1.1.2) (·.1.2.1) (·.1.2.2.1) (·.1.2.2.2)).mono l).prod_pow p
  refine ((𝔽.adjoin fun a : V => a.1.1.1.K v.pt a.1.2).closed Unit).mem_of_tendsto ((T.tendsto_K_lower v.pt ψ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun δ (d : 0 < δ) => ?_)
  by_cases z : ψ.lower δ = 0
  · rw [z, T.K_zero]; exact SubField.adjoin_const (l (v.const_space m))
  have lt (j) : (ψ.lower δ).peak j < ψ.peak j := lt_of_le_of_lt (b := max (ψ.peak j - δ) 0)
    (peak_apply_le (le_max_right ..) fun _ _ h => le_max_of_le_left (by linarith [lt_peak (mem_lower.1 h).2 j, le_max_left δ 0]))
    (max_lt (sub_lt_self _ d) ((Cell.peak_pos.2 z).mono (Cell.peak_mono (ψ.lower_le_self δ)) j))
  exact 𝔽.adjoin_self (fun a : V => a.1.1.1.K v.pt a.1.2) ⟨(⟨T, m⟩, ψ.lower δ),
    subset_interior_iff_mem_nhdsSet.1 ((Cell.supp_subset (ψ.lower_le_self δ)).trans s), fun j => (mul_lt_mul_of_pos_left (lt j) S.bound_pos).trans_le (f.wide j), z⟩

end SteinbergForms.Variety.Var
