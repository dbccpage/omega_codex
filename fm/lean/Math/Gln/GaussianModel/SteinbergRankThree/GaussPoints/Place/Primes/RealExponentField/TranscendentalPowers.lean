import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.Polynomials
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultraproduct

noncomputable section
namespace SteinbergRankThree.Gauss.Primes.Numbers
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function RankTwoForms
open Maass.Adic (Scalars)
open Fintype (card)

variable {K : Lin} [Tensor K] {I ι α : Type} [Finite ι] [Fintype α] {𝒰 : Ultrafilter I}

theorem exists_exponents : ∃ (𝒰 : Ultrafilter (ℕ × ℕ)) (n : ℕ × ℕ → ℝ → ℤ), (∀ r s, ∀ᶠ i in 𝒰, n i (r + s) = n i r + n i s) ∧
    ∀ r s, r < s → Tendsto (fun i => (n i r - n i s : ℝ)) 𝒰 atBot := by
  let 𝒱 := hyperfilter ℕ; let 𝒰 := 𝒱.bind fun a => 𝒱.map (a, ·); let N (i : ℕ × ℕ) : ℝ := i.2 - i.1
  have iff {p : ℕ × ℕ → Prop} : (∀ᶠ i in 𝒰, p i) ↔ ∀ᶠ a in 𝒱, ∀ᶠ b in 𝒱, p (a, b) := .rfl
  have near (s) : ∀ᶠ i in 𝒰, |N i * s - round (N i * s)| < 1 / 3 := by
    obtain ⟨c, -, h⟩ := isCompact_univ.ultrafilter_le_nhds (𝒱.map fun a : ℕ => ((a * s : ℝ) : UnitAddCircle)) (by simp)
    have k := Metric.tendsto_nhds.1 (show Tendsto (fun a : ℕ => ((a * s : ℝ) : UnitAddCircle)) 𝒱 (𝓝 c) from h) (1 / 6) (by simp)
    refine iff.2 (k.mono fun a x => k.mono fun b y => ?_)
    rw [← UnitAddCircle.norm_eq, sub_mul, AddCircle.coe_sub, ← dist_eq_norm]; exact (dist_triangle_right _ _ c).trans_lt (by linarith)
  refine ⟨𝒰, fun i s => round (N i * s), fun r s => ?_, fun r s l => tendsto_atBot.2 fun B => iff.2 (.of_forall fun a => ?_)⟩
  · filter_upwards [near r, near s, near (r + s)] with i a b c
    rw [← sub_eq_zero, ← Int.abs_lt_one_iff, ← Int.cast_lt (R := ℝ)]; push_cast; rw [abs_lt] at *; constructor <;> linarith
  · filter_upwards [(tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop).eventually_ge_atTop ((1 - B) / (s - r) + a)] with b h
    have : 1 - B ≤ N (a, b) * (s - r) := (div_le_iff₀ (sub_pos.2 l)).1 (le_sub_iff_add_le.2 h)
    linarith [(abs_le.1 (abs_sub_round (N (a, b) * r))).1, (abs_le.1 (abs_sub_round (N (a, b) * s))).2]

theorem exists_basis {n : I → α → ℤ} {e : α → ℝ} (i : Injective e) (h : ∀ a b, e a < e b → Tendsto (fun i => (n i a - n i b : ℝ)) 𝒰 atBot)
    [DecidableEq α] {p : I → Prop} (k : ∀ᶠ i in 𝒰, p i) : ∃ f : α → I, (∀ a, p (f a)) ∧ IsUnit (Matrix.of fun a b => (2 : ℚ) ^ n (f a) b) := by
  let v (i : Subtype p) (a) : ℚ := 2 ^ n i a
  have top : Submodule.span ℚ (.range v) = ⊤ := by
    by_contra c
    obtain ⟨φ, z, l⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top c)
    let c (a) := φ fun b => if a = b then 1 else 0
    have eq (u) : φ u = ∑ a, u a * c a := φ.pi_apply_eq_sum_univ u
    obtain ⟨b, m, max⟩ := Finset.exists_max_image {a | c a ≠ 0} e (by contrapose! z; ext1; ext; simp_all)
    have : Tendsto (fun i => ∑ a, (2 : ℝ) ^ (n i a - n i b : ℝ) * c a) 𝒰 (𝓝 (∑ a, if a = b then c b else 0)) := tendsto_finsetSum _ fun a _ => by
      split_ifs with o; · simp [o]
      by_cases z : c a = 0; · simp [z]
      simpa using ((tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (h a b ((max a (by simpa)).lt_of_ne (i.ne o)))).mul_const (c a : ℝ)
    obtain ⟨i, x, y⟩ := (k.and (this.eventually_ne (b₂ := 0) (by simpa using m))).exists
    have := congrArg (Rat.cast (K := ℝ)) ((eq _).symm.trans (l (Submodule.subset_span ⟨⟨i, x⟩, rfl⟩)))
    exact y (by push_cast [v] at this; simp [Real.rpow_sub, div_mul_eq_mul_div, ← Finset.sum_div, this])
  let B := Module.Basis.ofSpan top.ge; let q := (Pi.basisFun ℚ α).indexEquiv B
  choose f hf using fun a => Module.Basis.ofSpan_subset top.ge ⟨q a, rfl⟩
  exact ⟨(f ·), fun a => (f a).2, Matrix.linearIndependent_rows_iff_isUnit.1 <| show LinearIndependent ℚ fun a => v (f a) by
    simp only [hf]; exact B.linearIndependent.comp q q.injective⟩

theorem rk_le_sum_ev [DecidableEq α] {A : Matrix α α (Scalars K)} (u : IsUnit A) (Y : K.Sub (α × ι)) : rk Y ≤ ∑ a, rk ((ev (A a)).image Y) := by
  obtain ⟨B, b⟩ := u.exists_left_inv
  rw [← rk_pi, ← (Lin.Map.tuple fun a => ev (A a)).rk_image_eq Y (LeftInverse.injective (g := Lin.Map.tuple fun a => ev (B a)) fun y => ?_)]
  · exact rk_mono (Lin.Map.image_le_iff.2 fun y m => by simpa using fun a => ⟨y, m, rfl⟩)
  · ext p; simp only [Lin.Map.tuple_apply, ev_apply, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, b]; simp [Matrix.one_apply]

theorem sum_ev_le_rk {e : α → ℝ} (w : Window e) [DecidableEq w.γ] {χ : w.γ → ℝ → Scalars K} (u : IsUnit (Matrix.of fun g h => χ g (w.r h)))
    (m : ∀ g h a, χ g (w.r h + e a) = χ g (w.r h) * χ g (e a)) (Y : K.Sub (α × ι)) : ∑ g, rk ((ev fun a => χ g (e a)).image Y) ≤ rk (w.span Y) := by
  obtain ⟨B, b⟩ := u.exists_right_inv
  rw [← rk_pi]; refine (rk_mono fun v k => ?_).trans ((Lin.Map.tuple fun g => ev fun b => χ g (w.d b)).rk_image_le _)
  choose y mem eq using fun g => Lin.Map.mem_image.1 (mem_pi.1 k g)
  refine Lin.Map.mem_image.2 ⟨∑ g, ∑ h, B h g • (push (w.shift h)).app (y g), sum_mem fun g _ => sum_mem fun h u => smul_mem _
    (Finset.le_sup (f := fun g => Y.map (push (w.shift g))) u (Lin.Sub.mem_map.2 ⟨_, mem g, rfl⟩)), ?_⟩
  have (g g' : w.γ) : ∑ h, B h g * χ g' (w.r h) = (1 : Matrix _ _ _) g' g := by simp [← b, Matrix.mul_apply, mul_comm]
  rw [Lin.Map.tuple_apply]; simp only [map_sum, ev_smul, ev_push, w.d_shift, m, ev_mul, smul_smul, ← Finset.sum_smul, this]
  simp [Matrix.one_apply, eq, ite_apply]

variable (K) in
theorem exists_generic [CharZero (Scalars K)] : ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (j : SitedFieldEmbedding K F) (t : _), Generic j t := by
  classical
  obtain ⟨𝒰, n, add, lt⟩ := exists_exponents
  have : Unbounded (𝒰 : Filter (ℕ × ℕ)) := ⟨⟨_, tendsto_nat_floor_atTop.comp (tendsto_neg_atBot_atTop.comp (lt 0 1 one_pos))⟩⟩
  let χ (i s) : Scalars K := 2 ^ n i s
  have mul (r s) : ∀ᶠ i in 𝒰, χ i (r + s) = χ i r * χ i s := (add r s).mono fun i h => by simp [χ, h, zpow_add₀]
  let u := Prevaluation.ultralimitScalar (F := fun _ => K) 𝒰
  have congr {a b} (h : ∀ᶠ i in 𝒰, a i = b i) : u a = u b := Scalars.val_injective <| Lin.Map.graph_injective <| by
    simp only [u, Prevaluation.val_ultralimitScalar, ← ultralimit_graph]; exact ultralimit_congr₄ (h.mono fun _ h => by rw [h])
  let t : AddChar ℝ (Scalars (FieldUltrapower 𝒰 K)) := ⟨fun s => u (χ · s), (congr ((add 0 0).mono (by simp +contextual [χ]))).trans u.map_one,
    fun r s => (congr (mul r s)).trans (u.map_mul (χ · r) (χ · s))⟩
  have lim {ι α : Type} [Finite ι] [Fintype α] (e : α → ℝ) (Y : K.Sub (α × ι)) :
      Tendsto (fun i => rk ((ev fun a => χ i (e a)).image Y)) 𝒰 (𝓝 (rk (value (udiag 𝒰 K) t e Y))) := by
    have : ultralimitMap 𝒰 (fun i => .pi fun p : α × ι => Scalars.val (χ i (e p.1))) = .pi fun p => Scalars.val (t (e p.1)) := Lin.Map.graph_injective <| by
      rw [← ultralimit_graph]; simp [Reduction.ValuationRanks.Valuations.graph_pi, t, u, Prevaluation.val_ultralimitScalar]
    convert tendsto_rk_ultralimit 𝒰 fun i => (ev fun a => χ i (e a)).image Y
    simp [value, ev, weigh, this]
  have basis {α : Type} [Fintype α] {e : α → ℝ} (i : Injective e) {p : ℕ × ℕ → Prop} (k : ∀ᶠ i in 𝒰, p i) :
      ∃ f : α → ℕ × ℕ, (∀ a, p (f a)) ∧ IsUnit (Matrix.of fun a b => χ (f a) (e b)) :=
    (exists_basis (n := fun i a => n i (e a)) i (fun _ _ => lt _ _) k).imp fun f h => ⟨h.1, by
      convert h.2.map (Rat.castHom (Scalars K)).mapMatrix; ext1; simp [χ]⟩
  refine ⟨_, _, inferInstance, udiag 𝒰 K, t, fun {_ α _ _ e} Y i => ?_, fun {_ _ _ _ e} Y w => ?_⟩
  · refine ge_of_tendsto (x := 𝓝[>] rk (value (udiag 𝒰 K) t e Y)) ((tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun c l => ?_)
    obtain ⟨f, b, u⟩ := basis i ((lim e Y).eventually_le_const l)
    exact (rk_le_sum_ev u Y).trans ((Finset.sum_le_sum fun a _ => b a).trans (by simp))
  · refine le_of_tendsto (x := 𝓝[<] rk (value (udiag 𝒰 K) t e Y)) ((tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun c l => ?_)
    obtain ⟨f, b, u⟩ := basis w.r_inj (((lim e Y).eventually_const_le l).and (eventually_all.2 fun h => eventually_all.2 fun a => mul (w.r h) (e a)))
    exact (sum_ev_le_rk w (χ := fun g => χ (f g)) u (fun g => (b g).2) Y).trans' ((Finset.sum_le_sum fun a _ => (b a).1).trans' (by simp))

end SteinbergRankThree.Gauss.Primes.Numbers
