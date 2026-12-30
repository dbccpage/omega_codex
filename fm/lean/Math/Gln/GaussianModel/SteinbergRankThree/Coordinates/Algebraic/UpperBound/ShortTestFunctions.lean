import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.UpperBound.ShortTestColumns
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.Ordinary
import Gln.GaussianModel.SteinbergRankThree.Labels.TameFamilies.Bipolar

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta.Upper
open Filter Topology GaussianFoundations Maass RankTwoForms Half Lam MulOpposite Matrix MeasureTheory
open Many (Tests Over length)
open Many.Length (IsSpace cost)
open Fintype (card)
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α J n : Type} [Finite α] [Finite J] [Fintype n] {S : Set Site}
  {ι κ V : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (V i)] {𝕜 : Coef} {b : Tests J κ V} {t u c p M : ℝ} {y : J → Bop K}

theorem cost_colength_le_length_div_log (sp : IsSpace ι) (hb : Over 𝕜 b) (lim : Tendsto (fun i => (card (ι i) / card (V i) : ℝ)) σ.𝒰 (𝓝 p)) (Y : J → K.Sub Unit)
    (mark : α → J) {q : α → ∀ i, Matrix (ι i) (ι i) Cl} (o : ∀ k, Ordinary (q k))
    (h : ∀ᶠ i in σ.𝒰, ∃ θ : Matrix (V i) (ι i) Cl, Entries 𝕜.int θ ∧
      ∀ k, ∀ x ∈ 𝕜.cube _ 1, (∀ r, ‖(b (mark k) i *ᵥ θ *ᵥ x) r‖ ≤ Real.exp (-M * σ.N i)) → q k i *ᵥ x ∈ 𝕜.cube _ 1) :
    p * cost (fun k => Y (mark k)) q ≤ length Y M b / Real.log ℓ := by
  obtain ⟨⟨θ, h⟩, d, od, same⟩ := And.intro (Filter.skolem.1 h) (Many.Length.exists_square hb)
  have s := Many.Length.isSpace hb
  have od' (a) := (od a).smul (c := ellPow (-(M / Real.log ℓ))) (by fun_prop) fun _ => ellPow_mem ..
  rw [Many.Length.cost_length_eq_log_mul_colength Y s (fun a => (od a).ordinary) same, mul_div_cancel_left₀ _ Many.Length.log_ell_pos.ne']
  refine (Many.Length.mul_length_le_length_of_integral_for_cost _ sp s lim (h.mono fun _ h => h.1) o (fun k => od' (mark k)) fun k => ?_).trans
    (cost_colength_comp_le s Y (fun a => (od' a).ordinary) mark)
  filter_upwards [h, same] with i h same x m l
  refine h.2 k x m ((same ..).2 fun r => le_trans ?_ (Many.Length.norm_small M i).1)
  have := (l r).2
  rw [smul_mulVec, Pi.smul_apply, norm_smul, norm_one] at this
  rwa [Many.Length.small, norm_inv, ← one_div, le_div_iff₀' (by simp)]

theorem size_le_ellPow (u : ℝ) (i : σ) : Lam.size (-u) i ≤ ‖ellPow u i‖ := by
  have : ‖ellPow u i‖ = (ℓ : ℝ) ^ (-⌊u * σ.N i⌋ : ℝ) := by simp [ellPow, Real.rpow_neg]
  rw [this, coe_size, neg_mul]; exact Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (neg_le_neg (Int.floor_le _))

theorem mostly_spanned [∀ i, DecidableEq (ι i)] (sp : IsSpace ι) {R : Chart ι} (one : ordOp K R (fun _ => 1) = 1) (s : S.Countable)
    (d : Disjoint S R.sites) {π : Bop K} (oπ : π.On S) (nπ : ‖π‖ ≤ 1) (ny : ∀ a, ‖y a‖ ≤ 1) (oy : ∀ a, (y a).On (S ∪ R.sites)ᶜ) (hb : Over 𝕜 b)
    (lim : Tendsto (fun i => (card (ι i) / card (V i) : ℝ)) σ.𝒰 (𝓝 p)) (rπ : π.rank = c * p) (pc : 0 ≤ c) (pt : 0 < t) (mark : α → J)
    {Λ} {x : n → α → Bop K} (hx : ∀ j, Spanned R Λ (x j))
    (h : ∀ᶠ i in σ.𝒰, ∃ Γ : Submodule 𝕜.int ((α → ι i → Cl) × (V i → Cl)), Λ i ⊆ Γ.map (.fst ..) ∧ ∀ v ∈ Γ, v.2 ∈ 𝕜.cube _ 1 ∧
      ∀ k w, v.1 k w ∈ 𝕜 ∧ ((∀ r, ‖(b (mark k) i *ᵥ v.2) r‖ ≤ Real.exp (-M * σ.N i)) → ‖v.1 k w‖ ≤ Lam.size (-u) i)) :
    Mostly (c * (length (fun a => (y a).val.ker) M b / Real.log ℓ) / t) fun v => ∀ k, ‖y (mark k) * π * ∑ j, x j k * v j‖ ≤ (ℓ : ℝ) ^ (t - u) := by
  classical
  have := Fintype.ofFinite α
  have pos (t : ℝ) : 0 < (ℓ : ℝ) ^ t := Real.rpow_pos_of_pos (one_pos.trans Bop.one_lt) _
  cases isEmpty_or_nonempty n; · exact .of_forall (by simp [(pos _).le])
  obtain _ | ⟨⟨k₀⟩⟩ := isEmpty_or_nonempty α; · exact .of_forall (by simp)
  choose q z col ord int _ near using fun j => (hx j).exists_near (𝕜 := 𝕜) .univ (h.mono fun i ⟨Γ, l, h⟩ v m k _ w => by
    obtain ⟨v, m', rfl⟩ := l m; exact ((h v m').2 k w).1) (pos (t - u))
  simp only [Finset.mem_univ, forall_const, one, one_mul] at ord near
  let B := n × (Finset.univ : Finset α)
  have : Nonempty B := ⟨Classical.arbitrary _, k₀, by simp⟩
  let q' (k : α) (β : B) (i : σ) := (ellPow u i)⁻¹ • q β.1 β.2 k i
  have ord' (k β) : Ordinary (q' k β) := by have := ord β.1 β.2 k; fun_prop
  refine ((mostly_rows (sp.blocks B) one s d oπ nπ (fun k => ny (mark k)) (fun k => oy (mark k)) ord' pt).mulVec
    (.of fun β j => if β.1 = j then z β.1 β.2 else 0) fun β j => by rw [of_apply]; split_ifs; exacts [int .., by simp]).mono ?_ fun v nv l k => ?_
  · grw [← cost_colength_le_length_div_log (p := card B * p) (sp.blocks B) hb (by simpa only [Fintype.card_prod B, Nat.cast_mul, mul_div_assoc] using lim.const_mul _)
      _ (fun k : α × B => mark k.1) (q := fun k => row (q' k.1) k.2) fun k => ordinary_row (ord' k.1) _]
    · exact le_of_eq (by rw [rπ]; ring)
    filter_upwards [h] with i ⟨Γ, l, h⟩
    choose g m e using fun w : B × ι i => Submodule.span_le.2 l (col w.1.1 w.1.2 i w.2)
    refine ⟨.of fun v w => (g w).2 v, fun v w => Many.Length.mem_cube_one.1 (h _ (m w)).1 v, fun k x int tests w => ?_⟩
    have := (h (∑ w, x w • g w) (sum_mem fun w _ => Γ.smul_mem ⟨x w, Many.Length.mem_cube_one.1 int w⟩ (m w))).2 k.1 w.2
    have eq : (row (q' k.1) k.2 i *ᵥ x) w = if k.2 = w.1 then (ellPow u i)⁻¹ * (∑ w, x w • g w).1 k.1 w.2 else 0 := by
      simp only [LinearMap.fst_apply] at e
      split_ifs with c <;> simp [row, mulVec, dotProduct, c, Prod.fst_sum, e, q', Finset.mul_sum, mul_assoc, mul_comm (x _)]
    rw [eq]; split_ifs; swap; · simp
    refine ⟨mul_mem (inv_mem (ellPow_mem ..)) this.1, ?_⟩
    grw [norm_mul, this.2, size_le_ellPow]; · simp
    convert tests; ext; simp [Prod.snd_sum, mulVec, dotProduct, mul_comm]
  have eq (β) : ordOp K R (q' k β) = (scalarOp K fun i => (ellPow u i)⁻¹) * ordOp K R (q β.1 β.2 k) := ordOp_smul _ (by fun_prop) (ord ..)
  have l := l k
  simp only [eq, mulVec, dotProduct, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc (scalarOp K _)] at l
  rw [← Finset.mul_sum, ← (commute_scalarOp _ _).left_comm, norm_scalarOp_mul, norm_scalarOp_ellPow_inv, ← le_div_iff₀' (pos _),
    ← Real.rpow_sub (one_pos.trans Bop.one_lt), Fintype.sum_prod_type] at l
  refine le_trans ?_ ((IsUltrametricDist.norm_add_le_max _ (y (mark k) * π * ∑ j, (x j k - ∑ b, ordOp K R (q j b k) * z j b) * v j)).trans (max_le l ?_))
  · simp only [← mul_add, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, mul_assoc, add_sub_cancel, le_rfl]
  grw [norm_mul_le, norm_mul_le, ny, nπ, one_mul, one_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pos _).le fun j _ => by grw [norm_mul_le, nv, mul_one, near]

theorem exists_size_le (R : Chart ι) {q : ∀ i, Matrix (ι i) (ι i) Cl} (o : Ordinary q) :
    ∃ c : ℝ, ‖ordOp K R q‖ ≤ (ℓ : ℝ) ^ c ∧ ∀ᶠ i in σ.𝒰, ∀ v, ‖q i *ᵥ v‖₊ ≤ Lam.size c i * ‖v‖₊ := by
  obtain ⟨r, p, h⟩ := o.exists_le
  obtain ⟨t, rfl⟩ := Bop.exists_rpow p
  refine ⟨_, norm_ordOp_le _ p.le h, h.mono fun i h v => pi_nnnorm_le_iff.2 fun u => ?_⟩
  rw [← Real.rpow_mul_natCast (by simp)] at h
  exact Adic.norm_dotProduct_le (r := Lam.size _ i) (s := ‖v‖) (by positivity) (by positivity) (h u) (norm_le_pi_norm v)

variable {P H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] {ρ : σ → P → ℝ≥0} {A : α → σ → (P → Cl) → P → Cl}

theorem spanned_app {L : Cuts K P H} {s : L.Fun} (e : L.only .univ s = s) (h : L.LeOver 𝕜 s fun i _ => ρ i) (w : IsWeight fun i (_ : H) => ρ i)
    (o : ∀ k, IsOper (A k)) (z : α → P) (R) :
    Spanned L.chart (fun i => (fun f k => L.jet i (z k) (A k i f)) '' Sec 𝕜 (region P R) (ρ i)) fun k => L.app (A k) s (z k) := fun F q oq test => by
  choose R' near using fun k => L.exists_test (o k) (z k)
  obtain ⟨R₁, l, l'⟩ := ((eventually_ge_atTop R).and (eventually_all.2 fun k => eventually_ge_atTop (R' k))).exists
  obtain ⟨t, bd⟩ := w.le R₁ L.nonempty.some
  have sp := h R₁ .univ ρ .univ (by simp)
  simp only [← Cuts.only_apply, e] at sp
  have sec (k) : ∀ᶠ i in σ.𝒰, ∀ f ∈ Sec 𝕜 (region P R₁) (ρ i), f ∈ Sec 𝕜 (region P (R' k)) fun _ => Lam.size t i :=
    bd.mono fun i bd f m => ⟨m.1, fun z r => (m.2 z (region_mono (l' k) r)).trans (bd z (region_mono (l' k) r))⟩
  choose! c nc lc using fun k m => exists_size_le (K := K) L.chart (oq k m)
  choose S g og ord lab using fun k => near k (t + c k)
  have := Spanned.test sp (F.sigma S) (·.2) (fun p i => q p.1 i * g p.1 p.2 i) (fun p m => (oq _ (Finset.mem_sigma.1 m).1).mul (og ..)) <| by
    filter_upwards [test, eventually_all.2 sec, F.eventually_all.2 lc, eventually_all.2 fun k => ord k 𝕜 t] with i test sec lc ord
    rintro _ ⟨f, m, rfl⟩
    refine le_trans ?_ ((IsUltrametricDist.norm_add_le_max _ (-∑ k ∈ F, q k i *ᵥ (L.jet i (z k) (A k i f) - ∑ y ∈ S k, g k y i *ᵥ L.jet i y f))).trans
      (max_le (test _ ⟨f, ⟨m.1, fun z r => m.2 z (region_mono l r)⟩, rfl⟩) ?_))
    · simp [mulVec_sub, mulVec_sum, Finset.sum_sigma]
    refine (norm_neg _).trans_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k n => ?_)
    grw [← coe_nnnorm, NNReal.coe_le_one, lc k n, ord k f (sec k f m), ← size_add]; simp
  refine le_trans ?_ ((IsUltrametricDist.norm_add_le_max _
    (∑ k ∈ F, ordOp K L.chart (q k) * (L.app (A k) s (z k) - ∑ y ∈ S k, ordOp K L.chart (g k y) * s y))).trans (max_le this ?_))
  · rw [Finset.sum_sigma, ← Finset.sum_add_distrib]
    exact (congrArg _ (Finset.sum_congr rfl fun k m => by simp [ordOp_mul _ (oq k m) (og ..), mul_sub, Finset.mul_sum, mul_assoc])).le
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k m => ?_
  grw [norm_mul_le, nc k m, lab k s t (Jets.In.mono sp (sec k)).bdd, ← Real.rpow_add (one_pos.trans Bop.one_lt)]; simp

theorem card_idx_le (L : Jets K P) (i) : card (L.Idx i) ≤ σ.N i ^ card (Var P) := by
  classical
  simpa using Fintype.card_le_of_injective (fun u v => Fin.mk _ (L.deg_lt i u v)) fun _ _ e =>
    (L.deg i).injective (Finsupp.ext fun v => congr(($e v).1))

theorem mostly_app (L : Cuts K P H) {Z : Set H} (m : MeasurableSet Z) (ny : ∀ a, ‖y a‖ ≤ 1) (oy : ∀ a, (y a).On (L.sites ∪ L.chart.sites)ᶜ)
    (hb : Over 𝕜 b) (lim : Tendsto (fun i => (card (V i) / σ.N i ^ card (Var P) : ℝ)) σ.𝒰 (𝓝 c)) (pc : 0 < c) (pt : 0 < t) (mark : α → J)
    {x : n → L.Fun} (e : ∀ j, L.only .univ (x j) = x j) (hx : ∀ j, L.LeOver 𝕜 (x j) fun i _ => ρ i) (w : IsWeight fun i (_ : H) => ρ i)
    (o : ∀ k, IsOper (A k)) (lin : ∀ k, ∀ᶠ i in σ.𝒰, IsLinear 𝕜 (A k i)) {z : α → P} (has : ∀ k, 𝕜.Has (z k)) {R}
    (h : ∀ᶠ i in σ.𝒰, ∃ θ : Sec 𝕜 (region P R) (ρ i) →ₗ[𝕜.int] V i → Cl, ∀ f, θ f ∈ 𝕜.cube _ 1 ∧
      ∀ k, (∀ r, ‖(b (mark k) i *ᵥ θ f) r‖ ≤ Real.exp (-M * σ.N i)) → ∀ w, ‖L.jet i (z k) (A k i f) w‖₊ ≤ Lam.size (-u) i) :
    Mostly (L.unit * volume.real (Z ∩ L.window) * c * (length (fun a => (y a).val.ker) M b / Real.log ℓ) / t)
      fun v => ∀ k, ‖y (mark k) * L.only Z (L.app (A k) (combine K x v)) (z k)‖ ≤ (ℓ : ℝ) ^ (t - u) := by
  obtain ⟨p, -, (lim' : Tendsto _ (σ.𝒰 : Filter σ) _)⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds
    (σ.𝒰.map fun i => card (L.Idx i) / σ.N i ^ card (Var P)) <| tendsto_principal.2 <| .of_forall fun i =>
      ⟨by positivity, div_le_one_of_le₀ (mod_cast card_idx_le L.toJets i) (by positivity)⟩
  have sp : IsSpace L.Idx := ⟨(Scale.Poly.N.pow _).mono (.of_forall (card_idx_le L.toJets)),
    .of_forall fun i => (L.exists_deg i (d := 0) (by simpa using σ.N_pos i)).nonempty⟩
  have := L.unit_pos
  refine (mostly_spanned (p := p / c) (u := u) sp L.chart_one L.countable L.disjoint (L.on_cut Z) (L.norm_cut Z) ny oy hb
    ((lim'.div lim pc.ne').congr fun i => div_div_div_cancel_right₀ (by simp [(σ.N_pos i).ne']) ..)
    (by rw [tendsto_nhds_unique (L.rank_cut m) (lim'.const_mul _)]; field_simp) (by positivity) pt mark
    (fun j => spanned_app (e j) (hx j) w o z R) ?_).mono le_rfl fun v _ l k => by simpa [Cuts.only_apply, mul_assoc, Finset.mul_sum] using l k
  filter_upwards [h, eventually_all.2 lin] with i ⟨θ, h⟩ lin
  let φ (k) : Sec 𝕜 (region P R) (ρ i) →ₗ[𝕜.int] P → Cl :=
    ⟨⟨fun f => A k i f, fun f g => (lin k).add f.2.1 g.2.1⟩, fun c f => (lin k).smul c.2.1 f.2.1⟩
  have eq (k) (f : Sec 𝕜 (region P R) (ρ i)) := (Dim.jet_eq L.toJets ((lin k).isFn f.2.1) i (z k)).symm
  refine ⟨LinearMap.range (.prod (.pi fun k => (Dim.jet L.toJets i (z k)).restrictScalars _ ∘ₗ φ k) θ), ?_, ?_⟩
  · rintro _ ⟨f, m, rfl⟩; exact ⟨_, ⟨⟨f, m⟩, rfl⟩, funext fun k => eq k ⟨f, m⟩⟩
  rintro _ ⟨f, rfl⟩
  refine ⟨(h f).1, fun k w => ?_⟩
  change Dim.jet L.toJets i (z k) (A k i f) w ∈ 𝕜 ∧ (_ → ‖Dim.jet L.toJets i (z k) (A k i f) w‖ ≤ _)
  rw [eq]; exact ⟨((lin k).isFn f.2.1).coeff_mem (has k) _, fun l => (h f).2 k l w⟩

end SteinbergRankThree.Coordinates.Theta.Upper
