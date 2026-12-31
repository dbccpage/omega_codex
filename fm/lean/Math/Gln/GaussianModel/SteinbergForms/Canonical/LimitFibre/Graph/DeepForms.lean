import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Graph.LogarithmBump
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Graph.Tiling
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.LabelForms
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Basic

noncomputable section
namespace SteinbergForms.Canonical.Graph
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology MeasureTheory
open Filling hiding pw
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf (Roots Shtuka pw)
open Leaf.Roots (log up)
open Cover.Points (near_base tendsto_coords)
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {n q r s : ℕ} [NeZero n] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K]
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl} (Y : Filled Γ V out y) {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]}
  {U : OpenSubgroup SL(n, ℚ_[ℓ])} {δ : ℝ} {k : Fin n}

instance instSecondCountableTopologySpecialLinearGroupFinPadicℓ : SecondCountableTopology SL(n, ℚ_[ℓ]) := inferInstanceAs (SecondCountableTopology {m : Fin n → Fin n → ℚ_[ℓ] | Matrix.det m = 1})

variable (a r) in
structure Spot (x : Y.Pt) (w : G × SL(n, ℚ_[ℓ])) : Prop where
  leaf : Tendsto (fun i => (Y.pt x i).1) 𝒰 (𝓝 w.1)
  close : ∀ᶠ i in 𝒰, Close r (a • w.2⁻¹ • (Y.pt x i).2)

variable (a q r s U) in
structure IsNearGraph : Prop where
  bumps : Y.Bumps
  det : ‖a.det‖ = q
  pos : 0 < s
  big : 2 ≤ r
  level {z : Shtuka Cl n} {k : SL(n, ℚ_[ℓ])} : Close r (a • z) → (Close r (a • k • z) ↔ k ∈ U)
  fit : ∀ᶠ i in 𝒰, Fit n r s ‖log (a.det • y (out i))‖₊
  locate : ∀ᶠ i in 𝒰, ∀ᶠ b in 𝓝 (up (y (out i))), ‖log (a.det • b)‖₊ = ‖log (a.det • y (out i))‖₊ ∧
    ∀ (z : Shtuka Cl n) k, z.base = b → Corner k z → ∃ γ : SL(n, ℚ_[ℓ]), Close r (a • γ • z)

def Cornered (k : Fin n) (x : Y.Pt) : Prop := ∀ j, Y.ord x (.coord j k) = 0 ∧ ∀ l ≠ k, 0 < Y.ord x (.coord j l)

variable {Y} {x : Y.Pt} {w w' : G × SL(n, ℚ_[ℓ])}

theorem weight_term (c : ℝ) : Y.weight x (c • Divisor.term q k) = c * (q * Y.ord x (.coord 0 k) + Y.ord x (.coord 1 k)) := by
  simp only [Filling.Forms.weight, map_smul, Divisor.term, map_add, Finsupp.linearCombination_single, smul_eq_mul, one_mul]

theorem eventually_corner : ∀ᶠ x in Y.large, Proper 𝒰 Y.disc (Y.pt x) ∧ (Cornered Y k x → ∀ᶠ i in 𝒰, Corner k (Y.pt x i).2) :=
  (tendsto_coords Y).mono fun _ h => ⟨h.1, fun c => eventually_all.2 fun l => eventually_imp_distrib_left.2 fun e =>
    ((h.2 0 l).eventually_lt_const (Leaf.powNeg_lt_one_iff.2 ((c 0).2 l e))).and ((h.2 1 l).eventually_lt_const (Leaf.powNeg_lt_one_iff.2 ((c 1).2 l e)))⟩

theorem ord_vertex (ρ) : ∀ᶠ x in (Y.toric.vertex 1 ρ).mean.ae, ∀ j, ∃ m, (∀ i, 0 ≤ ρ j i - ρ j m) ∧ ∀ i, Y.ord x (.coord j i) = ρ j i - ρ j m := by
  filter_upwards [(Y.toric.vertex 1 ρ).ae_le Y.ord_coord, eventually_all.2 fun p : _ × _ => (Y.toric.vertex 1 ρ).height_eq (.single (.coord p.1 p.2) 1)] with x h e j
  have t (i) := (e (j, i)).trans (one_smul SL(n, ℚ_[ℓ]) (Wall.coord j i) ▸ Y.toric.height_eq 1 ρ j i)
  obtain ⟨m, z⟩ := (h j).1
  have d (i) : Y.ord x (.coord j i) = ρ j i - ρ j m := by dsimp only at z; simp [← t, Frames.List.weight, Filling.Forms.weight, z]
  exact ⟨m, fun i => d i ▸ (h j).2 ⟨i, rfl⟩, d⟩

theorem ord_move [IsTopologicalGroup G] (g : G) : ∀ᶠ x in Y.large, ∀ j i, Y.ord (Y.toric.move (g, 1) x) (.coord j i) = Y.ord x (.coord j i) := by
  filter_upwards [tendsto_coords Y, (Y.toric.tendsto_move (g, 1)).eventually (tendsto_coords Y)] with x a b j i
  exact Leaf.pw_strictAnti.injective (tendsto_nhds_unique (b.2 j i) (by simpa only [Cover.Points.pt_move_fst] using a.2 j i))

namespace IsNearGraph
variable [NeZero q] (h : IsNearGraph q r s Y a U)
include h

theorem off (p : Proper 𝒰 Y.disc (Y.pt x)) : ∀ᶠ i in 𝒰, log (Y.pt x i).2.base ≠ 0 ∧ ‖log (a.det • (Y.pt x i).2.base)‖₊ = ‖log (a.det • y (out i))‖₊ := by
  filter_upwards [near_base (U := fun o b => ‖log (a.det • b)‖₊ = ‖log (a.det • y o)‖₊) p (h.locate.mono fun _ h => h.mono fun _ => And.left), h.fit] with i e f
  exact ⟨fun z => by have := f.lt; rw [← e, LinearMap.map_smul, z] at this; simp at this, e⟩

theorem exists_spot (p : Proper 𝒰 Y.disc (Y.pt x)) (c : ∀ᶠ i in 𝒰, Corner k (Y.pt x i).2) : ∃ w, Spot r Y a x w := by
  obtain ⟨γ, e⟩ := (((near_base (U := fun _ b => ∀ (z : Shtuka Cl n) k, z.base = b → Corner k z → ∃ γ : SL(n, ℚ_[ℓ]), Close r (a • γ • z)) p
    (h.locate.mono fun _ h => h.mono fun _ => And.right)).and c).mono fun _ h => h.1 _ k rfl h.2).choice
  obtain ⟨⟨C, cC, m⟩, ⟨R, l, b⟩, R', l', b'⟩ := And.intro p.compact (And.intro p.entry (exists_radius (det_ne h.det)))
  obtain ⟨g, -, t⟩ := cC.ultrafilter_le_nhds' (𝒰.map fun i => (Y.pt x i).1) m
  obtain ⟨c, pc, low⟩ := Roots.exists_le_norm ℂ_[ℓ] (div_pos base_pos (nnnorm_pos.2 (det_ne h.det)))
  obtain ⟨D, cD, sub⟩ := Cover.Points.exists_proper (n := n) (max_lt l l') pc
  obtain ⟨u, -, s⟩ := cD.ultrafilter_le_nhds' (𝒰.map γ) (show ∀ᶠ i in 𝒰, γ i ∈ D by
    filter_upwards [e, b, h.fit] with i e b f
    exact sub _ _ (low _ (by rw [← height_eq (f.size _ e), Shtuka.base_smul, Shtuka.base_sl_smul, Roots.height_smul]; exact NNReal.div_le_of_le_mul' le_rfl))
      (le_sup_of_le_left b) (le_sup_of_le_right (b' _ _ e)))
  refine ⟨(g, u⁻¹), t, ?_⟩
  filter_upwards [e, ((Tendsto.inv (f := γ) s).const_mul u).eventually_mem (mul_inv_cancel u ▸ U.mem_nhds_one)] with i e m
  simpa [mul_smul] using (h.level e).2 m

omit [NeZero q] in
theorem mem_of_spot [T2Space G] {A} (s : Stable Γ U A) (p : Spot r Y a x w) (p' : Spot r Y a x w') (m : w ∈ A) : w' ∈ A := by
  obtain ⟨i, a, b⟩ := (p.close.and p'.close).exists
  simpa [Prod.mul_def, tendsto_nhds_unique p.leaf p'.leaf] using s 1 (one_mem _) (w.2⁻¹ * w'.2) ((h.level b).1 (by simpa [mul_smul])) w m

theorem exists_piece {Z : Set G} {v : SL(n, ℚ_[ℓ])} (k) {θ : ℝ} {N : ℕ} (p : 0 < θ) (pN : 0 < N) {u : Leaf.Stage} {ξ : Shtuka Cl n → Cl} (poly : u.Analytic .univ ξ) (one : ∀ z, ‖ξ z‖ ≤ 1)
    (o : IsOpen Z) (c : IsCompact (closure Z)) (free : ∀ γ ∈ Γ, ∀ g ∈ closure Z, γ.1 * g ∈ closure Z → v⁻¹ * γ.2 * v ∈ U → γ = 1) :
    letI D (l) := (2 * (θ * N)) • Divisor.term q l
    letI P (x) (p : ℝ≥0 → Prop) := ∀ γ ∈ Γ, ∀ g, γ.1 * g ∈ closure Z → Spot r Y a x (g, γ.2⁻¹ * v) → ∀ᶠ i in 𝒰, p ‖ξ (γ.2 • (Y.pt x i).2)‖₊
    ∃ e, Y.Integral (D k) e ∧ ∀ᶠ x in Y.large, ((∀ w, Spot r Y a x w → w ∉ tile Γ U (closure Z) v) → Deep (θ * N * (s * q) - Y.weight x (D k)) (e x)) ∧
      (∀ t, θ * t + Y.weight x (D k) ≤ θ * N * (s * q) → (∀ l, Y.weight x (D k) ≤ Y.weight x (D l)) → P x (· ≤ pw t) → Deep (θ * t) (e x)) ∧
        (∀ t, θ * t < θ * N * (s * q) → Cornered Y k x → P x (pw t ≤ ·) → ∀ w, Spot r Y a x w → w ∈ tile Γ U Z v → ball (θ * t) ≤ (e x).lattice) := by
  have ps := h.pos; have pq := NeZero.pos q
  have det : (a * v⁻¹.1).det = a.det := by rw [Matrix.det_mul, v⁻¹.2, mul_one]
  have act (z : Shtuka Cl n) : (a * v⁻¹.1) • z = a • v⁻¹ • z := mul_smul ..
  choose! f bump supp unit using fun o => exists_bump (r := r) (s := s) (y := y o) (det ▸ h.det) (k := k)
  simp only [det, act] at bump supp unit
  have sub {o z} (F) (h : (f o ^ N * ξ) z ≠ 0) := supp o F z fun e => h (by simp [e, pN.ne'])
  obtain ⟨e, int, H⟩ := h.bumps (D := (2 * (θ * N)) • Divisor.term q k) (c := θ * N * (s * q)) (f := (f · ^ N * ξ)) (k := fun _ => θ⁻¹) (by positivity) (fun _ => inv_pos.2 p) o c
    ((exists_radius (det ▸ det_ne h.det)).imp fun R => And.imp_right fun l => h.fit.mono fun i F => ⟨by
      have b := (bump _ F).pow_mul pN poly one
      rw [smul_smul, mul_comm 2, mul_assoc θ, mul_assoc θ, inv_mul_cancel_left₀ p.ne', inv_mul_cancel_left₀ p.ne', mul_smul]
      exact { b with disjoint := fun γ m g x z s x' s' => free γ m g x x' ((h.level (sub F s).1).1 (by simpa [mul_smul] using (sub F s').1)) },
        fun z m => l r z (act z ▸ (sub F m).1)⟩) (Divisor.deg_nonneg (smul_nonneg (by positivity) (add_nonneg (by simp) (by simp))))
  refine ⟨e, int, ?_⟩
  filter_upwards [H, tendsto_coords Y, eventually_corner (k := k)] with x H ⟨pr, T⟩ corner
  obtain ⟨C, cC, m⟩ := pr.compact
  obtain ⟨g, -, tg⟩ := cC.ultrafilter_le_nhds' (𝒰.map fun i => (Y.pt x i).1) m
  replace T (l) : Tendsto (fun i => term q l (Y.pt x i).2 ^ N) 𝒰 (𝓝 (pw (Y.weight x ((2 * (θ * N)) • Divisor.term q l) / θ / 2))) := by
    refine ((((T 0 l).pow q).mul (T 1 l)).pow N).trans (congrArg 𝓝 ?_).le; rw [weight_term, Leaf.negPower_pow, ← Leaf.pw_add, Leaf.negPower_pow]; congr 1; field_simp
  have B : ∀ᶠ i in 𝒰, 0 < term q k (Y.pt x i).2 ^ N ∧ ∀ t,
      ((2 * (θ * N)) • Divisor.term q k).bound t (Y.pt x i).2 ^ θ⁻¹ = (pw (t / θ) / (term q k (Y.pt x i).2 ^ N) ^ 2 : ℝ≥0) :=
    ((T k).eventually_const_lt (Leaf.negPower_pos _)).mono fun i l => ⟨l, fun t => by
      rw [pow_right_comm, ← div_mul_cancel₀ (t / θ) (Nat.cast_pos.2 pN).ne', ← Leaf.negPower_pow, ← div_pow, NNReal.coe_pow, ← bound_eq ((pow_pos_iff pN.ne').1 l), ← Real.rpow_natCast]
      simp only [Divisor.bound, ← Real.rpow_mul Leaf.ell_gt_zero.le, map_smul, smul_eq_mul]; congr 1; field_simp⟩
  have zero {γ : G × SL(n, ℚ_[ℓ])} (t) (z : ¬Spot r Y a x (g, γ.2⁻¹ * v)) :
      ∀ᶠ i in 𝒰, ‖(f (out i) ^ N * ξ) (γ.2 • (Y.pt x i).2)‖ ≤ ((2 * (θ * N)) • Divisor.term q k).bound t (Y.pt x i).2 ^ θ⁻¹ := by
    filter_upwards [Ultrafilter.eventually_not.2 fun c => z ⟨tg, c⟩, h.fit, B] with i z F B
    rw [show (f (out i) ^ N * ξ) (γ.2 • (Y.pt x i).2) = 0 from of_not_not fun e => z (by simpa [mul_smul] using (sub F e).1), B.2, norm_zero]; exact NNReal.coe_nonneg _
  refine ⟨fun far => Bop.deep_iff.2 ((H g _ tg).1 le_rfl fun γ m z => zero _ fun c => far _ c (mem_tile.2 ⟨γ, m, z, by simp⟩)),
    fun t le least small => Bop.deep_iff.2 (SteinbergRankThree.Divisible.of_forall_lt fun u l => ?_), fun t lt c large w spot m => ?_⟩
  · refine add_sub_cancel_right u _ ▸ (H g (u + _) tg).1 (by linarith) fun γ m z => (em _).elim (fun spot => ?_) (zero _)
    filter_upwards [h.fit, B, h.off pr, small γ m g z spot, eventually_all.2 fun j => (((T j).mul (T k)).mul_const (pw t)).eventually_le_const
      (u := pw ((u + Y.weight x ((2 * (θ * N)) • Divisor.term q k)) / θ)) (by
        grw [← Leaf.pw_add, ← Leaf.pw_add, Leaf.powNeg_lt_powNeg_iff, ← least j, add_halves, add_div]; linarith [(div_lt_iff₀' p).2 l])] with i F B o small near
    rw [B.2, ← coe_nnnorm, NNReal.coe_le_coe, le_div_iff₀ (pow_pos B.1 2)]
    obtain z | z := eq_or_ne ((f (out i) ^ N * ξ) (γ.2 • (Y.pt x i).2)) 0; · rw [z]; simp
    obtain ⟨j, l⟩ := (sub F z).2
    have inv (j) : term q j (γ.2 • (Y.pt x i).2) = term q j (Y.pt x i).2 := by
      have := coords_smul (q := 1) (a := γ.2.1) (by simp) o.1 (Pi.single j 1); rw [term, term, this.1, this.2, pow_one]; rfl
    rw [inv, inv] at l; grw [← near j, ← l, ← small, Pi.mul_apply, nnnorm_mul, Pi.pow_apply, nnnorm_pow]; exact le_of_eq (by ring)
  have zero : Y.weight x ((2 * (θ * N)) • Divisor.term q k) = 0 := by rw [weight_term, (c 0).1, (c 1).1]; simp
  refine le_of_tendsto (x := 𝓝[>] (θ * t)) (f := fun t => twist t (ball 0)) (.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT lt] with u l
  obtain ⟨γ, m, z, near⟩ := mem_tile.1 m
  have here : Spot r Y a x (w.1, γ.2⁻¹ * v) := ⟨spot.leaf, spot.close.mono fun _ c => by simpa [mul_smul] using (h.level c).2 near⟩
  refine le_trans (by rw [zero]; simp) ((H _ u spot.leaf).2 l.2 γ m z ?_)
  filter_upwards [h.fit, B, h.off pr, here.close, corner.2 c, large γ m _ (subset_closure z) here, (((T k).pow 2).const_mul (pw t)).eventually_const_le (u := pw (u / θ))
    (by rw [zero]; simpa using (lt_div_iff₀' p).2 l.1)] with i F B o cl co large le
  rw [B.2, ← coe_nnnorm, NNReal.coe_le_coe, Pi.mul_apply, nnnorm_mul, Pi.pow_apply, nnnorm_pow,
    unit _ F _ (by simpa [mul_smul] using cl) (by rw [Shtuka.base_smul, Shtuka.base_sl_smul, Shtuka.base_sl_smul, o.2])
    (by simpa only [mul_smul] using! co.smul (a := a * v⁻¹.1 * γ.2.1) (by rw [Matrix.det_mul, γ.2.2, mul_one, det, h.det]) o.1), one_pow, one_mul]
  exact (NNReal.div_le_of_le_mul le).trans large

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {P : Type} [Fintype P] {A : P → Set (G × SL(n, ℚ_[ℓ]))}

theorem exists_forms (L : Embeds Γ) (c : IsCompact (U : Set SL(n, ℚ_[ℓ]))) (part : Partition Γ U μ A) (k) (p : 0 < δ) : letI D := (2 * δ) • Divisor.term q k
    ∃ e : P → Y.Pt → Bop V.K, Y.toric.Peaks q (s / 4) k (∑ p, e p) ∧ ∀ p, Y.Integral D (e p) ∧
      ∀ᶠ x in Y.large, (∀ w, Spot r Y a x w → w ∉ closure (A p)) → Deep (δ * (s * q) - Y.weight x D) (e p x) := by
  classical
  obtain ⟨m, v, Z, tiles, H⟩ := part.exists_tiles L c
  choose e int H' using fun α => h.exists_piece k p one_pos (u := Classical.ofNonempty) (ξ := 1) (.of_polys (one_mem _)) (by simp) (H α).1 (H α).2.1 (H α).2.2.2
  simp only [Nat.cast_one, mul_one] at int H'
  have sum {ι : Type} {u : Finset ι} {b : ι → Bop V.K} {t} (h : ∀ j ∈ u, Deep t (b j)) : Deep t (∑ j ∈ u, b j) := Finset.sum_induction _ _ (fun _ _ => .add) .zero h
  have one : (1 : ℝ) ≤ q := Nat.one_le_cast.2 NeZero.one_le
  have ps := h.pos
  refine ⟨fun p => ∑ j, e (p, j), Fintype.sum_prod_type e ▸ ⟨fun {ρ} b z cone => ?_, fun {ρ} l => ?_⟩, fun p => ⟨Fibre.integral_iff.1 (.sum fun _ _ => Fibre.integral_iff.2 (int _)),
    (eventually_all.2 H').mono fun x H' far => by
      dsimp only; rw [Finset.sum_apply]; exact sum fun j _ => (H' _).1 fun w s m => far w s ((part.stable p).tile_subset (H (p, j)).2.2.1 m)⟩⟩
  · filter_upwards [(Y.toric.vertex 1 ρ).ae_le (eventually_all.2 H'), ord_vertex ρ] with x H' o
    choose i pos o using o
    rw [Finset.sum_apply]; refine sum fun α _ => ((H' α).2.1 0 ?_ (fun l => ?_) (by simp)).mono (mul_zero _).ge <;> simp only [weight_term, o, z, zero_sub]
    · grw [(neg_le_abs _).trans (b 0 (i 0)), (neg_le_abs _).trans (b 1 (i 1))]; nlinarith [show 0 ≤ δ * s by positivity]
    · gcongr _ * ?_; linarith [cone l]
  refine le_antisymm (Weight.le_const _ (fun x => (Limit.lenIn_mem 0 1 ((∑ α, e α) x)).2.trans (by simp))
    ⟨_, fun _ => (abs_of_nonneg (len_nonneg ..)).trans_le (Limit.lenIn_mem 0 1 _).2⟩) (le_of_forall_pos_le_add fun ε pε => ?_)
  obtain ⟨N, pN, g, good⟩ := tiles.exists_sample L pε
  have mem := sum_mem (t := Finset.univ) fun α _ => (int α).mem
  have key : ∀ᶠ x in Y.large, Cornered Y k x → ∀ w, Spot r Y a x w → 1 ≤ lenIn 0 1 ((∑ α, e α) x) + (⋃ α, tile Γ U (Z α) (v α.2))ᶜ.indicator 1 w := by
    filter_upwards [eventually_all.2 H'] with x H' c w spot
    by_cases i : w ∈ ⋃ α, tile Γ U (Z α) (v α.2); swap; · rw [Set.indicator_of_mem i]; exact le_add_of_nonneg_left (len_nonneg ..)
    rw [Set.indicator_of_notMem (not_not.2 i), add_zero]
    obtain ⟨α, i⟩ := Set.mem_iUnion.1 i
    have zero : Y.weight x ((2 * δ) • Divisor.term q k) = 0 := by rw [weight_term, (c 0).1, (c 1).1]; simp
    have small := sum (u := {α}ᶜ) fun β ne => (H' β).1 fun w' s m => ((tiles.disjoint (by simpa using ne : β ≠ α)).closure_left (tiles.isOpen α)).notMem_of_mem_left
      (stable_tile.tile_subset (fun g m => mem_tile.2 ⟨1, one_mem _, by simpa⟩) m) (h.mem_of_spot stable_tile spot s i)
    have : ball 0 ≤ ((∑ α, e α) x).lattice := nakayama (t := δ * (s * q)) (by
      refine (mul_zero δ ▸ (H' α).2.2 0 (by rw [mul_zero]; positivity) c (by simp) w spot i).trans ?_
      grw [eq_add_neg_of_add_eq (Fintype.sum_eq_add_sum_compl α (e · x)).symm, Bop.lattice_add_le, Bop.deep_iff.1 small.neg, zero]; simp) (by positivity)
    rw [lenIn, inf_eq_right.2 this]; simp [len_ball_ball]
  have := (Y.toric.vertex 1 fun _ i => if i = k then 0 else ρ).mean.mono_ae (f := fun _ => 1)
      (g := fun x => (∑ j, lenIn 0 1 ((∑ α, e α) (Y.toric.move (g j, 1) x))) / N + ε) <| by
    filter_upwards [Frames.List.ae_le _ ((eventually_all.2 fun j => (Y.toric.tendsto_move (g j, 1)).eventually key).and ((eventually_corner (k := k)).and
      (eventually_all.2 fun j => ord_move (g j)))), ord_vertex _] with x ⟨key, c, same⟩ o
    have co : Cornered Y k x := fun j => by
      obtain ⟨i, a, b⟩ := o j
      obtain rfl : i = k := by_contra fun e => l.1.not_ge (by simpa [e] using a k)
      simp +contextual [b, l.1]
    obtain ⟨w, spot⟩ := h.exists_spot c.1 (c.2 co)
    grw [← good w, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_le_sum fun j _ => key j (by simpa only [Cornered, same] using co) (w * (g j, 1))
      ⟨by simpa [Cover.Points.pt_move_fst] using spot.leaf.mul_const (g j), by simpa [Cover.Points.pt_move_fst] using spot.close⟩]
    simp [pN.ne']
  have inv (j) := Y.toric.length_move (g j, 1) 1 (fun _ i => if i = k then 0 else ρ) 0 1 mem
  generalize ∑ α, e α = σ at *
  simp only [Frames.List.length, Function.comp, inv_one, mul_one] at inv ⊢
  simpa [inv, pN.ne'] using this

end IsNearGraph
end SteinbergForms.Canonical.Graph
