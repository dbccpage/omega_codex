import Gln.GaussianModel.SteinbergForms.Sheets.Tightness.Main

noncomputable section
namespace SteinbergForms.Sheets.HasProportionalRate
open Fintype (card)
open Lines Tight

section
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub
open SteinbergRankThree.Half (Cl)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Λ : Type} [Fintype Λ] {ε κ : ℝ} {𝒦 : Ultrafilter ℕ}
  {Z : ℕ → K.Sub Unit} {M : Λ → K.Sub Unit} {pt : Λ → ℕ} {a : ℕ} {low : ℕ → ℝ → Prop}

def Rate (ε c : ℝ) (a : Form K) : Prop := ∃ b : Form K, (∀ k z, (evalAt k z (a - freeze 0 a - b)).rank ≤ ε) ∧
  ∀ᶠ M in atTop, ∀ k y, ‖y - .unity‖ ≤ radius M → ‖evalAt k (level k y) b‖ ≤ ℓ ^ (-(c * M))

theorem Rate.mul {a : Form K} (h : Rate ε κ a) (c n) : Rate ε κ (stage c n * a) :=
  let ⟨b, r, d⟩ := h
  ⟨stage c n * b, fun k z => rank_of_eq (rank_left (r k z) (c k)) (by simp only [map_sub, mul_sub]; rfl), d.mono fun _ d k y l => Zeros.mul_le (n k) (d k y l)⟩

theorem rate (S : Shape) (R : ∀ k, Chart (S.ToricModelIndex (σ := σ) k)) (s c : ℕ) (p : 0 < ε) {t : ℝ} (t0 : 0 < t) (l : t < ε * S.β / 128) : Rate ε t (S.form K R s c 1) := by
  choose π n r h using fun k => S.exists_cutoff K (R k) s c (y := ⟨_, level_mem_integers k .unity⟩) (periodic_nodes k _) (mul_one _) p
  refine ⟨stage π n * (S.form K R s c 1 - freeze 0 (S.form K R s c 1)), fun k z => ?_, ?_⟩
  · rw [← one_sub_mul, map_mul]; exact rank_right (r k) _
  have := S.β_pos
  filter_upwards [eventually_ge_atTop 4] with M four k y near
  rw [map_mul, Shape.evalAt_sub]
  refine (h k (agree_cyclotomic (isPrimitiveRoot_level k) ⟨_, level_mem_integers k y⟩)).trans ?_
  grw [show ‖((Polynomial.cyclotomic (ℓ ^ k) integers).eval ⟨_, level_mem_integers k y⟩).1‖ ≤ _ from
    (congrArg norm (Polynomial.cyclotomic.eval_apply _ _ integers.subtype)).ge.trans
      (norm_cyclotomic_circle (n := ⌈M / 2⌉₊) near (by linarith [Nat.ceil_lt_add_one (a := M / 2) (by positivity)]) k)]
  rw [← Real.rpow_neg_one, ← Real.rpow_mul_natCast (by simp), ← Real.rpow_mul (by simp)]
  exact Real.rpow_le_rpow_of_exponent_le one_lt.le (by push_cast; nlinarith [Nat.le_ceil (M / 2)])

theorem near {s : Problem (Form K)} {θ : ℕ → ℝ} {c : ℝ} (h : s.Solves ε κ θ Z) (real : Realisable Z) (c0 : 0 < c) (hb : ∀ k, Rate ε (2 * c) (s.cond k))
    (hc : ∀ m, Rate ε (2 * c) (s.read m)) :
    ∀ᶠ M in atTop, ∀ (P : Power K 𝒦) (F : Fibre P), F.OnCircle M → excMod (c * M) (P.diag (Z 0)) (generic F Z) ≤ 49 * s.error ε := by
  choose b rank deep using Sum.forall (p := fun a => Rate ε (2 * c) (Sum.elim s.cond s.read a)).2 ⟨hb, hc⟩
  filter_upwards [eventually_all.2 deep, (tendsto_id.const_mul_atTop c0).eventually_ge_atTop (2 * θ 0)] with M deep (le : _ ≤ c * M) P F circle
  have pos : 0 < c * M := by linarith [h.depth 0]
  obtain ⟨p, n, G, x, -, w⟩ := h.exists_witness 0
  let d := F.sample (small (h.depth 0))
  let u := power K (θ 0) * power K (θ 0) * power K (c * M)
  have o : u.1.On ∅ := ((on_power ..).mul (on_power ..)).mul (on_power ..)
  have this (a) : ∃ t, F.sample (b a) = d * d * F.sample (small pos) * t := by
    refine ⟨⟨fun i => u⁻¹ * (F.sample (b a)).1 i, fun i => norm_le_one_iff.1 ?_, (F.sample (b a)).2.2.imp fun S => .imp_right fun k i =>
      ((o.of_mul_eq_one u.mul_inv).mono S.empty_subset).mul (k i)⟩, Subtype.ext (funext fun i => (u.mul_inv_cancel_left _).symm)⟩
    have mul (t) (y : Bop K) := y.exists_on.elim fun S k => (on_power (K := K) ∅ t).norm_mul k.2 S.empty_disjoint
    have := deep a i.1 _ (circle.near i)
    rw [← u.mul_inv_cancel_left (evalAt _ _ _), Units.val_mul, Units.val_mul, mul_assoc, mul_assoc, mul, mul, mul] at this
    simp only [norm_power, ← mul_assoc _ _ (‖_‖), ← Real.rpow_add (one_pos.trans one_lt)] at this
    exact (mul_le_iff_le_one_right (Real.rpow_pos_of_pos (one_pos.trans one_lt) _)).1 (this.trans (Real.rpow_le_rpow_of_exponent_le one_lt.le (by linarith)))
  choose t eq using this
  have near (a) := rank_value F (.of_forall fun k z _ => rank a k z)
  simp only [map_sub F.value, show ∀ a, F.value (b a) = _ from fun a => congrArg (limOp P.V) (eq a), map_mul (limOp P.V)] at near
  let y := d * ∑ k, F.sample (G k) * t (.inl k)
  let z := F.sample (small pos) * y
  have inv := limOp_inverse (y := z) (I := ⟨fun i => (∑ n ∈ .range i.1, (-z) ^ n).1 i, fun i => Subtype.property (p := (· ∈ terms _ K)) _ |>.1 i,
    z.2.2.imp fun S => .imp_right fun k i => by simpa using Bop.On.sum fun n _ => (k i).neg.pow n⟩) (norm_power_lt (K := K) pos)
      (fun i => Zeros.mul_le' le_rfl (norm_term_le y i)) (by simp)
  obtain ⟨I, inv⟩ : ∃ I, limOp P.V I * (1 + limOp P.V z) = 1 := ⟨_, inv⟩
  simp only [z, y, map_mul (limOp P.V), _root_.map_sum (limOp P.V)] at inv
  have := (w F).2.lift (χ := F.value) (h.bijective F 0) (central_small ..) (central_small F pos) inv (h.le_kernel F) (near <| .inl ·) (near <| .inr ·)
  refine (excMod_triangle ..).trans ((add_le_add (le_of_eq ((excMod_eq_zero pos).2 ?_)) ((reducedExcess_le_excess ..).trans ((excess_triangle₄ ..).trans
    (add_le_add this ((excess_le_dist₂ ..).trans (real.dist_le F h.follows)))))).trans_eq (by ring))
  rw [← (w F).1]
  refine (lattice_le_sup_ball ?_).trans (sup_le_sup_right (span_le_iff.1 (span_lattice _).le) _)
  rw [sub_add_cancel_left, norm_neg]
  have int (a) : limOp P.V a ∈ aux _ ∅ := ⟨norm_limOp_le .., (Bop.exists_on _).elim fun _ k => k.2.mono (by simp)⟩
  exact Zeros.mul_le' (norm_limOp _ pos fun _ => (norm_power _).le) (sum_mem fun _ _ => mul_mem (sub_mem (mul_mem (int _) (int _))
    (mul_mem (mul_mem (int _) (int _)) (sum_mem fun _ _ => mul_mem (int _) (int _)))) (int _)).1

theorem exists_solves {S : Design (card Λ) ε} (h : FitsAt S pt a M Z κ low) : letI δ := (card Λ + 4) * (2 * S.δ)
    ∃ (cond : Λ → Form K) (read : Fin S.n → Form K) (θ : ℕ → ℝ), Problem.Solves ⟨cond, read⟩ δ κ θ Z ∧
      (∀ k, Rate δ (2 * S.depth) (cond k)) ∧ ∀ k, Rate δ (2 * S.depth) (read k) := by
  obtain ⟨T, cT, oM, h⟩ := h
  choose oZ B full count near deep using h
  have cB := Set.countable_iUnion fun j => (B j).sites.countable_toSet
  choose p op np idem range using fun k => exists_proj_off cB (On.mono (oM k) (Set.disjoint_iUnion_right.2 (full · |>.off)).subset_compl_right)
  choose U off cU oU using fun k => (op k).exists_countable
  have along (k) : Along (1 - p k) (M k) := ⟨((aux K _).sub_mem (one_mem _) ⟨np k, op k⟩).1, IsIdempotentElem.one_sub (idem k), fun {x} => by
    rw [← range, map_sub, Lin.Map.sub_apply, sub_eq_zero, Lin.Map.mem_image]
    exact ⟨fun ⟨y, _, e⟩ => e ▸ congr(val $((idem k).symm) y), fun e => ⟨x, trivial, e.symm⟩⟩⟩
  replace cT := cT.union (Set.countable_iUnion cU)
  replace full (j) : Full K (T ∪ ⋃ k, U k) (B j) :=
    ⟨(full j).off.union_left (Set.disjoint_iUnion_left.2 fun k => Set.disjoint_iUnion_right.1 (Set.subset_compl_iff_disjoint_right.1 (off k)) j), (full j).one⟩
  replace oZ (j) := On.mono (oZ j) (T.subset_union_left (t := ⋃ k, U k))
  choose R f using fun k => exists_full K (S.poly (σ := σ) k) (fun _ => inferInstance) cT
  choose g g' mg fill using fun k => S.exists_fill (f k) S.fill
  have δ0 := S.δ_pos
  have large {Λ : Type} [Fintype Λ] (l : Λ → Bop K) (M) : ∀ᶠ θ in atTop, loss θ l M ≤ S.δ := ((tendsto_test_atTop ..).const_sub _).eventually_le_const (by simpa)
  choose θ θ0 loss using fun j => ((eventually_gt_atTop 0).and ((large (fun k => S.cut K (ℓ ^ j) (B j) S.s (pt k)) M).and
    (large (Option.elim · (S.cut K (ℓ ^ j) (B j) S.η a) fun k => S.cut K (ℓ ^ j) (B j) S.s (pt k)) (Option.elim · ⊥ M)))).exists
  let s (e) : Problem (Form K) := ⟨fun k => .const _ (along k).norm_le * S.form K R S.s (pt k) e, fun m => stage (g · m) (mg · m |>.1.1) * S.form K R S.η a e⟩
  have solves {e : ℕ → ℕ} {n} (h : ∀ k j (ζ : Cl), IsPrimitiveRoot ζ (ℓ ^ (n + j)) → IsPrimitiveRoot (ζ ^ e k) (ℓ ^ j)) :
      (s e).Solves ((card Λ + 4) * (2 * S.δ)) κ (θ <| · + n) (Z <| · + n) := by
    refine ⟨by positivity, ⟨⟨0, Nat.pos_of_mul_pos_left (S.D_pos.trans_le S.fill)⟩⟩, fun _ => θ0 _, fun k => (S.steady R _ _ e).mul fun _ => (along k).norm_le,
      fun m => (S.steady R _ _ e).mul (mg · m |>.1.1), fun j => (eventually_ge_atTop (j + n)).mono fun k le ζ prim => ?_⟩
    replace prim := h k (k - (j + n)) ζ (by convert prim using 2; omega)
    obtain ⟨u, mu, v, mv, uv, match'⟩ := S.exists_matches cT (f k) (full (j + n)) prim (pow_sub_mul_pow _ le)
    replace match' (s c) : Matches _ (2 * S.δ) _ _ _ _ := let ⟨a, b, c⟩ := match' s c
      ⟨a.trans S.thin, b.imp fun _ => .imp_right S.thin.trans', c.imp fun _ => .imp_right S.thin.trans'⟩
    have mem (s c) : ordOp K (R k) (S.toric k s c (ζ ^ e k)) ∈ aux K _ := ⟨S.norm_toric _ _ _ (root_mem prim.1), (on_ordOp ..).mono (f k).off.subset_compl_left⟩
    rw [← count (j + n)]
    exact (lineReads along (θ0 _) (loss _).1 (loss _).2 (on_power ..) (norm_power _).le
      (by simpa only [Full.op_apply, map_cutMat, Shape.cut] using (full (j + n)).op_mem ⊥ fun i => cutMat _ _ (S.η * ℓ ^ (j + n) * block S.β i) a) (oZ _) (near _)).transfer (on_power ..) (oZ _)
      (fun k => .sub .one ((oU k).mono (Set.subset_union_of_subset_right (Set.subset_iUnion U k) T))) mu mv uv (fun _ => mem ..) (fun _ => match' ..) (mem ..) (match' ..)
      (mg k) (fill k)
  have r (s c) := rate (K := K) (ε := (card Λ + 4) * (2 * S.δ)) S.toShape R s c (by positivity) (mul_pos two_pos S.depth_pos)
    (by have := S.depth_pos; unfold Design.depth at *; linarith)
  exact ⟨_, _, θ, solves (e := 1) (n := 0) (by simp), fun k => (r ..).mul _ fun _ => (along k).norm_le, fun _ => (r ..).mul _ _⟩

end

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree
open SteinbergRankThree.Line.Stretch (marked)
variable [SteinbergRankThree.Datum] {O : Origin} {S : O.Stretch}

abbrev flowed (t : ℝ) (Y : O.L.Sub Unit) := O.codes.Θ.cover.act (Flow.line.real t) Y

abbrev values {𝒱} (𝔊 : GroundField S 𝒱) (Y : O.L.Sub Unit) (n : ℕ) : 𝔊.K.Sub Unit :=
  𝔊.leg O.codes.Θ.cover (O.codes.Θ.cover.act (Flow.line.real (Real.log ℓ) ^ n) Y)

variable (S) in
theorem exists_rate {X : Maass.Legs.Marked ℚ O.L} {a : ℕ} {s D Y} (h : IsStep X a s D Y) (top : X a = ⊤) {pt : X.support → ℕ} (hpt : ∀ b, pt b = b.1) {ε : ℝ}
    (p : 0 < ε) : ∃ c > 0, ∀ t, ∀ᶠ x : Σ 𝒱, GroundField S 𝒱 in keeping S, letI Z := values x.2 (flowed t Y)
      (∃ s : Problem (Form x.2.K), s.Follows ε Z) ∧ ∀ 𝒦, Realisable Z → ∀ᶠ M in atTop, ∀ (P : Power x.2.K 𝒦) (F : Fibre P), F.OnCircle M →
        excMod (c * Real.exp t * M) (P.diag (Z 0)) (generic F Z) ≤ 49 * ε := by
  obtain ⟨η, η0, design⟩ := exists_design (card X.support) p h.s_pos h.D_pos
  obtain ⟨γ, γ0, close⟩ := h.near (31 / η) (by positivity)
  obtain ⟨d, rfl, hδ, rfl, le, lo, hi⟩ := design γ γ0
  replace hi : d.D * d.β + (X.support.card + 1) * (d.η * d.β) < D + γ := by simpa only [Fintype.card_coe] using hi
  obtain ⟨H, fits⟩ := exists_fitsAt S top hpt
  refine ⟨d.depth, d.depth_pos, fun t => ?_⟩
  have z := Real.exp_pos t
  let b : Design (card X.support) ε := { d with β := Real.exp t * d.β, β_pos := mul_pos z d.β_pos }
  obtain ⟨_, -, fits⟩ := fits (D := Real.exp t * D) (Y := flowed t Y) b (by
      have := h.act (Flow.line.real t)
      rwa [show Flow.line.exp (Flow.line.real t) = Real.exp t by simp [Flow.exp], mul_left_comm] at this)
    (mul_pos z γ0) hδ η0 le (by simp only [b]; nlinarith) (by simp only [b]; nlinarith) fun q p =>
      (close S _ (mul_pos p z)).trans_eq' (by simp only [b]; congr 2 <;> ring)
  refine fits.mono fun x fits => ?_
  obtain ⟨c, r, θ, h, u, v⟩ := exists_solves fits
  have small : Problem.error ⟨c, r⟩ ((card X.support + 4) * (2 * b.δ)) ≤ ε := by simpa [Problem.error] using b.small
  refine ⟨⟨_, h.follows.mono small⟩, fun 𝒦 real => (near (𝒦 := 𝒦) h real b.depth_pos u v).mono fun M k P F circle => ?_⟩
  rw [show d.depth * Real.exp t = b.depth by simp only [Design.depth, b]; ring]
  exact (k P F circle).trans (by linarith)

def _root_.SteinbergForms.GroundField.HasProportionalRate {𝒱} (𝔊 : GroundField S 𝒱) : Prop := ∃ Y u, O.codes.Θ.field Y ∧ flowed u Y ≠ Y ∧ ∀ ε > 0, ∃ c > 0, ∀ t : ℚ,
  ∀ {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover O.codes.Θ Z} {φ 𝒦} (s : Sheet N (𝔊.leg N) φ 𝒦), Z.pos φ = Real.log ℓ → s.FromLines →
    ∀ᶠ M in atTop, ∀ (P : Power 𝔊.K 𝒦) (F : Fibre P), F.OnCircle M → excMod (c * Real.exp t * M) (P.diag (𝔊.leg N (flowed t Y))) (s.leg F (flowed t Y)) ≤ ε

variable (S) in
theorem keeping_swift : ∀ᶠ x : Σ 𝒱, GroundField S 𝒱 in keeping S, x.2.HasProportionalRate := by
  obtain ⟨X, a, G, _, A, top, nat, gen, step⟩ := Lines.exists_steps O
  choose pt hpt using fun b : X.support => nat b b.2
  obtain ⟨s, t, ne⟩ := O.codes.Θ.exists_ne
  obtain ⟨g, moves⟩ : ∃ g, flowed (t - s) (A g) ≠ A g := by
    by_contra! h
    have := PartialFieldEmb.ext_adjoin ((O.codes.Θ.cover.act (Flow.line.real (t - s))).restrict gen.le) (.refl _) (fun _ => O.codes.Θ.cover.act.const _) h
      (gen.ge (SubField.adjoin_self (constants _) O.codes.Θ.A s))
    exact ne (by simpa using this.symm.trans (O.codes.Θ.cover.act_theta (Flow.line.real (t - s)) s))
  obtain ⟨_, _, step⟩ := step g
  choose c c0 h using fun n : ℕ => exists_rate S step top hpt n.one_div_pos_of_nat
  filter_upwards [eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun t : ℚ => h n t] with x h
  refine ⟨_, _, step.mem, moves, fun ε p => ?_⟩
  obtain ⟨r, l⟩ := exists_nat_one_div_lt (show 0 < ε / 49 by positivity)
  refine ⟨c r, c0 r, fun t Z N φ 𝒦 s pos lines => ?_⟩
  have real : Realisable (values x.2 (flowed t (A g))) := fun ε p => let ⟨r, l⟩ := exists_nat_one_div_lt p; (h r t).1.imp fun _ k => k.mono l.le
  have m : O.codes.Θ.field (flowed t (A g)) := O.codes.Θ.cover.act.mem _ step.mem
  have k := (h r t).2 𝒦 real
  generalize flowed t (A g) = Y at m k real
  have e : values x.2 Y = fun n => x.2.leg N (N.act (φ ^ n) Y) := funext fun n => by
    rw [values, O.codes.Θ.cover.apply_eq N.toAbove (u' := φ ^ n) (by simp [pos]) m, x.2.leg_theta O.codes.Θ.cover N (N.apply_mem _ m)]
  rw [e] at k real
  filter_upwards [k] with M k P F circle
  have := k P F circle
  rw [pow_zero, N.act.one_apply (N.le m), ← leg_eq lines m real] at this; linarith

end SteinbergForms.Sheets.HasProportionalRate
