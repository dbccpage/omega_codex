import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.GlobalTestSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.GlobalClass
import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.Node

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space NumberField Fibres Filter Topology
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph step IsGauss)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Infinity.True.Finite (on)
open GaussianFoundations.Ideles (Place)
open MvPolynomial (X)
open FormsAsCovers.Near.Cross FormsAsCovers.Tests.Hecke
open MvPolynomial (supported rename)

theorem patch_signed {P Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} {π : Patch Y k Λ} {w : Weight Λ} {B u μ e : P → ℝ} {Θ} (three : 3 ≤ k)
    (h : ∀ i j, Θ - π.theta i j ∈ Y.null (e - π.a i ⊔ π.b j)) (dB : B ∈ Y.Div) (nB : 0 ≤ B) (du : u ∈ Y.small .univ B) (dμ : μ ∈ Y.small .univ B) (de : e ∈ Y.Div)
    (low : e ≤ π.e) (b : |μ| ≤ e) (l : ∀ p, 0 < π.e p → w (π.label p) ≠ 0 → |u p - μ p| ≤ π.main p) :
    ∀ᶠ T in Y.rich, ∀ ⦃a χ t⦄, T.IsTest (T.LiesOn B) a χ → π.IsFar T w B χ t → ∀ F : T.Formal B, F.signed (weigh π.label w μ) (T.op Θ χ) = F.signed u t := by
  have ne := le_inf ((abs_nonneg μ).trans b) nB
  let ρ := clip π (inf_div de dB) ne
  have bB : Below ρ.e B := .of_le ρ.isLabel.nonneg (inf_le_right.trans inf_le_right)
  have bμ : Below μ ρ.e := let ⟨c, n, l⟩ := (mem_small.1 dμ).2; ⟨c + 1, by positivity, fun p => by
    have x : |μ p| ≤ e p := b p; have : 0 ≤ B p := nB p
    change _ ≤ _ * min (π.e p) (min (e p) (B p))
    rw [min_eq_right (inf_le_left.trans (low p)), mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (by nlinarith [abs_nonneg (μ p)]) (by linarith [l p])⟩
  have dp := sup_div (mem_small.1 dμ).1 (zero_mem _)
  obtain ⟨A, a⟩ := ρ.exists_split dp le_sup_right (bμ.mono fun p => by simp only [Pi.sup_apply, Pi.zero_apply]; grind)
  obtain ⟨C, c⟩ := ρ.exists_split (sub_mem dp (mem_small.1 dμ).1) (sub_nonneg.2 le_sup_left) (bμ.mono fun p => by simp only [Pi.sup_apply, Pi.sub_apply, Pi.zero_apply]; grind)
  obtain ⟨G, div, below, sum⟩ : ∃ G : _ × _ → P → ℝ, (∀ x, G x ∈ Y.Div) ∧ (∀ x, Below (G x) (ρ.piece x.1 x.2)) ∧ ∑ x, G x = μ :=
    ⟨A - C, fun x => sub_mem (a.div x) (c.div x), fun x => (a.below x).add (v := -C x) ((c.below x).mono (by simp)), by simp [a.sum, c.sum]⟩
  have bG (x) : Below (G x) ρ.e := (below x).trans (.of_le (ρ.piece_nonneg _ _) (ρ.piece_le _ _))
  have sG (x) := mem_small.2 ⟨div x, (bG x).trans bB⟩
  have sw (x) : weigh π.label w (G x) ∈ _ := mem_small.2 ⟨ρ.isLabel.weigh_div w (div x) (bG x), ρ.weigh_below w (bG x) ((bG x).trans bB)⟩
  have null (i j) : Θ - ρ.form 1 i j ∈ Y.null (ρ.piece i j) := by
    have one : π.form 1 i j = π.theta i j := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' π.two_le
      rw [Patch.theta, geom_succ, Patch.form]; unfold weigh; simp only [Weight.one_apply, one_mul, Nat.add_sub_cancel, Nat.add_one_sub_one]; ring
    refine sub_add_sub_cancel Θ (π.form 1 i j) _ ▸ add_mem (one ▸ null_mono (h i j) fun p q => ?_) (clip_piece_le_and_form_sub_mem_null π _ ne 1 i j).2
    simp only [Patch.piece, ρ, clip, Pi.sub_apply, Pi.sup_apply, Pi.inf_apply] at q ⊢
    have : min (e p) (B p) ≤ e p := min_le_left ..
    generalize min (e p) (B p) = x at q this; clear * - q this; grind (splits := 30)
  have r := sub_mem du dμ
  have on {i j ζ} (h : ζ ∈ Y.null (ρ.piece i j)) := eventually_null h (ρ.piece_div i j)
  filter_upwards [eventually_signed_sum (S := B) .univ (fun x _ => sG x) r, eventually_signed_sum (S := B) .univ (fun x _ => sw x) (zero_mem _), eventually_small r,
    π.vanishes (w := w) (D := |u - μ|) dB (sup_div r.1 (neg_mem r.1)) zero_le_one fun p _ => by simpa using l p,
    eventually_all.2 fun x => (smul_rel_eq.1 (ρ.move_rel_form w dB bB (mem_small.2 ⟨div x, bG x⟩) three 1 x.1 x.2)).and <| (eventually_small (sG x)).and <|
      (eventually_small (sw x)).and <| (on (null x.1 x.2)).and (on (clip_piece_le_and_form_sub_mem_null π _ ne w x.1 x.2).2)] with T s s' small zero each a χ t test far F
  have f := F.in_self; have q := thick_liesOn (T := T) B
  replace s := s F f t far.1; replace s' := s' F f _ (q.additive_op test.1 Θ)
  rw [sum, add_sub_cancel, f.signed_congr (s := 0) q small (zero a χ t (test.mono fun _ m => m.mono fun _ _ => inf_le_left) far), map_zero] at s
  rw [show ∑ x, weigh π.label w (G x) + 0 = weigh π.label w μ by ext; simp [weigh, ← sum, Finset.mul_sum], show F.signed 0 = 0 by simp [Formal.signed],
    LinearMap.zero_apply] at s'
  refine s'.trans (.trans (congrArg (· + (0 : ℝ)) (Finset.sum_congr rfl fun x _ => ?_)) s.symm)
  obtain ⟨move, x₁, x₂, n₁, n₂⟩ := each x
  have test' := test.mono (Q' := T.LiesOn (ρ.piece x.1 x.2)) fun _ m => m.mono fun p _ => (ρ.piece_le _ _ p).trans (inf_le_right.trans inf_le_right)
  refine (f.signed_congr q x₂ fun N _ m => ?_).trans ((move F f a χ test).trans (f.signed_congr q x₁ fun N k m => ?_))
  · simpa [sub_eq_zero] using n₁ test' (m.of_isBelow ((ρ.weigh_below w (bG x) (below x)).mono fun _ => (abs_abs _).le))
  replace m := m.of_isBelow ((below x).mono fun _ => (abs_abs _).le)
  rw [far.cycle k (m.mono (clip_piece_le_and_form_sub_mem_null π _ ne w x.1 x.2).1), mul_one, eq_comm]
  simpa [sub_eq_zero] using n₂ test' m

theorem hasSum_signed {P ι : Type} {T : Sheaves P} {z} (F : T.Formal z) {t : ι → T.Ob → ℝ} {s} (h : ∀ M, T.LiesOn z M → HasSum (t · M) (s M)) {u} (m : T.Small z u) :
    HasSum (fun i => F.signed u (t i)) (F.signed u s) :=
  ((thick_liesOn z).hasSum_act h _ (F.in_self m.pos.1 m.pos.2)).sub ((thick_liesOn z).hasSum_act h _ (F.in_self m.neg.1 m.neg.2))

theorem close_le {P : Type} {D W : P → ℝ} (pos : 0 ≤ D) (le : D ≤ W ⊔ 0) {e : ℝ} (p) (l : 0 ≤ e) : |min (D p) e| ≤ e ∧ |D p - min (D p) e| ≤ max (W p - e) 0 := by
  have : 0 ≤ D p ∧ D p ≤ max (W p) 0 := ⟨pos p, le p⟩; clear * - this l; grind

variable {n N d : ℕ} {P : Type} [Divisors P] {Ω : Set P} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n] [NeZero d]
  {f F F' : Lattices n N → ℝ} {σ σ' : ℝ} {W W' D Z : P → ℝ} (three : 3 ≤ frank n)
include three

theorem carries_signed {c τ} {C : Chart N Ω c τ} {e v Θ S u μ} (h : C.Carries W e v Θ f) (smooth : IsSmooth f) (dμ : μ ∈ (space Ω).small .univ S) (le : |μ| ≤ on Ω e)
    (fib : IsFibre N c τ S) (B : ChartNet N Ω c τ) (near : f.support ⊆ {z | |spot z - σ| ≤ 1 / 4}) (du : u ∈ (space Ω).small .univ S) (close : ∀ p, |u p - μ p| ≤ max (W p - e p) 0) :
    ∀ᶠ T in (space Ω).rich, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn S) a χ → ∀ ζ (F : T.Formal S),
      F.signed (on Ω v * μ) (T.op (Θ.rename (on Ω)) (T.op ζ χ)) = F.signed u (T.op ζ (B.net.test T f S χ)) := by
  obtain ⟨⟨_, adm⟩, ξ, dξ, η, dη, dvd, flat⟩ := And.intro (admits_atlas fib σ) h.form
  have null i j : Θ.rename (on Ω) - C.patch.theta i j ∈ (space Ω).null (on Ω e - C.patch.a i ⊔ C.patch.b j) := by
    have x := cls_flat (D := on Ω e - C.patch.a i ⊔ C.patch.b j) ((flat i).1.mono fun _ q => (max_lt_iff.1 (sub_pos.1 q.out)).1) (sub_mem dξ (C.patch.left.div i))
    have y := cls_flat (D := on Ω e - C.patch.a i ⊔ C.patch.b j) ((flat j).2.mono fun _ q => (max_lt_iff.1 (sub_pos.1 q.out)).2) (sub_mem dη (C.patch.right.div j))
    rw [cls_sub dξ (C.patch.left.div i), sub_eq_zero] at x; rw [cls_sub dη (C.patch.right.div j), sub_eq_zero] at y
    rw [← toChow_eq, toChow_eq.2 (Ideal.mem_of_dvd _ dvd (cls_eq_zero.1 cls_zero))]
    simp only [FormsAsCovers.Near.theta, Patch.theta, geom, map_sum, map_mul, map_pow, map_neg, mk_X, x, y]
  obtain ⟨w, -, same, eq⟩ := h.exists_weight smooth
  filter_upwards [B.net.isFar_test (i := C) adm smooth.mem near h.core, patch_signed (w := w) three null fib.div fib.nonneg du dμ h.div (fun p => (h.mem p).2) le
    fun p q ne => (close p).trans (h.cover p q (((Atlas.weight_eq (i := C) smooth.mem q).symm.trans (same p q)).trans_ne ne))] with T far k a χ t ζ
  exact (eq μ le).2 ▸ k ((thick_liesOn S).exists_op t ζ).choose_spec (isFar_act ((far a χ t).congr same) _)

variable {pr pr' : P → Pair n}

section

variable {a a' : ℕ → ℝ} {e e' v v' : ℕ → P → ℝ} {Θ Θ' : ℕ → Tests.Poly P} (h : AreCycles pr W a e v Θ F σ) (z : IsSpecial Z N pr) (w : IsRapid F σ)
  (div : D ∈ (whole P).Div) (pos : 0 ≤ D) (le : D ≤ W ⊔ 0) (below : Below D Z)
include h z w div pos le below

theorem hasSum_signedRes_cycles (mem : ∀ i, v i * (D ⊓ e i) ∈ (whole P).small .univ Z ∧ Θ i ∈ supported ℝ (whole P).Div) : ∀ᶠ T in theories P d, ∀ ⦃b χ⦄, T.IsTest (T.LiesOn Z) b χ →
    ∀ M, HasSum (fun i => a i * signedRestriction T (v i * (D ⊓ e i)) (T.op (Θ i) χ) M) (T.res D (test pr T F Z χ) M) := of_pads z.1 (isInside_node z.1) <| by
  obtain ⟨g, s, k⟩ := h
  choose C k using k _ rfl
  have B := ChartNet.of z.charts
  obtain ⟨⟨_, adm⟩, _, _, bdd⟩ := And.intro (admits_atlas z.fibre σ) B.bounded
  have c i (p : sharp pr) := close_le pos le p ((k i).mem p).1
  have sD := mem_small.2 ⟨on_div (Ω := sharp pr) div, below_on below⟩
  filter_upwards [z.test_eq_net_test rfl B w, eventually_inner_of_rich (s.hasSum w.1 z.fibre B), inner_res div pos below, eventually_inner_of_rich (eventually_small sD),
    eventually_inner_of_rich (B.net.isTest bdd adm z.2.convexOn (B.rapid w)), eventually_countable_forall.2 fun i => (inner_whole_op (mem i).2).and <|
      (inner_signedRes_eq_signed (mem i).1.1 (mem_small.1 (mem i).1).2).and <| eventually_inner_of_rich <| carries_signed three (k i) (s.1 i)
        (mem_small.2 ⟨inf_div sD.1 (k i).div, (Below.of_le (u := on (sharp pr) (D ⊓ e i)) (fun p => le_min (pos p) ((k i).mem p).1) fun _ => min_le_left ..).trans (below_on below)⟩)
          (c i · |>.1) z.fibre B (s.2 i) sD (c i · |>.2)] with I same ⟨_, _, sum⟩ res small ⟨_, bound⟩ k pads b χ t M
  obtain ⟨E, cones⟩ := pads.completes M
  have t' := I.isTest_iff.2 t
  have eq : test pr I.S F Z χ ∘ I.ι = _ := funext (same t)
  rw [res pads cones (I.additive_iff.1 (eq ▸ (bound _ _ t').2.1)), eq]
  refine (hasSum_signed E (t := fun i => a i • _) (sum t').2 small).congr_fun fun i => ?_
  have e := (k i).2.2 t' 1 E
  simp only [map_one, Module.End.one_apply] at e
  rw [(k i).2.1 pads cones ((thick_liesOn Z).additive_op t.1 _), map_smul, ← e, ← funext ((k i).1 t.1)]; rfl

theorem hasSum_signedRes_cycles_mul (h' : AreCycles pr' W' a' e' v' Θ' F' σ') (z' : IsSpecial Z N pr') (w' : IsRapid F' σ') (le' : D ≤ W' ⊔ 0) (same : sharp pr = sharp pr')
    (mem : ∀ i j, v i * v' j * (D ⊓ (e i ⊓ e' j)) ∈ (whole P).small .univ Z ∧ Θ i * Θ' j ∈ supported ℝ (whole P).Div) :
    ∀ᶠ T in theories P d, ∀ ⦃b χ⦄, T.IsTest (T.LiesOn Z) b χ → ∀ M,
      HasSum (fun x : ℕ × ℕ => a x.1 * a' x.2 * signedRestriction T (v x.1 * v' x.2 * (D ⊓ (e x.1 ⊓ e' x.2))) (T.op (Θ x.1 * Θ' x.2) χ) M)
        (T.res D (test pr' T F' Z (test pr T F Z χ)) M) := of_pads z.1 (isInside_node z.1) <| by
  obtain ⟨⟨g, s, k⟩, g', s', k'⟩ := And.intro h h'
  choose C k using k _ rfl
  choose C' k' using k' _ same
  have fib : IsFibre N (fun p => (pr' p).chain) (fun p => graph (pr' p).det) (on (sharp pr) Z) := by rw [same]; exact z'.fibre
  have B := ChartNet.of z.charts; have B' := ChartNet.of fib.charts
  obtain ⟨⟨_, adm⟩, _, _, bdd⟩ := And.intro (admits_atlas fib σ') B'.bounded
  have c j (p : sharp pr) := close_le pos le' p ((k' j).mem p).1
  have dD := on_div (Ω := sharp pr) div
  have sm {u : sharp pr → ℝ} (m : u ∈ (space _).Div) (l : ∀ p, |u p| ≤ D p) := mem_small.2 ⟨m, (below_on below).mono fun p => (l p).trans (le_abs_self _)⟩
  have sD := sm dD fun p => (abs_of_nonneg (pos p)).le
  have low j (p : sharp pr) : |min (D p) (e' j p)| ≤ D p := (abs_of_nonneg (le_min (pos p) ((k' j).mem p).1)).trans_le (min_le_left ..)
  have facts i j (p : sharp pr) : let m := min (D p) (min (e i p) (e' j p)); |m| ≤ e i p ∧ |m| ≤ e' j p ∧ |m| ≤ D p ∧ |min (D p) (e' j p) - m| ≤ max (W p - e i p) 0 := by
    have : 0 ≤ D p ∧ D p ≤ max (W p) 0 ∧ _ := ⟨pos p, le p, And.intro ((k i).mem p).1 ((k' j).mem p).1⟩
    generalize D p = D, W p = W, e i p = x, e' j p = y at this; clear * - this; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind (splits := 30)
  have small j (p : sharp pr) {x y} (l : |x| ≤ y) : |v' j p * x| ≤ y := by grw [abs_mul, (k' j).abs_le, one_mul, l]
  have first i j := carries_signed three (k i) (s.1 i) (sm ((k' j).mul_div (s'.1 j) (inf_div dD (inf_div (k i).div (k' j).div)) (facts i j · |>.2.1))
    fun p => small j p (facts i j p).2.2.1) (fun p => small j p (facts i j p).1) z.fibre B (s.2 i)
    (sm ((k' j).mul_div (s'.1 j) (inf_div dD (k' j).div) (c j · |>.1)) fun p => small j p (low j p)) fun p => (congrArg _ (mul_sub ..).symm).trans_le (small j p (facts i j p).2.2.2)
  filter_upwards [z.test_eq_net_test rfl B w, z'.test_eq_net_test same B' w', eventually_inner_of_rich (s.hasSum w.1 z.fibre B), eventually_inner_of_rich (s'.hasSum w'.1 fib B'),
    eventually_inner_of_rich (B'.net.isTest bdd adm fib.convexOn (B'.rapid w')), eventually_inner_of_rich (B'.net.linear_chi bdd adm fib.convexOn (B'.rapid w')), inner_res div pos below,
    eventually_inner_of_rich (eventually_small sD), eventually_countable_forall.2 fun x : ℕ × ℕ => (inner_whole_op (mem x.1 x.2).2).and <|
      (inner_signedRes_eq_signed (mem x.1 x.2).1.1 (mem_small.1 (mem x.1 x.2).1).2).and (eventually_inner_of_rich (first x.1 x.2)),
    eventually_countable_forall.2 fun j => eventually_inner_of_rich (carries_signed three (k' j) (s'.1 j) (sm (inf_div dD (k' j).div) (low j)) (c j · |>.1) fib B' (s'.2 j) sD (c j · |>.2))]
    with I eq eq' ⟨E, sE, sum⟩ ⟨E', sE', sum'⟩ ⟨A, bound⟩ linear res small first second pads b χ t M
  obtain ⟨G, cones⟩ := pads.completes M
  replace eq : test pr I.S F Z χ ∘ I.ι = _ := funext (eq t)
  have t₀ := I.isTest_iff.2 t
  obtain ⟨tests, sum⟩ := sum t₀
  have total : (fun M => ∑' i, (a i • B.net.test I.T (g i) (on _ Z) (χ ∘ I.ι)) M) = _ := funext fun M => (sum M (I.liesOn M)).tsum_eq
  have t₁ := total ▸ (Objects.IsTest.tsum tests (sE.mul_right b)).2
  replace eq' : test pr' I.S F' Z (test pr I.S F Z χ) ∘ I.ι = _ := funext (eq' (I.isTest_iff.1 (eq ▸ t₁)))
  rw [eq] at eq'
  rw [res pads cones (I.additive_iff.1 (eq' ▸ (bound _ _ t₁).2.1)), eq']
  refine (hasSum_signed G (t := fun x : ℕ × ℕ => a' x.2 • B'.net.test I.T (g' x.2) (on _ Z) (a x.1 • B.net.test I.T (g x.1) (on _ Z) (χ ∘ I.ι)))
    (fun M o => ?_) small).congr_fun fun x => ?_
  · have all := Summable.of_norm_bounded (g := fun x : ℕ × ℕ => E x.1 * E' x.2 * (b * I.T.mass M)) ((summable_mul_of_summable_norm sE.norm sE'.norm).mul_right _)
      fun x : ℕ × ℕ => (Real.norm_eq_abs _).trans_le ((((sum' (tests x.1)).1 x.2).le o).trans_eq (c := E x.1 * E' x.2 * (b * I.T.mass M)) (by ring))
    exact (all.hasSum.prod_fiberwise fun i => (sum' (tests i)).2 M o).unique (total ▸ hasSum_map_tsum_of_bounded_linear (Φ := (B'.net.test I.T F' (on _ Z) · M)) (E := A * I.T.mass M)
      (fun a χ t => ((bound a χ t).2.le o).trans_eq (by ring)) (fun a a' χ χ' t t' => by simpa using linear a a' χ χ' 1 1 t t' M o) tests (sE.mul_right b)) ▸ all.hasSum
  have e := second x.2 (tests x.1) 1 G
  simp only [map_one, Module.End.one_apply] at e
  rw [(first x).2.1 pads cones ((thick_liesOn Z).additive_op t.1 _), map_smul, ← e, map_smul, map_smul, mul_comm (a x.1), mul_assoc (a' x.2),
    show I.S.op _ χ ∘ I.ι = _ from funext ((first x).1 t.1), map_mul (rename _), op_mul, mul_assoc (v x.1)]
  exact congrArg (_ * ·) (congrArg (_ * ·) ((first x).2.2 t₀ _ G))

end

omit three [NeZero N] [NeZero n] in
theorem signedRes_first_eq_zero {t : Exact.Term P} (z : IsNode (sharp pr) Z) (below : Below D Z) (pos : 0 ≤ D) (nn : 0 ≤ t.e) (zero : ∀ p ∈ sharp pr, t.e p ≤ 0) (T) : signedRestriction T (t.first D) = 0 := by
  obtain ⟨c, -, l⟩ := below
  have : D ⊓ t.e = 0 := (le_inf pos nn).antisymm' fun p => (em _).elim (inf_le_of_right_le <| zero p ·) fun m =>
    inf_le_of_left_le (le_of_abs_le ((l p).trans_eq (mul_eq_zero_of_right _ ((isInside_node z).zero p m))))
  simp [Exact.Term.first, this, signedRestriction]

variable {ζ ξ : Exact.Class P} (h : Fibres.Extends pr W ζ F σ) (z : IsSpecial Z N pr) (w : IsShort F σ)
include h z w

theorem computes : Computes d W Z ζ fun T => test pr T F Z := by
  intro D div pos le
  have valid := (h.exists_sum z.1).1
  have finite := h.tendsto (d := d) z w z.1 div pos (.of_le (le_inf z.1.nonneg pos) inf_le_left) le
  obtain ⟨a, t, s, each, cycles, terms⟩ := h
  filter_upwards [finite, eventually_theories_of_rich (degree_eq valid div pos), eventually_imp_distrib_left.2 fun b =>
    hasSum_signedRes_cycles three cycles z w.isRapid div pos le b fun i => ⟨first_small (each i).1 div pos b, (each i).1.mem⟩] with T finite eq sum r χ test M k
  obtain k | b := k
  · exact (finite test test M k).congr fun j => (eq (thick_liesOn Z) test.1 k j).symm
  refine ((sum b test M).comp (tendsto_atTop.2 fun u => u.eventually_all.2 fun i _ => (each i).2)).congr fun j => ?_
  obtain ⟨r, off, e⟩ := terms j
  rw [degree_apply, e, Multiset.map_add, Multiset.sum_add, Multiset.map_congr (s := r) (g := fun _ => 0) rfl fun t m => by
    simp [signedRes_first_eq_zero z.1 b pos (off t m).1.nonneg fun p k => ((off t m).2 p k).le]]
  simp only [Multiset.sum_map_zero, add_zero, Multiset.map_map]
  exact Finset.sum_congr rfl fun i _ => show _ = signedRestriction T ((t i).first D) (T.op (a i • (t i).Θ) χ) M by simp [Exact.Term.first]

theorem computes_mul (h' : Fibres.Extends pr' W ξ F' σ') (z' : IsSpecial Z N pr') (w' : IsShort F' σ') (same : sharp pr = sharp pr') :
    Computes d W Z (ζ * ξ) fun T χ => test pr T F Z (test pr' T F' Z χ) := by
  intro D div pos le
  have valid := (h.exists_sum z.1).1.mul (h'.exists_sum z'.1).1
  have finite := h.tendsto_mul (d := d) z w z.1 div pos (.of_le (le_inf z.1.nonneg pos) inf_le_left) le h' z' w' le same
  obtain ⟨⟨a, t, s, each, cycles, terms⟩, a', t', s', each', cycles', terms'⟩ := And.intro h h'
  have first (i j) : (t j * t' i).first D = (t' i).f * (t j).f * (D ⊓ ((t' i).e ⊓ (t j).e)) := congr($(mul_comm ..) * (D ⊓ $(inf_comm ..)))
  filter_upwards [finite, eventually_theories_of_rich (degree_eq valid div pos), eventually_imp_distrib_left.2 fun b => hasSum_signedRes_cycles_mul three cycles' z' w'.isRapid div pos le b cycles z w.isRapid
    le same.symm fun i j => ⟨first i j ▸ first_small ((each j).1.mul (each' i).1) div pos b, mul_mem (each' i).1.mem (each j).1.mem⟩] with T finite eq sum r χ test M k
  obtain k | b := k
  · exact (finite test test M k).congr fun j => (eq (thick_liesOn Z) test.1 k j).symm
  refine ((sum b test M).comp (f := fun j => s' j ×ˢ s j) (tendsto_atTop.2 fun u => u.eventually_all.2 fun i _ =>
    ((each' i.1).2.and (each i.2).2).mono fun _ => Finset.mem_product.2)).congr fun j => ?_
  obtain ⟨⟨r, off, e⟩, r', off', e'⟩ := And.intro (terms j) (terms' j)
  simp only [degree_apply, Exact.Class.mul_terms, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def]
  rw [e, Multiset.map_add, Multiset.sum_add, Multiset.map_congr (s := r) (g := fun _ => 0) rfl fun t m => Multiset.sum_eq_zero <| Multiset.forall_mem_map_iff.2 fun u k => by
    simp [signedRes_first_eq_zero (t := t * u) z.1 b pos (le_inf (off t m).1.nonneg ((h'.exists_sum z'.1).1 j u k).nonneg) fun p k => inf_le_of_left_le ((off t m).2 p k).le]]
  simp only [Multiset.sum_map_zero, add_zero, Multiset.map_map, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp, e', Multiset.map_add, Multiset.sum_add, Multiset.map_congr (s := r') (g := fun _ => 0) rfl fun u m => by
    simp [signedRes_first_eq_zero (t := a i • t i * u) z'.1 b pos (le_inf (each i).1.nonneg (off' u m).1.nonneg) fun p k => inf_le_of_right_le ((off' u m).2 p k).le]]
  simp only [Multiset.sum_map_zero, add_zero, Multiset.map_map]
  refine Finset.sum_congr rfl fun k _ => show _ = signedRestriction T ((t i * t' k).first D) (T.op (a i • (t i).Θ * a' k • (t' k).Θ) χ) M from ?_
  rw [mul_comm (a i • _), smul_mul_smul_comm, first]; simp only [map_smul, LinearMap.smul_apply]; rfl

end FormsAsCovers.Summit.Near
