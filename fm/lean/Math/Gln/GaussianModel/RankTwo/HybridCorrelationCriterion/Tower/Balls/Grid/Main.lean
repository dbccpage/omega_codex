import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Grid.Product
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Grid.CommonDivisor
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.BallMass

namespace RankTwoForms.Hybrid.Grid
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology SubsystemClass Nagata
open Cyc (deg Moving)
variable {A L : Multi} {n k : ℕ} {O : Origins A} {u : ℕ → ℕ} {s : Finset (Fin n)} {B : Ball} {X : ℕ → SubsystemClass (MultiSurfaceFunctions n A.k)}

theorem whole_cube (i) : (cube O u s B i).whole = (O.ham s B (u i)).whole := by
  induction s using Finset.cons_induction with
  | empty => simp [cube, Origins.ham, SubsystemClass.zero_def, Sys.one_def]
  | cons j s _ ih =>
    rw [cube, Finset.sum_cons, Pi.add_apply, whole_add, ← cube, ih]
    simp only [Origins.ham, whole_among, Finset.cons_val, Multiset.map_cons, Multiset.nsmul_cons]; simp

theorem hamming_pow_le (m l : ℕ) : O.ham s B m ^ l ≤ O.ham s B (l * m) := by
  induction l with
  | zero => simp [Origins.ham]
  | succ l ih =>
    grw [pow_succ, ih]
    unfold Origins.ham
    grw [among_mul_le, ← add_smul, ← add_one_mul]
    exact among_anti _ ((congrArg _ (by push_cast; ring)).trans_le (Nat.ceil_add_le ..))

theorem nonpos_of_pow {x y : ℝ} (h : ∀ q : ℕ, 0 < q → (q : ℝ) ^ (k + 1) * x ≤ q ^ k * y) : x ≤ 0 :=
  ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat y) <| (eventually_gt_atTop 0).mono fun q p =>
    (le_div_iff₀' (by positivity)).2 (le_of_mul_le_mul_left (by simpa only [pow_succ, mul_assoc] using h q p) (by positivity : (0 : ℝ) < q ^ k))

variable [NeZero n] (h : O.Small B) (ne : s.Nonempty) (pos : ∀ i, 0 < u i) (top : Tendsto u 𝒩 atTop)

local notation "𝓖" => Multi.scaled (Multi.gen A n) u n
local notation "ι" => Multi.diag A (Fun.tuples n)

include pos top

theorem nef_whole : (O.whole u s B).Nef := .sum fun _ _ => (steady_pullback pos top (Surf.nef_cls _)).nef

include h

theorem isIdeal_single (j : Fin n) : IsIdeal 𝓖 fun i => O.ham {j} B (u i) := by simpa using h.isIdeal_hamming₂ (Finset.singleton_nonempty j) pos top one_pos

theorem cls_cube : (NS.cls 𝓖 fun i => (cube O u s B i).whole) = (ι).ns (O.whole u s B) := by
  unfold cube Origins.whole
  induction s using Finset.cons_induction with
  | empty => simpa [SubsystemClass.zero_def] using show NS.cls 𝓖 (fun _ => sys ⊤ ⊥) = _ from congrArg NS.mk Varieties.cls_one
  | cons j s _ ih =>
    have x := (O.of j).fixed_prod B.members
    simp only [Finset.sum_cons, Pi.add_apply, whole_add, map_add]
    rw [NS.cls_fun_mul (isIdeal_single h pos top j).whole (isPart_sum (isIdeal_single h pos top) s).2, ih, pullback_cls pos x,
      Hom.numericalMap_cls _ (rational_line (fixed_value x) u)]
    congr! 3 with i
    obtain ⟨N, D, e⟩ := ((O.of j).prod B.members).exists_rep
    simp only [O.hamming_singleton, SitedFieldEmbedding.whole_subsystemMap, Origin.whole_hamming₃, map_pow, ← e, SitedFieldEmbedding.sysMap_sys, MultiSurfaceFunctions.map_value]; rfl

include ne

theorem isIdeal_cube : IsIdeal 𝓖 (cube O u s B) := (isIdeal_sum (isIdeal_single h pos top) ne.choose_spec).1

theorem nef_cube : ((ι).ns (O.whole u s B) - divisor 𝓖 (cube O u s B)).Nef := by
  simp [(isIdeal_cube h ne pos top).divisor_eq, cls_cube h pos top]

theorem common_mul (z : (A.gen n).Hom L) {Y} (y : IsPart 𝓖 Y) : letI c := z.ns (divisor 𝓖 (cube O u s B + Y))
    0 ≤ c ∧ c.cyc * (z.ns ((ι).ns (O.whole u s B))).cyc = 0 := by
  classical
  have p := (isIdeal_cube h ne pos top).1.add y
  have c := carries (u := u) (n := n) z
  have nonneg := c.divisor p ▸ divisor_nonneg (c.isPart p)
  simp only [Origins.whole, map_sum, NS.coe_sum, Finset.mul_sum]
  refine ⟨nonneg, Finset.sum_eq_zero fun j m => mul_eq_zero_of_le nonneg ?_ (z.nef_neronSeveri (Hom.nef_neronSeveri _ (steady_pullback pos top (Surf.nef_cls _)).nef))
    (h.ball_mul_pullback (Finset.singleton_nonempty j) pos top z (Finset.mem_singleton_self j) (Surf.nef_cls _))⟩
  have k := isIdeal_single (n := n) h pos top
  rw [← c.divisor p, Origins.ball, ← c.divisor (k j).1, cube, ← Finset.add_sum_erase _ _ m, add_assoc]
  simpa only [Pi.add_def, SitedFieldEmbedding.subsystemMap_add] using divisor_add_le (c.isIdeal (k j)) (c.isPart ((isPart_sum k (s.erase j)).add y))

theorem deg_nonpos (x : IsIdeal (A.scaled u n) X) {R : NS (A.scaled u n)} (r : R.Nef) (e : 2 * s.card = k + 2) :
    letI m := divisor 𝓖 (cube O u s B); letI y := ((ι).ns (O.whole u s B) - m).cyc; letI w := ∏ j ∈ sᶜ, (A.gen n).pt u j
    deg 𝓖 (divisor 𝓖 (cube O u s B + parts ι X) * y ^ (k + 1) * w) ≤ 0 ∧ deg 𝓖 (m * y ^ k * ((ι).ns R * w)) ≤ 0 := by
  obtain ⟨C, grid⟩ := exists_nodes h ne pos top
  refine (forall₂_and.1 fun q q0 => ?_).imp
    (nonpos_of_pow (k := k + 1) (y := C ^ (k + 1) * deg _ ((NS.cls (A.scaled u n) fun i => (X i).whole).cyc * (O.whole u s B).cyc ^ (k + 1) * ∏ j ∈ sᶜ, A.pt u j)))
    (nonpos_of_pow (k := k + 1) (y := C ^ (k + 1) * deg _ ((O.whole u s B).cyc * (O.whole u s B).cyc ^ k * (R.cyc * ∏ j ∈ sᶜ, A.pt u j))))
  obtain ⟨L, f, γ, _, z, card, base, nef, le⟩ := grid q q0
  replace base (g) (ξ : NS (A.scaled u n)) : (z g).ns ((ι).ns ξ) = f.ns ξ := by rw [← base g, Hom.neronSeveri_comp]
  have t0 : (0 : ℝ) ≤ C * q := by positivity
  have v := f.nef_neronSeveri (nef_whole (O := O) (s := s) (B := B) pos top)
  have mov : Moving (∏ j ∈ sᶜ, L.pt u j) := .prod fun _ _ => .prod fun _ _ => .of (NS.nef_ruling _)
  have m (g) := common_mul h ne pos top (z g) isPart_zero
  have c (g) := common_mul h ne pos top (z g) ((carries ι).isPart x.1)
  have y (g) := (z g).nef_neronSeveri (nef_cube h ne pos top)
  simp only [add_zero, map_sub, base] at m c y
  have a := sum_deg_le t0 v (m · |>.1) y nef (c · |>.1) (c · |>.2) (le X x) (f.nef_neronSeveri (NS.nef_cls _)) mov (k + 1)
  have b := sum_deg_le t0 v (m · |>.1) y nef (m · |>.1) (m · |>.2) (sub_nonneg.1 nef.nonneg) (v.smul t0) ((Moving.of (f.nef_neronSeveri r)).mul mov) k
  have one {A L : Multi} (f : A.Hom L) (a b : NS (A.scaled u n)) :=
    (((Hom.Same.of (f := f) a).mul ((Hom.Same.of b).pow (k + 1))).mul (.prod (s := sᶜ) fun j _ => .pt j)).deg
  have two {A L : Multi} (f : A.Hom L) (a b c : NS (A.scaled u n)) :=
    (((Hom.Same.of (f := f) a).mul ((Hom.Same.of b).pow k)).mul ((Hom.Same.of c).mul (.prod (s := sᶜ) fun j _ => .pt j))).deg
  have sum (x : ℝ) : (q : ℝ) ^ (k + 1 + 1) * x = ∑ _ : γ, x := by simp [card, e]
  rw [one] at a
  rw [NS.coe_smul, smul_mul_assoc, smul_mul_assoc, map_smul, two, smul_eq_mul] at b
  rw [sum, sum]
  exact ⟨(Finset.sum_congr rfl fun g _ => by rw [← one (z g), map_sub, base]).trans_le (a.trans_eq (by ring)),
    (Finset.sum_congr rfl fun g _ => by rw [← two (z g), map_sub, base, base]).trans_le (b.trans_eq (by ring))⟩

theorem coprime (x : IsIdeal (A.scaled u n) X) {ξ} (e : (NS.cls (A.scaled u n) fun i => (X i).whole) = ξ) (o : ∀ j ∉ s, ∀ i, NS.degree (j, i) ξ = 0)
    (z : (O.ball u s B).cyc * ((ι).ns ξ).cyc = 0) : divisor 𝓖 ((fun i => O.ham s B (u i)) + parts ι X) = 0 := by
  obtain ⟨k, dim⟩ : ∃ k, 2 * s.card = k + 2 := ⟨2 * s.card - 2, by have := ne.card_pos; omega⟩
  have J : IsIdeal 𝓖 fun i => O.ham s B (u i) := by simpa using h.isIdeal_hamming₂ ne pos top one_pos
  have M := isIdeal_cube h ne pos top
  have y := (carries ι).isIdeal x
  have le {Y} (y : IsPart 𝓖 Y) : divisor 𝓖 ((fun i => O.ham s B (u i)) + Y) ≤ divisor 𝓖 (cube O u s B + Y) := by
    have := (localShare_add_left J y M.1).trans ((localShare_sum_le J (isIdeal_single h pos top) s).trans
      (Finset.sum_nonpos fun j m => by simpa using (h.localShare_singleton ne pos top one_pos m).le))
    exact (sub_nonpos.1 this).trans ((congrArg _ (by abel)).trans_le (divisor_add_le (M.add y) J.1))
  have one (j : Fin n) : Surf.Nef ((1, 0) : (A.S j).SystemClass₂) := (A.S j).nef_rulings zero_le_one
  let H := ∑ j ∈ s, A.pullback u j (1, 0)
  have nH : H.Nef := .sum fun j _ => (steady_pullback pos top (one j)).nef
  have r : (H + ξ).Nef := nH.add (e ▸ NS.nef_cls _)
  have v := (ι).nef_neronSeveri (nef_whole (O := O) (s := s) (B := B) pos top)
  have er : (O.ball u s B).cyc * ((ι).ns (H + ξ)).cyc = 0 := by
    simp only [map_add, NS.coe_add, mul_add, z, add_zero, H, map_sum, NS.coe_sum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j m => by simpa only [Hom.numericalMap_id] using h.ball_mul_pullback ne pos top (Multi.id _) m (one j)
  have mv := (common_mul h ne pos top (Multi.id _) isPart_zero).2
  simp only [Hom.numericalMap_id, add_zero] at mv
  have p := divisor_nonneg (J.1.add y.1)
  have ce := divisor_add_le J y.1
  have em : O.ball u s B ≤ divisor 𝓖 (cube O u s B) := by simpa only [add_zero] using! le isPart_zero
  have cm := le y.1
  have eq := (J.add y.1).divisor_eq
  simp only [Pi.add_apply, whole_add] at eq
  rw [NS.cls_fun_mul J.whole y.whole] at eq
  simp only [← whole_cube, cls_cube h pos top, SitedFieldEmbedding.whole_subsystemMap, ← (carries ι).cls x.whole, e] at eq
  generalize divisor 𝓖 ((fun i => O.ham s B (u i)) + parts ι X) = c at p ce cm eq ⊢
  have n₀ : ((ι).ns ξ + (ι).ns (O.whole u s B) - c).Nef := by rw [eq, add_comm, sub_sub_cancel]; exact NS.nef_cls _
  have nc : ((ι).ns (H + ξ) + (ι).ns (O.whole u s B) - c).Nef := by convert ((ι).nef_neronSeveri nH).add n₀ using 1; rw [map_add]; abel
  have mov : Moving (∏ j ∈ sᶜ, (A.gen n).pt u j) := .prod fun _ _ => .prod fun _ _ => .of (NS.nef_ruling _)
  have nm := nef_cube h ne pos top
  obtain ⟨a, b⟩ := deg_nonpos h ne pos top x r dim
  have mass := deg_common_le p ce em v ((ι).nef_neronSeveri r) nc (h.steady_rest ne pos top).nef nm mv er mov
    (le_trans (by simpa only [mul_assoc] using Cyc.deg_mul_mono cm (((Moving.of nm).pow _).mul mov)) a) b
  replace mass := mass.antisymm (by rw [mul_assoc]; exact Cyc.deg_mul_nonneg p (((Moving.of nc).pow _).mul mov))
  have cw : c.cyc * ((ι).ns (H + ξ) + (ι).ns (O.whole u s B)).cyc = 0 := by
    rw [NS.coe_add, mul_add, mul_eq_zero_of_le p ce ((ι).nef_neronSeveri r) er, mul_eq_zero_of_le p (ce.trans em) v mv, add_zero]
  have off (j) (m : j ∉ s) (i) : NS.degree (j, i) ((ι).ns (H + ξ) + (ι).ns (O.whole u s B)) = 0 := by
    rw [← map_add, Hom.degree_neronSeveri]
    simp [H, Origins.whole, degree_pullback pos top _ (one _), degree_pullback pos top _ (Surf.nef_cls _), m, o j m]
  have big : NS.H 𝓖 ≤ (ι).ns (H + ξ) + (ι).ns (O.whole u s B) - c + ∑ i ∈ sᶜ ×ˢ .univ, NS.ruling 𝓖 i := by
    have : (ι).ns H + ∑ i ∈ sᶜ ×ˢ .univ, NS.ruling 𝓖 i = NS.H 𝓖 := by
      simp only [H, pullback_rulings pos, Pi.one_apply, one_smul, map_sum, Hom.numericalMap_ruling, Finset.sum_product, Finset.sum_add_sum_compl, NS.H_eq, Fintype.sum_prod_type]
    rw [map_add]
    class_combination n₀.nonneg - this
  have w := ((ι).nef_neronSeveri r).add v
  generalize (ι).ns (H + ξ) + (ι).ns (O.whole u s B) = W at nc mass cw off big w
  refine eq_zero_of_mul_pow (k := k + 1) p nc w (one_pos.trans_le (NS.vol_H.ge.trans (NS.nef_H.vol_mono (nc.add (.sum fun i _ => NS.nef_ruling i)) big))) ?_
    (by have := s.card_add_card_compl; simp only [Fintype.card_prod, Finset.card_product, Finset.card_univ, Fintype.card_fin] at this ⊢; omega)
  have sub : c.cyc * (W - c).cyc ^ (k + 1) = W.cyc ^ (2 * s.card) - (W - c).cyc ^ (2 * s.card) := by
    rw [dim, NS.coe_sub]
    linear_combination mul_pow_congr (c := W.cyc) (a := W.cyc - c.cyc) (b := W.cyc) (by linear_combination -cw) (k + 1)
  rw [sub, _root_.sub_mul, map_sub] at mass
  rw [sub, pow_eq_smul_pt w off, pow_eq_smul_pt nc fun j m i => ((NS.degree_mono _ (sub_le_self _ p)).trans_eq (off j m i)).antisymm
    ((map_zero _).ge.trans (NS.degree_mono _ nc.nonneg)), ← sub_smul, mass, zero_smul]

end RankTwoForms.Hybrid.Grid
