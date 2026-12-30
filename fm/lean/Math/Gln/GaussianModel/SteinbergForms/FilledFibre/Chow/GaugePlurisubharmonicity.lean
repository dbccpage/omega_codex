import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.AnalyticGauge
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Jets

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Local.Lengths
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergForms.Leaf (Pt)
open Local (IsInt ApproxAnnihilates small square)
open scoped Kronecker
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} {S J : Type} {κ μ : σ → Type} [∀ i, Fintype (κ i)] [∀ i, Fintype (μ i)]
  {𝒜 : Subalgebra Cl (S → Cl)} {𝓤 : Filter (S × S)} {θ Θ t : ℝ} {φ : S → ℝ} {Z : Set Site} {L Λ : K.Mod Unit} {U : Bop K}

theorem HasFlatMinorants.zero : HasFlatMinorants 𝒜 𝓤 fun _ => 0 := ⟨0, fun ε p => ⟨_, univ_mem, fun _ _ => ⟨1, one_mem _, 1, one_pos, by simp,
  fun _ _ _ _ => by simpa using rpow_le p.le, by simpa using rpow_le (neg_nonpos.2 p.le)⟩⟩⟩

theorem HasFlatMinorants.affine (h : HasFlatMinorants 𝒜 𝓤 φ) {a : ℝ} (p : 0 < a) (b : ℝ) : HasFlatMinorants 𝒜 𝓤 (a * φ · + b) := by
  obtain ⟨C, h⟩ := h
  refine ⟨a * C + b, fun δ d => ?_⟩
  obtain ⟨ε, e, rfl⟩ : ∃ ε > 0, δ = 2 * a * ε := ⟨δ / (2 * a), by positivity, by field_simp⟩
  refine (h ε e).imp fun U => .imp_right fun h y s => ?_
  obtain ⟨f, m, k, q, all, near, low⟩ := h y s
  obtain ⟨N, big, N0⟩ := (((tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos e q)).eventually_ge_atTop 1).and (eventually_gt_atTop 0)).exists
  obtain ⟨l, l0, rfl⟩ : ∃ l > 0, k = a * l := ⟨k / a, by positivity, by field_simp⟩
  have up {y c c'} (h : ‖f y‖ ≤ (ℓ : ℝ) ^ c) (o : c * N + b * (l * N) ≤ c') : ‖(above (-(b * (l * N))) • f ^ N) y‖ ≤ (ℓ : ℝ) ^ c' :=
    (norm_mul_le ..).trans (mul_le_rpow (b := c * N) (norm_above _).1 (by grw [Pi.pow_apply, norm_pow, h, Real.rpow_mul_natCast (by positivity)]))
  refine ⟨_, 𝒜.smul_mem (pow_mem m N) _, l * N, by positivity, fun y => up (all y) (by linarith), fun o i y j => up (near o i y j) (by linarith), ?_⟩
  rw [Pi.smul_apply, norm_smul, ← inv_mul_le_iff₀ (norm_pos_iff.2 (above_ne _)), ← norm_inv, Pi.pow_apply, norm_pow]
  grw [← low, ← Real.rpow_mul_natCast (by positivity)]; exact mul_le_rpow (norm_above _).2 le_rfl

theorem HasFlatMinorants.const (c : ℝ) : HasFlatMinorants 𝒜 𝓤 fun _ => c := by simpa using HasFlatMinorants.zero.affine one_pos c

theorem cost_latticeLength_proj (p : IsProj U) (o : U.On Z) (a : Lies Zᶜ Λ) (b : Lies Zᶜ L) (w : Λ ≲ L := by within) : cost L θ (U.val.act Λ) = U.rank * cost L θ Λ := by
  have := on_range o
  rw [cost, cost, Bop.rank, ← Hall.len_inf_pow (Q := U.val.range) Λ (twist θ L), Lin.Sub.pow_unit]
  congr 1
  refine le_antisymm (le_inf (o.act_le a (by simpa using p.deep)) ((act_mono _ (le_top.trans sub.map_top.ge)).trans (act_sub ..).le)) ?_
  simpa only [add_sub_cancel, map_one, act_one] using act_add_le_of (a := U) (b := 1 - U) (M := Λ ⊓ sub U.val.range) (act_mono _ inf_le_left)
    ((act_mono _ inf_le_right).trans (by rw [act_sub, ← Bop.range_mul]; simp [sub_mul, p.idem]))

theorem exists_halves (c : Z.Countable) : ∃ (U : Bop K) (C : Bop.Copies 2 U 1), IsProj U ∧ U.rank = 2⁻¹ ∧ U.On Zᶜ ∧ C.On Zᶜ := by
  obtain ⟨U, o, p, r⟩ := Bop.exists_proj_rank (K := K) (r := 2⁻¹) c (by norm_num) (by norm_num)
  exact ⟨U, (Bop.Copies.exists_off p .one (by simp [r]) c o .one).imp fun _ h => ⟨p, r, o, h⟩⟩

variable [AdicField σ K] [HasChart κ] {R : Chart κ}

variable (𝒜 𝓤 θ R) in
def IsGauge (T : S → Bop K) : Prop := ∃ (ρ : σ → Type) (A : S → ∀ i, Matrix (ρ i) (κ i) Cl), Margins 𝒜 𝓤 θ A ∧
  ∀ y, ∃ G, IsInt G ∧ T y = ordOp K R G ∧ ∀ i, Under i 0 (A y i) (G i) ∧ Under i 0 (G i) (A y i)

theorem subnorm_gauge (f : Full K R) {T : J → S → Bop K} {X : J → Bop K} {w : J → S → ℝ} [Finite J] (h : ∀ j, IsGauge 𝒜 𝓤 θ R (T j)) (n : ∀ j, ‖X j‖ ≤ 1)
    (k : ∀ j, HasFlatMinorants 𝒜 𝓤 (w j)) (l : ∀ j y, w j y ≤ θ) (p : 0 ≤ θ) : HasFlatMinorants 𝒜 𝓤 fun y => len (ball 0) (sol (fun j => T j y * X j) (w · y)) := by
  classical
  choose ρ A m G int e u using h
  convert subnorm_len f.one m n k l p using 2 with y
  refine len_congr_right (eq_of_forall_le_iff fun M => ?_)
  simp only [le_inf_iff, le_sol, map_mul, act_mul, e]
  refine and_congr_right fun i => forall_congr' fun j => ?_
  replace i := (act_mono _ i).trans (Bop.norm_le_one_iff.1 (n j))
  exact ⟨fun k => act_le_ball_of_vanishing (α := Unit) (fun _ => int j y) (isInt_square _) i (fun _ => k)
      (.of_forall fun i _ _ d => (approxKernel_square_iff ((m j).int y) (small_gt ..).le).2 (by simpa using (u j y i).2 _ _ (d ()))),
    fun k => act_le_ball_of_vanishing (α := Unit) (fun _ => isInt_square _) (int j y) i (fun _ => k)
      (.of_forall fun i _ _ d => by simpa using (u j y i).1 _ _ ((approxKernel_square_iff ((m j).int y) (small_gt ..).le).1 (d ())))⟩

omit [HasChart κ] in
theorem isGauge_one (f : Full K R) : IsGauge 𝒜 𝓤 θ R fun _ => (1 : Bop K) := by
  classical
  exact ⟨κ, fun _ _ => 1, ⟨fun _ => isInt_one, fun _ _ _ => 𝒜.algebraMap_mem _, fun ε p => ⟨_, univ_mem, .of_forall fun i =>
    ⟨∅, by simp; positivity, fun _ _ _ _ _ d u _ => (d u).trans (small_le_small (by linarith) i)⟩⟩⟩, fun _ => ⟨_, isInt_one, f.one.symm, fun _ => ⟨.refl, .refl⟩⟩⟩

theorem cost_subnorm_latticeLength {V : Set (Pt n)} {L : V → K.Mod Unit} {A : V → ∀ i, Matrix (μ i) (κ i) Cl} {G : V → ∀ i, Matrix (κ i) (κ i) Cl} {w : V → ℝ} {X Y e : Bop K} {b : ℝ}
    (an : IsAnalytic Z Θ L) (z : Z.Countable) (f : Full K R) (d : Disjoint Z R.sites) (tight : Tight (analyticOn V) (weak (analyticOn V)) Θ A)
    (hG : ∀ y, IsInt (G y) ∧ ∀ i, Under i 0 (A y i) (G y i) ∧ Under i 0 (G y i) (A y i)) (hX : Deep (-b) X) (hY : Deep (-b) Y) (he : IsProj e) (eq : Y * e = Y)
    (hw : HasFlatMinorants (analyticOn V) (weak (analyticOn V)) w) (bd : ∀ y, |w y| ≤ b) (b0 : 0 ≤ b) (p : 0 ≤ θ) (l : θ + 2 * b ≤ Θ) :
    HasFlatMinorants (analyticOn V) (weak (analyticOn V)) fun y =>
      cost (L y) θ ((ordOp K R (G y) * X).lattice ⊔ twist (w y) (ordOp K R (G y) * Y).lattice) + e.rank * w y := by
  classical
  obtain ⟨J, _, κ', _, h', R', ρ, a, c, f', s, hc, m, hL⟩ := an
  obtain ⟨T, t, o⟩ := Bop.exists_on_family ![X, Y, e]
  have oX : X.On T := o 0; have oY : Y.On T := o 1; have oe : e.On T := o 2; clear o
  obtain ⟨U, C, proj, rank, oU, -⟩ := exists_halves (K := K) ((z.union t).union R.sites.countable_toSet)
  have dd : Disjoint R'.sites R.sites := by sites
  have : HasChart fun i => κ' i × κ i := ⟨by simpa using h'.poly.mul ‹HasChart κ›.poly, (h'.nonempty.and ‹HasChart κ›.nonempty).mono fun _ ⟨_, _⟩ => inferInstance⟩
  have full : Full K (R'.tens R dd) := ⟨fun {_} => by
    convert (ordOp_kronecker_one (ordOp_eq_one.1 f.one) dd (ordinary isInt_one)).trans f'.one; rw [Matrix.one_kronecker_one]; congr!, fun _ => Class.bot _⟩
  let W := Bop.power K (2 * b) * X * C.w 0 + Bop.power K b * Y * C.w 1
  have int : Deep 0 W := (((Deep.power _).mul hX le_rfl).mul (C.deep_w 0)).add (((Deep.power _).mul hY le_rfl).mul (C.deep_w 1))
  have key := subnorm_gauge (J := Option J) (θ := Θ) (T := fun j y => j.elim 1 fun j => ops K R' (a y) j * ordOp K R (G y)) (X := fun j => j.elim (e * C.w 1) (c · * W))
    (w := fun j y => j.elim (1 * w y + b) fun _ => 2 * b + θ) full (Option.forall.2 ⟨isGauge_one full, fun j => ⟨_, _, (m j).kronecker tight, fun y =>
      have sq {i v t} := approxKernel_square_iff (i := i) (v := v) ((m j).int y) (small_gt t i).le
      ⟨_, isInt_kronecker (isInt_square _) (hG y).1, (ordOp_kronecker _ _ dd (ordinary (isInt_square _)) (ordinary (hG y).1)).symm, fun i => add_zero (0 : ℝ) ▸
        ⟨.kronecker (fun _ _ => by simpa using sq.2) ((hG y).2 i).1, .kronecker (fun _ _ => by simpa using sq.1) ((hG y).2 i).2⟩⟩⟩⟩)
    (Option.forall.2 ⟨Bop.deep_zero_iff.1 (he.deep.mul (C.deep_w 1)), fun j => mul_int (hc j).1 (by simpa using int)⟩)
    (Option.forall.2 ⟨hw.affine one_pos b, fun _ => .const _⟩) (by rintro (_ | _) y <;> dsimp <;> linarith [le_of_abs_le (bd y)]) (by linarith)
  convert key.affine two_pos (-(e.rank * b)) using 2 with y
  have pos : 0 ≤ w y + b := by linarith [neg_le_of_abs_le (bd y)]
  have oG := on_ordOp (K := K) R (G y); generalize ordOp K R (G y) = Q at oG
  have lies : Lies Z (L y) := hL y ▸ lies_sol (fun j => ((on_ordOp ..).mono s).mul (hc j).2) _
  have big : ball 0 ≤ L y := hL y ▸ ball_le_marked fun j => (hc j).1
  have e₁ : (sol (fun j : Option J => (j.elim 1 fun j => ops K R' (a y) j * Q) * j.elim (e * C.w 1) (c · * W)) fun j => j.elim (1 * w y + b) fun _ => 2 * b + θ) =
      (e * C.w 1).val.submodulePreimage (ball (w y + b)) ⊓ (Q * W).val.submodulePreimage (twist (2 * b + θ) (L y)) := by
    have (j : J) : ops K R' (a y) j * Q * (c j * W) = ops K R' (a y) j * c j * (Q * W) := (oG.commute (hc j).2 d.symm).mul_mul_mul_comm ..
    rw [hL, marked, twist_sol]; ext; simp only [sol, Lin.Sub.mem_inter, Option.forall, Option.elim, this]; simp [mem_preact]
  have com {x : Bop K} (o : x.On T) : Commute U x := oU.commute o (by sites)
  have e₂ : W.val.act (ball 0 ⊓ (e * C.w 1).val.submodulePreimage (ball (w y + b))) = twist (2 * b) (X * U).lattice ⊔ twist (b + (w y + b)) (Y * U).lattice := by
    refine le_antisymm (act_add_le_of (le_sup_of_le_left ?_) (le_sup_of_le_right ?_)) (sup_le ?_ ?_)
    · rw [← C.mul_w, ← mul_assoc, mul_assoc _ X, ← Bop.lattice_power_mul]; exact (act_mono _ inf_le_left).trans (Bop.lattice_mul_le _ (by simpa using C.deep_w 0))
    · rw [show Bop.power K b * Y * C.w 1 = Bop.power K b * (Y * U) * (e * C.w 1) by
        simp only [mul_assoc]; rw [(com oe).left_comm, C.mul_w, ← mul_assoc Y e, eq], map_mul, act_mul]
      refine (act_mono _ (act_le_iff.2 inf_le_right)).trans_eq ?_
      rw [act_ball, ← Bop.lattice, Bop.lattice_power_mul, twist_twist, add_comm]
    · refine le_trans ?_ (act_mono _ (le_inf (Bop.deep_iff.1 (C.deep_v 0)) (act_le_iff.1 ?_))) <;> rw [← Bop.lattice_mul] <;>
        simp [W, add_mul, mul_assoc, C.w_mul_v, Bop.lattice_power_mul]
    · have v := (Deep.power (w y + b)).mul (C.deep_v 1) (add_zero _).ge
      refine le_trans ?_ (act_mono _ (le_inf (Bop.deep_iff.1 v.mono) ((Bop.deep_iff.1 v).trans (Bop.ball_le_preact (Bop.deep_zero_iff.1 (he.deep.mul (C.deep_w 1))) _))))
      rw [Bop.lattice_power_mul, act_twist, ← Bop.lattice_mul]; simp [W, add_mul, mul_assoc, C.w_mul_v, Bop.lattice_power_mul, add_comm b]
  have e₃ : (e * C.w 1).lattice = (U * e).lattice := by
    rw [(com oe).eq]
    exact le_antisymm (Bop.lattice_le_iff.2 ⟨C.w 1, by simpa using C.deep_w 1, by rw [mul_assoc, C.mul_w]⟩)
      (Bop.lattice_le_iff.2 ⟨C.v 1, by simpa using C.deep_v 1, by simp [mul_assoc, C.w_mul_v]⟩)
  have x₁ := (Q * X).lattice_within; have x₂ := (Q * Y).lattice_within
  have e₄ := cost_latticeLength_proj (θ := θ) (L := L y) (Λ := (Q * X).lattice ⊔ twist (w y) (Q * Y).lattice) proj oU (by sites) (by sites)
  have x₃ := (Q * (X * U)).lattice_within; have x₄ := (Q * (Y * U)).lattice_within
  have pre (x : Bop K) {M} (w : ball 0 ≲ M) : ball 0 ≲ x.val.submodulePreimage M := (Within.of_le (act_le_iff.1 le_rfl)).trans ((x.lattice_within.trans w).submodulePreimage_mono _)
  simp only [act_sup, act_twist, ← Bop.lattice_mul, (oU.commute oG (by sites)).left_comm, (com oX).eq, (com oY).eq] at e₄
  rw [cost, ← len_twist (2 * b) _ (twist θ _), Hom.map_sup, twist_twist, twist_twist, rank] at e₄
  have x₅ := pre (e * C.w 1) (M := ball (w y + b)) (by within); have x₆ := pre (Q * W) (M := twist (2 * b + θ) (L y)) (by within)
  rw [e₁, len_inf_eq _ _ _, ← len_image _ _ _ ((Bop.lattice_within _).trans (by within)), ← len_image _ _ _ ((Bop.act_within _).trans (by within)), ← Bop.lattice, e₃, ← Bop.len,
    proj.len_mul oU oe (by sites), he.len pos, rank, map_mul, act_mul, e₂, act_sup, act_twist, act_twist, ← Bop.lattice_mul, ← Bop.lattice_mul,
    show b + (w y + b) = 2 * b + w y by ring, e₄]
  ring

end SteinbergForms.Filling.Chow
