import Gln.GaussianModel.SteinbergForms.Canonical.Purity.FlatLines.Bases

namespace SteinbergForms.Canonical.Folding.Flats
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors Generate Finset
open SteinbergRankThree (Bop)
open Real (exp)

variable {K : Lin} [Tensor K] [ValuedField K] {α : Type} {S : Set Site} {θ b μ ξ ε γ : ℝ}
set_option linter.unusedSectionVars false

section
variable {I P T T' : K.Mod Unit} {A B : K.Sub Unit} {U V : Set Site}

noncomputable def loss (θ : ℝ) (I : K.Mod Unit) (A : K.Sub Unit) : ℝ := dep θ (ball 0) (I ⊔ sub A)

@[fun_prop] theorem bdd_loss {P : Type} (I : P → K.Mod Unit) (A : P → _) : Bdd fun y => loss θ (I y) (A y) := bdd_dep ..

theorem loss_eq (p : 0 ≤ θ) (i : I ≤ ball 0) (A) : loss θ I A = θ * exc ⊤ A - dep θ I (sub A) := by rw [← dep_ball p, dep_split i i, loss]; ring

theorem gens_le_loss (p : 0 ≤ θ) (I : K.Mod Unit) (A) : θ * gens (ball θ) (I ⊔ sub A) ≤ loss θ I A := by
  simpa [loss, dep, sup_comm] using le_len_sup_twist (ball 0) (I ⊔ sub A) p

theorem gens_le_excess {t} (i : P ≤ ball t) (T A) : gens P (T ⊔ sub A) ≤ exc ⊤ A :=
  (gens_mono i le_sup_right).trans (by simp [excess_of_ge₂])

theorem gens_through {t} (i : I ≤ ball t) (j : P ≤ ball 0) : gens I (T ⊔ sub A) ≤ gens I (P ⊔ sub A) + gens P (T ⊔ sub A) :=
  (gens_mono (le_sup_left (b := P)) le_rfl).trans ((gens_sup_le ..).trans (add_le_add (gens_anti _ (by order)) le_rfl))

theorem gens_step (cU : U.Countable) (cV : V.Countable) (d : Disjoint U V) (oI : Lies U I) (oA : On U A) (oP : Lies V P) (oT : Lies V T) (oT' : Lies V T') (oB : On V B)
    (i : I ≤ ball 0) (j : P ≤ ball 0) : gens ((I ⊔ ball θ) * P) (I * T ⊔ ball θ * T' ⊔ sub (A ⊔ B)) ≤
      gens (ball θ) (I ⊔ sub A) * gens P (T' ⊔ sub B) + exc ⊤ A * gens P (T ⊔ sub B) := by
  have key {M M' T} (o : Lies U M) (o' : Lies U M') (t : Lies V T) (w : M ≲ ball 0) :
      gens (M * P) (M' * P ⊔ M * T ⊔ sub (A ⊔ B)) ≤ gens M (M' ⊔ sub A) * gens P (T ⊔ sub B) := by
    refine (gens_anti _ ?_).trans (gens_mul_le cU cV d o (by sites) oP (by sites) w j.within)
    rw [sup_mul_eq, mul_sup_eq, sub_mul_eq, mul_sub_eq, sup_sup_sup_comm, ← Hom.map_sup]
    exact sup_le_sup_left (sub.mono (sup_le_sup inf_le_left inf_le_right)) _
  rw [sup_comm I, sup_mul_eq]
  refine (gens_sup_le ..).trans (add_le_add ((gens_anti _ (by order)).trans (key (lies_ball ..) oI oT' (by within)))
    (((gens_anti _ ?_).trans (key oI (Class.bot _) oT i.within)).trans (mul_le_mul_of_nonneg_right (gens_le_excess i ..) (gens_nonneg ..))))
  rw [bot_mul_eq]; order

end

variable {U : α → Set Site} (apart : Pairwise fun i j => Disjoint (U i) (U j))
include apart

theorem disjoint_rest {j} {F : Finset α} (h : j ∉ F) : Disjoint (U j) (⋃ i ∈ F, U i) := Set.disjoint_iUnion₂_right.2 fun _ m => apart fun e => h (e ▸ m)

theorem excess_sup_eq_prod {A : α → K.Sub Unit} (o : ∀ j, On (U j) (A j)) (F : Finset α) : exc ⊤ (F.sup A) = ∏ j ∈ F, exc ⊤ (A j) := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons j F m h =>
    rw [prod_cons, ← h, mul_comm, ← excess_pad (On.indep_compl (o j) (Class.finsetSup _ fun i k => On.compl (o i) (apart fun e => m (e ▸ k))))]; simp

theorem prod_le_ball {I : α → K.Mod Unit} (o : ∀ j, Lies (U j) (I j)) (i : ∀ j, I j ≤ ball 0) (p : 0 ≤ θ) (F : Finset α) : ∏ j ∈ F, (I j ⊔ ball θ) ≤ ball 0 :=
  finsetProd_le_ball (fun j _ => sup_le (i j) (ball_le_ball p)) fun j _ k _ ne => Lies.apart (Class.sup _ (o j) (lies_ball ..)) (Class.sup _ (o k) (lies_ball ..)) (apart ne)

variable [Fintype α]

theorem concentrated {I : α → K.Mod Unit} {A : α → K.Sub Unit} (o : ∀ j, Lies (U j) (I j) ∧ On (U j) (A j)) (i : ∀ j, I j ≤ ball 0) (r : ∀ j, exc ⊤ (A j) = b)
    (pb : 0 < b) (p : 0 < θ) (pξ : 0 ≤ ξ) {m : ℕ} (pm : 0 < m) (card : Fintype.card α = m) (near : |∑ j, loss θ (I j) (A j) - μ * (m * θ) * b| ≤ ξ * (m * θ) * b) :
    gens (ball ((μ + 2 * ξ) * (m * θ))) ((∏ j, (I j ⊔ ball θ)) ⊔ sub (univ.sup A)) ≤ b ^ m * exp (-(2 * ξ ^ 2 * m)) ∧
      gens (∏ j, (I j ⊔ ball θ)) (ball ((μ - 2 * ξ) * (m * θ)) ⊔ sub (univ.sup A)) ≤ b ^ m * exp (-(2 * ξ ^ 2 * m)) := by
  have le (j) : I j ⊔ ball θ ≤ ball 0 := sup_le (i j) (ball_le_ball p.le)
  have c := concentrated_finsetProd (F := univ) (N := fun _ => ball 0) (I := (I · ⊔ ball θ)) (A := A) (H := θ) (fun j _ => le_sup_of_le_left (le j))
    (fun _ _ => le_sup_of_le_left (by simp)) fun j _ k _ ne => by have := apart ne; have ⟨_, _⟩ := o j; have ⟨_, _⟩ := o k; beta_reduce at *; sites
  have int := prod_le_ball apart (o · |>.1) i p.le univ
  have free (A : K.Sub Unit) : frk (ball 0 ⊔ sub A) = exc ⊤ A := by simpa using lat_sup_sub ⊤ A
  have mean (j) : expMean (ball 0 ⊔ sub (A j)) (I j ⊔ ball θ ⊔ sub (A j)) = loss θ (I j) (A j) / b := by
    rw [expMean, free, r, vol_of_ge (sup_le_sup_right (le j) _), loss, dep_eq le_rfl, ← len_sup, ← len_sup (ball 0)]
    congr 2 <;> ac_rfl
  simp only [mean, ← sum_div, finsetProd_ball, sum_const_zero, card_univ, card] at c
  have e : -(ξ * (m * θ)) ^ 2 / (2 * (m * (θ ^ 2 / 4))) = -(2 * ξ ^ 2 * m) := by field_simp; ring
  have x := c.gens_le (x := ξ * (m * θ)) (by positivity)
  have y := c.expProb_le (x := ξ * (m * θ)) (by positivity)
  have size := (free _).trans (excess_sup_eq_prod apart (o · |>.2) univ)
  simp only [r, prod_const, card_univ, card] at size
  rw [abs_le] at near
  have lo : (μ - ξ) * (m * θ) ≤ (∑ j, loss θ (I j) (A j)) / b := (le_div_iff₀ pb).2 (by linarith)
  have hi : (∑ j, loss θ (I j) (A j)) / b ≤ (μ + ξ) * (m * θ) := (div_le_iff₀ pb).2 (by linarith)
  generalize ∏ j, (I j ⊔ ball θ) = P, univ.sup A = B at *
  rw [e] at x y
  constructor
  · replace x := (antitone_gens _ _ (show _ ≤ (μ + 2 * ξ) * (m * θ) by linarith)).trans x
    simpa [gens_sup_sub, size, -gens_ball] using x
  have z := le_rkLead_add_swap (ball 0 ⊔ sub B) (P ⊔ sub B) (add_neg_cancel ((μ - 2 * ξ) * (m * θ))).ge
  rw [inf_eq_right.2 (sup_le_sup_right int _), rkLead_eq_expProb, size, rkLead, ← gens_twist ((μ - 2 * ξ) * (m * θ))] at z
  grw [(monotone_expProb _ _ (by linarith : (μ - 2 * ξ) * (m * θ) ≤ _ - ξ * (m * θ))).trans y] at z
  simp [gens_sup_sub] at z; linarith

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {κ : α → Y.Pt → Bop K} {B : α → Y.Pt → K.Sub Unit} {v w : Fin 2 → ℝ}
  (count : ∀ j, (U j).Countable) (h : ∀ j, Sect Y (U j) (B j) v w (κ j)) (rank : ∀ j y, exc ⊤ (B j y) = b) (pb : 0 < b) (pw : 0 ≤ w) (p : 0 < θ)
include count h rank pb pw p

set_option maxHeartbeats 400000 in
theorem exists_terms (F : Finset α) (t : ℕ) : ∃ 𝒯 : Finset (Y.Pt → Bop K), (∀ f ∈ 𝒯, Sect Y (⋃ j ∈ F, U j) (fun y => F.sup (B · y)) v ((#F - t : ℝ) • w) f) ∧
    ∀ y, (∀ j, (κ j y).lattice ≤ ball 0) → letI P := ∏ j ∈ F, ((κ j y).lattice ⊔ ball θ); letI T := 𝒯.sup fun f => (f y).lattice
      T ≤ P ∧ gens P (T ⊔ sub (F.sup (B · y))) ≤ (∏ j ∈ F, (b + 3 * gens (ball θ) ((κ j y).lattice ⊔ sub (B j y)))) / 3 ^ t := by
  classical
  have oκ (j y) := ((h j).on y).lattice
  have int (F y i) := prod_le_ball apart (oκ · y) i p.le F
  induction F using Finset.induction generalizing t with
  | empty =>
    exact ⟨{1}, by simpa using (Sect.one (Y := Y) (U := ∅) (by simp) .bot).weaken le_rfl (neg_nonpos.2 (smul_nonneg t.cast_nonneg pw)),
      fun y _ => by simp⟩
  | insert j F m ih =>
  obtain _ | t := t
  · refine ⟨∅, by simp, fun y i => ⟨bot_le, (gens_le_excess (int (insert j F) y i) _ _).trans ?_⟩⟩
    rw [excess_sup_eq_prod apart (h · |>.fam.on y), _root_.pow_zero, div_one]
    exact prod_le_prod₀ (fun _ _ => exc_nonneg ..) fun _ _ => by simp [rank, -gens_ball]
  obtain ⟨𝒯, a, x⟩ := ih (t + 1)
  obtain ⟨𝒮, c, z⟩ := ih t
  have d := disjoint_rest apart m
  have fill := Sect.pw (v := v) (h j).off (h j).fam p.le
  simp only [sup_insert, prod_insert m, card_insert_of_notMem m, set_biUnion_insert]
  refine ⟨𝒯.image (κ j * ·) ∪ 𝒮.image (Filling.pw θ * ·), forall_mem_union.2 ⟨forall_mem_image.2 fun f k => ((h j).mul (a f k) d pw).weaken le_rfl (le_of_eq (by push_cast; module)),
    forall_mem_image.2 fun f k => (fill.mul (c f k) d le_rfl).weaken le_rfl (by simp)⟩, fun y i => ?_⟩
  have oP : Lies (⋃ j ∈ F, U j) (∏ j ∈ F, ((κ j y).lattice ⊔ ball θ)) :=
    Lies.finsetProd fun k l => Class.sup _ (Lies.mono (oκ k y) (subset_set_biUnion_of_mem l)) (lies_ball ..)
  have oT := Class.finsetSup _ fun f k => ((a f k).on y).lattice
  have oS := Class.finsetSup _ fun f k => ((c f k).on y).lattice
  have mul {g : Y.Pt → Bop K} {𝒯 : Finset (Y.Pt → Bop K)} (o : (g y).On (U j)) (k : ∀ f ∈ 𝒯, (f y).On (⋃ j ∈ F, U j)) :
      ((𝒯.image (g * ·)).sup fun f => (f y).lattice) = (g y).lattice * 𝒯.sup fun f => (f y).lattice := by
    rw [sup_image, mul_finsetSup fun f l => Lies.apart o.lattice (k f l).lattice d]; exact sup_congr rfl fun f l => lattice_times o (k f l) d
  rw [sup_union, mul ((h j).on y) fun f k => (a f k).on y, mul (fill.on y) fun f k => (c f k).on y,
    show Bop.lattice (Filling.pw θ y) = (ball θ : K.Mod Unit) by simpa using FilledFibreForms.lattice_power_mul θ (1 : Bop K)]
  have := oκ j y
  refine ⟨sup_le (mul_le_mul_of_apart le_sup_left (x y i).1) (mul_le_mul_of_apart le_sup_right (z y i).1), (gens_step (count j)
    (F.countable_toSet.biUnion fun _ _ => count _) d this ((h j).fam.on y) oP oT oS (Class.finsetSup _ fun k l => On.mono ((h k).fam.on y) (subset_set_biUnion_of_mem l))
    (i j) (int F y i)).trans ((add_le_add (mul_le_mul_of_nonneg_left (z y i).2 (gens_nonneg ..)) (mul_le_mul_of_nonneg_left (x y i).2 (exc_nonneg ..))).trans_eq ?_)⟩
  rw [rank]; field_simp; ring

set_option maxHeartbeats 400000 in
theorem exists_power {m : ℕ} (card : Fintype.card α = m) (cS : S.Countable) (off : ∀ j, Disjoint S (U j)) (pξ : 0 < ξ) (small : μ + ξ ≤ 2 * ε)
    (many : 1 ≤ ε * m ∧ exp (-(ε * m)) ≤ γ ∧ exp (-(2 * ξ ^ 2 * m)) ≤ γ)
    (mixed : (Y.gauss.mean fun y => |∑ j, loss θ (κ j y).lattice (B j y) - μ * (m * θ) * b|) ≤ γ * (ξ * (m * θ) * b)) :
    ∃ V f, Set.Countable V ∧ Disjoint S V ∧ (∀ j, U j ⊆ V) ∧ Sect Y V (fun y => univ.sup (B · y)) v (((1 - 8 * ε) * m) • w) f ∧
      (Y.gauss.mean fun y => gens (ball ((μ + 2 * ξ) * (m * θ))) ((f y).lattice ⊔ sub (univ.sup (B · y)))) ≤ 4 * γ * b ^ m ∧
      (Y.gauss.mean fun y => gens (f y).lattice (ball ((μ - 2 * ξ) * (m * θ)) ⊔ sub (univ.sup (B · y)))) ≤ 4 * γ * b ^ m := by
  have pm : 0 < m := Nat.pos_of_ne_zero fun e => by have := many.1; norm_num [e] at this
  have pγ := (Real.exp_pos _).trans_le many.2.1
  obtain ⟨𝒯, a, terms⟩ := exists_terms apart count h rank pb pw p univ ⌈7 * (ε * m)⌉₊
  have cU := Set.countable_iUnion count
  simp only [mem_univ, Set.iUnion_true, card_univ, card] at a
  have fam : Fam Y (⋃ j, U j) fun y => univ.sup (B · y) := .finsetSup fun j _ => (h j).fam.mono (Set.subset_iUnion U j)
  have far : Disjoint (Y.sites ∪ S) (⋃ j, U j) := Set.disjoint_iUnion_right.2 fun j => (h j).off.union_left (off j)
  have size (y) : exc ⊤ (univ.sup (B · y)) = b ^ m := by simp [excess_sup_eq_prod apart (h · |>.fam.on y), rank, card]
  obtain ⟨r, form⟩ := (eventually_all.2 fun f : 𝒯 => show ∀ᶠ r in atTop, Form Y ⟨1, 1, fun _ => one_pos⟩ r f from
    let ⟨u, i, _⟩ := (a f f.2).base
    (eventually_all.2 fun k => eventually_ge_atTop (u k)).mono fun _ l => ⟨widen i (Generate.std_mono fun k => by simpa using l k), (a f f.2).acts⟩).exists
  obtain ⟨x, q, hx, iq, oq, -, spans⟩ := exists_source form fam (fun f => (a f f.2).on) cU (Y.countable.union cS) far (size · |>.le) (e := γ * b ^ m) (by positivity)
  obtain ⟨T, sub, cT, oT⟩ := On.exists_countable_family (X := fun f => (Bop.val (x f * q)).graph) fun f => (hx f).2.mul oq
  replace far := far.union_right (Set.subset_compl_iff_disjoint_left.1 sub)
  have ix (f) : (x f * q).lattice ≤ ball 0 := (lattice_mul ..).trans_le ((act_mono _ iq).trans (hx f).1)
  have sect := Sect.sum (F := univ) (far.mono_left le_sup_left) fam.inl fun (f : 𝒯) _ =>
    ((a f f.2).mono (far.mono_left le_sup_left) fam.inl le_sup_left fun _ => le_rfl).mul_const (ix f) (On.inr (oT f))
  generalize e : (∑ f : 𝒯, f.1 * fun _ => x f * q) = f at sect
  replace spans : (Y.gauss.mean fun y => gens (𝒯.sup fun f => (f y).lattice) ((f y).lattice ⊔ ValuedField.sub (univ.sup (B · y)))) ≤ γ * b ^ m := by
    simpa [← e, sum_mul, mul_assoc, fun y => sup_attach 𝒯 fun f => (f y).lattice] using spans
  have le (y) : (f y).lattice ≤ 𝒯.sup fun f => (f y).lattice := by
    rw [← e, Finset.sum_apply]
    exact sum_induction _ (Bop.lattice · ≤ _) (fun _ _ a b => (act_add_le ..).trans (sup_le a b)) (by simp) fun f _ =>
      le_sup_of_le f.2 ((lattice_mul ..).trans_le (act_mono _ (ix f)))
  have markov {F G : Y.Pt → ℝ} (mean : Y.gauss.mean G ≤ γ * b ^ m) (top : ∀ᶠ y in Y.gauss.mean.ae, F y ≤ b ^ m) (bdd : Bdd G ∧ Bdd F) (pos : ∀ y, 0 ≤ G y)
      (good : ∀ y, (∀ j, (κ j y).lattice ≤ ball 0) → |∑ j, loss θ (κ j y).lattice (B j y) - μ * (m * θ) * b| ≤ ξ * (m * θ) * b →
        ∏ j, ((κ j y).lattice ⊔ ball θ) ≤ ball 0 → F y ≤ b ^ m * γ + b ^ m * γ + G y) : Y.gauss.mean F ≤ 4 * γ * b ^ m := by
    obtain ⟨_, _⟩ := bdd
    refine (Y.gauss.mean.mono_ae (g := fun y => b ^ m * γ + b ^ m * γ + G y + b ^ m / (ξ * (m * θ) * b) * |∑ j, loss θ (κ j y).lattice (B j y) - μ * (m * θ) * b|) ?_).trans ?_
    · filter_upwards [top, eventually_all.2 (h · |>.ae)] with y top i
      obtain l | l := le_total |∑ j, loss θ (κ j y).lattice (B j y) - μ * (m * θ) * b| (ξ * (m * θ) * b)
      · exact le_add_of_le_of_nonneg (good y i l (prod_le_ball apart (fun j => ((h j).on y).lattice) i p.le _)) (by positivity)
      have := pos y
      exact le_add_of_nonneg_of_le (by positivity) (by grw [← l, div_mul_cancel₀ _ (by positivity)]; exact top)
    rw [Weight.map_add, Weight.map_add, Weight.const_mul, mean_const]
    grw [mixed, mean]; exact le_of_eq (by field_simp; ring)
  have large (y i) := concentrated (μ := μ) apart (fun j => ⟨((h j).on y).lattice, (h j).fam.on y⟩) i (rank · y) pb p pξ.le pm card
  refine ⟨_, f, cU.union cT, far.mono_left le_sup_right, fun j => le_sup_of_le_left (Set.subset_iUnion U j), sect.weaken le_rfl (smul_le_smul_of_nonneg_right
    (by linarith [many.1, Nat.ceil_lt_add_one (a := 7 * (ε * m)) (by linarith)]) pw), markov spans (.of_forall fun y => (gens_le_excess le_rfl _ _).trans_eq (size y)) ⟨by fun_prop, by fun_prop⟩
    (fun _ => gens_nonneg _ _) fun y i l int => ?_, markov (G := fun _ => 0) (by rw [mean_const]; positivity) (sect.ae.mono fun y i => (gens_le_excess i _ _).trans_eq (size y)) ⟨by fun_prop, by fun_prop⟩ (by simp)
    fun y i l int => ?_⟩
  · refine (gens_through le_rfl ((terms y i).1.trans int)).trans (add_le_add ((gens_through le_rfl int).trans
      (add_le_add (by grw [(large y i l).1, many.2.2]) ((terms y i).2.trans ?_))) le_rfl)
    have each (j) : b + 3 * gens (ball θ) ((κ j y).lattice ⊔ ValuedField.sub (B j y)) ≤ b * exp (3 / (θ * b) * loss θ (κ j y).lattice (B j y)) := by
      grw [← Real.add_one_le_exp, ← gens_le_loss p.le]; exact le_of_eq (by field_simp; ring)
    have tot : ∑ j, loss θ (κ j y).lattice (B j y) ≤ 2 * ε * (m * θ * b) := by grw [← small]; linarith [(abs_le.1 l).2]
    have pow : exp (7 * (ε * m)) ≤ 3 ^ ⌈7 * (ε * m)⌉₊ := (Real.exp_le_exp.2 (Nat.le_ceil _)).trans (by rw [← Real.exp_one_pow]; gcongr; exact Real.exp_one_lt_three.le)
    refine (div_le_div₀ (by positivity) (prod_le_prod₀ (fun _ _ => by grw [← gens_nonneg]; positivity) fun j _ => each j) (Real.exp_pos _) pow).trans ?_
    grw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, tot, prod_const, card_univ, card, mul_div_assoc, ← Real.exp_sub, ← many.2.1]
    exact le_of_eq (by congr 2; field_simp; ring)
  refine (gens_mono ((le y).trans (terms y i).1) le_rfl (le_sup_of_le_right int).within).trans ?_
  grw [(large y i l).2, many.2.2, add_zero]; exact le_add_of_nonneg_left (by positivity)

end SteinbergForms.Canonical.Folding.Flats
