import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.CokernelLength
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.LengthSuperharmonic
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.Basic
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.ArcLifting

noncomputable section
namespace SteinbergForms.Length
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Finset
open SteinbergForms.Deform (IsInt Fibre Motion expand act_finsetSup)
open Fintype (card)
open scoped NNReal

section
variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Fintype ι] {θ c : ℝ} {X G N N' : K.Mod Unit}

theorem sup_option (f : Option ι → K.Mod Unit) : univ.sup f = f none ⊔ univ.sup fun a => f (some a) := eq_of_forall_ge_iff fun _ => by simp [Option.forall]

theorem sup_sum {κ : Type} [Fintype κ] (f : ι ⊕ κ → K.Mod Unit) : univ.sup f = (univ.sup fun a => f (.inl a)) ⊔ univ.sup fun a => f (.inr a) :=
  eq_of_forall_ge_iff fun _ => by simp

theorem within_of (l : X ≤ ball 0) (k : ball θ ≤ N) : X ≲ N := ⟨θ, by grw [l, ← k]; simp⟩

theorem len_twist_le (l : G ≤ ball 0) (k : ball θ ≤ N) (p : 0 ≤ c) : len G (twist c G ⊔ N) ≤ len (ball 0) (ball c ⊔ N) := by
  have e {G} (l : G ≤ ball 0) : len G (twist c G ⊔ N) = len (G ⊓ twist (-c) N) N := by
    have a := len_eq_of_le_left (show twist c G ≤ G by simpa using le_twist (twist c G) (neg_nonpos.2 p)) N (within_of l k)
    rw [len_twist_left _ _ _ (within_of l k)] at a
    linarith [len_eq_of_le_right (Y := twist (-c) N) G (le_twist N (neg_nonpos.2 p)) (within_of l k)]
  rw [e l, show ball c = twist c (ball 0 : K.Mod Unit) by simp, e le_rfl]
  exact len_mono_left (inf_le_inf_right _ l) _ (within_of inf_le_left k)

theorem len_compare (U : K.Map Unit Unit) (b : ι → K.Map Unit Unit) {G G' : ι → K.Mod Unit} (k : ball θ ≤ N) (k' : ball θ ≤ N')
    (hb : ∀ a, (b a).act (ball 0) ≤ ball 0 ∧ Commute U (b a) ∧ (b a).act N ≤ N) (hN : U.act N' ≤ N) (l : ∀ a, G a ≤ ball 0 ∧ G' a ≤ ball 0) (hU : U.act (ball 0) ≤ ball 0)
    (hG : ∀ a, U.act (G' a) ≤ G a ⊔ N ∧ len (G a) (N ⊔ U.act (G' a)) ≤ c) (co : len (ball 0) (N ⊔ U.act (ball 0)) ≤ c) (le : len (ball 0) N' ≤ len (ball 0) N + c) :
    |len (ball 0) ((univ.sup fun a => (b a).act (G' a)) ⊔ N') - len (ball 0) ((univ.sup fun a => (b a).act (G a)) ⊔ N)| ≤ (card ι + 1) * c := by
  have e : U.act (univ.sup fun a => (b a).act (G' a)) = univ.sup fun a => (b a).act (U.act (G' a)) := by simp only [act_finsetSup, ← act_mul, (hb _).2.1.eq]
  have lb (a) : (b a).act (G a) ≤ ball 0 := by grw [(l a).1, (hb a).1]
  have mem (G : ι → K.Mod Unit) (a) : (b a).act (G a ⊔ N) ≤ (univ.sup fun a => (b a).act (G a)) ⊔ N := by
    rw [act_sup]; exact sup_le_sup (le_sup (f := fun a => (b a).act (G a)) (mem_univ a)) (hb a).2.2
  have into := e.trans_le (Finset.sup_le fun a _ => (act_mono _ (hG a).1).trans (mem G a))
  have near := (len_finsetSup_le univ _ (U.act (univ.sup fun a => (b a).act (G' a)) ⊔ N) fun a _ => within_of (lb a) (le_sup_of_le_right k)).trans
    (sum_le_card_nsmul _ _ c fun a _ => (Deform.len_le_of_act (b a) (within_of (l a).1 (le_sup_of_le_left k))
      (by rw [e, sup_comm N]; exact mem (fun a => U.act (G' a)) a) le_sup_left).trans (hG a).2)
  have lS := Finset.sup_le (s := univ) fun a _ => lb a
  have lS' : (univ.sup fun a => (b a).act (G' a)) ≤ ball 0 := Finset.sup_le fun a _ => by grw [(l a).2, (hb a).1]
  generalize (univ.sup fun a => (b a).act (G a)) = S, (univ.sup fun a => (b a).act (G' a)) = S' at into near lS lS' ⊢
  rw [nsmul_eq_mul, card_univ] at near
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · have a := len_sup_eq S (U.act S') N (within_of (sup_le lS (by grw [lS', hU])) k)
    linarith [len_eq_of_le_left lS N (within_of le_rfl k), len_eq_of_le_left lS' N' (within_of le_rfl k'), Deform.len_le_of_act U (within_of lS' k') hN le_sup_left,
      len_mono_left (le_sup_left (a := S) (b := U.act S')) N (within_of (sup_le lS (by grw [lS', hU])) k)]
  · linarith [len_eq_of_le_left hU (S ⊔ N) (within_of le_rfl (le_sup_of_le_right k)), mul_nonneg (card ι).cast_nonneg ((len_nonneg ..).trans co),
      Deform.len_le_of_act (J := S' ⊔ N') (N := S ⊔ N) U (within_of le_rfl (le_sup_of_le_right k')) (by rw [act_sup]; order) le_sup_left,
      len_mono_right (Z := N ⊔ U.act (ball 0)) (Y := U.act (ball 0) ⊔ (S ⊔ N)) (ball 0) (by order) (within_of le_rfl (le_sup_of_le_left k))]

variable [SteinbergRankThree.Datum] {σ : Scale} [AdicField σ K] {V n : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {P α J : Type} [Leaf P] [Fintype α] [Fintype J] {U Y : Set P} {η ε : ℝ} {R : Chart V} {T : Chart n} {z : P} {C : ℕ}

theorem twist_le_lattice {e : σ → ℕ} (l : ∀ᶠ i in σ.𝒰, e i ≤ c * σ.N i) {g} (h : IsInt g) :
    (IsInt fun i => (ℓ : Cl) ^ e i • g i) ∧ twist c (ordOp K T g).lattice ≤ (ordOp K T fun i => (ℓ : Cl) ^ e i • g i).lattice := by
  have k : IsInt fun i => (ℓ : Cl) ^ e i • g i := h.imp fun _ h => h.mono fun _ h => h.smul (pow_mem (natCast_mem ..) _)
  refine ⟨k, ?_⟩
  rw [← act_ellPow, ← Bop.lattice_mul, ← ordOp_smul _ (by fun_prop) h.ordinary]
  refine (Deform.lattice_ordOp_le (β := Unit) (𝕜 := ⊥) T (fun _ => k.ordinary) (l.mono fun i l => ?_)).trans (by simp)
  obtain ⟨j, ej⟩ := Int.le.dest (Int.le_floor.2 (mod_cast l) : (e i : ℤ) ≤ ⌊c * σ.N i⌋)
  exact le_iSup_of_le () (columns_le_columns.2 ⟨(ℓ : Cl) ^ j • 1, Entries.one.smul (pow_mem (natCast_mem ..) _), by
    simp [ellPow, ← ej, zpow_add₀ l_ne, smul_smul, mul_comm (_ ^ j)]⟩)

theorem Thin.len_unit_le (Λ : Thin ι η V) (d : Disjoint R.sites T.sites) (oR : ordOp K R (fun _ => 1) = 1) (oT : ordOp K T (fun _ => 1) = 1) (p : 0 < η) (pc : 0 ≤ c)
    {U A : ∀ i, Matrix (n i) (n i) (MvPowerSeries ι Cl)} {g} {r : J → _} (h : Coefs η (fun i => U i * A i) g r) (ig : IsInt g) (ir : ∀ j, IsInt (r j)) (e : ∀ i, (A i).map (·.coeff 0) = g i)
    (u : ∀ᶠ i in σ.𝒰, ∃ e : ℕ, e ≤ c * σ.N i ∧ (U i).map (·.coeff 0) = (ℓ : Cl) ^ e • 1) (θ) :
    len (ordOp K T g).lattice (ball θ ⊔ cols K T r ⊔ (ordOp K (R.tens T d) (Λ.mat fun i => U i * A i)).lattice) ≤ len (ball 0) (ball c ⊔ (ball θ ⊔ cols K T r)) := by
  obtain ⟨k, u⟩ := Filter.skolem.1 u
  obtain ⟨int, le⟩ := twist_le_lattice (K := K) (T := T) (u.mono fun _ h => h.1) ig
  have := Λ.len_le (I := Unit) d oR oT p (fun _ => h) ig ir (fun _ => int.ordinary) (u.mono fun i u _ =>
    (Matrix.map_mul (f := MvPowerSeries.constantCoeff)).trans ((congrArg₂ _ u.2 (e i)).trans (by simp))) θ
  have l := Bop.norm_le_one_iff.1 (ig.norm_le (K := K) T)
  simp only [cols.eq_1 (J := Unit), univ_unique, sup_singleton] at this
  exact this.trans ((len_mono_right _ (by order) (within_of l (le_sup_of_le_right le_sup_left))).trans (len_twist_le l le_sup_left pc))

theorem Deep.isInt (d : Deep C Y z) (Λ : Thin (Var P) η V) {𝕜} {a : P → ∀ i, Matrix (n i) (n i) Cl} (h : ∀ i u v, (a · i u v) ∈ Integral 𝕜 Y) : IsInt (actOn (Λ.at C z) a) :=
  let ⟨𝕜', b, l, k⟩ := (Λ.bound.and ((eventually_ge_atTop 𝕜).and (Coef.eventually_has z))).exists
  ⟨𝕜', b.mono fun i b u v => b 1 _ (d.bound ((h i u.2 v.2).1.mono l) k (h i u.2 v.2).2) u.1 v.1⟩

theorem act_lattice_comm {a b : Bop K} (h : Commute a b) : a.val.act b.lattice = b.val.act a.lattice := by rw [← Bop.lattice_mul, h.eq, Bop.lattice_mul]

theorem cost_colength_bot_eq_size_mul_len (p : Fibre σ α) {T : Chart p.Row} (o : ordOp K T (fun _ => 1) = 1) (θ) :
    p.cost (ball θ : K.Mod Unit) (fun _ => ⊥) = p.size * len (ball 0) (ball θ ⊔ cols K T p.rel) := by
  rw [p.cost_colength_eq_of_fits (R := T) ⟨o, lies_ball .., fun _ => by simp⟩]; simp [Fibre.sum, cols]

def image (M : Motion σ α Y) (R : Chart fun i => V i × M.Row i) (μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl) (Z : α → K.Mod Unit) : K.Mod Unit :=
  (cols K R fun j => actOn μ (M.rel j)) ⊔ univ.sup fun a => (ordOp K R (actOn μ (M.gen a))).val.act (Z a)

theorem trivial_mono {M : Motion σ α Y} {s 𝕜 i W} (h : M.Trivial C η ε z s 𝕜 i W) {D} (l : C ≤ D) : ∃ W, M.Trivial D η ε z s 𝕜 i W := by
  obtain ⟨k, rfl⟩ := exists_add_of_le l
  let φ := (MvPowerSeries.rescale fun _ : Var P => (ℓ : Cl) ^ k).mapMatrix (m := M.Row i)
  have e (A d) : (φ A).map (·.coeff d) = ((ℓ : Cl) ^ k) ^ d.degree • A.map (·.coeff d) := by
    ext; exact (MvPowerSeries.coeff_rescale ..).trans (congrArg (· * _) (prod_pow_eq_pow_sum ..))
  have m (j : ℕ) := pow_mem (pow_mem (natCast_mem 𝕜.int ℓ) k) j
  have le (a d) : 𝕜.columns ((φ W * expand (C + k) z a).map (·.coeff d)) ≤ 𝕜.columns ((W * expand C z a).map (·.coeff d)) := by
    rw [show expand (C + k) z a = φ (expand C z a) from Matrix.ext fun _ _ => by simp [φ, expand, MvPowerSeries.rescale_rescale, Pi.mul_def, pow_add], ← map_mul, e]
    exact columns_le_columns.2 ⟨_, Entries.one.smul (m d.degree), by simp⟩
  exact ⟨φ W, by simpa only [e, map_zero, pow_zero, one_smul] using h.zero, fun d => e W d ▸ (h.int d).smul (m _), fun a _ l => (le ..).trans (h.gen a l),
    fun j _ l => (le ..).trans (h.rel j l)⟩

theorem near_spared {M : Motion σ α Y} (deep : Deep C Y z) (m : z ∈ Y) {s} (is : IsInt s) {𝕜 δ} (triv : ∀ᶠ i in σ.𝒰, ∃ U, M.Trivial C η δ z s 𝕜 i U) (pη : 0 < η) (pδ : 0 ≤ δ)
    (Λ : Thin (Var P) η V) {T : Chart M.Row} (d : Disjoint R.sites T.sites) (oR : ordOp K R (fun _ => 1) = 1) (oT : ordOp K T (fun _ => 1) = 1)
    (short : len (ball 0) (ball δ ⊔ (ball θ ⊔ cols K T (M.spared m is).rel)) ≤ c)
    (le : len (ball 0) (ball θ ⊔ cols K T (M.rel · z)) ≤ len (ball 0) (ball θ ⊔ cols K T (M.spared m is).rel) + c)
    (b : Option α → Bop K) (hb : ∀ a, ‖b a‖ ≤ 1 ∧ (b a).On (↑(R.tens T d).sites)ᶜ) (big : ball θ ≤ (b none).lattice) :
    |len (ball 0) ((b none).lattice ⊔ image M (R.tens T d) (Λ.at C z) fun a => (b a).lattice) -
      len (ball 0) ((b none).lattice ⊔ (M.spared m is).sum T fun a => (b a).lattice)| ≤ (card (Option α) + 1) * c := by
  obtain ⟨W, triv⟩ := Filter.skolem.1 triv
  obtain ⟨𝕜', int⟩ := M.int
  have ir := (M.spared m is).int_rel
  have cW : Coefs η W (fun _ => 1) (M.spared m is).rel := .of_int (triv.mono fun _ h => h.int)
  have iW := Λ.isInt cW .one ir
  have iA (j) := deep.isInt Λ (int j)
  have zero (j i) : (expand C z (Sum.elim M.rel M.gen j · i)).map (·.coeff 0) = Sum.elim M.rel M.gen j z i := by
    ext u v; exact (coeff_seriesAt C z (Sum.elim M.rel M.gen j · i u v) 0).trans (by simp [(int j i u v).1.constantCoeff_taylor])
  have mul (j) : (ordOp K (R.tens T d) (Λ.mat W)).val.act (ordOp K (R.tens T d) (actOn (Λ.at C z) (Sum.elim M.rel M.gen j))).lattice =
      (ordOp K (R.tens T d) (Λ.mat fun i => W i * expand C z (Sum.elim M.rel M.gen j · i))).lattice := by
    rw [← Bop.lattice_mul, ← ordOp_mul _ iW.ordinary (iA j).ordinary, Λ.mat_mul]; rfl
  have co := (Λ.len_unit_le (U := W) (A := fun _ => 1) d oR oT pη pδ (by simpa only [Matrix.mul_one] using cW) .one ir (fun _ => Matrix.map_one _ rfl (by simp))
    (triv.mono fun _ h => h.zero) θ).trans short
  simp only [mul_one, oT, Bop.lattice_one] at co
  have lW := Bop.norm_le_one_iff.1 (iW.norm_le (K := K) (R.tens T d))
  have cb (a) := (hb a).2.commute_ordOp (R.tens T d) disjoint_compl_left
  have cb' (a) := (hb a).2.commute_ordOp T (disjoint_compl_left.mono_right (by simp))
  refine le_of_eq_of_le ?_ <| len_compare (θ := θ) (c := c) (N := ball θ ⊔ cols K T (M.spared m is).rel) (N' := ball θ ⊔ cols K (R.tens T d) fun j => actOn (Λ.at C z) (M.rel j))
    (G := (·.elim (ball 0) fun a => (ordOp K T (M.gen a z)).lattice)) (G' := (·.elim (ball 0) fun a => (ordOp K (R.tens T d) (actOn (Λ.at C z) (M.gen a))).lattice))
    (ordOp K (R.tens T d) (Λ.mat W)).val (fun a => (b a).val) le_sup_left le_sup_left (fun a => ⟨Bop.norm_le_one_iff.1 (hb a).1, ((cb a _).map Bop.val).symm, ?_⟩) ?_
    (Option.rec ⟨le_rfl, le_rfl⟩ fun a => ⟨Bop.norm_le_one_iff.1 ((M.isInt m (.inr a)).norm_le _), Bop.norm_le_one_iff.1 ((iA (.inr a)).norm_le _)⟩) lW
    ?_ co (le_trans ?_ le)
  · have e (G N : K.Mod Unit) : (b none).val.act (ball 0) ⊔ G ⊔ (ball θ ⊔ N) = (b none).lattice ⊔ (N ⊔ G) := by rw [← Bop.lattice]; order
    simp only [image, Fibre.sum, cols, sup_option (ι := α), Option.elim_none, Option.elim_some, e, act_lattice_comm (cb _ _), act_lattice_comm (cb' _ _)]
  · rw [act_sup, cols, act_finsetSup]
    exact sup_le_sup (by simpa using Divisible.act_le (Bop.norm_le_one_iff.1 (hb a).1) θ)
      (sup_mono_fun fun j _ => by rw [← Bop.lattice_mul, (cb' a _).eq]; exact Bop.lattice_mul_le _ (hb a).1)
  · rw [act_sup, cols, act_finsetSup]
    refine sup_le_sup (by simpa using Divisible.act_le lW θ) (Finset.sup_le fun j _ => (mul (.inl j)).trans_le ?_)
    exact (Λ.lattice_le d oR (.of_field (triv.mono fun i h e l => le_sup_of_le_right ((h.rel j l).trans (iSup_option fun j => 𝕜.columns ((M.spared m is).rel j i)).ge))) .zero ir).trans (by simp)
  · rintro (_ | a)
    · exact ⟨le_sup_of_le_left lW, co⟩
    have k : Coefs η (fun i => W i * expand C z (M.gen a · i)) (M.gen a z) (M.spared m is).rel := .of_field (triv.mono fun i h e l => by rw [iSup_option]; exact h.gen a l)
    have e := mul (.inr a)
    dsimp only [Option.elim, Sum.elim_inr] at e ⊢; rw [e]
    exact ⟨(Λ.lattice_le d oR k (M.isInt m (.inr a)) ir).trans (sup_le_sup_left le_sup_right _),
      (Λ.len_unit_le d oR oT pη pδ k (M.isInt m (.inr a)) ir (zero (.inr a)) (triv.mono fun _ h => h.zero) θ).trans short⟩
  obtain ⟨𝕜₂, l, k⟩ := ((eventually_ge_atTop 𝕜').and (Coef.eventually_has z)).exists
  have := Λ.len_le (r := Empty.elim) (A := fun j i => expand C z (M.rel j · i)) d oR oT pη (fun j => .of_int (𝕜 := 𝕜₂) (.of_forall fun i e u v =>
    deep.bound (r := 1) ((int (.inl j) i u v).1.mono l) k (int (.inl j) i u v).2 e)) .one (·.elim) (fun j => (M.isInt m (.inl j)).ordinary) (.of_forall fun i j => zero (.inl j) i) θ
  simp only [oT, Bop.lattice_one, cols.eq_1 (J := Empty), univ_eq_empty, sup_empty, sup_bot_eq] at this; exact this

theorem near_of_presents {M : Motion σ α Y} {p} (h : M.Presents K p θ ε) (t : 0 ≤ θ) (pε : 0 ≤ ε) (inn : Inner U Y) : ∃ η₀ > 0, ∀ᶠ C in atTop, ∀ η ≤ η₀,
    ∀ {V : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (Λ : Thin (Var P) η V) {R : Chart V} {T : Chart M.Row} (d), ordOp K R (fun _ => 1) = 1 →
      ordOp K T (fun _ => 1) = 1 → ∀ z ∈ U, ∀ Z : Option α → K.Mod Unit, (∀ a, Z a ≤ ball 0 ∧ Lies (↑(R.tens T d).sites)ᶜ (Z a)) → ball θ ≤ Z none →
        |M.size * len (ball 0) (Z none ⊔ image M (R.tens T d) (Λ.at C z) (Z ·)) - (p z).cost (Z none) (Z ·)| ≤ (2 * card α + 5) * ε := by
  obtain ⟨C₀, η₀, pη, slow⟩ := h.slow
  refine ⟨η₀, pη, ?_⟩
  filter_upwards [inn.deep, eventually_ge_atTop C₀] with C deep lC η lη V _ _ Λ R T d oR oT z mz Z hZ big
  choose b on e using fun a => Bop.exists_lattice_off (R.tens T d).sites.countable_toSet (hZ a).2 (within_of (hZ a).1 le_rfl)
  obtain rfl := funext e
  have hb (a) := And.intro (Bop.norm_le_one_iff.2 (hZ a).1) (on a)
  have m := inn.subset mz
  obtain ⟨s, is, low, 𝕜, triv⟩ := slow z m
  obtain ⟨Λ', e⟩ := Λ.exists_scale (C := C) le_rfl lη
  have le {p q : Fibre σ α} (h : p.ThetaConfigurationLe K q θ ε) {X : K.Mod Unit} {Z} (a : ball θ ≤ X) (b c) : p.cost X Z ≤ q.cost X Z + ε :=
    (h a b c).trans (add_le_add le_rfl (mul_le_of_le_one_right pε ((gens_le_rk ..).trans (by simp))))
  have ps := M.size_pos
  have pp := (p z).size_pos
  have lb (a) := Bop.norm_le_one_iff.1 (hb a).1
  have sub : cols K T (M.rel · z) ≤ cols K T (M.spared m is).rel := Finset.sup_le fun j _ => le_cols T (M.spared m is).rel (some j)
  have key := near_spared (θ := θ) (c := 2 * ε / M.size) (deep z mz) m is (triv.mono fun i ⟨_, h⟩ => trivial_mono h lC) pη (by positivity) Λ' d oR oT ?_ ?_ b hb big
  · have off (a) : Lies (↑T.sites)ᶜ (b a).lattice := ((hb a).2.mono (by simp)).lattice
    have x := le low big (lb _) (lb <| some ·)
    have y := le (h.le z m) big (lb _) (lb <| some ·)
    rw [(M.spared m is).cost_colength_eq_of_fits ⟨oT, off _, fun _ => off _⟩ (within_of le_rfl big)] at x
    rw [(M.fibre m).cost_colength_eq_of_fits ⟨oT, off _, fun _ => off _⟩ (within_of le_rfl big)] at y
    have k := mul_le_mul_of_nonneg_left (len_mono_right (Z := (b none).lattice ⊔ (M.fibre m).sum T fun a => (b a).lattice)
      (Y := (b none).lattice ⊔ (M.spared m is).sum T fun a => (b a).lattice) (ball 0) (sup_le_sup_left (sup_le_sup_right sub _) _) (within_of le_rfl (le_sup_of_le_left big))) ps.le
    rw [e, ← mul_div_assoc, le_div_iff₀ ps, ← abs_of_pos ps, ← abs_mul, Fintype.card_option, abs_le] at key
    dsimp only at x y; push_cast at key; exact abs_le.2 ⟨by linarith, by linarith⟩
  · have q : 0 ≤ ε / (p z).size ⊓ θ := by positivity
    have y := (le (h.le z m) (Z := fun _ => ⊥) (ball_le_ball inf_le_right) (ball_le_ball q) fun _ => bot_le).trans (add_le_add ((p z).cost_colength_le₂ _ _) le_rfl)
    rw [cost_colength_bot_eq_size_mul_len _ oT, len_ball_ball q] at y
    rw [le_div_iff₀' ps]; refine le_trans (mul_le_mul_of_nonneg_left (len_mono_right _ ?_ (within_of le_rfl le_sup_left)) ps.le) (y.trans ?_)
    · rcases min_choice (ε / (p z).size) θ with e | e <;> rw [e] <;> dsimp only <;> order
    · grw [inf_le_left]; simp [mul_div_cancel₀ _ pp.ne', two_mul]
  have x := le low (Z := fun _ => ⊥) le_rfl (ball_le_ball t) fun _ => bot_le
  have y := le (h.le z m) (Z := fun _ => ⊥) le_rfl (ball_le_ball t) fun _ => bot_le
  rw [cost_colength_bot_eq_size_mul_len (M.spared m is) oT] at x; rw [cost_colength_bot_eq_size_mul_len (M.fibre m) oT] at y
  rw [← sub_le_iff_le_add', le_div_iff₀ ps]; dsimp only at x y ⊢; linarith

theorem isLength_of_presents {p : P → Fibre σ α} {Z : α → K.Mod Unit} (l : ∀ a, Z a ≤ ball 0) (h : ∀ θ ≥ 0, ∀ ε > 0, ∃ M : Motion σ α Y, M.Presents K p θ ε)
    (i : Inner U Y) : IsLength K U fun θ z => (p z).cost (ball θ) Z := fun Θ t ε₀ pε => by
  classical
  obtain ⟨ε, pε, lε⟩ := exists_pos_mul_lt pε (2 * card α + 5)
  obtain ⟨M, h⟩ := h Θ t ε pε
  obtain ⟨η, pη, near⟩ := near_of_presents h t pε.le i
  obtain ⟨C, near, deep⟩ := (near.and i.deep).exists
  choose b e using fun a => Bop.exists_lattice (Z a) (within_of (l a) le_rfl)
  obtain rfl := funext e
  obtain ⟨S, c, on⟩ := Bop.exists_on_family b
  obtain ⟨T, dT, oT⟩ := M.exists_chart K c
  obtain ⟨𝕜, int⟩ := M.int
  refine ⟨⟨M.Row, T, _, M.Rel ⊕ α, Sum.elim M.rel M.gen, ⟨𝕜, fun j k u v => Integral_anti i.subset (int j k u v)⟩, 1, fun k j => if j = k then Sum.elim 1 b k else 0⟩,
    S, C, η, M.size, M.size, 0, c, pη, M.size_pos.le, fun Λ R d dR oR z m θ mθ => ?_⟩
  have near := near η le_rfl Λ d oR oT z m (·.elim (ball θ) fun a => (b a).lattice) (Option.rec ⟨ball_le_ball mθ.1, lies_ball ..⟩ fun a =>
    ⟨l a, ((on a).mono (by simpa using ⟨dR.subset_compl_right, dT.subset_compl_right⟩)).lattice⟩) (ball_le_ball mθ.2)
  have n (j) := Bop.norm_le_one_iff.1 (((deep z m).isInt Λ (int j)).norm_le (K := K) (R.tens T d))
  simp only [Option.elim] at near
  rw [Deform.len_ball_sup (N := image M _ _ _) (sup_le (Finset.sup_le fun j _ => n (.inl j)) (Finset.sup_le fun a _ => (act_mono _ (l a)).trans (n (.inr a)))) mθ.1, mul_sub] at near
  refine le_trans (le_of_eq ?_) (near.trans lε.le)
  simp [Test.len, image, cols, sup_sum, Bop.lattice_mul]; simp [Bop.lattice]

end

variable [Datum] {R : ℕ} {δ : ℝ≥0}

theorem exists_around_subset (d : 0 < δ) : ∃ δ' > 1, ∀ R z, around R δ' z ⊆ Deform.patch R δ z := by
  refine ⟨NNReal.sqrt (1 + δ), NNReal.one_lt_coe.2 (NNReal.sqrt_one.ge.trans_lt (NNReal.sqrt_lt_sqrt.2 (lt_add_of_pos_right 1 d))), fun R z y m => ⟨m.1, fun j => ?_⟩⟩
  have k {y z : Hs₂} {c : ℝ≥0} (h : ∀ a ∈ walls (P := Hs₂), ‖a (coord y)‖ ≤ c * ‖a (coord z)‖) : ⨆ a, ‖(y j).form a / (z j).form a‖₊ ≤ c := ciSup_le fun a => by
    obtain rfl | n := eq_or_ne a 0
    · simp
    obtain ⟨x, n, u⟩ := exists_norm_smul n
    have h : ‖Hs.wall (x • a) (coord (y j))‖₊ ≤ c * ‖Hs.wall (x • a) (coord (z j))‖₊ :=
      h (fun w => Hs.wall (x • a) fun v => w ⟨j, v⟩) (Set.mem_iUnion.2 ⟨j, Hs.wall (x • a), ⟨x • a, u, rfl⟩, rfl⟩)
    simp only [Hs.wall_coord', map_smul, nnnorm_smul, mul_left_comm c] at h
    rw [nnnorm_div]; exact div_le_of_le_mul₀ zero_le zero_le (le_of_mul_le_mul_left h (nnnorm_pos.2 n))
  exact (mul_le_mul' (k fun a w => (m.2 a w).1) (k fun a w => (m.2 a w).2)).trans_eq (NNReal.mul_self_sqrt _)

theorem isSuper_of_presents {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α : Type} [Fintype α] {p : Hs₂ → Fibre σ α} {Z : α → K.Mod Unit}
    (d : 0 < δ) (l : ∀ a, Z a ≤ ball 0) (h : ∀ z ∈ region Hs₂ (R + 2), ∀ θ ≥ 0, ∀ ε > 0, ∃ M : Motion σ α (Deform.patch (R + 2) δ z), M.Presents K p θ ε) :
    IsSuper (region Hs₂ R) fun θ z => (p z).cost (ball θ) Z := by
  obtain ⟨c, c₁, sub⟩ := exists_around_subset d
  obtain ⟨b, b₁, lb⟩ := exists_between c₁
  obtain ⟨a, a₁, la⟩ := exists_between b₁
  exact .of_around a₁ fun z m => (isLength_of_presents l (h z (region_mono (by omega) m)) ((inner_around (R := R + 1) z (by positivity) lb).mono .rfl (sub _ z))).isSuper
    (inner_around z (by positivity) la) (fun _ _ _ _ => Fibre.cost_colength_nonneg₂ ..) fun y _ => by simpa using (p y).cost_concaveOn_colength ⊥ Z

end SteinbergForms.Length
