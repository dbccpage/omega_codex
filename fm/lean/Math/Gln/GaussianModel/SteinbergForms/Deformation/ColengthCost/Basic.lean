import Gln.GaussianModel.SteinbergForms.Deformation.ColengthCost.OperatorLatticeLengths

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Matrix
open Fintype (card)
open scoped Kronecker

attribute [-instance] NumberField.IsCMField.starRing

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α β : Type} [Fintype α] [Fintype β] {S : Set Site}
  {X X' N : K.Mod Unit} {Y Y' : α → K.Mod Unit} {θ θ' ε ε' : ℝ} {𝕜 : Coef}

abbrev Space.tens (V W : Space σ) : Space σ where
  Row i := V.Row i × W.Row i
  poly := by simpa using V.poly.mul W.poly
  nonempty := (V.nonempty.and W.nonempty).mono fun _ => nonempty_prod.2
  size := V.size * W.size
  size_pos := mul_pos V.size_pos W.size_pos

variable (K) in
theorem Space.exists_chart (V : Space σ) (c : S.Countable) : ∃ R : Chart V.Row, Disjoint S R.sites ∧ ordOp K R (fun _ => 1) = 1 := by
  simpa only [ordOp_eq_one] using exists_chart_one K V.poly V.nonempty c

theorem Space.exists_fits (V : Space σ) (X : K.Mod Unit) (Y : α → K.Mod Unit) (S : Finset Site := ∅) :
    ∃ R : Chart V.Row, Disjoint S R.sites ∧ Fibre.Fits R X Y := by
  obtain ⟨T, t, o⟩ := exists_lies_family fun a : Option α => a.elim X Y
  obtain ⟨R, d, e⟩ := V.exists_chart K (S.countable_toSet.union t)
  rw [Set.disjoint_union_left, Finset.disjoint_coe] at d
  exact ⟨R, d.1, e, Lies.compl (o none) d.2.symm, fun a => Lies.compl (o a) d.2.symm⟩

theorem act_act_le {u a b v : Bop K} (e : u * a = b * v) (o : v.On S) (n : ‖v‖ ≤ 1) (l : Lies Sᶜ X) : u.val.act (a.val.act X) ≤ b.val.act X := by
  rw [← act_mul, ← map_mul, e, map_mul, act_mul]; exact act_mono _ (o.act_le l n)

namespace Fibre
variable (p q : Fibre σ α) {R R' : Chart p.Row}

theorem Fits.tens {V W : Space σ} {R : Chart V.Row} {R' : Chart W.Row} (h : Fits R X Y) (k : Fits R' X Y) (d) : Fits (R.tens R' d) X Y :=
  ⟨ordOp_eq_one.2 (chart_one_tens (ordOp_eq_one.1 h.one) (ordOp_eq_one.1 k.one) d), by simpa using Lies.inter h.base k.base,
    fun a => by simpa using Lies.inter (h.marks a) (k.marks a)⟩

theorem rel_le_sum (R Y j) : (ordOp K R (p.rel j)).lattice ≤ p.sum R Y :=
  le_sup_of_le_left (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)

theorem gen_le_sum (R) (Y : α → K.Mod Unit) (a) : (ordOp K R (p.gen a)).val.act (Y a) ≤ p.sum R Y :=
  le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ a) le_rfl)

theorem act_sum_le (u : K.Map Unit Unit) : u.act (p.sum R Y) ≤ N ↔
    (∀ j, u.act (ordOp K R (p.rel j)).lattice ≤ N) ∧ ∀ a, u.act ((ordOp K R (p.gen a)).val.act (Y a)) ≤ N := by
  simp [sum, act_sup, act_finsetSup]

theorem sum_le : p.sum R Y ≤ N ↔ (∀ j, (ordOp K R (p.rel j)).lattice ≤ N) ∧ ∀ a, (ordOp K R (p.gen a)).val.act (Y a) ≤ N := by simp [sum]

@[gcongr] theorem sum_mono (l : ∀ a, Y a ≤ Y' a) : p.sum R Y ≤ p.sum R Y' :=
  p.sum_le.2 ⟨p.rel_le_sum R _, fun a => (act_mono _ (l a)).trans (p.gen_le_sum ..)⟩

theorem sum_le_ball (l : ∀ a, Y a ≤ ball 0) : p.sum R Y ≤ ball 0 := p.sum_le.2 ⟨fun j => Bop.norm_le_one_iff.1 ((p.int_rel j).norm_le R),
  fun a => (act_mono _ (l a)).trans (Bop.norm_le_one_iff.1 ((p.int_gen a).norm_le R))⟩

theorem lies_sum (r : ↑R.sites ⊆ S) (l : ∀ a, Lies S (Y a)) : Lies S (p.sum R Y) :=
  Class.sup _ (Class.finsetSup _ fun _ _ => ((on_ordOp R _).mono r).lattice) (Class.finsetSup _ fun a _ => Lies.act (l a) ((on_ordOp R _).mono r))

theorem rank_mul_len_le (d : Disjoint R.sites R'.sites) (w : ball 0 ≲ X) (x : Lies (↑(R.tens R' d).sites)ᶜ X) (y : ∀ a, Lies (↑(R.tens R' d).sites)ᶜ (Y a)) :
    (ordOp K R fun _ => 1).rank * len (ordOp K R' fun _ => 1).lattice (X ⊔ p.sum R' Y) ≤
      (ordOp K R' fun _ => 1).rank * len (ordOp K R fun _ => 1).lattice (X ⊔ p.sum R Y) := by
  have k {R R' : Chart p.Row} (d : Disjoint R.sites R'.sites) (x : Lies (↑R.sites)ᶜ X) (y : ∀ a, Lies (↑R.sites)ᶜ (Y a)) :=
    have d := (Finset.disjoint_coe.2 d).subset_compl_left
    len_act_of_on (on_ordOp (K := K) R fun _ => 1) ((on_ordOp R' fun _ => 1).mono d).lattice (Class.sup _ x (p.lies_sum d y))
      (((Bop.lattice_within _).trans w).mono le_rfl le_sup_left)
  rw [← k d (Lies.mono x (by simp)) fun a => Lies.mono (y a) (by simp), ← k d.symm (Lies.mono x (by simp)) fun a => Lies.mono (y a) (by simp)]
  let s (i) : Matrix (p.Row i × p.Row i) (p.Row i × p.Row i) Cl := submatrix 1 id Prod.swap
  have i : IsInt s := IsInt.one.submatrix ..
  have o := i.ordinary
  set u := ordOp K (R.tens R' d) s
  have c {a} (h : IsInt a) : u * ordOp K R' (fun _ => 1) * ordOp K R a = ordOp K R (fun _ => 1) * ordOp K R' a * u := by
    have := h.ordinary
    rw [mul_assoc u, ← (commute_ordOp R R' d ..).eq, ← ordOp_kronecker R R' d, ← ordOp_kronecker R R' d, ← ordOp_mul _, ← ordOp_mul _]
    congr 1; ext i ⟨u, v⟩ ⟨x, y⟩
    simp [s, mul_apply, Fintype.sum_prod_type, one_apply, ite_and]
  have l {a} (h : IsInt a) {Z} (z : Lies (↑(R.tens R' d).sites)ᶜ Z) :
      (u * ordOp K R' fun _ => 1).val.act ((ordOp K R a).val.act Z) ≤ (ordOp K R fun _ => 1).val.act ((ordOp K R' a).val.act Z) := by
    simpa only [map_mul, act_mul] using act_act_le (c h) (on_ordOp ..) (i.norm_le _) z
  have e : ordOp K R (fun _ => 1) * ordOp K R' (fun _ => 1) = ordOp K (R.tens R' d) fun _ => 1 := by rw [← ordOp_kronecker R R' d]; simp
  refine len_le_of_act u.val (Within.act (((Bop.lattice_within _).trans w).mono le_rfl le_sup_left) _) ?_ (le_sup_of_le_left ?_)
  · rw [← act_mul, ← map_mul, act_sup, act_sup]
    refine sup_le_sup ?_ ((p.act_sum_le _).2 ⟨fun j => (l (p.int_rel j) (lies_ball ..)).trans (act_mono _ (p.rel_le_sum ..)),
      fun a => (l (p.int_gen a) (y a)).trans (act_mono _ (p.gen_le_sum ..))⟩)
    have f := (on_ordOp (K := K) R' fun _ => 1).act_le (Lies.mono x (by simp)) (IsInt.one.norm_le _)
    rw [show u = ordOp K R (fun _ => 1) * ordOp K R' (fun _ => 1) * u by rw [e, ordOp_one_mul]]
    simp only [map_mul, act_mul]
    grw [f, (on_ordOp ..).act_le x (i.norm_le _), f]
  · have : u * u = ordOp K (R.tens R' d) fun _ => 1 := by
      rw [← ordOp_mul _]; congr 1; ext i ⟨u, v⟩ ⟨x, y⟩; simp [s, mul_apply, one_apply]
    simp only [← Bop.lattice_mul, ← (commute_ordOp R R' d ..).eq, e]
    rw [ordOp_mul_one, ← this]; exact Bop.lattice_mul_le _ (i.norm_le _)

theorem cost_rank_mul_colength (w : ball 0 ≲ X) (x : Lies (↑R.sites)ᶜ X) (y : ∀ a, Lies (↑R.sites)ᶜ (Y a)) :
    (ordOp K R fun _ => 1).rank * p.cost X Y = p.size * len (ordOp K R fun _ => 1).lattice (X ⊔ p.sum R Y) := by
  have h := (p.exists_fits X Y).imp fun _ => And.right
  obtain ⟨T, d, t⟩ := p.exists_fits X Y (R.sites ∪ h.choose.sites)
  have k {R : Chart p.Row} (d : Disjoint R.sites T.sites) (x : Lies (↑R.sites)ᶜ X) (y : ∀ a, Lies (↑R.sites)ᶜ (Y a)) :=
    (p.rank_mul_len_le (Y := Y) d w (by simpa using Lies.inter x t.base) fun a => by simpa using Lies.inter (y a) (t.marks a)).antisymm
      (p.rank_mul_len_le d.symm w (by simpa using Lies.inter t.base x) fun a => by simpa using Lies.inter (t.marks a) (y a))
  rw [Finset.disjoint_union_left] at d
  have a := k d.1 x y
  have b := k d.2 h.choose_spec.base h.choose_spec.marks
  simp only [t.one, h.choose_spec.one, Bop.rank_one, one_mul, Bop.lattice_one] at a b
  rw [cost, dite_eq_left h, ← a, ← b, mul_left_comm]

theorem cost_colength_eq_of_fits (f : Fits R X Y) (w : ball 0 ≲ X := by within) : p.cost X Y = p.size * len (ball 0) (X ⊔ p.sum R Y) := by
  simpa [f.one] using p.cost_rank_mul_colength w f.base f.marks

theorem cost_colength_nonneg₂ (X : K.Mod Unit) (Y) : 0 ≤ p.cost X Y := by
  unfold cost; split_ifs; exacts [mul_nonneg p.size_pos.le (len_nonneg ..), le_rfl]

theorem exists_fits₂ (X X' : K.Mod Unit) (Y Y' : α → K.Mod Unit) : ∃ R : Chart p.Row, Fits R X Y ∧ Fits R X' Y' :=
  let ⟨R, _, f⟩ := p.exists_fits X fun a : Option (α ⊕ α) => a.elim X' (Sum.elim Y Y')
  ⟨R, ⟨f.one, f.base, fun a => f.marks (some (.inl a))⟩, f.one, f.marks none, fun a => f.marks (some (.inr a))⟩

theorem cost_parameter_antitone_bound (x : X ≤ X') (y : ∀ a, Y a ≤ Y' a ⊔ X') (w : ball 0 ≲ X := by within) : p.cost X' Y' ≤ p.cost X Y := by
  obtain ⟨R, f, g⟩ := p.exists_fits₂ X X' Y Y'
  rw [p.cost_colength_eq_of_fits f, p.cost_colength_eq_of_fits g (w.mono le_rfl x)]
  refine mul_le_mul_of_nonneg_left (len_mono_right _ (sup_le (le_sup_of_le_left x) (p.sum_le.2 ⟨fun _ => le_sup_of_le_right (p.rel_le_sum ..), fun a => ?_⟩))) p.size_pos.le
  grw [y a, act_sup, p.gen_le_sum R Y', (on_ordOp ..).act_le g.base ((p.int_gen a).norm_le R), sup_comm]

theorem cost_colength_le₂ (X : K.Mod Unit) (Y) (w : ball 0 ≲ X := by within) : p.cost X Y ≤ p.size * len (ball 0) X := by
  obtain ⟨R, -, f⟩ := p.exists_fits X Y
  rw [p.cost_colength_eq_of_fits f]; exact mul_le_mul_of_nonneg_left (len_mono_right _ le_sup_left) p.size_pos.le

theorem within_of_le (h : ball θ ≤ X) : ball 0 ≲ X := ⟨θ, by simpa⟩

variable {p q} {s : Fibre σ α}

protected theorem ThetaConfigurationLe.refl (p : Fibre σ α) (θ) : p.ThetaConfigurationLe K p θ 0 := fun _ _ _ _ _ => by simp

protected theorem ThetaConfigurationLe.trans (h : p.ThetaConfigurationLe K q θ ε) (k : q.ThetaConfigurationLe K s θ ε') : p.ThetaConfigurationLe K s θ (ε + ε') := fun _ _ a b c => by linarith [h a b c, k a b c]

theorem ThetaConfigurationLe.mono (h : p.ThetaConfigurationLe K q θ ε) (e : ε ≤ ε') : p.ThetaConfigurationLe K q θ ε' := fun X _ a b c => by have := gens_nonneg (ball 0) X; grw [h a b c, e]

theorem ThetaConfigurationLe.depth (h : p.ThetaConfigurationLe K q θ ε) (e : θ' ≤ θ) : p.ThetaConfigurationLe K q θ' ε := fun _ _ a => h (a.trans' (by gcongr))

theorem ThetaConfigurationLe.of_forall (h : ∀ ε' > ε, p.ThetaConfigurationLe K q θ ε') : p.ThetaConfigurationLe K q θ ε := fun X Y a b c =>
  ge_of_tendsto (x := 𝓝[>] ε) (f := fun ε => q.cost X Y + ε * gens (ball 0) X) ((Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ e => h _ e a b c)

protected theorem Near.refl (p : Fibre σ α) (θ) : p.Near K p θ 0 := ⟨.refl .., .refl ..⟩

protected theorem Near.symm (h : p.Near K q θ ε) : q.Near K p θ ε := And.symm h

protected theorem Near.trans (h : p.Near K q θ ε) (k : q.Near K s θ ε') : p.Near K s θ (ε + ε') := ⟨h.1.trans k.1, add_comm ε ε' ▸ k.2.trans h.2⟩

theorem Near.mono (h : p.Near K q θ ε) (e : ε ≤ ε') : p.Near K q θ ε' := ⟨h.1.mono e, h.2.mono e⟩

theorem Near.depth (h : p.Near K q θ ε) (e : θ' ≤ θ) : p.Near K q θ' ε := ⟨h.1.depth e, h.2.depth e⟩

theorem Near.of_forall (h : ∀ ε' > ε, p.Near K q θ ε') : p.Near K q θ ε := ⟨.of_forall fun _ e => (h _ e).1, .of_forall fun _ e => (h _ e).2⟩

variable (p q)

abbrev multiple (V : Space σ) : Fibre σ α where
  toSpace := { V.tens p.toSpace with size := p.size, size_pos := p.size_pos }
  gen a i := (1 : Matrix (V.Row i) (V.Row i) Cl) ⊗ₖ p.gen a i
  Rel := p.Rel
  rel j i := (1 : Matrix (V.Row i) (V.Row i) Cl) ⊗ₖ p.rel j i
  int_gen a := IsInt.one.kronecker (p.int_gen a)
  int_rel j := IsInt.one.kronecker (p.int_rel j)

theorem cost_colength_multiple (V : Space σ) (w : ball 0 ≲ X) : (p.multiple V).cost X Y = p.cost X Y := by
  obtain ⟨R', -, g⟩ := V.exists_fits X Y
  obtain ⟨R, d, f⟩ := p.exists_fits X Y R'.sites
  rw [p.cost_colength_eq_of_fits f, (p.multiple V).cost_colength_eq_of_fits (R := R'.tens R d) (g.tens f d)]
  have e {a} (h : IsInt a) := ordOp_one_kronecker (R := R) (ordOp_eq_one.1 g.one) d h.ordinary
  simp only [sum, e (p.int_gen _), e (p.int_rel _)]

theorem near_multiple (V : Space σ) (θ) : (p.multiple V).Near K p θ 0 := by
  constructor <;> intro X Y a _ _ <;> simp [cost_colength_multiple _ _ (within_of_le a)]

def rels (𝕜 : Coef) (θ : ℝ) (i : σ) : Submodule 𝕜.int (p.Row i → Cl) := 𝕜.cube _ (ellPow θ i) ⊔ ⨆ j, 𝕜.columns (p.rel j i)

structure Onto (𝕜 : Coef) (i : σ) (U : Matrix (p.Row i) (q.Row i) Cl) (E : Submodule 𝕜.int (p.Row i → Cl)) : Prop where
  int : Entries 𝕜.int U
  le : E ≤ 𝕜.cube _ 1
  rel (j) : 𝕜.columns (U * q.rel j i) ≤ E
  gen (a) : 𝕜.columns (U * q.gen a i) ≤ E ⊔ 𝕜.columns (p.gen a i)
  onto : 𝕜.cube _ 1 ≤ E ⊔ 𝕜.columns U

theorem le_of_onto (t : Tendsto (fun i => (card (q.Row i) / card (p.Row i) : ℝ)) σ.𝒰 (𝓝 (q.size / p.size)))
    (o : ∀ᶠ i in σ.𝒰, ∀ j, Entries 𝕜.int (p.rel j i))
    (h : ∀ᶠ i in σ.𝒰, ∃ U E, p.Onto q 𝕜 i U E ∧ ordLen E (p.rels 𝕜 θ i) ≤ ε * σ.N i * card (p.Row i)) : p.ThetaConfigurationLe K q θ (2 * ε * p.size) := by
  intro X Y x b y
  have w := within_of_le x
  replace h : ∀ᶠ i in σ.𝒰, ∃ (U : _) (E : Matrix (p.Row i) (p.Row i) Cl), p.Onto q 𝕜 i U (𝕜.columns E) ∧
      ordLen (𝕜.columns E) (p.rels 𝕜 θ i) ≤ ε * σ.N i * card (p.Row i) :=
    h.mono fun i ⟨U, E, h⟩ => by obtain ⟨E, rfl⟩ := exists_columns h.1.le (one_mem _); exact ⟨U, E, h⟩
  obtain ⟨U, h⟩ := skolem.1 h
  obtain ⟨E, h⟩ := skolem.1 h
  have iU : IsInt U := ⟨𝕜, h.mono fun _ h => h.1.int⟩
  have eE : ∀ᶠ i in σ.𝒰, Entries 𝕜.int (E i) := h.mono fun _ h => by simpa using (columns_le_cube' (one_mem 𝕜) one_ne_zero).1 h.1.le
  have iE : IsInt E := ⟨𝕜, eE⟩
  obtain ⟨R, -, f⟩ := Space.exists_fits ⟨fun i => p.Row i ⊕ q.Row i, by simpa using p.poly.add q.poly, p.nonempty.mono fun _ _ => inferInstance, 1, one_pos⟩ X Y
  change Chart fun i => p.Row i ⊕ q.Row i at R
  let l (i) : p.Row i ↪ p.Row i ⊕ q.Row i := .inl
  let r (i) : q.Row i ↪ p.Row i ⊕ q.Row i := .inr
  have lim {κ : σ → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (e : ∀ i, κ i ↪ p.Row i ⊕ q.Row i) :
      Tendsto (fun i => (card (κ i) / (card (p.Row i) + card (q.Row i)) : ℝ)) σ.𝒰 (𝓝 (ordOp K (R.comap e) fun _ => 1).rank) := by
    have := (adic K ⊥).tendsto_top_comap R e
    rw [adic_top, adic_top, ordOp_eq_one.1 f.one] at this
    simpa [Bop.rank] using this
  have ps := p.size_pos
  have n : ∀ᶠ i in σ.𝒰, (0 : ℝ) < card (p.Row i) := p.nonempty.mono fun _ _ => mod_cast Fintype.card_pos
  have r₁ := tendsto_nhds_unique (lim r) ((t.mul (lim l)).congr' (n.mono fun _ n => div_mul_div_cancel₀ n.ne'))
  have r₂ := tendsto_nhds_unique ((lim l).add (lim r)) ((tendsto_const_nhds (x := 1)).congr' (n.mono fun _ n => by field_simp))
  have pos : 0 < (ordOp K (R.comap l) fun _ => 1).rank := (Bop.rank_nonneg _).lt_of_ne' fun e => by simp [r₁, e] at r₂
  set e := (ordOp K (R.comap l) E).lattice
  have e₀ : e ≤ ball 0 := Bop.norm_le_one_iff.1 (iE.norm_le _)
  have we : e ≲ X := (Bop.lattice_within _).trans w
  have A : len e (X ⊔ p.sum (R.comap l) Y) ≤ (ordOp K (R.comap l) fun _ => 1).rank * (2 * ε) * gens (ball 0) X := by
    obtain ⟨Z, z, c⟩ := IsOrdLat.exists_columns (Y := p.rels 𝕜 θ) <| (isOrdLat_cube (.ellPow θ)).sup <| (isOrdLat_cube (c := fun _ => 1)).mono <|
      o.mono fun i o => iSup_le fun j => (columns_le_cube' (one_mem 𝕜) one_ne_zero).2 (by simpa using o j)
    have k := len_lattice_le (K := K) (R.comap l) p.nonempty (a := E) (𝕜 := 𝕜) (θ := θ) (ε := ε) z.ordinary <| by
      filter_upwards [h, c, eE] with i h c e using ⟨e, c ▸ le_sup_left, c ▸ h.2⟩
    have s : (ordOp K (R.comap l) fun i => ellPow θ i • 1).lattice = twist θ (ordOp K (R.comap l) fun _ => 1).lattice := by
      rw [ordOp_smul _ (.ellPow θ), Bop.lattice_mul, act_ellPow]
    have u : (ordOp K (R.comap l) Z).lattice ≤ X ⊔ p.sum (R.comap l) Y := by
      refine (lattice_ordOp_le (𝕜 := 𝕜) _ (b := fun j : Option p.Rel => j.elim (fun i => ellPow θ i • 1) p.rel)
        (Option.rec (by dsimp; fun_prop) fun j => (p.int_rel j).ordinary)
        (c.mono fun i c => by simp only [c, iSup_option, Option.elim, columns_smul_one (ellPow_mem ..)]; rfl)).trans (Finset.sup_le ?_)
      rintro (_ | j) -
      · grw [Option.elim, s, Bop.norm_le_one_iff.1 (IsInt.one.norm_le _)]; exact le_sup_of_le_left (by simpa)
      · exact le_sup_of_le_right (p.rel_le_sum ..)
    have v : e ≲ (ordOp K (R.comap l) Z).lattice := ⟨θ, by
      have := lattice_ordOp_le (K := K) (𝕜 := 𝕜) (a := fun i => ellPow θ i • 1) (R.comap l) (fun _ : Unit => z.ordinary)
        (c.mono fun i c => by simp [c, columns_smul_one (ellPow_mem ..), rels])
      refine le_trans ?_ (by simpa [s] using this); gcongr
      simpa using Bop.lattice_mul_le (ordOp K (R.comap l) fun _ => 1) (iE.norm_le (R.comap l))⟩
    have := gens_nonneg (ball 0) X
    grw [len_mono_right e (sup_le u le_sup_left) (by within),
      len_sup_le_mul_gens (R.comap l).sites.countable_toSet (on_ordOp ..).lattice (on_ordOp ..).lattice f.base v e₀ b, k]
  have B : len (ordOp K (R.comap l) fun _ => 1).lattice (e ⊔ (X ⊔ p.sum (R.comap l) Y)) ≤ len (ordOp K (R.comap r) fun _ => 1).lattice (X ⊔ q.sum (R.comap r) Y) := by
    have m {a} (h : IsInt a) : cross K R l r U * ordOp K (R.comap r) a = cross K R l r fun i => U i * a i := by
      rw [cross_self _ _ h.ordinary, cross_mul _ _ _ _ iU.ordinary h.ordinary]
    refine len_le_of_act (cross K R l r U).val (((Bop.lattice_within _).trans w).mono le_rfl le_sup_left) ?_ ?_
    · rw [act_sup]
      refine sup_le (((on_ordOp ..).act_le f.base (norm_cross R l r iU)).trans (by order)) ((q.act_sum_le _).2 ⟨fun j => le_sup_of_le_left ?_, fun a => ?_⟩)
      · rw [← Bop.lattice_mul, m (q.int_rel j)]
        simpa using lattice_cross_le (K := K) (𝕜 := 𝕜) R l r (a := fun i => U i * q.rel j i) (fun _ : Unit => iE.ordinary) (h.mono fun _ h => by simpa using h.1.rel j)
      · have := lattice_cross_le (K := K) (𝕜 := 𝕜) R l r (a := fun i => U i * q.gen a i) (b := fun j => cond j E (p.gen a))
          (Bool.rec (p.int_gen a).ordinary iE.ordinary) (h.mono fun _ h => by simpa [iSup_bool_eq] using h.1.gen a)
        have s := f.marks a
        have c : (cross K R l r fun i => U i * q.gen a i).On R.sites := on_ordOp R _
        have c₁ : Lies R.sites e := (on_ordOp (R.comap l) E).lattice
        have c₂ : Lies R.sites _ := (on_ordOp (K := K) (R.comap l) (p.gen a)).lattice
        have c₃ := c.lattice
        rw [← act_mul, ← map_mul, m (q.int_gen a), act_eq_mul c s]
        calc _ ≤ (e ⊔ (ordOp K (R.comap l) (p.gen a)).lattice) * Y a := smul_le_left (by simpa using this) ⟨_, c₃, s⟩ ⟨_, Class.sup _ c₁ c₂, s⟩
          _ ≤ _ := by
            rw [sup_mul_eq ⟨_, c₁, s⟩ ⟨_, c₂, s⟩, ← act_eq_mul (on_ordOp (R.comap l) (p.gen a)) s]
            exact sup_le_sup ((mul_le_inf e₀ (y a) ⟨_, c₁, s⟩).trans inf_le_left) (le_sup_of_le_right (p.gen_le_sum ..))
    · obtain ⟨V, v⟩ := skolem.1 <| show ∀ᶠ i in σ.𝒰, ∃ V : Matrix (q.Row i) (p.Row i) Cl, Entries 𝕜.int V ∧ 𝕜.columns (1 - U i * V) ≤ 𝕜.columns (E i) from
        h.mono fun i h => by
          obtain ⟨a, b, x, y, e⟩ := exists_add_of_columns_le (columns_one.trans_le h.1.onto)
          obtain ⟨V, v, rfl⟩ := columns_le_columns.1 y
          exact ⟨V, v, by simpa [← e]⟩
      have iV : IsInt V := ⟨𝕜, v.mono fun _ => And.left⟩
      have := iV.ordinary; have := iU.ordinary
      have k : (ordOp K (R.comap l) fun _ => 1) = cross K R l r U * cross K R r l V + ordOp K (R.comap l) fun i => 1 - U i * V i := by
        rw [cross_mul _ _ _ _ ‹_› ‹_›, ← cross_self _ _ (by fun_prop), ← ordOp_add _]; simp
      rw [← Bop.lattice_mul, m .one, k]
      refine (Bop.lattice_add_le ..).trans (sup_le_sup (by simpa using Bop.lattice_mul_le _ (norm_cross R r l iV)) (le_sup_of_le_left ?_))
      simpa using lattice_ordOp_le (K := K) (𝕜 := 𝕜) (a := fun i => 1 - U i * V i) (R.comap l) (fun _ : Unit => iE.ordinary) (v.mono fun _ v => by simpa using v.2)
  have w' := (ordOp K (R.comap l) fun _ => 1).lattice_within.trans w
  have C := len_triangle (ordOp K (R.comap l) fun _ => 1).lattice (e ⊔ (X ⊔ p.sum (R.comap l) Y)) (X ⊔ p.sum (R.comap l) Y)
  have D := q.cost_rank_mul_colength (R := R.comap r) w f.base f.marks
  have qs := q.size_pos
  refine le_of_mul_le_mul_left ?_ pos
  grw [p.cost_rank_mul_colength (R := R.comap l) w f.base f.marks, C, len_sup, A, B, (eq_inv_mul_iff_mul_eq₀ qs.ne').2 D.symm, r₁]
  exact le_of_eq (by field_simp)

end Fibre
end SteinbergForms.Deform
