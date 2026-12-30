import Gln.GaussianModel.SteinbergForms.Deformation.ColengthCost.Basic

noncomputable section

namespace SteinbergForms.Deform.Fibre

open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Matrix
open Fintype (card)

attribute [-instance] NumberField.IsCMField.starRing

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α : Type} [Fintype α] {θ ε : ℝ} {𝕜 : Coef} (p q : Fibre σ α)

structure Maps (𝕜 : Coef) (i : σ) (U : Matrix (p.Row i) (q.Row i) Cl) (E : Submodule 𝕜.int (p.Row i → Cl)) (θ e : ℝ) : Prop where
  int : Entries 𝕜.int U
  le : E ≤ 𝕜.cube _ 1
  rels : p.rels 𝕜 θ i ≤ E
  rel (j : q.Rel) : 𝕜.columns (U * q.rel j i) ≤ E
  gen (a : α) : 𝕜.columns (U * q.gen a i) ≤ E ⊔ 𝕜.columns (p.gen a i)
  thin : ordLen E (p.rels 𝕜 θ i) ≤ e
  onto : ordLen (𝕜.cube _ 1) (E ⊔ 𝕜.columns U) ≤ e

theorem le_of_maps (t : Tendsto (fun i => (card (q.Row i) / card (p.Row i) : ℝ)) σ.𝒰 (𝓝 (q.size / p.size)))
    (o : ∀ᶠ i in σ.𝒰, ∀ j, Entries 𝕜.int (p.rel j i))
    (h : ∀ᶠ i in σ.𝒰, ∃ U E, p.Maps q 𝕜 i U E θ (ε * σ.N i * card (p.Row i))) : p.ThetaConfigurationLe K q θ (4 * ε * p.size) := by
  intro X Y x b y
  have w := within_of_le x
  replace h : ∀ᶠ i in σ.𝒰, ∃ (U : _) (E : Matrix (p.Row i) (p.Row i) Cl), p.Maps q 𝕜 i U (𝕜.columns E) θ (ε * σ.N i * card (p.Row i)) :=
    h.mono fun i ⟨U, E, h⟩ => by obtain ⟨E, rfl⟩ := exists_columns h.le (one_mem _); exact ⟨U, E, h⟩
  obtain ⟨U, h⟩ := skolem.1 h
  obtain ⟨E, h⟩ := skolem.1 h
  have iU : IsInt U := ⟨𝕜, h.mono fun _ h => h.int⟩
  have eE : ∀ᶠ i in σ.𝒰, Entries 𝕜.int (E i) := h.mono fun _ h => by simpa using (columns_le_cube' (one_mem 𝕜) one_ne_zero).1 h.le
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
      filter_upwards [h, c, eE] with i h c e using ⟨e, c ▸ le_sup_left, c ▸ h.thin⟩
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
  have B : len (cross K R l r U).lattice (e ⊔ (X ⊔ p.sum (R.comap l) Y)) ≤ len (ordOp K (R.comap r) fun _ => 1).lattice (X ⊔ q.sum (R.comap r) Y) := by
    have m {a} (h : IsInt a) : cross K R l r U * ordOp K (R.comap r) a = cross K R l r fun i => U i * a i := by
      rw [cross_self _ _ h.ordinary, cross_mul _ _ _ _ iU.ordinary h.ordinary]
    refine len_le_of_act (cross K R l r U).val (((Bop.lattice_within _).trans w).mono le_rfl le_sup_left) ?_ ?_
    · rw [act_sup]
      refine sup_le (((on_ordOp ..).act_le f.base (norm_cross R l r iU)).trans (by order)) ((q.act_sum_le _).2 ⟨fun j => le_sup_of_le_left ?_, fun a => ?_⟩)
      · rw [← Bop.lattice_mul, m (q.int_rel j)]
        simpa using lattice_cross_le (K := K) (𝕜 := 𝕜) R l r (a := fun i => U i * q.rel j i) (fun _ : Unit => iE.ordinary) (h.mono fun _ h => by simpa using h.rel j)
      · have := lattice_cross_le (K := K) (𝕜 := 𝕜) R l r (a := fun i => U i * q.gen a i) (b := fun j => cond j E (p.gen a))
          (Bool.rec (p.int_gen a).ordinary iE.ordinary) (h.mono fun _ h => by simpa [iSup_bool_eq] using h.gen a)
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
    · rw [← Bop.lattice_mul, m .one]; simp
  have A' : len (ordOp K (R.comap l) fun _ => 1).lattice ((cross K R l r U).lattice ⊔ (e ⊔ (X ⊔ p.sum (R.comap l) Y))) ≤
      (ordOp K (R.comap l) fun _ => 1).rank * (2 * ε) * gens (ball 0) X := by
    obtain ⟨Z, c⟩ := skolem.1 <| h.mono fun i h => exists_columns (sup_le h.le ((columns_le_cube' (a := U i) (one_mem 𝕜) one_ne_zero).2 (by simpa using h.int))) (one_mem _)
    obtain ⟨V, v⟩ := skolem.1 <| show ∀ᶠ i in σ.𝒰, ∃ V : Matrix (q.Row i) (p.Row i) Cl, Entries 𝕜.int V ∧ 𝕜.columns (Z i - U i * V) ≤ 𝕜.columns (E i) from
      c.mono fun i c => by
        obtain ⟨a, b, x, y, e⟩ := exists_add_of_columns_le c.le
        obtain ⟨V, v, rfl⟩ := columns_le_columns.1 y
        exact ⟨V, v, by simpa [← e]⟩
    have iV : IsInt V := ⟨𝕜, v.mono fun _ => And.left⟩
    have iZ : IsInt Z := ⟨𝕜, by
      filter_upwards [h, v] with i h v
      simpa using ((columns_le_cube' (one_mem 𝕜) one_ne_zero).1 (v.2.trans h.le)).add (h.int.mul v.1)⟩
    have := iV.ordinary; have := iU.ordinary; have z := iZ.ordinary
    have d : ∀ᶠ i in σ.𝒰, 𝕜.cube _ (ellPow θ i) ≤ 𝕜.columns (Z i) := by
      filter_upwards [h, c] with i h c using c ▸ le_sup_of_le_left (le_sup_left.trans h.rels)
    have k := len_lattice_le (K := K) (R.comap l) p.nonempty (a := fun _ => 1) (𝕜 := 𝕜) (θ := θ) (ε := ε) z <| by
      filter_upwards [h, c, d] with i h c d using ⟨.one, d, by simpa [c] using h.onto⟩
    have u : (ordOp K (R.comap l) Z).lattice ≤ (cross K R l r U).lattice ⊔ e := by
      have k : ordOp K (R.comap l) Z = cross K R l r U * cross K R r l V + ordOp K (R.comap l) fun i => Z i - U i * V i := by
        rw [cross_mul _ _ _ _ ‹_› ‹_›, ← cross_self _ _ (by fun_prop), ← ordOp_add _]; simp
      rw [k]
      refine (Bop.lattice_add_le ..).trans (sup_le_sup (by simpa using Bop.lattice_mul_le _ (norm_cross R r l iV)) ?_)
      simpa using lattice_ordOp_le (K := K) (𝕜 := 𝕜) (a := fun i => Z i - U i * V i) (R.comap l) (fun _ : Unit => iE.ordinary) (v.mono fun _ v => by simpa using v.2)
    have v : (ordOp K (R.comap l) fun _ => 1).lattice ≲ (ordOp K (R.comap l) Z).lattice := ⟨θ, by
      have := lattice_ordOp_le (K := K) (𝕜 := 𝕜) (a := fun i => ellPow θ i • 1) (R.comap l) (fun _ : Unit => z)
        (d.mono fun i d => by simpa [columns_smul_one (ellPow_mem ..)])
      rw [ordOp_smul _ (.ellPow θ), Bop.lattice_mul, act_ellPow] at this
      simpa using this⟩
    have := gens_nonneg (ball 0) X
    grw [len_mono_right _ (show (ordOp K (R.comap l) Z).lattice ⊔ X ≤ _ by order) (by within),
      len_sup_le_mul_gens (R.comap l).sites.countable_toSet (on_ordOp ..).lattice (on_ordOp ..).lattice f.base v (Bop.norm_le_one_iff.1 (IsInt.one.norm_le _)) b, k]
  have w' := (ordOp K (R.comap l) fun _ => 1).lattice_within.trans w
  have w'' := (cross K R l r U).lattice_within.trans w
  have C := len_triangle (ordOp K (R.comap l) fun _ => 1).lattice (e ⊔ (X ⊔ p.sum (R.comap l) Y)) (X ⊔ p.sum (R.comap l) Y)
  have C' := len_triangle (ordOp K (R.comap l) fun _ => 1).lattice ((cross K R l r U).lattice ⊔ (e ⊔ (X ⊔ p.sum (R.comap l) Y))) (e ⊔ (X ⊔ p.sum (R.comap l) Y))
  have D := q.cost_rank_mul_colength (R := R.comap r) w f.base f.marks
  have qs := q.size_pos
  refine le_of_mul_le_mul_left ?_ pos
  grw [p.cost_rank_mul_colength (R := R.comap l) w f.base f.marks, C, len_sup, C', len_sup, A, A', B, (eq_inv_mul_iff_mul_eq₀ qs.ne').2 D.symm, r₁]
  exact le_of_eq (by field_simp; ring)

end SteinbergForms.Deform.Fibre
