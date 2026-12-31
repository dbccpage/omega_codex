import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.ThinStems

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open GaussianFoundations.Laurent (Op unit_fun_eq)

variable {G : DimGroup} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {X : Stage G ι} (R : X.Root) {A : X.Big.Sub κ} {t : κ → X.Big.M}
  {s : μ → X.Big.M} {x : κ → Op X.Big} {y : μ → Op X.Big} {U : Set Site} {c : X.Big.Sub Unit}

@[simp] theorem ker_mat_unit {K : Lin} (f : Matrix Unit Unit (Op K)) : (mat f).ker = (f () ()).ker := by ext; simp [unit_fun_eq]

theorem exists_extension_off {K : Lin} [Tensor K] [Complete K] {k : SubField K} {Θ : K.Sub (κ ⊕ μ)} (r : k.Rich) (u : U.Countable) (c : k Θ) (o : On Uᶜ Θ)
    (z : ∀ s, Θ.Rel 0 s → s = 0) : ∃ θ : K.Map κ μ, k θ.graph ∧ On Uᶜ θ.graph ∧ ∀ t s, Θ.Rel t s → θ t = s := by
  obtain ⟨θ, m, l, -⟩ := r.exists_extension c (bot_unique fun s m => z s (mem_comap_inr.1 m))
  obtain ⟨g, e, q⟩ := exists_perm_off_family u (fun _ : Unit => o) fun _ : Unit => θ.graph
  have h := (perm g).toHom.map_graph (f := θ)
  exact ⟨_, h ▸ k.perm_mem g m, h ▸ q (), fun _ _ m => Lin.Map.rel_graph.1 (h.le ((perm g).mono l ((e ()).ge m)))⟩

theorem exists_choice_off {K : Lin} [Tensor K] [Complete K] {k : SubField K} {Θ : K.Sub (κ ⊕ μ)} (r : k.Rich) (u : U.Countable) (c : k Θ) (o : On Uᶜ Θ) :
    ∃ θ : K.Map μ κ, (k.toClass ⊓ On Uᶜ).HasMap θ ∧ ∀ s ∈ Θ.map .snd, Θ.Rel (θ s) s := by
  obtain ⟨C, m, q, i⟩ := r.exists_isCompl_off (X := Θ.comap .inl) (le_baseConstantPart (k.comap c)) u (by in_class)
  obtain ⟨θ, a, b, h⟩ := exists_extension_off (Θ := (Θ ⊓ C.comap .fst).relSymm) r u (Class.relSymm _ (by in_class)) (Class.relSymm _ (by in_class))
    fun s m => i.inf_eq_bot.le (by rw [Lin.Sub.mem_inf, mem_comap_inl]; simpa using m)
  refine ⟨θ, ⟨a, b⟩, fun s m => ?_⟩
  obtain ⟨t, m⟩ := mem_map_snd.1 m
  obtain ⟨y, p, z, n, rfl⟩ := Lin.Sub.mem_sup.1 (i.sup_eq_top.ge (x := t) trivial)
  have e : Θ.Rel z s := by simpa using m.sub (mem_comap_inl.1 p)
  rwa [h s z (by simp [e, n])]

namespace Stage.Root

theorem Γ_bot : R.Γ (⊥ : X.Big.Sub Unit) = ⊥ := by
  have v : 0 < widthVolume G R.width := Finset.prod_pos fun _ _ => G.vol_pos (R.width_pos _)
  refine rk_eq_zero.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_) (rk_nonneg _))
  simpa [mul_div_cancel₀ _ v.ne'] using R.excess_sections_ultralimit_le (κ := Unit) (A := ⊥) (a := fun _ => ⊥) (z := fun _ => ⊥) (e := ε / widthVolume G R.width) (by simp) (by simp) v.le
    (.of_forall fun i => ((X.vars i).rk_le_share (R.mem i) p).mono fun β h => by simpa [Vars.Sees, R.width_eq, ← widthVolume.eq_1, mul_add, mul_div_cancel₀ _ v.ne'] using h)

theorem Γ_le_const (k : X.const c) (o : On R.sitesᶜ c) : R.Γ c ≤ c := by
  classical
  obtain ⟨d, m, q, i⟩ := X.rich_const.exists_isCompl_off (le_baseConstantPart k) R.countable o
  have l := R.Γ_le o
  rw [← top_inf_eq (R.space.pow Unit), ← i.sup_eq_top, sup_inf_pow (by sites [R.on_space]) (by sites [R.on_space])] at l
  grw [← inf_eq_right.2 l, R.inf_le_Γ q m, sup_inf_assoc_of_le _ (R.inf_le_Γ o k), ← R.Γ_inf q o, i.symm.inf_eq_bot, Γ_bot]; simp

def values : Filter (X.Big.M → X.Big.M) where
  sets := {S | ∃ (κ : Type) (_ : Fintype κ) (A : X.Big.Sub κ), On R.sitesᶜ A ∧ ∃ t ∈ R.Γ A, ∀ φ, φ ∘ t ∈ A → φ ∈ S}
  univ_sets := ⟨Unit, inferInstance, ⊤, by simp, 0, zero_mem _, by simp⟩
  sets_of_superset := fun ⟨κ, _, A, o, t, m, h⟩ l => ⟨κ, ‹_›, A, o, t, m, fun φ k => l (h φ k)⟩
  inter_sets := fun ⟨_, _, A, o, t, m, h⟩ ⟨_, _, B, q, s, n, k⟩ => ⟨_, inferInstance, A.prod B, Class.prod _ o q, Sum.elim t s, by
    have : Sum.elim t s ∈ R.space.pow _ := mem_pow.2 (Sum.rec (mem_pow.1 (R.Γ_le o m)) (mem_pow.1 (R.Γ_le q n)) ·)
    rw [Lin.Sub.prod, R.Γ_inf (by in_class) (by in_class), R.Γ_comap o, R.Γ_comap q]; simp [m, n, this],
    fun φ m => ⟨h φ (Lin.Sub.mem_prod.1 m).1, k φ (Lin.Sub.mem_prod.1 m).2⟩⟩

theorem mem_Γ (o : On R.sitesᶜ A) (m : t ∈ R.space.pow κ) : t ∈ R.Γ A ↔ ∀ᶠ φ in R.values, φ ∘ t ∈ A := by
  refine ⟨fun h => ⟨κ, ‹_›, A, o, t, h, fun _ => id⟩, fun ⟨μ, _, B, q, s, n, h⟩ => ?_⟩
  let e := Set.rangeFactorization (Sum.elim t s)
  have l : B.comap (.pull (e ∘ .inr)) ≤ A.comap (.pull (e ∘ .inl)) := fun z => by
    obtain ⟨φ, rfl⟩ := Subtype.val_injective.surjective_comp_right z; simpa using! h φ
  replace l : R.Γ _ ≤ R.Γ _ := R.sections_mono l
  rw [R.Γ_comap o, R.Γ_comap q] at l
  simpa using! (Lin.Sub.mem_inf.1 (l (x := Subtype.val) (Lin.Sub.mem_inf.2 ⟨by simpa using! n,
    mem_pow.2 (by rintro ⟨_, p | p, rfl⟩; exacts [mem_pow.1 m p, mem_pow.1 (R.Γ_le q n) p])⟩))).1

theorem values_const {c : Op X.Big} (k : X.const c.graph) (o : On R.sitesᶜ c.graph) (m : t ∈ R.space.pow κ) : ∀ᶠ φ in R.values, ∀ q, c (φ (t q)) = φ (c (t q)) :=
  eventually_all.2 fun q => ⟨_, inferInstance, _, o, Sum.elim (fun _ => t q) fun _ => c (t q), R.inf_le_Γ o k
    ⟨Op.rel_graph.2 rfl, mem_pow.2 (Sum.rec (fun _ => mem_pow.1 m q) (fun _ => apply_mem (On.indep_compl R.on_space o) (mem_pow.1 m q)) ·)⟩, fun _ h => Op.rel_graph.1 (mem_iff_rel.1 h)⟩

abbrev null (x : κ → Op X.Big) : X.Big.Sub κ := R.Γ (mat (row x)).ker

theorem mem_null (o : ∀ q, On R.sitesᶜ (x q).graph) (m : t ∈ R.space.pow κ) : t ∈ R.null x ↔ ∀ᶠ φ in R.values, ∑ q, x q (φ (t q)) = 0 := by
  simp [R.mem_Γ (on_ker (f := row x) fun _ => o) m, unit_fun_eq]

abbrev same (x : κ → Op X.Big) (y : μ → Op X.Big) : X.Big.Sub (κ ⊕ μ) := R.null (Sum.elim x (-y))

theorem on_same (o : ∀ q, On U (x q).graph) (q : ∀ q, On U (y q).graph) : On U (mat (row (Sum.elim x (-y)))).ker :=
  on_ker fun _ => Sum.rec o (op_neg <| q ·)

theorem rel_same (o : ∀ q, On R.sitesᶜ (x q).graph) (q : ∀ q, On R.sitesᶜ (y q).graph) (m : t ∈ R.space.pow κ) (n : s ∈ R.space.pow μ) :
    (R.same x y).Rel t s ↔ ∀ᶠ φ in R.values, ∑ q, x q (φ (t q)) = ∑ q, y q (φ (s q)) := by
  simp [Lin.Sub.Rel, R.mem_Γ (t := Sum.elim t s) (on_same o q) (by simp_all), unit_fun_eq, add_neg_eq_zero]

theorem rk_null (o : ∀ q, On R.sitesᶜ (x q).graph) : rk (R.null x) = (Fintype.card κ * widthVolume G R.width - R.len (row x)) * R.unit := by
  rw [len, R.size_eq (on_ker (f := row x) fun _ => o), _root_.sub_sub_cancel, div_mul_cancel₀ _ R.unit_pos.ne']

theorem same_inl (o : ∀ q, On R.sitesᶜ (x q).graph) (q : ∀ q, On R.sitesᶜ (y q).graph) : (R.same x y).comap .inl = R.null x := by
  rw [null, show (mat (row x)).ker = (mat (row (Sum.elim x (-y)))).ker.comap .inl by ext; simp, R.Γ_comap (on_same o q), left_eq_inf]
  exact fun _ m => mem_pow.2 fun p => by simpa using mem_pow.1 (R.Γ_le (on_same o q) m) (.inl p)

theorem map_same (o : ∀ q, On R.sitesᶜ (x q).graph) (q : ∀ q, On R.sitesᶜ (y q).graph) (l : R.len (row (Sum.elim x y)) ≤ R.len (row x)) :
    (R.same x y).map .snd = R.space.pow μ := by
  classical
  refine eq_of_le_of_rk_le (map_le_iff.2 fun _ m => mem_pow.2 fun p => by simpa using mem_pow.1 (R.Γ_le (on_same o q) m) (.inr p)) ?_
  have e := rk_map_snd_add (R.same x y)
  rw [R.same_inl o q, R.rk_null o, R.rk_null (x := Sum.elim x (-y)) (Sum.rec o (op_neg <| q ·) ·), Fintype.card_sum, Nat.cast_add] at e
  replace l : R.len (row (Sum.elim x (-y))) ≤ _ := le_trans (le_of_eq_of_le (congrArg R.len (by ext _ (_ | _) : 1 <;> simp))
    (R.length.mul_le (row (Sum.elim x y)) (g := .diagonal (Sum.elim 1 (-1))) fun p q => by
      rw [Matrix.diagonal_apply]; split; exacts [p.rec (fun _ => op_one) fun _ => op_neg op_one, op_zero])) l
  rw [rk_pow, rk_space, Nat.card_eq_fintype_card]; nlinarith [R.unit_pos]

theorem exists_same (o : ∀ q, On U (x q).graph) (q : ∀ q, On U (y q).graph) (d : Disjoint R.sites U) (i : On (R.sites ∪ U)ᶜ c)
    (l : R.len (row (Sum.elim x y)) ≤ R.len (row x)) : (R.same x y ⊓ (R.space ⊓ c).pow _).map .snd = (R.space ⊓ c).pow μ := by
  rw [ShareLe.pow_inf, ShareLe.pow_inf, ← inf_assoc, inf_eq_left.2 (R.Γ_le (On.compl (on_same o q) d)), map_inf_pow (On.indep_compl (R.on_Γ (on_same o q)) i),
    R.map_same (fun p => On.compl (o p) d) (fun p => On.compl (q p) d) l]

theorem quotRank_pow_gamma_ker_eq_mul {f : Matrix μ κ (Op X.Big)} (o : ∀ p q, On U (f p q).graph) (d : Disjoint R.sites U) (i : On (R.sites ∪ U)ᶜ c) :
    exc ((R.space ⊓ c).pow κ) (R.Γ (mat f).ker) = rk c * R.unit * R.len f := by
  have := R.unit_pos
  rw [ShareLe.pow_inf, ← excess_inf_eq_of_le₂ inf_le_right, excess_inf_pow₃ (by sites [R.on_space]) (On.indep_compl (R.on_Γ (on_ker o)) i),
    R.len_eq fun p q => On.compl (o p q) d]
  field_simp

end Stage.Root
end SteinbergForms.Twigs
