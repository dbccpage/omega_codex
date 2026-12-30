import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.TensorProducts

noncomputable section

namespace SteinbergForms.Local

open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology Theta Function

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {I J α β ι : Type} {S : Set Site} {θ r : ℝ} {𝒱 : Ultrafilter I} {V : ValuedPow 𝒱 1 K}

namespace Lengths

omit [SteinbergRankThree.Datum] in
theorem lat_graph [Finite ι] {f : K.Map Unit ι} (h : f.act (ball 0) ≤ ball 0) : (lat f.graph).map .fst = ball 0 ∧ (lat f.graph).map .snd = f.act (ball 0) := by
  have e (x y) : (lat f.graph).Rel x y ↔ x ∈ (ball 0 : K.Mod Unit) ∧ sub.onMap f x = y := by
    have := fun m => (mem_preact f).1 (act_le_iff.1 h (x := x) m)
    rw [lat, Hom.map_graph, ← ball_prod, Lin.Sub.Rel, Lin.Sub.mem_inf, Lin.Map.mem_graph, Lin.Sub.mem_prod]
    aesop
  constructor <;> ext <;> simp only [Lin.Sub.mem_map_fst, Lin.Sub.mem_map_snd, e, mem_act, exists_and_left, exists_eq', and_true]

omit [SteinbergRankThree.Datum] in
variable (V) in
theorem exists_lim_graph [Finite ι] {f : I → K.Map Unit ι} [HasLim (K := fun _ => K) fun m => (f m).graph] (h : ∀ m, (f m).act (ball 0) ≤ ball 0) :
    ∃ F : V.K.Map Unit ι, F.act (ball 0) ≤ ball 0 ∧ F.graph = V.lim fun m => (f m).graph := by
  have t := V.tendsto_test .fst (fun m => (f m).graph) one_pos
  have r := V.tendsto_rk fun m => (f m).graph
  rw [V.point_ultralimit₂] at t
  generalize (V.lim fun m => (f m).graph) = G at t r
  simp only [Tests.of, ValuedField.test, (lat_graph (h _)).1, mul_one, div_one, tendsto_const_nhds_iff] at t
  have l : ball 0 ≤ (lat G).map .fst := nakayama (t := 1) (le_of_len (by within) (by
    have := len_eq_of_le_left (map_le_ball .fst (lat_le_ball G)) (ball 1)
    rw [len_ball_ball zero_le_one] at t this
    simp only [twist_ball, add_zero]; linarith)) one_pos
  have a : G.map .fst = ⊤ := by simpa using span.mono l
  have b : G.comap .inr = ⊥ := by
    have := rk_map_fst_add G
    simp_all
  refine ⟨.ofGraph G a b, act_le_iff.2 fun x m => ?_, by simp⟩
  obtain ⟨y, g, n⟩ := Lin.Sub.mem_map_fst.1 (l m)
  have : sub.onMap (.ofGraph G a b) x = y := Lin.Map.mem_graph.1 (show Sum.elim x y ∈ (sub.onMap (.ofGraph G a b)).graph by rwa [← Hom.map_graph, Lin.Map.graph_ofGraph])
  rw [← ball_prod] at n
  exact (mem_preact _).2 (this ▸ (Lin.Sub.mem_prod.1 n).2)

theorem tendsto_opLength_lim [Finite J] {s : I → J → Bop K} {t : J → Bop V.K} (c : S.Countable) (o : ∀ m j, (s m j).On S) (n : ∀ m j, ‖s m j‖ ≤ 1)
    (k : ∀ j, ‖t j‖ ≤ 1) (e : ∀ j, (t j).val.graph = V.lim fun m => (s m j).val.graph) (Y : I → J → K.Sub Unit) [∀ j, HasLim (K := fun _ => K) (Y · j)] (p : 0 < θ) :
    Tendsto (fun m => opLength (s m) (Y m) θ) 𝒱 (𝓝 (opLength t (fun j => V.lim (Y · j)) θ)) := by
  have g {K : Lin} [Tensor K] [ValuedField K] (s : J → Bop K) :
      (tuple s).graph = Lin.Sub.inter fun j => (s j).val.graph.comap (.pull (Sum.map id (j, ·))) := by ext; simp [Lin.Map.mem_graph, funext_iff]
  have (j : J) : HasLim (K := fun _ => K) fun m => (s m j).val.graph := .of_on c (o · j)
  have : HasLim (K := fun _ => K) fun m => (tuple (s m)).graph := .of_on c fun m => g (s m) ▸ Class.inter _ fun j => Class.comap _ (o m j)
  have e : (V.lim fun m => (tuple (s m)).graph) = (tuple t).graph := by
    refine eq_of_le_of_rk_le ?_ (V.le_rk_lim (.of_forall (by simp)))
    rw [g t, Lin.Sub.le_inter_iff]
    exact fun j => e j ▸ V.lim_le_comap (.of_forall fun m => Lin.Sub.le_inter_iff.1 (g _).le j)
  simpa [e, (lat_graph (act_tuple_le (n _))).2, (lat_graph (act_tuple_le k)).2, opLength_eq (n _) p.le, opLength_eq k p.le] using
    ValuedProd.tendsto_len V (.of_forall fun _ => one_pos) (fun m => (tuple (s m)).graph) (fun m => .pi (Y m)) .snd 1 p

variable [AdicField σ K]

section
variable {κ : σ → Type} {ρ : J → σ → Type} [∀ i, Fintype (κ i)] {a : ∀ j i, Matrix (ρ j i) (κ i) Cl}

structure Realises (S : Set Site) (s : J → Bop K) (a : ∀ j i, Matrix (ρ j i) (κ i) Cl) : Prop where
  norm (j) : ‖s j‖ ≤ 1
  lies (j) : (s j).On S
  length {α : Type} [Finite α] (p : α → J) {Y : α → K.Sub Unit} {g : Equiv.Perm Site} : (∀ x, On (g '' S)ᶜ (Y x)) →
    ∀ θ, length (fun x => a (p x)) Y θ = opLength (fun x => g • s (p x)) Y θ

variable (K) in
abbrev Full (R : Chart κ) : Prop := Fits R fun _ : Unit => (⊥ : K.Sub Unit)

variable [HasChart κ] {R : Chart κ}

theorem realises_ops (f : Full K R) (l : ↑R.sites ⊆ S) : Realises S (ops K R a) a :=
  ⟨norm_ops, fun _ => (on_ordOp ..).mono l, fun p Y g o θ => by simpa only [perm_ordOp] using length_chart (f.move fun x => On.mono (o x) (by gcongr)) _ θ⟩

variable (K κ) in
theorem exists_full {u : ℕ → Site} (i : u.Injective) : ∃ R : Chart κ, Full K R ∧ ↑R.sites ⊆ Set.range u := by
  obtain ⟨R, f⟩ := fits κ fun _ : Unit => (⊥ : K.Sub Unit)
  obtain ⟨e, h⟩ := Set.countable_iff_exists_injOn.1 R.sites.countable_toSet
  obtain ⟨g, e⟩ := Site.exists_extend R.sites.countable_toSet (i.comp_injOn h)
  exact ⟨R.move g, f.move (by simp), Finset.coe_image.trans_subset (Set.image_subset_iff.2 fun s m => ⟨_, (e s m).symm⟩)⟩

theorem Realises.equiv {C : Config K J} {s} (h : Realises C.sites s a) (e : ∀ j, C.ker j = (s j).val.ker) : C.Equiv (config K a) := fun α _ p Y => by
  obtain ⟨g, o⟩ := (C.comap p).exists_off Y
  refine sub_right_injective (tendsto_nhds_unique ?_ (tendsto_test (fun x => a (p x)) Y))
  unfold test
  simp only [Config.count_eq_move o, h.length p o]
  convert tendsto_opLength (s := fun x => g • s (p x)) (by simpa using (h.norm <| p ·)) (fun _ => (h.lies _).perm g) o with j
  simp [Config.sol, e]

end

theorem realises_tensor [Fintype β] [DecidableEq β] {κ : β → σ → Type} {ρ : β → J → σ → Type} [∀ b i, Fintype (κ b i)] [∀ b, HasChart (κ b)]
    {a : ∀ b j i, Matrix (ρ b j i) (κ b i) Cl} (h : ∀ b j, IsInt (a b j)) {R : ∀ b, Chart (κ b)} (f : ∀ b, Full K (R b)) {S : β → Set Site}
    (l : ∀ b, ↑(R b).sites ⊆ S b) (d : Pairwise fun b c => Disjoint (S b) (S c)) : Realises (⋃ b, S b) (fun j : β × J => ops K (R j.1) (a j.1) j.2) (tensor a) := by
  have _ (b i) := Classical.decEq (κ b i)
  obtain ⟨T, s, e⟩ := exists_chart_kron (K := K) R fun b c n => Finset.disjoint_coe.1 ((d n).mono (l b) (l c))
  have t : Full K T := ⟨fun {_} => by have := (e (fun _ _ => 1) fun _ => isInt_one).1 fun b => (f b).one; simp only [kron_one] at this; convert this, by simp⟩
  let M (j : β × J) : ∀ b i, Matrix (κ b i) (κ b i) Cl := update (fun _ _ => 1) j.1 (square (a j.1 j.2))
  have m (j : β × J) (c) (n : c ≠ j.1) : M j c = fun _ => 1 := update_of_ne n ..
  have k (j b) : IsInt (M j b) := by obtain rfl | n := eq_or_ne b j.1 <;> simp [M, *, isInt_one, isInt_square]
  refine ⟨fun _ => norm_ops _, fun j => (on_ordOp ..).mono (Set.subset_iUnion_of_subset _ (l _)), fun p Y g o θ => ?_⟩
  rw [length_eq_op (t.move (g := g) fun x => On.mono (o x) (by gcongr; exact fun x m => Set.mem_iUnion.2 ((s x m).imp (l · ·)))) (fun _ => (h ..).onFactor)
    (fun x => isInt_kron (k (p x))) fun x i v r z => by simp only [approxKernel_kronecker_single_iff (m _), approxKernel_onFactor_iff]; simp only [M, update_self, approxKernel_square_iff (h ..) z]]
  congr 1; funext x
  rw [← perm_ordOp, (e _ (k (p x))).2 (p x).1 fun c n => m _ c n ▸ (f c).one]; simp only [M, update_self]

theorem exists_apart (β : Type) [Countable β] : ∃ u : β → ℕ → Site, (∀ b, (u b).Injective) ∧ Pairwise fun b c => Disjoint (Set.range (u b)) (Set.range (u c)) := by
  obtain ⟨u, i, -⟩ := Site.exists_new (β × ℕ) Set.countable_empty
  exact ⟨fun b n => u (b, n), fun b => i.comp (Prod.mk_right_injective b), fun b c n => Set.disjoint_range_iff.2 (by simp [i.eq_iff, n])⟩

end Lengths

open Lengths

variable [AdicField σ K]

theorem equiv_config {κ : σ → Type} {ρ : J → σ → Type} [∀ i, Fintype (κ i)] {a : ∀ j i, Matrix (ρ j i) (κ i) Cl} [HasChart κ] {𝕜 : Coef} {R : Chart κ}
    (o : (adic K 𝕜).top R = ⊤) (h : ∀ j i u v, a j i u v ∈ 𝕜.int) {P : J → Adic.Cond 𝕜.field κ}
    (e : ∀ j x, Adic.Moderate x → (P j x ↔ Adic.Kills (a j) fun i u => x i u)) : (Config.ofAdic (adic K 𝕜) R P).Equiv (config K a) := by
  choose s k d using fun j i => exists_square (h j i)
  have f : Full K R := ⟨fun {_} => ordOp_eq_one.2 (Lin.Map.ext fun x => by
    simpa only [adic_op, Matrix.map_one _ (map_zero _) (map_one _), Lin.Map.one_apply] using (adic K 𝕜).op_one R (x := x) (by simp [o])), by simp⟩
  refine Realises.equiv (s := fun j => ordOp K R (s j)) ⟨fun j => norm_op ⟨𝕜, k j⟩, fun _ => on_ordOp .., fun p Y g o θ => ?_⟩ fun j => ?_
  · simpa only [perm_ordOp] using length_eq_op (f.move o) (fun _ => ⟨𝕜, h _⟩) (fun _ => ⟨𝕜, k _⟩) fun x => d (p x)
  let t (i) : Matrix (κ i) (κ i) 𝕜.field := of fun u v => ⟨_, (k j i u v).1⟩
  have := (adic K 𝕜).ker_kills R (a := t) (.of_le_one fun i u v => (k j i u v).2)
  rw [o, top_inf_eq, adic_op] at this
  refine ((adic K 𝕜).ker_congr R fun x m => (e j x m).trans (forall_congr' fun C => eventually_congr (.of_forall fun i => ?_))).trans this
  refine (d j i _ _ (Real.exp_nonneg _)).symm.trans (forall_congr' fun u => ?_)
  exact congr(‖$((algebraMap 𝕜.field Cl).map_mulVec (t i) (x i) u)‖ ≤ _).symm.to_iff

theorem config_tensor {κ : β → σ → Type} {ρ : β → J → σ → Type} [Fintype β] [DecidableEq β] [∀ b i, Fintype (κ b i)]
    {a : ∀ b j i, Matrix (ρ b j i) (κ b i) Cl} [∀ b, HasChart (κ b)] (h : ∀ b j, IsInt (a b j)) :
    (config K (tensor a)).Equiv (.tensor fun b => config K (a b)) := by
  obtain ⟨u, i, d⟩ := exists_apart β
  choose R f l using fun b => exists_full K (κ b) (i b)
  have d : Config.Apart fun b => configIn K (R b) (a b) := fun b c n => (d n).mono (l b) (l c)
  exact ((Realises.equiv (C := .join _) (realises_tensor h f (fun _ => .rfl) d) fun _ => rfl).symm.trans d.join_equiv).trans (.tensor fun b => (f b).equiv _)

variable {κ : I → σ → Type} {ρ : I → J → σ → Type} [∀ m i, Fintype (κ m i)] {a : ∀ m j i, Matrix (ρ m j i) (κ m i) Cl} {Y : I → J → K.Sub Unit}

theorem IsLimit.comap {C} (h : IsLimit V a C) (p : α → J) : IsLimit V (fun m x => a m (p x)) (C.comap p) := fun _ _ q Y _ => h (p <| q ·) Y

theorem IsLimit.of_equiv {C C' : Config V.K J} (h : IsLimit V a C) (e : C.Equiv C') : IsLimit V a C' := fun _ _ p Y _ => (e p _).symm.trans (h p Y)

theorem IsLimit.equiv {C C'} (h : IsLimit V a C) (h' : IsLimit V a C') : C.Equiv C' := fun α _ p Y => by
  choose X _ e using fun x => V.exists_lim (Y x)
  simpa only [e] using (h p fun m x => X x m).trans (h' p fun m x => X x m).symm

variable [∀ m, HasChart (κ m)]

variable (𝒱 a Y) in
theorem tendsto_limUnder_test [Finite J] (p : 0 < θ) : Tendsto (fun m => test (a m) (Y m) θ) 𝒱 (𝓝 (limUnder (𝒱 : Filter I) fun m => test (a m) (Y m) θ)) :=
  tendsto_nhds_limUnder ((isCompact_Icc.ultrafilter_le_nhds' (𝒱.map _) (mem_map.2 (univ_mem' fun _ => ⟨test_nonneg _ _ p.le, test_le_one _ _ p⟩))).imp fun _ h => h.2)

theorem limUnder_le_limTest [Finite J] (p : 0 < θ) : (limUnder (𝒱 : Filter I) fun m => test (a m) (Y m) θ) ≤ limTest 𝒱 a Y :=
  le_ciSup_of_le ⟨1, Set.forall_mem_range.2 fun θ => le_of_tendsto' (tendsto_limUnder_test 𝒱 a Y θ.2) fun _ => test_le_one _ _ θ.2⟩ (⟨θ, p⟩ : Set.Ioi (0 : ℝ)) le_rfl

theorem limTest_le_iff [Finite J] : limTest 𝒱 a Y ≤ r ↔ ∀ θ > 0, ∀ s > r, ∀ᶠ m in 𝒱, test (a m) (Y m) θ ≤ s :=
  ⟨fun h _ p _ l => (tendsto_limUnder_test 𝒱 a Y p).eventually_le_const (((limUnder_le_limTest p).trans h).trans_lt l),
    fun h => ciSup_le fun θ => le_of_forall_gt_imp_ge_of_dense fun s l => le_of_tendsto (tendsto_limUnder_test 𝒱 a Y θ.2) (h θ θ.2 s l)⟩

theorem le_limTest_iff [Finite J] : r ≤ limTest 𝒱 a Y ↔ ∀ s < r, ∃ θ > 0, ∀ᶠ m in 𝒱, s ≤ test (a m) (Y m) θ :=
  ⟨fun h _ l => let ⟨θ, l⟩ := exists_lt_of_lt_ciSup (l.trans_le h); ⟨θ, θ.2, (tendsto_limUnder_test 𝒱 a Y θ.2).eventually_const_le l⟩,
    fun h => le_of_forall_lt_imp_le_of_dense fun s l => let ⟨_, p, h⟩ := h s l; (ge_of_tendsto (tendsto_limUnder_test 𝒱 a Y p) h).trans (limUnder_le_limTest p)⟩

theorem Lengths.isLimit_of {C : Config V.K J} {s : I → J → Bop K} (h : ∀ m, Realises C.sites (s m) (a m))
    (e : ∀ j, C.ker j = (V.lim fun m => (s m j).val.graph).comap .inl) : IsLimit V a C := fun α _ p Y l => by
  have (j : J) : HasLim (K := fun _ => K) fun m => (s m j).val.graph := .of_on C.countable fun m => (h m).lies j
  choose t n x using fun j => exists_lim_graph V fun m => Bop.norm_le_one_iff.1 ((h m).norm j)
  choose T c y using fun x => (l x).exists_on
  obtain ⟨g, d⟩ := C.exists_disjoint (Set.countable_iUnion c)
  have o (m x) : On (g '' C.sites)ᶜ (Y m x) := On.mono (y x m) ((Set.subset_iUnion T x).trans d.subset_compl_left)
  have o' : ((C.comap p).move g).Off fun x => V.lim (Y · x) := fun x => V.on_lim (.of_forall (o · x))
  let u (x : α) : Bop V.K := g • .mk _ ⟨0, n (p x)⟩
  have k (x) : ‖u x‖ ≤ 1 := (Bop.norm_perm ..).trans_le (Bop.norm_le_one_iff.2 (n _))
  have z {θ : ℝ} (q : 0 < θ) : (limUnder (𝒱 : Filter I) fun m => test (fun x => a m (p x)) (Y m) θ) = opLength u (fun x => V.lim (Y · x)) θ / θ := by
    simp only [test, (h _).length p (o _)]
    exact ((tendsto_opLength_lim (C.countable.image g) (fun m _ => ((h m).lies _).perm g) (by simpa using fun m x => (h m).norm (p x)) k
      (fun j => by simp only [u, Bop.val_perm, Bop.val_mk, ← Hom.map_graph, x, V.lim_perm]) Y q).div_const θ).limUnder_eq
  have w (j : J) : On C.sites (t j).graph := x j ▸ V.on_lim (.of_forall fun m => (h m).lies j)
  have w := tendsto_opLength (s := u) k (fun j => Bop.On.perm (a := .mk _ ⟨0, n (p j)⟩) (w (p j)) g) o'
  have (j : J) : C.ker j = (t j).ker := by rw [e, ← x]; ext; simp [Lin.Map.mem_graph, eq_comm, Pi.zero_def]
  have v : ((C.comap p).move g).sol (fun x => V.lim (Y · x)) = Lin.Sub.inter fun x => (u x).val.ker ⊔ V.lim (Y · x) := by simp [Config.sol, this, u]
  rw [Config.count_eq_move o', v, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
  exact le_antisymm (ciSup_le fun θ => (z θ.2).trans_le (ge_of_tendsto w ((eventually_ge_atTop θ.1).mono fun _ => opLength_div_mono k θ.2)))
    (le_of_tendsto w ((eventually_gt_atTop 0).mono fun θ q => (z q).ge.trans (limUnder_le_limTest q)))

variable (V a) in
def Lengths.limIn {u : ℕ → Site} {R : ∀ m, Chart (κ m)} (l : ∀ m, ↑(R m).sites ⊆ Set.range u) : Config V.K J :=
  ⟨_, Set.countable_range u, fun j => (V.lim fun m => (ops K (R m) (a m) j).val.graph).comap .inl, fun j =>
    have o (m) : (ops K (R m) (a m) j).On _ := (on_ordOp ..).mono (l m)
    have := HasLim.of_on (K := fun _ => K) (Set.countable_range u) o
    Class.comap _ (V.on_lim (.of_forall o))⟩

variable (V a) in
theorem exists_isLimit : ∃ C, IsLimit V a C := by
  obtain ⟨u, i, -⟩ := exists_apart Unit
  choose R f l using fun m => exists_full K (κ m) (i ())
  exact ⟨limIn V a l, isLimit_of (fun m => realises_ops (f m) (l m)) fun _ => rfl⟩

theorem IsLimit.tensor [Fintype β] [DecidableEq β] {κ : I → β → σ → Type} {ρ : I → β → J → σ → Type} [∀ m b i, Fintype (κ m b i)] [∀ m b, HasChart (κ m b)]
    {a : ∀ m b j i, Matrix (ρ m b j i) (κ m b i) Cl} {C : β → Config V.K J} (h : ∀ b, IsLimit V (a · b) (C b)) (k : ∀ m b j, IsInt (a m b j)) :
    IsLimit V (fun m => tensor (a m)) (.tensor C) := by
  obtain ⟨u, i, d⟩ := exists_apart β
  choose R f l using fun m b => exists_full K (κ m b) (i b)
  have : IsLimit V (fun m => Local.tensor (a m)) (.join fun b => limIn V (a · b) (l · b)) :=
    isLimit_of (fun m => realises_tensor (k m) (f m) (l m) d) fun _ => rfl
  exact this.of_equiv ((Config.Apart.join_equiv (c := fun b => limIn V (a · b) (l · b)) d).trans (.tensor fun b => (isLimit_of (fun m => realises_ops (f m b) (l m b)) fun _ => rfl).equiv (h b)))

end SteinbergForms.Local
