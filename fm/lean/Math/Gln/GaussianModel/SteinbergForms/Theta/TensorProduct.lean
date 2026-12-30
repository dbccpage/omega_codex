import Gln.GaussianModel.SteinbergForms.Theta.SolutionJets

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {k K K' : Lin} [Tensor k] [Tensor K] [Tensor K'] {J α β γ ι κ A : Type} {S : Set Site} {ε : ℝ}

theorem preimage_pow [Finite ι] [Finite κ] {f : K.Map ι κ} {Q : K.Sub Unit} (h : Indep f.graph Q) : f.preimage (Q.pow κ) = Q.pow ι ⊔ f.ker := by
  have l : Q.pow ι ≤ f.preimage (Q.pow κ) := fun x m => by
    obtain ⟨y, ⟨a, b⟩, rfl⟩ := (map_inf_pow h .fst).ge (show x ∈ _ from ⟨⟨Sum.elim x (f x), Lin.Map.mem_graph.2 rfl, by simp⟩, m⟩)
    have a := Lin.Map.mem_graph.1 a
    have b := mem_pow.1 b
    simp_all
  refine le_antisymm (fun x m => ?_) (sup_le l (Lin.Map.preimage_mono _ bot_le))
  obtain ⟨y, ⟨a, b⟩, e⟩ := (map_inf_pow h .snd).ge (show f x ∈ _ from ⟨⟨Sum.elim x (f x), Lin.Map.mem_graph.2 rfl, by simp⟩, Lin.Map.mem_preimage.1 m⟩)
  have a := Lin.Map.mem_graph.1 a
  exact Lin.Sub.mem_sup.2 ⟨fun i => y (.inl i), mem_pow.2 fun _ => mem_pow.1 b _, x - fun i => y (.inl i), by simp_all, by simp⟩

theorem preimage_sup {f : K.Map Unit Unit} {Q Y : K.Sub Unit} (i : Indep f.graph Q) (o : Indep Q Y) : f.preimage (Q ⊔ Y) = Q ⊔ f.preimage Y := by
  have e := preimage_pow i
  rw [pow_unit] at e
  refine le_antisymm (fun x h => ?_) (sup_le ((le_sup_left.trans e.ge).trans (f.preimage_mono le_sup_left)) (f.preimage_mono le_sup_right))
  have t : f x ∈ Q ⊔ Y ⊓ f.range := by
    rw [sup_inf_indep o (Indep.symm (Class.HasMap.image (P := Apart Q) i (Class.top _)))]
    exact ⟨Lin.Map.mem_preimage.1 h, le_sup_right (b := f.range) (by simp)⟩
  obtain ⟨u, k, _, ⟨y, r⟩, s⟩ := Lin.Sub.mem_sup.1 t
  obtain ⟨v, -, rfl⟩ := Lin.Map.mem_image.1 r
  rw [← sub_add_cancel x v]
  exact add_mem ((e.le.trans (sup_le_sup_left (f.preimage_mono bot_le) _)) (by simpa [← s])) (le_sup_right (b := f.preimage _) (Lin.Map.mem_preimage.2 y))

namespace Config

theorem equiv_of_ker {c c' : Config K J} (h : c.ker = c'.ker) : c.Equiv c' := fun α _ p Y => by
  obtain ⟨S, s, y⟩ := exists_on_family Y
  obtain ⟨g, d⟩ := Site.exists_disjoint (c.countable.union c'.countable) s
  rw [Set.image_union, Set.disjoint_union_right] at d
  rw [count_eq_move (c := c.comap p) (g := g) (off_of_disjoint d.1.symm y), count_eq_move (c := c'.comap p) (g := g) (off_of_disjoint d.2.symm y)]; simp [sol, h]

section
variable [Countable β] [Countable γ] (c : β → Config K J) {g : β → _root_.Equiv.Perm Site}

theorem exists_apart (s : S.Countable) :
    ∃ g : β → _root_.Equiv.Perm Site, (Apart fun b => (c b).move (g b)) ∧ ∀ b, Disjoint ((c b).move (g b)).sites S := by
  obtain ⟨g, h, d⟩ := exists_copies β Set.countable_empty (join c).countable s (Set.empty_disjoint _)
  have l b : ((c b).move (g b)).sites ⊆ g b '' (join c).sites := Set.image_mono (Set.subset_iUnion (fun b => (c b).sites) b)
  exact ⟨g, fun a b n => (h.pairwise n).mono (l a) (l b), fun b => (d b).symm.mono_left (l b)⟩

theorem exists_tensor : ∃ g : β → _root_.Equiv.Perm Site, (Apart fun b => (c b).move (g b)) ∧ tensor c = join fun b => (c b).move (g b) :=
  ⟨_, Classical.epsilon_spec ((exists_apart c Set.countable_empty).imp fun _ => And.left), rfl⟩

theorem move_join (h) : (join c).move h = join fun b => (c b).move h := Config.ext (Set.image_iUnion ..) rfl

theorem tensor_comap (p : α → J) : (tensor fun b => (c b).comap p) = (tensor c).comap fun a => (a.1, p a.2) := rfl

theorem tensor_map (j : SitedFieldEmbedding K K') : (tensor fun b => (c b).map j) = (tensor c).map j := Config.ext rfl (funext fun _ => (j.map_perm ..).symm)

theorem tensor_point (ξ : Galois.Point K K') : (tensor fun b => (c b).point ξ) = (tensor c).point ξ := Config.ext rfl (funext fun _ => (ξ.map_perm ..).symm)

variable {c}

theorem Apart.exists_eq (h : Apart fun b => (c b).move (g b)) : ∃ u, (tensor c).move u = join fun b => (c b).move (g b) := by
  obtain ⟨f, a, e⟩ := exists_tensor c
  have m b : ((c b).move (f b)).move (g b * (f b)⁻¹) = (c b).move (g b) := by simp [move_move]
  obtain ⟨u, k⟩ := Site.exists_glue (fun b => ((c b).move (f b)).countable) (fun b => g b * (f b)⁻¹) a
    (show Apart fun b => ((c b).move (f b)).move (g b * (f b)⁻¹) by simpa only [m] using h)
  refine ⟨u, ?_⟩
  rw [e, move_join]; congr! 2 with b
  rw [← m]; exact Config.ext (Set.image_congr (k b)) (funext fun j => On.congr (on ..) (k b))

theorem Apart.equiv_tensor (h : Apart fun b => (c b).move (g b)) : (join fun b => (c b).move (g b)).Equiv (tensor c) :=
  let ⟨_, e⟩ := h.exists_eq; e ▸ equiv_move ..

theorem Apart.join_equiv (h : Apart c) : (join c).Equiv (tensor c) := by
  simpa using Apart.equiv_tensor (c := c) (g := 1) (by simpa using h)

variable (c) in
theorem tensor_comp {e : γ → β} (i : e.Injective) : (tensor fun b => c (e b)).Equiv ((tensor c).comap fun a => (e a.1, a.2)) := by
  obtain ⟨g, a, h⟩ := exists_tensor c
  exact (Apart.equiv_tensor (c := fun b => c (e b)) (g := fun b => g (e b)) (a.comp_of_injective i)).symm.trans (equiv_of_ker (by rw [h]; rfl))
end

variable [Finite α] [Complete K] [IsRich K]

theorem Below.rk_inf {c c' : Config K α} (h : c.Below c' ε) {Y : α → K.Sub Unit} {Z : K.Sub Unit} (o : c.Off Y) (o' : c'.Off Y)
    (z : On c.sitesᶜ Z) (z' : On c'.sitesᶜ Z) : rk (Z ⊓ c.sol Y) ≤ rk (Z ⊓ c'.sol Y) + ε := by
  have both := Set.compl_union .. ▸ On.inter z z'
  obtain ⟨C, -, off, i⟩ := rich_top.exists_isCompl_off (X := Z) auxiliaryOperator_top (c.countable.union c'.countable) both
  have m := hasMap_projAlong i both off
  have r : (projAlong i).range = Z := by simpa using image_projAlong i ⊤
  generalize projAlong i = f at m r
  have key {c : Config K α} (o : c.Off Y) (m : (On c.sitesᶜ).HasMap f) : c.count (fun a => f.preimage (Y a)) = 1 - exc Z (c.sol Y) := by
    have e a := (preimage_sup (On.indep_compl (c.on a) m).symm (o.indep a a)).symm
    rw [count_eq fun a => m.preimage (o a), show (c.sol fun a => f.preimage (Y a)) = f.preimage (c.sol Y) by ext; simp [e], f.rk_preimage, r]; simp
  have := h fun a => f.preimage (Y a)
  rw [key o (On.mono m (by simp)), key o' (On.mono m (by simp)), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at this; linarith

theorem Below.tensor [Fintype β] {c c' : β → Config K α} {ε : β → ℝ} (h : ∀ b, (c b).Below (c' b) (ε b)) : (tensor c).Below (tensor c') (∑ b, ε b) := by
  classical
  intro Y
  obtain ⟨S, s, y⟩ := exists_on_family Y
  obtain ⟨g, a, d⟩ := exists_apart (Sum.elim c c') s
  let C b := (c b).move (g (.inl b))
  let C' b := (c' b).move (g (.inr b))
  have e {c : β → Config K α} {g : β → _} (a : Apart fun b => (c b).move (g b)) (d : ∀ b, Disjoint ((c b).move (g b)).sites S) :
      (Config.tensor c).count Y = rk (⊤ ⊓ Finset.univ.inf fun b => ((c b).move (g b)).sol fun a => Y (b, a)) :=
    (a.equiv_tensor id Y).symm.trans ((count_eq (off_of_disjoint (Set.disjoint_iUnion_left.2 d) y)).trans (congrArg _ (by ext; simp)))
  rw [e (c := c) (g := fun b => g (.inl b)) (a.comp_of_injective Sum.inl_injective) fun b => d (.inl b),
    e (c := c') (g := fun b => g (.inr b)) (a.comp_of_injective Sum.inr_injective) fun b => d (.inr b)]
  suffices ∀ (s : Finset β) Z, (∀ b ∈ s, On (C b).sitesᶜ Z ∧ On (C' b).sitesᶜ Z) →
      rk (Z ⊓ s.inf fun b => (C b).sol fun a => Y (b, a)) ≤ rk (Z ⊓ s.inf fun b => (C' b).sol fun a => Y (b, a)) + ∑ b ∈ s, ε b from
    this _ _ fun _ _ => ⟨(On _).top, (On _).top⟩
  have off {u v} (n : u ≠ v) (b : β) := On.compl (((Sum.elim c c' v).move (g v)).on_sol fun a => y (b, a)) ((a n).union_right (d u))
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert b s n ih =>
    intro Z z
    rw [Finset.forall_mem_insert] at z
    have ih := ih (Z ⊓ (C b).sol fun a => Y (b, a)) fun v m =>
      ⟨(On _).inf (z.2 v m).1 (off (u := .inl v) (v := .inl b) (by grind) b), (On _).inf (z.2 v m).2 (off (u := .inr v) (v := .inl b) (by simp) b)⟩
    have := Below.rk_inf (c := C b) (c' := C' b) (Z := Z ⊓ s.inf fun b => (C' b).sol fun a => Y (b, a)) (below_move.2 (h b))
      (off_of_disjoint (d (.inl b)) fun a => y (b, a)) (off_of_disjoint (d (.inr b)) fun a => y (b, a))
      ((On _).inf z.1.1 ((On _).finsetInf fun v m => off (u := .inl b) (v := .inr v) (by simp) v))
      ((On _).inf z.1.2 ((On _).finsetInf fun v m => off (u := .inr b) (v := .inr v) (by grind) v))
    rw [inf_right_comm, inf_right_comm Z _ ((C' b).sol _)] at this
    rw [Finset.inf_insert, Finset.inf_insert, Finset.sum_insert n, ← inf_assoc, ← inf_assoc]; linarith

theorem Equiv.tensor [Finite β] {c c' : β → Config K J} (h : ∀ b, (c b).Equiv (c' b)) : (tensor c).Equiv (tensor c') := fun α _ p Y => by
  have := Fintype.ofFinite β
  have key {c c' : β → Config K J} (h : ∀ b, (c b).Equiv (c' b)) : ((Config.tensor c).comap p).count Y ≤ ((Config.tensor c').comap p).count Y :=
    ((Below.tensor fun b => (h b).below fun a => (p a).2).comap (fun a => ((p a).1, a)) Y).trans_eq (by rw [Finset.sum_const_zero, add_zero]; rfl)
  exact (key h).antisymm (key fun b => (h b).symm)

end Config

namespace Test
variable (T : Test k ι A) (j : SitedFieldEmbedding k K) (x : ι → Family K A)

def part (b : Fin T.n) : Config K (Fin T.m) := (x (T.label b) (T.degree b)).comap fun a => (T.site a, T.order a)

theorem config_eq : T.config x = (Config.tensor (T.part x)).comap fun a => (T.factor a, a) := rfl

@[simp] theorem count_nonneg : 0 ≤ T.count j x := Config.count_nonneg ..

theorem count_le_one : T.count j x ≤ 1 := Config.count_le_one ..

theorem count_map (i : SitedFieldEmbedding K K') : T.count (i.comp j) (fun l => (x l).map i) = T.count j x := by
  rw [count, count, ← (T.config x).count_map i, config, config, Config.map_comap, ← Config.tensor_map]; rfl

@[simps] def relabel (e : ι → κ) : Test k κ A := { T with label b := e (T.label b) }

theorem count_relabel (e : ι → κ) (x : κ → Family K A) : (T.relabel e).count j x = T.count j fun l => x (e l) := rfl

@[simps] def map : Test K ι A := { T with mark a := j (T.mark a) }

theorem map_count (i : SitedFieldEmbedding K K') (x : ι → Family K' A) : (T.map j).count i x = T.count (i.comp j) x := rfl

theorem exists_of_finite [Finite α] [Finite β] (l : β → ι) {w : β → ℝ} (pos : ∀ b, 0 < w b) (p : α → β × A × ℝ) (Y : α → k.Sub Unit) :
    ∃ T : Test k ι A, ∀ {K : Lin} [Tensor K] (j : SitedFieldEmbedding k K) (x : ι → Family K A),
      T.count j x = ((Config.tensor fun b => x (l b) (w b)).comap p).count fun a => j (Y a) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin α
  refine ⟨⟨n, fun b => l (e.symm b), fun b => w (e.symm b), fun _ => pos _, m, fun a => e (p (f.symm a)).1, fun a => (p (f.symm a)).2.1,
    fun a => (p (f.symm a)).2.2, fun a => Y (f.symm a)⟩, fun j x => (Config.tensor_comp (fun b => x (l b) (w b)) e.symm.injective _ _).trans ?_⟩
  rw [← Config.count_comap _ f.symm fun a => .inr (f.symm.surjective a)]; simp

variable [Complete K] [IsRich K] {x} {x' : ι → Family K A}

theorem count_le_add (h : ∀ b, (T.part x b).Below (T.part x' b) ε) : T.count j x ≤ T.count j x' + T.n * ε := by
  simpa [count, config_eq] using (Config.Below.tensor h).comap (fun a => (T.factor a, a)) fun a => j (T.mark a)

theorem count_congr (h : ∀ l, ∀ w > 0, (x l w).Equiv (x' l w)) : T.count j x = T.count j x' := Config.Equiv.tensor (fun b => h _ _ (T.degree_pos b)) _ _

omit [Complete K] [IsRich K] in
theorem exists_mean [Complete k] [IsRich k] [Fintype β] [Nonempty β] (T : β → Test k ι A) : ∃ U : Test k ι A,
    ∀ {K : Lin} [Tensor K] (j : SitedFieldEmbedding k K) (x : ι → Family K A), U.count j x = (∑ b, (T b).count j x) / Fintype.card β := by
  classical
  obtain ⟨S, s, y⟩ := exists_on_family fun a : Σ b, Fin (T b).m => (T a.1).mark a.2
  obtain ⟨Q, r, -, q⟩ := (rich_top (Ω := k)).1.exists_uniform β s
  obtain ⟨R, c, o⟩ := exists_on_family Q
  obtain ⟨U, e⟩ := exists_of_finite (k := k) (fun v : Σ b, Fin (T b).n => (T v.1).label v.2) (fun v => (T v.1).degree_pos v.2)
    (fun a : Σ b, Fin (T b).m => (⟨a.1, (T a.1).factor a.2⟩, (T a.1).site a.2, (T a.1).order a.2)) fun a => Q.mix fun b => if a.1 = b then (T a.1).mark a.2 else ⊤
  refine ⟨U, fun {K} _ j x => ?_⟩
  let X (v : Σ b, Fin (T b).n) := x ((T v.1).label v.2) ((T v.1).degree v.2)
  let C := (Config.tensor X).comap fun a : Σ b, Fin (T b).m => (⟨a.1, (T a.1).factor a.2⟩, (T a.1).site a.2, (T a.1).order a.2)
  let Y (b) (a : Σ b, Fin (T b).m) := j (if a.1 = b then (T a.1).mark a.2 else ⊤)
  have on b a : On S (Y b a) := j.on (by split; exacts [y a, (On _).top])
  have t b : (T b).count j x = C.count (Y b) := by
    refine (Config.tensor_comp X (sigma_mk_injective (i := b)) _ _).trans ?_
    rw [← C.count_comap (Sigma.mk b) fun ⟨u, a⟩ => by by_cases h : u = b; exacts [.inr (h ▸ ⟨a, rfl⟩), .inl (by simp [Y, h])]]
    simp [C, Y]
  obtain ⟨g, d⟩ := C.exists_disjoint (s.union c)
  rw [Set.disjoint_union_right] at d
  have q' : (Q.image j.toEmb).In (On Sᶜ) := fun b => j.on (q b)
  have o' : (Q.image j.toEmb).In (On R) := fun b => j.on (o b)
  have k a := o'.off_of_disjoint d.2 ((C.move g).on a)
  simp only [e, t, Q.map_mix j.toEmb, fun b => Config.count_eq_move (Config.off_of_disjoint d.1 (on b))]
  refine (Config.count_eq_move (c := C) (g := g) (Y := fun a => (Q.image j.toEmb).mix (Y · a)) fun a =>
    Maass.Partition.In.mix (fun b => On.compl (o' b) d.2) fun b => On.compl (on b a) d.1).trans ?_
  rw [show ((C.move g).sol fun a => (Q.image j.toEmb).mix (Y · a)) = (Q.image j.toEmb).mix fun b => (C.move g).sol (Y b) by
    simp only [Config.sol, Maass.Partition.mix_inter, fun a => Maass.Partition.mix_sup _ (fun _ => k a) fun b => q'.off_compl (on b a),
      Maass.Partition.mix_const _ (k _)],
    Maass.Partition.rk_mix _ fun b => Config.sol_mem _ k fun a => q'.off_compl (on b a), Finset.sum_div]
  simp [r, inv_mul_eq_div]

end SteinbergForms.Theta.Test
