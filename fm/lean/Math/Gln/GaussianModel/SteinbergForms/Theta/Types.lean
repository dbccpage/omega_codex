import Gln.GaussianModel.SteinbergForms.Theta.KernelFormula
import Gln.GaussianModel.MaassForms.RichFields.Specialisation

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {k k' K K' K'' : Lin} [Tensor k] [Tensor k'] [Tensor K] [Tensor K'] [Tensor K''] {J α β ι κ A A' : Type} {S : Set Site}
  {j : SitedFieldEmbedding k K} {j' : SitedFieldEmbedding k K'} {j'' : SitedFieldEmbedding k K''} {c ε : ℝ}

namespace Config

def block [Finite α] (c : Config K α) : K.Sub α := inter fun a => (c.ker a).comap (.pull fun _ => a)

theorem count_block [Finite α] (c : Config K α) {Z C : K.Sub α} {Φ : K.Sub (α ⊕ Unit)} (i : IsCompl Z C) (h : IsPacking Φ) (d : Disjoint c.sites S) (z : On S Z)
    (o : On S C) (φ : On (c.sites ∪ S)ᶜ Φ) :
    c.count (fun a => pack Φ (Lin.Sub.ker (.pull fun _ : Unit => a) ⊓ Z ⊔ C)) = (Nat.card α - exc Z c.block) / Nat.card α := by
  have m := hasMap_projAlong i z o
  have pre X : (projAlong i).preimage X = X ⊓ Z ⊔ C := by
    refine le_antisymm (fun x h => ?_) (sup_le (fun x h => ?_) fun x h => by simp [(projAlong_eq_zero i).2 h])
    · exact Lin.Sub.mem_sup.2 ⟨projAlong i x, mem_inf.2 ⟨Lin.Map.mem_preimage.1 h, projAlong_mem i x⟩, _, sub_projAlong_mem i x, by simp⟩
    · rw [Lin.Map.mem_preimage, (projAlong_eq_self i).2 h.2]; exact h.1
  have r : (projAlong i).range = Z := by simpa using image_projAlong i ⊤
  simp only [← pre]
  generalize projAlong i = f at m r
  have e a : c.ker a ⊔ pack Φ (f.preimage (.ker (.pull fun _ : Unit => a))) = pack Φ (f.preimage ((c.ker a).comap (.pull fun _ => a))) := by
    have e := preimage_pow (On.indep (c.on a) ((Class.HasMap.ofMat (.pull fun _ : Unit => a)).comp m) d).symm
    have k := On.indep_compl (On.inl (c.on a)) φ
    have p := h.packs.pack_pow k.symm
    rw [pow_unit] at e p
    conv_lhs => rw [← p, ← h.packs.pack_sup (Indep.base ((GaussianFoundations.Apart Φ).pow k)) (On.indep_compl (On.inr (m.preimage ((On _).comap (On _).bot))) φ).base]
    congr 1; convert e.symm <;> ext <;> simp
  rw [count_eq fun a => (On _).pack (On.mono φ (by simp)) (On.compl (m.preimage ((On _).comap (On _).bot)) d),
    ← h.packs.pack_eq (X := f.preimage c.block) (Y := c.sol _) fun x y t => by simp [e, h.packs.mem_pack_iff t, block],
    h.rk_pack (X := f.preimage c.block) (On.indep_compl (Class.HasMap.preimage (On.inr m) ((On _).inter fun a => (On _).comap (On.inl (c.on a)))) φ), f.rk_preimage, r]

variable (j j') in
def SameCounts (C : Config K J) (C' : Config K' J) : Prop :=
  ∀ ⦃α : Type⦄ [Finite α] (p : α → J) (Y : α → k.Sub Unit), ((C.comap p).count fun a => j (Y a)) = (C'.comap p).count fun a => j' (Y a)

variable {C D : Config K J} {C' D' : Config K' J}

theorem SameCounts.congr (h : SameCounts j j' C C') (e : D.Equiv C) (e' : D'.Equiv C') : SameCounts j j' D D' := fun _ _ p Y => by rw [e, e', h]

theorem SameCounts.comap (h : SameCounts j j' C C') (q : β → J) : SameCounts j j' (C.comap q) (C'.comap q) := fun _ _ p => h fun a => q (p a)

theorem SameCounts.rk_ker (h : SameCounts j j' C C') (a) : rk (C.ker a) = rk (C'.ker a) := by
  simpa only [Config.rk_ker, Lax.map_bot] using h (fun _ : Unit => a) fun _ => ⊥

variable [Complete k] [IsRich k] (h : SameCounts j j' C C') (d : Disjoint C.sites S) (d' : Disjoint C'.sites S)
include h d d'

theorem SameCounts.rk_block [Finite α] (p : α → J) {Z : k.Sub α} (z : On S Z) : rk ((C.comap p).block ⊓ j Z) = rk ((C'.comap p).block ⊓ j' Z) := by
  cases isEmpty_or_nonempty α
  · simp [rk_eq_zero.1 (le_antisymm ((rk_le_card Z).trans (by simp)) (rk_nonneg Z)), rk_bot]
  have n := C.countable.union C'.countable
  have z := On.compl z (d.union_left d')
  obtain ⟨D, -, o, i⟩ := rich_top.exists_isCompl_off (X := Z) auxiliaryOperator_top n z
  obtain ⟨T, s, t, o⟩ := On.exists_countable_family (X := ![Z, D]) (Fin.forall_fin_two.2 ⟨z, o⟩)
  obtain ⟨Φ, φ, -⟩ := (rich_top (Ω := k)).1 α
  obtain ⟨g, f⟩ := exists_on_compl (n.union t) Φ
  rw [Set.subset_compl_iff_disjoint_left, Set.disjoint_union_left] at s
  have e := h p fun a => pack (perm g Φ) (Lin.Sub.ker (.pull fun _ : Unit => a) ⊓ Z ⊔ D)
  simp only [Hom.map_pack, Hom.map_sup, Hom.map_inf, Hom.map_comap, Lax.map_bot] at e
  rw [(C.comap p).count_block (isCompl_hom i j.toHom) ((φ.perm g).hom j.toHom) s.1 (j.on (o 0)) (j.on (o 1)) (j.on (On.mono f (by rw [comap_sites]; grind))),
    (C'.comap p).count_block (isCompl_hom i j'.toHom) ((φ.perm g).hom j'.toHom) s.2 (j'.on (o 0)) (j'.on (o 1)) (j'.on (On.mono f (by rw [comap_sites]; grind))),
    div_left_inj' (mod_cast Nat.card_pos.ne')] at e
  simpa [excess_eq_rank_sub_rank_inf₂, inf_comm] using e

theorem SameCounts.exists_pEmb : ∃ (P : Class K) (ψ : PartialRankEmbedding P K'), (∀ a, P (C.ker a) ∧ ψ (C.ker a) = C'.ker a) ∧
    ∀ {ι : Type} [Finite ι] {X : k.Sub ι}, On S X → P (j X) ∧ ψ (j X) = j' X := by
  have : SameRanks ((j.transfer j').toPartialRankEmbedding.restrict (inf_le_left (b := On S))) C.ker C'.ker := .of_pi fun n p Z z => by
    obtain ⟨⟨Z, rfl⟩, o⟩ : (∃ X, j X = Z) ∧ On S Z := by simpa using z
    convert (h.rk_block d d' (fun a => p a.1) (j.on_iff.1 o)).symm using 3
    · ext; simp [block, Unique.forall_iff]
    · exact j.transfer_apply j'
    · ext; simp [block, Unique.forall_iff]
  obtain ⟨ψ, a, b⟩ := this.exists_adjoin
  refine ⟨_, ψ, fun i => ⟨Class.adjoin_self _ _ i, b i⟩, fun {_ _ X} o => ?_⟩
  have m : (j.range.toClass ⊓ On S) (j X) := by simpa using o
  exact ⟨Class.le_adjoin _ _ m, (a m).trans (j.transfer_apply j')⟩

end Config

variable {x y : ι → Family K A} {x' : ι → Family K' A} {x'' : ι → Family K'' A} {d : ℕ}

theorem sameTests_comp_map (j : SitedFieldEmbedding k K) (i : SitedFieldEmbedding K K') (x : ι → Family K A) : HaveSameType j (i.comp j) x fun l => (x l).map i := fun T => (T.count_map j x i).symm

theorem sameTests_of_family_equiv [Complete K] [IsRich K] (j : SitedFieldEmbedding k K) (h : ∀ l, ∀ w > 0, (x l w).Equiv (y l w)) : HaveSameType j j x y := fun T => T.count_congr j h

namespace HaveSameType
variable (h : HaveSameType j j' x x')
include h

protected theorem symm : HaveSameType j' j x' x := fun T => (h T).symm
protected theorem trans (h' : HaveSameType j' j'' x' x'') : HaveSameType j j'' x x'' := fun T => (h T).trans (h' T)
theorem relabel (e : κ → ι) : HaveSameType j j' (fun l => x (e l)) fun l => x' (e l) := fun T => h (T.relabel e)
theorem restrict (i : SitedFieldEmbedding k' k) : HaveSameType (j.comp i) (j'.comp i) x x' := fun T => h (T.map i)

theorem comap (e : A' → A) : HaveSameType j j' (fun l => (x l).comap e) fun l => (x' l).comap e := fun T => h { T with site a := e (T.site a) }

theorem tensor [Finite β] (l : β → ι) {w : β → ℝ} (pos : ∀ b, 0 < w b) :
    Config.SameCounts j j' (.tensor fun b => x (l b) (w b)) (.tensor fun b => x' (l b) (w b)) := fun _ _ p Y => by
  obtain ⟨T, e⟩ := Test.exists_of_finite l pos p Y
  rw [← e, ← e, h]

theorem sameCounts (l : ι) {w : ℝ} (pos : 0 < w) : Config.SameCounts j j' (x l w) (x' l w) :=
  (((h.tensor (fun _ : Unit => l) fun _ => pos).congr (Config.Apart.join_equiv Subsingleton.pairwise) (Config.Apart.join_equiv Subsingleton.pairwise)).comap
    ((), ·)).congr (Config.equiv_of_ker rfl) (Config.equiv_of_ker rfl)

variable [Complete k] [IsRich k] [Complete K] [Complete K']

theorem regular {p : Pattern k A} {l : ι} (r : (p.map j).Regular (x l) d c) : (p.map j').Regular (x' l) d c := by
  have := p.degree_pos
  refine ⟨r.pos, fun {t _} z a b => (r.mass z a b).trans_eq (congrArg _ ((h.sameCounts l (w := p.degree + t) (by positivity)).rk_ker _)), fun {s t ν ν'} z a b u v => ?_⟩
  have : 0 < t - s := pos_of_mul_pos_right (a.trans_le u) r.pos.le
  obtain ⟨S, n, o⟩ := exists_on_family p.mark
  let w (b : Bool) := p.degree + cond b s t
  obtain ⟨g, i, d⟩ := Config.exists_apart (fun b => x l (w b)) n
  obtain ⟨g', i', d'⟩ := Config.exists_apart (fun b => x' l (w b)) n
  have same := (h.tensor (fun _ => l) (w := w) fun b => by cases b <;> simp [w] <;> linarith).congr i.equiv_tensor i'.equiv_tensor
  obtain ⟨P, ψ, e, f⟩ := same.exists_pEmb (Set.disjoint_iUnion_left.2 d) (Set.disjoint_iUnion_left.2 d')
  let C b ν := ((p.map j).config (x l) (cond b s t) ν).move (g b)
  let C' b ν := ((p.map j').config (x' l) (cond b s t) ν).move (g' b)
  have ker b ν (a : Option (Fin p.n)) : P ((C b ν).ker a) ∧ ψ ((C b ν).ker a) = (C' b ν).ker a := e (b, _)
  have jets b ν : P ((C b ν).jets fun a => j (p.mark a)) ∧ ψ ((C b ν).jets fun a => j (p.mark a)) = (C' b ν).jets fun a => j' (p.mark a) := by
    have m a := P.sup (ker b ν (some a)).1 (f (o a)).1
    refine ⟨P.sup (P.inter m) (ker ..).1, (ψ.map_sup (P.inter m) (ker ..).1).trans (congrArg₂ _ ((ψ.map_inter m).trans (congrArg _ (funext fun a => ?_))) (ker ..).2)⟩
    exact (ψ.map_sup (ker ..).1 (f (o a)).1).trans (congrArg₂ _ (ker ..).2 (f (o a)).2)
  have k := ψ.mono (jets true ν).1 (P.sup (ker true ν none).1 (jets false ν').1) ((Config.fills_span_iff (c := C true ν) (c' := C false ν') n (d true) (d false)
    (i (by simp)) (fun a => j.on (o a)) fun a => j.on (o a)).1 ((Config.fills_move ..).2 ((r.fills z a b u v).anti (Config.span_move ((p.map j).config (x l) s ν) _ _).le)))
  rw [ψ.map_sup (ker ..).1 (jets ..).1, (jets ..).2, (jets ..).2, (ker ..).2] at k
  have k := (Config.fills_span_iff (c := C' true ν) (c' := C' false ν') n (d' true) (d' false) (i' (by simp)) (fun a => j'.on (o a)) fun a => j'.on (o a)).2 k
  exact ((Config.fills_move ..).1 k).anti (Config.span_move ..).ge

omit h [Complete k] [IsRich k] in
private theorem exists_pair {p : Pattern k A} {x : Family K A} {x' : Family K' A} {n m : ℕ} [NeZero n] {ν : ℝ} (w : p.Precise d n m c ν ε)
    (r : (p.map j).Regular x d c) (r' : (p.map j').Regular x' d c) (on : p.In (On S)) (g g' : Fin n × Fin m → Equiv.Perm Site)
    (i : Config.Apart fun b => (x (p.degree + p.param b.1)).move (g b)) (i' : Config.Apart fun b => (x' (p.degree + p.param b.1)).move (g' b))
    (o : ∀ b, Disjoint ((x (p.degree + p.param b.1)).move (g b)).sites S) (o' : ∀ b, Disjoint ((x' (p.degree + p.param b.1)).move (g' b)).sites S)
    {P : Class K} (ψ : PartialRankEmbedding P K') (f : ∀ {X : k.Sub Unit}, On S X → P (j X) ∧ ψ (j X) = j' X)
    (e : ∀ b a, P (perm (g b) ((x (p.degree + p.param b.1)).ker a)) ∧
      ψ (perm (g b) ((x (p.degree + p.param b.1)).ker a)) = perm (g' b) ((x' (p.degree + p.param b.1)).ker a)) :
    ∃ X, P X ∧ dist X ((p.map j).value x) < ε ∧ dist (ψ X) ((p.map j').value x') < ε := by
  have q (k : Fin n) := f (X := p.slots n k) (on.label _)
  have y k := f (on.mark k)
  have e b (a : Option (Fin p.n)) : P (perm (g b) (((p.map j).config x (p.param b.1) ν).ker a)) ∧
    ψ (perm (g b) (((p.map j).config x (p.param b.1) ν).ker a)) = perm (g' b) (((p.map j').config x' (p.param b.1) ν).ker a) := e b _
  have u := (w.map j).dist_lt (g := g) r i ⟨fun _ => j.on (on.mark _), fun _ => j.on (on.label _)⟩ o
  have v := (w.map j').dist_lt (g := g') r' i' ⟨fun _ => j'.on (on.mark _), fun _ => j'.on (on.label _)⟩ o'
  have t := pHom_formula ψ.toPHom (fun k => (q k).1) (fun k => (y k).1) fun b a => (e b a).1
  simp only [(q _).2, (y _).2, (e _ _).2] at t
  exact ⟨_, formula_mem (fun k => (q k).1) (fun k => (y k).1) fun b a => (e b a).1, u, by rw [t]; exact v⟩

omit h in
private theorem dist_rk_pi [Fintype α] {X Y : α → K.Sub Unit} (Z) (h : ∀ a, dist (X a) (Y a) < ε) : dist (rk (pi X ⊓ Z)) (rk (pi Y ⊓ Z)) ≤ Fintype.card α * ε := by
  grw [Real.dist_eq, abs_rk_sub_le, dist_inf_inf]
  simpa [dist_pi] using Finset.sum_le_sum (s := .univ) fun a _ => (h a).le

theorem rk_values [Finite α] (p : α → Pattern k A) (l : α → ι) (r : ∀ a, ∃ d c, ((p a).map j).Regular (x (l a)) d c) (Z : k.Sub (α × Unit)) :
    rk ((pi fun a => ((p a).map j').value (x' (l a))) ⊓ j' Z) = rk ((pi fun a => ((p a).map j).value (x (l a))) ⊓ j Z) := by
  have := Fintype.ofFinite α
  choose d c r using r
  refine eq_of_forall_dist_le fun δ pos => ?_
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt pos (2 * Fintype.card α)
  choose n _ m ν w using fun a => (p a).exists_precise (d a) (r a).pos pos
  obtain ⟨S, s, z, on⟩ := Site.exists_large ((eventually_on Z).and (eventually_all.2 fun a =>
    let ⟨_, c, o⟩ := (p a).exists_on; show ∀ᶠ S in Site.large, (p a).In (On S) from (Site.eventually_subset c).mono fun _ l => o.mono fun _ _ _ h => On.mono h l))
  let W (b : Σ a, Fin (n a) × Fin (m a)) := (p b.1).degree + (p b.1).param b.2.1
  obtain ⟨g, i, o⟩ := Config.exists_apart (fun b => x (l b.1) (W b)) s
  obtain ⟨g', i', o'⟩ := Config.exists_apart (fun b => x' (l b.1) (W b)) s
  have same := h.tensor (w := W) (fun b => l b.1) fun b => add_pos (p b.1).degree_pos ((p b.1).param_pos b.2.1)
  have t := i.equiv_tensor
  have t' := i'.equiv_tensor
  obtain ⟨P, ψ, e, f⟩ := (same.congr t t').exists_pEmb (S := S) (Set.disjoint_iUnion_left.2 o) (Set.disjoint_iUnion_left.2 o')
  have key a := exists_pair (w a) (r a) (h.regular (r a)) (on a) (g ⟨a, ·⟩) (g' ⟨a, ·⟩) (fun b b' n => @i ⟨a, b⟩ ⟨a, b'⟩ (by simpa))
    (fun b b' n => @i' ⟨a, b⟩ ⟨a, b'⟩ (by simpa)) (o ⟨a, ·⟩) (o' ⟨a, ·⟩) ψ f fun b v => e (⟨a, b⟩, v)
  choose X mem u v using key
  have e := ψ.rk_eq (P.inf (P.pi mem) (f z).1)
  rw [ψ.map_inf (P.pi mem) (f z).1, ψ.map_pi mem, (f z).2] at e
  have u := dist_rk_pi (j Z) u
  have v := dist_rk_pi (j' Z) v
  rw [e] at v
  exact (dist_triangle_left ..).trans ((add_le_add v u).trans (by linarith))

theorem sameType {G : Type*} (p : G → Pattern k A) (l : G → ι) (r : ∀ g, ∃ d c, ((p g).map j).Regular (x (l g)) d c) :
    SameType (j.transfer j') (fun g => ((p g).map j).value (x (l g))) fun g => ((p g).map j').value (x' (l g)) := .of_pi fun n u g Z z => by
  obtain ⟨Z, rfl⟩ : ∃ X, j X = Z := by simpa using z
  have e {K : Lin} [Tensor K] (j : SitedFieldEmbedding k K) (p : Pattern k A) u : (p.map j).move u = (p.move u).map j := by
    simp [Pattern.map, Pattern.move, Label.image, j.map_perm]
  simp only [Pattern.perm_value, e, SitedFieldEmbedding.transfer_apply]
  exact h.rk_values _ _ (fun a => let ⟨d, c, r⟩ := r (g a); ⟨d, c, e j .. ▸ r.move _⟩) Z

end SteinbergForms.Theta.HaveSameType
