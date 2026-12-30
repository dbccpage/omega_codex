import Gln.GaussianModel.SteinbergForms.Descent.Words.RegularSections

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset
open Minors.Modules (Plain on_D factors)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P J ι : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {k : S.Ground}
  [Fintype J] [DecidableEq J] [Fintype ι] {R : Set Site} {t u δ ε : ℝ}
set_option linter.unusedSectionVars false

namespace Tree
variable (X : Tree S t)

theorem of_lattice {a} (m : a ∈ X.lattice) : a ≤ X.T.space ∧ On X.T.sites a := latticeClosure_min (t := {a | a ≤ X.T.space ∧ On X.T.sites a})
  (Set.insert_subset ⟨bot_le, Class.bot _⟩ (Set.range_subset_iff.2 fun _ => ⟨inf_le_left, Class.inf _ X.T.on_space (on_D (X.T.subset_sites _) (X.T.subset_sites _))⟩))
  ⟨fun _ a _ b => ⟨sup_le a.1 b.1, Class.sup _ a.2 b.2⟩, fun _ a _ b => ⟨inf_le_left.trans a.1, Class.inf _ a.2 b.2⟩⟩ m

theorem rk_le {n} (c : Fintype.card X.V ≤ n) : rk X.T.space ≤ (1 ⊔ G.vol fun _ => t) ^ n * X.T.unit := by
  rw [Tuple.space, SteinbergForms.Cycle.Flat.rk_finsetInf_of_on (X.T.frame · |>.on_space) X.T.disjoint]; simp only [Frame.rk_space, prod_mul_distrib]
  rw [mul_comm]; refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_right₀ le_sup_left c)) X.T.unit_pos.le
  exact (prod_le_prod₀ (fun _ _ => (G.vol_pos (Frame.width_pos _)).le) fun v _ => le_sup_of_le_right (prod_le_prod₀ (fun a _ => (pow_pos (Frame.width_pos _ a) _).le)
    fun a _ => pow_le_pow_left₀ (Frame.width_pos _ a).le ((X.frame v).2 a).2 _)).trans_eq (prod_const _)

theorem modular {B : Family J k} {α v s} (w : (X.twigs α v univ s (.ofIsEmpty (α := Empty))).Wide S.toFrames (X.frames B s)) (d : Disjoint X.T.sites B.sites) {a b}
    (x : a ∈ X.lattice) (y : b ∈ X.lattice) : letI f (a) := exc (X.T.space ⊓ s.inf (B.frame · |>.space)) ((s.sup fun j => (X.T.frame (v j)).D (B.frame j) α) ⊔ a)
      f (a ⊓ b) + f (a ⊔ b) = f a + f b := by
  obtain ⟨L, sub, dist⟩ := w.distributes
  let A : Tuple Ω G P _ := ⟨X.frames B s, w.sites⟩
  have cuts : Minors.Modules.Cuts (factors A) (Frame.joint (X.frames B s)) := .finsetInf fun v _ => .frame (factors A) v
  rw [joint_frames] at sub cuts
  have pD (j) (m : j ∈ s) := Plain.D (T := A) (.inl ⟨.inl (v j), rfl⟩) (.inl ⟨.inr ⟨j, m⟩, rfl⟩) α
  have pl {a} (m : a ∈ X.lattice) : Plain (factors A) a := .of (Sum.rec (fun v => .inl ((X.of_lattice m).1.trans (inf_le (mem_univ v))))
    fun j => .inr (On.compl (X.of_lattice m).2 (d.symm.mono_left (B.frame_subset j))))
  set T := X.T.space ⊓ s.inf (B.frame · |>.space); set D := s.sup fun j => (X.T.frame (v j)).D (B.frame j) α
  have ⟨p, mD⟩ : Plain (factors A) D ∧ T ⊓ D ∈ L := sup_induction (p := fun D => Plain (factors A) D ∧ T ⊓ D ∈ L)
    ⟨.of (by simp), sub (.inl (inf_bot_eq _))⟩ (fun _ a _ b => ⟨a.1.sup b.1, (cuts a.1).2 b.1 ▸ L.sup_mem a.2 b.2⟩) fun j m => ⟨pD j m, sub (.inr (.inr ⟨.inr ⟨j, m⟩, rfl⟩))⟩
  have mem : X.lattice ⊆ {a | a ∈ X.lattice ∧ T ⊓ a ∈ L} := latticeClosure_min (fun a m => ⟨subset_latticeClosure m, sub (by
      obtain rfl | ⟨e, rfl⟩ := m
      exacts [.inl (inf_bot_eq _), .inr (.inr ⟨.inl ⟨e, mem_univ _⟩, by dsimp only; rw [← inf_assoc, inf_eq_left.2 (show T ≤ _ from inf_le_left)]; rfl⟩)])⟩)
    ⟨fun _ a _ b => ⟨isSublattice_latticeClosure.1 a.1 b.1, (cuts (pl a.1)).2 (pl b.1) ▸ L.sup_mem a.2 b.2⟩,
      fun _ a _ b => ⟨isSublattice_latticeClosure.2 a.1 b.1, inf_inf_distrib_left T .. ▸ L.inf_mem a.2 b.2⟩⟩
  change Plain _ D at p; change T ⊓ D ∈ L at mD
  simp only [excess_eq_rank_sub_rank_inf₂, (cuts p).2 (pl x), (cuts p).2 (pl y), (cuts p).2 (pl (isSublattice_latticeClosure.2 x y)), (cuts p).2 ((pl x).sup (pl y))]
  rw [(cuts (pl x)).2 (pl y), inf_inf_distrib_left T a, sup_inf_of dist mD (mem x).2 (mem y).2, sup_sup_distrib_left (T ⊓ D)]
  linarith [rk_sup_add_inf (T ⊓ D ⊔ T ⊓ a) (T ⊓ D ⊔ T ⊓ b)]

end Tree

variable (A : Family ι k) (B : Family J k) (m : J → ι)

def leafRelations (α : Cell G) (s : Finset J) : Ω.Sub Unit := (s.sup fun j => (A.frame (m j)).D (B.frame j) α) ⊔ s.sup B.co ⊔ univ.sup A.co

theorem on_leafRelations (α) {s} (a : A.sites ⊆ R) (b : ∀ j ∈ s, B.zone j ⊆ R) : On R (leafRelations A B m α s) :=
  Class.sup _ (Class.sup _ (Class.finsetSup _ fun j h => on_D ((A.frame_subset _).trans a) ((B.subset j).trans (b j h)))
    (Class.finsetSup _ fun j h => On.mono (B.on_co j) (b j h))) (Class.finsetSup _ fun i _ => On.mono (A.on_co i) ((A.zone_subset i).trans a))

variable {B} in
theorem Sections.apart {M α} (x : Sections B M α u δ) : Pairwise fun i j => Disjoint (B.zone i ∪ x.spare i) (B.zone j ∪ x.spare j) := fun i j n =>
  ((B.disjoint n).union_right (x.fresh i j)).union_left ((x.fresh j i).symm.union_right (x.disjoint n))

set_option maxHeartbeats 800000 in
theorem thin_kernels (w : ∀ i a, 2 ≤ (A.frame i).width a) (unit : ∀ j, (B.frame j).unit = u) (u0 : 0 < u) (n : ℕ) (t) {N} (big : Fintype.card J < N) (e0 : 0 < ε) :
    ∀ᶠ α in G.thin, ∀ (x : Sections B (A.frame <| m ·) α u (α.area ^ N)) (X : Tree S t) E, Fintype.card X.V ≤ n → Set.range A.frame ⊆ Set.range X.T.frame →
      (∀ j, Disjoint (X.T.sites ∪ A.sites) (B.zone j ∪ x.spare j)) → On (X.T.sites \ A.sites) E → A.tuple.space ⊓ E = X.T.space → ∀ a ∈ X.lattice,
        letI g (a s) (c : Finset J) := exc E (leafRelations A B m α s ⊔ a ⊔ c.sup x.sub) / (u * α.area) ^ #s
        Kernels (g a) (ε * X.T.unit) ∧ ∀ b ∈ X.lattice, ∀ s, g (a ⊓ b) s ∅ + g (a ⊔ b) s ∅ ≤ g a s ∅ + g b s ∅ := by
  classical
  have r0 : 0 < rk A.tuple.space := by
    rw [Tuple.space, SteinbergForms.Cycle.Flat.rk_finsetInf_of_on (A.tuple.frame · |>.on_space) A.tuple.disjoint]; exact prod_pos fun _ _ => rk_space_pos _
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt e0 ((Fintype.card J + 2) ^ (2 ^ n + 1) * (1 + (1 ⊔ G.vol fun _ => t) ^ n / rk A.tuple.space))
  filter_upwards [thin_deltas (t := t) (w <| m ·) unit u0 n big δ0, Tree.thin_fits (t := t) (B := B) (w <| m ·) one_pos, Cell.thin_ne_zero]
    with α h fits ne x X E card marks off oE eE
  choose v hv using fun i => marks ⟨i, rfl⟩
  have dB : Disjoint (X.T.sites ∪ A.sites) B.sites := Set.disjoint_iUnion_right.2 fun j => (off j).mono_right Set.subset_union_left
  have d := dB.mono_left Set.subset_union_left
  have lE : X.T.space ≤ E := eE ▸ inf_le_right
  have key {a} (z : a ∈ X.lattice) {s c : Finset J} : exc E (leafRelations A B m α s ⊔ a ⊔ c.sup x.sub) =
      exc (X.T.space ⊓ s.inf (B.frame · |>.space)) ((s.sup fun j => (A.frame (m j)).D (B.frame j) α) ⊔ a ⊔ c.sup x.sub) := by
    have ⟨l, o⟩ := X.of_lattice z
    rw [← eE, inf_comm, ← B.quotRank_sup_complement_eq s (.sup (.sup (.finsetSup fun j _ => B.plain_D (.inr (by sites [A.frame_subset (m j)])) (.inl ⟨_, rfl⟩) _) (B.plain_off (by sites)))
      (.finsetSup fun j _ => .of fun i => (eq_or_ne i j).imp (fun e : i = j => e ▸ x.le j) fun n => On.compl (x.on_sub j) ((x.apart n).mono_left Set.subset_union_left)))
      (B.plain_off (by rw [eE]; sites [X.T.on_space]))]
    refine .trans (congrArg _ (by unfold leafRelations; ac_rfl)) (A.quotRank_sup_complement_eq univ (.sup (.sup (.sup (.finsetSup fun j _ => A.plain_D (.inl ⟨_, rfl⟩) (.inr (by sites [B.frame_subset j])) _)
      (.of fun i => .inl (l.trans (eE.ge.trans (inf_le_left.trans (inf_le (mem_univ i))))))) (.finsetSup fun j _ => A.plain_off (by sites [x.on_sub j, off j])))
      (.finsetSup fun j _ => A.plain_off (by sites [B.on_co j, B.zone_subset j]))) (A.plain_off (by sites)))
  have base (a) (y : a ∈ X.lattice) (b) (z : b ∈ X.lattice) (s : Finset J) : letI g (a) := exc E (leafRelations A B m α s ⊔ a ⊔ Finset.sup ∅ x.sub) / (u * α.area) ^ #s
      g (a ⊓ b) + g (a ⊔ b) ≤ g a + g b := by
    have := X.modular (fits X (v <| m ·) (hv <| m ·) d univ s (.ofIsEmpty (α := Empty))).toWide d y z
    simp only [key y, key z, key (isSublattice_latticeClosure.1 y z), key (isSublattice_latticeClosure.2 y z)]
    simp only [hv] at this; simp only [sup_empty, sup_bot_eq, ← add_div, this, le_rfl]
  refine fun a z => ⟨?_, base a z⟩
  have far (j) {Y : Ω.Sub Unit} (o : On X.T.sites Y) := On.compl (On.inl o) (off j).symm
  have i (s) : Indep E (leafRelations A B m α s) := On.indep oE (on_leafRelations A B m α Set.subset_union_left fun j _ => (B.zone_subset j).trans Set.subset_union_right) (by sites)
  let C : Cube Ω J := ⟨E, leafRelations A B m α, x.sub, u * α.area, _, mul_pos u0 (Cell.area_pos.2 ne), fun _ _ l => by unfold leafRelations; gcongr, x.apart, x.on_sub, x.rk_sub,
    (far · (On.mono oE Set.sdiff_subset)), fun {j s} n => on_leafRelations A B m α ((off j).mono_left Set.subset_union_right).subset_compl_right fun i h =>
      ((x.apart (ne_of_mem_of_not_mem h n)).mono_left Set.subset_union_left).subset_compl_right, (.of_indep <| i ·)⟩
  obtain ⟨L, sub, dist⟩ := X.wide.distributes
  have le : X.lattice ⊆ L := latticeClosure_min ((Set.insert_subset_insert (Set.subset_insert ..)).trans sub) L.isSublattice
  let σ (b : Finset X.E) := X.T.space ⊓ b.sup X.edge
  have add (b c) : σ (b ∪ c) = σ b ⊔ σ c := (congrArg _ sup_union).trans ((X.cuts (X.plain_edges b)).2 (X.plain_edges c))
  have mem (b) : σ b ∈ X.lattice := by
    induction b using Finset.induction_on with
    | empty => exact subset_latticeClosure (.inl (inf_bot_eq _))
    | insert e b _ i => rw [insert_eq, add]; exact isSublattice_latticeClosure.1 (subset_latticeClosure (.inr ⟨e, by simp [σ]⟩)) i
  have u1 := X.T.unit_pos; have r1 := rk_nonneg E
  refine fun s c j p q => (C.lattice (A := univ.image σ) (L := ⟨X.lattice, isSublattice_latticeClosure.1, isSublattice_latticeClosure.2⟩) (δ := δ * (X.T.unit + rk E))
    (forall_mem_image.2 fun b _ => mem b) (fun a x b y c z => dist a (le x) b (le y) c (le z))
    (forall_mem_image.2 fun b _ => forall_mem_image.2 fun c _ => mem_image.2 ⟨_, mem_univ _, add b c⟩)
    (fun a m => ⟨(X.of_lattice m).1.trans lE, (far · (X.of_lattice m).2)⟩) i (by positivity) base (forall_mem_image.2 fun b _ => ?_) a
    (latticeClosure_mono (by rintro _ (rfl | ⟨e, rfl⟩); exacts [mem_image.2 ⟨∅, by simp [σ]⟩, mem_image.2 ⟨{e}, by simp [σ]⟩]) z) p q).trans ?_
  · simp only [C, key (mem b)]
    exact h x X (v <| m ·) E card (hv <| m ·) (off · |>.mono_left Set.subset_union_left) lE (fun j => On.mono oE (Set.sdiff_subset_sdiff_right (A.frame_subset _))) b
  have c : #(univ.image σ) ≤ 2 ^ n := card_image_le.trans (by simpa using Nat.pow_le_pow_right two_pos ((Fintype.card_le_of_injective _ X.W.injective).trans card))
  have r := X.rk_le card
  rw [← eE, (On.indep (On.mono A.tuple.on_space (Set.iUnion_mono A.subset)) oE Set.disjoint_sdiff_right).rk_inf, ← le_div_iff₀' r0] at r
  grw [c, r, ← small]; exacts [le_of_eq (by ring), by norm_cast; omega]

namespace Family
variable (A : Star J k) {α : Cell G}

abbrev leaves : Family J k := A.comap some (Option.some_injective _)
abbrev root : Family Unit k := A.comap (fun _ => none) fun _ _ _ => rfl
theorem root_sites : A.root.sites = A.zone none := Set.iUnion_const _

theorem attachedRelations_eq_rel (α s) : leafRelations A.root A.leaves (fun _ => ()) α s = A.rel α s := eq_of_forall_ge_iff fun X => by
  simp only [leafRelations, rel, starRelation, _root_.sup_le_iff, Finset.sup_le_iff, forall_mem_insertNone]; simp; tauto

@[simps] def cube (x : Sections A.leaves (fun _ => A.frame none) α u δ) (off : ∀ j, Disjoint (A.zone none) (x.spare j)) (p : 0 < u * α.area) : Cube Ω J :=
  ⟨⊤, A.rel α, x.sub, u * α.area, _, p, A.rel_mono α, x.apart, x.on_sub, x.rk_sub, fun _ => Class.top _, fun {j _} n =>
    A.on_rel α ((A.disjoint (Option.some_ne_none j).symm).union_right (off j)).subset_compl_right fun _ h =>
      ((x.apart (ne_of_mem_of_not_mem h n)).mono_left Set.subset_union_left).subset_compl_right, fun _ => .of_le le_top⟩

theorem tendsto_corank (s : Finset J) : Tendsto (fun α => exc ⊤ (A.rel α s) / A.unit α s) G.thin (𝓝 (G.vol (A.width s))) := Metric.tendsto_nhds.2 fun ε e => by
  obtain ⟨U, m, w⟩ := k.exists_frame (A.width_pos s)
  refine (A.merge s (E := Empty) (v := nofun) (Z := nofun) (ψ := nofun) nofun (half_pos e)).mono fun α h => lt_of_le_of_lt ?_ (half_lt_self e)
  simpa [U.rk_space, w, U.unit_pos.ne', Real.dist_eq] using h U (k.subset m) w nofun ⊤ ⊥ ⊥ (Class.top _) (Class.bot _) (Class.bot _) le_rfl

theorem thin_star (w : ∀ a, 2 ≤ (A.frame none).width a) (unit : ∀ j : J, (A.frame j).unit = u) (u0 : 0 < u) {N} (big : Fintype.card J < N) (e0 : 0 < ε) :
    ∀ᶠ α in G.thin, ∀ x : Sections A.leaves (fun _ => A.frame none) α u (α.area ^ N), (∀ j, Disjoint (A.zone none) (x.spare j)) →
      letI g (s) (c : Finset J) := exc ⊤ (A.rel α s ⊔ c.sup x.sub) / (u * α.area) ^ #s
      Kernels g ε ∧ (∀ ⦃s c : Finset J⦄, c ⊆ s → 2 * G.m < #c → g s c ≤ ε) ∧ ∀ s, g s ∅ ≤ 2 * ((A.frame none).unit * G.vol (A.width s)) := by
  have lim (s) : Tendsto (fun α => exc ⊤ (A.rel α s) / (u * α.area) ^ #s) G.thin (𝓝 ((A.frame none).unit * G.vol (A.width s))) :=
    ((A.tendsto_corank s).const_mul _).congr fun α => by
      simp only [Family.unit, jets, unit, prod_const]; rw [← mul_div_assoc, mul_div_mul_left _ _ (Frame.unit_pos _).ne']
  have zero (p : {p : Finset J × Finset J // p.2 ⊆ p.1 ∧ 2 * G.m < #p.2}) :=
    (tendsto_finsetSum p.1.2.powerset fun r _ => (lim (p.1.1 \ r)).const_mul ((-1) ^ #r)).eventually_le_const (lt_of_eq_of_lt (by
      simpa [SteinbergForms.Cycle.Flat.delta, DimGroup.vol, width, Fintype.prod_prod_type] using SteinbergForms.Cycle.Flat.delta_prod (univ : Finset (Fin 2 × Fin G.m)) (A.frame none).unit
        (fun x => (A.frame none).width x.1) (fun x (j : J) => (A.frame j).width x.1) p.2.1 (by simpa using p.2.2)) (half_pos e0))
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos e0) (2 ^ Fintype.card J * A.root.tuple.unit)
  obtain ⟨X, has, -⟩ := Tree.exists_single (S := S) (t := ‖(A.frame none).width‖) A.root.tuple fun _ =>
    ⟨k.subset (A.mem _), fun a => ⟨one_le_two.trans (w a), Width.le_norm _ a⟩⟩
  filter_upwards [thin_kernels A.root A.leaves (fun _ => ()) (fun _ => w) unit u0 1 ‖(A.frame none).width‖ big δ0, eventually_all.2 zero, Cell.thin_ne_zero,
    eventually_all.2 fun s => (lim s).eventually_le_const (lt_two_mul_self (mul_pos (Frame.unit_pos _) (G.vol_pos (A.width_pos s))))] with α h zero ne bound x off
  have far (j) : Disjoint (A.zone none) (A.zone (some j) ∪ x.spare j) := (A.disjoint (Option.some_ne_none j).symm).union_right (off j)
  replace h := (h x X ⊤ has.card.le (Set.range_subset_iff.2 fun _ => has.marks rfl) (fun j => (far j).mono_left (Set.union_subset
    (has.sites.trans_le (Set.iUnion_subset fun _ => A.subset _)) A.root_sites.le)) (Class.top _) (by rw [inf_top_eq, has.space]) ⊥ (subset_latticeClosure (.inl rfl))).1
  simp only [attachedRelations_eq_rel, sup_bot_eq, has.unit] at h
  have p := (mul_pos δ0 A.root.tuple.unit_pos).le
  refine ⟨fun s c j a b => (h a b).trans (by linarith [le_mul_of_one_le_left p (one_le_pow₀ (n := Fintype.card J) one_le_two)]), fun s c a b => ?_, by simpa using bound⟩
  have := h.deltas p (A.cube x off (mul_pos u0 (Cell.area_pos.2 ne))).kernel_nonneg a
  simp only [sup_empty, sup_bot_eq, delta] at this; linarith [zero ⟨(s, c), a, b⟩]

end Family
end SteinbergForms.ModuleWords
