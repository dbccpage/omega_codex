import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.GeneralSectionTransfer
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.CubeCohomology

noncomputable section

namespace SteinbergForms.Twigs

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function SteinbergForms.Cube SteinbergForms.Frame Scalar

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G H : DimGroup} {P P' V E I : Type} [MulAction G P] [MulAction G P'] (F : Twigs G V E I)
  (T : V → Frame Ω G P) {ρ : I → ℕ}

@[simps] abbrev withCells (c : E → Cell H) : Twigs H V E I := ⟨⟨F.src, F.tip, c, F.injective, F.depth⟩, F.thin, F.edges, F.subset, F.disjoint, F.leaf⟩

theorem src_ne (e) : F.src e ≠ F.tip e := let ⟨d, h⟩ := F.depth; ne_of_apply_ne d (h e).ne

open Classical in
def colour (v : V) : Option I := if h : ∃ i, ∃ e ∈ F.edges i, F.tip e = v then some h.choose else none

theorem colour_eq {v i} : F.colour v = some i ↔ ∃ e ∈ F.edges i, F.tip e = v := by
  unfold colour; split <;> rename_i h
  · obtain ⟨a, m, e⟩ := h.choose_spec
    refine Option.some_inj.trans ⟨(· ▸ h.choose_spec), fun ⟨b, n, k⟩ => F.disjoint.eq (not_disjoint_iff.2 ⟨a, m, ?_⟩)⟩
    rwa [F.injective (e.trans k.symm)]
  · exact iff_of_false nofun fun k => h ⟨i, k⟩

theorem mem_sites {s i} : s ∈ F.sites T i ↔ ∃ e ∈ F.edges i, s ∈ (T (F.tip e)).sites := by simp [sites]

@[simp] theorem sitesOf_some (i) : sitesOf F.colour T (some i) = F.sites T i := by ext; simp [mem_sitesOf, colour_eq, mem_sites]

theorem jets_nonneg (i) : 0 ≤ F.jets T i := prod_nonneg fun _ _ => mul_nonneg (unit_pos _).le (Cell.area_nonneg _)

def ratio (ρ : I → ℕ) (i : I) : ℝ := ρ i * ∏ e ∈ F.edges i, (F.cell e).area / G.vol (T (F.tip e)).width

variable {T} (d : Pairwise fun u v => Disjoint (T u).sites (T v).sites)

include d in
theorem rk_space (i) : rk (F.space T i) = ∏ e ∈ F.edges i, rk (T (F.tip e)).space := ((room d).comp F.injective).rk_inf _

include d in
theorem ratio_mul (ρ i) : F.ratio T ρ i * rk (F.space T i) = ρ i * F.jets T i := by
  rw [F.rk_space d, ratio, mul_assoc, ← prod_mul_distrib]
  exact congrArg _ (prod_congr rfl fun e _ => by have := G.vol_pos (T (F.tip e)).width_pos; rw [Frame.rk_space]; field_simp)

theorem ratio_nonneg (ρ) : 0 ≤ F.ratio T ρ := fun _ =>
  mul_nonneg (by simp) (prod_nonneg fun _ _ => div_nonneg (Cell.area_nonneg _) (G.vol_pos (width_pos _)).le)

variable [Fintype V] (T)

open Classical in
def block (i : Option I) : Ω.Sub Unit := ({v | F.colour v = i} : Finset V).inf fun v => (T v).space

@[simp] theorem block_some (i) : F.block T (some i) = F.space T i := by ext; simp [block, space, colour_eq]

def blockExpr (b w i) : Scalar.Expr G Unit b w {v | F.colour v = i} := ⟨fun T _ => F.block T i, fun M _ _ _ _ => M.finsetInf fun _ _ => M.space _, fun t g e => by
  rw [block, apply_inf_eq_inf_comp (perm g ·) (by simp) (by simp)]; exact inf_congr rfl fun v m => congrArg Frame.space (e v (by simpa using m))⟩

theorem joint_le_space (i) : joint T ≤ F.space T i := Finset.le_inf fun _ _ => inf_le (mem_univ _)

variable {T}

include d in
theorem room_block : Room (sitesOf F.colour T) (F.block T) where
  countable _ := (Set.to_countable _).biUnion fun _ _ => Frame.countable _
  disjoint _ _ _ := Set.disjoint_iUnion₂_left.2 fun _ _ => Set.disjoint_iUnion₂_right.2 fun _ _ => d (by grind)
  on_space _ := Class.finsetInf _ fun v m => On.mono (T v).on_space fun _ h => mem_sitesOf.2 ⟨v, by simpa using m, h⟩

include d in
protected theorem room : Room (F.sites T) (F.space T) := by simpa using (F.room_block d).comp (Option.some_injective I)

variable [Fintype I]

theorem inf_block : univ.inf (F.block T) = joint T := by
  ext; simpa [block, joint] using ⟨fun h _ => h _ _ rfl, fun h _ _ _ => h _⟩

variable [Complete Ω] [Complete Ω'] [Fintype E] (T)

open Classical in
def present (s : Finset I) : Finset E := {e | ∀ i, e ∈ F.edges i → i ∈ s}

omit [Fintype V] in
theorem rel_mono : Monotone (F.rel T) := fun _ _ l => sup_mono (by intro; simp only [Finset.mem_filter]; grind)

omit [Fintype V] in
theorem rel_mem (C : Class Ω) {s} (h : ∀ e, (∀ i, e ∈ F.edges i → i ∈ s) → C (F.diag T e (F.cell e))) : C (F.rel T s) :=
  C.finsetSup fun e m => h e (by simpa using m)

variable [LinearOrder I]

def test (p : Finset ℕ) : Ω.Sub ((p × Fin 2) × Finset I) := .pi fun k => cycles (fun _ => joint T) (F.rel T) k.2 k.1

def offset (κ : I → ℝ) (p : Finset ℕ) (b : Finset I → ℝ) : ℝ :=
  ∑ k ∈ p, ∑ s, ((if #s = k then 1 else 0) * b s + if #s + 1 = k then 1 else 0) * ∏ i ∈ sᶜ, κ i

theorem test_le (p) : F.test T p ≤ (joint T).pow _ := fun _ m => Lin.Sub.mem_pow.2 fun a => mem_sum.1 (mem_pick.1 (Lin.Sub.mem_pi.1 m a.1).1).1 a.2

theorem test_mem (C : Class Ω) (a : ∀ v, C (T v).space) (b : ∀ e, C (F.diag T e (F.cell e))) (p) : C (F.test T p) :=
  C.pi fun _ => C.inf (Cube.sum_mem C fun _ => by split; exacts [C.finsetInf fun _ _ => a _, C.bot])
    (C.comap (Cube.sum_mem C fun _ => F.rel_mem T C fun _ _ => b _))

variable {T}

omit [Fintype E] in
include d in
theorem rk_inf_sub {r} (x : Choice (F.sites T) (F.space T) r) {κ : I → ℝ} (e : ∀ i, κ i * rk (F.space T i) = r i) (f : ∀ v i, Disjoint (T v).sites (x.spare i))
    (s : Finset I) {X} (o : ∀ i ∈ s, On (F.sites T i ∪ x.spare i)ᶜ X) : rk (joint T ⊓ s.inf x.sub ⊓ X) = rk (X ⊓ joint T) * ∏ i ∈ s, κ i := by
  have r := F.room_block d
  have f' (z i) : Disjoint (sitesOf F.colour T z) (x.spare i) := Set.disjoint_iUnion₂_left.2 fun _ _ => f _ _
  replace r : Room (fun z => sitesOf F.colour T z ∪ z.elim ∅ x.spare) (F.block T) := ⟨fun z => (r.countable z).union (by cases z <;> simp [x.countable]),
    fun y z n => by have := r.disjoint n; cases y <;> cases z <;> simp_all [-sitesOf_some, (f' _ _).symm, @x.disjoint _ _], fun z => On.inl (r.on_space z)⟩
  induction s using Finset.cons_induction with
  | empty => simp [inf_comm]
  | cons i s n ih =>
    rw [forall_mem_cons] at o
    have := r.rk_section (z := some i) (G := x.sub i) (X := s.inf x.sub ⊓ X) (κ := κ i) (by simpa using x.le i) (by simpa using x.on_sub i)
      (by simp [e, x.rk_sub]) (by simpa using Class.inf _ (Class.finsetInf _ fun j m => x.off (F.room d) (ne_of_mem_of_not_mem m n)) o.1)
    simp only [Lin.Sub.pow_unit, inf_block] at this
    rw [prod_cons, mul_left_comm, ← ih o.2, inf_cons]; convert this using 2 <;> ac_rfl

include d in
theorem rel_off {Q : I → Set Site} (f : ∀ v i, Disjoint (T v).sites (Q i)) (s) : ∀ i ∈ sᶜ, On (F.sites T i ∪ Q i)ᶜ (F.rel T s) :=
  fun i m => F.rel_mem T _ fun a h => On.compl (on_D ..) <|
    (Set.disjoint_iUnion₂_left.2 fun b n => (d (F.leaf (F.subset i n) a).symm).union_right (d (F.injective.ne (by grind [mem_compl])))).union_left
      ((f _ i).union_left (f _ i)).symm

include d in
theorem sum_coh_eq {r} (x : Choice (F.sites T) (F.space T) r) {κ : I → ℝ} (e : ∀ i, κ i * rk (F.space T i) = r i)
    (f : ∀ v i, Disjoint (T v).sites (x.spare i)) (p) :
    ∑ k ∈ p, F.coh T x.sub k = x.meet (F.test T p) (·.2ᶜ) - offset κ p (fun s => share (fun v => (T v).space) (F.rel T s)) * rk (joint T) := by
  have key := F.rk_inf_sub d x e f; have off := F.rel_off d f
  have m : F.test T p ⊓ cond x.sub (·.2ᶜ) = .pi fun k : p × Fin 2 => cycles (fun s => joint T ⊓ sᶜ.inf x.sub) (F.rel T) k.2 k.1 := by
    simp only [test, cycles, ← pick_inf]; ext; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_pi, Cube.cond, mem_sum, Prod.forall]; grind
  change _ = rk (_ ⊓ cond x.sub _) - _
  rw [m, rk_pi, Fintype.sum_prod_type, offset, sum_mul, ← sum_coe_sort p, ← sum_coe_sort p, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [coh, coh_eq (fun _ _ l => inf_le_inf_left _ (inf_mono (compl_subset_compl.2 l))) (F.rel_mono T), Fin.sum_univ_two, sub_sub, pick_inf]
  congr 1
  simp only [pick, rk_sum, ← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  have t := key sᶜ (X := ⊤) (by simp); have := rk_joint_pos d
  rw [inf_top_eq, top_inf_eq] at t
  simp only [apply_ite rk, key _ (off s), t, share, rk_bot, add_zero, Lin.Sub.pow_unit, ← joint.eq_1]
  split_ifs <;> field_simp <;> ring

variable {F} {p : Finset ℕ} {c c' ε : ℝ}

theorem CohLe.mono (h : F.CohLe T ρ p c) (l : c ≤ c') : F.CohLe T ρ p c' := fun ε e => (h ε e).imp fun _ => .imp_right (by grw [l]; exact id)

theorem CohLe.of_forall (h : ∀ ε > 0, F.CohLe T ρ p (c + ε)) : F.CohLe T ρ p c := fun ε e => by simpa [add_assoc] using h _ (half_pos e) _ (half_pos e)

theorem CohLe.le_rk (h : F.CohLe T ρ p c) (i) : ρ i * F.jets T i ≤ rk (F.space T i) := let ⟨x, _⟩ := h 1 one_pos; (x.rk_sub i).ge.trans (rk_mono (x.le i))

include d

omit [Fintype E] [LinearOrder I] in
theorem general_neBot {k : SubField Ω} (rich : k.Rich) (a : ∀ v, k (T v).space) (l : ∀ i, ρ i * F.jets T i ≤ rk (F.space T i)) :
    (Choice.general k : Filter (F.Sections T ρ)).NeBot :=
  Choice.general_neBot (F.room d) rich (fun _ => k.finsetInf fun _ _ => a _) (fun i => mul_nonneg (by simp) (F.jets_nonneg T i)) l

theorem CohLe.eventually (h : F.CohLe T ρ p c) {k : SubField Ω} (a : ∀ v, k (T v).space) (b : ∀ e, k (F.diag T e (F.cell e))) (e : 0 < ε) :
    ∀ᶠ x : F.Sections T ρ in Choice.general k, ∑ k ∈ p, F.coh T x.sub k ≤ c + ε := by
  obtain ⟨y, f, l⟩ := h _ (half_pos e)
  filter_upwards [Choice.eventually_meet_le (F.room d) (F.test_mem T k.toClass a b p)
    (fun i => (F.test_le T p).trans (by gcongr; exact F.joint_le_space T i)) y
    (fun i => F.test_mem T _ (fun v => On.compl (T v).on_space (f v i).symm) (fun _ => On.compl (on_D ..) ((f _ i).union_left (f _ i)).symm) p)
    (·.2ᶜ) (half_pos e), Choice.eventually_fresh (Set.countable_iUnion fun v => (T v).countable)] with x m g
  rw [F.sum_coh_eq d y (F.ratio_mul d ρ) f] at l
  rw [F.sum_coh_eq d x (F.ratio_mul d ρ) fun v i => Set.disjoint_iUnion_left.1 (g i) v]; linarith

omit d

theorem CohLe.of_like [IsRich Ω] [IsRich Ω'] [IsAddTorsionFree Ω.M] {S : Variety Ω G P} {S' : Variety Ω' G P'} (like : S'.Like S) {T'}
    (fam : S'.IsFamily T') (wide : ∀ e, S'.bound • (F.cell e).peak ≤ (T' (F.src e)).width ∧ S'.bound • (F.cell e).peak ≤ (T' (F.tip e)).width)
    (h : ∀ (t : Width) T, t.Pos → S.IsFamily T → (∀ v, (T v).width = t * (T' v).width) → (F.withCells (t • F.cell ·)).CohLe T ρ p (c * rk (joint T))) :
    F.CohLe T' ρ p (c * rk (joint T')) := by
  intro ε pos
  have same {t : Width} {T : V → Frame Ω G P} (q : t.Pos) (w : ∀ v, (T v).width = t * (T' v).width) : (F.withCells (t • F.cell ·)).ratio T ρ = F.ratio T' ρ := by
    ext; simp only [ratio, w, Cell.area_scale q, G.vol_mul, mul_div_mul_left _ _ (G.vol_pos q).ne']
  have hi : F.ratio T' ρ ≤ 1 := fun i => by
    obtain ⟨J, M, -⟩ := like.exists_mirror fam
    obtain ⟨j⟩ := M.neBot.nonempty
    have := (h _ _ (M.pos j) (M.isFamily j) (M.width j)).le_rk i
    rwa [← ratio_mul _ (M.sites j), same (M.pos j) (M.width j), mul_le_iff_le_one_left (rk_space _ (M.sites j) i ▸ prod_pos fun _ _ => rk_pos _)] at this
  have j := rk_joint_pos fam.sites
  obtain ⟨δ, δ₀, small⟩ := exists_pos_mul_lt pos (4 * rk (joint T'))
  let b (s) := share (fun v => (T' v).space) (F.rel T' s)
  let X (s) : Expr G Unit S'.bound (fun v => (T' v).width) .univ := ⟨fun T t => (F.withCells (t • F.cell ·)).rel T s,
    fun M f e inj w => by
      simp only [Cell.one_scale]
      change M.Parallel (fun _ => (F.present s).sup _) ((F.present s).sup _)
      exact M.finsetSup fun a _ => M.D (inj.ne (F.src_ne a)) (e ▸ w _ ▸ (wide a).1) (e ▸ w _ ▸ (wide a).2),
    fun t g e => by simp [rel, Forest.diag, ← e _ trivial, D_move]⟩
  have one : F.withCells ((1 : Width) • F.cell ·) = F := by simp only [Cell.one_scale]
  have sh {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] (F : Twigs G V E I) (T : V → Frame Ω G P) (Y) :
      share (F.block T) (F.test T p ⊓ Y) = rk (F.test T p ⊓ Y) / rk (joint T) := by
    rw [share, inf_block, inf_of_le_left (inf_le_of_left_le (F.test_le T p))]
  have k := transfer like fam (col := F.colour) (F.blockExpr _ _)
    ⟨fun T t => (F.withCells (t • F.cell ·)).test T p, fun M f e inj w => M.pi fun _ => M.inf (M.inter fun _ => M.comap _ (by
      dsimp only; split; exacts [M.finsetInf fun _ _ => M.space _, M.bot])) (M.comap _ (M.inter fun s => M.comap _ ((X s).parallel M e inj w))), fun t g e => by
      have r (s) := (X s).map_perm t g e
      simp only [X] at r
      simp [test, cycles, pick, Cube.sum, r, apply_ite (perm g ·), joint, ← fun v => congrArg Frame.space (e v trivial)]⟩ X
    (fun T _ v => inf_le (by simp)) (fun i => j.trans_le (rk_mono (F.inf_block.ge.trans (inf_le (mem_univ i))))) (F.ratio_nonneg ρ) hi
    (O := {a | offset (F.ratio T' ρ) p a < offset (F.ratio T' ρ) p b + δ})
    ((isOpen_lt (by unfold offset; fun_prop) continuous_const).mem_nhds (by simpa [X, one, b])) (·.2ᶜ)
    (lt_add_of_pos_right (c + offset (F.ratio T' ρ) p b + 2 * δ) δ₀) fun t T q f w o => by
      have j := rk_joint_pos f.sites
      refine eventually_comp (f := id) (U' := F.sites T) (N' := F.space T) (r' := fun i => ρ i * (F.withCells (t • F.cell ·)).jets T i) injective_id
        (q := fun x => share ((F.withCells (t • F.cell ·)).block T) ((F.withCells (t • F.cell ·)).test T p ⊓ cond x _) ≤ _) ?_
        fun i => by simpa [blockExpr, ← same q w] using! (F.withCells (t • F.cell ·)).ratio_mul f.sites ρ i
      filter_upwards [(h t T q f w).eventually f.sites (k := ⊤) (fun _ => trivial) (fun _ => trivial) (mul_pos δ₀ j),
        Choice.eventually_fresh (Set.countable_iUnion fun v => (T v).countable)] with x l g
      replace l := (sum_coh_eq (F.withCells (t • F.cell ·)) f.sites x (ratio_mul _ f.sites ρ) (fun v i => Set.disjoint_iUnion_left.1 (g i) v) p).ge.trans l
      rw [same q w, sub_le_iff_le_add] at l
      rw [sh, div_le_iff₀ j]
      exact l.trans (by linarith [mul_lt_mul_of_pos_right o.out j])
  have := F.general_neBot fam.sites (ρ := ρ) rich_top (fun _ => trivial) fun i => F.ratio_mul fam.sites ρ i ▸ mul_le_of_le_one_left (rk_nonneg _) (hi i)
  replace k : ∀ᶠ x : F.Sections T' ρ in Choice.general ⊤, _ := eventually_comp (q := fun x => share (F.block T') (_ ⊓ cond x _) ≤ _) injective_id k
    (by simp [blockExpr, F.ratio_mul fam.sites])
  obtain ⟨x, l, g⟩ := (k.and (Choice.eventually_fresh (Set.countable_iUnion fun v => (T' v).countable))).exists
  replace g (v i) := Set.disjoint_iUnion_left.1 (g i) v
  simp only [one] at l
  rw [sh, div_le_iff₀ j] at l
  exact ⟨x, g, by rw [F.sum_coh_eq fam.sites x (F.ratio_mul fam.sites ρ) g, sub_le_iff_le_add]; exact l.trans (by linarith [mul_pos δ₀ j])⟩

end SteinbergForms.Twigs
