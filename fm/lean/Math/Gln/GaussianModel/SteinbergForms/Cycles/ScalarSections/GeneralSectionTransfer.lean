import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.MirrorTransferByCodes

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function SteinbergForms.Cube SteinbergForms.Frame

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : DimGroup} {P P' V I Z K ι : Type} [MulAction G P] [MulAction G P'] [Finite ι]

theorem exists_swap {A : Set Site} {h : Equiv.Perm Site} (d : Disjoint A (h '' A)) :
    ∃ g : Equiv.Perm Site, (∀ s ∈ A, g s = h s ∧ g (h s) = s) ∧ ∀ s ∉ A, s ∉ h '' A → g s = s := by
  classical
  have k (s) (m : s ∈ A) : h s ∉ A := Set.disjoint_right.1 d ⟨s, m, rfl⟩
  refine ⟨Involutive.toPerm (fun s => if s ∈ A then h s else if h.symm s ∈ A then h.symm s else s) fun s => ?_, ?_, ?_⟩
  · by_cases a : s ∈ A <;> by_cases b : h.symm s ∈ A <;> simp [*]
  · simp +contextual [Involutive.toPerm, k]
  · simp +contextual [Involutive.toPerm, -Set.mem_image, Set.mem_image_equiv]

theorem room {T : V → Frame Ω G P} (d : Pairwise fun u v => Disjoint (T u).sites (T v).sites) : Room (fun v => (T v).sites) fun v => (T v).space :=
  ⟨fun v => (T v).countable, d, fun v => (T v).on_space⟩

theorem rk_joint [Fintype V] {T : V → Frame Ω G P} (d : Pairwise fun u v => Disjoint (T u).sites (T v).sites) :
    rk (joint T) = ∏ v, rk (T v).space := (room d).rk_inf univ

theorem rk_joint_pos [Fintype V] {T : V → Frame Ω G P} (d : Pairwise fun u v => Disjoint (T u).sites (T v).sites) : 0 < rk (joint T) :=
  rk_joint d ▸ prod_pos fun v _ => (T v).rk_pos

theorem eventually_comp {U : Z → Set Site} {N : Z → Ω.Sub Unit} {r U' N' r' k} {f : I → Z} (inj : Injective f) {q : (I → Ω.Sub Unit) → Prop}
    (h : ∀ᶠ x : Choice U' N' r' in Choice.general k, q x.sub) (e : ∀ i, U (f i) = U' i ∧ N (f i) = N' i ∧ r (f i) = r' i) :
    ∀ᶠ x : Choice U N r in Choice.general k, q fun i => x.sub (f i) := by
  simp only [forall_and, ← funext_iff] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  refine Tendsto.eventually (f := fun x : Choice U N r => ⟨fun i => x.sub (f i), fun i => x.spare (f i), fun _ => x.countable _, fun _ _ => x.fresh _ _,
    x.disjoint.comp_of_injective inj, fun _ => x.on_sub _, fun _ => x.le _, fun _ => x.rk_sub _⟩) ?_ h
  refine tendsto_inf.2 ?_
  simp only [tendsto_inf, tendsto_iInf, tendsto_principal]
  exact ⟨⟨Choice.eventually_const.mono fun _ h _ => h _, fun R => (Choice.eventually_fresh R.2).mono fun _ h _ => h _⟩,
    fun J ε => (Choice.eventually_hall J.const ε.2).mono fun _ h _ => h _⟩

def sitesOf (col : V → Z) (T : V → Frame Ω G P) (z : Z) : Set Site := ⋃ v ∈ {v | col v = z}, (T v).sites

theorem mem_sitesOf {col : V → Z} {T : V → Frame Ω G P} {z s} : s ∈ sitesOf col T z ↔ ∃ v, col v = z ∧ s ∈ (T v).sites := by simp [sitesOf]

variable [Complete Ω] [Complete Ω']

theorem tendsto_share [Fintype V] [Fintype Z] {J} {R : Frames Ω' G P'} {S : Variety Ω G P} {T : V → _} (M : R.Mirror (fun _ : J => S) T)
    {N' : J → Z → _} {N} (par : ∀ z, M.Parallel (N' · z) (N z)) (le : univ.inf N ≤ joint T) (le' : ∀ j, univ.inf (N' j) ≤ joint (M.frame j))
    (pos : 0 < rk (univ.inf N)) {X} {Y : Ω'.Sub ι} (h : M.Parallel X Y) : Tendsto (fun j => share (N' j) (X j)) M.filter (𝓝 (share N Y)) := by
  have b := M.finsetInf (s := univ) fun z _ => par z
  have u : ∏ v, (T v).unit ≠ 0 := (prod_pos fun v _ => (T v).unit_pos).ne'
  have k := (M.tendsto_rk_inf (M.inf h (M.pow b))).div (M.tendsto_rk_inf b)
  simp only [inf_assoc, ← pow_inf, Lin.Sub.pow_unit, inf_of_le_left le, inf_of_le_left (le' _), Pi.div_def, div_div_div_cancel_right₀ u,
    div_div_div_cancel_right₀ (M.units_pos _).ne'] at k
  exact k (div_ne_zero pos.ne' u)

variable (G ι) in
structure Expr (b : ℝ) (w : V → Width) (D : Set V) where
  val {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] : (V → Frame Ω G P) → Width → Ω.Sub ι
  parallel {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {P P' W J : Type} [MulAction G P] [MulAction G P'] [Fintype W]
    {R : Frames Ω' G P'} {S : Variety Ω G P} {U : W → _} (M : R.Mirror (fun _ : J => S) U) {f : V → W} : R.bound = b → Injective f →
      (∀ v, (U (f v)).width = w v) → M.Parallel (fun j => val (fun v => M.frame j (f v)) (M.scale j)) (val (fun v => U (f v)) 1)
  map_perm {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {T T' : V → Frame Ω G P} (t g) :
    (∀ v ∈ D, (T v).move g = T' v) → perm g (val T t) = val T' t

theorem Expr.on_val [Finite V] {b w} {D : Set V} (X : Expr G ι b w D) (T : V → Frame Ω G P) (t) : On (⋃ v ∈ D, (T v).sites) (X.val T t) :=
  (on_iff (D.to_countable.biUnion fun v _ => (T v).countable)).2 fun g h =>
    X.map_perm t g fun v m => (T v).move_eq_self fun s k => h s (Set.mem_biUnion m k)

variable [IsRich Ω] [IsAddTorsionFree Ω.M] [Fintype V] [Fintype I] {S : Variety Ω G P} {S' : Variety Ω' G P'} {T' : V → Frame Ω' G P'}

theorem transfer (like : S'.Like S) (fam : S'.IsFamily T') {col : V → Option I}
    (N : ∀ i, Expr G Unit S'.bound (fun v => (T' v).width) {v | col v = i}) (J : Expr G ι S'.bound (fun v => (T' v).width) .univ)
    (X : K → Expr G Unit S'.bound (fun v => (T' v).width) .univ)
    (inside : ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] (T : V → Frame Ω G P) t v, (N (col v)).val T t ≤ (T v).space)
    (pos : ∀ i, 0 < rk ((N i).val T' 1)) {κ : I → ℝ} (lo : 0 ≤ κ) (hi : κ ≤ 1) {O} (near : O ∈ 𝓝 fun k => share (fun v => (T' v).space) ((X k).val T' 1))
    (p : ι → Finset I) {c c' : ℝ} (lt : c < c') (h : ∀ (t : Width) T, t.Pos → S.IsFamily T → (∀ v, (T v).width = t * (T' v).width) →
      (fun k => share (fun v => (T v).space) ((X k).val T t)) ∈ O →
        ∀ᶠ x : Choice (fun i => sitesOf col T (some i)) (fun i => (N (some i)).val T t) (fun i => κ i * rk ((N (some i)).val T t)) in Choice.general ⊤,
          share (fun i => (N i).val T t) (J.val T t ⊓ cond x.sub p) ≤ c) :
    ∀ᶠ x : Choice (fun i => sitesOf col T' (some i)) (fun i => (N (some i)).val T' 1) (fun i => κ i * rk ((N (some i)).val T' 1)) in Choice.general ⊤,
      share (fun i => (N i).val T' 1) (J.val T' 1 ⊓ cond x.sub p) ≤ c' := by
  classical
  obtain ⟨δ, δ₀, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (#(univ : Finset I) * Nat.card ι)
  obtain ⟨n, big⟩ : ∃ n : ℕ, 1 + n ≤ (δ * n) ^ 2 := by
    obtain ⟨n, l⟩ := exists_nat_ge (2 / δ ^ 2 ⊔ 1)
    rw [sup_le_iff, div_le_iff₀ (by positivity)] at l
    exact ⟨n, by nlinarith⟩
  have cA := Set.countable_iUnion fun v => (T' v).countable
  obtain ⟨m, one, apart⟩ : ∃ m : Option (Fin n) → Equiv.Perm Site, m none = 1 ∧
      Pairwise fun a b => Disjoint (m a '' ⋃ v, (T' v).sites) (m b '' ⋃ v, (T' v).sites) := by
    obtain ⟨g, k, d⟩ := exists_copies (Fin n) Set.countable_empty cA cA (by simp)
    refine ⟨(·.elim 1 g), rfl, ?_⟩
    rintro (_ | a) (_ | b) ne
    exacts [by simp at ne, by simpa using d b, by simpa using (d a).symm, k.pairwise (by simpa using ne)]
  let U (w : V × Option (Fin n)) := (T' w.1).move (m w.2)
  have fU : S'.IsFamily U := ⟨fun _ => S'.move_mem (fam.mem _) _, fun ⟨u, a⟩ ⟨v, b⟩ ne => by
    obtain rfl | e := eq_or_ne a b
    exacts [(Set.disjoint_image_iff (m a).injective).2 (fam.sites (by simpa using ne)),
      (apart e).mono (Set.image_mono (Set.subset_iUnion_of_subset u le_rfl)) (Set.image_mono (Set.subset_iUnion_of_subset v le_rfl))]⟩
  obtain ⟨Λ, M, -⟩ := like.exists_mirror fU
  let f (a : I → Option (Fin n)) (v) := (v, (col v).bind a)
  let φ (a : I → Option (Fin n)) (i : Option I) := (i, i.bind a)
  have fi (a) : Injective (f a) := fun _ _ => congrArg Prod.fst
  let N₁ {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] (U : V × Option (Fin n) → Frame Ω G P) t (z : Option I × Option (Fin n)) :=
    (N z.1).val (fun v => U (v, z.2)) t
  let U₁ {Ω : Lin} [Tensor Ω] {P : Type} [MulAction G P] (U : V × Option (Fin n) → Frame Ω G P) (z : Option I × Option (Fin n)) :=
    sitesOf col (fun v => U (v, z.2)) z.1
  have facts {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {U : V × Option (Fin n) → Frame Ω G P}
      (d : Pairwise fun u v => Disjoint (U u).sites (U v).sites) (t) : Room (U₁ U) (N₁ U t) ∧ univ.inf (N₁ U t) ≤ joint U ∧ ∀ a,
        (∀ i, U₁ U (φ a i) = sitesOf col (fun v => U (f a v)) i ∧ N₁ U t (φ a i) = (N i).val (fun v => U (f a v)) t) ∧
          ∀ z ∉ Set.range (φ a), On (U₁ U z)ᶜ (J.val (fun v => U (f a v)) t) := by
    refine ⟨⟨fun _ => (Set.to_countable _).biUnion fun _ _ => Frame.countable _, fun y z ne => ?_, fun _ => Expr.on_val ..⟩,
      Finset.le_inf fun w _ => inf_le_of_le (mem_univ (col w.1, w.2)) (inside _ t w.1), fun a => ⟨fun i => ⟨?_, ?_⟩, fun z o => On.compl (J.on_val ..) ?_⟩⟩
    · exact Set.disjoint_iUnion₂_left.2 fun u a => Set.disjoint_iUnion₂_right.2 fun v b => d (by grind)
    · exact Set.iUnion₂_congr (by rintro v rfl; rfl)
    · exact (perm_one _).symm.trans ((N i).map_perm t 1 (by rintro v rfl; exact move_one _))
    · exact Set.disjoint_iUnion₂_left.2 fun u e => Set.disjoint_iUnion₂_right.2 fun v _ => d fun k => o ⟨z.1, by simp only [f, φ] at k ⊢; grind⟩
  have shares {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {U : V × Option (Fin n) → Frame Ω G P}
      (d : Pairwise fun u v => Disjoint (U u).sites (U v).sites) {t} (pos : 0 < rk (univ.inf (N₁ U t))) (a) {x : I → _}
      (o : ∀ i, ∀ z ≠ (some i, a i), On (U₁ U z)ᶜ (x i)) : share (N₁ U t) (J.val (fun v => U (f a v)) t ⊓ cond x p) =
        share (fun i => (N i).val (fun v => U (f a v)) t) (J.val (fun v => U (f a v)) t ⊓ cond x p) := by
    obtain ⟨r, -, k⟩ := facts d t
    rw [r.share_comp (f := φ a) (fun z => pos.trans_le (rk_mono (inf_le (mem_univ z)))) (fun _ _ => congrArg Prod.fst)
      fun z n => Class.inf _ ((k a).2 z n) (cond_mem _ fun _ i _ => o i z fun e => n ⟨some i, e.symm⟩)]
    simp only [(k a).1]
  obtain ⟨r, le, k⟩ := facts fU.sites 1
  have fj (j) := facts (M.sites j) (M.scale j)
  have moved (z) : N₁ U 1 z = perm (m z.2) ((N z.1).val T' 1) := ((N z.1).map_perm (T := T') 1 (m z.2) fun _ _ => rfl).symm
  have pos : 0 < rk (univ.inf (N₁ U 1)) := r.rk_inf _ ▸ prod_pos fun z _ => by simpa [moved] using pos z.1
  have lim {ι} [Finite ι] {X Y} := tendsto_share (ι := ι) (X := X) (Y := Y) M (N' := fun j => N₁ (M.frame j) (M.scale j))
    (fun z => (N z.1).parallel M (f := (·, z.2)) rfl (fun _ _ => congrArg Prod.fst) fun _ => rfl) le (fun j => (fj j).2.1) pos
  have ex (j) : ∃ x : Choice (U₁ (M.frame j)) (N₁ (M.frame j) (M.scale j)) (fun z => z.1.elim 0 κ * rk (N₁ (M.frame j) (M.scale j) z)), ∀ a,
      letI T v := M.frame j (f a v); (fun k => share (fun v => (T v).space) ((X k).val T (M.scale j))) ∈ O →
        share (fun i => (N i).val T (M.scale j)) (J.val T (M.scale j) ⊓ cond (fun i => x.sub (some i, a i)) p) ≤ c := by
    refine @Eventually.exists _ _ _ (Choice.general_neBot (fj j).1 rich_top (fun _ => trivial)
      (fun z => mul_nonneg (by cases z.1; exacts [le_rfl, lo _]) (rk_nonneg _))
      fun z => mul_le_of_le_one_left (rk_nonneg _) (by cases z.1; exacts [zero_le_one, hi _])) <|
      eventually_all.2 fun a => eventually_imp_distrib_left.2 fun o => ?_
    refine eventually_comp (f := fun i => φ a (some i)) (q := fun x => share _ (_ ⊓ cond x p) ≤ c) (by intro; simp +contextual [φ])
      (h _ _ (M.pos j) ⟨fun _ => M.mem .., (M.sites j).comp_of_injective (fi a)⟩ (fun _ => M.width ..) o) fun i => ?_
    simp only [((fj j).2.2 a).1, true_and]; rfl
  choose x good using ex
  have ex (i : I) (b : Fin n) : ∃ g : Equiv.Perm Site, (∀ s, (∀ c, s ∉ U₁ U (some i, c)) → g s = s) ∧
      ∀ v c, (U (v, c)).move g = U (v, if col v = some i then Equiv.swap none (some b) c else c) := by
    have e (c) : U₁ U (some i, c) = m c '' sitesOf col T' (some i) := by simp only [U₁, sitesOf, Set.image_iUnion₂]; rfl
    obtain ⟨g, s, t⟩ := exists_swap (A := sitesOf col T' (some i)) (h := m (some b)) (by
      simpa [e, one] using @r.disjoint (some i, none) (some i, some b) (by simp))
    have fix (s) (o : ∀ c, s ∉ U₁ U (some i, c)) := t s (by simpa [e, one] using o none) (e _ ▸ o _)
    refine ⟨g, fix, fun v c => (move_move ..).trans (move_congr _ fun y l => ?_)⟩
    have out (d) (ne : (col v, c) ≠ (some i, d)) := e d ▸ Set.disjoint_left.1 (r.disjoint ne) (mem_sitesOf.2 ⟨v, rfl, y, l, rfl⟩)
    have t (u v) := t (m c y) (by simpa [one] using out none u) (out _ v)
    have s (e) := s y (mem_sitesOf.2 ⟨v, e, l⟩)
    have : m none y = y := by simp [one]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    simp only [ne_eq, Prod.mk.injEq] at t
    clear * - t s this; grind
  choose g fix swap using ex
  have base (z) : U₁ U (z, none) = sitesOf col T' z ∧ N₁ U 1 (z, none) = (N z).val T' 1 := by simp [U₁, N₁, U, one]
  have main := eventually_share_le M (U' := fun j z => U₁ (M.frame j) z ∪ (x j).spare z) (x' := fun j => (x j).sub) r
    (fun j => ⟨fun z => ((fj j).1.countable z).union ((x j).countable z), fun y z ne => by
      simp only [Set.disjoint_union_left, Set.disjoint_union_right]
      exact ⟨⟨(fj j).1.disjoint ne, ((x j).fresh ..).symm⟩, (x j).fresh .., (x j).disjoint ne⟩, fun z => On.inl ((fj j).1.on_space z)⟩)
    pos lim (z := fun i b => (some i, b)) (by intro; simp) (r := fun i => κ i * rk ((N (some i)).val T' 1)) (fun i => ⟨(base _).1, (base _).2, rfl⟩) lo hi
    (fun j _ _ => ⟨(x j).le _, (x j).on_sub _, (x j).rk_sub _⟩) (g := g) (fun i b => ⟨fix i b, eq_of_le_of_rk_le (Finset.le_inf fun z _ =>
      ((perm _).mono (inf_le (mem_univ (z.1, if z.1 = some i then Equiv.swap none (some b) z.2 else z.2)))).trans_eq <|
        (N z.1).map_perm _ _ fun v (e : _ = _) => by rw [swap, e]; split <;> simp) (by rw [Emb.rk_eq])⟩) δ₀ big univ
    (fun a => J.parallel M rfl (fi a) fun _ => rfl) (fun a i _ b ne => by
      have o : (some i, b) ∉ Set.range (φ a) := by simp [φ, ne.symm]
      refine ⟨(k a).2 _ o, fun j => Set.compl_union .. ▸ On.inter (((fj j).2.2 a).2 _ o) (On.compl (J.on_val ..) ?_)⟩
      exact Set.disjoint_iUnion₂_right.2 fun v _ => ((x j).fresh (φ a (col v)) _).symm.mono_right fun s l => mem_sitesOf.2 ⟨v, rfl, l⟩)
    (fun a i _ b e => J.map_perm _ _ fun v _ => by
      simp only [f, swap]; congr 2
      obtain _ | l := col v
      · simp
      by_cases d : l = i <;> simp [d, e]) (p := p) (by simp) (c := c) (c' := c') (fun a => ?_) (by linarith)
  · filter_upwards [main, Choice.eventually_fresh (Set.countable_iUnion r.countable)] with y l d
    rw [shares fU.sites pos _ fun i z ne => On.compl (y.on_sub i) (((base _).1 ▸ r.disjoint ne : Disjoint _ (sitesOf col T' (some i))).union_right
      (Set.disjoint_iUnion_left.1 (d i) z))] at l
    simpa [f, U, one] using l
  have part {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {U : V × Option (Fin n) → Frame Ω G P}
      (d : Pairwise fun u v => Disjoint (U u).sites (U v).sites) (t k) := (room d).share_comp (fun _ => rk_pos _) (fi a) fun z o =>
    On.compl ((X k).on_val (fun v => U (f a v)) t) (Set.disjoint_iUnion₂_right.2 fun v _ => d fun e => o ⟨v, e.symm⟩)
  have t (k) : Tendsto (fun j => share (fun v => (M.frame j (f a v)).space) ((X k).val (fun v => M.frame j (f a v)) (M.scale j))) M.filter
      (𝓝 (share (fun v => (T' v).space) ((X k).val T' 1))) := by
    have t := tendsto_share M M.space le_rfl (fun _ => le_rfl) (rk_joint_pos fU.sites) ((X k).parallel M rfl (fi a) fun _ => rfl)
    simp only [part (M.sites _), part fU.sites] at t
    obtain ⟨g, e⟩ := Site.exists_glue (fun v => (T' v).countable) (fun v => m (f a v).2) fam.sites (fU.sites.comp_of_injective (fi a))
    have e (v) : (T' v).move g = U (f a v) := move_congr _ (e v)
    convert t using 2
    rw [share, ← (perm g).rk_eq, ← (perm g).rk_eq (univ.inf _), ← (X k).map_perm 1 g fun v _ => e v]
    simp only [share, Hom.map_inf, Lax.map_pow, apply_inf_eq_inf_comp (perm g (ι := Unit) · : Ω'.Sub Unit → _) (by simp) (by simp), ← e, move_space, comp_def]
  filter_upwards [(tendsto_pi_nhds.2 t).eventually_mem near, (lim (ι := Unit) M.top).eventually_ne (b₂ := 0) (by
    rw [share, top_inf_eq, Lin.Sub.pow_unit, div_self pos.ne']; exact one_ne_zero)] with j o z
  rw [shares (M.sites j) ((rk_nonneg _).lt_of_ne' (div_ne_zero_iff.1 z).2) a fun i z ne => On.mono ((x j).off (fj j).1 ne.symm) (by simp)]
  exact good j a o

end SteinbergForms.Scalar
