import Gln.GaussianModel.SteinbergForms.Descent.Words.MergedStars
import Gln.GaussianModel.SteinbergForms.Descent.Words.RegularOnTrees

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset _root_.SteinbergForms.Cycle Descent
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P K D β ν : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {k F : S.Ground}
  [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D] [Fintype β] [Fintype ν] {h s : ℕ} {π : LetterRoles (Letter h s)} {U V : Set Site} {u v w η B : ℝ}
set_option linter.unusedSectionVars false

theorem const_links {T : Stop Ω G P Unit} {p} {N : Tuple Ω G P Unit} (a : IsPath k v U (T :: p)) (d : Disjoint (sitesOf (T :: p)) N.sites)
    (n : ∀ i, N.frame i ∈ k.frames ∧ ∀ a, 1 ≤ (N.frame i).width a) (g) : k.const (spaces p) ∧ ∀ D ∈ links T p N g, k.const D := by
  have key {T : Stop Ω G P Unit} {N : Tuple Ω G P Unit} (s : T.IsSlim k v) (d : Disjoint T.sites N.sites) (n : ∀ i, N.frame i ∈ k.frames ∧ ∀ a, 1 ≤ (N.frame i).width a) (g) :
      k.const (T.edgeDiagonal N id g) := Class.finsetSup _ fun i _ => Class.inf _ (Class.inf _ (T.const_space s.mem) (N.const_space (n · |>.1)))
    (k.const_D (k.translate_mem (n i).1 _) (s.mem i) (d.symm.mono (N.subset_sites i) (T.subset_sites i)) (s.fits_of i (k.translate_mem (n i).1 _) (n i).2) (s.fits s i))
  induction p generalizing T U with
  | nil => exact ⟨Class.top _, List.forall_mem_singleton.2 (key a.1 (d.mono_left Set.subset_union_left) n _)⟩
  | cons T' p i =>
    exact (i a.2.2 (d.mono_left Set.subset_union_right)).imp (Class.inf _ (T'.const_space a.2.2.1.mem)) fun h => by
      rw [Joint.links_cons]; exact List.forall_mem_cons.2 ⟨key a.1 (a.2.2.2.1.mono_left Set.subset_union_right) (fun i => ⟨a.2.2.1.mem i, (a.2.2.1.width i · |>.1)⟩) _, h⟩

section
variable {T T' : Star (Fin h × Fin s) k} (wide : ∀ a, 2 ≤ (T.frame none).width a) (unit : ∀ j : Fin h × Fin s, (T.frame j).unit = u) (u0 : 0 < u) {n : ℕ}
include wide unit u0

theorem thin_hangs (M : Stop Ω G P Unit) (L) (big : h * s < n) (p : 0 < η) : ∀ᶠ α in G.thin, ∀ (x : Sections T.leaves (fun _ => T.frame none) α u (α.area ^ n)) {C}
    (X : Stage π tail B η C) {F : S.Ground} {U}, X.Arm T α u x.sub x.spare → X.priv ∪ X.mark ⊆ U → (∀ a, (X.part a).In F.const.toClass) → (T.stop M).IsSlim F v →
      X.Hangs F U (T.co none) v (T.stop M) L := (eventually_thin_regular_on_tree (π := π) (B := B) T wide unit u0 (L + 1) v big p).mono fun α key x C X F U arm sub mem slim => by
  have r : (T.stop M).sites ⊆ X.mark := arm.mark ▸ (T.stop_eq M).2.1.trans_le (T.subset none); have d := arm.far
  refine ⟨⟨sub, d, r, arm.mark ▸ T.on_co none⟩, mem, fun {p} z l a m => ?_⟩
  obtain ⟨Z, has, -⟩ := Tree.exists_path (U := ∅) (l := p) ⟨slim, Set.empty_disjoint _, z.anti (by sites)⟩
  have e : Z.T.sites = (T.stop M).sites ∪ sitesOf p := has.sites; have := z.disjoint; have o := Z.of_lattice (has.subset m)
  have ⟨a, b, c⟩ := key x X.K Z (spaces p) (units p) arm (by rw [has.card]; omega) (has.marks rfl) (by rw [e]; sites) (by rw [e]; sites [on_spaces p])
    ((T.stop_eq M).1 ▸ has.space.symm) ((T.stop_eq M).2.2 ▸ has.unit) a (has.subset m)
  exact ⟨e ▸ o.2, has.space ▸ o.1, a, b, fun _ m => c _ (has.subset m)⟩

theorem thin_linked (far : Disjoint T.sites T'.sites) (wide' : ∀ a, 2 ≤ (T'.frame none).width a) (unit' : ∀ j : Fin h × Fin s, (T'.frame j).unit = u) {M M' p p'}
    {N : Tuple Ω G P Unit} (a : IsPath k v ∅ (T.stop M :: p)) (b : IsPath k v ∅ (T'.stop M' :: p'))
    (f : ∀ i, N.frame i ∈ k.frames ∧ ∀ a, (N.frame i).width a ∈ Set.Icc 1 v) (big : 2 * (h * s) < n) (pos : 0 < η) :
    ∀ᶠ α in G.thin, ∀ (x : Sections (bothLeaves far) (fun j => (bothRoots far).frame (j.map (fun _ => ()) fun _ => ())) α u (α.area ^ n)) {C} (K K' : SecondFactorBundle π B η C),
      K.Arm T α u (x.sub <| .inl ·) (x.spare <| .inl ·) → K'.Arm T' α u (x.sub <| .inr ·) (x.spare <| .inr ·) →
      Disjoint (K.priv ∪ K.mark ∪ sitesOf p) (K'.priv ∪ K'.mark ∪ sitesOf p') → Disjoint (K.priv ∪ K.mark ∪ sitesOf p ∪ (K'.priv ∪ K'.mark ∪ sitesOf p')) N.sites →
      Disjoint (K.priv ∪ K.mark) (sitesOf p) → Disjoint (K'.priv ∪ K'.mark) (sitesOf p') → ∀ g,
        letI L := closure (spaces (T.stop M :: p) ⊓ N.space ⊓ spaces (T'.stop M' :: p')) (links (T.stop M) p N 1 ++ links (T'.stop M') p' N g)
        letI M := mid (spaces p ⊓ N.space ⊓ spaces p') (T.co none ⊔ T'.co none)
        ∀ a ∈ L, (M a).In k.const.toClass ∧ (K.Joins K' (M a) ∧ K'.Joins K (M a)) ∧ ∀ b ∈ L, ∀ t t', square (fun x => (K.N t * (M x * K'.N t')).dim) a b ≤ 0 :=
  (thin_arms (π := π) (B := B) wide unit u0 far wide' unit' (p.length + p'.length + 3) v (units (T.stop M :: p) * N.unit * units (T'.stop M' :: p')) big pos).mono
    fun α key x C K K' arm arm' d₁ d₂ d₃ d₄ g ξ m => by
  have r : (T.stop M).sites ⊆ K.mark := arm.mark ▸ (T.stop_eq M).2.1.trans_le (T.subset none); have d := arm.far
  have r' : (T'.stop M').sites ⊆ K'.mark := arm'.mark ▸ (T'.stop_eq M').2.1.trans_le (T'.subset none); have d' := arm'.far
  have st (T : Stop Ω G P Unit) (p) : sitesOf (T :: p) = T.sites ∪ sitesOf p := rfl
  obtain ⟨Z, has⟩ := Tree.exists_links (N := N) a b (by simp only [st]; sites) (by simp only [st]; sites) (f · |>.imp_left (k.subset ·)) g
  have n (i) := (f i).imp_right fun h a => (h a).1; have kN := N.const_space (f · |>.1)
  have ⟨x₁, x₂⟩ := const_links a (by rw [st]; sites) n 1; have ⟨y₁, y₂⟩ := const_links b (by rw [st]; sites) n g
  refine ⟨.of (Class.inf _ (Class.inf _ x₁ kN) y₁) (Class.sup _ (latticeClosure_min (t := {a | k.const a}) (Set.forall_mem_image.2 fun D m => Class.inf _
    (Class.inf _ (Class.inf _ (Class.inf _ (Tuple.const_space _ a.1.mem) x₁) kN) (Class.inf _ (Tuple.const_space _ b.1.mem) y₁))
      (List.forall_mem_cons.2 ⟨Class.bot _, List.forall_mem_append.2 ⟨x₂, y₂⟩⟩ D m)) ⟨fun _ a _ b => Class.sup _ a b, fun _ a _ b => Class.inf _ a b⟩ m)
    (Class.sup _ (T.const _) (T'.const _))), (key x K K' Z _ arm arm' has.card.le has.marks (by sites) ?_ ?_ ?_ has.unit.le ξ (has.subset m)).imp_right
      fun c _ m => c _ (has.subset m)⟩
  · rw [has.sites, st, st]; sites
  · rw [has.sites, st, st]; sites [on_spaces p, on_spaces p', N.on_space]
  · simp only [has.space, spaces_cons, Family.stop_eq]; ac_rfl

end

section
variable {Y Y' : Fin (π.d + 1) → Diagram Ω (Finset K)} {rest rest' zone zone'} {k 𝔽 𝕟 : SubField Ω} {μ B' ε n δ : ℝ} {σ : Sample h s π.d Y rest zone k 𝔽 𝕟 μ B ε η n}
  {τ : Sample h s π.d Y' rest' zone' k 𝔽 𝕟 μ B ε η n} {x : Twin B' σ} {y : Twin B' τ} {X X' : ℕ → Obj Ω} {a a' : ℕ → ℝ} (r : x.Ready δ id X a)

theorem Twin.Ready.scale_eq : r.stage.scale = a 0 * n ^ (π.d + 1) := by
  change a 0 / x.unit * x.unit / (∑ T, (-1) ^ (h - #T) * ((∑ R with #R = 0, σ.p T R) / n)) ^ _ = _
  simp [filter_eq', ← mul_div_assoc, ← sum_div, σ.sum_p, x.unit_pos.ne']

theorem Twin.Ready.part_le (t : y.Ready δ id X' a') (j : ∀ a b, σ.Joint τ a b) {M : Obj Ω} (m : M.In k.toClass) (p : r.stage.Joins t.stage.K M) (q : t.stage.Joins r.stage.K M)
    (a b : π.Piece) : letI S := r.stage; letI T := t.stage
      (S.piece (S.wild a.1) a.2 * (M * T.piece (T.wild b.1) b.2)).dim / (S.uw a.1 * T.uw b.1) ≤ (S.part a * (M * T.part b)).dim / (S.uf a.1 * T.uf b.1) := by
  have e (K : SecondFactorBundle π (π.bound B') δ 𝔽.toClass) {u V} (f : K.Fits u V) (a) : (K.piece V a).pair = packed K.Φ K.q (π.above a) (deg π.all a) (V * K.N) .univ :=
    Prod.ext rfl (inf_eq_right.2 (pack_mono ((f.acts.mul K.acts).ties_le_src (by simp))))
  have k (X Y : Obj Ω) : (X * (M * Y)).dim = (X.pair.mul (M.pair.mul Y.pair)).dim := rfl
  have z (d a b : ℝ) : d / (n * (a * μ ^ (h * s)) * (n * (b * μ ^ (h * s)))) = d / (a * b) / (n * μ ^ (h * s)) ^ 2 := by ring
  rw [k, k, Stage.part, Stage.part, e _ (r.stage.wild_spec _).1, e _ (t.stage.wild_spec _).1, e _ (r.stage.flat_spec _).1, e _ (t.stage.flat_spec _).1]
  exact (z ..).trans_le ((div_le_div_of_nonneg_right (x.pairing_le _ y (j a.1 b.1) m p.far p.off q.off ..) (sq_nonneg _)).trans (z ..).ge)

end

variable (π F) in
structure TwoStarSamples (Flat : S.Ground → Prop) (A : Bool → Star (K ⊕ D) k) (Y : Bool → β → Sheaf Ω G P Unit) (U O : Bool → Set Site) (p : Fin (π.d + 1) → Finset D)
    (u c B ε η n : ℝ) (α : Cell G) where
  (𝔽 𝕟 : SubField Ω)
  X : Bool → β → Fin (π.d + 1) → Diagram Ω (Finset K)
  rest : Bool → Set Site
  pick : Bool → Fin h × Fin s ↪ K
  σ (b : Bool) (i : β) : Sample h s π.d (X b i) (rest b) ((A b).zone <| some <| .inl ·) k.const 𝔽 𝕟 (u * α.area) B ε η n
  le : k.const ≤ 𝕟 ∧ F.const ≤ 𝔽
  rich : 𝕟.Rich
  flat : Flat (k.enlarge 𝕟 le.1 rich)
  subset (b : Bool) : U b ∪ (A b).zone none ∪ ⋃ j, (A b).zone (some (.inr j)) ⊆ rest b
  spec (b : Bool) (i : β) : (σ b i).pick = pick b ∧ (σ b i).all ⊆ O b ∧ (∀ a, IsStar (X b i a) (A b) (Y b i) α (p a) c (u * α.area)) ∧
    ∀ a S, (X b i a).rank S ≤ (u * α.area) ^ #S * (1 + #S) ^ π.d
  joint (i j : β) (a b : Fin (π.d + 1)) : (σ false i).Joint (σ true j) a b

set_option maxHeartbeats 1600000 in
theorem thin_low [Nonempty ν] {e r} {Flat : S.Ground → Prop} (std : π.Standard) (dim : π.d = 2 * G.m) (le : k.GroundFieldLe F) {γ : Bool → Type} [∀ b, Fintype (γ b)]
    {Y : Bool → β → Sheaf Ω G P Unit} {E : ∀ b, γ b → Sheaf Ω G P Bool} (hY : ∀ b i, (Y b i).IsOver F ∧ SplitsAt F (Y b i) w)
    (hE : ∀ b i, (E b i).IsOver k ∧ SplitsAt k (E b i) w ∧ (E b i).rel ≤ (E b i).space) {M : Bool → Stop Ω G P Unit}
    (turn : ∀ b, ((M b).cell ()).star.supp ⊆ S.nhd) {p : Bool → List (Stop Ω G P Unit)}
    {N : ν → Tuple Ω G P Unit} (f : ∀ x i, (N x).frame i ∈ k.frames ∧ ∀ a, ((N x).frame i).width a ∈ Set.Icc 1 v) {L l C₀}
    (round : ∀ F, Flat F → k.frames ⊆ F.frames → Rounds F v e r L p N l C₀) (B' c : ℝ) (q : Fin (π.d + 1) → Finset D) :
    ∃ C, ∀ᶠ δ in nhds 0, 0 < δ → ∀ {K : Type} [Fintype K] [DecidableEq K] (R : Bool → Ribs K D k w) (O Q : Bool → Set Site) (pick : Bool → Fin h × Fin s ↪ K) {u u' B ε n},
      2 * π.d + h * s ≤ Fintype.card K → 0 < ε → 1 ≤ n → loss K h s B B' * ε ≤ δ → (∀ b, (R b).u = u ∧ (R b).v = u' ∧ (∀ i, (Y b i).LiesOn (R b).U) ∧
        (∀ i, (E b i).LiesOn (R b).V) ∧ (∀ (a : Fin _) (t : Finset K) m, #t + a.1 + 1 = h * s + m → ((R b).M m).width = (R b).A.width (t.disjSum (q a))) ∧
        G.vol ((R b).M 0).width ≤ c ∧ (∀ t, 2 * G.vol (((R b).B.part (pick b)).width t) ≤ B') ∧ (∀ t, #t + 1 = h * s → ((M b).frame ()).width = (R b).B.width t) ∧
        ((M b).IsSlim k v ∧ ((R b).B.stop (M b)).IsSlim k v) ∧ (p b ≠ [] ∧ IsPath k v (Q b) (p b)) ∧ (Q b).Countable ∧ (∀ x, Disjoint (Q b ∪ sitesOf (p b)) (N x).sites) ∧
        (R b).U ⊆ O b ∧ O b ∪ (R b).V ∪ (R b).Z ∪ (R b).B.sites ∪ (M b).sites ⊆ Q b ∧ Disjoint (O b) ((R b).V ∪ (R b).B.sites) ∧
        Disjoint (O b ∪ (R b).V ∪ (R b).Z) (M b).sites) → Disjoint (Q false ∪ sitesOf (p false)) (Q true ∪ sitesOf (p true)) →
      ∀ᶠ α in G.thin, ∀ z : TwoStarSamples F π Flat (R · |>.A) Y (R · |>.U) O q u c B ε δ n α, z.pick = pick →
        letI T (b) (i : β × γ b) := ((Y b i.1).through ((R b).M 0) (E b i.2)).along (M b :: p b); letI a (b) := c * ((R b).M 0).unit * n ^ (π.d + 1)
        ∃ χ, Low e r χ ∧ ∀ i j g, |χ i j g - (∑ x, l x * (T false i).pairing (T true j) (N x) id 1 id fun _ => g) / (M false).unit / (M true).unit / a false / a true| ≤ C * δ := by
  obtain ⟨C, low⟩ := Stage.exists_low (S := S) (e := e) (r := r) tail_injective std.range (π.bound B') v C₀ L p N l (β × γ ·)
  refine ⟨C + 1, ?_⟩
  filter_upwards [low, eventually_le_nhds one_pos] with δ low δ1 δ0 K _ _ R O Q pick u u' B ε n many e0 n1 loss H apart
  choose eu ev lY lE width vol bound wM slim path cQ far sU sQ dO dM using H
  let W (b) (i : β × γ b) : StarPairWithBundles K D k F w := ⟨R b, Y b i.1, E b i.2, lY .., lE .., ⟨(hY ..).1, (hE ..).1⟩, ⟨(hY ..).2, (hE ..).2.1⟩, le, (hE ..).2.2⟩
  let T (b) := (R b).B.part (pick b); let t (b) := (toLeft {π.j})ᶜ.map ((pick b).trans (.inl : K ↪ K ⊕ D))
  have leads (b i) : (W b i).Leads (Q b) v (M b) (p b) (t b) := ⟨wM b _ (by
    obtain ⟨j, -, k⟩ := Finset.mem_map.1 (std.coins ▸ π.j_mem : _ ∈ Cube.coins _ _)
    rw [card_map, show toLeft {π.j} = {j} by ext; simp [← k]]; simpa using card_compl_add_card {j}), slim b, by dsimp only [W]; sites [sU b, dM b],
    by dsimp only [W]; sites [sU b, sQ b], cQ b, path b, turn b⟩
  have sB (b) : (R b).B.sites ⊆ Q b := by sites [sQ b]
  have sT (b) : (T b).sites ⊆ Q b ∪ sitesOf (p b) := (Family.comap_subset ..).trans ((sB b).trans Set.subset_union_left)
  have dT := apart.mono (sT _) (sT _); have v0 := ev false ▸ (R false).pos.2
  have wide (b a) : 2 ≤ ((T b).frame none).width a := le_sup_left.trans ((R b).root a).2
  have unit (b) (j : Fin h × Fin s) : ((T b).frame j).unit = u' := ((R b).leaf _).2.2.2.trans (ev b)
  have whole (b) : IsPath k v ∅ ((T b).stop (M b) :: p b) := ⟨(slim b).2, Set.empty_disjoint _, (path b).2.anti
    (Set.union_subset (Set.empty_subset _) (((T b).stop_eq _).2.1.trans_le (((R b).B.frame_subset none).trans (sB b))))⟩
  have c0 := (G.vol_pos (Frame.width_pos _)).trans_le (vol false)
  let a (b) := c * ((R b).M 0).unit * n ^ (π.d + 1)
  have a0 (b) : 0 < a b := by have := ((R b).M 0).unit_pos; positivity
  obtain ⟨θ, θ0, tiny⟩ := exists_pos_mul_lt δ0 ((∑ x, |l x|) / a false / a true)
  filter_upwards [Cell.thin_ne_zero, thin_sections (B := bothLeaves dT) (M := fun j => (bothRoots dT).frame (j.map (fun _ => ()) fun _ => ()))
      (by rintro (j | j) <;> exact ⟨Family.mem .., (Family.disjoint (T _) (Option.some_ne_none j).symm).mono_left (Family.subset (T _) none)⟩) v0.le,
    eventually_all.2 fun b => eventually_all.2 fun i => (W b i).thin_ready std dim many (pick b) (width b) (vol b) (bound b) (N := 2 * (h * s) + 1) (by omega) e0,
    eventually_all.2 fun b => thin_hangs (π := π) (B := π.bound B') (v := v) (wide b) (unit b) v0 (M b) L (n := 2 * (h * s) + 1) (by omega) δ0,
    eventually_all.2 fun x => thin_linked (π := π) (B := π.bound B') (wide _) (unit _) v0 dT (wide _) (unit _) (whole _) (whole _) (f x) (lt_add_one _) δ0,
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun x => (leads false i).thin_limit (leads true j) apart ((far _ x).union_left (far _ x)) θ0]
    with α ne sections ready hangs linked limit z ez
  have cP (b) := (cQ b).union (countable_sitesOf (p b)); have cN := Set.countable_iUnion (N · |>.countable)
  obtain ⟨Z, cZ, sZ, sN⟩ : ∃ Z : Set Site, Z.Countable ∧ (∀ b, Q b ∪ sitesOf (p b) ⊆ Z) ∧ ∀ x, (N x).sites ⊆ Z :=
    ⟨_, (Set.countable_iUnion cP).union cN, fun b _ m => .inl (Set.mem_iUnion_of_mem b m), fun x _ m => .inr (Set.mem_iUnion_of_mem x m)⟩
  obtain ⟨x, fresh⟩ := sections _ (pow_pos (Cell.area_pos.2 ne) (2 * (h * s) + 1)) Z cZ
  let y : ∀ b, Sections (T b).leaves (fun _ => (T b).frame none) α u' (α.area ^ (2 * (h * s) + 1)) := Bool.rec (x.comap _ Sum.inl_injective) (x.comap _ Sum.inr_injective)
  have cy (b) := Set.countable_iUnion (y b).countable
  have fy (b) : Disjoint Z (⋃ j, (y b).spare j) := Set.disjoint_iUnion_right.2 (by cases b <;> exact fun _ => fresh _)
  have dy : Disjoint (⋃ j, (y false).spare j) (⋃ j, (y true).spare j) :=
    Set.disjoint_iUnion_left.2 fun _ => Set.disjoint_iUnion_right.2 fun _ => x.disjoint Sum.inl_ne_inr
  obtain ⟨V, dV, H⟩ := Scalar.exists_pairwise_disjoint (p := fun (i : Σ b, β × γ b) V => letI b := i.1; V.Countable ∧ Disjoint (Z ∪ ⋃ b, ⋃ j, (y b).spare j) V ∧
      ∃ w : Twin B' (z.σ b i.2.1), (w.priv = (O b ∪ (R b).V ∪ (R b).Z ∪ (R b).B.sites \ (R b).B.zone none ∪ ⋃ j, (y b).spare j) ∪ V ∧ w.mark = (R b).B.zone none ∧
        w.u = ((R b).B.frame none).unit ∧ w.X.space = (E b i.2.2).space ∧ w.X.rel = (T b).rel α ∧ w.X.x = (y b).sub ∧ w.X.μ = u' * α.area) ∧
        w.Ready δ id (fun m => merged (Y b i.2.1) (E b i.2.2) ((R b).M m) (R b).B α (t b)) fun m => c * ((R b).M m).unit * (R b).B.unit α (t b)) fun ⟨b, i⟩ U cU => by
    have ⟨e, o, star, rank⟩ := z.spec b i.1; have key := ready b i; dsimp only [W] at key; rw [eu, ev] at key
    obtain ⟨V, w, cV, d, k⟩ := key (y b) (z.σ b i.1) (e.trans (congrFun ez b)) star rank z.le.2 ⟨n1, le_rfl, δ1, loss⟩ (z.subset b) ((dO b).mono_left o)
      ((fy b).mono_left (by sites [sZ b, sQ b])) (show _ ⊆ O b ∪ (R b).V ∪ (R b).Z ∪ (R b).B.sites \ (R b).B.zone none ∪ ⋃ j, (y b).spare j by gcongr)
      (((cQ b).mono (by sites [sQ b])).union (cy b)) (cU.union (cZ.union (Set.countable_iUnion cy)))
    exact ⟨V, cV, d.mono_left Set.subset_union_left, cV, d.mono_left Set.subset_union_right, w, k⟩
  replace H (b i) := H ⟨b, i⟩; clear ready sections
  choose cV fV twin eq ready using H
  let X (b i) := (ready b i).stage
  choose Y₁ eY₁ using fun b => exists_eq' (a' := ⋃ j, (y b).spare j); simp only [eY₁] at cy fy dy fV eq
  replace fV (b i) : Disjoint (Z ∪ (Y₁ true ∪ Y₁ false)) (V ⟨b, i⟩) := (fV b i).mono_left (Set.union_subset_union_right _ iSup_bool_eq.ge)
  obtain ⟨Q', cQ', sub, path', far', apart'⟩ : ∃ Q' : Bool → Set Site, (∀ b, (Q' b).Countable) ∧ (∀ b i, (X b i).priv ∪ (X b i).mark ⊆ Q' b) ∧ (∀ b, IsPath k v (Q' b) (p b)) ∧
      (∀ b x, Disjoint (Q' b ∪ sitesOf (p b)) (N x).sites) ∧ Disjoint (Q' false ∪ sitesOf (p false)) (Q' true ∪ sitesOf (p true)) := by
    have f (b) := Set.disjoint_iUnion_right.2 (fV b); have s (b) := Set.subset_iUnion fun i => V ⟨b, i⟩; have c (b) := Set.countable_iUnion (cV b)
    have d : Disjoint (⋃ i, V ⟨false, i⟩) (⋃ i, V ⟨true, i⟩) := Set.disjoint_iUnion_left.2 fun _ => Set.disjoint_iUnion_right.2 fun _ => dV (by simp)
    choose V₁ e using fun b => exists_eq' (a' := ⋃ i, V ⟨b, i⟩); simp only [e] at f s c d
    refine ⟨fun b => Q b ∪ Y₁ b ∪ V₁ b, fun b => ((cQ b).union (cy b)).union (c b), fun b i => ?_,
      fun b => (path b).2.off (by sites [(path b).2.disjoint, sZ b, fy b, f b]), fun b x => by sites [far b x, sN x, fy b, f b],
      by sites [sZ false, sZ true, fy false, fy true, f false, f true]⟩
    change (twin b i).priv ∪ (twin b i).mark ⊆ _; simp only [eq]; sites [sQ b, (R b).B.zone_subset none, s b i]
  have arm (b i) : (X b i).Arm (T b) α u' (y b).sub (y b).spare := by
    have ⟨e₁, e₂, e₃, e₄, e⟩ := eq b i; have ⟨_, _, _, d⟩ := (R b).far
    refine ⟨std.coins, e₂, show Disjoint (twin b i).priv (twin b i).mark by rw [e₁, e₂]; sites [dO b, (R b).B.zone_subset none, sB b, sZ b, fy b, fV b i],
      fun j => (Set.subset_union_of_subset_left (Set.union_subset_union (Set.subset_union_of_subset_right (Set.subset_sdiff.2 ⟨(R b).B.zone_subset _,
        (R b).B.disjoint (Option.some_ne_none _)⟩) _) ((Set.subset_iUnion ..).trans (eY₁ b).le)) _).trans e₁.ge, (twin b i).X, rfl, congrArg (· * _) e₃,
      e₄ ▸ On.compl (lE b i.2).space (Disjoint.mono_left (Family.comap_subset ..) (by sites)), e⟩
  obtain ⟨χ, lo, near⟩ := low δ0 (F := k.enlarge z.𝕟 z.le.1 z.rich) (fun b => (T b).stop (M b)) (T · |>.co none) Q' X (round _ z.flat .rfl) (fun b =>
    ⟨cQ' b, isSlim_mono (slim b).2 .rfl, path_mono (k := k) (by rfl) (path' b), ((T b).stop_eq _).1 ▸ (T b).isCompl none, z.le.1 ((T b).const none), fun i =>
      hangs b (y b) _ (arm b i) (sub b i) (fun a => by
        have ⟨n, q⟩ := (twin b i).N_mem List.mem_cons_self
        have := packed_mem (K := z.𝕟.toClass) (s := π.above a.2) (t := deg π.all a.2) (F := .univ) (U := (X b i).flat a.1 * (X b i).N) (z.le.1 (twin b i).packing.2.1)
          fun _ _ => ⟨((((z.σ b i.1).flat_spec _).2 _).mul (Sample.sections_in _ fun _ _ => z.le.1 (Sample.x_spec ..).1)).mul ((n _).mono z.le.1), fun a _ => z.le.1 (q a)⟩
        exact .of this.1 this.2) (isSlim_mono (slim b).2 .rfl)⟩) apart' far' fun i j o g ξ m => by
    have a := sub _ i; have b := sub _ j
    have ⟨k, ⟨l, r⟩, s⟩ := linked o x _ _ (arm _ i) (arm _ j) (by sites) (by sites [far' false o, far' true o]) ((path' _).disjoint.mono_left a) ((path' _).disjoint.mono_left b) g ξ m
    exact ⟨⟨l, r, k.mono (le.const.trans z.le.2), (ready _ i).part_le (ready _ j) (z.joint _ _) k l r⟩, s⟩
  refine ⟨χ, lo, fun i j g => (abs_sub_le ..).trans ((add_le_add (near i j g) (le_trans ?_ tiny.le)).trans_eq (by ring))⟩
  have scale (b i) : (X b i).scale = a b * (R b).B.unit α (t b) := (ready b i).scale_eq.trans (mul_right_comm ..)
  simp only [scale, sum_div, ← sum_sub_distrib, sum_mul]; refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun o _ => ?_)
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (limit i j o g) (div_nonneg (div_nonneg (abs_nonneg _) (a0 _).le) (a0 _).le))
  rw [show |l o| / a false / a true = |l o / a false / a true| by simp only [abs_div, abs_of_pos (a0 _)], ← abs_mul]
  have (l n d a b a' b' x m m' : ℝ) : l / n * (d / (a * b) / (a' * b')) - l * x / m / m' / a / a' = l / a / a' * (d / n / b / b' - x / m / m') := by ring
  exact congrArg abs (this ..)

end SteinbergForms.ModuleWords
