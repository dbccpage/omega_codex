import Gln.GaussianModel.SteinbergForms.Descent.Words.FlatApproximation
import Gln.GaussianModel.SteinbergForms.Descent.Words.Defs
import Gln.GaussianModel.SteinbergForms.Variety.Extension

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset Descent Nullstellensatz Topology
variable {Ω Ω' L L' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] [Tensor L] [Complete L] [IsRich L] [Tensor L'] [Complete L']
  {G : DimGroup} {P K D V β : Type} [MulAction G P] {S : Variety Ω G P} {S' : Variety Ω' G P} [S.Smooth] {k F : S.Ground} [Fintype K] [DecidableEq K] [Fintype D]
  [DecidableEq D] [Fintype β] {U : Set Site} {u w c δ : ℝ}
set_option linter.unusedSectionVars false

theorem thin_diagram {A : Star (K ⊕ D) k} {Y : Sheaf Ω G P Unit} (h : SplitsAt F Y w) (le : k.GroundFieldLe F) (tame : k.Tame) (y : Y.LiesOn U) (f : ∀ i, Y.frame i ∈ k.frames)
    (r : F.const Y.rel) (cU : U.Countable) (off : Disjoint U A.sites) (root : ∀ a, 2 ⊔ w ≤ (A.frame none).width a) (leaf : ∀ j : K ⊕ D, (A.frame j).width = fun _ => 2 * w)
    (unit : ∀ j : K ⊕ D, (A.frame j).unit = u) (u0 : 0 < u) {N} (big : Fintype.card (K ⊕ D) < N) {p : Finset D} {j} (many : 2 * G.m < #p) (n : j ∉ p)
    (vol : ∀ s : Finset K, 2 * G.vol (A.width (s.disjSum p)) ≤ (1 + #s) ^ (2 * G.m) * c) (c0 : 0 < c) (δ0 : 0 < δ) :
    ∀ᶠ α in G.thin, ∀ (x : Sections A.leaves (fun _ => A.frame none) α u (α.area ^ N)) (μ : 0 < u * α.area), (∀ j, Disjoint (U ∪ A.sites) (x.spare j)) → ∃ X,
      IsStar X A Y α p c (u * α.area) ∧ ((X.LiesOn fun s => (U ∪ A.zone none ∪ ⋃ j, A.zone (some (.inr j))) ∪ ⋃ j ∈ s, A.zone (some (.inl j)) ∪ x.spare (.inl j)) ∧
        X.Regular (x.sub <| .inl ·) μ (2 * G.m) δ ∧ ∀ s, X.rank s ≤ (u * α.area) ^ #s * (1 + #s) ^ (2 * G.m)) ∧
      ∀ C : Class Ω, C.Closed → (∀ X : Ω.Sub Unit, F.const X → On U X → C X) → (∀ X : Ω.Sub Unit, k.const X → On Uᶜ X → C X) → ∀ s, (X.obj s).In C := by
  have e0 := mul_pos δ0 (mul_pos c0 (A.frame none).unit_pos)
  filter_upwards [A.thin_star (le_sup_left.trans <| root ·) unit u0 big e0, eventually_all.2 fun v => S.thin_fits (k.subset (A.mem v)),
    eventually_all.2 fun z : {z : Finset K × Finset K × K // z.2.1 ⊆ z.1 ∧ z.2.2 ∉ z.1} => h.thin_kernels le y cU off root leaf unit u0 big (j := .inr j) (i := .inl z.1.2.2)
      (p := disjSum ∅ p) (s := z.1.1.disjSum p) (c := z.1.2.1.disjSum ∅) (by simpa) (by simpa [subset_iff] using z.2.1) (disjSum_mono (empty_subset _) le_rfl)
        (by simpa using z.2.2) (by simpa) (mul_pos (div_pos δ0 (pow_pos two_pos (Fintype.card K))) (mul_pos c0 (A.frame none).unit_pos))] with α star fits ker x μ far
  have far' (j) := (far j).mono_left (Set.subset_union_of_subset_right (A.zone_subset none) _)
  obtain ⟨-, van, size⟩ := star x far'; clear star
  let C := A.cube x far' μ
  have sU (j) : U ⊆ (C.sites j)ᶜ := ((off.mono_right (A.zone_subset _)).union_right ((far j).mono_left Set.subset_union_left)).subset_compl_right
  have oS {Q} (a : U ⊆ Q) (b : A.zone none ⊆ Q) : On Q (stalk Y (A.frame none)) := stalk_eq (Y := Y) A ▸ Class.inf _ (y.mono a).space (on_marks (y.mono a) fun _ => b)
  let Z : Cube Ω K := ⟨Y.space, fun s => stalk Y (A.frame none) ⊔ A.rel α (s.disjSum p), (x.sub <| .inl ·), _, (C.sites <| .inl ·), μ,
    fun _ _ l => sup_le_sup_left (A.rel_mono α (disjSum_mono l le_rfl)) _, fun _ _ n => C.disjoint (by simpa), fun _ => C.on_x _, fun _ => C.rk_x _,
    fun _ => On.mono y.space (sU _), fun n => Class.sup _ (oS (sU _) ((A.disjoint (Option.some_ne_none _).symm).union_right (far' _)).subset_compl_right) (C.off_rel (by simpa)),
    fun _ => (RelationsCompatible.of_le stalk_le).sup (On.indep y.space (A.on_rel' ..) off)⟩
  let X : Diagram Ω (Finset K) := ⟨fun _ => Y.space, (Y.space ⊓ Z.rel ·), c * (A.frame none).unit * (u * α.area) ^ #p, monotone_const, monotone_const.inf Z.mono,
    fun _ => inf_le_left, mul_pos (mul_pos c0 (Frame.unit_pos _)) (pow_pos μ _)⟩
  let g (s) (c : Finset (K ⊕ D)) := exc Y.space (Y.space ⊓ marks (fun _ => A) Y none ⊔ A.rel α s ⊔ c.sup x.sub) / (u * α.area) ^ #s
  have e (s c) : Z.rank s c = g (s.disjSum p) (c.disjSum ∅) * (u * α.area) ^ #p := by
    simp only [g, stalk_eq, card_disjSum, pow_add, ← div_div, div_mul_cancel₀ _ (pow_pos μ _).ne', sup_disjSum, sup_empty, sup_bot_eq]; rfl
  have low {s c} : g s c ≤ exc ⊤ (A.rel α s ⊔ c.sup x.sub) / (u * α.area) ^ #s :=
    div_le_div_of_nonneg_right (excess_mono₃ le_top (sup_le_sup_right le_sup_right _)) (pow_pos μ _).le
  have fin {r δ} (l : r ≤ δ * (c * (A.frame none).unit)) : r * (u * α.area) ^ #p ≤ δ * X.unit := (mul_le_mul_of_nonneg_right l (pow_pos μ _).le).trans_eq (mul_assoc ..)
  refine ⟨X, ⟨fun _ => rfl, rfl⟩, ⟨fun s => ?_, (Z.regular_iff fun _ => rfl).2 ⟨fun s c l => ?_, fun s c l n =>
    e s c ▸ fin (low.trans (van (disjSum_mono l (empty_subset _)) (by simpa)))⟩, fun s => ?_⟩, fun C closed a b s => ?_⟩
  · have a : U ⊆ (U ∪ A.zone none ∪ ⋃ j, A.zone (some (.inr j))) ∪ ⋃ j ∈ s, A.zone (some (.inl j)) ∪ x.spare (.inl j) := fun _ m => .inl (.inl (.inl m))
    exact ⟨(y.mono a).space, Class.inf _ (y.mono a).space (Class.sup _ (oS a fun _ m => .inl (.inl (.inr m))) (A.on_rel α (fun _ m => .inl (.inl (.inr m))) (by
      rintro (j | j) m _ x; exacts [.inr (Set.mem_biUnion (inl_mem_disjSum.1 m) (.inl x)), .inl (.inr (Set.mem_iUnion_of_mem j x))])))⟩
  · refine (Kernels.deltas (δ := δ / 2 ^ Fintype.card K * X.unit) (fun s c j l n => le_of_eq_of_le ?_ (fin (ker ⟨(s, c, j), l, n⟩ x far)))
      (mul_nonneg (by positivity) X.unit_pos.le) Z.kernel_nonneg l).trans_eq (by field_simp)
    simp only [kernel, e, ← add_mul, ← sub_mul, show ∀ (s : Finset K) (p : Finset D), (insert j s).disjSum p = insert (.inl j) (s.disjSum p) by
      intros; ext (_ | _) <;> simp]; rfl
  · rw [Z.diagram_rank fun _ => rfl, mul_div_left_comm]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ X.unit_pos).2 (e s ∅ ▸ fin (low.trans ((size _).trans
      (by linarith [mul_le_mul_of_nonneg_right (vol s) (A.frame none).unit_pos.le]))))) (pow_pos μ _).le
  have space := a _ (le.const (Y.const_space f)) y.space; have d := off.mono_right (A.frame_subset none)
  exact Obj.In.of space (C.sup (C.sup (C.inf space (a _ r y.rel)) (tame (A.mem _) (f _) (d.symm.mono_right (y.frame _))
    ⟨k.subset (A.mem _), (h.fits _).1.small, (h.fits _).2.trans fun a => le_sup_right.trans (root a)⟩ (h.fits _).1 C closed fun X c o =>
      o.elim (fun o => b X c (On.compl o d)) fun o => a X (le.const c) (On.mono o (y.frame _))))
    (b _ (Class.sup _ (Class.finsetSup _ fun j _ => k.const_D (A.mem _) (A.mem _) (A.tuple.disjoint (Option.some_ne_none j).symm) (fits _) (fits _))
      (Class.finsetSup _ fun _ _ => A.const _)) (On.compl (A.on_rel' ..) off)))

variable (e : S.Ext S') (g : Equiv.Perm Site)

def Family.carry (A : Family V k) : Family V (e.ground k) :=
  ⟨fun v => (e.frame (A.frame v)).move g, (g '' A.zone ·), fun v => perm g (e.emb (A.co v)), fun v => (e.ground k).move_mem ⟨_, A.mem v, rfl⟩ g, (A.countable · |>.image g),
    fun v => Set.image_mono ((e.sites_eq (k.subset (A.mem v))).trans_le (A.subset v)), fun _ _ n => (Set.disjoint_image_iff g.injective).2 (A.disjoint n),
    fun v => On.image (e.emb.on (A.on_co v)) g, fun v => SubField.perm_mem _ g ⟨_, A.const v, rfl⟩, fun v => by
      rw [Frame.move_space, e.space_eq (k.subset (A.mem v))]; exact isCompl_hom (isCompl_hom (A.isCompl v) _) _⟩

def carry (Y : Sheaf Ω G P Unit) (m : ∀ i, Y.frame i ∈ F.frames) : Sheaf Ω' G P Unit := (Y.map (e.toHom F) m).move g

theorem IsStar.carry {X A Y α p μ} (h : IsStar (K := K) (D := D) (k := k) X A Y α p c μ) (m : ∀ i, Y.frame i ∈ F.frames) (d : Disjoint (Y.frame ()).sites A.sites) :
    IsStar (X.map ((perm g).toHom.comp e.emb.toHom)) (A.carry e g) (carry e g Y m) α p c μ := by
  have a (v) := k.subset (A.mem v)
  refine ⟨fun s => ?_, h.unit.trans (congrArg (c * · * _) (e.unit_eq (a none)).symm)⟩
  have x : X.top s = _ := congr($(h.obj s).top); have y : X.bot s = _ := congr($(h.obj s).rel)
  have space : perm g (e.emb Y.space) = (ModuleWords.carry e g Y m).space := by rw [(space_eq _).1, (space_eq _).1, ← e.space_eq (F.subset (m ()))]; rfl
  have D {T Z} (t : T ∈ S.frames) (z : Z ∈ S.frames) (d : Disjoint T.sites Z.sites) (ψ) : perm g (e.emb (T.D Z ψ)) = ((e.frame T).move g).D ((e.frame Z).move g) ψ := by
    rw [Frame.D_move, e.D_eq t z d]
  refine Obj.ext (congr(perm g (e.emb $x)).trans space) (congr(perm g (e.emb $y)).trans ?_)
  simp only [Obj.of_rel, stalk, Family.rel, Hom.map_inf, Hom.map_sup, Hom.map_finsetSup, Family.starRelation, space, D (a none) (F.subset (m ())) (d.symm.mono_left (A.frame_subset _)),
    fun j => D (a none) (a (some j)) (A.tuple.disjoint (Option.some_ne_none j).symm), show (ModuleWords.carry e g Y m).cell () = Y.cell () from Scaling.one_app _]; rfl

def IsFlat (χ : SitedFieldEmbedding L Ω) (k F : S.Ground) : Prop := F.frames = k.frames ∧
  ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (i : SitedFieldEmbedding L N) (ν : SitedFieldEmbedding N Ω), FlatExt i ∧ F.const = ν.range ∧ ν.comp i = χ

instance : G.thin.IsCountablyGenerated :=
  have := (𝓝 (1 : G)).exists_antitone_basis.choose_spec.1.smallSets.isCountablyGenerated; inferInstanceAs (_ ⊓ _ : Filter _).IsCountablyGenerated

theorem image_range (i : SitedFieldEmbedding L Ω) (j : SitedFieldEmbedding Ω Ω') : i.range.image j = (j.comp i).range :=
  le_antisymm (by rintro _ _ _ ⟨_, ⟨X, -, rfl⟩, rfl⟩; exact ⟨X, trivial, rfl⟩) (by rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨_, ⟨X, trivial, rfl⟩, rfl⟩)

set_option maxHeartbeats 1600000 in
theorem exists_twoStarSamples {h s} {π : LetterRoles (Letter h s)} (dim : π.d = 2 * G.m) {i : SitedFieldEmbedding L L'} {ψ : SitedFieldEmbedding L' Ω} (ek : k.const = (ψ.comp i).range) (eF : F.const = ψ.range)
    (le : k.GroundFieldLe F) (tame : k.Tame) {Y : Bool → β → Sheaf Ω G P Unit} (m : ∀ b j a, (Y b j).frame a ∈ k.frames)
    (y : ∀ b j, SplitsAt F (Y b j) w ∧ (Y b j).LiesOn U ∧ F.const (Y b j).rel) (cU : U.Countable) {ρ} (w0 : 0 < w) (root : 2 ⊔ w ≤ ρ) {q : Fin (π.d + 1) → Finset D} {j}
    (hq : ∀ a, 2 * G.m < #(q a) ∧ j ∉ q a) (vol : ∀ a (n : ℕ), 2 * G.vol (fun _ => ρ + (n + #(q a)) * (2 * w)) ≤ (1 + n) ^ (2 * G.m) * c) (c0 : 0 < c) {η : ℕ → ℝ} (B')
    (lang : ∀ᶠ n : ℕ in atTop, 0 < η n ∧ ∃ B, ∀ ε > 0, ∃ δ > 0, ∀ X : Input i ((Fin h × Fin s) × Fin n) (Bool × β × Fin (π.d + 1)) π.d δ, Nonempty (Output X B ε (η n))) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (_ : IsRich Ω') (S' : Variety Ω' G P) (e : S.Ext S') (g : Bool → Equiv.Perm Site) (O : Set Site),
      g false = 1 ∧ S'.Like S ∧ O.Countable ∧ U ⊆ O ∧ Disjoint (g false '' O) (g true '' O) ∧ ∀ᶠ n : ℕ in atTop, ∃ (A : Bool → Star ((Fin h × Fin s) × Fin n ⊕ D) (e.ground k)) (u B ε : ℝ),
        0 < u ∧ 0 < ε ∧ loss ((Fin h × Fin s) × Fin n) h s B B' * ε ≤ η n ∧ (∀ b, (A b).sites ⊆ g b '' O ∧ Disjoint (g b '' U) (A b).sites ∧
          (((A b).frame none).width = fun _ => ρ) ∧ ∀ j, (((A b).frame (some j)).width = fun _ => 2 * w) ∧ ((A b).frame (some j)).unit = u) ∧
        ∃ᶠ α in G.thin, Nonempty (TwoStarSamples (e.ground F) π (IsFlat (e.emb.comp (ψ.comp i)) (e.ground k)) A (fun b j => carry e (g b) (Y b j) (le.frames <| m b j ·))
          (g · '' U) (g · '' O) q u c B ε (η n) (n ^ (π.d + 1)) α) := by
  obtain ⟨n₀, lang⟩ := eventually_atTop.1 lang
  have key (n : {n // n₀ ≤ n}) : ∃ (A : Star ((Fin h × Fin s) × Fin n ⊕ D) k) (u B ε δ : ℝ), (0 < u ∧ 0 < ε ∧ loss ((Fin h × Fin s) × Fin n) h s B B' * ε ≤ η n) ∧
      Disjoint U A.sites ∧ (((A.frame none).width = fun _ => ρ) ∧ ∀ j, ((A.frame (some j)).width = fun _ => 2 * w) ∧ (A.frame (some j)).unit = u) ∧
      ∃ α : ℕ → Cell G, Tendsto α atTop G.thin ∧ ∀ t, ∃ (X : Input i ((Fin h × Fin s) × Fin n) (Bool × β × Fin (π.d + 1)) π.d δ) (_ : Output X B ε (η n)),
        X.μ = u * (α t).area ∧ (∀ j, A.zone (some (.inl j)) ⊆ X.sites j) ∧ X.rest = U ∪ A.zone none ∪ ⋃ j, A.zone (some (.inr j)) ∧
          ∀ a, IsStar ((X.Y a).map ψ.toHom) A (Y a.1 a.2.1) (α t) (q a.2.2) c (u * (α t).area) := by
    obtain ⟨η0, B, l⟩ := lang n n.2
    obtain ⟨ε, e0, small⟩ := exists_pos_mul_lt η0 (loss ((Fin h × Fin s) × Fin n) h s B B'); obtain ⟨δ, δ0, l⟩ := l ε e0
    obtain ⟨A, off, wA, uA⟩ := Family.exists_fresh k (V := Option ((Fin h × Fin s) × Fin n ⊕ D)) cU (w := fun v _ => v.elim ρ fun _ => 2 * w)
      (by rintro (_ | _) _; exacts [w0.trans_le (le_sup_right.trans root), mul_pos two_pos w0])
    replace off := Set.disjoint_iUnion_right.2 off; replace uA (v) := uA (some v) (some (.inr j)) rfl
    refine ⟨A, _, B, ε, δ, ⟨Frame.unit_pos _, e0, small.le⟩, off, ⟨wA none, fun v => ⟨wA _, uA v⟩⟩, ?_⟩
    obtain ⟨α, lim, H⟩ := exists_seq_forall_of_frequently (Cell.thin_ne_zero.and ((thin_sections (B := A.leaves) (M := fun _ => A.frame none)
      (fun j => ⟨A.mem _, (A.disjoint (Option.some_ne_none j).symm).mono_left (A.subset _)⟩) (A.frame (some (.inr j))).unit_pos.le).and
      (eventually_all.2 fun a : Bool × β × Fin (π.d + 1) => thin_diagram (y a.1 a.2.1).1 le tame (y ..).2.1 (m _ _) (y ..).2.2 cU off (fun _ => wA none ▸ root) (fun _ => wA _) uA
        (Frame.unit_pos _) (lt_add_one _) (hq a.2.2).1 (hq _).2 (fun t => le_of_eq_of_le (by congr 2; ext; simp [Family.width, wA, add_mul]) (vol a.2.2 #t)) c0 δ0))).frequently
    refine ⟨α, lim, fun t => ?_⟩
    obtain ⟨ne, sections, H⟩ := H t; replace ne := Cell.area_pos.2 ne
    obtain ⟨x, far⟩ := sections _ (pow_pos ne (Fintype.card ((Fin h × Fin s) × Fin n ⊕ D) + 1)) _ (cU.union A.countable_sites)
    choose X star spec tame using (H · x (mul_pos (Frame.unit_pos _) ne) far)
    obtain ⟨I, a, b, c, d⟩ := exists_input (e := i) (d := π.d) (δ := δ) (priv := U) (Y := X) ψ (mul_pos (Frame.unit_pos _) ne)
      ((cU.union (A.countable none)).union (Set.countable_iUnion fun j => A.countable (some (.inr j)))) (fun _ m => .inl (.inl m)) (fun _ _ n => x.apart (Sum.inl_injective.ne n))
      (fun j => ⟨(A.countable _).union (x.countable _), .union_right (((off.mono_right (A.zone_subset (some (.inl j)))).union_left
        (A.disjoint (i := none) (by simp))).union_left
        (Set.disjoint_iUnion_left.2 fun i => A.disjoint (i := some (.inr i)) (by simp))) ((far _).mono_left (Set.union_subset (Set.union_subset_union_right _ (A.zone_subset _))
          (Set.iUnion_subset fun _ _ m => .inr (A.zone_subset _ m)))), x.on_sub _, x.rk_sub _, range_iff.1 (ek ▸ x.const (.inl j))⟩)
      (fun a => by have := spec a; rwa [← dim] at this) fun C closed p q a => tame a C closed (by rw [eF]; rintro _ ⟨X, -, rfl⟩ o; exact p X (ψ.on_iff.1 o))
        (by rw [ek]; rintro _ ⟨X, -, rfl⟩ o; exact q X ((ψ.comp i).on_iff.1 o))
    exact ⟨I, (l I).some, a, fun _ => b ▸ Set.subset_union_left, c, fun a => d a ▸ star a⟩
  choose A u B ε δ num off shape α lim X O eμ zone rest star using key
  obtain ⟨Ω₁, _, _, _, e₁, h₁⟩ := exists_common (fun t : _ × ℕ => (O t.1 t.2).flatExt_up) fun _ => ψ
  obtain ⟨Ω₂, _, _, _, e₂, h₂⟩ := exists_common (fun t : _ × ℕ => (O t.1 t.2).flatExt) fun _ => e₁.comp (ψ.comp i)
  obtain ⟨S', e, ee, -, -, fr, -⟩ := S.exists_map (e₂.comp e₁)
  let Q := U ∪ ⋃ n, (A n).sites ∪ ⋃ t, sitesOfOutput (O n t)
  have cQ : Q.Countable := cU.union (Set.countable_iUnion fun n => (A n).countable_sites.union (Set.countable_iUnion fun _ => countable_output _))
  obtain ⟨g, -, far⟩ := exists_perm_disjoint Set.countable_empty cQ cQ (by simp)
  refine ⟨Ω₂, _, _, ‹_›, S', e, (cond · g 1), Q, rfl, e.target_like fr.le, cQ, Set.subset_union_left, by simpa, eventually_atTop.2 ⟨n₀, fun n l => ?_⟩⟩
  obtain ⟨n, rfl⟩ : ∃ m : {n // n₀ ≤ n}, m.1 = n := ⟨⟨n, l⟩, rfl⟩
  have mem (v) := k.subset ((A n).mem v); have ⟨u0, e0, small⟩ := num n
  refine ⟨fun b => (A n).carry e (cond b g 1), u n, B n, ε n, u0, e0, small, fun b => ⟨Set.iUnion_subset fun v => Set.image_mono fun _ m =>
    .inr (Set.mem_iUnion_of_mem n (.inl ((A n).zone_subset v m))), Set.disjoint_iUnion_right.2 fun v => (Set.disjoint_image_iff (Equiv.injective _)).2
      ((off n).mono_right ((A n).zone_subset v)), (e.width_eq (mem _)).trans (shape n).1,
    fun j => ((shape n).2 j).imp (e.width_eq (mem _)).trans (e.unit_eq (mem _)).trans⟩, (lim n).frequently (.of_forall fun t => ?_)⟩
  obtain ⟨τ, c₁⟩ := h₁ (n, t); obtain ⟨ν, c₂⟩ := h₂ (n, t)
  replace c₁ : (e₂.comp τ).comp (O n t).up = e.emb.comp ψ := ee ▸ congr(e₂.comp $c₁)
  replace c₂ : ν.comp (O n t).base = e.emb.comp (ψ.comp i) := ee ▸ c₂
  have sub : sitesOfOutput (O n t) ⊆ Q := fun _ m => .inr (Set.mem_iUnion_of_mem n (.inr (Set.mem_iUnion_of_mem t m)))
  have eq : (e.ground k).const = (e.emb.comp (ψ.comp i)).range := (congrArg (SubField.image e.emb) ek).trans (image_range ..)
  have H := exists_samples (O n t) (χ := e.emb.comp (ψ.comp i)) congr($(c₁).comp i) c₂ e0.le (g := (cond · g 1)) rfl (far.mono sub (Set.image_mono sub))
    (Y := fun b a => (((X n t).Y a).map ψ.toHom).map ((perm (cond b g 1)).toHom.comp e.emb.toHom)) (fun _ _ => by rw [c₁]; rfl) fun _ j => Set.image_mono (zone n t j)
  rw [← eq, eμ] at H; obtain ⟨σ, all, joint⟩ := H
  exact ⟨_, _, _, _, (σ · |>.pick), fun b j => (σ b).comp (b, j, ·), ⟨by rw [eq, ← c₂]; rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨_, trivial, rfl⟩, by
      rintro _ _ _ ⟨X, m, rfl⟩; obtain ⟨X, rfl⟩ := range_iff.1 (eF ▸ m); exact ⟨_, trivial, congr($c₁ X)⟩⟩, ν.rich_range, 
    ⟨rfl, _, _, inferInstance, inferInstance, _, ν, (O n t).flatExt, rfl, c₂⟩,
    fun b => by rw [rest, Set.image_union, Set.image_union, Set.image_iUnion]; rfl, fun b j => ⟨rfl, (all b).trans (Set.image_mono sub),
      fun a => (star n t (b, j, a)).carry e _ _ ((off n).mono_left ((y b j).2.1.frame _)),
      fun a S => ((rank_map ((perm _ : Emb Ω₂ Ω₂).comp e.emb.toEmb) _ S).trans (rank_map ψ.toEmb _ S)).trans_le (eμ n t ▸ (X n t).rank_le _ S)⟩,
    fun _ _ _ _ => joint _ _ (by simp)⟩

end SteinbergForms.ModuleWords
