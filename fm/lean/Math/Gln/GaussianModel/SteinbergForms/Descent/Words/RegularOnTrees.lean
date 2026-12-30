import Gln.GaussianModel.SteinbergForms.Descent.Words.Terms
import Gln.GaussianModel.SteinbergForms.Descent.Words.SecondFactorModules
import Gln.GaussianModel.SteinbergForms.Descent.Words.BundleFormula

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Finset Filter
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {k : S.Ground} {h s N : ℕ}
  {π : LetterRoles (Letter h s)} {B η u : ℝ} {C : Class Ω} {α : Cell G}
set_option linter.unusedSectionVars false

structure SecondFactorBundle.Arm (K : SecondFactorBundle π B η C) (T : Star (Fin h × Fin s) k) (α : Cell G) (u : ℝ) (x : Fin h × Fin s → Ω.Sub Unit) (W : Fin h × Fin s → Set Site) : Prop where
  coins : π.coins = Cube.coins _ _
  mark : K.mark = T.zone none
  far : Disjoint K.priv K.mark
  subset (j : Fin h × Fin s) : T.zone j ∪ W j ⊆ K.priv
  cube : ∃ X : Cube Ω (Fin h × Fin s), K.N = X.mod _ (.all _) ∧ K.unit = (T.frame none).unit * X.unit (.all _) ∧ On T.sitesᶜ X.space ∧ X.rel = T.rel α ∧ X.x = x ∧
    X.μ = u * α.area

theorem SecondFactorBundle.holds_cut (K : SecondFactorBundle π B η C) (c t) : K.Holds (K.N.cut c t) :=
  have a (t) := On.mono (K.on_top t) Set.sdiff_subset; ⟨a t, Class.sup _ (On.mono (K.on_rel t) Set.sdiff_subset) (Class.finsetSup _ fun _ _ => On.inl (a _))⟩

theorem SecondFactorBundle.Arm.excess_cut₂ {K : SecondFactorBundle π B η C} {T : Star _ k} {x W} (a : K.Arm T α u x W) : ∃ m ≥ 0, (T.frame none).unit * m ≤ K.unit ∧
    ∀ ⦃t c⦄, Disjoint t c → c ⊆ Cube.coins _ _ → ∀ ⦃E Z⦄, On K.privᶜ E → On K.privᶜ Z → letI z := Cube.Face.all (Fin h × Fin s)
      exc ((K.N.cut c t).top ⊓ E) ((K.N.cut c t).rel ⊔ Z) = exc E (T.rel α (z.corner t) ⊔ (z.cuts c).sup x ⊔ Z) / (u * α.area) ^ #(z.corner t) * m := by
  obtain ⟨X, e, unit, o, rel, rfl, μ⟩ := a.cube
  have p := X.unit_pos (.all _)
  refine ⟨rk X.space * X.unit (.all _), mul_nonneg (rk_nonneg _) p.le, unit ▸ mul_le_mul_of_nonneg_left (mul_le_of_le_one_left p.le (rk_le_one _)) (Frame.unit_pos _).le,
    fun t c d l E Z oE oZ => ?_⟩
  have top := (K.holds_cut c t).1; rw [e, X.mod_cut _ d l] at top ⊢; rw [← rel, ← μ]
  set z := Cube.Face.all (Fin h × Fin s)
  have i : Indep (X.obj (t.toLeft.map z.e ∪ z.f) (z.corner t) (z.cuts c)).top (X.rel (z.corner t) ⊔ (z.cuts c).sup X.x) := .inf_left
    (.sup_right (rel ▸ On.indep_compl (T.on_rel' ..) o).symm (isProduct_inf.flip.indep_finsetSup fun j _ => X.indep_x j))
    (X.indep fun _ m => X.off_cut (z.cuts_subset d) (disjoint_left.1 (z.apart t) m))
  refine ((excess_mono₃ le_rfl (sup_le_sup_right inf_le_right _)).antisymm' (quotRank_le_of_inf_le ((inf_le_inf_right _ inf_le_left).trans
    (RelationsCompatible.of_indep i (On.indep_compl top oZ))))).trans ?_
  have := X.pos
  rw [inf_comm, quotRank_inf_eq_mul_rk (On.indep_compl top oE).symm (i.sup_right (On.indep_compl top oZ)).symm, Cube.obj, Obj.of_top,
    (X.indep fun j _ => X.off_space j).symm.rk_inf, X.unit_eq z t]; field_simp

variable (T T' : Star (Fin h × Fin s) k) (w : ∀ a, 2 ≤ (T.frame none).width a) (unit : ∀ j : Fin h × Fin s, (T.frame j).unit = u) (u0 : 0 < u)

theorem Family.sup_co (c) (X a : Ω.Sub Unit) : T.rel α c ⊔ X ⊔ (a ⊔ T.co none) = T.rel α c ⊔ a ⊔ X := by have := (T.rel_le_iff (α := α) (s := c) |>.1 le_rfl).1; order

include w unit u0

theorem eventually_thin_regular_on_tree (n : ℕ) (t) (big : h * s < N) (p : 0 < η) : ∀ᶠ α in G.thin, ∀ (x : Sections T.leaves (fun _ => T.frame none) α u (α.area ^ N)) {C} (K : SecondFactorBundle π B η C)
    (X : Tree S t) E v, K.Arm T α u x.sub x.spare → Fintype.card X.V ≤ n → T.frame none ∈ Set.range X.T.frame → Disjoint K.priv X.T.sites →
    On (X.T.sites \ K.mark) E → (T.frame none).space ⊓ E = X.T.space → X.T.unit = (T.frame none).unit * v → ∀ a ∈ X.lattice, letI M := mid E (T.co none)
      K.Off (M a) ∧ K.Steps (M a) v ∧ ∀ b ∈ X.lattice, ∀ t, square (fun x => (K.N t * M x).dim) a b ≤ 0 :=
  (thin_kernels T.root T.leaves (fun _ => ()) (fun _ => w) unit u0 n t (N := N) (by simpa) p).mono fun α key x C K X E v arm card mem far oE eE eu a y => by
    obtain ⟨m, m0, le, cut⟩ := arm.excess_cut₂
    have d := arm.far; have oC := arm.mark ▸ T.on_co none; have r := T.root_sites.trans arm.mark.symm
    obtain ⟨ker, mod⟩ := key x X E card (Set.range_subset_iff.2 fun _ => mem) (fun j => r ▸ (far.union_right d).symm.mono_right (arm.subset j)) (r ▸ oE)
      ((space_eq T.root.tuple).1 ▸ eE) a y
    simp only [Family.attachedRelations_eq_rel] at ker mod; clear key
    have dim {a} (y : a ∈ X.lattice) (t c) (n : Disjoint t c) (l) := have o := (X.of_lattice y).2
      (dim_mid (X := K.N.cut c t) (co := T.co none) ((X.of_lattice y).1.trans (eE ▸ inf_le_right : _ ≤ E)) (by sites) (by sites [(K.holds_cut c t).2])).trans
        (cut n l (by sites) (by sites))
    simp only [Family.sup_co] at dim
    refine ⟨by constructor <;> dsimp only [mid, Obj.of] <;> sites [(X.of_lattice y).2], fun t c j l n b e =>
      ((Cube.Face.all _).kernels ker m0 (dim y) (arm.coins ▸ l) n b e).trans ?_, fun b z t => ?_⟩
    · have := pos_of_mul_pos_right (eu ▸ X.T.unit_pos) (Frame.unit_pos _).le; grw [← le, eu]; linarith
    have e {a} (y) := dim (a := a) y t ∅ (by simp) (by simp)
    simp only [Mod.cut_empty, show (Cube.Face.all _).cuts (∅ : Finset (Letter h s)) = ∅ from rfl] at e
    simp only [square, e y, e z, e (isSublattice_latticeClosure.1 y z), e (isSublattice_latticeClosure.2 y z)]
    linarith [mul_le_mul_of_nonneg_right (mod b z ((Cube.Face.all _).corner t)) m0]

omit w unit u0

theorem Family.comap_subset {V W : Type} (A : Family V k) (e : W → V) (i) : (A.comap e i).sites ⊆ A.sites := Set.iUnion_subset fun _ => A.zone_subset _

variable {T T'} (far : Disjoint T.sites T'.sites)

abbrev bothLeaves := T.leaves.sum T'.leaves (far.mono (Family.comap_subset ..) (Family.comap_subset ..))
abbrev bothRoots := T.root.sum T'.root (far.mono (Family.comap_subset ..) (Family.comap_subset ..))

include w unit u0

set_option maxHeartbeats 800000 in
theorem thin_arms (w' : ∀ a, 2 ≤ (T'.frame none).width a) (unit' : ∀ j : Fin h × Fin s, (T'.frame j).unit = u) (n : ℕ) (t v) (big : 2 * (h * s) < N) (p : 0 < η) :
    ∀ᶠ α in G.thin, ∀ (x : Sections (bothLeaves far) (fun j => (bothRoots far).frame (j.map (fun _ => ()) fun _ => ())) α u (α.area ^ N)) {C} (K K' : SecondFactorBundle π B η C)
      (X : Tree S t) E, K.Arm T α u (x.sub <| .inl ·) (x.spare <| .inl ·) → K'.Arm T' α u (x.sub <| .inr ·) (x.spare <| .inr ·) → Fintype.card X.V ≤ n →
      {T.frame none, T'.frame none} ⊆ Set.range X.T.frame → Disjoint (K.priv ∪ K.mark) (K'.priv ∪ K'.mark) → Disjoint (K.priv ∪ K'.priv) X.T.sites →
      On (X.T.sites \ (K.mark ∪ K'.mark)) E → (T.frame none).space ⊓ (T'.frame none).space ⊓ E = X.T.space → X.T.unit ≤ v → ∀ a ∈ X.lattice,
        letI M := mid E (T.co none ⊔ T'.co none)
        (K.Joins K' (M a) ∧ K'.Joins K (M a)) ∧ ∀ b ∈ X.lattice, ∀ t t', square (fun x => (K.N t * (M x * K'.N t')).dim) a b ≤ 0 := by
  have r0 := (T.frame none).unit_pos; have r1 := (T'.frame none).unit_pos
  obtain ⟨ε, e0, small⟩ := exists_pos_mul_lt (mul_pos p (mul_pos r0 r1)) v
  refine (thin_kernels (bothRoots far) (bothLeaves far) (Sum.map (fun _ => ()) fun _ => ()) (Sum.rec (fun _ => w) fun _ => w') (Sum.rec unit unit') u0 n t (N := N)
    (by simp; omega) e0).mono fun α key x C K K' X E arm arm' card mem d₁ d₂ oE eE eu a y => ?_
  obtain ⟨m, m0, le, cut⟩ := arm.excess_cut₂; obtain ⟨m', m1, le', cut'⟩ := arm'.excess_cut₂
  have d := arm.far; have oC := arm.mark ▸ T.on_co none; have d' := arm'.far; have oC' := arm'.mark ▸ T'.on_co none
  have r : (bothRoots far).sites = K.mark ∪ K'.mark := Set.iUnion_sum.trans (congrArg₂ _ (T.root_sites.trans arm.mark.symm) (T'.root_sites.trans arm'.mark.symm))
  obtain ⟨ker, mod⟩ := key x X E card (Set.range_subset_iff.2 (Sum.rec (fun _ => mem (.inl rfl)) fun _ => mem (.inr rfl)))
    (r ▸ Sum.rec (fun j => .mono_right (arm.subset j) (by sites)) fun j => .mono_right (arm'.subset j) (by sites)) (r ▸ oE) (.trans (congrArg (· ⊓ E) (le_antisymm (le_inf (inf_le (mem_univ (Sum.inl ())))
      (inf_le (mem_univ (Sum.inr ())))) (Finset.le_inf (Sum.rec (fun _ _ => inf_le_left) fun _ _ => inf_le_right)))) eE) a y
  clear key
  let z := Cube.Face.all (Fin h × Fin s)
  let g (a s) (c : Finset _) := exc E (leafRelations (bothRoots far) (bothLeaves far) (Sum.map (fun _ => ()) fun _ => ()) α s ⊔ a ⊔ c.sup x.sub) / (u * α.area) ^ #s
  have dim {a} (y : a ∈ X.lattice) {t c t' c'} (n : Disjoint t c) (l : c ⊆ Cube.coins _ _) (n' : Disjoint t' c') (l' : c' ⊆ Cube.coins _ _) :
      (K.N.cut c t * (mid E (T.co none ⊔ T'.co none) a * K'.N.cut c' t')).dim = g a ((z.corner t).disjSum (z.corner t')) ((z.cuts c).disjSum (z.cuts c')) * (m * m') := by
    have ⟨le, o⟩ := X.of_lattice y; have ⟨o₁, o₂⟩ := K.holds_cut c t; have ⟨o₃, o₄⟩ := K'.holds_cut c' t'
    have o₅ : On (K.priv ∪ K.mark) (T.rel α (z.corner t) ⊔ (z.cuts c).sup (x.sub <| .inl ·)) := Class.sup _ (T.on_rel α (arm.mark ▸ Set.subset_union_right)
      fun j _ _ m => .inl (arm.subset j (.inl m))) (Class.finsetSup _ fun j _ => On.inl (On.mono (x.on_sub (.inl j)) (arm.subset j)))
    rw [dim_mid₂ (le.trans (eE ▸ inf_le_right)) (by sites) (by sites) ⟨show Indep _ _ by sites, show Indep _ _ by sites⟩ (by sites) (by sites), cut n l (by sites) (by sites),
      sup_left_comm, cut' n' l' (by sites) (Class.sup _ (On.compl o₅ (by sites)) (by sites))]
    simp only [g, card_disjSum, pow_add, div_mul_eq_mul_div, div_div]; rw [mul_assoc, mul_comm m', mul_comm (_ ^ _)]; congr 3
    refine eq_of_forall_ge_iff fun Y => ?_
    simp only [_root_.sup_le_iff, Family.rel_le_iff, leafRelations, Finset.sup_le_iff, Sum.forall, inl_mem_disjSum, inr_mem_disjSum, forall₂_and]
    exact ⟨fun ⟨⟨⟨a, b, c⟩, d⟩, ⟨⟨a', b', c'⟩, d'⟩, e, _⟩ => ⟨⟨⟨⟨⟨b', b⟩, c', c⟩, fun _ _ => a', fun _ _ => a⟩, e⟩, d', d⟩,
      fun ⟨⟨⟨⟨⟨b', b⟩, c', c⟩, a', a⟩, e⟩, d', d⟩ => have a := a () (mem_univ _); have a' := a' () (mem_univ _); ⟨⟨⟨a, b, c⟩, d⟩, ⟨⟨a', b', c'⟩, d'⟩, e, a', a⟩⟩
  have fin : ε * X.T.unit * (m * m') ≤ η * (K.unit * K'.unit) := by have := K.unit_pos; grw [eu, mul_comm ε, small, ← le', ← le]; linarith
  have o := (X.of_lattice y).2; change Kernels (g a) _ at ker
  refine ⟨⟨⟨d₁, by constructor <;> dsimp only [mid, Obj.of] <;> sites, fun {t' c'} l' n' t c j l n b e => (z.kernels (g := fun s c => g a (s.disjSum (z.corner t')) (c.disjSum (z.cuts c')))
      (fun s c j l n => ?_) (mul_nonneg m0 m1) (fun t c n l => dim y n l n' (arm.coins ▸ subset_union_right.trans l')) (arm.coins ▸ l) n b e).trans fin⟩,
    d₁.symm, by constructor <;> dsimp only [mid, Obj.of] <;> sites, fun {t' c'} l' n' t c j l n b e => (z.kernels (g := fun s c => g a ((z.corner t').disjSum s) ((z.cuts c').disjSum c))
      (f := fun t c => (K'.N.cut c t * (mid E (T.co none ⊔ T'.co none) a * K.N.cut c' t')).dim) (fun s c j l n => ?_) (mul_nonneg m0 m1)
      (fun t c n l => .trans ?_ (dim y n' (arm.coins ▸ subset_union_right.trans l') n l)) (arm.coins ▸ l) n b e).trans (mul_comm K.unit _ ▸ fin)⟩, fun b e t t' => ?_⟩
  · convert ker (disjSum_mono l (z.cuts_subset n')) (k := .inl j) (by simpa) using 1; simp only [kernel]; congr 3 <;> ext (_ | _) <;> simp
  · convert ker (disjSum_mono (z.cuts_subset n') l) (k := .inr j) (by simpa) using 1; simp only [kernel]; congr 3 <;> ext (_ | _) <;> simp
  · have ⟨o₁, o₂⟩ := K.holds_cut c' t'; have ⟨o₃, o₄⟩ := K'.holds_cut c t
    iterate 2 rw [dim_mid₂ ((X.of_lattice y).1.trans (eE ▸ inf_le_right)) (by sites) (by sites) ⟨show Indep _ _ by sites, show Indep _ _ by sites⟩ (by sites) (by sites)]
    rw [inf_left_comm, sup_left_comm]
  have k {a} (y) := dim (a := a) y (disjoint_empty_right t) (by simp) (disjoint_empty_right t') (by simp)
  simp only [Mod.cut_empty, show (z.cuts (∅ : Finset (Letter h s))).disjSum (z.cuts (∅ : Finset (Letter h s))) = ∅ from rfl] at k
  simp only [square, k y, k e, k (isSublattice_latticeClosure.1 y e), k (isSublattice_latticeClosure.2 y e), g]
  linarith [mul_le_mul_of_nonneg_right (mod b e ((z.corner t).disjSum (z.corner t'))) (mul_nonneg m0 m1)]

end SteinbergForms.ModuleWords
