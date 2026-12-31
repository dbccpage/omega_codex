import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.StableRank
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.ExactLeaves
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.TwoRootBound.RootRelations
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.Volume

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter Topology Numbers

open Flat hiding TestSheafData

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  (𝓕 : Family v.variety) (L L' : ℕ → Sys Ω) (q : ℝ) (𝓛 : LeafFamily v) (β : Profile G) (𝒯 : Set (ℕ → Frame Ω G P))

structure Dual : Prop where
  filter : 𝓕.𝒰 = hyperfilter ℕ
  one_le (n) : 1 ≤ 𝓕.unit n
  inverse : 𝓕.Inverse L L'
  undoes {φ} : IsThin S φ → Undoes 𝓕 φ L L'
  dim (a b : ℕ) : 𝓕.dim (L ^ a * L' ^ b) = square q a b

structure Grove (Q : ℕ → Set Site) (r : ℕ → ℕ → ℕ → Root Ω G P) : Prop where
  hung (a b) : IsBoundedRootSequence v 𝓕.unit Q (r a b)
  grown (a b) : Grown 𝓕 (L ^ a * L' ^ b) (r a b)
  size (a b : ℕ) : ∀ᶠ n in hyperfilter ℕ, exc (r a b n).source (r a b n).null ≤ (1 + (2 + 2 * (a + b : ℝ)) ^ 2) * (r a b n).unit
  flat {a b h} {T : ℕ → ℕ → Frame Ω G P} : Deep depth a b → (∀ c ≤ h, (T · c) ∈ 𝒯) → IsFlat 𝓛 h 𝓕.unit β T (r a b)
  counts {T} : T ∈ 𝒯 → Counts 𝓛 𝓕.unit β T Q depth q r

variable {𝓕 L L' q β 𝒯}

theorem units_dual {y : v.variety.Cl} (prim : v.H ⬝ y = 0) (L : Variety.Approx ((2 : ℝ)⁻¹ • v.H + y)) (L' : Variety.Approx ((2 : ℝ)⁻¹ • v.H - y)) :
    ∀ᶠ u in units v, ∀ 𝓕 : Family v.variety, 𝓕.unit = u → 𝓕.𝒰 = hyperfilter ℕ → Dual 𝓕 (L.bundle u) (L'.bundle u) (y ⬝ y) := by
  have nef {ξ : v.variety.Cl} (L : Variety.Approx ξ) (a : ℕ) : Variety.Nef ((a : ℝ) • ξ) :=
    .smul (mem_closure_of_tendsto L.tendsto (.of_forall fun n => ⟨_, _, (L.pos n).le, rfl⟩)) a.cast_nonneg
  have pos (a b) := let n := (nef L a).add (nef L' b); n.dot_nonneg n
  filter_upwards [units_inverse L.isBundle L'.isBundle (by module), units_undoes L.isBundle L'.isBundle (by module),
    units_le_hull (fun s => (L.isBundle.pow s.unpair.1).mul (L'.isBundle.pow s.unpair.2)) fun _ => pos _ _,
    units_le v ((eventually_ge_atTop 1).and ((eventually_tendsto_cls L).and (eventually_tendsto_cls L')))]
  rintro _ i u full ⟨one, t, t'⟩ 𝓕 rfl e
  have f := L.isBundle.finite 𝓕.unit; have f' := L'.isBundle.finite 𝓕.unit
  refine ⟨e, one, i 𝓕 rfl e, u 𝓕 rfl e _, fun a b => (dim_eq_of_le (X := _ ^ a * _ ^ b) (fun n => ((f n).pow a).mul ((f' n).pow b))
    ((((t.const_smul _).add (t'.const_smul _)).mono_left 𝓕.le_atTop).congr fun n => ?_) (pos a b) (by simpa only [Nat.unpair_pair] using full 𝓕 rfl (a.pair b))).trans ?_⟩
  · simp only [Pi.mul_apply, Pi.pow_apply, Variety.cls_mul ((f n).pow a) ((f' n).pow b), Variety.cls_pow (f n), Variety.cls_pow (f' n)]; module
  simp [square, dot_comm y v.H, prim]; ring

theorem Numbers.Deep.exists_eq {M : Type*} [CommMonoid M] {d a b : ℕ} (h : Deep d a b) (x y : M) :
    ∃ i j k, d * (i + j) ≤ k ∧ x ^ a * y ^ b = x ^ i * y ^ j * (x * y) ^ k := by
  rcases le_total a b with l | l <;> obtain ⟨c, rfl⟩ := exists_add_of_le l
  exacts [⟨0, c, a, by linarith [h.2], by simp only [pow_add, mul_pow, pow_zero]; ac_rfl⟩,
    ⟨c, 0, b, by linarith [h.1], by simp only [pow_add, mul_pow, pow_zero]; ac_rfl⟩]

section

variable {𝓛} {R T : ℕ → Frame Ω G P} {φ γ : ℕ → Profile G} {Q : ℕ → Set Site} {s : IsStem 𝓕 R γ} {r : ℕ → ℕ → ℕ → Root Ω G P}

theorem Flat.Rooted.isBoundedRootSequence_root {Y p} (r : Rooted s Y p) (e : 𝓕.𝒰 = hyperfilter ℕ) (c : ∀ n, (Q n).Countable) (l : ∀ n, (r.root n).sites ⊆ Q n) : Modules.IsBoundedRootSequence v 𝓕.unit Q r.root :=
  ⟨c, fun n => ⟨s.mem n, l n, Set.subset_union_left.trans (l n), (s.copy.mul r.copy).const n, r.relations.const n,
    On.mono ((s.copy.mul r.copy).on_source n) (l n), On.mono (r.on_null n) (l n), r.unit_pos n⟩, s.width, e ▸ r.size⟩

variable [IsAddTorsionFree Ω.M] (D : Dual 𝓕 L L' q) (c : Cells S φ γ)

include D c

omit [IsAddTorsionFree Ω.M] in
variable (𝓛 s) in
theorem Dual.exists_measures_pow_mul_pow {β : ℕ → Profile G} {Z : ℕ → Set Site} (z : ∀ n, (Z n).Countable) (new : ∀ n, Disjoint (Z n) (R n).sites) (mem : ∀ n, T n ∈ v.frames)
    (sub : ∀ n, (T n).sites ⊆ Z n) (fits : ∀ n, S.Fits (R n) (β n) ∧ S.Fits (T n) (β n)) (k : ℕ) : ∃ b : ThinBranchSequence 𝓛 𝓕.unit, (∀ n, Disjoint (Z n) (b.b n).sites) ∧
      Tendsto (fun n => (∑ j, (((b.b n).leaf j).frame (b.k j)).width) / 𝓕.unit n) 𝓕.𝒰 (𝓝 k) ∧ s.Measures T β (L ^ k * L' ^ k) fun n => (b.b n).toRoot b.k := by
  have z (n) := (z n).union (R n).countable
  obtain ⟨B, fresh, block⟩ := exists_blocks 𝓕 𝓛 z k
  obtain ⟨b, on, width, m⟩ := s.exists_measures_leafSequenceProduct c D.filter z (fun _ => Set.subset_union_right) fresh 1 mem (fun n => (new n).symm.mono_right (sub n))
    (fun n => (sub n).trans Set.subset_union_left) fits
  refine ⟨b, fun n => ((new n).union_right (disjoint_compl_right.mono_left Set.subset_union_left)).mono_right (on n),
    by simpa [(block _).start, (block _).step] using width, fun X => ?_⟩
  have e := Family.Equivalent.prod (s := .univ) (fun j _ => (block j).equivalent c.leaf (D.undoes c.leaf) 1 le_rfl) fun j _ => (B j).mild 1 c.leaf
  simp only [pow_one, Fin.prod_const, mul_pow] at e
  simpa only [fresh.sys_leafProduct, Pi.one_apply, Sheaf.count_congr (X.tempered s le_rfl) e] using m X

theorem Dual.isCount {β} {X : Flat.TestSheafData 𝓕 0 R β} (x : X.Nets 𝓛 0) : IsCount depth q fun a b => (X.sheaf s 0).count 𝓕 (X.unit s) (L ^ a * L' ^ b) := by
  refine Flat.isCount (𝓛 := 𝓛) D.filter c.leaf D.inverse (D.undoes c.leaf) D.dim (X.tempered s le_rfl)
    (fun o => (X.equivalent s o).trans ((D.undoes c.root).equivalent s.mem (.of_forall s.width)).symm) fun a b h => ?_
  obtain ⟨_, _, _, l, e⟩ := h.exists_eq L L'
  simpa only [one_mul, e] using (x.leafy s c D.filter le_rfl).cone c.leaf (D.undoes c.leaf) .one D.filter l (X.tempered s le_rfl)

theorem Dual.counts (hung : ∀ a b, IsBoundedRootSequence v 𝓕.unit Q (r a b)) (flat : ∀ a b, Deep depth a b → IsFlat 𝓛 𝓛.h 𝓕.unit β (fun n _ => T n) (r a b))
    (sub : ∀ n, (R n).sites ⊆ Q n) (fits : ∀ n, S.Fits (R n) (𝓕.unit n • β) ∧ S.Fits (T n) (𝓕.unit n • β))
    (m : ∀ a b, s.Measures T (𝓕.unit · • β) (L ^ a * L' ^ b) (r a b)) {b : ℕ → ThinBranchSequence 𝓛 𝓕.unit} (on : ∀ k n, ((b k).b n).sites ⊆ Q n)
    (width : ∀ k : ℕ, Tendsto (fun n => (∑ j, ((((b k).b n).leaf j).frame ((b k).k j)).width) / 𝓕.unit n) 𝓕.𝒰 (𝓝 k))
    (m' : ∀ k, s.Measures T (𝓕.unit · • β) (L ^ k * L' ^ k) fun n => ((b k).b n).toRoot (b k).k) : Counts 𝓛 𝓕.unit β T Q depth q r := by
  have H {X κ} (x : NetsExactOnTests 𝓕.unit 𝓛 β T X κ) (d : ∀ n, Disjoint (Q n) (X n).sites) : ∃ H : Flat.TestSheafData 𝓕 0 R (𝓕.unit · • β), H.test = X ∧ H.κ = κ :=
    ⟨⟨X, κ, fun n => (d n).symm.mono_right (sub n), (fits · |>.1), fun n l => by simpa only [Nat.le_zero.1 l, x.frame] using (fits n).2, x.pos,
      fun l => by simpa only [Nat.le_zero.1 l, x.frame, D.filter] using x.size⟩, rfl, rfl⟩
  have lim (a b X e) (d : ∀ n, Disjoint (Q n) _) := m a b X e fun n => (d n).mono_left ((hung a b).lies n).subset
  refine ⟨hung, flat _ _, fun x d => ?_, fun k => ⟨b k, on k, fun ε e => ?_, fun _ _ x d => ?_⟩⟩ <;> rw [← D.filter]
  · obtain ⟨X, rfl, rfl⟩ := H x d
    exact ⟨_, D.isCount (s := s) (𝓛 := 𝓛) (X := X) c fun _ _ t o k j => by rw [D.filter]; simpa only [TestSheafData.frame, x.frame, Nearly] using x.leaf t o k j,
      fun a b _ => lim a b X (funext x.frame) d⟩
  · exact ((width k).eventually_le_const (lt_add_of_pos_right _ e)).mono fun n => (div_le_iff₀ (𝓕.unit_pos n)).1
  obtain ⟨X, rfl, rfl⟩ := H x d
  simpa only [sub_self] using (lim k k X (funext x.frame) d).sub (m' k X (funext x.frame) fun n => (d n).mono_left (on k n))

end

theorem Dual.exists_grove [IsAddTorsionFree Ω.M] (D : Dual 𝓕 L L' q) (cell : IsCell S β) (few : 𝒯.Countable) {Z : ℕ → Set Site} (z : ∀ n, (Z n).Countable)
    (mem : ∀ T ∈ 𝒯, ∀ n, T n ∈ v.frames) (wide : ∀ T ∈ 𝒯, ∀ n, 𝓕.unit n ≤ (T n).width) (sub : ∀ T ∈ 𝒯, ∀ n, (T n).sites ⊆ Z n) :
    ∃ Q r, (∀ n, Disjoint (Z n) (Q n)) ∧ Grove 𝓕 L L' q 𝓛 β 𝒯 Q r := by
  have := few.to_subtype
  obtain ⟨φ, c⟩ := (eventually_eventually_cells S).exists
  obtain ⟨γ, c⟩ := c.exists
  obtain ⟨R, -, -, new, w⟩ := exists_leafSequence_disjoint_sites 𝓕 𝓛 z D.one_le (a := 1) (by simp [(𝓕.unit_pos _).ne'])
  have s : IsStem 𝓕 (R.frame 0) γ := ⟨fun _ => Leaf.mem .., (w · |>.1), D.one_le, c.root⟩
  replace new (n) : Disjoint (Z n) (R.frame 0 n).sites := (new n).symm.mono_right (Leaf.sites_le ..)
  have z' (n) := (z n).union (R.frame 0 n).countable
  have u := D.undoes c.leaf
  have mild (a b) := (u.left.pow a).mul (u.right.pow b)
  have apart (T : 𝒯) (n) := (new n).symm.mono_right (sub T T.2 n)
  have fits (T : 𝒯) (n) := And.intro (fits_cell cell (v.subset (s.mem n)) (𝓕.unit_pos n).le (s.width n).ge)
    (fits_cell cell (v.subset (mem T T.2 n)) (𝓕.unit_pos n).le (wide T T.2 n))
  choose p r fills off using fun a b => s.exists_rooted 𝓛 (mild a b) (fun n => ((D.inverse.left n).pow a).mul ((D.inverse.right n).pow b)) z'
    (fun _ => Set.subset_union_right) <| (s.eventually_grown (mild a b).over).and <|
    eventually_countable_forall.2 fun T : 𝒯 => s.eventually_fills (mild a b).over (mem T T.2) (apart T) (fits T)
  have f (a b) (T : 𝒯) := (fills a b).2 T (r a b) fun n => ((off a b).disjoint n).mono_left ((sub T T.2 n).trans Set.subset_union_left)
  choose b on width m using fun k (T : 𝒯) => D.exists_measures_pow_mul_pow 𝓛 s c z new (mem T T.2) (sub T T.2) (fits T) k
  let Q (n) := (⋃ (a) (b), ((r a b).root n).sites) ∪ ⋃ (k) (T), ((b k T).b n).sites
  have root (a b n) : ((r a b).root n).sites ⊆ Q n := fun _ m => .inl (Set.mem_iUnion₂_of_mem b m)
  have bush (k T n) : ((b k T).b n).sites ⊆ Q n := fun _ m => .inr (Set.mem_iUnion₂_of_mem T m)
  have hung (a c) := (r a c).isBoundedRootSequence_root D.filter (fun n => (Set.countable_iUnion fun a => Set.countable_iUnion fun b => show ((r a b).root n).sites.Countable from
    (s.copy.mul (r a b).copy).countable n).union
    (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => (Frame.countable _).union (Set.countable_iUnion fun _ => Leaf.countable _))) (root a c)
  have flat {a b h} {T : ℕ → ℕ → Frame Ω G P} (d : Deep depth a b) (m : ∀ c ≤ h, (T · c) ∈ 𝒯) : IsFlat 𝓛 h 𝓕.unit β T (r a b).root :=
    let ⟨_, _, _, l, e⟩ := d.exists_eq L L'
    (r a b).isFlat u 𝓛 c D.filter e l cell (fun c l => wide _ (m c l)) fun c l => f a b ⟨_, m c l⟩
  refine ⟨Q, fun a b => (r a b).root, fun n => ?_, hung, fun a b => (fills a b).1 _, fun a b => D.filter ▸ (r a b).size_le u c.leaf rfl, flat, fun {T} t => ?_⟩
  · simp only [Q, Set.disjoint_union_right, Set.disjoint_iUnion_right]
    exact ⟨fun a b => (new n).union_right (((off a b).disjoint n).mono_left Set.subset_union_left),
      (on · · n)⟩
  refine D.counts (s := s) c hung (fun _ _ d => flat d fun _ _ => t) (fun n => ((hung 0 0).lies n).sites_le) (fits ⟨T, t⟩) (fun a b => ?_) (bush · ⟨T, t⟩)
    (width · ⟨T, t⟩) (m · ⟨T, t⟩)
  exact (r a b).measures (M := (r a b).null) (f a b ⟨T, t⟩) (fun _ => le_rfl) fun _ _ _ => inf_le_right

end SteinbergRankThree.Picard.Modules
