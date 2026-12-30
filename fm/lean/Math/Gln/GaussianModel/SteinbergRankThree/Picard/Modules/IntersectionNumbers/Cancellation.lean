import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Cancellation.Factors
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.TwoFactors

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {ι Λ : Type}
  {W : Windows v ι Λ} {𝓛 : LeafFamily v} {β : Profile G} {D : Finset Λ} {u : ℕ → ℝ} {a : Λ} {i j : ι}

variable (S) in
def HasSmallGraphs (U : Set G) (θ : ℝ) : Prop := ∀ ⦃T T' s X⦄, T ∈ S.frames → T' ∈ S.frames → Disjoint T.sites T'.sites → 0 < s → s ≤ T.width → s ≤ T'.width →
  IsGraph T T' s U θ X → X ≠ ⊥

variable (S) in
theorem exists_nhds_hasSmallGraphs (g : G) : ∃ N ∈ 𝓝 g, ∀ᶠ θ in 𝓝 0, ∀ U ⊆ N, HasSmallGraphs S U θ := by
  obtain ⟨T, m, -⟩ := S.exists_frame one_pos
  obtain ⟨α, f, z⟩ := ((S.thin_fits m).and thin_ne_zero).exists
  obtain ⟨c, p⟩ : ∃ g, 0 < α g := by contrapose! z; exact Divisor.ext fun g => (z g).antisymm (α.nonneg g)
  have e : ∀ᶠ t in 𝓝 (0 : ℝ), S.bound * (t * α.peak) < 1 ∧ 9 * (t ^ 2 * α.area) < 1 := by
    refine .and ?_ ?_ <;> exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
  obtain ⟨t, pos, peak, area⟩ := e.exists_gt
  let ψ := (g * c⁻¹) • t • α
  have lt : 0 < ψ g := by simpa [ψ, pos.le] using mul_pos pos p
  refine ⟨{h | ψ g / 2 ≤ ψ h}, (ψ.continuous.tendsto g).eventually_const_le (half_lt_self lt), (eventually_lt_nhds (half_pos lt)).mono ?_⟩
  intro θ l U sub T T' s X m m' d p w w' x
  refine ne_bot_of_le_ne_bot ?_ (x.ge (ψ := ψ) fun h k => l.trans_le (closure_minimal sub (isClosed_le continuous_const ψ.continuous) k))
  rw [show s • ψ = (g * c⁻¹) • s • t • α from rfl, ← Frame.D_translate_right]
  exact D_ne_bot m (S.translate_mem m' _) d p w w' ((Divisor.tsupport_smul_subset ..).trans f.small) (by simpa [pos.le] using peak.le) (by simpa [pos.le])

@[simps] def Sheaves.test (M : Sheaves v ι Λ) (a : Λ) (i : ι) : Test v 0 :=
  { Test.zero (h := 0) (fun _ => M.frame a i) M.sites M.countable (fun _ => M.mem a i) fun _ => M.sites_le a i with
    frame _ := M.frame a i
    sites := M.sites
    space _ := (M.frame a i).space
    coef _ := ⊤
    rel _ := ⊥
    const_space _ := v.const_space (M.mem a i)
    const_coef _ := Class.top _
    on_space _ := On.mono (Frame.on_space _) (M.sites_le a i)
    on_coef _ := Class.top _
    le := by simp
    op_coef _ _ := le_top
    acts := ⟨nofun, nofun⟩ }

variable (W β D u a i j) in
structure Windows.Factors : Prop where
  one_le (n) : 1 ≤ u n
  large : Tendsto u (hyperfilter ℕ) atTop
  cell : IsCell S β
  mem : a ∈ D
  ne : i ≠ j
  left : W.width a i ≤ 2
  right : W.width a j ≤ 2

namespace Windows.Factors

variable (f : W.Factors β D u a i j)

include f

theorem symm : W.Factors β D u a j i := { f with ne := f.ne.symm, left := f.right, right := f.left }

theorem sized (n) : Sized v (u n) 2 ((W.sheaves D (u n)).frame a i) := by
  refine ⟨Sheaves.mem .., ?_, ?_⟩ <;> rw [W.width_eq i (f.one_le n) f.mem] <;> nlinarith [f.one_le n, f.left, W.one_le a i]

@[simps] def pair : Pair v u β where
  T n := (W.sheaves D (u n)).frame a i
  T' n := (W.sheaves D (u n)).frame a j
  R n := (W.sheaves D (u n)).sites
  __ := f
  sized := f.sized
  sized' := f.symm.sized
  countable _ := Sheaves.countable _
  le _ := Sheaves.sites_le _ _ _
  le' _ := Sheaves.sites_le _ _ _
  disjoint _ := Sheaves.disjoint _ a f.ne

theorem leafy [DecidableEq ι] {X} (x : HasExactLeafNetsOn 𝓛 β u (fun n => W.sheaves D (u n)) a {i, j} X) (c : ∀ n, v.const (X n)) (o : ∀ n, On (f.pair.R n) (X n))
    (l : ∀ n, X n ≤ f.pair.whole n) : f.pair.HasExactLeafNets 𝓛 X ∧ f.pair.swap.HasExactLeafNets 𝓛 X := by
  have k {i j} (f : W.Factors β D u a i j) (x : HasExactLeafNetsOn 𝓛 β u (fun n => W.sheaves D (u n)) a {i, j} X) (l) : f.pair.HasExactLeafNets 𝓛 X := ⟨c, o, l, fun B B' d k => by
    obtain ⟨C, rfl, rfl⟩ : ∃ C : ι → ThinBranchSequence 𝓛 u, C i = B ∧ C j = B' := ⟨fun l => if l = i then B else B', by simp [f.ne.symm]⟩
    simpa [f.ne] using x C (fun n => by simpa using And.intro (d.left n) (d.right n)) (fun n => by simp [d.roots n, (d.roots n).symm]) i (by simp) _ rfl k⟩
  exact ⟨k f x l, k f.symm (Finset.pair_comm i j ▸ x) fun n => (l n).trans (inf_comm ..).le⟩

end Windows.Factors

namespace Windows.HasExactLeafNets

variable [IsRich Ω] [Fintype ι] [DecidableEq ι] (x : W.HasExactLeafNets 𝓛)

include x

theorem eventually_sheaves_exact_on_tests : ∀ᶠ β in thin G, ∀ a ∈ W.good, ∀ᶠ D in atTop, ∀ u : ℕ → ℝ, (∀ n, 1 ≤ u n) → Tendsto u (hyperfilter ℕ) atTop → IsCell S β → ∀ i,
    NetsExactOnTests u 𝓛 β (fun n => (W.sheaves D (u n)).frame a i) (fun n => (W.sheaves D (u n)).test a i)
      fun n => β.area * (((W.sheaves D (u n)).frame a i).unit * u n ^ 2) := by
  refine x.frames.mono fun β x a m => ?_
  filter_upwards [x a m, eventually_ge_atTop {a}] with D x m u l top cell i
  have := Divisor.area_pos.2 cell.ne_zero
  have p (n) := mul_pos this (mul_pos ((W.sheaves D (u n)).frame a i).unit_pos (pow_pos (one_pos.trans_le (l n)) 2))
  refine ⟨fun _ => rfl, p, ⟨W.width a i ^ 2 / β.area, .of_forall fun n => le_of_eq ?_⟩, fun {I b} t d k j ε e => ?_⟩
  · simp [Frame.rk_space, W.width_eq i (l n) (Finset.singleton_subset_iff.1 m)]; field
  · exact (x l top {i} (fun _ => ⟨I, b, t, k⟩) (fun n _ _ => (d n).symm) (by simp) i (by simp) _ rfl j).mono fun n y =>
      y.of_eq (mul_pos e (mul_pos (p n) (b n).unit_pos)).le (fun _ _ => rfl) (by simp) (by simp)

theorem whole_pair : ∀ᶠ β in thin G, ∀ a ∈ W.good, ∀ᶠ D in atTop, ∀ {u i j} (f : W.Factors β D u a i j),
    f.pair.HasExactLeafNets 𝓛 f.pair.whole ∧ f.pair.swap.HasExactLeafNets 𝓛 f.pair.whole :=
  x.frames.mono fun β x a m => (x a m).mono fun D x u i j f => f.leafy (by simpa using! x f.one_le f.large {i, j})
    (fun _ => Class.inf _ (v.const_space (Sheaves.mem ..)) (v.const_space (Sheaves.mem ..)))
    (fun n => Class.inf _ (On.mono (Frame.on_space _) (f.pair.le n)) (On.mono (Frame.on_space _) (f.pair.le' n))) fun _ => le_rfl

theorem matching : ∀ᶠ β in thin G, ∀ a ∈ W.good, ∀ {κ : Type} {e : κ ⊕ κ ≃ ι} {U θ}, W.IsMatching e U θ a → (∀ k, HasSmallGraphs S (U k) (θ k)) →
    ∀ᶠ D in atTop, ∀ {u}, Tendsto u (hyperfilter ℕ) atTop → ∀ (f : ∀ k, W.Factors β D u a (e (.inl k)) (e (.inr k))), ∃ X : κ → ℕ → Ω.Sub Unit,
      (∀ k, (f k).pair.HasExactLeafNets 𝓛 (X k) ∧ (f k).pair.swap.HasExactLeafNets 𝓛 (X k)) ∧ ∀ᶠ n in hyperfilter ℕ,
        (W.sheaves D (u n)).space a = ⨅ k, X k n ∧ ∀ k, IsGraph ((f k).pair.T n) ((f k).pair.T' n) (u n) (U k) (θ k) (X k n) := by
  classical
  refine x.leafyOn.mono fun β x a m κ e U θ y slim => ?_
  have := Finite.of_injective _ (e.injective.comp Sum.inl_injective); have := Fintype.ofFinite κ
  filter_upwards [x a m, y] with D x y u top f
  let R (n k) := ((f k).pair.T n).sites ∪ ((f k).pair.T' n).sites
  let Good (n) (X : κ → Ω.Sub Unit) := (W.sheaves D (u n)).space a = ⨅ k, X k ∧ ∀ k, IsGraph ((f k).pair.T n) ((f k).pair.T' n) (u n) (U k) (θ k) (X k)
  have split {n X} (g : Good n X) (k) : ∃ Y ≠ ⊥, (W.sheaves D (u n)).space a = X k ⊓ Y ∧
      On (⋃ i ∈ ({e (.inl k), e (.inr k)} : Finset ι), ((W.sheaves D (u n)).frame a i).sites) (X k) ∧
      On (⋃ i ∉ ({e (.inl k), e (.inr k)} : Finset ι), ((W.sheaves D (u n)).frame a i).sites) Y := by
    refine ⟨_, finsetInf_ne_bot (R := R n) (fun i j ne => ?_) (fun k => (g.2 k).on) (fun k => slim k (v.subset (Sheaves.mem ..)) (v.subset (Sheaves.mem ..))
      ((f k).pair.disjoint n) (one_pos.trans_le ((f k).one_le n)) ((f k).sized n).lo ((f k).symm.sized n).lo (g.2 k)) {k}ᶜ,
        by simpa [g.1, Finset.inf_eq_iInf] using iInf_split_single X k, by simpa using (g.2 k).on, Class.finsetInf _ fun j m => On.mono (g.2 j).on ?_⟩
    · have d {i j} := @(W.sheaves D (u n)).disjoint a i j
      simp [R, d, ne]
    · rintro s (h | h) <;> exact Set.mem_iUnion₂.2 ⟨_, by simpa using m, h⟩
  have ex (n) : ∃ X, X = ⊥ ∧ ¬Exists (Good n) ∨ Good n X := by by_cases h : Exists (Good n); exacts [h.imp fun _ => .inr, ⟨_, .inl ⟨rfl, h⟩⟩]
  choose X h using ex
  have good := (top.eventually y).mono fun n y => (h n).resolve_left (·.2 y)
  have facts (k n) : v.const (X n k) ∧ On ((f k).pair.R n) (X n k) ∧ X n k ≤ (f k).pair.whole n := by
    obtain ⟨z, -⟩ | g := h n
    · simp [z]
    obtain ⟨Y, ne, eq, o, o'⟩ := split g k
    have ind {X : Ω.Sub Unit} (o : On (R n k) X) : Indep X Y := On.indep o o' <| Set.disjoint_iUnion₂_right.2 fun i m =>
      (Sheaves.disjoint _ a (by grind)).union_left (Sheaves.disjoint _ a (by grind))
    exact ⟨mem_of_inf_mem (eq ▸ Sheaves.const ..) (ind (g.2 k).on) ne, On.mono (g.2 k).on (Set.union_subset ((f k).pair.le n) ((f k).pair.le' n)),
      (inf_pow_le_iff (ind (g.2 k).on) (ind (Class.inf _ (On.inl (Frame.on_space _)) (On.inr (Frame.on_space _)))) ne).1 <| by
        rw [pow_unit, ← eq]; exact le_inf (Sheaves.le _ _ _) (Sheaves.le _ _ _)⟩
  exact ⟨fun k n => X n k, fun k => (f k).leafy ((x top).cancel (f k).cell.ne_zero (fun n => one_pos.trans_le ((f k).one_le n))
    (good.mono fun n g => split g k)) (facts k · |>.1) (facts k · |>.2.1) (facts k · |>.2.2), good⟩

end Windows.HasExactLeafNets

end

end SteinbergRankThree.Picard.Modules
