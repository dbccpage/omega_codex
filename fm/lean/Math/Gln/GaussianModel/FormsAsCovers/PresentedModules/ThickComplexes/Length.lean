import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Defs

noncomputable section
namespace FormsAsCovers.Language.Thick
open CategoryTheory Limits RamanujanBound Filter Topology
open FormsAsCovers.Shear.Good (Short)

instance instCountableInterFilterRealCocountable : CountableInterFilter (cocountable : Filter ℝ) := ⟨fun s c h => by
  simp only [mem_cocountable, Set.compl_sInter] at h ⊢
  exact (c.image _).sUnion (Set.forall_mem_image.2 h)⟩

theorem frequently_colour {ι : Type} [Countable ι] (φ : ℝ → ι) : ∀ᶠ t in cocountable, ∀ η > 0, ∃ δ ∈ Set.Ioo 0 η, φ (t - δ) = φ t := by
  have (i : ι) : ∀ᶠ t in cocountable, ¬ (φ t = i ∧ 𝓝[{u | φ u = i} ∩ .Iio t] t = ⊥) :=
    mem_cocountable.2 ((countable_setOfPred_isolated_left_within (s := {u | φ u = i})).mono fun _ => not_not.1)
  filter_upwards [eventually_countable_forall.2 this] with t k η p
  have : (𝓝[{u | φ u = φ t} ∩ .Iio t] t).NeBot := ⟨fun e => k _ ⟨rfl, e⟩⟩
  obtain ⟨u, ⟨e, l⟩, m⟩ := ((eventually_mem_nhdsWithin (s := {u | φ u = φ t} ∩ .Iio t) (a := t)).and
    (nhdsWithin_le_nhds (lt_mem_nhds (sub_lt_self t p)))).exists
  exact ⟨t - u, ⟨sub_pos.2 l, sub_lt_comm.1 m⟩, by simpa using e⟩

variable {G B S : Type} [AddCommGroup G] [Module ℝ G] [Ring B] [SetLike S B] {𝒜 : G → S} {h : G} [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜]
  {C C' : Type*} [Category C] [Abelian C] [SemiLength C] [Category C'] [Abelian C'] [SemiLength C'] {δ ε : ℝ} {s : B} {X Y Z : GrMod 𝒜 C}
set_option linter.unusedSectionVars false

theorem len_short (e : Short X Y Z) (a) : len (Y.obj a) = len (X.obj a) + len (Z.obj a) := (e.map (GrMod.eval 𝒜 C a)).add isAdditive_len

theorem rank_act_super (e : Short X Y Z) (a b x) : rank (X.act a b x) + rank (Z.act a b x) ≤ rank (Y.act a b x) := by
  obtain ⟨f, g, w, e⟩ := e
  have := e.mono_f; have := e.epi_g
  have k := rank_frobenius (f.app a) (Y.act a b x) (g.app b)
  rw [← f.comm_assoc, ← f.comm, g.comm, rank_comp_mono, rank_epi_comp, ← GrMod.comp_app, w] at k
  simpa using k

theorem rank_act_sub (e : Short X Y Z) (a b c x y) : rank (Y.act a b x ≫ Y.act b c y) ≤ rank (Z.act a b x) + rank (X.act b c y) := by
  obtain ⟨f, g, w, e⟩ := e
  have := e.mono_f; have := e.epi_g
  have k := (GrMod.shortExact_iff _).1 e b
  have := k.mono_f
  obtain ⟨l, q⟩ := k.exact.lift' (kernel.ι (Y.act a b x ≫ g.app b) ≫ Y.act a b x) ((Category.assoc ..).trans (kernel.condition _))
  have u := rank_sylvester (kernel.ι (Y.act a b x ≫ g.app b)) (Y.act a b x ≫ Y.act b c y)
  have v : rank (kernel.ι (Y.act a b x ≫ g.app b) ≫ Y.act a b x ≫ Y.act b c y) ≤ rank (X.act b c y) := by
    refine .trans (le_of_eq ?_) (rank_comp_comp_le l (X.act b c y) (f.app c))
    rw [f.comm, ← reassoc_of% q]; rfl
  have z : rank (Y.act a b x ≫ g.app b) = rank (Z.act a b x) := by rw [g.comm, rank_epi_comp]
  rw [rank_of_mono, len_kernel] at u
  linarith

namespace Narrow
variable (N : Narrow 𝒜 h) (M : GrMod 𝒜 C) (a : G)

theorem mem_sub {N : Narrow 𝒜 h} (m : s ∈ N.sec δ) {a b : G} (e : b - a = δ • h := by module) : s ∈ 𝒜 (b - a) := e ▸ N.mem m

theorem exists_wider {N : Narrow 𝒜 h} (m : s ∈ N.sec δ) {a b c d : G} {u v : ℝ} (p : 0 ≤ u) (q : 0 ≤ v) (e : c - b = δ • h := by module)
    (e₁ : b - a = u • h := by module) (e₂ : d - c = v • h := by module) : ∃ t ∈ N.sec (u + δ + v), rank (M.act a d t) ≤ rank (M.act b c s) := by
  obtain ⟨t, n, l⟩ : ∃ t ∈ N.sec (u + δ), rank (M.act a c t) ≤ rank (M.act b c s) := by
    obtain rfl | p := p.eq_or_lt
    · exact ⟨s, by simpa, by rw [show b = a by simpa [sub_eq_zero] using e₁]⟩
    obtain ⟨t, n⟩ := N.nonempty p
    exact ⟨_, N.mul n m, M.act_comp (mem_sub n e₁) .. ▸ rank_comp_le_right ..⟩
  obtain rfl | q := q.eq_or_lt
  · exact ⟨t, by simpa, by rwa [show d = c by simpa [sub_eq_zero] using e₂]⟩
  obtain ⟨x, k⟩ := N.nonempty q
  exact ⟨_, N.mul n k, l.trans' (M.act_comp (mem_sub (a := a) (b := c) n (by rw [add_smul, ← e, ← e₁]; abel)) .. ▸ rank_comp_le_left ..)⟩

def thickLength : ℝ := sInf {x | ∀ δ > 0, ∃ s ∈ N.sec δ, rank (M.act a (a + δ • h) s) ≤ x}

theorem isGLB : IsGLB {x | ∀ δ > 0, ∃ s ∈ N.sec δ, rank (M.act a (a + δ • h) s) ≤ x} (N.thickLength M a) :=
  isGLB_csInf ⟨_, fun _ p => (N.nonempty p).imp fun _ m => ⟨m, rank_le_src _⟩⟩ ⟨0, fun _ k => let ⟨_, _, l⟩ := k 1 one_pos; (rank_nonneg _).trans l⟩

theorem thickLength_le : N.thickLength M a ≤ len (M.obj a) := (N.isGLB M a).1 fun _ p => (N.nonempty p).imp fun _ m => ⟨m, rank_le_src _⟩

theorem thickLength_nonneg : 0 ≤ N.thickLength M a := (N.isGLB M a).2 fun _ k => let ⟨_, _, l⟩ := k 1 one_pos; (rank_nonneg _).trans l

theorem exists_worst (pos : 0 < ε) (p : 0 < δ) (T : Finset B) :
    ∃ s ∈ N.sec δ, (∀ x ∈ T, Commute s x) ∧ rank (M.act a (a + δ • h) s) ≤ N.thickLength M a + ε := by
  obtain ⟨x, k, -, l⟩ := (N.isGLB M a).exists_between (lt_add_of_pos_right _ pos)
  obtain ⟨s, m, k⟩ := k δ p
  obtain ⟨θ, -, θ', z, n, c⟩ := N.fresh m T
  refine ⟨_, n, c, (k.trans l.le).trans' ?_⟩
  rw [← M.act_comp (b := a) (by simpa), ← M.act_comp (b := a + δ • h) (mem_sub m)]
  exact rank_comp_comp_le ..

theorem le_rank (pos : 0 < ε) : ∃ η > 0, ∀ δ ≤ η, ∀ s ∈ N.sec δ, ∀ b, b - a = δ • h → N.thickLength M a ≤ rank (M.act a b s) + ε := by
  by_contra! k
  refine (sub_lt_self _ pos).not_ge ((N.isGLB M a).1 fun η p => ?_)
  obtain ⟨δ, l, s, m, b, e, k⟩ := k η p
  obtain ⟨t, n, l⟩ := exists_wider M m (a := a) (d := a + η • h) le_rfl (sub_nonneg.2 l) e (by simp) (by rw [sub_smul, ← e]; abel)
  exact ⟨t, by simpa using n, by linarith⟩

theorem eventually_le (pos : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ N.sec δ, N.thickLength M a ≤ rank (M.act a (a + δ • h) s) + ε :=
  let ⟨_, p, k⟩ := N.le_rank M a pos
  mem_of_superset (Ioc_mem_nhdsGT p) fun δ l s m => k δ l.2 s m _ (by simp)

theorem injectiveAt_iff : N.InjectiveAt M a ↔ N.thickLength M a = len (M.obj a) := by
  refine ⟨fun k => (N.thickLength_le M a).antisymm (le_of_forall_pos_le_add fun ε p => ?_), fun e _ p => e ▸ N.eventually_le M a p⟩
  obtain ⟨δ, k, q⟩ := ((k _ (half_pos p)).and self_mem_nhdsWithin).exists
  obtain ⟨s, m, -, l⟩ := N.exists_worst M a (half_pos p) q ∅
  linarith [k s m]

structure Good : Prop where
  through : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ N.sec δ, ∀ t ∈ N.sec δ, N.thickLength M a ≤ rank (M.act (a - δ • h) a s ≫ M.act a (a + δ • h) t) + ε
  into : ∀ ε > 0, ∀ δ > 0, ∃ s ∈ N.sec δ, rank (M.act (a - δ • h) a s) ≤ N.thickLength M a + ε

theorem eventually_good : ∀ᶠ t : ℝ in cocountable, N.Good M (a + t • h) := by
  choose η pos k using fun (n : ℕ) (t : ℝ) => N.le_rank M (a + t • h) (Nat.one_div_pos_of_nat (n := n))
  choose q q₀ q₁ using fun n t => exists_rat_btwn (pos n t)
  choose v v₀ v₁ using fun (n : ℕ) (t : ℝ) => exists_rat_btwn (lt_add_of_pos_right (N.thickLength M (a + t • h)) (Nat.one_div_pos_of_nat (n := n)))
  filter_upwards [eventually_countable_forall.2 fun n => frequently_colour fun t => (q n t, v n t)] with t c
  refine ⟨fun ε p => ?_, fun ε p δ o => ?_⟩ <;> obtain ⟨n, l⟩ := exists_nat_one_div_lt (half_pos p)
  · obtain ⟨u, ⟨u₀, u₁⟩, e⟩ := c n _ (half_pos (q₀ n t))
    obtain ⟨e, e'⟩ := Prod.mk.inj e
    filter_upwards [Ioc_mem_nhdsGT u₀] with δ d x m y m'
    obtain ⟨z, i, w⟩ := exists_wider M (N.mul m m') (a := a + (t - u) • h) (b := a + t • h - δ • h) (c := a + t • h + δ • h)
      (d := a + t • h + δ • h) (sub_nonneg.2 d.2) le_rfl
    rw [M.act_comp (mem_sub m)]
    linarith [k n (t - u) _ (by linarith [e ▸ q₁ n (t - u), d.2]) z i (a + t • h + δ • h) (by module), v₀ n t, e' ▸ v₁ n (t - u)]
  · obtain ⟨u, ⟨u₀, u₁⟩, e⟩ := c n δ o
    obtain ⟨s, m, -, w⟩ := N.exists_worst M (a + (t - u) • h) (half_pos p) u₀ ∅
    obtain ⟨z, i, j⟩ := exists_wider M m (a := a + t • h - δ • h) (b := a + (t - u) • h) (c := a + (t - u) • h + u • h) (d := a + t • h)
      (sub_nonneg.2 u₁.le) le_rfl
    exact ⟨z, by simpa using i, by linarith [v₁ n t, (Prod.mk.inj e).2 ▸ v₀ n (t - u)]⟩

theorem isThick_iff : N.IsThick M ↔ ∀ a, ∀ᶠ t : ℝ in cocountable, N.thickLength M (a + t • h) = len (M.obj (a + t • h)) :=
  forall_congr' fun a => eventually_congr <| (N.eventually_good M a).mono fun _ g => ⟨fun k => (N.injectiveAt_iff ..).1 k.1, fun e =>
    ⟨(N.injectiveAt_iff ..).2 e, fun ε p => by
      filter_upwards [g.through ε p, self_mem_nhdsWithin] with δ k q s m
      obtain ⟨t, n⟩ := N.nonempty q
      exact e ▸ (k s m t n).trans (add_le_add_left (rank_comp_le_left ..) _)⟩⟩

theorem thickLength_super (e : Short X Y Z) : N.thickLength X a + N.thickLength Z a ≤ N.thickLength Y a := le_of_forall_pos_le_add fun ε p => by
  replace p : 0 < ε / 3 := by positivity
  obtain ⟨δ, x, z, q⟩ := ((N.eventually_le X a p).and ((N.eventually_le Z a p).and self_mem_nhdsWithin)).exists
  obtain ⟨s, m, -, l⟩ := N.exists_worst Y a p q ∅
  linarith [x s m, z s m, rank_act_super e a (a + δ • h) s]

theorem thickLength_add (e : Short X Y Z) : ∀ᶠ t : ℝ in cocountable, N.thickLength Y (a + t • h) = N.thickLength X (a + t • h) + N.thickLength Z (a + t • h) := by
  filter_upwards [N.eventually_good Y a, N.eventually_good Z a] with t y z
  generalize a + t • h = a at *
  refine (N.thickLength_super a e).antisymm' (le_of_forall_pos_le_add fun ε p => ?_)
  replace p : 0 < ε / 3 := by positivity
  obtain ⟨δ, k, q⟩ := ((y.through _ p).and self_mem_nhdsWithin).exists
  obtain ⟨⟨s, m, l⟩, t, n, -, j⟩ := And.intro (z.into _ p δ q) (N.exists_worst X a p q ∅)
  linarith [k s m t n, rank_act_sub e (a - δ • h) a (a + δ • h) s t]

theorem isThick_short (e : Short X Y Z) : N.IsThick Y ↔ N.IsThick X ∧ N.IsThick Z := by
  simp only [isThick_iff, ← forall_and, ← eventually_and]
  refine forall_congr' fun a => eventually_congr ((N.thickLength_add a e).mono fun t k => ?_)
  have l := len_short e (a + t • h)
  have := N.thickLength_le X (a + t • h); have := N.thickLength_le Z (a + t • h)
  exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ => by linarith⟩

variable {N M}

theorem IsThick.of_injective (k : ∀ a, N.InjectiveAt M a) : N.IsThick M := (N.isThick_iff M).2 fun _ => .of_forall fun _ => (N.injectiveAt_iff ..).1 (k _)

theorem IsThick.zero (z : IsZero M) : N.IsThick M := .of_injective fun a _ p => .of_forall fun _ _ _ =>
  (len_of_isZero (GrMod.isZero_iff.1 z a)).trans_le (add_nonneg (rank_nonneg _) p.le)

theorem IsThick.of_mono (k : N.IsThick Y) (f : X ⟶ Y) [Mono f] : N.IsThick X := ((N.isThick_short (.of_mono f)).1 k).1

theorem IsThick.of_epi (k : N.IsThick X) (f : X ⟶ Y) [Epi f] : N.IsThick Y := ((N.isThick_short ⟨_, _, _, shortExact_kernel f⟩).1 k).2

open ZeroObject in
instance : ObjectProperty.IsSerreClass (C := GrMod 𝒜 C) N.IsThick where
  exists_zero := ⟨0, isZero_zero _, .zero (isZero_zero _)⟩
  prop_of_mono f _ k := k.of_mono f
  prop_of_epi f _ k := k.of_epi f
  prop_X₂_of_shortExact {T} e x z := (N.isThick_short ⟨_, _, T.zero, e⟩).2 ⟨x, z⟩

theorem IsThick.twist (k : N.IsThick M) (g : G) : N.IsThick (M.twist g) := (N.isThick_iff _).2 fun a => (k (a + g)).mono fun t k =>
  (N.injectiveAt_iff ..).1 fun ε p => ((add_right_comm a g (t • h) ▸ k.1) ε p).mono fun δ k s m =>
    show _ ≤ rank (M.act (a + t • h + g) (a + t • h + δ • h + g) s) + ε from add_right_comm _ g (δ • h) ▸ k s m

theorem IsThick.map (k : N.IsThick M) (T : C ⥤ C') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] {c} [Scales T c] (pos : 0 < c) :
    N.IsThick (M.map T) := (N.isThick_iff _).2 fun a => (k a).mono fun _ k => (N.injectiveAt_iff ..).1 fun ε p =>
  (k.1 _ (div_pos p pos)).mono fun _ k s m => by
    rw [GrMod.map_act, rank_map T, len_obj T, ← mul_div_cancel₀ ε pos.ne', ← mul_add]
    exact mul_le_mul_of_nonneg_left (k s m) pos.le

end Narrow
end FormsAsCovers.Language.Thick
