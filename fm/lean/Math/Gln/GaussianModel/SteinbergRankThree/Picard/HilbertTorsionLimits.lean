import Gln.GaussianModel.SteinbergRankThree.Picard.Perturbation
import Gln.GaussianModel.SteinbergRankThree.Picard.SaturatedDiagonals
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.IntegralOperators
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.RegularComplex

namespace SteinbergRankThree.Picard
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Lam Finset Filter Topology Modules

variable [Datum] {σ : Scale} {K k Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor k] [Complete k] [Tensor Ω] [Complete Ω] {𝒰 : Ultrafilter ℕ} {P ι κ : Type}
  [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {τ : RescaledFrameLimit K 𝒰 v} {μ : admissible ι} {r : ℕ+}
  {l : κ → admissible ι} {D n : κ → ℕ} {x : ∀ j, Fin (n j) → Scalars σ ι} {j : SitedFieldEmbedding (FieldUltrapower 𝒰 K) k} {e : SitedFieldEmbedding k Ω} {β : Profile 𝔾}

theorem Presentation.exists_integral {R : Roots K ι} {A : _ → R.At} {w U V} (p : Presentation A w μ l D x U V) (big : 1 ≤ w.1) (cu : U.Countable)
    (cv : V.Countable) {L : ι → Frame K 𝔾 Lam.Point} (off : ∀ i, Disjoint (⋃ a, R.sites a) (L i).sites) (ψ) :
    ∃ T : Set Site, T.Countable ∧ ∀ U' V', U ⊆ U' → T ⊆ V' → Nonempty (Integral (fun a => (cox σ ι).sec (∑ j, a j • l j)) D (fun a e s => (A a).op (A e) (s w))
      (fun a => (A a).line p.W w (μ + ∑ j, a j • l j).1) (fun i a => (L i).D ((A a).frame i) ψ) x (cox σ ι).ϖ U' V') := by
  simp only [← p.range_b]
  exact p.toPresented.exists_integral cu cv p.b p.g p.c big (fun a => ⟨p.on_b a, p.on_g a, p.on_c a⟩) (fun _ l _ _ => p.inj l) (fun _ => p.g_mul_c)
    (fun _ => p.op_ϖ) p.splits fun {a d e s} h k m => have f := p.maps h k m
      ⟨(Roots.At.on_op f.1).mono p.subset, p.norm_le h k m, (f.op_mul (p.maps (add_zero e) k p.one_mem).1).trans (congrArg _ (one_mul _)), by simp,
        p.b_mul h k m, fun i => f.image_D_le (off i) i ψ⟩

variable (c : Choice (τ.windows ι))

noncomputable abbrev Modules.Choice.op (μ ν : admissible ι) (r f) := (τ.scales ι (Frac.bound c.window)).op μ ν r f c.scale

variable (adic : AdicOver 𝒰 j) (eq : τ.j = e.comp j) (const : v.const = e.range)
include adic eq const

theorem Modules.Choice.exists_torsion (nets : ∀ j, (cox σ ι).IsNet (l j) (x j)) (base : ∀ j, ∃ ν : PiLine ι, ν.Wide (piPolar ι) ∧ μ = ν + l j)
    (inside : ∀ a ≤ D, Inside (Frac.bound c.window) (μ + ∑ j, a j • l j) r) (large : rate * r ≤ c.scale) (fits : τ.S₀.bound * β.peak ≤ 1) {η : ℝ} (pos : 0 < η) :
    letI ξ (a : κ → ℕ) := μ + ∑ j, a j • l j; letI N (a) := c.sheaves.space (ξ a, r); letI Y (a) := c.termRelations β (ξ a, r)
    ∃ (E : Graded (fun a => (cox σ ι).sec (∑ j, a j • l j)) D) (A B : E.Sub) (l : B.obj ≤ A.obj), E.Regular x ∧ (∃ M, E.Kills 0 ((cox σ ι).ϖ ^ M)) ∧
      (∀ a ≤ D, |rk (A.obj a) - rk (B.obj a) - exc (N a ⊓ c.source) (Y a)| ≤ η) ∧ ∀ j a, letI d (m : ℕ) := a + m • Pi.single j 1; d (n j) ≤ D →
        letI t (m i) := c.op (ξ (d m)) (ξ (d (m + 1))) r (x j i)
        A.graded.defect a (Pi.single j 1) (x j) ≤ defect t (fun m => N (d m) ⊓ c.source) ⊥ + η ∧
          (A.quot B l).defect a (Pi.single j 1) (x j) ≤ defect t (fun m => N (d m) ⊓ c.source) (Y <| d ·) + η := by
  let 𝒮 := τ.scales ι (Frac.bound c.window)
  have apart (n) : Disjoint (⋃ a, ((𝒮.win c.scale).roots n).sites a) (⋃ i, c.sites i) := by rw [RescaledFrameLimit.Window.roots_sites]; exact c.disjoint
  choose L lim using fun i => τ.exists_lim (c.lies i).mem
  choose U cu du V cv h using fun n => exists_presentation (w := τ.step c.scale r n) (fun a l => 𝒮.holds (inside a l) c.scale n) nets base
    (Set.countable_iUnion c.apart.countable) (apart n)
  choose p spare using fun n => h n _ le_rfl
  choose T ct C using fun n => (p n).exists_integral (by
    have := rate_pos; have := c.one_le
    dsimp only
    grw [← τ.one_le n, ← le_sup_right, one_mul, div_div, one_le_div (by positivity), large]) (cu n) (cv n)
    (fun i => (apart n).mono_right (((lim i).sites n).trans ((c.lies i).sites_le.trans (Set.subset_iUnion _ i)))) (τ.t n • c.scale • β)
  simp only [spare] at C
  have off {X : Ω.Sub Unit} (o : On (⋃ i, c.sites i) X) := On.mono o (Set.disjoint_iUnion_left.2 du).subset_compl_left
  have word {Z : ℕ → ι → _} {X} (m : v.const X) (o : On (⋃ i, c.sites i) X) : (fun _ : κ → ℕ => X) ∈ Integral.words τ Z (⋃ n, U n) e := by
    replace o := off o
    obtain ⟨X, -, rfl⟩ := const.le m
    exact subset_latticeClosure (.inl ⟨X, by simpa using o, rfl⟩)
  refine Integral.exists_torsion τ (fun n => (C n (⋃ n, U n) (⋃ n, U n ∪ T n) (Set.subset_iUnion _ n) (Set.subset_iUnion_of_subset n Set.subset_union_right)).some)
    adic eq (Set.countable_iUnion fun n => (cu n).union (ct n)) (Set.iUnion_mono fun _ => Set.subset_union_left) (fun m => ?_)
    (fun j i => by simpa [Pi.single_apply] using (cox σ ι).net_mem (nets j) i) (off c.on_source)
    (word (Class.finsetInf _ fun i _ => (c.lies i).const_source) c.on_source) ?_ pos
  · simp only [Pi.zero_apply, zero_smul, sum_const_zero]
    induction m with
    | zero => exact pow_zero (cox σ ι).ϖ ▸ (cox σ ι).one_mem
    | succ m h => simpa only [pow_succ, add_zero] using (cox σ ι).mul_mem h (cox σ ι).ϖ_mem
  have wide (i a) : τ.S₀.bound * (c.scale • β).peak ≤ (c.root i).frame.width ⊓ (c.sheaves.frame a i).width := by
    have p := zero_le_one.trans c.one_le
    refine le_trans (b := c.scale) (by simpa [p, mul_left_comm τ.S₀.bound] using mul_le_mul_of_nonneg_left fits p) (le_inf (c.width_eq i).ge ?_)
    exact (le_mul_of_one_le_right p (RescaledFrameLimit.Scales.Sheaf.one_le_width ..)).trans (𝒮.width_eq c.one_le (𝒮.line a.1 a.2) i).ge
  simp only [Choice.termRelations]
  induction (univ : Finset ι) using Finset.induction with
  | empty => exact word (Class.bot _) (Class.bot _)
  | insert i s _ h =>
    simp only [sup_insert]
    refine isSublattice_latticeClosure.1 (isSublattice_latticeClosure.1 (subset_latticeClosure (.inr ⟨i, funext fun a => ?_⟩))
      (word (c.lies i).const_null (On.mono (c.lies i).on_null (Set.subset_iUnion _ i)))) h
    exact (lim i).D_wide ((𝒮.win _).lim _ i) ((c.apart.apart i).symm.mono (c.lies i).sites_le (c.sheaves.sites_le (_, r) i)) (wide i (_, r))

theorem Modules.IsLimit.isModule [Nonempty ι] {𝒱 R} (h : IsLimit (τ.windows ι) τ.limitLeafFamily β 𝒱 R) (light : τ.Light 1 β) (fits : τ.S₀.bound * β.peak ≤ 1) :
    IsModule σ R := by
  refine ⟨h.nonneg, fun {x y} l => ?_, h.le_prod, fun {κ _ _ l n x μ r} D η nets broad base pos => ?_⟩
  · obtain ⟨C, k⟩ := h.le_add
    simpa using k x y 0 (.of_forall fun D => .of_forall fun s => ⟨τ.frame_eq D s l, by simp [excess_eq_zero₂.2 (τ.space_le D s l)]⟩)
  let ξ (a : κ → ℕ) := μ + ∑ j, a j • l j
  replace broad (a) : Frac.Broad (ξ a, r) := fun i => (broad i).trans (by simp [ξ])
  choose ν wide base using base
  have step (j a) (m) (_ : m ≤ n j) : ξ (a + m • Pi.single j 1) = ν j + ∑ j, a j • l j + (m + 1) • l j := by
    simp [ξ, base j, add_smul, sum_add_distrib, Pi.single_apply]; abel
  have regular (j a) := RescaledFrameLimit.Light.isRegular (nets j) (step j a) light fun _ _ => broad _
  have p := half_pos pos
  obtain ⟨c, large, k⟩ := ((h.eventually (.of_forall fun _ => eventually_ge_atTop (rate * r))).and <| (Set.finite_Iic D).eventually_all.2 fun a _ =>
    (h.mem (ξ a, r)).and <| ((h.rank (ξ a, r)).eventually_mem (Metric.closedBall_mem_nhds _ p)).and <|
      eventually_all.2 fun j => h.exact (regular j a) _ p).exists
  have u := c.unit_pos h.cell.ne_zero (μ, r)
  have inside (a l) := (broad a).inside (k a l).1
  obtain ⟨E, A, B, le, reg, z, rank, near⟩ := c.exists_torsion adic eq const nets (fun j => ⟨_, wide j, congr($(base j).1)⟩)
    inside large fits (mul_pos p u)
  refine ⟨E, A, B, le, reg, z, _, u, fun j a l => ?_, fun j a l => ?_, fun a l =>
    (abs_sub_le ..).trans ((add_le_add ?_ (k a l).2.1).trans_eq (add_halves η))⟩
  · replace inside (m) (k : m ≤ n j) := inside (a + m • Pi.single j 1) (le_trans (by gcongr) l)
    have zero := ((τ.scales ι _).exact_line (nets j) (step j a) inside c.scale).defect_le
    have := defect_inf_le (fun m k i => (((τ.scales ι _).isComplex (nets j) (step j a) inside c.scale).isSection (a := m) i k).on)
      (fun m => c.sheaves.on (ξ (a + m • Pi.single j 1), r)) (fun _ => Class.bot _) c.on_source c.disjoint
    exact (near j a l).1.trans (add_le_of_nonpos_of_le (this.trans (mul_nonpos_of_nonpos_of_nonneg zero (rk_nonneg _))) (by nlinarith only [u, pos]))
  · exact (near j a l).2.trans ((add_le_add_left ((k a (le_self_add.trans l)).2.2 j) _).trans_eq (by ring))
  · dsimp only [Choice.rank]; rw [← sub_div, abs_div, abs_of_pos u, div_le_iff₀ u]; exact rank a l

end SteinbergRankThree.Picard
