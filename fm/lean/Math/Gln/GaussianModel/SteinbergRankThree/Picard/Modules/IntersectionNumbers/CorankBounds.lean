import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Branches
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Statement
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.SecondFactorCoefficient
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannSums

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Divisor Filter Topology MeasureTheory Finset Numbers

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {𝓛 : LeafFamily v} {u : ℕ → ℝ}
  {β φ ψ : Profile G} {b ε : ℝ} {N U : Set G} {g : G} {Q Q' : ℕ → Set Site} {r r' : ℕ → Root Ω G P} {X Y : ℕ → Ω.Sub Unit}

namespace Pair

variable (p : Pair v u β)

include p in
theorem pos (n) : 0 < u n := one_pos.trans_le (p.one_le n)

theorem unit_pos {n} (h : 0 < (r n).unit) (h' : 0 < (r' n).unit) : 0 < p.unit r r' n := by
  have := area_pos.2 p.cell.ne_zero; have := (p.T n).unit_pos; have := (p.T' n).unit_pos; have := p.pos n
  unfold unit; positivity

theorem corank_anti {n} (h : 0 < (r n).unit) (h' : 0 < (r' n).unit) (l : X n ≤ Y n) : p.corank Y r r' n ≤ p.corank X r r' n :=
  div_le_div_of_nonneg_right (excess_mono₃ le_rfl (sup_le_sup_right l _)) (p.unit_pos h h').le

theorem corank_eq_zero {n} (l : p.whole n ≤ X n) : p.corank X r r' n = 0 := by
  rw [corank, number, excess_eq_zero₂.2 (inf_le_left.trans (l.trans le_sup_left)), zero_div]

theorem eventually_corank_diagonal_le_area_mul (trees : (Frames.mk v.frames b N).Trees) (z : 0 ≤ b) (m : N ∈ 𝓝 1) {B B' : ThinBranchSequence 𝓛 u} {k k' : ℝ}
    (a : p.Apart (fun n => (B.b n).sites) fun n => (B'.b n).sites) (near : ∀ x ∈ tsupport ψ, g * x ∈ N) (cell : tsupport β.star ⊆ N)
    (edge : b * ψ.peak ≤ 2⁻¹ ∧ b * β.peak ≤ 2⁻¹) (w : ∀ᶠ n in hyperfilter ℕ, ∑ j, (((B.b n).leaf j).frame (B.k j)).width ≤ (k + 1) * u n)
    (w' : ∀ᶠ n in hyperfilter ℕ, ∑ j, (((B'.b n).leaf j).frame (B'.k j)).width ≤ (k' + 1) * u n) :
    ∀ᶠ n in hyperfilter ℕ, p.corank (p.diagonal ψ) B.root B'.root n ≤ ψ.area * (k + k' + 11) ^ 2 := by
  have leaf (B : ThinBranchSequence 𝓛 u) : ∀ᶠ n in hyperfilter ℕ, b * ∑ j, ((B.b n).α j).peak ≤ u n / 2 ∧
      ∀ j, tsupport ((B.b n).α j) ⊆ N ∧ b * ((B.b n).α j).peak ≤ (((B.b n).leaf j).frame (B.k j)).width := by
    filter_upwards [B.thin.peaks b, B.thin.peaks (2 * b), eventually_all.2 fun j => (B.thin.width B.k j).choose_spec,
      eventually_all.2 fun j => (B.thin.thin j).eventually (thin_support m)] with n x y w s
    exact ⟨by linarith [p.one_le n, y.2], fun j => ⟨s j, (x.1 j).trans (w j).1⟩⟩
  filter_upwards [w, w', leaf B, leaf B'] with n w w' l l'
  have u0 := p.pos n
  have peak {α : Profile G} (h : b * α.peak ≤ 2⁻¹) : b * (u n • α).peak ≤ u n / 2 := by rw [peak_smul, max_eq_left u0.le]; nlinarith
  obtain ⟨t, lo, hi⟩ := p.sized n
  obtain ⟨t', lo', hi'⟩ := p.sized' n
  have le := Set.union_subset (p.le n) (p.le' n)
  have pos := p.unit_pos (r := B.root) (r' := B'.root) (B.b n).unit_pos (B'.b n).unit_pos
  rw [corank, div_le_iff₀ pos]
  refine (number_branch_le ⟨t, t'⟩ ⟨p.disjoint n, (a.left n).mono_left le, (a.right n).mono_left le, a.roots n, Branch.countable _, Branch.countable _⟩
    (fun x m => near x (tsupport_smul_subset _ _ m)) (subset_trans ?_ cell) ⟨peak edge.1, peak edge.2, l.1, l'.1⟩
    (by simp [B.thin.root, B'.thin.root, mul_div_cancel₀, lo, lo']) l.2 l'.2 trees z).trans ?_
  · simpa only [tsupport_star_eq, Set.inv_subset_inv] using tsupport_smul_subset (u n) β
  have nonneg (B : ThinBranchSequence 𝓛 u) : 0 ≤ ∑ j, (((B.b n).leaf j).frame (B.k j)).width := sum_nonneg fun _ _ => (Frame.width_pos _).le
  rw [B.thin.root, B'.thin.root]
  calc _ = _ * (ψ.area * p.unit B.root B'.root n / u n ^ 2) := congrArg _ (by simp only [area_smul, max_eq_left u0.le, unit, Branch.toRoot_unit]; field_simp)
    _ ≤ ((k + k' + 11) * u n) ^ 2 * _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [nonneg B, nonneg B']) (by linarith) 2)
      (by have := ψ.area_nonneg; positivity)
    _ = _ := by field_simp

variable (rem : (Frames.mk v.frames b N).Remainders) (a : p.Apart Q Q') (h : IsBoundedRootSequence v u Q r) (h' : IsBoundedRootSequence v u Q' r')

include rem a h h'

theorem corank_add_le (d : Disjoint φ ψ) (s : ∀ x ∈ tsupport (φ ⊔ ψ : Profile G), g * x ∈ N) (w : b * (φ ⊔ ψ).peak ≤ 1) (n) :
    p.corank (p.diagonal φ) r r' n + p.corank (p.diagonal ψ) r r' n ≤ p.corank (p.diagonal (φ ⊔ ψ)) r r' n := by
  have u0 := p.pos n
  have mono {φ ψ : Profile G} (l : φ ≤ ψ) : u n • φ ≤ u n • ψ := fun x => mul_le_mul_of_nonneg_left (l x) (le_max_right ..)
  have fits {T : Frame Ω G P} (m : T ∈ v.frames) (l : u n ≤ T.width) : (Frames.mk v.frames b N).Fits T (g • u n • (φ ⊔ ψ)) :=
    ⟨m, fun x k => by rw [tsupport_translate_eq] at k; simpa using s _ (tsupport_smul_subset _ _ k),
      by rw [peak_translate, peak_smul, max_eq_left u0.le]; change b * _ ≤ _; nlinarith⟩
  have crt := rem (fits (p.sized n).mem (p.sized n).lo) (fits (v.translate_mem (p.sized' n).mem g⁻¹) (p.sized' n).lo) (p.disjoint n)
    (g • u n • φ) (fun _ => mono le_sup_left _) (g • u n • ψ) fun _ => mono le_sup_right _
  rw [show g • u n • φ ⊓ g • u n • ψ = 0 by
    ext x; simpa [u0.le, ← mul_min_of_nonneg, u0.ne'] using DFunLike.congr_fun (show φ ⊓ ψ = 0 from d.eq_bot) (g⁻¹ * x), Frame.D_zero] at crt
  simp only [Frame.D_translate_right, inv_smul_smul] at crt
  change p.whole n = p.diagonal φ n ⊔ p.diagonal ψ n at crt
  have o (ψ) : On (p.R n) (p.diagonal ψ n) := On.mono (Frame.on_D ..) (Set.union_subset (p.le n) (p.le' n))
  have src : On (p.R n)ᶜ ((r n).source ⊓ (r' n).source) :=
    Class.inf _ (On.mono (h.lies n).on_source (a.left n).subset_compl_left) (On.mono (h'.lies n).on_source (a.right n).subset_compl_left)
  simp only [corank, number, ← add_div, crt]
  refine div_le_div_of_nonneg_right ?_ (p.unit_pos (h.lies n).unit_pos (h'.lies n).unit_pos).le
  have l : p.diagonal (φ ⊔ ψ) n ≤ p.diagonal φ n ⊓ p.diagonal ψ n := le_inf (Frame.D_anti _ _ (mono le_sup_left)) (Frame.D_anti _ _ (mono le_sup_right))
  have i := o φ; have j := o ψ
  generalize p.diagonal φ n = I, p.diagonal ψ n = J, (r n).source ⊓ (r' n).source = E, (r n).rootRelations _ _ ⊔ (r' n).rootRelations _ _ = Z at i j src l
  have cover : (I ⊔ J) ⊓ E ≤ J ⊔ I ⊓ E := by
    rw [← excess_eq_zero₂, exc_sup_eq_sub_of_le (inf_le_inf_right _ le_sup_left), excess_inf_eq_mul_rk₂ (Class.sup _ i j) j src, excess_inf_eq_mul_rk₂ i j src, excess_sup_eq_add₅]; simp
  calc _ ≤ exc ((I ⊔ J) ⊓ E) (I ⊔ Z) + exc ((I ⊔ J) ⊓ E ⊓ (I ⊔ Z)) (J ⊔ Z) := add_le_add le_rfl <| by
        grw [excess_mono₃ cover le_rfl, excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, zero_add]; exact excess_mono₃ (by order) le_rfl
    _ ≤ _ := (excess_inf_eq_add₂ ..).ge.trans (excess_mono₃ le_rfl (by order))

theorem sum_corank_le {I : Type} {φ : I → Profile G} (z : 0 < b) (d : Pairwise fun i j => Disjoint (φ i) (φ j)) (s : ∀ i, ∀ x ∈ tsupport (φ i), g * x ∈ N)
    (w : ∀ i, b * (φ i).peak ≤ 1) (n) (t : Finset I) : ∑ i ∈ t, p.corank (p.diagonal (φ i)) r r' n ≤ p.corank (p.diagonal (t.sup φ)) r r' n := by
  have small (t : Finset I) := t.sup_induction (f := φ) (p := fun ψ => (∀ x ∈ tsupport ψ, g * x ∈ N) ∧ b * ψ.peak ≤ 1)
    (by simp [show (⊥ : Profile G) = 0 from rfl, show ⇑(0 : Profile G) = 0 from rfl])
    (fun _ x _ y => ⟨by rw [tsupport_sup_eq]; exact fun g m => m.elim (x.1 g) (y.1 g), by simp [mul_max_of_nonneg _ _ z.le, x.2, y.2]⟩) fun i _ => ⟨s i, w i⟩
  induction t using cons_induction with
  | empty => exact (p.corank_eq_zero (by simp [diagonal, show u n • (0 : Profile G) = 0 from DFunLike.ext _ _ fun _ => mul_zero _])).ge
  | cons i t m k =>
    have := small (cons i t m)
    rw [sup_cons] at this ⊢
    grw [sum_cons, k]; exact p.corank_add_le rem a h h' (Finset.disjoint_sup_right.2 fun j l => d (ne_of_mem_of_not_mem l m).symm) this.1 this.2 n

end Pair

theorem eventually_le_corank (rem : (Frames.mk v.frames b N).Remainders) (z : 0 < b) {good} (ample : Ample (G := G) good) (o : IsOpen U) (k : IsCompact (closure U))
    (s : ∀ x ∈ U, g * x ∈ N) {f : G → ℝ} (c : Continuous f) (f0 : ∀ x, 0 ≤ f x) (e : 0 < ε) : ∀ᶠ t in 𝓝[>] 0, ∀ᶠ β in thin G,
      ∀ {u} (p : Pair v u β) {Q Q' r r' X}, p.Apart Q Q' → IsBoundedRootSequence v u Q r → IsBoundedRootSequence v u Q' r' → p.Full (good β) f r r' →
        (∀ᶠ n in hyperfilter ℕ, IsGraph (p.T n) (p.T' n) (u n) U t ((X : ℕ → _) n)) →
          ∀ᶠ n in hyperfilter ℕ, t ^ 2 * ((∫ x in U, f x) - ε) ≤ p.corank X r r' n := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (2 * volume.real U + 1)
  choose V m near compact using fun x => local_compact_nhds ((c.tendsto x).eventually_const_le (sub_lt_self _ d))
  choose W w t₀ pos good using fun x => ample x (V x) (m x)
  obtain ⟨_, φ, x, tile, disjoint, sum⟩ := exists_riemann (f := (f · - 2 * δ)) o k (by fun_prop) w d
  rw [integral_sub (f := f) ((c.continuousOn.integrableOn_compact k).mono_set subset_closure).integrable
    ((continuous_const.continuousOn.integrableOn_compact k).mono_set subset_closure).integrable, setIntegral_const, smul_eq_mul] at sum
  filter_upwards [Ioc_mem_nhdsGT (one_div_pos.2 z), eventually_all.2 fun i => Ioc_mem_nhdsGT (pos (x i))] with t ⟨t0, tb⟩ le
  have peak (i) : (t • φ i).peak ≤ t := by simpa [t0.le] using mul_le_of_le_one_right t0.le (tile i).2.1
  have sub (i) := (tsupport_smul_subset t _).trans (tile i).2.2
  filter_upwards [eventually_all.2 fun i => good (x i)] with β good u p Q Q' r r' X a h h' full graph
  have := fun i => full _ (t • φ i) (max (f (x i) - δ) 0) (compact (x i)) (good i _ (area_pos.1 (by simp [t0.le, t0, area_pos.2 (tile i).1]))
    (fun _ m => (sub i m).2) ((peak i).trans (le i).2)) (le_max_right ..) (fun y m => max_le (near _ m) (f0 y)) (f (x i) - 2 * δ) (lt_max_of_lt_left (by linarith))
  filter_upwards [graph, eventually_all.2 this] with n graph low
  refine le_trans ?_ <| (p.sum_corank_le rem a h h' (φ := (t • φ ·)) z (fun i j ne => disjoint_iff.2 ?_) (fun i y m => s y (sub i m).1)
    (fun i => (le_div_iff₀' z).1 ((peak i).trans tb)) n univ).trans (p.corank_anti (h.lies n).unit_pos (h'.lies n).unit_pos (graph.le ?_))
  · calc _ ≤ t ^ 2 * ∑ i, (f (x i) - 2 * δ) * (φ i).area := by gcongr; linarith
      _ ≤ _ := (mul_sum ..).trans_le (sum_le_sum fun i _ => le_trans (by rw [area_smul, max_eq_left t0.le]; linarith) (low i))
  · ext y
    simpa [t0.le, ← mul_min_of_nonneg, t0.ne', show (⊥ : Profile G) = 0 from rfl] using DFunLike.congr_fun (disjoint ne).eq_bot y
  · refine fun y => univ.sup_induction (p := fun ψ : Profile G => ψ y ≤ _) (Set.indicator_nonneg (fun _ _ => t0.le) y) (fun _ x _ => max_le x) fun i _ => ?_
    by_cases m : y ∈ U
    · exact ((le_peak ..).trans (peak i)).trans_eq (by simp [m])
    · exact (image_eq_zero_of_notMem_tsupport fun k => m (sub i k).1).trans_le (by simp [m])

end SteinbergRankThree.Picard.Modules
