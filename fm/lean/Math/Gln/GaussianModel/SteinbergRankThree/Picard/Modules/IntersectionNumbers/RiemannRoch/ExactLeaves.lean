import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.LeafSections
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LineBundleExactness.GradedModule

namespace SteinbergRankThree.Picard.Modules.Count

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Flat Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {κ ω : ℕ → ℝ} {Q : ℕ → Pair Ω} {Y L L' : ℕ → Sys Ω} {σ : ℝ}

section

variable {V : Variety Ω} {𝓕 : Family V} {X : Sheaf V} {g : Copy V} {b c M : ℕ → Ω.Sub Unit} {x : ℕ → Four Ω}

theorem cut_mul {f : Copy V} (h : Within V f.sites b) (k : Within V g.sites c) (d : ∀ n, Disjoint (f.sites n) (g.sites n)) :
    pairs (cut f b) * pairs (cut g c) = pairs (cut (f.mul g) (b ⊔ c)) ∧ Within V (f.mul g).sites (b ⊔ c) :=
  ⟨funext fun n => (Pair.pair_mul (h.on n) ((k.on n).mono (d n).subset_compl_left)).trans (congrArg _ (by ext1 <;> simp)),
    fun n => ⟨Class.sup _ (h n).1 (k n).1, Class.sup _ (On.inl (h n).2) (On.inr (k n).2)⟩⟩

theorem cut_prod {α : Type} {g : α → Copy V} {b : α → ℕ → Ω.Sub Unit} (h : ∀ a, Within V (g a).sites (b a))
    (d : ∀ n, Pairwise fun i j => Disjoint ((g i).sites n) ((g j).sites n)) (s : Finset α) :
    ∏ a ∈ s, pairs (cut (g a) (b a)) = pairs (cut (∏ a ∈ s, g a) (s.sup b)) ∧ Within V (∏ a ∈ s, g a).sites (s.sup b) := by
  induction s using cons_induction with
  | empty => exact ⟨rfl, fun _ => ⟨Class.bot _, Class.bot _⟩⟩
  | cons a s o ih =>
    rw [prod_cons, prod_cons, sup_cons, ih.1]
    exact cut_mul (h a) ih.2 fun n => by rw [Copy.prod_sites]; exact Finset.disjoint_sup_right.2 fun _ m => d n (ne_of_mem_of_not_mem m o).symm

theorem mul_mass (e : ∀ᶠ n in 𝓕.𝒰, Q n = (x n).pair) (t : Tendsto (fun n => exc (x n).source (x n).kernel / κ n) 𝓕.𝒰 (𝓝 σ)) (p : 0 < σ)
    (u : 𝓕.Sized κ (fun n => (x n).upper) fun n => (x n).kernel) (l : 𝓕.Sized κ (fun n => (x n).lower) fun n => (x n).kernel) (y : 𝓕.Over Y) :
    σ * mass 𝓕 (Q * twist Y) = 𝓕.dimOf κ (fun n => (x n).upper) (fun n => (x n).kernel) Y - 𝓕.dimOf κ (fun n => (x n).lower) (fun n => (x n).kernel) Y := by
  have key {N : ℕ → Ω.Sub Unit} {Z} (s : 𝓕.Sized κ N fun n => (x n).kernel) (z : ∀ᶠ n in 𝓕.𝒰, Z n = sys (N n) (x n).kernel * Y n) :
      σ * Count.weight 𝓕 (whole (Q * twist Y)) Z = 𝓕.dimOf κ N (fun n => (x n).kernel) Y := by
    have := (s.tendsto_shareOf.div t p.ne').congr' (f₂ := fun n => (Z n).rank / (whole (Q * twist Y) n).rank) <| by
      filter_upwards [e, z, y] with n e z y
      simp [e, z, mul_div_mul_right _ _ y.pos.ne', div_div_div_cancel_right₀ (s.pos n).ne']
    rw [s.dimOf_eq y, Count.weight, Family.dim_congr z, Family.lim, Family.lim, this.limUnder_eq, s.tendsto_shareOf.limUnder_eq, ← mul_assoc,
      mul_div_cancel₀ _ p.ne']; rfl
  rw [mass, mul_sub, key u (e.mono fun n e => by simp [e]), key l (e.mono fun n e => by simp [e])]

@[simps] def four (X : Sheaf V) (n : ℕ) : Four Ω := ⟨X.source n, X.kernel n, X.top n ⊔ X.low n, X.bot n⟩

theorem upper_four (n) : (four X n).upper = (X.top ⊔ X.low) n := inf_eq_right.2 (sup_le (X.le n) inf_le_left)

theorem lower_four (n) : (four X n).lower = X.low n := by have := X.le n; simp only [Four.lower, Four.upper, four, Sheaf.low]; order

theorem const_low (n) : V.const (X.low n) := Class.inf _ (X.const n) (X.const_bot n)

theorem inside_all (X : Sheaf V) : Inside V (X.top ⊔ X.low) X.source := ⟨fun n => Class.sup _ (X.const_top n) (const_low n), fun n => sup_le (X.le n) inf_le_left⟩

theorem le_of_realised (h : X.Realised 𝓕 κ ω M) (i : Inside V b X.source) (lo : X.low ≤ b) (le : c ≤ b ⊔ M) {r}
    (t : Tendsto (fun n => exc (X.top n) (c n) / (ω n * κ n)) 𝓕.𝒰 (𝓝 r)) : 𝓕.dimOf κ (X.top ⊔ X.low) X.kernel - 𝓕.dimOf κ b X.kernel ≤ r := by
  have R := h.relations.realm h.filled h.tempered h.pos
  refine le_of_forall_pos_le_add fun ε e => ?_
  have := le_of_tendsto (b := 𝓕.dimOf κ b X.kernel + ε) ((h.tendsto.add (R.tendsto ⟨const_low, fun _ => inf_le_left⟩ h.bot)).sub t) <| by
    filter_upwards [R.exc_le i ε e, R.weight] with n k (p : 0 < ω n * κ n)
    rw [← add_div, ← sub_div, div_le_iff₀ p]
    have a := excess_mono₃ (sup_le_sup_left (lo n) (X.top n)) (le_refl (M n))
    rw [Hulls.excess_sup_eq_add₅, Hulls.excess_sup_eq_add₅, sup_comm (M n), sup_comm (M n)] at a
    have : exc (X.top n) (b n ⊔ M n) ≤ _ := excess_mono₃ (le_refl _) (le n)
    rw [Pi.mul_apply] at k; linarith
  linarith

theorem on_four (X : Sheaf V) (n) : (four X n).SubquotientOn (X.sites n) :=
  ⟨X.on_source n, X.on_kernel n, Class.sup _ (X.on_top n) (Class.inf _ (X.on_source n) (X.on_bot n)), X.on_bot n⟩

theorem all_mul (o : g.Off X.sites) (n) : (X.top ⊔ X.low) n ⊓ g.source n = ((X.mul g).top ⊔ (X.mul g).low) n := by
  have a := On.compl (g.on_source n) (o.disjoint n)
  simpa [Sheaf.low, inf_right_comm] using Indep.sup_inf ⟨_, X.on_top n, a⟩ ⟨_, Class.inf _ (X.on_source n) (X.on_bot n), a⟩

variable (e : ∀ᶠ n in 𝓕.𝒰, Q n = (four X n).pair) (t : Tendsto (fun n => X.rank n / κ n) 𝓕.𝒰 (𝓝 σ)) (p : 0 < σ)

include e t p

theorem mass_four (x : 𝓕.Tempered κ X.source X.kernel) (y : 𝓕.Over Y) :
    σ * mass 𝓕 (Q * twist Y) = 𝓕.dimOf κ (X.top ⊔ X.low) X.kernel Y - 𝓕.dimOf κ X.low X.kernel Y := by
  have := mul_mass e t p (Y := Y)
  simp only [lower_four, upper_four] at this
  exact this (x.mono (inside_all X).1 (inside_all X).2).toSized (x.mono const_low fun _ => inf_le_left).toSized y

theorem tendsto_mass (x : 𝓕.Tempered κ X.source X.kernel) (o : g.Off X.sites) (h : (X.mul g).Realised 𝓕 (κ * g.rank) ω M) :
    Tendsto (fun n => exc ((X.mul g).top n) ((X.mul g).low n ⊔ M n) / (ω n * (κ * g.rank) n)) 𝓕.𝒰 (𝓝 (σ * mass 𝓕 (Q * twist g.sys))) := by
  have d {N : ℕ → Ω.Sub Unit} (n) := 𝓕.dimOf_mul (κ := κ) (N := N) (Y := 1) o n X.on_kernel
  simp only [pow_unit, mul_one] at d
  rw [mass_four e t p x (.of_forall fun n => Sys.over_sys.2 ⟨g.const n, g.field n, o.pos n⟩), ← d (N := X.top ⊔ X.low) fun n => (on_four X n).top,
    ← d fun n => Class.inf _ (X.on_source n) (X.on_bot n)]
  simp only [all_mul o, inf_right_comm _ (X.bot _)]
  exact h.tendsto

theorem mass_cut_le (o : g.Off X.sites) (w : Within V g.sites b) (h : (X.mul g).Realised 𝓕 (κ * g.rank) ω M)
    (le : ∀ n, c n ≤ (X.mul g).top n ⊓ b n ⊔ ((X.mul g).low n ⊔ M n)) {r}
    (lim : Tendsto (fun n => exc ((X.mul g).top n) (c n) / (ω n * (κ * g.rank) n)) 𝓕.𝒰 (𝓝 r)) : σ * mass 𝓕 (Q * pairs (cut g b)) ≤ r := by
  let x (n) := four X n * cut g b n
  have a' (n) := (w.on n).mono (o.disjoint n).subset_compl_left
  have up (n) : (x n).upper = ((X.mul g).top ⊔ (X.mul g).low) n := by
    rw [Four.upper_mul, upper_four, ← all_mul o]; simp [Four.upper]
  have u : Inside V (fun n => (x n).upper) (X.mul g).source := by simpa only [up] using inside_all (X.mul g)
  have l : Inside V (fun n => (x n).lower) (X.mul g).source :=
    ⟨fun n => Class.inf _ (u.const n) (Class.sup _ (X.const_bot n) (w n).1), fun n => inf_le_of_left_le (u.le n)⟩
  have := mul_mass (Q := Q * pairs (cut g b)) (x := x) (κ := κ * g.rank) (e.mono fun n e => by rw [Pi.mul_apply, e]; exact Pair.pair_mul (on_four X n) (a' n))
    (t.congr fun n => (mul_div_mul_right _ _ (o.pos n).ne').symm.trans (congrArg (· / _) (congrFun o.rank_mul n).symm)) p
    (h.tempered.mono u.1 u.2).toSized (h.tempered.mono l.1 l.2).toSized .one
  rw [_root_.map_one, mul_one, funext up] at this
  have lo (n) : (X.mul g).low n ≤ (x n).lower := le_inf (le_sup_right.trans (up n).ge) (inf_le_of_right_le le_sup_left)
  exact this.trans_le (le_of_realised h l lo (fun n => (le n).trans <| (sup_assoc ..).ge.trans <|
    sup_le_sup_right (sup_le (inf_le_inf (le_sup_left.trans (up n).ge) le_sup_right) (lo n)) _) lim)

end

variable [IsRich Ω] [IsAddTorsionFree Ω.M] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed] {𝓕 : Family v.variety}
  {𝓛 : LeafFamily v} {φ : ℕ → Profile G} {X : Sheaf v.variety} {B : Fin 3 → LeafSequence 𝓕 𝓛}

noncomputable def alone {V : Variety Ω} (X : Sheaf V) : Graded V 1 where
  term _ := X
  op _ _ _ := 1
  sites := X.sites
  sites_eq _ := rfl
  const _ _ _ := Class.HasMap.one
  on_op _ _ _ := Class.HasMap.one
  maps _ _ := .of_mem fun _ => ⟨Sheaf.one_mem_homs, Class.HasMap.one⟩
  acts _ := ⟨fun _ => id, fun _ _ _ => rfl⟩

theorem exact_one (N Z : Ω.Sub Unit) {ε} (e : 0 ≤ ε) : Exact (h := 1) (fun _ _ => 1) (fun _ => N) (fun _ => Z) ε := by
  refine ⟨⊥, by simpa, fun f m z => ⟨fun _ => f {0}, 0, zero_mem _, fun I => ⟨m _, ?_⟩⟩⟩
  have := z {0}
  obtain rfl | rfl : I = ∅ ∨ I = {0} := by revert I; decide
  all_goals simp_all [koszul, ← Pi.zero_def]

variable (u : 𝓕.𝒰 = hyperfilter ℕ) (thin : IsThin S φ)

include u thin

theorem exists_shows (f : Fresh B (alone X).sites) (fair : IsMildOverVariety 𝓕 Q) (e : ∀ᶠ n in 𝓕.𝒰, Q n = (four X n).pair)
    (t : Tendsto (fun n => X.rank n / κ n) 𝓕.𝒰 (𝓝 σ)) (p : 0 < σ) (x : 𝓕.Tempered κ X.source X.kernel) (y : 𝓕.Mild Y) (h : HasExactLeafNets 𝓕 𝓛 φ κ X Y) :
    ∃ μ Z, Shows φ B f.ops σ univ (Q * twist Y) μ Z := by
  obtain ⟨s, r, q⟩ := f.exists_serves thin (fun _ _ => x) y
  have st := f.standard thin r u (fun _ _ => x) (q.symm.mild y) (.refl q.left)
    ⟨fun k => (f.graded_pieces_condition_iff thin r k).2 fun ε e => .of_forall fun n =>
        exact_one (s.top n (X.mul (partialTwigProduct φ B univ k))) (s.bot n (X.mul (partialTwigProduct φ B univ k))) (mul_pos e ((r.suits univ (e := 0) zero_le_one).unit_pos n)).le,
      fun _ d b k _ => (h.congr thin x q.symm _ d b).acyclic f (fun n j m => (f.off n j).union_right (f.pairwise n (ne_of_mem_erase m))) k⟩
  have apart (k) : s.copy.Off (partialTwigProduct φ B univ k).sites := ⟨r.off.pos, r.apart_partialTwigProduct _ k⟩
  have off (k) := (f.off_partialTwigProduct thin univ k).mul r.off (apart k)
  have unit (k) : κ * ((partialTwigProduct φ B univ k).mul s.copy).rank = (κ * ∏ j, ((B j).copy φ 0).rank) * s.copy.rank := by
    rw [(apart k).rank_mul, f.rank_partialTwigProduct thin, mul_assoc]
  have real (k) := r.suits univ (e := (0, k)) zero_le_one
  have same (k) {b : Fin 3 → ℕ → Ω.Sub Unit} (w : ∀ c, Within v.variety (B c).sites (b c)) : letI g := (partialTwigProduct φ B univ k).mul s.copy
      mass 𝓕 (Q * twist Y * ∏ c, pairs (cut ((B c).copy φ (k c)) (b c))) = mass 𝓕 (Q * pairs (cut g (univ.sup b))) ∧ Within v.variety g.sites (univ.sup b) := by
    obtain ⟨e, w⟩ := cut_prod (g := fun c => (B c).copy φ (k c)) w f.pairwise univ
    have m := cut_mul (g := s.copy) (c := ⊥) w (fun _ => ⟨Class.bot _, Class.bot _⟩) (apart k).disjoint
    rw [sup_bot_eq] at m
    rw [e, mul_right_comm, ← (fair.mul (w.isMildOverVariety_pairs_cut (f.off_partialTwigProduct thin univ k).pos (f.mild_partialTwigProduct thin univ k))).mass_congr q, mul_assoc]
    exact ⟨congrArg (mass 𝓕 <| Q * ·) m.1, m.2⟩
  refine ⟨_, _, by simpa using st.coherent, by simpa using st.grows, fun n k c => ?_, fun n k c j => ?_, fun {k} _ => ?_, fun {k b Z c} _ w l lim => ?_⟩
  · exact inf_le_of_left_le (inf_le_of_right_le ((Copy.prod_source ..).trans_le (inf_le (mem_univ c))))
  · exact (s.image_le (f.leaf_mem (mem_univ c) (0, k) j n) (Leaf.on_op ..) (r.apart n c)).1
  · have a := (same k (b := ⊥) fun _ _ => ⟨Class.bot _, Class.bot _⟩).1
    have b := tendsto_mass e t p (ω := s.ω) x (off k) (by rw [unit, ← Sheaf.mul_mul]; exact real k)
    rw [unit, ← Sheaf.mul_mul, u] at b
    rw [show univ.sup (⊥ : Fin 3 → ℕ → Ω.Sub Unit) = ⊥ from sup_bot _] at a
    exact (b.limUnder_eq.trans (congrArg (σ * ·) a.symm)).le
  · rw [(same k w).1]
    refine mass_cut_le e t p (ω := s.ω) (c := Z) (off k) (same k w).2 (by rw [unit, ← Sheaf.mul_mul]; exact real k) (fun n => ?_) ?_
    · rw [← Sheaf.mul_mul, Finset.sup_apply]; exact l n
    · rw [unit, ← Sheaf.mul_mul, u]; exact lim

end SteinbergRankThree.Picard.Modules.Count

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations Maass Hodge Filter Numbers Modules.Count

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [IsAddTorsionFree Ω.M] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  [v.Pointed] {𝓕 : Family v.variety} {𝓛 : LeafFamily v} {φ : ℕ → Profile G} {κ : ℕ → ℝ} {X : Sheaf v.variety} {L L' : ℕ → Sys Ω} {d : ℕ} {q : ℝ}

theorem isCount (u : 𝓕.𝒰 = hyperfilter ℕ) (thin : IsThin S φ) (i : 𝓕.Inverse L L') (undo : Undoes 𝓕 φ L L')
    (vol : ∀ a b : ℕ, 𝓕.dim (L ^ a * L' ^ b) = square q a b) (t : 𝓕.Tempered κ X.source X.kernel) (e : 𝓕.Over X.sys → 𝓕.Equivalent X.sys (L * L'))
    (h : ∀ a b, Deep d a b → HasExactLeafNets 𝓕 𝓛 φ κ X (L ^ a * L' ^ b)) :
    IsCount d q fun a b => 𝓕.dimOf κ (X.top ⊔ X.low) X.kernel (L ^ a * L' ^ b) - 𝓕.dimOf κ X.low X.kernel (L ^ a * L' ^ b) := by
  have mild (a b : ℕ) := (i.mild.pow a).mul (i.symm.mild.pow b)
  have lim := t.tendsto_shareOf
  obtain z | p := t.shareOf_nonneg.eq_or_lt
  · have small {N} (s : Inside v.variety N X.source) (a b) := t.dimOf_small (mild a b) s fun ε e =>
      (lim.eventually_le_const (z ▸ e)).mono fun n h => (excess_mono₃ (s.le n) le_rfl).trans ((div_le_iff₀ (t.pos n)).1 h)
    exact ⟨0, 0, 0, 0, fun a b _ => by simp [small (inside_all X), small ⟨const_low, fun _ => inf_le_left⟩]⟩
  have pos : ∀ᶠ n in 𝓕.𝒰, 0 < X.rank n := (lim.eventually_const_lt p).mono fun n => (div_pos_iff_of_pos_right (t.pos n)).1
  have o : 𝓕.Over X.sys := pos.mono fun n p => Sys.over_sys.2 ⟨X.const n, X.field n, p⟩
  let Q := pairs fun n => if 0 < X.rank n then four X n else 1
  have same : ∀ᶠ n in 𝓕.𝒰, Q n = (four X n).pair := pos.mono fun n p => congrArg Four.pair (ite_eq_left p)
  have w : 𝓕.Equivalent (whole Q) (L * L') := (o.equivalent (same.mono fun n => congrArg Pair.whole)).trans (e o)
  have fair : IsMildOverVariety 𝓕 Q := ⟨fun n _ => Four.Over.congr <| by
    dsimp only; split_ifs with p
    exacts [⟨X.const n, X.field n, (inside_all X).const n, X.const_bot n, p⟩, ⟨Class.top _, Class.bot _, Class.top _, Class.bot _, by simp⟩],
    w.symm.mild (i.mild.mul i.symm.mild)⟩
  obtain ⟨B, f, block⟩ := exists_blocks 𝓕 𝓛 (alone X).countable 3
  have pad (c) : 𝓕.Equivalent ((B c).copy φ 1).sys (L * L') := (undo.equivalent (fun n => ((B c).leaf n).mem 1) (block c).width).symm
  obtain ⟨l, z⟩ := isList_of_shows (o := f.ops) (U := {p | Deep d p.1 p.2}) thin block (fun _ _ => rfl) p i fair
    (fun p ⟨a, b⟩ => by constructor <;> dsimp <;> linarith) pad fun _ m => exists_shows u thin f fair same lim p t (mild ..) (h _ _ m)
  obtain ⟨c₀, c₁, c₂, s, k⟩ := l.isCount fair i pad w vol z
  generalize 𝓕.shareOf κ X.source X.kernel = σ at lim p
  exact ⟨σ * c₀, σ * c₁, σ * c₂, σ * s, fun a b m => (mass_four same lim p t (mild a b).over).symm.trans ((congrArg (σ * ·) (k a b m)).trans (by ring))⟩

end SteinbergRankThree.Picard.Modules.Flat
