import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.OperatorLimits
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.LocalSections
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.AnnulusRing

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} [m.AtLeastTwo] {D E : Divisor (m + 1)}
  {X : Region L} {V : ℕ → Finset Rim} {d : ℕ → Leaf.Side → ℝ} {S T : ℕ × ℕ → L.Fun} {t θ ε B : ℝ}
open Stage (Blocks mix)

variable (X V d) in
structure FineListLimitData where
  𝒰 : Ultrafilter (ℕ × ℕ)
  tendsto : Tendsto Prod.fst 𝒰.1 X.𝒦
  pow : ValuedPow 𝒰 1 K
  [isScaled : IsScaled pow]
  view : View X.Z 𝒰.1
  finer {P : Look X.Z X.𝒦 → Prop} : (∀ᶠ v in finerModuliFilter X.Z X.𝒦, P v) → P ⟨_, 𝒰, Prod.fst, tendsto, view⟩
  list (i : ℕ × ℕ) : L.Listing (gauss m) (V i.1)
  long {P : ∀ k, L.Listing (gauss m) (V k) → Prop} : (∀ k, ∀ᶠ Y in L.long _ _, P k Y) → ∀ᶠ i in 𝒰, P i.1 (list i)
  small {P : ℕ → Set G × ℝ → Prop} : (∀ k, ∀ᶠ p in Stokes.fine G, P k p) → ∀ᶠ i in 𝒰, P i.1 (view.U i, view.r i)
  fine (i) : Fine (list i) X.Z.O (view.U i, view.r i)
  set : Set (Pt (m + 1))
  margin : ℝ
  margin_pos : 0 < margin
  inner : X.A.Inner margin ∅ set
  holds (k) : ∀ c ∈ V k, X.A.Holds margin c
  subset : ∀ᶠ i in 𝒰, ∀ j, (list i).piece j ⊆ set
  (scale total : Bop K)
  proj_scale : Bop.IsProj scale ∧ scale.On L.sitesᶜ ∧ 0 < scale.rank
  proj_total : Bop.IsProj total ∧ total.On (L.sites ∪ X.sites) ∧ 0 < total.rank
  on_scale : scale.On X.sites
  block (i) : (list i).J → Bop K
  blocks (i) : Blocks (L.sites ∪ X.sites) (block i)
  sum_block (i) : ∑ j, block i j = 1
  apart : ∃ R ⊆ X.sites, total.On R ∧ ∀ i j, (block i j).On Rᶜ
  jets (i) : (list i).Jets (d i.1) (L.sites ∪ X.sites) scale (block i · * total)
  rank (i j) : (block i j * total).rank = listUnit L * scale.rank * ((list i).share ((list i).leaves j) * ((list i).rim j).volume m (d i.1))

namespace FineListLimitData
attribute [instance] isScaled
variable (P : FineListLimitData X V d)

instance : Grows P.𝒰.1 := ⟨_, X.grows.out.choose_spec.comp P.tendsto⟩

def unit : ℝ := listUnit L * P.scale.rank
theorem unit_pos : 0 < P.unit := mul_pos (listUnit_pos L) P.proj_scale.2.2

theorem commute_total (i j) : Commute P.total (P.block i j) := let ⟨_, _, a, b⟩ := P.apart; a.commute (b i j) disjoint_compl_right

theorem block_read (i j S) : P.block i j * (P.jets i j).read S = (P.jets i j).read S := by
  rw [← (P.jets i j).mul_read, ← mul_assoc, ← mul_assoc, ((P.blocks i).proj j).idem]

def read (i : ℕ × ℕ) : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K := ∑ j, (P.jets i j).read

theorem read_eq (i S) : P.read i S = mix (P.block i) fun j => (P.jets i j).read S := by simp [read, mix, block_read]

variable (W) in
def zone : Set (Pt (m + 1)) := {z ∈ P.set | ∀ l ∈ W, z.wall l.1 l.2 = 1}

theorem interior : Interior X.A W (P.zone W) :=
  ⟨_, P.margin_pos, P.inner.1.subset (sep_subset ..), 1, one_pos, fun _ h => ⟨(P.inner.2.choose_spec.2 h.1).1, fun l i => (h.2 l i).ge⟩⟩

variable (W) in
theorem eventually_zone [Fence W] : ∀ᶠ i in P.𝒰, ∀ j, (P.list i).piece j ⊆ P.zone W ∧ (P.list i).point j ∈ X.Z.O ×ˢ P.zone W := by
  filter_upwards [P.subset, P.long fun _ => eventually_generic fun c _ => generic_walls W c] with i a b j
  have : _ ⊆ P.zone W := subset_inter (a j) (b j)
  exact ⟨this, ((P.fine i j).1 ((P.list i).point_mem j).1).1, this ((P.list i).point_mem j).2⟩

def diag (a : X.forms) (i : ℕ × ℕ) : Bop K := mix (P.block i) fun j => a.1 i.1 ((P.list i).point j)

theorem _root_.SteinbergForms.Filling.Stokes.Region.on_form (a : X.forms) (k x) : (a.1 k x).On (L.sites ∪ X.sites)ᶜ :=
  compl_union L.sites _ ▸ ((AnnulusStageData.tame a.2.1.1).off k x).inter (a.2.1.2 k x)

@[fun_prop] theorem limited_diag (a) : Limited P.𝒰 (P.diag a) :=
  let ⟨_, h⟩ := (AnnulusStageData.tame a.2.1.1).deep P.interior
  limited ((P.eventually_zone (coords m)).mp ((P.tendsto.eventually h).mono fun i h z => (P.blocks i).deep fun j => h _ (z j).2))

def values : X.forms →+* Bop P.pow.K := .mk' ⟨⟨fun a => limitBoundedOperator _ (P.diag a), by unfold diag; simp [Stage.mix_const, P.sum_block]⟩, fun a b =>
  (congrArg _ (funext fun i => ((P.blocks i).mix_mul_mix (fun _ => Region.on_form ..) _).symm)).trans (limitBoundedOperator_mul _ (P.limited_diag a) (P.limited_diag b))⟩
  fun a b => (congrArg (limitBoundedOperator _) (show P.diag (a + b) = fun i => P.diag a i + P.diag b i by ext1; simp [diag, mix, mul_add, Finset.sum_add_distrib])).trans (limitBoundedOperator_add _ (P.limited_diag a) (P.limited_diag b))

theorem sum_rank (i) : ∑ j, (P.block i j).rank = 1 := by simp [← (P.blocks i).rank_sum, P.sum_block]

theorem deep_values {a : X.forms} {φ} (h : X.AnnulusValuationGe a.1 φ) (l : ∀ x, x.2 ∈ P.zone (coords m) → t ≤ φ x) : Deep t (P.values a) :=
  deep_lim_of_small _ (P.limited_diag a) fun ε p => by
    filter_upwards [P.eventually_zone (coords m), P.tendsto.eventually (h (P.interior.ask t ε))] with i z h
    have := (P.blocks i).small (z := fun j => a.1 i.1 ((P.list i).point j)) (L.countable.union X.countable) (fun _ => Region.on_form ..) fun j =>
      (h _ (z j).2).mono (le_min (sub_le_self t p.le) (sub_le_sub_right (l _ (z j).2.2) ε)) le_rfl
    rwa [← Finset.mul_sum, sum_rank, mul_one] at this

variable (W D) in
def Within (B : ℝ) (S : ℕ × ℕ → L.Fun) : Prop := ∀ q : Request X.A W, ∀ᶠ i in P.𝒰, Good q D B (S i)

def lim (S : ℕ × ℕ → L.Fun) : Bop P.pow.K := limitBoundedOperator _ fun i => P.read i (S i)

variable [Fence W]

variable (W) in
theorem eventually_read : ∀ᶠ i in P.𝒰, ∀ (S : L.Fun) t, S.IsBoundedByPow univ (P.zone W) (fun _ => pw t) → Deep t (P.read i S) :=
  (P.eventually_zone W).mono fun i z _ _ h => P.read_eq .. ▸ (P.blocks i).deep fun j => deep_iff_nnnorm_le_power.2 ((P.jets i j).le (h.onto fun _ k => (z j).1 k.1))

variable {P} in
theorem Within.deep (h : P.Within W D B S) (p : D ∈ poles W) : ∀ᶠ i in P.𝒰, Deep (-B) (P.read i (S i)) := by
  filter_upwards [P.eventually_read W, h (P.interior.ask 0)] with i r g
  exact r _ _ (g.2.weaken fun z k => by simp [P.interior.divisorWeight_eq_powNeg_of_interior p k, low_eq_zero k.2 p])

omit [Fence W] in
theorem lim_times {x} (h : Limited P.𝒰 fun i => P.read i (S i)) (k : Limited P.𝒰 x) : P.lim (times S x) = P.lim S * limitBoundedOperator _ x := by
  simpa [lim, times] using limitBoundedOperator_mul P.pow h k

omit [Fence W] in
theorem read_weak {i} {F S : L.Fun} {x : Bop K} (a b : X.forms) (o : F.On X.sitesᶜ) (h : ∀ j, let y := (P.list i).point j
      Weak (y.1 • P.view.U i) (blob y.2 (P.view.r i)) ε (pw θ) (L.left (a.1 i.1 y) (op x • F) - L.left (b.1 i.1 y) S)) :
    ∃ g f, Small θ ε (P.diag a i * P.read i F * g • x - P.diag b i * P.read i ((L.copy g f).map S)) := by
  choose e near le using h
  choose R cR oR using fun j => (e j).exists_on
  choose Q _ cQ oQ using fun a : X.forms => AnnulusStageData.mem_sited a.2.1.1 i.1
  obtain ⟨U, cU, oU⟩ := F.exists_on
  obtain ⟨g, fix, away⟩ := Limit.exists_perm_away (L.countable.union ((cU.union ((cQ a).union (cQ b))).mono (sdiff_subset (t := X.sites)))) (countable_iUnion cR)
    (X.countable.mono (sdiff_subset (t := L.sites))) (by grind)
  have f s k := fix s (.inl k)
  let t := L.copy g f
  have this (j) : let y := (P.list i).point j
      Small θ (ε * (P.block i j).rank) (a.1 i.1 y * (P.jets i j).read F * g • x - b.1 i.1 y * (P.jets i j).read (t.map S)) := by
    have l := (le_copy f).2 ((le j).onto (P.fine i j).2 ((P.fine i j).1.trans inter_subset_right))
    have off (a : X.forms) (y) := (AnnulusStageData.tame a.2.1.1).off i.1 y
    rw [t.left _ (near j).off, map_sub, t.left _ (off ..), t.left _ (off ..), t.smul, (oU.inter o).copy_eq f (by grind),
      ((oQ a _).inter (a.2.1.2 ..)).fixed (by grind), ((oQ b _).inter (b.2.1.2 ..)).fixed (by grind)] at l
    have n : (g • e j).On L.sitesᶜ := by simpa [image_compl_eq g.bijective, Site.image_of_fix f] using (near j).off.perm g
    refine ((Weak.read (P.jets i j) ⟨(n.inter (((oR j).perm g).mono ((image_mono (subset_iUnion R j)).trans away))).mono (by grind), (near j).deep.perm g,
      by simpa [smul_sub] using (Bop.rank_perm g _).trans_le (near j).rank⟩ (((P.blocks i).on j).mul P.proj_total.2.1) l).mono le_rfl
      (mul_le_mul_of_nonneg_left (Bop.rank_mul_le_left ..) ((Bop.rank_nonneg _).trans (near j).rank))).of_eq ?_
    simp [(P.jets i j).read_left _ (Region.on_form ..)]
  have e (a : X.forms) (S) : P.diag a i * P.read i S = ∑ j, a.1 i.1 ((P.list i).point j) * (P.jets i j).read S := by
    rw [read_eq, diag, (P.blocks i).mix_mul_mix fun _ => Region.on_form ..]
    exact Finset.sum_congr rfl fun j _ => by rw [(((P.blocks i).on j).commute (Region.on_form ..) disjoint_compl_right).left_comm, block_read]
  exact ⟨g, f, by simpa [e, ← Finset.mul_sum, sum_rank, Finset.sum_mul] using Small.sum (F := .univ) fun j _ => this j⟩

theorem lattice_le (p : D ∈ poles W) {M} (h : ∀ F, P.Within W D 0 F → (∀ i, (F i).On X.sitesᶜ) → (P.lim F).lattice ≤ M) (w : P.Within W D 0 S) :
    (P.lim S).lattice ≤ M := by
  refine lattice_lim_le _ (by simpa using w.deep p) (fun θ ε e => ?_) le_rfl
  have p' : D ⊔ 0 ∈ poles W := (Finsupp.mem_supported' ..).2 fun l i => by simp [(Finsupp.mem_supported' ..).1 p l i]
  obtain ⟨r, k, span⟩ := exists_spanning L p' (deg_nonneg le_sup_right) 0 (P.interior.ask θ ε)
  have this (S : L.Fun) : ∃ F : ℕ → L.Fun, (∀ j, (F j).On X.sitesᶜ ∧ ∀ C, Stable C → C S → C (F j)) ∧ (Good r D 0 S → ∃ (x : Bop K) (u : ℕ → Bop K), Shrinks x ε ∧
      (∀ j, Deep 0 (u j)) ∧ (op x • S - ∑ j ∈ .range k, op (u j) • F j).IsBoundedByPow univ (P.zone W) fun _ => pw θ) := by
    obtain g | g := em' (Good r D 0 S)
    · exact ⟨0, fun _ => ⟨.zero, fun _ h _ => h.zero⟩, (absurd · g)⟩
    obtain ⟨F, j, lt, like, span⟩ := span (fun F => ∀ C, Stable C → C S → C F) fun _ h => (h _ Good.stable g).widen p p' le_sup_left le_rfl
    choose R cR oR using fun j => (F j).exists_on
    obtain ⟨g, f, away⟩ := Limit.exists_perm_away L.countable (countable_iUnion cR) (X.countable.mono (sdiff_subset (t := L.sites))) (by grind)
    let t := L.copy g f
    obtain ⟨x, u, sx, du, le⟩ := span (t.map.symm S) fun C s c => (s.copy f).1 (by simpa [t])
    refine ⟨fun i => if i < j then t.map (F i) else 0, fun i => ?_, fun _ => ⟨_, _, sx.perm g, fun i => (du i).perm g, ?_⟩⟩
    · dsimp only; split
      exacts [⟨(t.on_iff.2 (oR i)).mono (((image_mono (subset_iUnion R i)).trans away).trans (by grind)), fun C s c => (s.copy f).2 (like i ‹_› C s c)⟩,
        ⟨.zero, fun _ h _ => h.zero⟩]
    · simpa [t.smul, t, ← Finset.sum_filter, show {i ∈ Finset.range k | i < j} = .range j by grind] using (le_copy f).2 le
  choose! F like x u sx du le using this
  have good (j) : P.Within W D 0 (fun i => F (S i) j) := fun q => (w q).mono fun i => (like (S i) j).2 _ Good.stable
  have deep (j) := (w r).mono fun i g => du (S i) g j
  refine ⟨fun i => ∑ j ∈ .range k, P.read i (F (S i) j) * u (S i) j, x ∘ S, ?_, ?_⟩
  · rw [limitBoundedOperator_sum _ _ fun j _ => (limited ((good j).deep p)).mul (limited (deep j))]
    exact (Bop.lattice_le_sup_iff.2 ⟨_, fun j => deep_zero_iff.1 (deep_lim _ (deep j)), Finset.sum_congr rfl fun j _ =>
      limitBoundedOperator_mul _ (limited ((good j).deep p)) (limited (deep j))⟩).trans (Finset.sup_le fun j _ => h _ (good j) fun _ => (like ..).1)
  filter_upwards [w r, w.deep p, P.eventually_read W] with i g d read
  have : Deep θ (P.read i (S i) * x (S i) - ∑ j ∈ .range k, P.read i (F (S i) j) * u (S i) j) := by simpa using read _ _ (le _ g)
  exact ⟨by simpa using (d.mul (deep_zero_iff.2 (sx _ g).norm_le) (by simp)).sub (this.mono θ.cast_nonneg), sx _ g, this.small e.le⟩

theorem exists_greatest (p : D ∈ poles W) : ∃ S, P.Within W D 0 S ∧ ∀ T, P.Within W D 0 T → (P.lim T).lattice ≤ (P.lim S).lattice := by
  have upper (S : ℕ → _) (h : ∀ j, P.Within W D 0 (S j)) : ∃ T, P.Within W D 0 T ∧ ∀ j, (P.lim (S j)).lattice ≤ (P.lim T).lattice := by
    obtain ⟨N, top, H⟩ := exists_slow (P := fun k i => ∃ T, Good (.nth k : Request X.A W) D 0 T ∧ ∀ j < k, (P.read i (S j i)).lattice ≤ (P.read i T).lattice) fun k =>
      ((Finset.range k).eventually_all.2 fun j _ => h j (.nth k)).mono fun i g => by
        obtain ⟨a, e⟩ := Bop.exists_lattice ((Finset.range k).sup fun j => (P.read i (S j i)).lattice) (Finset.sup_induction (p := fun M : K.Mod Unit => ValuedField.Within M (ValuedField.ball 0))
          (by within) (fun _ _ _ _ => by within) fun _ _ => Bop.lattice_within_ball ..)
        obtain ⟨u, n, rfl⟩ := Bop.lattice_le_sup_iff.1 e.le
        exact ⟨_, Finset.sum_induction _ _ (fun _ _ => Good.stable.add) Good.stable.zero fun j m => Good.stable.smul (g j m) (n j), fun j l =>
          (Finset.le_sup (f := fun j => (P.read i (S j i)).lattice) (Finset.mem_range.2 l)).trans (by simp [← e])⟩
    obtain ⟨T, H⟩ := H.choice
    have w : P.Within W D 0 T := fun q => (top.eventually q.le_nth).mp (H.mono fun _ h => h.1.mono)
    refine ⟨T, w, fun j => ?_⟩
    obtain ⟨u, k⟩ := ((top.eventually_gt_atTop j).mp (H.mono fun _ h l => Bop.lattice_le_iff.1 (h.2 j l))).choice
    have a := limited (w.deep p); have b := limited (k.mono fun _ h => deep_zero_iff.2 h.1)
    exact Bop.lattice_le_iff.2 ⟨_, norm_limitBoundedOperator_le _ (k.mono fun _ => And.left), (limitBoundedOperator_congr _ (k.mono fun _ => And.right) (limited ((h j).deep p))).trans (limitBoundedOperator_mul _)⟩
  have ne : Nonempty {S // P.Within W D 0 S} := ⟨0, fun _ => .of_forall fun _ => Good.stable.zero⟩
  choose S big using fun k : ℕ => exists_lt_of_lt_ciSup (sub_lt_self (⨆ S : {S // P.Within W D 0 S}, (P.lim S).len k.unpair.1) (k.unpair.2.one_div_pos_of_nat (α := ℝ)))
  obtain ⟨T, w, le⟩ := upper _ fun k => (S k).2
  refine ⟨T, w, fun T' w' => ?_⟩
  obtain ⟨U, u, l⟩ := upper (fun | 0 => T | _ => T') (by rintro (_ | _) <;> assumption)
  refine (l 1).trans (le_of_depths (Bop.lattice_within_ball ..) fun θ ε e => ?_)
  obtain ⟨k, lt⟩ := exists_nat_one_div_lt e
  have a := big (Nat.pair θ k); simp only [Nat.unpair_pair] at a
  have b := le_ciSup (f := fun S : {S // P.Within W D 0 S} => (P.lim S).len θ) ⟨_, forall_mem_range.2 fun S =>
    ValuedField.len_mono_left (Bop.deep_iff.1 (deep_lim _ (S.2.deep p))) (ValuedField.ball θ)⟩ ⟨U, u⟩
  have c : _ = _ + (P.lim T).len θ := ValuedField.len_eq_of_le_left (l 0) (ValuedField.ball θ) (Bop.lattice_within_ball ..)
  linarith! [Bop.len_le_of_lattice (le (Nat.pair θ k)) θ]

end FineListLimitData
end SteinbergForms.Filling.Stokes
