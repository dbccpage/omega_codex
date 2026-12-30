import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.LongBoxTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.FibreIndependence

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.Fibre
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Language Filter Topology
open FormsAsCovers.Tests (Cox Sheaves RegularFrom)
open FormsAsCovers.Tests.Sheaves (thick_liesOn cost_cut_constant_pos)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso ext_ob_iff_isExt outIso isoClass_out)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] [NeZero r] [Algebra ℚ R] {P : Type} {K : Cox 𝔸 P} {reg : RegularFrom 𝔸 0} {z z' U : G}
  {O : Over 𝒜} {A : Rich (O.axes 𝔸)} {V N : IsomorphismClass (O.axes 𝔸) R} {f f' : Fibre V z z' (O.cox K) A} {a a' b η v : ℝ} {δ δ' : IsomorphismClass 𝔸 R → ℝ} {p : ℕ}

local notation "𝕋" => K.sheaves reg R
local notation "𝐅" => low (O.map 𝔸)
local notation "𝕊" => Cox.sheaves (O.cox K) A.regular R

variable (f U) in
def IsBandComplex (N : IsomorphismClass (O.axes 𝔸) R) : Prop := (∀ ρ ∈ f.𝓡, NilpotentlyAnnihilates ρ N) ∧ (𝕊).LiesOn (K.ord U) N

theorem IsBandComplex.liesOn (o : f.IsBandComplex U N) (u : f.Holds U) {y} (l : (𝕊).LiesOn (K.ord f.leg) (N.cone y)) : (𝕊).LiesOn f.special (N.cone y) :=
  u.cross l ((liesOn_iff u.nonneg).2 (((liesOn_iff u.nonneg).1 o.2).cone _))

theorem IsBandComplex.special (o : f.IsBandComplex U N) (u : f.Holds U) (p : ℕ) : (𝕊).LiesOn f.special (N.cone (f.j ^ p)) :=
  o.liesOn u (f.lies (o.1 · · |>.cone _) (fades_cone ..).of_pow)

theorem slow_j : Slow z z' f.j.g 0 := ⟨le_rfl, 1, by simp [f.deg]⟩

theorem IsBandComplex.slight (o : f.IsBandComplex U N) (u : f.Holds U) (test : (𝕋).IsTest ((𝕋).LiesOn f.special) a δ) (slight : (𝕋).Slight f.special (K.ord f.leg) (K.ord U) δ) :
    δ (𝐅 (N.cone (f.j ^ p))) = 0 := by
  have on (p) := liesOn_low reg (o.special u p)
  have add (p q : ℕ) : δ (𝐅 (N.cone (f.j ^ (p + q)))) = _ :=
    test.1 (low_ext _ (pow_add f.j p q ▸ twist_eq ((o.special u p).mono fun p _ => f.mem.1 p) ((slow_j (f := f)).pow q) ▸ cone_mul (f.j ^ p) (f.j ^ q) N)) (on p) (on _) (on q)
  obtain ⟨n, dies⟩ := (liesOn_iff u.nonneg).1 o.2
  obtain ⟨c, pos, le⟩ := slight (n * 2)
  refine abs_nonpos_iff.1 (le_of_multiples (b := c * (2 * (N.cone ((O.cox K).form f.leg)).mass)) fun k => ?_)
  have eq : δ (𝐅 (N.cone (f.j ^ (k • p)))) = k • δ (𝐅 (N.cone (f.j ^ p))) := map_nsmul (AddMonoidHom.mk' (fun p : ℕ => δ (𝐅 (N.cone (f.j ^ p)))) add) k p
  rw [← Nat.abs_cast, ← abs_mul, ← nsmul_eq_mul, ← eq, zero_mul, zero_add]
  grw [le _ (on _) (kills_low reg u.nonneg (pow_mul ((O.cox K).form U) n 2 ▸ dies.cone _)), mass_cone_low, cone_comm, mass_cone, two_mul,
    twist_eq ((o.liesOn u ((liesOn_iff f.nonneg.1).2 (fades_cone ..))).mono fun p _ => f.mem.1 p) (slow_j.pow _)]

variable (f f' U p) in
def Pair (X X' : IsomorphismClass 𝔸 R) : Prop := ∃ N, f.IsBandComplex U N ∧ f'.IsBandComplex U N ∧ 𝐅 (N.cone (f.j ^ p)) = X ∧ 𝐅 (N.cone (f'.j ^ p)) = X'

theorem Pair.euler (test : (𝕋).IsTest (fun _ => True) a δ) (X X') : Pair U f f' p X X' → δ X = δ X' := by
  rintro ⟨N, -, -, rfl, rfl⟩
  have e (f : Fibre V z z' (O.cox K) A) := test.1 (low_ext (O.map 𝔸) (ext_cone (f.j ^ p) N)) trivial trivial trivial
  simp only [pow_g, deg] at e
  linarith [e f, e f']

theorem pairs (u : f.Holds U) (u' : f'.Holds U) : Pairs f.special f'.special (K.ord U) 𝕋 (Pair U f f' p) where
  left := fun ⟨_, o, _, e, _⟩ => e ▸ liesOn_low reg (o.special u p)
  right := fun ⟨_, _, o, _, e⟩ => e ▸ ⟨liesOn_low reg (o.special u' p), liesOn_low (reg' := A.regular) reg ((liesOn_iff u.nonneg).2 (((liesOn_iff u.nonneg).1 o.2).cone _))⟩
  twist v := by
    rintro ⟨N, o, o', rfl, rfl⟩
    refine ⟨N.twist (K.deg v), ⟨(o.1 · · |>.twist _), (thick_liesOn _).twist v o.2⟩, ⟨(o'.1 · · |>.twist _), (thick_liesOn _).twist v o.2⟩, ?_, ?_⟩ <;>
      exact (congrArg _ (IsomorphismClass.cone_twist ..)).trans (low_twist (O.map 𝔸) _)
  cover {ι _ F t t'} eff le add add' eq := by
    rintro _ _ ⟨N, o, o', rfl, rfl⟩
    choose g pos e using fun i => K.of_eff (eff i)
    obtain rfl := funext e
    have own {N : (O.axes 𝔸).Mod R} : (∀ ρ ∈ insert ((O.cox K).form U) (f.𝓡 ∪ f'.𝓡), Nil ρ N.obj) ↔ f.IsBandComplex U (ob N) ∧ f'.IsBandComplex U (ob N) := by
      simp only [IsBandComplex, ← fades_ob_iff_nil, show (𝕊).LiesOn (K.ord U) (ob N) ↔ _ from liesOn_iff u.nonneg, Set.forall_mem_insert, Set.mem_union, or_imp, forall_and]; tauto
    induction N using IsomorphismClass.ind with | _ N =>
    have ext ⦃X Y Z : (O.axes 𝔸).Mod R⦄ (k : IsExt X Y Z) (x y z) :=
      And.intro (add (low_ext _ (cone_ext (f.j ^ p) (ext_ob_iff_isExt.2 k))) (liesOn_low reg ((own.1 x).1.special u p)) (liesOn_low reg ((own.1 y).1.special u p))
        (liesOn_low reg ((own.1 z).1.special u p))) (add' (low_ext _ (cone_ext (f'.j ^ p) (ext_ob_iff_isExt.2 k))) (liesOn_low reg ((own.1 x).2.special u' p))
          (liesOn_low reg ((own.1 y).2.special u' p)) (liesOn_low reg ((own.1 z).2.special u' p)))
    refine cover A (p := fun N => t (𝐅 ((ob N).cone (f.j ^ p))) = t' (𝐅 ((ob N).cone (f'.j ^ p)))) ((f.finite.union f'.finite).insert _) (fun N z => ?_)
      (fun _ _ _ k x y z _ _ => by linarith [(ext k x y z).1, (ext k x y z).2]) ((O.cox K).form <| g ·) (fun i N k n => ?_) N (own.2 ⟨o, o'⟩) ?_
    · have k ρ (_ : ρ ∈ insert ((O.cox K).form U) (f.𝓡 ∪ f'.𝓡)) := (Tests.Mods.nilClass ρ).fin.zero z
      have := ext (.id_zero N z) k k k
      linarith [this.1, this.2]
    · have on y := liesOn_low (reg' := A.regular) reg ((liesOn_iff (K := O.cox K) (pos i)).2 ((fades_ob_iff_nil.2 n).cone y))
      exact eq i _ _ ⟨_, (own.1 k).1, (own.1 k).2, rfl, rfl⟩ (on _) (on _)
    have sum (s : Finset ι) : 0 ≤ (O.cox K).ord (∑ i ∈ s, g i) := (Finset.sum_nonneg fun i _ => pos i).trans (map_sum ..).ge
    have prod (s : Finset ι) : ∏ i ∈ s, (O.cox K).form (g i) = (O.cox K).form (∑ i ∈ s, g i) := by
      induction s using Finset.cons_induction with
      | empty => exact (Cox.form_zero _).symm
      | cons i s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, (O.cox K).form_add (pos i) (sum s)]
    exact prod _ ▸ fades_ob_iff_nil.1 ((liesOn_iff (sum _)).1 (o.2.mono fun p _ => le.trans (map_sum K.ord ..).ge p))

theorem near_pow {y : Form O.deg} {s} (m : f.Meets y) (h : Near 𝕋 f.special f.wide s η (𝐅 (f.box y))) (pos : 0 < p) :
    Near 𝕋 f.special f.wide (p • s) (p * η) (𝐅 ((V.cone y).cone (f.j ^ p))) := by
  have on := m.box
  rw [box, cone_comm] at h on
  induction p, pos using Nat.le_induction with
  | base => simpa using h
  | succ p _ ih =>
    rw [pow_succ', succ_nsmul', Nat.cast_succ, add_one_mul, add_comm _ η]
    exact h.ext (low_ext _ (twist_eq on ((slow_j (f := f)).pow p) ▸ cone_mul f.j (f.j ^ p) _)) ih

theorem near_made {y : Form O.deg} {s t} (m : f.Meets y) (u : f.Holds U) (h : Made IsomorphismClass.Ext s t N) (own : ∀ N ∈ s, f.IsBandComplex U N)
    (bad : ∀ N ∈ t, NilpotentlyAnnihilates y N ∧ ∀ ρ ∈ f.𝓡, NilpotentlyAnnihilates ρ N) (le : tot t (fun N => N.mass + (N.twist (-(p • z))).mass) ≤ η) :
    Near 𝕋 f.special f.wide (s.map fun N => 𝐅 (N.cone (f.j ^ p))) η (𝐅 (N.cone (f.j ^ p))) :=
  ⟨_, h.map _ fun _ _ _ e => low_ext _ (cone_ext _ e), Multiset.forall_mem_map_iff.2 fun N k => liesOn_low reg ((own N k).special u p),
    Multiset.forall_mem_map_iff.2 fun N k => liesOn_low reg (m ((bad N k).2 · · |>.cone _) (fades_cone ..).of_pow ((bad N k).1.cone _)),
    (tot_map ..).trans_le (le.trans' (tot_le fun N _ => (mass_low _).trans_le (by simpa only [pow_g, f.deg] using mass_cone (M := N) (y := f.j ^ p))))⟩

theorem Seq.hasMean {y s s'} (nef : A.nef = K.nef) (x : f.Seq y b) (x' : f'.Seq y b) (u : f.Holds U) (u' : f'.Holds U) (tail : f.Tail y U)
    (test : (𝕋).IsTest ((𝕋).LiesOn f.special) a δ) (test' : (𝕋).IsTest ((𝕋).LiesOn f'.special) a' δ') (eq : ∀ p X X', Pair U f f' p X X' → δ X = δ' X')
    (h : f.Rep reg y s) (h' : f'.Rep reg y s') (mean : HasMean (T := 𝕋) deep depth s δ v) : HasMean (T := 𝕋) deep depth s' δ' v := by
  obtain ⟨e, ⟨me, ε, se, zero⟩, div⟩ := tail
  obtain ⟨my, β, sy, lim⟩ := x
  obtain ⟨b₀, top⟩ := lim.bddAbove_range
  obtain ⟨C, split⟩ := exists_global nef u (f.finite.union f'.finite) (fun ρ m => m.elim (f.dies ρ) (f'.dies ρ)) b₀
  obtain ⟨⟨η, p, h⟩, η', q, h'⟩ := And.intro h h'
  have k := (tendsto_deep zero 1).const_mul C
  refine Tendsto.congr_dist mean (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (by
    simpa only [mul_zero, add_zero] using ((p.add k).const_mul (a * (1 + 4 * (𝕋).cost 1))).add ((q.add k).const_mul (a' * (1 + 4 * (𝕋).cost 1)))))
  filter_upwards [h, h'] with i h h'
  obtain ⟨p, pos, σ, t, made, like, good, small⟩ := split (sy i.1) (top ⟨_, rfl⟩) (se i.1) (me _) (div _) _ i.2.succ_pos
  simp only [Multiset.mem_add] at like
  have own (N) (m : N ∈ σ) : f.IsBandComplex U N ∧ f'.IsBandComplex U N := ⟨⟨((like N (.inl m)).2 · <| .inl ·), good N m⟩, ((like N (.inl m)).2 · <| .inr ·), good N m⟩
  have l := (near_pow ((my _).pow _) h pos).unique (f.swaps reg) test
    (near_made (my i.1) u made (own · · |>.1) (fun N m => (like N (.inr m)).imp_right (· · <| .inl ·)) small)
  have l' := (near_pow ((x'.1 _).pow _) h' pos).unique (f'.swaps reg) test'
    (near_made (x'.1 i.1) u' made (own · · |>.2) (fun N m => (like N (.inr m)).imp_right (· · <| .inr ·)) small)
  rw [tot_map, tot_nsmul] at l l'
  rw [tot_congr fun N m => eq p _ _ ⟨N, (own N m).1, (own N m).2, rfl, rfl⟩] at l
  have := depth_pos i
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos this, div_le_iff₀ this, ← mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ).2 pos)]
  nth_rw 1 [← Nat.abs_cast p]
  rw [← abs_mul, mul_sub]
  exact (abs_sub_le ..).trans ((add_le_add l ((abs_sub_comm ..).trans_le l')).trans_eq (by simp only [depth, Pi.one_apply, Nat.succ_eq_add_one]; field_simp))

end FormsAsCovers.Summit.Fibres.Finer.Fibre
