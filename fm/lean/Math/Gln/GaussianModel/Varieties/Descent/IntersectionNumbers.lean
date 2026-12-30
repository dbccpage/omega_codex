import Gln.GaussianModel.Varieties.Descent.Cycle
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
open GaussianFoundations (Site)
variable {F F' R J ν : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {γ' : Germs F' R}
  {K : Smoother R S} {v w : Window R S γ.n} {A : Arm γ K v} {E : Extension γ γ'} {T T' : Set Site} {X X' : Submodule (UltraPower R γ'.filter) (UltraPower R γ'.filter)}
  {V : Problem S F' Unit} {W W' : Problem (S.prod S) F' Unit} {a₀ b : ℕ}
local notation "𝕍" => UltraPower R γ'.filter

omit [Algebra Qbar F'] in
theorem liesOn_smul (l : V.LiesOn T) (g : Sym) (sub : g '' T ⊆ T') : (V.map (g • ·)).LiesOn T' := Set.forall_mem_image.2 fun c m a => ((l c m a).image g).mono sub

theorem lies_meet {mark : S.Mark → Submodule 𝕍 𝕍} (c : V.Countable) (a : ∀ c, Lies T (mark c)) (l : V.LiesOn T) : Lies T (meet mark γ'.emb V) :=
  have := c.to_subtype; lies_iInf fun c => lies_pre (a _) (γ'.emb.lies_iff.2 (l c c.2 ()))

theorem keeps_meet {mark : S.Mark → Submodule 𝕍 𝕍} {o} (a : ∀ c, o ∈ keeping (mark c)) (l : V.LiesOn T) (k : Lies T' o) (d : Disjoint T' T) : o ∈ keeping (meet mark γ'.emb V) :=
  fun _ m => mem_meet.2 fun c h => (commute_lies k (γ'.emb.lies_iff.2 (l c h ())) d).right_comm _ ▸ a _ _ (mem_meet.1 m c h)

private theorem pairwise_four {G Y D P Q : Set Site} (a : G ⊆ (Y ∪ D)ᶜ) (b : P ⊆ Y) (c : Q ⊆ Y) (d : Disjoint P Q) :
    Pairwise fun i j => Disjoint (![G, (Y ∪ G)ᶜ, P, Q] i) (![G, (Y ∪ G)ᶜ, P, Q] j) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp <;> grind

theorem countable_zones [Countable ν] (s : ν → Slot A E) (z) : (zones s z).Countable := Set.countable_iUnion fun _ => ((Set.countable_range _).mono zone_subset).image _

namespace Slot
variable (s t : Slot A E) (w V W)
abbrev sites := s.home ∪ s.g '' .range A.frame

abbrev solutionMeet := meet (s.marks w) γ'.emb (V.map (s.g • ·)) ⊓ s.success w
abbrev trialPairSubspace := meet (mark₂ (s.marks w) (t.marks w)) γ'.emb (W.map (s.g • ·)) ⊓ (s.success w ⊓ t.success w)

variable {w V W} [Nonempty S.ι] (e : A.Ends w)
include e

theorem lies_success : Lies s.sites (s.success w) := by
  rw [success, ← inf_of_le_right (a := (s.var A.m).deg K.centre) (b := along _ (A.tail w _))
    (by rw [s.var_eq A.m_sites]; exact (along_mono (inf_le_left.trans inf_le_left)).trans along_span.le), ← inf_assoc]
  exact lies_inf (s.lies_head.mono (Set.union_subset_union_right _ (Set.image_mono zone_subset))) ((s.lies_tail e _).mono ((Set.image_mono zone_subset).trans Set.subset_union_right))

theorem lies_trialPairSubspace (c : W.Countable) (l : W.LiesOn (zone A.frame {4})) (a : s.sites ⊆ T) (b : t.sites ⊆ T) : Lies T (s.trialPairSubspace w W t) :=
  have f {s : Slot A E} {z} (a : s.sites ⊆ T) := (Set.image_mono (zone_subset (s := z))).trans (Set.subset_union_right.trans a)
  lies_inf (lies_meet (c.image _) (fun _ => lies_sup (((s.port e K.centre_mem).lies.2 _).mono (f a)) (((t.port e K.centre_mem).lies.2 _).mono (f b))) (liesOn_smul l _ (f a)))
    (lies_inf ((s.lies_success e).mono a) ((t.lies_success e).mono b))
end Slot

variable [Nonempty S.ι] [RamanujanBound.IsHard (lin R)] [AlgClosed R]

namespace Compatible
variable (e : A.Ends w)
include e

private theorem actions [Fintype ν] [DecidableEq ν] {s : ν → Slot A E} (h : Compatible s) (k) {x} (m : x ∈ w.actions (zone A.frame {0, 2}) γ.filter) :
    Lies (zones s {3, 0, 2}) ((s k).β x) ∧ ∀ l c, (s k).β x ∈ keeping ((s l).marks w c) := by
  have o : Lies (zone A.frame {3, 0, 2}) x := Lies.mono (w.actions_lies m) (e.sites ▸ zone_union.subset)
  refine ⟨lies_zones k o, fun l c => ?_⟩
  obtain rfl | n := eq_or_ne l k
  · rw [(s l).spect (o.mono zone_subset)]; exact keeps_along _ (w.actions_keep (e.sites ▸ zone_disjoint) c m)
  · exact keeps_apart ((((s l).port e K.centre_mem).lies.2 c).apart ((s k).lies_zone o) ((h.disjoint n).mono (Set.image_mono zone_subset) (Set.image_mono zone_subset)))

variable (low : ∀ k, a₀ ≤ w.a k)
include low

theorem isTrial {s : Slot A E} (h : Compatible fun _ : Unit => s) (r : γ'.RegularFrom a₀ V) (l : V.LiesOn (zone A.frame {4})) :
    IsTrial w (fun _ : Unit => s) (meet (s.marks w) γ'.emb (V.map (s.g • ·))) := by
  refine ⟨h, by simp, e, inferInstance, lies_meet (r.1.image _) (fun c => ((s.port e K.centre_mem).lies.2 c).mono (zone_le (s := fun _ => s) ())) (liesOn_smul l _ (zone_le (s := fun _ => s) ())),
    fun k x m => keeps_meet ((h.actions e k m).2 ()) (liesOn_smul l _ (zone_le (s := fun _ => s) (z' := {4}) ())) (h.actions e k m).1 h.zones_disjoint, fun i g a b => ?_⟩
  obtain ⟨w', sites, wa, L, -, var, marks⟩ := s.exists_window e
  replace a : 1 ≤ g () := a ()
  replace b := b ()
  refine Acyclic.congr (var ▸ (w'.defect_iff (s := g ()) (liesOn_smul l s.g (sites ▸ (Set.disjoint_image_of_injective s.g.injective zone_disjoint).subset_compl_right)) (by omega)
    (by simp at b; grind only [Smoother.len])).1 ((regular_smul (X := S.var Qbar) r _).1.2 _ fun k => le_add_of_le_of_nonneg (wa ▸ low k) (by positivity))) fun k _ => ?_
  rw [degs, iInf_unique, ← marks]; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]; rfl

theorem isTest₂ {s : Fin 2 → Slot A E} (h : Compatible s) (r : γ'.RegularFrom a₀ W) (l : W.LiesOn (zone A.frame {4})) : IsTest s ((s 0).trialPairSubspace w W (s 1)) := by
  rw [Slot.trialPairSubspace, ← iInf_two fun k => (s k).success w]
  have o k c := (((s k).port e K.centre_mem).lies.2 c).mono (zone_le (z' := {3, 4}) k)
  have lies := lies_meet (mark := mark₂ ((s 0).marks w) ((s 1).marks w)) (r.1.image _) (fun _ => lies_sup (o 0 _) (o 1 _)) (liesOn_smul l (s 0).g (zone_le 0))
  have keeps k x m := have a := h.actions e k (x := x) m
    keeps_meet (mark := mark₂ ((s 0).marks w) ((s 1).marks w)) (fun _ => keeping_sup (a.2 0 _) (a.2 1 _)) (liesOn_smul l (s 0).g (zone_le (z' := {4}) 0)) a.1 h.zones_disjoint
  refine IsTrial.isTest ⟨h, by simp, e, inferInstance, lies, fun k => keeps k _, fun i g lo hi => ?_⟩
  refine (((h.free (fun _ => ⟨e.1, e.2, e.3⟩) subset_rfl).1.vars.segre (p := 0) (q := 1) (fun k j => keeps k _ (w.ops_subset (.inl ⟨j, rfl⟩))) (segre_onto _ _ _ _) g).2 i (by omega)) fun a la b lb => ?_
  have box k : (g + (a : ℤ) • Pi.single i 1 + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 2 → ℤ) k ∈ Set.Ico 0 (K.len - (S.prod S).width : ℤ) := by
    have lo := lo k; have hi := hi k
    clear * - lo hi la lb
    fin_cases i <;> fin_cases k <;> simp [Smoother.len] at * <;> omega
  generalize (g + (a : ℤ) • Pi.single i 1 + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 2 → ℤ) = t at box
  choose w' sites wa L _ var marks using fun k => (s k).exists_window e
  have d := (h.disjoint zero_ne_one).mono (Set.image_mono (zone_subset (s := {3}))) (Set.image_mono (zone_subset (s := {3})))
  have big k j : a₀ ≤ (w' k).a j + t k := le_add_of_le_of_nonneg (wa k ▸ low j) (mod_cast (box k).1)
  have := ((w' 0).defect_pair (w' 1) (s := t 0) (t := t 1) (by rwa [sites, sites]) (liesOn_smul l (s 0).g (by
    rw [sites, sites]; exact ((h.zones_disjoint (z := {4}) (z' := {3})).mono (zone_le 0) (Set.union_subset (zone_le 0) (zone_le 1))).subset_compl_right))
    ⟨(box 0).1, (box 1).1⟩ (by rw [L, L]; exact ⟨lt_sub_iff_add_lt.1 (box 0).2, lt_sub_iff_add_lt.1 (box 1).2⟩)).1
    ((regular_smul (X := (S.prod S).var Qbar) r _).1.2 _ (Sum.rec (big 0) (big 1)))
  rw [var, var] at this
  refine this.congr fun k _ => ?_
  rw [degs, iInf_two, ← marks, ← marks]
  simp only [Model.sol, Model.mark_prod, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne zero_ne_one, Pi.single_eq_of_ne one_ne_zero, add_zero, zero_add, smul_eq_mul, mul_one]
end Compatible

variable (Z : RamanujanBound.Variety Qbar) [Embedded Z S]

variable (a₀ b V) in
def Meets (t : Λ Z γ') : Prop := ∀ (g : Sym) (N : Problem S F' Unit) (A : Set Site), γ'.RegularFrom a₀ N → N.LiesOn A → (V.map (g • ·)).LiesOn Aᶜ →
  γ'.dim (N ∪ V.map (g • ·)) (fun _ => b) = Λ.dot (γ'.cl Z N) t

variable (a₀ b W W') in
def Squares (t t' : Λ (Z.prod Z) γ') : Prop := ∀ (g g' : Sym) (N N' : Problem (S.prod S) F' Unit) (A : Fin 4 → Set Site), γ'.RegularFrom a₀ N → γ'.RegularFrom a₀ N' →
  Pairwise (fun i j => Disjoint (A i) (A j)) → N.LiesOn (A 0) → N'.LiesOn (A 1) → (W.map (g • ·)).LiesOn (A 2) → (W'.map (g' • ·)).LiesOn (A 3) →
    γ'.dim (N.square N' (W.map (g • ·)) (W'.map (g' • ·))) (fun _ => b) = Λ.dot (Λ.comp t' (Λ.comp (γ'.cl (Z.prod Z) N) (Λ.transpose t))) (γ'.cl (Z.prod Z) N')

variable {Z}

omit [Nonempty S.ι] in
theorem HasClass.dim [Countable J] {μ : J → S.Mark} {m x t C D mark} (h : HasClass γ' Z a₀ μ m x) (p : Port γ' T C (fun _ => b) D mark) (k : Meets V a₀ b Z t) {g : Sym}
    (c : T'.Countable) (sub : T ⊆ T') (l : (V.map (g • ·)).LiesOn (T' \ T)) (o : Lies T'ᶜ m) :
    C * rdim 𝕍 ↥(meet mark γ'.emb (V.map (g • ·)) ⊓ (D ⊓ ⨅ j, m j ⊔ mark (μ j))) = Λ.dot x t := by
  obtain ⟨f, rfl, o, r, rfl⟩ := h.exists_off c o
  have o' := o.mono (Set.compl_subset_compl.2 sub)
  rw [← k g _ _ r (liesOn_problem o) fun c m a => (l c m a).mono fun _ m => not_not_intro m.1, p.dim fun c m => m.elim (liesOn_problem o' c) fun m a => (l c m a).mono fun _ => And.right, ← p.meet_eq o']
  refine congrArg (fun X : Submodule 𝕍 𝕍 => _ * rdim 𝕍 X) (Submodule.ext fun x => ?_)
  simp only [Submodule.mem_inf, mem_meet, Set.mem_union, or_imp, forall_and]; exact and_rotate

namespace Compatible
variable (e : A.Ends w) (deg : (w.a · + (K.centre : ℤ)) = fun _ => (b : ℝ))
include e deg

theorem dim {s : Slot A E} (h : Compatible fun _ : Unit => s) [Module.Finite 𝕍 X] (o : Lies (s.g '' .range A.frame)ᶜ X) {x t} (c : HasClass γ' Z a₀ dual (s.data X) x)
    (k : Meets V a₀ b Z t) (l : V.LiesOn (zone A.frame {4})) : w.C * rdim 𝕍 ↥(X ⊓ s.solutionMeet w V) = Λ.dot x t := by
  replace o := h.lies_data (lies_compl_iUnion fun _ => o) ()
  rw [inf_left_comm, ← s.success_eq e K.centre_mem (o.mono (Set.compl_subset_compl.2 (zone_le (s := fun _ => s) ())))]
  exact c.dim (deg ▸ s.port e K.centre_mem) k (countable_zones _ {3, 4}) (zone_le (s := fun _ => s) ())
    (liesOn_smul l _ (Set.subset_sdiff.2 ⟨zone_le (s := fun _ => s) (), Set.disjoint_image_of_injective s.g.injective zone_disjoint⟩)) o

omit [RamanujanBound.IsHard (lin R)] [AlgClosed R] in
private theorem ports [Fintype ν] [DecidableEq ν] {s : ν → Slot A E} (h : Compatible s) [Module.Finite 𝕍 X] [Module.Finite 𝕍 X'] (o : Lies (frames s)ᶜ X)
    (o' : Lies (frames s)ᶜ X') {i j} (n : i ≠ j) : ∃ T ⊆ zones s {3},
    letI D := ((s i).var w).deg K.centre ⊓ ((s j).var w).deg K.centre
    Port γ' T (w.C ^ 2) (fun _ => b) D (mark₂ ((s i).marks w) ((s j).marks w)) ∧
      D ⊓ ⨅ c, Sum.elim ((s i).data X) ((s j).data X') c ⊔ mark₂ ((s i).marks w) ((s j).marks w) (dual₂ c) = X ⊓ X' ⊓ ((s i).success w ⊓ (s j).success w) := by
  have p k := deg ▸ (s k).port e K.centre_mem
  have d := (h.disjoint n).mono (Set.image_mono (zone_subset (s := {3}))) (Set.image_mono (zone_subset (s := {3})))
  replace o := h.lies_data o i; replace o' := h.lies_data o' j
  refine ⟨_, Set.union_subset (zone_le (z := {3}) i) (zone_le (z := {3}) j), by simpa only [sq, Sum.elim_lam_const_lam_const] using! (p i).prod (p j) d, ?_⟩
  rw [inf_inf_inf_comm X, ← (s i).success_eq e K.centre_mem (o.mono (Set.compl_subset_compl.2 (zone_le i))),
    ← (s j).success_eq e K.centre_mem (o'.mono (Set.compl_subset_compl.2 (zone_le j)))]
  exact (p i).beside (p j) d ((lies_elim o o').mono (Set.compl_subset_compl.2 (Set.union_subset (zone_le i) (zone_le j))))

theorem dim₂ {s : Fin 2 → Slot A E} (h : Compatible s) {X : Fin 2 → Submodule 𝕍 𝕍} [∀ i, Module.Finite 𝕍 (X i)] (o : ∀ i, Lies (frames s)ᶜ (X i)) {x t}
    (c : HasClass γ' (Z.prod Z) a₀ dual₂ (Sum.elim ((s 0).data (X 0)) ((s 1).data (X 1))) x)
    (k : Meets W a₀ b (Z.prod Z) t) (l : (W.map ((s 0).g • ·)).LiesOn (zones s {4})) : w.C ^ 2 * rdim 𝕍 ↥(X 0 ⊓ X 1 ⊓ (s 0).trialPairSubspace w W (s 1)) = Λ.dot x t := by
  obtain ⟨T, sub, p, eq⟩ := h.ports e deg (o 0) (o 1) zero_ne_one
  rw [inf_left_comm, ← eq, ← Nat.cast_pow]
  exact c.dim p k (countable_zones s {3, 4}) (sub.trans (Set.iUnion_subset fun k => zone_le k))
    (fun c m a => (l c m a).mono (Set.subset_sdiff.2 ⟨Set.iUnion_subset fun k => zone_le k, .mono_right sub h.zones_disjoint⟩))
    (lies_elim (h.lies_data (o 0) 0) (h.lies_data (o 1) 1))

set_option maxHeartbeats 600000 in
theorem dim₄ {s : Fin 4 → Slot A E} (h : Compatible s) [Module.Finite 𝕍 X] [Module.Finite 𝕍 X'] (o : Lies (frames s)ᶜ X) (o' : Lies (frames s)ᶜ X') {x x' t t'}
    (c : HasClass γ' (Z.prod Z) a₀ dual₂ (Sum.elim ((s 0).data X) ((s 1).data X)) x) (c' : HasClass γ' (Z.prod Z) a₀ dual₂ (Sum.elim ((s 2).data X') ((s 3).data X')) x')
    (d : Sum.elim ((s 0).data X) ((s 1).data X) ⫫ Sum.elim ((s 2).data X') ((s 3).data X')) (k : Squares W W' a₀ b Z t t') (l : W.LiesOn (zone A.frame {4})) (l' : W'.LiesOn (zone A.frame {4})) :
    w.C ^ 4 * rdim 𝕍 ↥(X ⊓ X' ⊓ (s 1).trialPairSubspace w W' (s 3) ⊓ (s 0).trialPairSubspace w W (s 2)) = Λ.dot (Λ.comp t' (Λ.comp x (Λ.transpose t))) x' := by
  obtain ⟨D, cD, a, a'⟩ := d.exists_countable
  obtain ⟨f, ef, lf, r, rfl⟩ := c.exists_off ((countable_zones s {3, 4}).union cD) (((lies_elim (h.lies_data o 0) (h.lies_data o 1)).inter a).mono (Set.compl_union ..).superset)
  obtain ⟨G, sub, cG, lG⟩ := lf.exists_countable
  obtain ⟨f', ef', lf', r', rfl⟩ := c'.exists_off ((countable_zones s {3, 4}).union cG) (((lies_elim (h.lies_data o' 2) (h.lies_data o' 3)).inter a').mono
    fun _ m => not_or_intro m.1 fun k => sub k (.inr m.2))
  have three : zones s {3} ⊆ zones s {3, 4} := Set.iUnion_subset fun k => zone_le k
  have four k : (s k).g '' zone A.frame {4} ⊆ zones s {3, 4} := zone_le k
  have out k : (s k).g '' zone A.frame {4} ⊆ (zones s {3})ᶜ := (zone_le (z' := {4}) k).trans (Disjoint.subset_compl_right h.zones_disjoint)
  have d := (h.disjoint zero_ne_one).mono (Set.image_mono (zone_subset (s := {4}))) (Set.image_mono (zone_subset (s := {4})))
  rw [← k (s 0).g (s 1).g _ _ ![G, (zones s {3, 4} ∪ G)ᶜ, _, _] r r' (pairwise_four sub (four 0) (four 1) d) (liesOn_problem lG) (liesOn_problem lf')
    (liesOn_smul l _ subset_rfl) (liesOn_smul l' _ subset_rfl)]
  replace lf := lf.mono (Set.compl_subset_compl.2 (three.trans Set.subset_union_left))
  replace lf' := lf'.mono (Set.compl_subset_compl.2 (three.trans Set.subset_union_left))
  obtain ⟨T, sub, p, eq⟩ := h.ports e deg o o (i := 0) (j := 1) (by decide)
  obtain ⟨T', sub', p', eq'⟩ := h.ports e deg o' o' (i := 2) (j := 3) (by decide)
  rw [inf_idem, ← ef, ← p.meet_eq (lf.mono (Set.compl_subset_compl.2 sub))] at eq
  rw [inf_idem, ← ef', ← p'.meet_eq (lf'.mono (Set.compl_subset_compl.2 sub'))] at eq'
  rw [Port.square (fun k => deg ▸ (s k).port e K.centre_mem) (fun _ _ n => (h.disjoint n).mono (Set.image_mono zone_subset) (Set.image_mono zone_subset))
    (by simp only [List.forall_mem_cons]; exact ⟨liesOn_problem lf, liesOn_problem lf', liesOn_smul l _ (out 0), liesOn_smul l' _ (out 1), by simp⟩), eq, eq']
  exact congrArg (fun X : Submodule 𝕍 𝕍 => _ * rdim 𝕍 X)
    ((by intros; ac_rfl : ∀ X Y M N a b c d : Submodule 𝕍 𝕍, X ⊓ Y ⊓ (N ⊓ (b ⊓ d)) ⊓ (M ⊓ (a ⊓ c)) = X ⊓ (a ⊓ b) ⊓ (Y ⊓ (c ⊓ d)) ⊓ (M ⊓ N)) _ _ _ _ _ _ _ _)
end Compatible
end GaussianVarieties.Descent
