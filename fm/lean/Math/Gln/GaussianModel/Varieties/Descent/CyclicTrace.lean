import Gln.GaussianModel.Varieties.Descent.IntersectionNumbers
import Gln.GaussianModel.Varieties.Descent.Projector
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter
open GaussianFoundations (Site)
variable {F F' R κ J : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] [RamanujanBound.IsHard (lin R)] [AlgClosed R]
  {S : Blocks} {γ : Germs F R} {γ' : Germs F' R} {K : Smoother R S} {v : Window R S γ.n} {A : Arm γ K v} {E : Extension γ γ'} {Z : RamanujanBound.Variety Qbar} [Embedded Z S]
  {X : Submodule (UltraPower R γ'.filter) (UltraPower R γ'.filter)} {P Q : Λ (Z.prod Z) γ'} {a₀ a₁ : ℕ}
local notation "𝕍" => UltraPower R γ'.filter

namespace HasClass
variable {μ : J → S.Mark} {m : J → Submodule (UltraPower R γ'.filter) (UltraPower R γ'.filter)} {x : Λ Z γ'}

theorem mono (h : HasClass γ' Z a₀ μ m x) (l : a₀ ≤ a₁) : HasClass γ' Z a₁ μ m x :=
  h.imp fun _ ⟨a, b, c⟩ => ⟨a, ⟨b.1, fun _ k => b.2 _ fun j => (Nat.cast_le.2 l).trans (k j)⟩, c⟩

theorem mem : HasClass γ' Z a₀ μ m x → x ∈ γ'.rational Z | ⟨_, _, r, e⟩ => e ▸ (isCycle_of r).mem_rational Z r.1

theorem smul (h : HasClass γ' Z a₀ μ m x) (g : Sym) : HasClass γ' Z a₀ μ (g • m) x := by
  obtain ⟨f, rfl, r, rfl⟩ := h
  exact ⟨g • f, funext fun j => by simp, by simpa only [problem, Problem.map_range] using! regular_smul (X := Z) r g⟩

theorem swap {m m'} (h : HasClass γ' (Z.prod Z) a₀ dual₂ (Sum.elim m m') P) : 
    HasClass γ' (Z.prod Z) (a₀ + ((S.prod S).width + 1)) dual₂ (Sum.elim m' m) (Λ.transpose P) := by
  obtain ⟨f, e, r, rfl⟩ := h
  refine ⟨f ∘ Sum.swap, funext (Sum.rec (congrFun e <| .inr ·) (congrFun e <| .inl ·)), ?_⟩
  rw [show problem dual₂ (f ∘ Sum.swap) = (problem dual₂ f).reindex (.swap S) by
    rw [Problem.reindex, Blocks.Iso.mark_swap, ← Set.range_comp, problem, ← Sum.swap_leftInverse.surjective.range_comp]
    exact congrArg _ (funext (by rintro (j | j) <;> exact Prod.ext (funext (by rintro (_ | _) <;> rfl)) rfl))]
  exact ⟨r.reindex _, (isCycle_of r).cl_swap Z⟩
end HasClass

variable (γ' Z a₀) in
theorem eventually_box : ∀ᶠ a in atTop, ∀ {m m' x x'}, m ⫫ m' → HasClass γ' Z a₀ dual m x → HasClass γ' Z a₀ dual m' x' →
    HasClass γ' (Z.prod Z) a dual₂ (Sum.elim m m') (Λ.box x x') := by
  obtain ⟨n, outer⟩ := γ'.exists_defect_outer S S
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (a₀ + n)] with a le m m' x x' d c c'
  obtain ⟨D, cD, l, l'⟩ := d.exists_countable
  obtain ⟨f, rfl, l, r, rfl⟩ := c.exists_off cD l
  obtain ⟨G, sub, cG, l⟩ := l.exists_countable
  obtain ⟨f', rfl, l', r', rfl⟩ := c'.exists_off cG (l'.mono (Set.subset_compl_comm.1 sub))
  have e : problem dual₂ (Sum.elim f f') = ((problem dual f).outer (problem dual f')).relabel (Equiv.punitProd Unit).symm := by
    rw [Germs.relabel_outer, ← Set.range_comp, ← Set.range_comp]; exact Sum.range_eq _
  exact ⟨Sum.elim f f', funext (by rintro (_ | _) <;> rfl), ⟨Set.countable_range _, fun b k => by
    rw [e, Germs.defect_relabel]; exact outer disjoint_compl_right (liesOn_problem l) (liesOn_problem l') r.2 r'.2 b fun j => le_trans (by cases j <;> exact le) (k j)⟩, by
    rw [e, ((isCycle_of r).outer (isCycle_of r') disjoint_compl_right (liesOn_problem l) (liesOn_problem l')).cl_relabel (Z.prod Z),
      (isCycle_of r).cl_outer Z Z (isCycle_of r') disjoint_compl_right (liesOn_problem l) (liesOn_problem l')]⟩

theorem dot_transpose : Λ.dot (Λ.transpose P) Q = Λ.dot P (Λ.transpose Q) := by rw [Λ.dot_comm P, dot_eq_tr, dot_eq_tr, tr_comm]; simp

variable (A E Z κ) in
structure RationalSpanningFamily where
  w : Window R S γ.n
  ends : A.Ends w
  (a₀ a₁ b : ℕ)
  deg : (w.a · + (K.centre : ℤ)) = fun _ => (b : ℝ)
  le : K.a + K.centre ≤ a₀
  low (k) : a₁ ≤ w.a k
  W : κ → Problem (S.prod S) F' Unit
  t : κ → Λ (Z.prod Z) γ'
  regular (k) : γ'.RegularFrom a₁ (W k)
  lies (k) : (W k).LiesOn (zone A.frame {4})
  meets (k) : Meets (W k) (a₀ + ((S.prod S).width + 1)) b (Z.prod Z) ((w.C : ℝ) ^ 2 • t k)
  squares (k l) : Squares (W k) (W l) a₀ b Z ((w.C : ℝ) ^ 2 • t k) ((w.C : ℝ) ^ 2 • t l)
  span : Submodule.span ℝ (.range t) = γ'.rational _
  marks : Set S.Mark
  uses : (∀ j, dual j ∈ marks) ∧ ∀ k, ∀ c ∈ W k, (c.1 <| .inl ·) ∈ marks ∧ (c.1 <| .inr ·) ∈ marks
  rational : w.Rational (w.a · + (K.centre : ℤ)) marks
  extend (Y) : IsRat γ.emb.toOpHom Y → IsRat γ'.emb.toOpHom (along E.ι.toRingHom Y)

variable [Nonempty S.ι]

theorem isRat_meet {mark : S.Mark → Submodule 𝕍 𝕍} {W : Problem S F' Unit} {T T'} [Module.Finite 𝕍 X] (h : IsRat γ'.emb.toOpHom X) (a : Lies T X) (l : W.LiesOn T') (d : Disjoint T T')
    (r : ∀ c ∈ W, IsRat γ'.emb.toOpHom (X ⊓ mark c.1)) : IsRat γ'.emb.toOpHom (X ⊓ meet mark γ'.emb W) := by
  convert h.inf (.iInf fun c : W => (r c c.2).pre (c.1.2 ())) using 1
  refine Submodule.ext fun x => and_congr_right fun m => ?_
  simp only [SetLike.mem_coe, Submodule.mem_iInf]
  exact forall_congr' fun c => (and_iff_right (keeps_apart (a.apart (γ'.emb.lies_iff.2 (l c c.2 ())) d) x m)).symm

namespace Slot
variable (s t : Slot A E) {w : Window R S γ.n} (e : A.Ends w) {M : Set S.Mark} (r : w.Rational (w.a · + (K.centre : ℤ)) M)
  (ext : ∀ Y, IsRat γ.emb.toOpHom Y → IsRat γ'.emb.toOpHom (along E.ι.toRingHom Y))
include e r

theorem _root_.GaussianVarieties.Descent.Arm.Ends.isRat_tail (uses : ∀ j, dual j ∈ M) : IsRat γ.emb.toOpHom (A.tail w K.centre) := by
  have z := A.isRat_stem.inf r.1
  have l (N : Model R S γ.n) y c := lies_prod.2 ⟨(N.lies_deg γ.filter).apply y, (N.lies_mark γ.filter).apply c⟩
  convert z.inf (.iInf fun p : S.Spot => z.inf_sup (inf_le_inf_right _ (inf_le_right.trans (inf_le_left.trans (iInf_le _ (Fin.last _)))))
    ((l ..).apart (l ..) (.mono ((A.second.subset _).trans A.second_sites) e.sites.le zone_disjoint)) ((A.second_rat.copy _).2 _ (.inl ⟨p, rfl⟩)) (r.2 _ (uses (some p)))) using 1
  rw [Arm.tail, A.m.deg_eq (A.m_L ▸ K.centre_mem), w.deg_eq (e.len ▸ K.centre_mem), Middle.chain, inf_inf_inf_comm, ← inf_assoc _ (w.deg ..)]
  refine Submodule.ext fun x => and_congr_right fun m => ?_
  simp only [SetLike.mem_coe, Submodule.mem_iInf]; exact forall_congr' fun _ => (and_iff_right m).symm

include ext

theorem isRat_deg_centre_and_marks : IsRat γ'.emb.toOpHom ((s.var w).deg K.centre) ∧ ∀ c ∈ M, IsRat γ'.emb.toOpHom ((s.var w).deg K.centre ⊓ s.marks w c) := by
  have f {Y} (h : IsRat γ.emb.toOpHom Y) := E.along_copy s.g Y ▸ (ext Y h).smul s.g
  rw [show (s.var w).deg K.centre = along (E.copy s.g) (w.deg _ (w.a · + (K.centre : ℤ))) by rw [← w.deg_eq (e.len ▸ K.centre_mem), along_span, s.var_eq e.sites]; rfl]
  exact ⟨f r.1, fun c m => by rw [← along_inf]; exact f (r.2 c m)⟩

omit r ext in
theorem tail_le : along (E.copy s.g) (A.tail w K.centre) ≤ (s.var A.m).deg K.centre ⊓ (s.var w).deg K.centre := by
  rw [s.along_tail e]; exact inf_le_left

theorem isRat_pair (d : Disjoint (s.g '' .range A.frame) (t.g '' .range A.frame)) (uses : ∀ j, dual j ∈ M) {W : Problem (S.prod S) F' Unit}
    (l : (W.map (s.g • ·)).LiesOn (s.g '' zone A.frame {4} ∪ t.g '' zone A.frame {4}))
    (mem : ∀ c ∈ W, (c.1 <| .inl ·) ∈ M ∧ (c.1 <| .inr ·) ∈ M) : IsRat γ'.emb.toOpHom (meet (mark₂ (s.marks w) (t.marks w)) γ'.emb (W.map (s.g • ·)) ⊓
      (along (E.copy s.g) (A.tail w K.centre) ⊓ along (E.copy t.g) (A.tail w K.centre))) := by
  have f g : IsRat γ'.emb.toOpHom (along (E.copy g) (A.tail w K.centre)) := by rw [E.along_copy]; exact (ext _ (e.isRat_tail r uses)).smul g
  have a := s.isRat_deg_centre_and_marks e r ext; have b := t.isRat_deg_centre_and_marks e r ext
  have p := (s.port e K.centre_mem).lies; have q := (t.port e K.centre_mem).lies
  replace d {z z'} := d.mono (Set.image_mono (zone_subset (s := z))) (Set.image_mono (zone_subset (s := z')))
  have := (isRat_meet (mark := mark₂ (s.marks w) (t.marks w)) (a.1.inf b.1) (lies_inf (p.1.mono Set.subset_union_left) (q.1.mono Set.subset_union_right)) l
    (.union_left (.union_right (Set.disjoint_image_of_injective s.g.injective zone_disjoint) d) (.union_right d.symm (Set.disjoint_image_of_injective t.g.injective zone_disjoint)))
    (Set.forall_mem_image.2 fun c m =>
      (a.1.inf b.1).inf_sup le_rfl ((lies_prod.2 ⟨p.1, p.2 _⟩).apart (lies_prod.2 ⟨q.1, q.2 _⟩) d) (a.2 _ (mem c m).1) (b.2 _ (mem c m).2))).inf ((f s.g).inf (f t.g))
  rwa [inf_assoc, inf_of_le_right (inf_le_right.trans (inf_le_inf ((s.tail_le e).trans inf_le_right) ((t.tail_le e).trans inf_le_right)))] at this
end Slot

namespace RationalSpanningFamily
variable (T : RationalSpanningFamily κ A E Z)

abbrev V (k : κ) (s t : Slot A E) := s.trialPairSubspace T.w (T.W k) t

def Sees (s t : Slot A E) (X : Submodule 𝕍 𝕍) (P : Λ (Z.prod Z) γ') : Prop :=
  ∃ x, HasClass γ' (Z.prod Z) T.a₀ dual₂ (Sum.elim (s.data X) (t.data X)) x ∧ ∀ y ∈ γ'.rational _, Λ.dot x y = Λ.dot P y

theorem mem (k) : T.t k ∈ γ'.rational _ := T.span.le (Submodule.subset_span ⟨k, rfl⟩)
theorem isTest {s : Fin 2 → Slot A E} (h : Compatible s) (k) : IsTest s (T.V k (s 0) (s 1)) := h.isTest₂ T.ends T.low (T.regular k) (T.lies k)

theorem isRat {s : Fin 2 → Slot A E} (h : Compatible s) (r : ∀ i, IsRat γ'.emb.toOpHom (s i).head) (k) : IsRat γ'.emb.toOpHom (T.V k (s 0) (s 1)) := by
  convert ((s 0).isRat_pair (s 1) T.ends T.rational T.extend (h.disjoint zero_ne_one) T.uses.1 (liesOn_smul (T.lies k) _ Set.subset_union_left)
    (T.uses.2 k)).inf ((r 0).inf (r 1)) using 1
  exact le_antisymm (fun _ ⟨m, a, b⟩ => ⟨⟨m, a.2, b.2⟩, ⟨a.1, ((s 0).tail_le T.ends a.2).1⟩, b.1, ((s 1).tail_le T.ends b.2).1⟩) fun _ ⟨m, a, b⟩ => ⟨m.1, ⟨a.1, m.2.1⟩, b.1, m.2.2⟩

theorem dim₂ {s : Fin 2 → Slot A E} (h : Compatible s) [Module.Finite 𝕍 X] (o : Lies (frames s)ᶜ X)
    (c : HasClass γ' (Z.prod Z) a₀ dual₂ (Sum.elim ((s 0).data X) ((s 1).data X)) P) (k)
    (le : a₀ ≤ T.a₀ + ((S.prod S).width + 1) := by omega) : rdim 𝕍 ↥(X ⊓ T.V k (s 0) (s 1)) = Λ.dot P (T.t k) :=
  mul_left_cancel₀ (a := (T.w.C : ℝ) ^ 2) (by simp [T.w.pos.ne']) <| by
    rw [← inf_idem X]; exact (h.dim₂ T.ends T.deg (X := fun _ => X) (fun _ => o) (c.mono le) (T.meets k) (liesOn_smul (T.lies k) _ (zone_le 0))).trans (map_smul ..)

variable [RamanujanBound.IsHard (lin F')] [γ'.HasSections]

theorem dim₄ {s : Fin 4 → Slot A E} (h : Compatible s) [Module.Finite 𝕍 X] (o : Lies (frames s)ᶜ X) (a : T.Sees (s 0) (s 1) X Q) (b : T.Sees (s 2) (s 3) ⊤ P) (symm : Λ.transpose P = P)
    (mem : P ∈ γ'.rational _)    {D} (l : Lies Dᶜ X) (d : (s 0).sites ⊆ Dᶜ ∧ (s 1).sites ⊆ Dᶜ ∧ (s 2).sites ⊆ D ∧ (s 3).sites ⊆ D) (i j) :
    rdim 𝕍 ↥(X ⊓ T.V j (s 1) (s 3) ⊓ T.V i (s 0) (s 2)) = Λ.dot (Λ.comp P (Λ.comp (T.t j) Q)) (T.t i) := by
  obtain ⟨x, cx, ex⟩ := a
  obtain ⟨y, cy, ey⟩ := b
  have f (s : Slot A E) : s.near ⊆ s.sites := Set.union_subset_union_right _ (Set.image_mono zone_subset)
  have := h.dim₄ T.ends T.deg o lies_top cx cy ((lies_elim ((s 0).lies_data l ((f _).trans d.1)) ((s 1).lies_data l ((f _).trans d.2.1))).apart
    (lies_elim ((s 2).lies_data lies_top ((f _).trans d.2.2.1)) ((s 3).lies_data lies_top ((f _).trans d.2.2.2))) disjoint_compl_left) (T.squares i j) (T.lies i) (T.lies j)
  rw [inf_top_eq] at this
  refine mul_left_cancel₀ (a := (T.w.C : ℝ) ^ 4) (by simp [T.w.pos.ne']) (this.trans ?_)
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_add]
  refine congrArg _ ?_
  have e x y : Λ.dot (Λ.comp (T.t j) (Λ.comp x (Λ.transpose (T.t i)))) y = Λ.dot x (Λ.comp (Λ.comp (Λ.transpose (T.t j)) y) (T.t i)) := by
    rw [Λ.comp_dot, Λ.comp_dot', Λ.transpose_transpose]
  rw [Λ.dot_comm _ y, ey _ (Germs.comp_mem (T.mem j) (Germs.comp_mem cx.mem (Germs.transpose_mem (T.mem i)))), Λ.dot_comm P, e,
    ex _ (Germs.comp_mem (Germs.comp_mem (Germs.transpose_mem (T.mem j)) mem) (T.mem i)),
    ← e, Λ.dot_comm, Λ.dot_comm _ (T.t i), dot_eq_tr, dot_eq_tr, tr_comm, symm]
  simp only [loop_comp, mul_assoc]

set_option maxHeartbeats 800000 in
theorem cycle {n} {s : Fin (n + 2) → Fin 2 → Slot A E} (h : Compatible (Function.uncurry s)) {H : Fin (n + 2) → Set Site} (home : ∀ e i, (s e i).home = H (![e, e + 1] i))
    (d : Pairwise fun a b => Disjoint (H a) (H b)) (good : ∀ e i, (s e i).Good ⊤) (rat : ∀ e i, IsRat γ'.emb.toOpHom (s e i).head) (symm : Λ.transpose P = P) (mem : P ∈ γ'.rational _)
    (sees : ∀ e, T.Sees (s e 1) (s (e + 1) 0) ⊤ P ∧ T.Sees (s (e + 1) 0) (s e 1) ⊤ P) (k : Fin (n + 2) → κ) :
    rdim 𝕍 ↥(⨅ e, T.V (k e) (s e 0) (s e 1)) = tr (List.ofFn fun e => loop P * loop (T.t (k e))).prod := by
  have two e : Compatible (s e) := h.comp (Prod.mk_right_injective e)
  let Y (e : Fin (n + 2)) := (Finset.Iio e).inf fun e => T.V (k e) (s e 0) (s e 1)
  have reg {e t} (l : e ≤ t) i : (s t i).Good (Y e) := good_inf (fun e => T.isTest (two e) (k e)) h good _ t (by simpa) i
  have fin e : Module.Finite 𝕍 (Y e) := (reg le_rfl 0).finite
  have key e : T.Sees (s (.last _) 1) (s e 0) (Y e) (loop.symm (Fin.partialProd (fun e => loop P * loop (T.t (k e))) e.castSucc * loop P)) := by
    induction e using Fin.induction with
    | zero => simpa [show Y 0 = ⊤ from (congrArg (Finset.inf · _) Finset.Iio_bot)] using (sees (.last _)).1
    | succ e ih =>
      have next : Y e.succ = Y e.castSucc ⊓ T.V (k e.castSucc) (s e.castSucc 0) (s e.castSucc 1) := by
        simp only [Y]; rw [show Finset.Iio e.succ = insert e.castSucc (.Iio e.castSucc) by ext; simp [Fin.le_castSucc_iff], Finset.inf_insert, inf_comm]
      have c₂ := h.comp (f := ![(.last _, 1), (e.succ, 0)]) (by simp [Function.Injective])
      have c₄ := h.comp (f := ![(.last _, 1), (e.castSucc, 0), (e.succ, 0), (e.castSucc, 1)])
        (by simp [Function.Injective, Fin.forall_fin_succ, e.castSucc_lt_succ.ne, e.castSucc_lt_succ.ne', e.castSucc_ne_last.symm])
      have g₂ : ∀ i, (Function.uncurry s (![(.last _, 1), (e.succ, 0)] i)).Good (Y e.succ) := Fin.forall_fin_two.2 ⟨reg (Fin.le_last _) 1, reg le_rfl 0⟩
      obtain ⟨x, c⟩ := c₂.exists_class₂ Z g₂ fun i => Slot.isRat_data _ T.extend
        (.inf (Finset.inf_induction .top (fun _ a _ => a.inf) fun e _ => T.isRat (two e) (rat e) _) (rat ..))
      replace c := c.mono T.le
      refine ⟨x, c, fun y m => LinearMap.eqOn_span (f := (Λ.dot x).toLinearMap) (g := (Λ.dot _).toLinearMap) (Set.forall_mem_range.2 fun i => ?_) (T.span.ge m)⟩
      have off t i (ne : ![t, t + 1] i ≠ e.succ) : (s t i).sites ⊆ ((s e.succ 0).sites ∪ (s e.castSucc 1).sites)ᶜ :=
        have f t' i' (eq : ![t', t' + 1] i' = e.succ) : Disjoint (s t i).sites (s t' i').sites := .union_left (.union_right (by rw [home, home, eq]; exact d ne) (h.home (t, i) (t', i')))
          (.union_right (h.home (t', i') (t, i)).symm (h.disjoint (i := (t, i)) (j := (t', i')) (by rintro ⟨⟩; exact ne eq)))
        ((f _ 0 rfl).union_right (f _ 1 (by simp))).subset_compl_right
      refine (T.dim₂ c₂ (c₂.spins g₂).1.lies c i).symm.trans (.trans (by rw [next]; rfl) ((T.dim₄ (X := Y e.castSucc) c₄ (lies_compl_iUnion fun i =>
        (reg (by fin_cases i <;> simp [Fin.le_last, e.castSucc_le_succ]) _).lies) ih (by simpa using! (sees e.castSucc).2) symm mem
        (Finset.inf_induction lies_top (fun _ a _ => lies_inf a) fun t m => Slot.lies_trialPairSubspace _ _ T.ends (T.regular _).1 (T.lies _)
          (off t 0 ((Finset.mem_Iio.1 m).trans e.castSucc_lt_succ).ne) (off t 1 (e.coeSucc_eq_succ ▸ (add_left_injective 1).ne (Finset.mem_Iio.1 m).ne)))
        ⟨off _ 1 (by simpa using e.succ_ne_zero.symm), off _ 0 e.castSucc_lt_succ.ne, Set.subset_union_left, Set.subset_union_right⟩ i (k e.castSucc)).trans ?_))
      rw [← Fin.succ_castSucc, Fin.partialProd_succ, ← mul_assoc]; rfl
  obtain ⟨x, c, eq⟩ := key (.last _)
  rw [← Finset.inf_univ_eq_iInf, show Finset.univ = insert (Fin.last (n + 1)) (.Iio (.last _)) by rw [Finset.Iio_insert]; exact Finset.Iic_top.symm, Finset.inf_insert, inf_comm]
  refine (T.dim₂ (X := Y (.last _)) (two _) (lies_compl_iUnion (reg le_rfl · |>.lies)) c.swap _).trans ?_
  rw [dot_transpose, eq _ (Germs.transpose_mem (T.mem _)), Λ.dot_comm, dot_eq_tr, tr_comm, Λ.transpose_transpose, loop.apply_symm_apply, mul_assoc,
    ← Fin.partialProd_succ fun e => loop P * loop (T.t (k e)), Fin.partialProd, List.take_of_length_le (by simp)]
end RationalSpanningFamily
end GaussianVarieties.Descent
