import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.GenericLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.FormulaCopies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.PencilInvertiblePoints

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps

variable {P ι κ : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {g e : Lat.Point} {r ξ : ℝ}
  {L : Leg ι} {T U V : ℕ → W.Sub} {Z N : W.Sub}

namespace Grows

theorem le_iff (h : Grows L T) (k : Grows L U) : excess L g T U ≤ r ↔ Rate atTop (fun j => exc (g + L.up j) ↓(T j) ↓(U j)) r :=
  ⟨(Rate.of_tendsto (h.tendsto k g)).mono' (.of_forall fun _ => le_rfl), (·.limit_le le_rfl (h.tendsto k g))⟩

theorem iterate (h : Grows L T) (a b) : (pencilSpan L)^[b] (T a) ≤ T (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Function.iterate_succ_apply']; exact (pencilSpan_mono L ih).trans (h _)

theorem finsetSup (s : Finset κ) {T : κ → ℕ → W.Sub} (h : ∀ k, Grows L (T k)) : Grows L fun j => s.sup (T · j) := by
  induction s using Finset.cons_induction with
  | empty => exact const ⊥
  | cons k s _ ih => simp only [sup_cons]; exact (h k).sup ih

theorem rate_top (h : Grows L T) {j} (p : 0 < j) : Rate atTop (fun j => co L (T j) g j) (co L (T j) g j / j) :=
  have b : BddBelow (.range fun j => co L (T j) g j / j) := ⟨0, Set.forall_mem_range.2 fun K : ℕ => div_nonneg (excess_nonneg₃ ..) K.cast_nonneg⟩
  (Rate.of_tendsto ((h.subadditive g).tendsto_lim b)).mono (fun _ => le_rfl) ((h.subadditive g).lim_le_div b p.ne')

end Grows

theorem IsFamily.finsetSup (p : g.Pos) (s : Finset κ) {T : κ → ℕ → W.Sub} (h : ∀ k, IsFamily L g (T k)) : IsFamily L g fun j => s.sup (T · j) := by
  induction s using Finset.cons_induction with
  | empty => exact const (.base (𝒟 := W.plain) p)
  | cons k s _ ih => simp only [sup_cons]; exact (h k).sup ih

variable (L) in
def Within (g : Lat.Point) (T U : ℕ → W.Sub) (r : ℝ) : Prop := Rate atTop (fun j => exc (g + L.up j) ↓(T j) ↓(U j)) r

namespace Within

theorem trans {s} (h : Within L g T U r) (k : Within L g U V s) : Within L g T V (r + s) := (Rate.add h k).mono fun _ => excess_triangle₃ ..

theorem mono {T' U' s} (h : Within L g T U r) (a : T' ≤ T) (b : U ≤ U') (l : r ≤ s := by linarith) : Within L g T' U' s :=
  Rate.mono h (fun j => excess_mono₂ (down_mono (a j)) (down_mono (b j)) _) l

theorem of_le (l : T ≤ U) : Within L g T U 0 := (Rate.const 0).mono fun j => (Sits.of_le (down_mono (l j))).eq.le

theorem sup {s} (h : Within L g T V r) (k : Within L g U V s) : Within L g (fun j => T j ⊔ U j) V (r + s) := (Rate.add h k).mono fun _ => by grw [principal_sup, excess_sup_left_le]

theorem pull (h : Within L (g + e) T U r) (z : W.Scalar e) : Within L g (z.endo.pull <| T ·) (z.endo.pull <| U ·) r := Rate.mono h fun j => by
  rw [add_right_comm g e]; exact (IsSharp.exc (u := z.endo) rfl ..).ge.trans (excess_mono₂ (down_mono (z.endo.gc_push.l_u_le _)) le_rfl _)

theorem _root_.FormsAsCovers.Summit.Products.Generic.excess_iterate_pencilSpan_le (L : Leg ι) (l : exc g ↓Z ↓N ≤ r) (j) : exc (g + L.up j) ↓((pencilSpan L)^[j] Z) ↓((pencilSpan L)^[j] N) ≤ r * j + r := by
  have push {e} (z : W.Scalar e) g (Z N : W.Sub) : exc (g + e) ↓(z.endo.push Z) ↓(z.endo.push N) ≤ exc g ↓Z ↓N := by simpa only [Endo.map_principal] using z.excess_scalar_map_le g ↓Z ↓N
  have grows : Grows L ((Generic.pencilSpan L)^[·] N) := fun j => (Function.iterate_succ_apply' _ j N).ge
  induction j with
  | zero => simpa
  | succ j ih =>
    have one := push (pole W L 0 1) (g + L.up j); rw [add_assoc, ← L.up_add] at one
    refine (excess_mono₂ (down_mono (pencilSpan_le L Z (a := 1) (b := j + 1) (by omega))) (down_mono (sup_le (grows.pole 0 j 1) ((grows.pole 1 0 (j + 1)).trans
      (pencilSpan_anti L N (by omega))))) _).trans ?_
    rw [principal_sup, principal_sup, Nat.sub_self]
    exact (excess_sup_sup_le₂ ..).trans ((add_le_add ((one ..).trans ih) ((push ..).trans l)).trans_eq (by push_cast; ring))

theorem pencilSpan (l : exc g ↓Z ↓N ≤ r) : Within L g ((pencilSpan L)^[·] Z) ((pencilSpan L)^[·] N) r := ((Rate.linear r).add (.const r)).mono (excess_iterate_pencilSpan_le L l)

theorem symm {s t} (h : Within L g T U r) (a : Within L g (fun _ => ⊤) T s) (b : Rate atTop (fun j => -co L (U j) g j) t) : Within L g U T (r + s + t) :=
  ((Rate.add h a).add b).mono fun j => by simp only [co, excess_principal, top_sup_eq, sup_comm (U j)]; linarith

end Within

theorem Grows.within_pull (h : Grows L T) (J) : Within L g (fun j => (Generic.pole W L 0 J).endo.pull (T (J + j))) T 0 := by
  have lim := (Grows.const ⊤).tendsto h g
  have far := ((lim.comp (tendsto_add_atTop_nat J)).mul ((tendsto_const_div_atTop_nhds_zero_nat (J : ℝ)).const_add 1)).neg
  refine (((Rate.const (co L (T J) g J)).add (.of_tendsto lim)).add (.of_tendsto (u := fun j => -co L (T (J + j)) g (J + j))
    (far.congr' ((eventually_gt_atTop 0).mono fun j p => ?_)))).mono (h.excess_pull_pole_le g J)
  simp only [Function.comp, co, add_comm J]; push_cast; field_simp

theorem within_fibre (L : Leg ι) (g) : Within L (g + L.up 1) (fun K => L.fibre (⊥ : W.Sub) (range (K + 1))) (fun _ => ⊥) 0 :=
  (Rate.const (exc g ↓(⊤ : W.Sub) ↓⊥)).mono fun K => (scales ..).le (scales ..) fun n => by
    dsimp only [Leg.fibre]; rw [Steps.fibre, Pi.bot_apply, bot_sup_eq, Shifted.map_apply _ (a := F.deg g n) (by simp only [F.deg_add, L.deg_up, card_range]; module), relLength_map_left]
    exact relLength_mono₂ le_rfl (by simp)

theorem fibre_eq (L : Leg ι) (Z : W.Sub) (s) : L.fibre Z s = Z ⊔ L.fibre ⊥ s := funext fun n => congrArg (Z n ⊔ ·) (bot_sup_eq _).symm

theorem sits_pencilSpan (lt : L.f < g .fast) (K k) : gap (g + L.up (K + k)) ↓(L.big K k (L.small Z)) ↓((pencilSpan L)^[K + k] Z ⊔ L.fibre ⊥ (range (K + 1))) = 0 :=
  gap_of_eq fun n => big_pencilSpan L ((L.over_small lt Z).isConvex n) (by rw [F.deg_add, L.deg_up])

theorem principal_finsetSup (s : Finset κ) (N : κ → W.Sub) : ↓(s.sup N) = s.sup fun k => ↓(N k) :=
  apply_sup_eq_sup_comp (fun N : W.Sub => ↓N) principal_sup Order.Ideal.principal_bot

theorem exists_formula {I} (h : W.plain.Def g I) (p : 0 < r) : ∃ N, W.plain.Formula g N ∧ gap g I ↓N ≤ r := by
  obtain ⟨N, a, m, b⟩ := (h.frequently.and_eventually ((show ∀ᶠ N in Products.Union.large I, N ∈ I from Products.Union.eventually_mem ..).and
    ((large_size (tendsto_id (x := Products.Union.large I)) g).eventually_const_le (sub_lt_self _ p)))).exists
  have le : ↓N ≤ I := Order.Ideal.principal_le_iff.2 m
  exact ⟨N, a, by rw [gap, excess_eq_zero_of_le le, excess_eq_size_sub_size_of_le le, Sub.size_principal, add_zero]; exact sub_le_comm.1 b⟩

theorem exists_generated {I} (h : W.plain.Def g I) (s : Finset Lat.Point) (p : 0 < r) : ∃ N, IsLinear g N ∧ (∀ t ∈ s, exc (g + t) (span t I) ↓N ≤ r) ∧
    ∀ t, Sits (g + t) ↓N (span t I) ∧ Within L (g + t + L.up 1) (fun _ => N) ((pencilSpan L)^[·] N) 0 := by
  obtain ⟨g, δ, J, N, rfl, -, a, spans, le, near, tame, c, mem, -, gen⟩ := h.exists_module (Family.isFine_plain W) rfl s p
  refine ⟨N, .add ⟨a.has.pos, tame, fun t => ⟨span (Function.update t .slow 0) J, ?_, fun s => le_antisymm ?_ (gap_nonneg ..)⟩⟩ δ, near, fun t => ⟨?_, ?_⟩⟩
  · have := (Family.Def.iSup fun z : W.Scalar (Function.update t .slow 0) => a.plain_map z.endo (by simp)).add (Dir.slow.by (t .slow))
    rwa [add_right_comm, add_assoc, t.split] at this
  · have := a.gap_slow (Function.update t .slow 0) (t .slow + s)
    rw [Dir.by, Pi.single_add, add_right_comm _ _ (Function.update t .slow 0), t.split] at this
    grw [add_assoc, gap_trans _ _ (span (t + Dir.slow.by s) J), spans (t + Dir.slow.by s), this, add_zero]
  · rw [add_assoc]; exact (gap_eq_zero.1 (spans _)).1.trans (Sits.mono (a.span_span (Family.isFine_plain W) δ t).le le_rfl (span_mono t le))
  obtain ⟨rel, -, ext⟩ := L.exists_extends N (g + δ + t)
  have sub : N ≤ rel := fun n => (gen n).ge.trans fun b => iSup₂_le fun s _ => Submodule.map_le_iff_le_comap.2 fun v m => GradedSubmodules.act_mem _
    (ext.low (Rough.convex_smul (F.convex_deg g n) mem.1.le) (Rough.convex_add (Rough.convex_smul (F.convex_deg g n) (sub_nonneg.2 mem.2.le)) (F.convex_deg (δ + t) n)
      (by simp only [F.deg_add]; module)) m) b s
  refine (Within.trans (r := 0) ((Rate.const 0).mono fun K => (((ext.sits_upper (by rw [L.up_one]) K 0).trans (gap_eq_zero.1 (sits_pencilSpan (by
    simpa [Leg.up] using (h.has.pos.add t) .fast) K 0)).1).mono (down_mono ((fibre_eq L rel _).ge.trans' (le_sup_of_le_left sub))) le_rfl).eq.le)
    ((Within.of_le le_rfl).sup ((within_fibre L _).mono le_rfl (fun _ => bot_le) le_rfl))).mono le_rfl le_rfl

variable (W) in
def sums (e : Lat.Point) (n : ι) : AddSubmonoid (W.scalars e n) := .closure {z | ∃ φ : X.E F.n₀, (∀ p, X.val _ p φ ≤ (F.deg e n).1 p) ∧ (Lat.unit _ φ).1 = z.1}

def IsSum (z : W.Scalar e) : Prop := ∃ y : ∀ n, sums W e n, Scalar.of (fun n => (y n).1) = z

theorem isSum {z : W.Scalar e} (h : z.IsMonomial) : IsSum z :=
  ⟨fun n => ⟨⟨_, (z.1 n).2, z.2 n⟩, AddSubmonoid.subset_closure ((h n).imp fun _ => .imp_right (congrArg Subtype.val))⟩, rfl⟩

theorem exists_sums {I J : W.Part} (i : W.plain.Def g I) (j : W.plain.Def (g + e) J) (flat : e .slow = 0 ∧ e .round = 0 ∧ e .rest = 0) {k : ℕ}
    (h : Part.size (⊤ : W.Part) (g + e) - J.size (g + e) < k * ξ) : ∃ (s : Finset (W.Scalar e)) (z : W.Scalar e), (#s < k ∧ IsSum z ∧ ∀ z ∈ s, IsSum z) ∧
      letI C := s.sup (·.endo.map I) ⊔ J; exc g I (z.endo.comap C) ≤ ξ ∧ Sits (g + e) (span e (I ⊓ z.endo.comap C)) (z.endo.map I ⊔ C) := by
  classical
  by_contra! bad
  have key (m : ℕ) (l : m ≤ k) : ∃ s : Finset (W.Scalar e), (#s ≤ m ∧ ∀ z ∈ s, IsSum z) ∧ m * ξ ≤ exc (g + e) (s.sup (·.endo.map I)) J := by
    induction m with
    | zero => exact ⟨∅, by simp, by simpa using excess_nonneg₃ ..⟩
    | succ m ih =>
      obtain ⟨s, ⟨a, sum⟩, b⟩ := ih (by omega)
      obtain ⟨z, c⟩ := exists_general_of (sums W e · |>.subtype) (fun _ : Unit => g) (fun _ => I) fun _ => s.sup (·.endo.map I) ⊔ J
      let y := Scalar.of fun n => (z n).1
      have isDef : W.plain.Def (g + e) (s.sup (·.endo.map I) ⊔ J) := by
        clear * - i j flat; induction s using Finset.cons_induction with
        | empty => simpa
        | cons z s _ ih => rw [sup_cons, sup_assoc]; exact (i.plain_map _ flat.1).sup ih
      refine ⟨insert y s, ⟨(s.card_insert_le y).trans (by omega), (forall_mem_insert ..).2 ⟨⟨z, rfl⟩, sum⟩⟩, ?_⟩
      have := bad s y ⟨by omega, ⟨z, rfl⟩, sum⟩
      rw [sup_insert, excess_sup_left₂, y.scalar_excess_map_eq_comap, Nat.cast_succ, add_one_mul, add_comm]
      refine add_le_add (le_of_not_ge fun x => this x ((gap_eq_zero.1 ((i.inf (.comap flat.1 trivial i.has isDef)).gap_monomial flat.2.1 flat.2.2)).1.trans (.iSup_le ?_))) b
      rintro (_ | φ)
      exacts [c 0 (), c (fun n => ⟨⟨_, ((W.monomial (some φ)).1 n).2, (W.monomial (some φ)).2 n⟩, AddSubmonoid.subset_closure ⟨_, φ.2 n, rfl⟩⟩) ()]
  obtain ⟨s, -, l⟩ := key k le_rfl
  exact h.not_ge (l.trans (sub_le_sub_right (size_mono _ le_top) _))

set_option maxHeartbeats 600000 in
theorem exists_trim {S R A B : ℕ → W.Sub} {q k : ℕ} (h : IsFamily L g S) (rel : ∀ a, IsFamily L (g + tick .one q a) R) (ha : Grows L A) (hb : Grows L B)
    (sa : ∀ j, S j ≤ A (j + 1)) (rb : ∀ j, R j ≤ B (j + 1)) (p : 0 < ξ) (size : ∀ a ≤ q, excess L (g + tick .one q a) (fun _ => ⊤) R < k * ξ) :
    ∃ Z J, IsLinear (g + L.up J) Z ∧ Within L g (fun _ => Z) A 0 ∧ Within L g S (fun _ => Z) (excess L g A S + (q + 3) * ξ) ∧ ∀ a ≤ q, letI G := g + tick .one q a
      (∃ T, IsFamily L G T ∧ Within L G T (fun _ => Z) ξ ∧ Within L G (fun _ => Z) T ξ) ∧
      ∃ s : Finset (W.Scalar (tick .one q a)), (#s ≤ k ∧ ∀ z ∈ s, IsSum z) ∧ Within L G (fun _ => Z) (fun j => s.sup (·.endo.push (A j)) ⊔ B j) 0 := by
  classical
  have pos := h.3.pos; have lim := (Grows.const ⊤).tendsto h.2 g
  obtain ⟨J, J0, mean, small⟩ := ((eventually_gt_atTop 0).and ((lim.eventually_le_const (lt_add_of_pos_right _ p)).and
    ((eventually_all_finset (Iic q)).2 fun a l => ((Grows.const ⊤).tendsto (rel a).2 _).eventually_lt_const (size a (mem_Iic.1 l))))).exists
  choose s z card loss spans using fun a : Iic q => exists_sums (ξ := ξ * J) (k := k) (e := tick .one q a) (h.1 J).isDef (add_right_comm g .. ▸ ((rel a).1 J).isDef) ⟨rfl, rfl, rfl⟩ (by
    rw [← excess_eq_size_sub_size_of_le le_top, add_right_comm, ← mul_assoc, ← div_lt_iff₀ (by positivity), ← Order.Ideal.principal_top]; exact small a a.2)
  let C a := (s a).sup (·.endo.map ↓(S J)) ⊔ ↓(R J)
  let Y := ↓(S J) ⊓ univ.inf fun a => (z a).endo.comap (C a)
  have isDef : W.plain.Def (g + L.up J) Y := (h.1 J).isDef.inf (inf_induction (.top (pos.add _)) (fun _ a _ b => a.inf b) fun a _ => by
    simpa only [C, Endo.map_principal, ← Endo.comap_principal, principal_sup, principal_finsetSup] using
      ((((IsFamily.finsetSup (pos.add _) (s a) (h.push ·.endo rfl)).sup (rel a)).pull pos (z a).endo rfl).1 J).isDef)
  obtain ⟨Z, lin, near, all⟩ := exists_generated (L := L) isDef {0} (mul_pos p (Nat.cast_pos.2 J0))
  have row t : g + L.up J + t + L.up 1 = g + t + L.up (J + 1) := by rw [L.up_add]; abel
  have into t {N r} (l : exc (g + t + L.up (J + 1)) ↓Z ↓N ≤ r) : Within L (g + t) (fun _ => Z) (fun j => (pole W L 0 (J + 1)).endo.pull ((pencilSpan L)^[j] N)) r :=
    (((row t ▸ (all t).2).trans (.pencilSpan l)).pull (pole W L 0 (J + 1))).mono (fun _ => le_pull _ Z) le_rfl
  have back t {T} (k : Grows L T) := (k.within_pull (g := g + t) (J + 1)).mono (fun j => (pole W L 0 (J + 1)).endo.gc_push.monotone_u (k.iterate (J + 1) j)) le_rfl le_rfl
  have key t {T} (k : Grows L T) (l : Sits (g + L.up J + t) (span t Y) ↓(T (J + 1))) : Within L (g + t) (fun _ => Z) T 0 := by
    have := (all (t + L.up 1)).1.trans (isDef.span_span (Family.isFine_plain W) t _).le
    rw [← add_assoc] at this
    exact ((into t (row t ▸ ((this.trans (l.span _)).mono le_rfl (iSup_le fun z => (z.endo.map_principal _).trans_le (down_mono (z.push_le _)))).eq.le)).trans (back t k)).mono le_rfl le_rfl
  have first := add_zero g ▸ key 0 ha (.of_le ((span_mono 0 inf_le_left).trans (iSup_le fun z => (z.endo.map_principal _).trans_le (down_mono ((z.push_le _).trans (sa J))))))
  refine ⟨Z, J, lin, first, ((first.trans ((ha.le_iff h.2).1 le_rfl)).symm ((Grows.const Z).rate_top J0) (.of_tendsto (by simpa only [neg_div] using lim.neg))).mono
    le_rfl le_rfl (?_ : _ + -excess L g (fun _ => ⊤) S ≤ _), fun a l => ⟨?_, ?_⟩⟩
  · have a := (excess_mono₂ (Deform.map_one Y ▸ map_le_span (.one W) Y) le_rfl _).trans (near 0 (by simp))
    have b : exc (g + L.up J) ↓(S J) Y ≤ (q + 1) * (ξ * J) := by
      grw [excess_inf_right_le₂, excess_eq_zero_of_le le_rfl, excess_finsetInf_le_sum₂, sum_le_card_nsmul _ _ _ fun a _ => loss a]; simp
    rw [add_zero] at a; rw [div_le_iff₀ (by positivity)] at mean
    linarith [show co L Z g J / J ≤ excess L g (fun _ => ⊤) S + (q + 3) * ξ from (div_le_iff₀ (by positivity)).2
      (((excess_triangle₃ ..).trans (add_le_add mean ((excess_triangle₃ ..).trans (add_le_add b a)))).trans_eq (by ring))]
  · obtain ⟨I, k, same⟩ := lin.near (tick .one q a + L.up 1)
    replace same := same 0; rw [← add_assoc, row] at k same; rw [show Dir.slow.by 0 = 0 by simp, add_zero] at same
    obtain ⟨N, k, close⟩ := exists_formula k p
    rw [← gap_congr same gap_self] at close
    refine ⟨fun j => (pole W L 0 (J + 1)).endo.pull ((pencilSpan L)^[j] N), (IsFamily.pencilSpan k).pull (pos.add _) _ rfl, ?_⟩
    exact ⟨(((Within.pencilSpan (L := L) ((excess_swap_le_gap ..).trans close)).pull (pole W L 0 (J + 1))).trans (back (T := fun _ => Z) (tick .one q a) (.const Z))).mono le_rfl le_rfl,
      into _ ((excess_le_gap₂ ..).trans close)⟩
  let b : Iic q := ⟨a, mem_Iic.2 l⟩
  refine ⟨insert (z b) (s b), ⟨(card_insert_le _ _).trans (Nat.succ_le_of_lt (card b).1), (forall_mem_insert ..).2 (card b).2⟩, ?_⟩
  refine key (tick .one q a) ((Grows.finsetSup (insert (z b) (s b)) fun y => ha.push y.endo).sup hb) ((spans b).mono (span_mono _ (inf_le_inf_left _ (Finset.inf_le (mem_univ b)))) ?_)
  simp only [Endo.map_principal, ← principal_finsetSup, ← principal_sup]; refine down_mono ?_
  rw [sup_insert, sup_assoc]; gcongr with y; exacts [(z b).endo.gc_push.monotone_l (sa J), y.endo.gc_push.monotone_l (sa J), rb J]

end FormsAsCovers.Summit.Products.Generic
