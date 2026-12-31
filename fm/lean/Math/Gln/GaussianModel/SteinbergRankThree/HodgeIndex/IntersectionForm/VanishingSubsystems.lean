import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.GenericSequences
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.LocalVanishing
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Multiplicity.IterationData

noncomputable section

namespace SteinbergRankThree.Hodge.Form
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hulls Letters

variable {Ω : Lin} [Tensor Ω] (V : Variety Ω)

structure Small (s J e : ℝ) (N A : Ω.Sub Unit) (Y : V.points.Pt → Ω.Sub Unit) : Prop where
  price : 0 ≤ J
  source : V.const N
  kernel : V.field A
  new : IsNew V.const Y
  le (y) : Y y ≤ N
  out : ∃ B, V.field B ∧ exc B A + J * flaw V.points s B Y ≤ e

def Vanishes (s J e : ℝ) (X : Sys Ω) (K : List V.points.Pt → Sys Ω) : Prop :=
  ∃ N A Y, Small V s J e N A Y ∧ sys N A = X ∧ (fun E => sys (meet N Y E) A) = K

structure Lies {α : Type} (S : Set Site) (N A : Ω.Sub Unit) (Y : α → Ω.Sub Unit) : Prop where
  source : On S N
  kernel : On S A
  new (y) : On S (Y y)

variable {V} {s s' J e e' : ℝ} {N A N' A' C : Ω.Sub Unit} {Y Y' : V.points.Pt → Ω.Sub Unit} {S T : Set Site} {X X' M : Sys Ω}
  {K K' : List V.points.Pt → Sys Ω}

theorem Lies.meet (h : Lies S N A Y) (E) : On S (meet N Y E) := meet_mem h.1 h.3 E
theorem Lies.mono (h : Lies S N A Y) (l : S ⊆ T) : Lies T N A Y := ⟨On.mono h.1 l, On.mono h.2 l, fun y => On.mono (h.3 y) l⟩

theorem flaw_perm_le_flaw (a : V.field A) (y : IsNew V.const Y) (g) : flaw V.points s (perm g A) (fun x => perm g (Y x)) ≤ flaw V.points s A Y := by
  unfold flaw; split_ifs with p; exacts [V.points.copy g p a y, le_rfl]

namespace Small

theorem zero (j : 0 ≤ J) (n : V.const N) (a : V.field A) : Small V 0 J 0 N A fun _ => N :=
  ⟨j, n, a, .const n, fun _ => le_rfl, A, a, by simp [flaw_eq_zero_of_nonpos]⟩

theorem old (j : 0 ≤ J) (n : V.const N) (a : V.field A) (c : V.const C) (l : C ≤ N) : Small V s J (exc C A) N A fun _ => C :=
  ⟨j, n, a, .const c, fun _ => l, C, V.le c, by grw [positiveOrderDefect_const_nonpos V.le c (V.le c) le_rfl]; simp⟩

variable (h : Small V s J e N A Y)
include h

theorem meet (E) : V.const (meet N Y E) := meet_mem (P := V.const.toClass) h.source h.new.mem E

theorem mono (o : s' ≤ s) (l : e ≤ e') : Small V s' J e' N A Y :=
  { h with out := h.out.imp fun B ⟨b, i⟩ => ⟨b, by grw [flaw_le_flaw_of_le b b h.new h.new o le_rfl le_rfl, i, l]; exact h.price⟩ }

theorem copy (g) : Small V s J e (perm g N) (perm g A) fun y => perm g (Y y) :=
  have ⟨j, n, a, y, l, B, b, i⟩ := h
  ⟨j, V.const.perm_mem g n, V.field.perm_mem g a, y.copy g, by simpa, _, V.field.perm_mem g b, by grw [flaw_perm_le_flaw b y]; simpa⟩

theorem sup (h' : Small V s J e' N A Y') : Small V s J (e + e') N A fun y => Y y ⊔ Y' y := by
  obtain ⟨⟨j, n, a, y, l, B, b, i⟩, -, -, -, y', l', B', b', i'⟩ := And.intro h h'
  have c : V.field (B ⊔ B') := Class.sup _ b b'
  refine ⟨j, n, a, y.sup y', fun x => sup_le (l x) (l' x), _, c, ?_⟩
  grw [← Pi.sup_def, positiveOrderDefect_sup_le c y y', flaw_le_flaw_of_le c b y y le_rfl le_sup_left le_rfl, flaw_le_flaw_of_le c b' y' y' le_rfl le_sup_right le_rfl, excess_sup_le₂]
  linarith

theorem restrict (c : V.const C) : Small V s J e C A fun y => Y y ⊓ C :=
  have ⟨j, _, a, y, _, B, b, i⟩ := h
  ⟨j, c, a, y.inf (.const c), fun _ => inf_le_right, B, b, le_trans (by gcongr; exact flaw_le_flaw_of_le b b (y.inf (.const c)) y le_rfl le_rfl inf_le_left) i⟩

theorem eventually_lies : ∀ᶠ S in Site.large, Lies S N A Y := by
  obtain ⟨T, t, o⟩ := h.new.sites
  filter_upwards [eventually_on N, eventually_on A, show ∀ᶠ S in Site.large, T ⊆ S from ⟨T, t, fun _ l _ => l⟩] with S n a l
  exact ⟨n, a, fun y => On.mono (o y) l⟩

variable [Complete Ω]

theorem exists_off (t : T.Countable) (o : Lies Tᶜ N A Y) :
    ∃ B, V.field B ∧ On Tᶜ B ∧ exc ⊤ B ≤ exc N A ∧ exc (N ⊓ B) A + J * flaw V.points s B Y ≤ e := by
  obtain ⟨B, b, oB, i⟩ : ∃ B, V.field B ∧ On Tᶜ B ∧ exc B A + J * flaw V.points s B Y ≤ e := by
    obtain ⟨B, b, i⟩ := h.out
    obtain ⟨U, u, l⟩ := Site.exists_large h.eventually_lies
    obtain ⟨g, R, f, -, -, d, oB⟩ := exists_perm_fresh (S := U ∩ Tᶜ) (u.mono Set.inter_subset_left) t B
    refine ⟨_, V.field.perm_mem g b, by sites, le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ h.price)) i⟩
    · conv_lhs => rw [← On.fixed (On.inter l.2 o.2) f]
      simp
    · simpa only [fun y => On.fixed (On.inter (l.3 y) (o.3 y)) f] using flaw_perm_le_flaw (s := s) b h.new g
  obtain ⟨j, n, a, y, l, -⟩ := h
  obtain ⟨C, c, oC, k⟩ := V.polarised_const_rich.exists_isCompl_off (V.old (V.le n)) t o.1
  have f : V.field (B ⊔ A) := Class.sup _ b a
  have f' := V.field.inf f (V.le n)
  have f'' : V.field ((B ⊔ A) ⊓ N ⊔ C) := Class.sup _ f' (V.le c)
  have q : N ⊓ ((B ⊔ A) ⊓ N ⊔ C) = (B ⊔ A) ⊓ N := by rw [inf_comm, sup_inf_assoc_of_le C inf_le_right, k.symm.inf_eq_bot, sup_bot_eq]
  refine ⟨_, f'', by sites [o.1, o.2], ?_, le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ j)) i⟩
  · grw [← k.sup_eq_top, excess_sup_right_le, excess_inf_self₂, ← le_sup_right]
  · grw [q, inf_le_left, excess_sup_le₂]; simp
  · grw [flaw_le_flaw_of_le f'' f' y y le_rfl le_sup_left le_rfl, positiveOrderDefect_inf_le f (V.le n) y, flaw_le_flaw_of_le f b y y le_rfl le_sup_left le_rfl,
      flaw_le_flaw_of_le (V.le n) (V.le n) y (.const n) le_rfl le_rfl l, positiveOrderDefect_const_nonpos V.le n (V.le n) le_rfl, add_zero]

theorem mul (h' : Small V s' J e' N' A' Y') (c : S.Countable) (o : Lies S N A Y) (o' : Lies Sᶜ N' A' Y') :
    Small V (s + s') J (e * exc N' A' + e' * exc N A) (N ⊓ N') (A ⊔ A') fun y => Y y ⊓ Y' y := by
  obtain ⟨B', b', oB', t', i'⟩ := h'.exists_off c o'
  obtain ⟨U, u, l, oU⟩ := Site.exists_large (h'.eventually_lies.and (eventually_on B'))
  replace o := o.mono (show S ⊆ (U ∩ Sᶜ)ᶜ by grind)
  obtain ⟨B, b, oB, t, i⟩ := h.exists_off (u.mono Set.inter_subset_left) o
  replace o' : Lies (U ∩ Sᶜ)ᶜᶜ N' A' Y' := by rw [compl_compl]; exact ⟨On.inter l.1 o'.1, On.inter l.2 o'.2, fun y => On.inter (l.3 y) (o'.3 y)⟩
  replace oB' : On (U ∩ Sᶜ)ᶜᶜ B' := by sites
  have n := V.const.inf h.source h'.source
  have f : V.field (B ⊔ B') := Class.sup _ b b'
  have y := h.new.inf h'.new
  have le (x) := inf_le_inf (h.le x) (h'.le x)
  have j := h.price
  refine ⟨j, n, Class.sup _ h.kernel h'.kernel, y, le, _, V.field.inf (V.le n) f, ?_⟩
  have z := positiveOrderDefect_nonneg (P := V.points) (s := s) b h.new
  have z' := positiveOrderDefect_nonneg (P := V.points) (s := s') b' h'.new
  grw [← Pi.inf_def, positiveOrderDefect_inf_le (V.le n) f y, flaw_le_flaw_of_le (V.le n) (V.le n) y (.const n) le_rfl le_rfl le, positiveOrderDefect_const_nonpos V.le n (V.le n) le_rfl,
    flaw_add_sup_inf_le b b' h.new h'.new oB o.3 oB' o'.3, t, t', kernel_inf_sup o.1 oB o'.1 oB', excess_sup_le₂, excess_inf_sup_of_on_compl₂ (Class.inf _ o.1 oB) o.2 o'.1 o'.2,
    excess_inf_sup_of_on_compl₂ o.1 o.2 (Class.inf _ o'.1 oB') o'.2, ← i, ← i']
  · linarith
  all_goals simp

end Small

theorem vanishes_sys : Vanishes V s J e (sys N A) K ↔ ∃ Y, Small V s J e N A Y ∧ (fun E => sys (meet N Y E) A) = K := by
  refine ⟨?_, fun ⟨Y, h, k⟩ => ⟨N, A, Y, h, rfl, k⟩⟩
  rintro ⟨N, A, Y, h, q, rfl⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 q
  exact ⟨_, h.copy g, by simp only [← perm_meet, sys_perm]⟩

theorem Small.vanishes (h : Small V s J e N A Y) : Vanishes V s J e (sys N A) fun E => sys (Form.meet N Y E) A := ⟨N, A, Y, h, rfl, rfl⟩

namespace Vanishes

theorem zero (j : 0 ≤ J) (x : X.Over V.const V.field) : Vanishes V 0 J 0 X fun _ => X := by simpa using (Small.zero j x.1 x.2).vanishes

variable (h : Vanishes V s J e X K)
include h

theorem price : 0 ≤ J := let ⟨_, _, _, h, _⟩ := h; h.price

theorem mono (o : s' ≤ s) (l : e ≤ e') : Vanishes V s' J e' X K := let ⟨N, A, Y, h, q⟩ := h; ⟨N, A, Y, h.mono o l, q⟩

theorem isSub (E) : (K E).IsSub V.const X := by
  obtain ⟨N, A, Y, h, rfl, rfl⟩ := h
  exact Sys.isSub_sys (h.meet E) meet_le A

theorem exists_off (c : S.Countable) : ∃ N A Y, Small V s J e N A Y ∧ Lies Sᶜ N A Y ∧ sys N A = X ∧ (fun E => sys (meet N Y E) A) = K := by
  obtain ⟨N, A, Y, h, rfl, rfl⟩ := h
  obtain ⟨T, t, o⟩ := Site.exists_large h.eventually_lies
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨_, _, _, h.copy g, .mono ⟨On.image o.1 g, On.image o.2 g, fun y => On.image (o.3 y) g⟩ d.subset_compl_left,
    by simp only [← perm_meet, sys_perm, and_self]⟩

theorem sup (h' : Vanishes V s J e' X K') : ∃ L, Vanishes V s J (e + e') X L ∧ ∀ E, (K E).IsSub V.const (L E) ∧ (K' E).IsSub V.const (L E) := by
  obtain ⟨N, A, Y, h, rfl, rfl⟩ := h
  obtain ⟨Y', i, rfl⟩ := vanishes_sys.1 h'
  exact ⟨_, (h.sup i).vanishes, fun E => ⟨Sys.isSub_sys (h.meet E) (meet_mono le_rfl fun _ => le_sup_left) A,
    Sys.isSub_sys (i.meet E) (meet_mono le_rfl fun _ => le_sup_right) A⟩⟩

variable [Complete Ω]

theorem mul (h' : Vanishes V s' J e' X' K') : Vanishes V (s + s') J (e * X'.rank + e' * X.rank) (X * X') fun E => K E * K' E := by
  obtain ⟨N, A, Y, h, rfl, rfl⟩ := h
  obtain ⟨S, c, o⟩ := Site.exists_large h.eventually_lies
  obtain ⟨N', A', Y', i, o', rfl, rfl⟩ := h'.exists_off c
  simpa only [sys_mul o.1 o.2 o'.1 o'.2, fun E => sys_mul (o.meet E) o.2 (o'.meet E) o'.2, meet_inf, Sys.rank_sys] using (h.mul i c o o').vanishes

theorem mul_right (m : M.Over V.const V.field) : Vanishes V s J (e * M.rank) (X * M) fun E => K E * M := by simpa using h.mul (zero h.price m)

omit h in
theorem pow (h : Vanishes V s J (e * X.rank) X K) (j : ℕ) : Vanishes V (j * s) J (j * e * (X ^ j).rank) (X ^ j) fun E => K E ^ j := by
  induction j with
  | zero => simpa using zero h.price .one
  | succ j i => simpa only [pow_succ] using (i.mul h).mono (by push_cast; linarith) (by simp only [Sys.rank_mul]; push_cast; linarith)

end Vanishes
end SteinbergRankThree.Hodge.Form
