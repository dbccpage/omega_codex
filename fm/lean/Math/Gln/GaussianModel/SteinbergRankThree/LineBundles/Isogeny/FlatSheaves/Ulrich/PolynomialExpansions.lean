import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Ulrich.Monomials
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Ulrich.Relations
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Ulrich.Relations
open GaussianFoundations GaussianFoundations.Laurent Finset Function
variable {L : Lin} [Scalars L] {R ι α : Type} [CommRing R] [Algebra ℂ R] [Fintype α] [Fintype ι] (Z : Relations L R) (P : ι → Pt R)
  {a b : ι →₀ ℕ} {q q' : Poly (Op L) ι} {r r' : R} {j k : ι} {n n' : ℕ}

def Expands (Q : Pt R) (r : R) (c : Fin (n + 1) → Op L) : Prop :=
  ∀ v, r • Z.of v = ∑ i : Fin (n + 1), (Q.x₀ ^ (n - i) * Q.x₁ ^ i.1) • Z.of (c i v)

def Rep (a : ι →₀ ℕ) (q : Poly (Op L) ι) (r : R) : Prop := ∃ (α : Type) (_ : Fintype α) (d : α → ι →₀ ℕ) (c : α → Op L),
  (∀ i, d i ≤ a) ∧ ∑ i, .single (d i) (c i) = q ∧ ∀ v, r • Z.of v = ∑ i, mono P a (d i) • Z.of (c i v)

structure RepPt (j : ι) (q : Pt (Poly (Op L) ι)) (Q : Pt R) : Prop where
  x₀ : Z.Rep P (.single j 1) q.x₀ Q.x₀
  x₁ : Z.Rep P (.single j 1) q.x₁ Q.x₁
  η : Z.Rep P (2 • .single j 1) q.η Q.η

variable {Z P}

theorem Expands.rep {c : Fin (n + 1) → Op L} (h : Z.Expands (P j) r c) (e : ∑ i : Fin (n + 1), .single (.single j i) (c i) = q) :
    Z.Rep P (.single j n) q r := ⟨_, _, _, c, fun i => Finsupp.single_mono i.is_le, e, by simpa [Expands] using h⟩

namespace Rep

theorem const (c : ℂ) : Z.Rep P 0 (.single 0 (scalar c)) (algebraMap ℂ R c) :=
  ⟨Unit, inferInstance, 0, fun _ => scalar c, by simp [-algebraMap_smul, of_smul]⟩

theorem single (h : b ≤ a) : Z.Rep P a (.single b 1) (mono P a b) := ⟨Unit, inferInstance, fun _ => b, 1, by simpa⟩

theorem cast (h : Z.Rep P a q r) (e : a = b) : Z.Rep P b q r := e ▸ h

theorem add (h : Z.Rep P a q r) (k : Z.Rep P b q' r') (e : b = a := by abel) : Z.Rep P a (q + q') (r + r') := by
  obtain ⟨α, _, d, c, l, rfl, h⟩ := h
  obtain ⟨β, _, d', c', l', rfl, h'⟩ := k.cast e
  exact ⟨α ⊕ β, inferInstance, Sum.elim d d', Sum.elim c c', by simp [add_smul, l, l', h, h']⟩

theorem neg : Z.Rep P a q r → Z.Rep P a (-q) (-r)
  | ⟨α, _, d, c, l, e, h⟩ => ⟨α, ‹_›, d, -c, l, by simp [h, e]⟩

theorem sub (h : Z.Rep P a q r) (k : Z.Rep P b q' r') (e : b = a := by abel) : Z.Rep P a (q - q') (r - r') := by
  simpa only [sub_eq_add_neg] using h.add k.neg e

theorem mul (h : Z.Rep P a q r) (k : Z.Rep P b q' r') : Z.Rep P (a + b) (q * q') (r * r') := by
  obtain ⟨α, _, d, c, l, rfl, h⟩ := h
  obtain ⟨β, _, d', c', l', rfl, k⟩ := k
  refine ⟨α × β, inferInstance, fun p => d p.1 + d' p.2, fun p => c p.1 * c' p.2, fun _ => add_le_add (l _) (l' _),
    by simp [Fintype.sum_prod_type, sum_mul_sum], fun v => ?_⟩
  simp only [mul_smul r, k, smul_sum, smul_comm r, h]
  simp [Fintype.sum_prod_type_right, mono_add P (l _) (l' _), smul_smul, mul_comm]

theorem one : Z.Rep P 0 1 1 := mono_zero P ▸ single le_rfl

theorem pow (h : Z.Rep P a q r) : ∀ n : ℕ, Z.Rep P (n • a) (q ^ n) (r ^ n)
  | 0 => by simpa using one
  | n + 1 => by simpa only [pow_succ, succ_nsmul] using (h.pow n).mul h

theorem prod {a : Fin n → ι →₀ ℕ} {q r : Fin n → _} (h : ∀ i, Z.Rep P (a i) (q i) (r i)) : Z.Rep P (∑ i, a i) (List.ofFn q).prod (∏ i, r i) := by
  induction n with
  | zero => simpa using one
  | succ n i => rw [Fin.sum_univ_succ, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]; exact (h 0).mul (i fun _ => h _)

end Rep

theorem RepPt.turn {q Q} (h : Z.RepPt P j q Q) (c : ℂ) : Z.RepPt P j (q.turn (.single 0 (scalar c))) (Q.turn (algebraMap ℂ R c)) :=
  ⟨h.x₀, ((Rep.const c).mul h.x₁).cast (zero_add _), h.η⟩

theorem RepPt.segre {q q' Q Q'} (h : Z.RepPt P j q Q) (h' : Z.RepPt P k q' Q') :
    ∀ r c, Z.Rep P (2 • .single j 1 + 2 • .single k 1) (q.segre q' r c) (Q.segre Q' r c)
  | 0, 0 => ((h.x₀.pow 2).mul (h'.x₀.pow 2)).sub ((h.x₁.pow 2).mul (h'.x₁.pow 2))
  | 0, 1 => (((h.x₀.mul h.x₁).mul h'.η).sub ((h.η.mul h'.x₀).mul h'.x₁)).cast (by abel)
  | 1, 0 => (((h.x₀.mul h.x₁).mul h'.η).add ((h.η.mul h'.x₀).mul h'.x₁)).cast (by abel)
  | 1, 1 => ((h.x₁.pow 2).mul (h'.x₀.pow 2)).sub ((h.x₀.pow 2).mul (h'.x₁.pow 2))

theorem RepPt.coords {q Q} (h : Z.RepPt P j q Q) (m : q' ∈ q.coords) : ∃ a r, Z.Rep P a q' r := by
  obtain rfl | rfl | rfl := m; exacts [⟨_, _, h.x₀⟩, ⟨_, _, h.x₁⟩, ⟨_, _, h.η⟩]

variable [DecidableEq ι]

variable (Z P) in
structure IsFree : Prop where
  out {α : Type} [Fintype α] {a : ι →₀ ℕ} {d : α → ι →₀ ℕ} {v : α → L.M} :
    (∀ i, d i ≤ a) → ∑ i, mono P a (d i) • Z.of (v i) = 0 → ∀ k, ∑ i with d i = k, v i = 0

theorem isFree (h : ∀ a, (Z.sub fun d : Iic a => mono P a d) = ⊥) : Z.IsFree P := by
  refine ⟨fun {α _ a d v} l e k => ?_⟩
  by_cases m : k ∈ Iic a
  · refine congrFun (Lin.Sub.mem_bot.1 ((h a).le (Z.mem_sub.2 ?_ : (fun k : Iic a => ∑ i with d i = k, v i) ∈ _))) ⟨k, m⟩
    rw [← e, ← sum_fiberwise_of_maps_to (g := d) fun i _ => mem_Iic.2 (l i), ← sum_coe_sort (Iic a)]
    simp only [map_sum, smul_sum]; congr! 4; simp_all
  · exact sum_eq_zero (by grind)

namespace IsFree
variable (F : Z.IsFree P)
include F

theorem eq {d : α → ι →₀ ℕ} {v w : α → L.M} (inj : Injective d) (l : ∀ i, d i ≤ a)
    (e : ∑ i, mono P a (d i) • Z.of (v i) = ∑ i, mono P a (d i) • Z.of (w i)) (i) : v i = w i := by
  classical simpa [inj.eq_iff, sum_filter, sub_eq_zero] using F.out (v := v - w) l (by simp [smul_sub, e]) (d i)

theorem eq_single {v w : Fin (n + 1) → L.M} (e : ∑ i : Fin (n + 1), ((P j).x₀ ^ (n - i) * (P j).x₁ ^ i.1) • Z.of (v i) =
    ∑ i : Fin (n + 1), ((P j).x₀ ^ (n - i) * (P j).x₁ ^ i.1) • Z.of (w i)) : ∀ i, v i = w i :=
  F.eq ((Finsupp.single_injective j).comp Fin.val_injective) (fun i => Finsupp.single_mono i.is_le) (by simpa)

theorem single (j) : Z.IsFree fun _ : Unit => P j := ⟨fun {_ _ _ _ v} l e k => by
  simpa [(Finsupp.single_injective j).eq_iff, Finsupp.unique_ext_iff] using
    F.out (v := v) (fun i => Finsupp.single_mono (i := j) (l i ())) (by simp only [mono_single]; simpa [mono] using e) (.single j (k ()))⟩

theorem coeff {q : α → Poly (Op L) ι} {r : α → R} (h : ∀ i, Z.Rep P a (q i) (r i)) {v} (m : v ∈ Z.sub r) (k) : ∑ i, (q i).coeff k (v i) = 0 := by
  choose β _ d c l e h using h
  simpa [← e, sum_filter, Fintype.sum_sigma, Finsupp.single_apply, DFunLike.ite_apply] using
    F.out (v := fun p : Σ i, β i => c p.1 p.2 (v p.1)) (fun p => l p.1 p.2) (by simpa [mem_sub, h, Fintype.sum_sigma] using m) k

theorem unique (h : Z.Rep P a q r) (k : Z.Rep P b q' r') (e : r = r') (f : b = a := by abel) : q = q' := by
  ext d v
  simpa [sub_eq_zero] using F.coeff (α := Unit) (fun _ => h.sub k f) (v := fun _ => v) (by simp [mem_sub, e]) d

theorem lies {q Q} {t : ℂ} (h : Z.RepPt P j q Q) (l : Q.Lies (algebraMap ℂ R t)) : q.Lies (.single 0 (scalar t)) :=
  have two : Z.Rep P 0 2 2 := by simpa only [one_add_one_eq_two] using Rep.one.add (Z := Z) (P := P) .one
  F.unique (h.η.pow 2) (((h.x₀.pow 4).sub (((two.mul (.const t)).mul (h.x₀.pow 2)).mul (h.x₁.pow 2))).add (h.x₁.pow 4)) l

theorem commute {c : Fin (n + 1) → Op L} {c' : Fin (n' + 1) → Op L} (ne : j ≠ k) (h : Z.Expands (P j) r c) (h' : Z.Expands (P k) r' c') (i i') :
    Commute (c i) (c' i') := by
  have l {n} (j : ι) (i : Fin (n + 1)) : Finsupp.single j i.1 ≤ .single j n := Finsupp.single_mono i.is_le
  refine Op.ext fun v => F.eq (α := Fin _ × Fin _) (v := fun p => c p.1 (c' p.2 v)) (w := fun p => c' p.2 (c p.1 v)) (fun p q e => ?_)
    (fun p => add_le_add (l j p.1) (l k p.2)) ?_ (i, i')
  · ext; simpa [ne] using congr($e j); simpa [ne] using congr($e k)
  · have := smul_comm r r' (Z.of v)
    rw [h, h'] at this
    simp only [smul_sum, smul_comm r, smul_comm r', h _, h' _] at this
    conv_lhs => rw [Fintype.sum_prod_type_right]
    simp only [Fintype.sum_prod_type, mono_add P (l _ _) (l _ _), mono_single, smul_smul] at this ⊢
    rw [← this]; congr! 3; exact mul_comm ..
