import Gln.GaussianModel.QuaternionForms.WeilGroup.LeadingTerm

namespace QuaternionForms.Weil
open Subgroup Local Filter Topology WeilGroup
open scoped commutatorElement
variable {D : Type} [Group D] {R : ℝ → Subgroup D} {p : ℕ} [prime : Fact p.Prime] {q : D →* WeilGroup p} {A H J K : Subgroup D} {s u v : ℝ}

theorem commutator_mem_left {x x' y : D} (a : x ∈ normalizer (H : Set D)) (b : y ∈ normalizer (H : Set D)) (k : x⁻¹ * x' ∈ H) (m : ⁅x, y⁆ ∈ H) :
    ⁅y, x'⁆ ∈ H := by
  convert inv_mem (mul_mem (conj_mem a (mul_mem k (conj_mem b (inv_mem k)))) m) using 1
  simp only [commutatorElement_def]; group

variable [TopologicalSpace D] [IsTopologicalGroup D]

namespace Over
variable (h : Over R q)
include h

theorem sharp (k : Step R q J A p 1) (o : IsOpen (H : Set D)) (le : H ≤ A) (nor : J ≤ normalizer (H : Set D)) (ab : Abelian A H) (one : 1 ≤ v)
    (small : v + 2 ≤ J.relIndex (R 0)) (bl : Below (up R J) H (v + 1)) {j : ℝ} (lt : p * (v - 1) < j) {τ} (t : τ ∈ up R J (1 + 1)) :
    Centralises τ (up R A (j + 1)) H := fun g mg => by
  have lp := h.one_le k
  obtain ⟨C, sq⟩ := h.square (H.relIndex J)
  obtain ⟨e, ce, le', -⟩ := exists_coprime p (abs_nonneg (C / (j - p * (v - 1))))
  have large := (div_lt_iff₀ (sub_pos.2 lt)).1 (lt_of_abs_lt le')
  obtain ⟨n₀, sq⟩ := sq (e * v + 1)
  obtain ⟨J₁, k₁, -⟩ := h.tame k.base ce
  have l₁ := h.one_le k₁
  obtain ⟨m, cm, lm, lm'⟩ := exists_coprime p (x := e * v) (by positivity)
  obtain ⟨J₂, e₂, l₂, k₂⟩ := h.big k₁.top cm (by rw [k₁.relIndex]; rify; nlinarith) (n₀ + 2)
  have sub := k₂.le.trans k₁.le
  have below {K x} (a : 1 ≤ x) (b : x ≤ v) (bl : Below (up R J) K (x + 1)) : Below (up R J₂) (K ⊓ J₂) (e * x + 1) := fun s l =>
    le_inf (((h.up k₂.top).anti (by grind : min (s - 1) m + 1 ≤ s)).trans ((h.low k₂ (min_le_right _ _)).trans_le
      (inf_le_right.trans (h.below k₁ (by linarith) bl _ (by simp; constructor <;> nlinarith))))) up_le
  have lift {x g} (pos : 0 < x) (mg : g ∈ up R J (x + 1)) : ∃ a ∈ up R J₂ (e * x + 1), a⁻¹ * g ∈ H := by
    obtain l | l := lt_or_ge v x
    · exact ⟨1, one_mem _, by simpa using bl _ (by simpa) mg⟩
    have l : e * x ≤ m := by nlinarith
    rw [← h.high k₁ pos, zero_add, sub_zero] at mg
    obtain ⟨a, ma, c, mc, rfl⟩ := (mem_sup_iff' (g := g) (k₂.le.trans (h.normal_up k₁.top (m + 1)))).1
      (by rw [sup_comm, k₂.one.sup, h.zero k₁.top]; exact mg.1)
    refine ⟨a, h.low k₂ l ▸ ⟨ma, (mul_mem_cancel_right ((h.up k₁.top).anti (by simpa) mc)).1 mg⟩, ?_⟩
    simpa using h.below k₁ (by linarith) bl _ (by simpa) mc
  have onto (g) (mg : g ∈ J) : ∃ a ∈ up R J₂ (e + 1), a⁻¹ * g ∈ A := by
    obtain ⟨c, mc, b, mb, rfl⟩ := (mem_sup_iff (g := g) (k.le.trans (h.normal_up k.base _))).1 (by rwa [k.one.sup, h.zero k.base])
    obtain ⟨a, x, y⟩ := lift one_pos mc
    exact ⟨a, by simpa using x, mul_assoc a⁻¹ c b ▸ mul_mem (le y) mb⟩
  have k' : Step R q J₂ (A ⊓ J₂) p e := by
    refine ⟨k₂.top, k.top.inf k₂.top, inf_le_right, ⟨(k.top.inf k₂.top).isOpen, ?_, by simpa using below le_rfl one k.one.below⟩, ?_,
      normal_inf (sub.trans k.normal) le_normalizer⟩
    · rw [h.zero k₂.top]
      refine (sup_le up_le inf_le_right).antisymm fun g mg => ?_
      obtain ⟨a, x, y⟩ := onto g (sub mg)
      simpa using mul_mem_sup x (mem_inf.2 ⟨y, mul_mem (inv_mem (up_le x)) mg⟩)
    · rw [inf_relIndex_right, ← k.index]
      exact relIndex_eq_of_cosets sub fun g mg => (onto g mg).imp fun _ => .imp_left (up_le ·)
  obtain ⟨n, cn, ln, ln'⟩ := exists_coprime p n₀.cast_nonneg
  obtain ⟨W, e₃, l₃, w⟩ := h.big k'.top cn (le_trans (le_trans (mod_cast ln') l₂) (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (h.filt.index_ne k'.top.isOpen 0)) (by rw [k'.relIndex, k₂.relIndex]; exact (dvd_mul_right _ _).mul_left _))) n₀
  obtain ⟨τ', t', dt⟩ := lift one_pos t
  obtain ⟨g', mg', dg⟩ : ∃ a ∈ up R (A ⊓ J₂) (e * j + 1), a⁻¹ * g ∈ H := by
    obtain l | l := le_or_gt j 1
    · rw [h.low k l] at mg
      obtain ⟨a, x, y⟩ := lift (by nlinarith) mg.2
      rw [h.low k' (by nlinarith)]
      exact ⟨a, ⟨⟨A.inv_mem_iff.1 ((A.mul_mem_cancel_right mg.1).1 (le y)), x.1⟩, x⟩, y⟩
    · obtain ⟨x, rfl⟩ : ∃ x, j = 1 + p * (x - 1) := ⟨1 + (j - 1) / p, by field⟩
      have l : 1 < x := by nlinarith
      rw [show e * (1 + p * (x - 1)) = e + p * (e * x - e) by ring, h.high k' (by nlinarith)]
      exact lift (by linarith) (h.high k l ▸ mg)
  have ev : e ≤ e * v := by nlinarith
  have := sq (H ⊓ J₂) (A ⊓ J₂) J₂ W (o.inter k₂.top.isOpen) (inf_le_inf_right _ le) inf_le_right k₂.top.le (normal_inf (sub.trans nor) le_normalizer)
    k'.normal w.normal (by rw [inf_relIndex_right]; exact relIndex_le_of_le_right sub (h.index_ne k.base o)) (below one le_rfl bl)
    (fun a x b y => ⟨ab a x.1 b y.1, cen_self (le_normalizer x.2) b y.2⟩) (l₃.trans w.index.ge) _ (by linarith) w.one _ (by nlinarith)
    (h.below k' ev (below one le_rfl bl)) _ (by simp) τ' t' g' ((h.up k'.top).anti (by rw [max_eq_left (by nlinarith)]; linarith) mg')
  exact commutator_mem_left (nor (sub mg'.1.2)) (nor t.1) dg (commutator_mem_left (nor (sub t'.1)) (nor (sub mg'.1.2)) dt this.1)

variable [T2Space D]

theorem exists_below (c : IsClassical R q J) (o : IsOpen (K : Set D)) (l : up R J (u + 1) ≤ K) (lt : s < u) :
    ∃ v < u, s ≤ v ∧ Below (up R J) K (v + 1) := by
  by_cases n : up R J 0 ≤ K
  · exact ⟨s, lt, le_rfl, fun _ _ => ((h.up c).le _).trans n⟩
  obtain ⟨b, -, n, bl⟩ := (h.up c).exists_last o n
  exact ⟨max s (b - 1), max_lt lt (lt_of_not_ge fun k => n (((h.up c).anti (by linarith)).trans l)), le_max_left _ _, bl.mono (by grind)⟩

theorem hasseArf_slope_integer_of_abelian (s : Slope R q J K u) : Abelian J K → ∃ n : ℕ, u = n := by
  refine h.descend (P := fun J u => Abelian J K → ∃ n : ℕ, u = n) (fun _ n _ _ => ⟨n, rfl⟩) (fun J J' u l b s k hl eb lt ih ab => ?_) s
  obtain ⟨n, en⟩ := ih (ab.mono k.le le_rfl)
  have one := h.one_le k
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by rify; nlinarith : b ≤ n)
  by_cases cop : l ∣ j
  · obtain ⟨m, rfl⟩ := cop
    exact ⟨m + b, mul_left_cancel₀ (by positivity : (l : ℝ) ≠ 0) (by push_cast at en ⊢; linarith)⟩
  have s' := en ▸ h.slope s k b.cast_nonneg lt
  have eu := en ▸ h.high k lt
  obtain ⟨θ, f, pos, d, large, t⟩ := h.exists_frobenius (K := K ⊓ J') (s.isOpen.inter k.top.isOpen) (10 ^ 4)
  obtain ⟨A, le, c, cen, ab', bl, i, act⟩ := h.abelian k.top (h.normalises k.top (cen_mono t le_rfl inf_le_right)) d pos (j + b)
  obtain ⟨τ, mt, out⟩ : ∃ τ ∈ up R J (b + 1), τ ∉ J' := SetLike.not_le_iff_exists.1 <| by
    rw [← relIndex_eq_one, k.one.relIndex (h.up k.base), h.zero k.base, k.index]; exact hl.ne_one
  refine absurd (fun g mg => ?_) s'.last
  obtain ⟨a, ma, near⟩ := act J l b j k hl (cen_mono t k.base.le inf_le_right) eb cop rfl τ mt.1 out g mg
  refine K.inv_mem_iff.1 ((K.mul_mem_cancel_right (ab τ mt.1 a (k.le ma.1))).1
    (h.decompose k.top le (h.leading s' d large t le c.isOpen cen ab' bl i) (mem_inf.2 ⟨mul_mem (mem_sup_left (inv_mem mg)) ?_, near⟩)))
  split_ifs at eb with e; swap
  · subst eb; exact mem_sup_left (cen_self (eu ▸ h.normal_up k.base _ mt.1) a ma)
  subst eb e
  rw [Nat.cast_one] at k lt mt
  rw [eu]
  set B := up R J (u + 1) ⊔ K ⊓ A
  obtain ⟨H, mem⟩ : ∃ H : Subgroup D, ∀ a, a ∈ H ↔ ∀ g ∈ J, g * a * g⁻¹ ∈ B := ⟨⨅ g ∈ J, B.comap (MulAut.conj g).toMonoidHom, by simp⟩
  have o : IsOpen (H : Set D) := isOpen_mono (H₁ := B.normalCore) (fun a m => (mem a).2 fun g _ => m g)
    (h.balanced.isOpen_core (isOpen_mono le_sup_right (s.isOpen.inter c.isOpen)))
  obtain ⟨v, lv, lv', bl⟩ := h.exists_below k.base o (fun a m => (mem a).2 fun g x => mem_sup_left (conj_mem (h.normal_up k.base _ x) m)) lt
  have sub : H ≤ B := fun a m => by simpa using (mem a).1 m 1 (one_mem _)
  refine sub (h.sharp k o (sub.trans (sup_le (eu ▸ up_le) (inf_le_right.trans le))) (le_normalizer_of_conj fun g x a m => (mem _).2 fun g' y => ?_)
    (fun a x b y => (mem _).2 fun g m => mem_sup_right ?_) lv' (by linarith [s.small]) bl (by push_cast at en; nlinarith) mt a ma)
  · simpa [mul_assoc] using (mem a).1 m _ (mul_mem y x)
  · have x := conj_mem (k.normal m) x
    have y := conj_mem (k.normal m) y
    rw [conjugate_commutatorElement]; exact ⟨ab _ (k.le x) _ (k.le y), ab' _ x _ y⟩

theorem exists_slope (c : IsClassical R q J) (o : IsOpen (K : Set D)) (nor : J ≤ normalizer (K : Set D)) (n : ¬q.ker ≤ K) (l : up R J (v + 1) ≤ K)
    (small : v + 2 ≤ J.relIndex (R 0)) : ∃ u < v, Slope R q J K u := by
  obtain ⟨b, one, n, bl⟩ := (h.up c).exists_last o fun l => n (c.ker.trans (h.zero c ▸ l))
  have : b - 1 < v := lt_of_not_ge fun k => n (((h.up c).anti (by linarith)).trans l)
  exact ⟨_, this, c, o, nor, by linarith, by simpa, by simpa, by linarith⟩

theorem ker_le_of_abelian (s : Slope R q J K u) (ab : Abelian J K) : q.ker ≤ K := by
  obtain ⟨n, rfl⟩ := h.hasseArf_slope_integer_of_abelian s ab
  induction n using Nat.strong_induction_on generalizing K with | _ n ih
  obtain ⟨A, le, c, ab', l⟩ := h.exists_leading s
  refine (le_inf (not_not.1 fun out => ?_) c.ker).trans (h.decompose s.base le l)
  have ab : Abelian J (up R J (n + 1) ⊔ K ⊓ A) := fun a x b y => mem_sup_right ⟨ab a x b y, ab' a x b y⟩
  obtain ⟨u, lt, s⟩ := h.exists_slope s.base (isOpen_mono le_sup_right (s.isOpen.inter c.isOpen)) (ab.normal (sup_le up_le (inf_le_right.trans le)))
    out le_sup_left s.small
  obtain ⟨m, rfl⟩ := h.hasseArf_slope_integer_of_abelian s ab
  exact out (ih m (mod_cast lt) ab s)

omit [T2Space D] in
theorem exists_small (c : IsClassical R q J) (t : ℝ) : ∃ A ≤ J, IsClassical R q A ∧ psi R A t + 1 ≤ A.relIndex (R 0) := by
  wlog one : 1 ≤ t generalizing t
  · obtain ⟨A, le, c, l⟩ := this 1 le_rfl
    exact ⟨A, le, c, by linarith [h.filt.psi_strictMono c.isOpen (not_le.1 one)]⟩
  obtain ⟨U, o, big⟩ := exists_relIndex_ge (ramificationGroup p t) ((isFiltration_ram p).compact t) ⌈2 * t⌉₊
  have a : IsClassical R q (J ⊓ U.comap q) := ⟨c.isOpen.inter (o.preimage h.cont), inf_le_left.trans c.le, le_inf c.ker (q.ker_le_comap _)⟩
  refine ⟨_, inf_le_left, a, ?_⟩
  rw [← h.map, ← Subgroup.relIndex_comap] at big
  have big := Nat.ceil_le.1 (big.trans (relIndex_le_of_le_left inf_le_right (h.filt.index_ne a.isOpen t)))
  have b := (h.filt.psi_bounds a.isOpen (zero_le_one.trans one)).2
  have l := h.filt.le_psi a.isOpen (zero_le_one.trans one)
  grw [← h.filt.index_mul a.le t, Nat.cast_mul, ← big]
  rw [psi_zero] at b; linarith

theorem ker_le (o : IsOpen (K : Set D)) : q.ker ≤ K := by
  wlog nor : K.Normal ∧ K ≤ R 0 generalizing K
  · have _ := h.normal
    exact (this (K := K.normalCore ⊓ R 0) ((h.balanced.isOpen_core o).inter h.filt.isOpen) ⟨inferInstance, inf_le_right⟩).trans
      (inf_le_left.trans K.normalCore_le)
  by_contra out
  obtain ⟨_, le⟩ := nor
  have c : IsClassical R q (q.ker ⊔ K) := ⟨isOpen_mono le_sup_right o, sup_le h.ker le, le_sup_left⟩
  obtain ⟨H, ⟨lk, lt, nor⟩, min⟩ := (measure fun H : Subgroup D => H.relIndex (q.ker ⊔ K)).wf.has_min
    {H | K ≤ H ∧ H < q.ker ⊔ K ∧ q.ker ⊔ K ≤ normalizer (H : Set D)} ⟨K, le_rfl, right_lt_sup.2 out, le_normalizer_of_normal⟩
  have oh := isOpen_mono lk o
  have out : ¬q.ker ≤ H := fun l => lt.not_ge (sup_le l lk)
  obtain ⟨t, triv⟩ := h.filt.exists_subset (oh.mem_nhds H.one_mem)
  obtain ⟨J, lj, c', small⟩ := h.exists_small c t
  obtain ⟨u, -, s⟩ := h.exists_slope (v := psi R J t - 1) c' oh (lj.trans nor) out
    (by rw [sub_add_cancel, h.filt.up_psi c'.isOpen]; exact inf_le_right.trans triv) (by linarith)
  refine out (h.ker_le_of_abelian s (.mono ?_ lj le_rfl))
  refine h.descend (P := fun J _ => J ≤ q.ker ⊔ K → Abelian (q.ker ⊔ K) H) (fun J n s lj => ?_) (fun _ _ _ _ _ _ k _ _ _ ih l => ih (k.le.trans l)) s lj
  have top : up R J (n + 1) ⊔ H = q.ker ⊔ K := by
    have l := sup_le ((up_le (R := R) (t := n + 1)).trans lj) lt.le
    refine l.eq_of_not_lt fun lt' => min _ ⟨lk.trans le_sup_right, lt', sup_le ?_ ((lk.trans le_sup_right).trans le_normalizer)⟩ ?_
    · exact s.base.ker.trans ((le_inf (h.normal_up s.base _) s.normal).trans (normalizer_inf_normalizer_le_normalizer_sup _ _))
    · have e := relIndex_mul_relIndex _ _ _ le_sup_right l
      have := e ▸ h.index_ne c oh
      refine lt_of_lt_of_eq (lt_mul_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul this)) ?_) e
      exact (Nat.two_le_iff _).2 ⟨left_ne_zero_of_mul this, fun e => s.last (le_sup_left.trans (relIndex_eq_one.1 e))⟩
  obtain ⟨A, -, -, ab, l⟩ := h.exists_leading s
  intro x mx y my
  obtain ⟨a, ma, a', ka, rfl⟩ := (mem_sup_iff' (up_le.trans s.normal)).1 (top.ge mx)
  obtain ⟨b, mb, b', kb, rfl⟩ := (mem_sup_iff' (up_le.trans s.normal)).1 (top.ge my)
  exact commutator_mem_left (s.normal mb.1) (nor mx) (by simpa) (commutator_mem_left (s.normal ma.1) (s.normal mb.1) (by simpa)
    (l ⟨ab a ma.1 b mb.1, cen_self (le_normalizer ma) b mb⟩))

end Over
end QuaternionForms.Weil
