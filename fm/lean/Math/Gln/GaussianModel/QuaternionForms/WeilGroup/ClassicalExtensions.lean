import Gln.GaussianModel.QuaternionForms.WeilGroup.StepanovFiniteQuotients
import Gln.GaussianModel.QuaternionForms.Ramification.ClassicalTheorems

namespace QuaternionForms.Weil
open Subgroup Local Filter Topology WeilGroup
open scoped commutatorElement
variable {D : Type} [Group D] [TopologicalSpace D] {R : ℝ → Subgroup D} {p : ℕ} [prime : Fact p.Prime] {q : D →* WeilGroup p}
  {A H J K : Subgroup D} {θ : D} {e f n : ℕ} {b : ℝ}

variable (R q) in
structure IsClassical (J : Subgroup D) : Prop where
  isOpen : IsOpen (J : Set D)
  le : J ≤ R 0
  ker : q.ker ≤ J

theorem IsClassical.inf (a : IsClassical R q J) (b : IsClassical R q K) : IsClassical R q (J ⊓ K) :=
  ⟨a.isOpen.inter b.isOpen, inf_le_left.trans a.le, le_inf a.ker b.ker⟩

theorem deg_pow (w : WeilGroup p) (n : ℕ) : deg (w ^ n) = n * deg w := by simp [deg]

variable (R q) in
structure Step (J K : Subgroup D) (e : ℕ) (b : ℝ) : Prop where
  base : IsClassical R q J
  top : IsClassical R q K
  le : K ≤ J
  one : OneBreak (up R J) K (b + 1)
  index : K.relIndex J = e
  normal : J ≤ normalizer (K : Set D)

variable [IsTopologicalGroup D]

theorem Balanced.isOpen_core (h : Balanced D) (o : IsOpen (K : Set D)) : IsOpen (K.normalCore : Set D) :=
  K.normalCore.isOpen_of_mem_nhds (h _ (o.mem_nhds K.one_mem))

namespace Over
variable (h : Over R q)
include h

theorem zero (c : IsClassical R q J) : up R J 0 = J := h.filt.up_zero c.isOpen c.le
protected theorem up (c : IsClassical R q J) : IsFiltration (up R J) := h.filt.up c.isOpen c.le

theorem index_ne (c : IsClassical R q J) (o : IsOpen (K : Set D)) : K.relIndex J ≠ 0 := h.zero c ▸ (h.up c).index_ne o 0

theorem normal_up (c : IsClassical R q J) (s) : J ≤ normalizer (up R J s : Set D) := (h.zero c).ge.trans ((h.up c).normal s)

theorem low (k : Step R q J K e b) {u} (l : u ≤ b) : up R K (u + 1) = K ⊓ up R J (u + 1) := by
  rw [← h.filt.up_up k.base.isOpen k.base.le k.top.isOpen k.le, k.one.up_low (h.up k.base) (by simpa)]

theorem high (k : Step R q J K e b) {u} (l : b < u) : up R K (b + e * (u - b) + 1) = up R J (u + 1) := by
  rw [← h.filt.up_up k.base.isOpen k.base.le k.top.isOpen k.le, ← k.one.up_high (h.up k.base) (s := u + 1) (by simpa), h.zero k.base, k.index]
  ring_nf

omit [IsTopologicalGroup D] in
theorem comap_zero : (ramificationGroup p 0).comap q = R 0 := by rw [← h.map, comap_map_eq_self h.ker]

omit [IsTopologicalGroup D] in
theorem normal : (R 0).Normal := h.comap_zero ▸ inferInstance

omit [IsTopologicalGroup D] in
theorem classical {J : Subgroup (WeilGroup p)} (o : IsOpen (J : Set (WeilGroup p))) (le : J ≤ ramificationGroup p 0) : IsClassical R q (J.comap q) :=
  ⟨o.preimage h.cont, h.comap_zero ▸ comap_mono le, q.ker_le_comap _⟩

omit [IsTopologicalGroup D] in
theorem exists_comap (c : IsClassical R q J) : ∃ J₀ ≤ ramificationGroup p 0, IsOpen (J₀ : Set (WeilGroup p)) ∧ J₀.comap q = J := by
  refine ⟨J.map q, h.map 0 ▸ map_mono c.le, (J.map q).isOpen_of_mem_nhds (g := 1) (mem_nhds_iff.2 ⟨_, ?_,
    (isFiltration_ram p).isOpen.sdiff (((h.filt.compact 0).diff c.isOpen).image h.cont).isClosed, one_mem _, ?_⟩), comap_map_eq_self c.ker⟩
  · rw [← h.map]; rintro _ ⟨⟨g, m, rfl⟩, n⟩; exact ⟨g, not_not.1 fun k => n ⟨g, ⟨m, k⟩, rfl⟩, rfl⟩
  · exact fun ⟨g, m, e⟩ => m.2 (c.ker e)

omit [IsTopologicalGroup D] in
theorem relIndex_comap (K J : Subgroup (WeilGroup p)) : (K.comap q).relIndex (J.comap q) = K.relIndex J := by
  rw [Subgroup.relIndex_comap, map_comap_eq_self_of_surjective h.onto]

omit [IsTopologicalGroup D] in
theorem normalizer_comap (J : Subgroup (WeilGroup p)) : normalizer (J.comap q : Set D) = (normalizer (J : Set (WeilGroup p))).comap q :=
  (comap_normalizer_eq_of_surjective J h.onto).symm

section
variable {J K : Subgroup (WeilGroup p)} (o : IsOpen (J : Set (WeilGroup p))) (le : J ≤ ramificationGroup p 0)
include o le

theorem map_up (s) : (up R (J.comap q) s).map q = up (ramificationGroup p) J s := h.filt.map_up h.map (o.preimage h.cont) le s

theorem below_comap : Below (up R (J.comap q)) (K.comap q) b ↔ Below (up (ramificationGroup p) J) K b := by
  simp only [Below, ← Subgroup.map_le_iff_le_comap, h.map_up o le]

theorem oneBreak_comap (o' : IsOpen (K : Set (WeilGroup p))) (l : K ≤ J) :
    OneBreak (up R (J.comap q)) (K.comap q) b ↔ OneBreak (up (ramificationGroup p) J) K b := by
  have z := (isFiltration_ram p).up_zero o le
  have : up R (J.comap q) b ⊔ K.comap q = up R (J.comap q) 0 ↔ up (ramificationGroup p) J b ⊔ K = up (ramificationGroup p) J 0 := by
    rw [sup_comap (h.map_up o le) (l.trans z.ge), h.zero (h.classical o le), z, (Subgroup.comap_injective h.onto).eq_iff]
  exact ⟨fun k => ⟨o', this.1 k.sup, (h.below_comap o le).1 k.below⟩, fun k => ⟨o'.preimage h.cont, this.2 k.sup, (h.below_comap o le).2 k.below⟩⟩

theorem step (k : OneBreak (up (ramificationGroup p) J) K (b + 1)) (n : K ≤ J → J ≤ normalizer (K : Set (WeilGroup p))) :
    Step R q (J.comap q) (K.comap q) (K.relIndex J) b :=
  have l : K ≤ J := k.le.trans up_le
  ⟨h.classical o le, h.classical k.isOpen (l.trans le), comap_mono l, (h.oneBreak_comap o le k.isOpen l).2 k, h.relIndex_comap _ _,
    h.normalizer_comap K ▸ comap_mono (n l)⟩

end

theorem exists_frobenius (o : IsOpen (K : Set D)) (M : ℕ) : ∃ θ, ∃ f > 0, deg (q θ) = (f : ℕ) ∧ M ≤ p ^ f ∧ Centralises θ (R 0) K := by
  obtain ⟨θ, d⟩ := (deg_surjective.comp h.onto) 1
  let π := QuotientGroup.mk' K.normalCore
  have := h.normal.map π (QuotientGroup.mk'_surjective _)
  have : Finite ((R 0).map π) := Nat.finite_of_card_ne_zero <| by
    rw [← relIndex_ker, QuotientGroup.ker_mk']; exact h.filt.index_ne (h.balanced.isOpen_core o) 0
  obtain ⟨k, pos, e⟩ := (isOfFinOrder_of_finite (MulAut.conjNormal (H := (R 0).map π) (π θ))).exists_pow_eq_one
  refine ⟨θ ^ (k * (M + 1)), k * (M + 1), by positivity, by rw [map_pow, deg_pow, show deg (q θ) = 1 from d, mul_one],
    le_trans (by nlinarith) (Nat.lt_pow_self prime.1.one_lt).le, fun a m => K.normalCore_le ((QuotientGroup.eq_one_iff _).1 ?_)⟩
  have : MulAut.conjNormal (H := (R 0).map π) (π (θ ^ (k * (M + 1)))) = 1 := by rw [map_pow, map_pow, pow_mul, e, one_pow]
  exact mul_inv_eq_one.2 congr(($this ⟨π a, a, m, rfl⟩).1)

omit [IsTopologicalGroup D] in
theorem normalises (c : IsClassical R q J) (t : Centralises θ (R 0) J) : θ ∈ normalizer (J : Set D) :=
  have := h.normal
  cen_between t (by simp [normalizer_eq_top]) inf_le_left c.le

variable (c : IsClassical R q J)
include c

theorem tame (cop : ¬p ∣ e) : ∃ K, Step R q J K e 0 ∧ normalizer (J : Set D) ≤ normalizer (K : Set D) := by
  obtain ⟨J, le, o, rfl⟩ := h.exists_comap c
  obtain ⟨K, k, rfl, n⟩ := exists_tame o le cop
  exact ⟨_, h.step o le (by simpa using k) fun _ => le_normalizer.trans n, by simpa only [h.normalizer_comap] using Subgroup.comap_mono (f := q) n⟩

theorem wild (t : θ ∈ normalizer (J : Set D)) (d : deg (q θ) = f) (pos : 0 < f) (cop : ¬p ∣ n) (small : n ≤ J.relIndex (R 0)) :
    ∃ K, Step R q J K (p ^ f) n ∧ Centralises θ J K ∧ Abelian J K := by
  obtain ⟨J, le, o, rfl⟩ := h.exists_comap c
  rw [h.normalizer_comap] at t
  rw [← h.comap_zero, h.relIndex_comap] at small
  obtain ⟨K, k, i, a, b⟩ := exists_wild o le t d pos cop small
  exact ⟨_, i ▸ h.step o le k (Abelian.normal b), fun _ m => by simpa using a _ m, fun _ x _ y => by simpa using b _ x _ y⟩

theorem big (cop : ¬p ∣ n) (small : n ≤ J.relIndex (R 0)) (M : ℕ) : ∃ K, ∃ e ≥ M, Step R q J K e n :=
  have ⟨_, _, pos, d, l, t⟩ := h.exists_frobenius c.isOpen M
  have ⟨K, k, _⟩ := h.wild c (h.normalises c t) d pos cop small
  ⟨K, _, l, k⟩

theorem cyclic {l : ℕ} (hl : l.Prime) : ∃ K, Step R q J K l (if l = p then 1 else 0 : ℕ) := by
  split_ifs with e; swap
  · exact (h.tame c (e := l) (by rwa [Nat.prime_dvd_prime_iff_eq prime.1 hl, eq_comm])).imp fun _ k => by simpa using k.1
  obtain ⟨θ, f, pos, d, -, t⟩ := h.exists_frobenius c.isOpen 0
  obtain ⟨K, k, -, ab⟩ := h.wild c (h.normalises c t) d pos prime.1.not_dvd_one (Nat.pos_of_ne_zero (h.filt.index_ne c.isOpen 0))
  have : (K.subgroupOf J).Normal := normal_subgroupOf_of_le_normalizer k.normal
  have : Finite (J ⧸ K.subgroupOf J) := Nat.finite_of_card_ne_zero (h.index_ne c k.top.isOpen)
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have card : Nat.card (J ⧸ K.subgroupOf J) = p ^ f * p := k.index
  obtain ⟨S, s⟩ := Sylow.exists_subgroup_card_pow_prime p ⟨_, card⟩
  let A := (S.comap (QuotientGroup.mk' _)).map J.subtype
  have a : K ≤ A := fun g m => ⟨⟨g, k.le m⟩, QuotientGroup.le_comap_mk' _ _ m, rfl⟩
  have b : A ≤ J := map_subtype_le _
  have o := isOpen_mono a k.top.isOpen
  refine ⟨A, c, ⟨o, b.trans c.le, k.top.ker.trans a⟩, b, ⟨o, ((sup_le up_le b).trans (h.zero c).ge).antisymm (k.one.sup ▸ sup_le_sup_left a _),
    fun s l => (k.one.below s l).trans a⟩, ?_, (ab.mono le_rfl a).normal b⟩
  rw [relIndex, subgroupOf, comap_map_eq_self_of_injective J.subtype_injective, index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), e]
  exact mul_left_cancel₀ (pow_ne_zero f prime.1.ne_zero) (by rw [← card, ← s, card_mul_index])

theorem abelian (t : θ ∈ normalizer (J : Set D)) (d : deg (q θ) = f) (pos : 0 < f) (n : ℕ) : ∃ A ≤ J, IsClassical R q A ∧ Centralises θ J A ∧
    Abelian J A ∧ Below (up R J) A (n + 1) ∧ p ^ f - 1 ≤ A.relIndex (up R J (n + 1)) ∧ ∀ (J₀) (l b j : ℕ), Step R q J₀ J l b → l.Prime →
      Centralises θ J₀ J → b = (if l = p then 1 else 0) → ¬l ∣ j → n = j + b →
        ∀ τ ∈ J₀, τ ∉ J → ∀ g ∈ up R J (n + 1), ∃ a ∈ up R J (j + 1), g⁻¹ * ⁅τ, a⁆ ∈ A := by
  obtain ⟨J, le, o, rfl⟩ := h.exists_comap c
  rw [h.normalizer_comap] at t
  obtain ⟨A, la, oa, a, ab, bl, i, H⟩ := exists_abelian o le t d pos n
  refine ⟨A.comap q, comap_mono la, h.classical oa (la.trans le), fun _ m => by simpa using a _ m, fun _ x _ y => by simpa using ab _ x _ y,
    (h.below_comap o le).2 bl, by rwa [Subgroup.relIndex_comap, h.map_up o le], fun J₀ l b j k hl cen eb cop en τ m out g mg => ?_⟩
  obtain ⟨J₀, le₀, o₀, rfl⟩ := h.exists_comap k.base
  obtain rfl : J.relIndex J₀ = l := h.relIndex_comap _ _ ▸ k.index
  have l := (comap_le_comap_of_surjective h.onto).1 k.le
  have := H J₀ le₀ b j l ((comap_le_comap_of_surjective h.onto).1 (h.normalizer_comap J ▸ k.normal)) hl
    (h.onto.forall.2 fun a m => by simpa using cen a m) ((h.oneBreak_comap o₀ le₀ o l).1 k.one) eb cop en _ m out (q g)
    (h.map_up o le _ ▸ mem_map_of_mem q mg)
  rw [← h.map_up o le] at this
  obtain ⟨_, ⟨a, m, rfl⟩, k⟩ := this
  exact ⟨a, m, by simpa using k⟩

end Over
end QuaternionForms.Weil
