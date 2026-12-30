import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.Regrading
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.Basic

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Numbers
open CategoryTheory Function NefGradedModule RegularModule
universe u
variable {M : Weights} {R : Type u} [Ring R] {P Q N : NefGradedModule M R} {δ ε : M.Vert} {a c : M.nef}

open Classical in
@[reducible] def sub (A : P.Sub) : NefGradedModule M R where
  obj a := A.obj a
  act a b s := if m : s ∈ M.sec (b - a) then (P.act a b s).restrict fun _ => A.act_mem m else 0
  act_one a x := by ext; simp [M.one_mem]
  act_add m k x := by ext; simp [m, k, add_mem m k, P.act_add m k]
  act_act {a _ c s t} m k x := by ext; simp [m, k, show s * t ∈ M.sec (c - a) by simpa using M.mul_mem m k, P.act_act m k]

theorem sub_act (A : P.Sub) {s} (m : s ∈ M.sec (c - a)) (x) : ((sub A).act a c s x).1 = P.act a c s x.1 := by simp [m]

theorem sec_of_sub (p : 0 ≤ δ) {μ s} (h : s ∈ M.sec (μ - M.wt δ)) : s ∈ M.sec μ := by simpa using M.mul_mem h (M.one_mem_wt p)

variable (P) in
def ann (δ : M.Vert) (a : M.nef) : Submodule R (P.obj a) := ⨅ (b : M.nef) (s ∈ M.sec (b - a - M.wt δ)), LinearMap.ker (P.act a b s)

theorem mem_ann {x} : x ∈ ann P δ a ↔ ∀ b : M.nef, ∀ s ∈ M.sec (b - a - M.wt δ), P.act a b s x = 0 := by
  simp only [ann, Submodule.mem_iInf, LinearMap.mem_ker]

variable (P) in
abbrev annSub (p : 0 ≤ δ) : P.Sub := ⟨ann P δ, fun k m => mem_ann.2 fun c t h => by
  rw [P.act_act (sec_of_sub p h) k]; exact mem_ann.1 m _ _ (by convert M.mul_mem h k using 2; abel)⟩

theorem map_ann (p : 0 ≤ δ) (u : P ⟶ Q) {x} (m : x ∈ ann P δ a) : u.app a x ∈ ann Q δ a :=
  mem_ann.2 fun b s h => by rw [← u.comm (sec_of_sub p h), mem_ann.1 m b s h, map_zero]

theorem ann_shift {x} (m : x ∈ ann P δ (c + a)) : x ∈ ann (P.shift c) δ a := mem_ann.2 fun b s h => mem_ann.1 m (c + b) s (by simpa using h)

variable (P) in
def Exact : Prop := ∀ {n w} {s : Fin n → M.S}, IsTower w s → LinearMap.ker (kos P w s) ≤ LinearMap.range (kos P w s)

theorem Exact.shift (h : Exact P) (c) : Exact (P.shift c) := fun {_ w _} ⟨a, μ, n, e⟩ => h (w := (c + w ·)) ⟨c + a, μ, n, by simp [e, add_assoc]⟩

theorem exists_tower (d : δ ⊓ ε = 0) (a) : ∃ (n : ℕ) (w : _) (s t : Fin n → M.S), w ∅ = a ∧ IsTower w (s + t) ∧
    ∀ {I i}, i ∈ I → s i ∈ M.sec (w I - w (I.erase i) - M.wt δ) ∧ t i ∈ M.sec (w I - w (I.erase i) - M.wt ε) := by
  obtain ⟨μ, n, r, k, m⟩ := M.coprime d
  choose s u t v e using fun i => Submodule.mem_sup.1 (m i)
  refine ⟨n, _, s, t, ?_, ⟨a, ⟨μ, M.net_nef k⟩, (funext e : s + t = r) ▸ k, rfl⟩, fun m => ?_⟩
  · simp
  · simp only [← Finset.card_erase_add_one m, succ_nsmul, ← add_assoc, AddSubmonoid.coe_add, add_sub_cancel_left, u, v, and_self]

theorem Exact.injective (h : Exact P) {n} {s : Fin n → M.S} {μ : M.nef} (k : M.IsNet μ s) {x} (z : ∀ i, P.act a (a + μ) (s i) x = 0) : x = 0 := by
  obtain ⟨w, k, e, rfl⟩ : ∃ w, IsTower w s ∧ (∀ i, w {i} = a + μ) ∧ w ∅ = a := ⟨_, ⟨a, μ, k, rfl⟩, by simp⟩
  obtain ⟨y, r⟩ := h k (x := Pi.single ∅ x) <| funext fun I => (kos_apply ..).trans <| Finset.sum_eq_zero fun i o => by
    obtain rfl | n := eq_or_ne I {i}
    · rw [Finset.erase_singleton, Pi.single_eq_same, e, z, smul_zero]
    · rw [Pi.single_eq_of_ne (by simp [Finset.erase_eq_empty_iff, n, Finset.ne_empty_of_mem o]), map_zero, smul_zero]
  simpa [kos_apply] using (congrFun r ∅).symm

variable (h : Exact P) (d : δ ⊓ ε = 0)
include h d

theorem Exact.eq_zero {x} (m : x ∈ ann P δ a) (m' : x ∈ ann P ε a) : x = 0 := by
  obtain ⟨μ, n, r, k, l⟩ := M.coprime d
  lift μ to M.nef using M.net_nef k
  have p := le_inf_iff.1 d.ge
  refine h.injective k fun i => ?_
  rw [show μ.1 = ↑(a + μ) - a by simp] at l
  obtain ⟨s, u, t, v, e⟩ := Submodule.mem_sup.1 (l i)
  rw [← e, P.act_add (sec_of_sub p.1 u) (sec_of_sub p.2 v), mem_ann.1 m _ _ u, mem_ann.1 m' _ _ v, add_zero]

variable (z : ∀ a x, x ∈ ann P (δ + ε) a)
include z

theorem Exact.exists_add (x) : ∃ y ∈ ann P δ a, ∃ z ∈ ann P ε a, y + z = x := by
  obtain ⟨n, w, s, t, rfl, k, e⟩ := exists_tower d a
  obtain ⟨p, q⟩ := le_inf_iff.1 d.ge
  have u : Fits w s := fun o => sec_of_sub p (e o).1
  have v : Fits w t := fun o => sec_of_sub q (e o).2
  have kill {δ' ε'} (r : δ' + ε' = δ + ε) (p : 0 ≤ δ') (q : 0 ≤ ε') {a b : M.nef} {s} (m : s ∈ M.sec (b - a - M.wt δ')) (x) :
      P.act a b s x ∈ ann P ε' b := mem_ann.2 fun c t k => by
    rw [P.act_act (sec_of_sub q k) (sec_of_sub p m)]
    exact mem_ann.1 (z a x) _ _ (by convert M.mul_mem k m using 2; rw [← r, map_add]; abel)
  obtain ⟨y, r⟩ := h k (x := kos P w s (Pi.single ∅ x)) <| Eq.trans (funext fun I => by
    rw [kos_apply, kos_apply]
    exact Finset.sum_congr rfl fun i o => by
      rw [Pi.add_apply, P.act_add (u o) (v o), mem_ann.1 _ _ _ (e o).2, add_zero]
      rw [kos_apply]; exact sum_mem fun j o => zsmul_mem (kill rfl p q (e o).1 _) _) (u.kos_kos (Pi.single ∅ x))
  replace e (i) := e (Finset.mem_singleton_self i)
  replace r (i) : P.act _ (w {i}) (s i + t i) (y ∅) = P.act _ _ (s i) x := by
    have := congrFun r {i}
    simp only [kos_apply, Finset.sum_singleton] at this
    rw [Finset.erase_singleton] at this
    simpa [RegularModule.sign, Finset.filter_singleton] using this
  simp only [Finset.erase_singleton] at e
  have sat {γ} (o : 0 ≤ γ) {y} (m : ∀ i, P.act (w ∅) (w {i}) (s i + t i) y ∈ ann P γ _) : y ∈ ann P γ _ := mem_ann.2 fun b f l => by
    obtain ⟨a, μ, k, rfl⟩ := k
    refine h.injective k fun i => ?_
    rw [P.act_comm (b := a + ({i} : Finset _).card • μ) (by simpa using M.net_mem k i) (sec_of_sub o l) (by simp; abel)]
    exact mem_ann.1 (m i) _ _ (by simpa using l)
  refine ⟨x - y ∅, sat p fun i => ?_, y ∅, sat q fun i => r i ▸ kill rfl p q (e i).1 x, sub_add_cancel ..⟩
  rw [map_sub, r, P.act_add (sec_of_sub p (e i).1) (sec_of_sub q (e i).2), add_sub_cancel_left]
  exact kill (add_comm ..) q p (e i).2 x

theorem Exact.split (p : 0 ≤ δ) (q : 0 ≤ ε) : Nonempty ((sub (annSub P p)).prod (sub (annSub P q)) ≅ P) :=
  ⟨isoOf ⟨fun _ => (Submodule.subtype _).coprod (Submodule.subtype _), fun m x => by simp [m]⟩ fun a =>
    (Submodule.prodEquivOfIsCompl (ann P δ a) (ann P ε a)
      ⟨Submodule.disjoint_def.2 fun _ => h.eq_zero d, codisjoint_iff_le_sup.2 fun x _ => Submodule.mem_sup.2 (h.exists_add d z x)⟩).bijective⟩

theorem Exact.good [Length R] (g : P.Good) (p : 0 ≤ δ) : (sub (annSub P p)).Good :=
  let ⟨i⟩ := h.split d z p (le_inf_iff.1 d.ge).2
  g.of_retract (inl _ _ ≫ i.hom) (i.inv ≫ fst _ _) (by rw [Category.assoc, i.hom_inv_id_assoc]; rfl)

theorem Exact.iso (p : 0 ≤ δ) (n : Exact N) (zq : ∀ a x, x ∈ ann Q δ a) (zn : ∀ a x, x ∈ ann N ε a) (u : Q ⟶ P.shift c) (v : P.shift c ⟶ N)
    (i : ∀ a, Injective (u.app a)) (e : ∀ a x, v.app a x = 0 → ∃ y, u.app a y = x) : Nonempty (Q ≅ (sub (annSub P p)).shift c) := by
  have m (a x) : u.app a x ∈ ann P δ (c + a) := by
    obtain ⟨y, k, w, l, e⟩ := h.exists_add d z (a := c + a) (u.app a x)
    rwa [← e, Exact.eq_zero (h.shift c) d ((add_mem_cancel_left (ann_shift k)).1 (e ▸ map_ann p u (zq a x))) (ann_shift l), add_zero]
  refine ⟨isoOf ⟨fun a => (u.app a).codRestrict _ (m a), fun k x => Subtype.ext (by simp [k, u.comm k])⟩ fun a =>
    ⟨fun _ _ e => i a congr($(e).1), fun x => ?_⟩⟩
  exact (e a x.1 (n.eq_zero d (map_ann p v (ann_shift x.2)) (zn _ _))).imp fun _ => Subtype.ext

end SteinbergRankThree.Bundles.Curves.Numbers
