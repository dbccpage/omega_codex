import Mathlib

namespace SteinbergForms.Abelian.Formal
open Ideal

variable {S : Type} [CommRing S] {I J K : Ideal S} {x y z : S} {n : ℕ}

def Reg (x : S) (J : Ideal S) : Prop := ∀ a, x * a ∈ J → a ∈ J

def Faithful (I J : Ideal S) : Prop := ∀ a, (∀ x ∈ I, x * a ∈ J) → a ∈ J

def Depth (I : Ideal S) : ℕ → Ideal S → Prop
  | 0, _ => True
  | n + 1, J => ∃ x ∈ I, Reg x J ∧ Depth I n (span {x} ⊔ J)

theorem mem_adjoin {a : S} : a ∈ span {x} ⊔ J ↔ ∃ b, a - b * x ∈ J :=
  mem_span_singleton_sup.trans (exists_congr fun b => ⟨by rintro ⟨c, h, rfl⟩; simpa, fun h => ⟨_, h, by ring⟩⟩)

theorem Depth.faithful (h : Depth I (n + 1) J) : Faithful I J := let ⟨x, m, r, _⟩ := h; fun a k => r a (k x m)

theorem Reg.swap (h : Reg x J) (k : Reg z (span {x} ⊔ J)) : Reg x (span {z} ⊔ J) := fun a m => by
  obtain ⟨b, m⟩ := mem_adjoin.1 m
  obtain ⟨c, l⟩ := mem_adjoin.1 (k b (mem_adjoin.2 ⟨a, by convert neg_mem m using 1; ring⟩))
  exact mem_adjoin.2 ⟨c, h _ (by convert add_mem m (J.mul_mem_left z l) using 1; ring)⟩

theorem Faithful.exchange (h : Faithful I (span {x} ⊔ J)) (mx : x ∈ I) (rx : Reg x J) (ry : Reg y J) : Faithful I (span {y} ⊔ J) := fun a k => by
  obtain ⟨b, m⟩ := mem_adjoin.1 (k x mx)
  obtain ⟨c, l⟩ := mem_adjoin.1 <| h b fun w mw =>
    let ⟨d, l⟩ := mem_adjoin.1 (k w mw)
    mem_adjoin.2 ⟨d, ry _ (by convert sub_mem (J.mul_mem_left x l) (J.mul_mem_left w m) using 1; ring)⟩
  exact mem_adjoin.2 ⟨c, rx _ (by convert add_mem m (J.mul_mem_left y l) using 1; ring)⟩

variable [IsNoetherianRing S]

theorem Faithful.exists_reg (h : Faithful I J) (k : Faithful I K) : ∃ x ∈ I, Reg x J ∧ Reg x K := by
  have a {J} (h : Faithful I J) (f : (S ⧸ I) →ₗ[S] S ⧸ J) : f = 0 := by
    ext
    obtain ⟨b, e⟩ := Submodule.Quotient.mk_surjective _ (f (Submodule.Quotient.mk 1))
    refine e.symm.trans ((Submodule.Quotient.mk_eq_zero _).2 (h b fun x m => (Submodule.Quotient.mk_eq_zero _).1 ?_))
    rw [← smul_eq_mul, Submodule.Quotient.mk_smul, e, ← map_smul, ← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).2 (by simpa), map_zero]
  have s : Subsingleton ((S ⧸ I) →ₗ[S] (S ⧸ J) × S ⧸ K) := subsingleton_of_forall_eq 0 fun f =>
    LinearMap.ext fun v => Prod.ext congr($(a h (.fst .. ∘ₗ f)) v) congr($(a k (.snd .. ∘ₗ f)) v)
  obtain ⟨x, m, r⟩ := IsSMulRegular.subsingleton_linearMap_iff.1 s
  exact ⟨x, by rwa [annihilator_quotient] at m,
    (isSMulRegular_quotient_iff_mem_of_smul_mem ..).1 (r.of_injective (LinearMap.inl S ..) LinearMap.inl_injective),
    (isSMulRegular_quotient_iff_mem_of_smul_mem ..).1 (r.of_injective (LinearMap.inr S ..) LinearMap.inr_injective)⟩

theorem Depth.quotient (h : Depth I (n + 1) J) (my : y ∈ I) (ry : Reg y J) : Depth I n (span {y} ⊔ J) := by
  induction n generalizing J y with
  | zero => trivial
  | succ n ih =>
    obtain ⟨x, mx, rx, d⟩ := h
    obtain ⟨z, mz, a, b⟩ := d.faithful.exists_reg (d.faithful.exchange mx rx ry)
    exact ⟨z, mz, b, sup_left_comm _ _ J ▸ ih ⟨x, mx, rx.swap a, sup_left_comm _ _ J ▸ ih d mz a⟩ my (ry.swap b)⟩

theorem Depth.drop (h : Depth (span {y} ⊔ I) (n + 1) J) (j : y ∈ jacobson ⊥) : Depth I n J := by
  induction n generalizing J with
  | zero => trivial
  | succ n ih =>
    suffices f : Faithful I J from let ⟨x, m, r, _⟩ := f.exists_reg f; ⟨x, m, r, ih (h.quotient (mem_sup_right m) r)⟩
    obtain ⟨x, mx, rx, d⟩ := h
    obtain ⟨r, mx⟩ := mem_adjoin.1 mx
    have c {a} : a ∈ J.colon I ↔ ∀ x ∈ I, x * a ∈ J := by simp [Submodule.mem_colon, mul_comm]
    refine fun a k => Submodule.le_of_le_smul_of_le_jacobson_bot (I := span {y}) (IsNoetherian.noetherian _) (by simpa) (fun a k => ?_) (c.2 k)
    replace k := c.1 k
    obtain ⟨b, m⟩ := mem_adjoin.1 <| d.faithful (r * a) fun w l =>
      let ⟨s, l⟩ := mem_adjoin.1 l
      mem_adjoin.2 ⟨s * a, by convert sub_mem (J.mul_mem_left r (k _ l)) (J.mul_mem_left s (k _ mx)) using 1; ring⟩
    exact Submodule.mem_sup.2 ⟨a - y * b, rx _ (by convert add_mem (k _ mx) (J.mul_mem_left y m) using 1; ring), _,
      Submodule.smul_mem_smul (mem_span_singleton_self y) (c (a := b).2 fun w l => rx _ (by
        convert sub_mem (J.mul_mem_left r (k w l)) (J.mul_mem_left w m) using 1; ring)), by simp⟩

theorem Depth.reg {κ : Type} [Fintype κ] {f : κ → S} (h : Depth (span (Set.range f)) (Fintype.card κ) ⊥) (j : ∀ i, f i ∈ jacobson ⊥)
    {s : Finset κ} {i} (m : i ∉ s) : Reg (f i) (span (f '' s)) := by
  classical
  have a {s : Finset κ} {i} (m : i ∉ s) (d : Depth (span (Set.range f)) sᶜ.card (span (f '' s))) : Reg (f i) (span (f '' s)) := by
    have b (t : Finset κ) {I J} (d : Depth (span (f '' t) ⊔ I) (t.card + 1) J) : Faithful I J := by
      induction t using Finset.induction with
      | empty => simpa using d.faithful
      | insert k t n ih => exact ih (.drop (by simpa [Set.image_insert_eq, span_insert, n, sup_assoc] using d) (j k))
    refine fun a l => b (insert i s)ᶜ (I := span (f '' ↑(insert i s))) ?_ a fun w k => ?_
    · rwa [← span_union, ← Set.image_union, Finset.coe_compl, Set.compl_union_self, Set.image_univ, Finset.compl_insert,
        Finset.card_erase_add_one (by simpa)]
    · rw [Finset.coe_insert, Set.image_insert_eq, span_insert] at k
      obtain ⟨c, k⟩ := mem_adjoin.1 k
      convert add_mem (mul_mem_left _ a k) (mul_mem_left _ c l) using 1; ring
  refine a m ?_
  clear m
  induction s using Finset.induction with
  | empty => simpa using h
  | insert k s n d =>
    rw [Finset.coe_insert, Set.image_insert_eq, span_insert]
    exact .quotient (by rwa [Finset.compl_insert, Finset.card_erase_add_one (by simpa)]) (subset_span ⟨k, rfl⟩) (a n d)

end SteinbergForms.Abelian.Formal
