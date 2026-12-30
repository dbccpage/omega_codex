import Gln.Results.Clauses.IntegralRepresentations.PrimeSumLemmas

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open Matrix
open scoped Classical

namespace Reciprocity
variable {G : Type} [Group G] {H N : Subgroup G} {d : ℕ}

def Annihilates (N : Subgroup G) (S : Set (G → ℂ)) : Prop := ∃ (I : Type) (s : Finset I) (w : I → ℂ) (x : I → G), (∀ i, x i ∈ N) ∧
  ∑ i ∈ s, w i = 1 ∧ ∀ f ∈ S, ∀ a, ∀ b ∈ N, ∑ i ∈ s, w i * f (a * x i * b) = 0

theorem annihilates_of_zero {S : Set (G → ℂ)} (h : ∀ f ∈ S, f = 0) : Annihilates N S :=
  ⟨Unit, {()}, 1, 1, fun _ => N.one_mem, by simp, fun f m => by simp [h f m]⟩

theorem Annihilates.union {S S' : Set (G → ℂ)} (h : Annihilates N S) (h' : Annihilates N S') : Annihilates N (S ∪ S') := by
  obtain ⟨I, s, w, x, hx, hw, h⟩ := h
  obtain ⟨J, t, v, y, hy, hv, h'⟩ := h'
  refine ⟨I × J, s ×ˢ t, fun i => w i.1 * v i.2, fun i => x i.1 * y i.2, fun i => mul_mem (hx _) (hy _), ?_, ?_⟩
  · simp [Finset.sum_product, ← Finset.mul_sum, hw, hv]
  rintro f (m | m) a b hb
  · rw [Finset.sum_product_right]
    refine Finset.sum_eq_zero fun j _ => ?_
    simpa only [Finset.mul_sum, mul_zero, mul_assoc, mul_left_comm (v j)] using congr(v j * $(h f m a _ (mul_mem (hy j) hb)))
  · rw [Finset.sum_product]
    refine Finset.sum_eq_zero fun i _ => ?_
    simpa only [Finset.mul_sum, mul_zero, mul_assoc] using congr(w i * $(h' f m (a * x i) b hb))

variable (G) in
def meanZero : Submodule ℂ (G → ℂ) where
  carrier := {f | Annihilates ⊤ {f}}
  zero_mem' := annihilates_of_zero fun _ m => m
  add_mem' {f f'} h h' := by
    obtain ⟨I, s, w, x, hx, hw, h⟩ := Annihilates.union h h'
    refine ⟨I, s, w, x, hx, hw, ?_⟩
    rintro _ rfl a b hb
    simp [mul_add, Finset.sum_add_distrib, h f (.inl rfl) a b hb, h f' (.inr rfl) a b hb]
  smul_mem' c f := by
    rintro ⟨I, s, w, x, hx, hw, h⟩
    refine ⟨I, s, w, x, hx, hw, ?_⟩
    rintro _ rfl a b hb
    simp [mul_left_comm _ c, ← Finset.mul_sum, h f rfl a b hb]

theorem mem_meanZero {f : G → ℂ} : f ∈ meanZero G ↔ ∃ (I : Type) (s : Finset I) (w : I → ℂ) (x : I → G),
    ∑ i ∈ s, w i = 1 ∧ ∀ a b, ∑ i ∈ s, w i * f (a * x i * b) = 0 := by
  change Annihilates ⊤ {f} ↔ _
  simp [Annihilates]

theorem mem_congr {f f' : G → ℂ} (h : f ∈ meanZero G) (e : ∀ g, f g = f' g) : f' ∈ meanZero G := funext e ▸ h

theorem translate_mem {f : G → ℂ} (h : f ∈ meanZero G) (p q : G) : (fun g => f (p * g * q)) ∈ meanZero G := by
  obtain ⟨I, s, w, x, hw, h⟩ := mem_meanZero.1 h
  exact mem_meanZero.2 ⟨I, s, w, x, hw, fun a b => by simpa only [mul_assoc] using h (p * a) (b * q)⟩

theorem eq_zero_of_const {c : ℂ} (h : (fun _ => c) ∈ meanZero G) : c = 0 := by
  obtain ⟨I, s, w, x, hw, h⟩ := mem_meanZero.1 h
  simpa [← Finset.sum_mul, hw] using h 1 1

theorem sub_mem_of_periodic [N.Normal] [N.FiniteIndex] {f : G → ℂ} (h : ∀ g (n : N), f (g * n) = f g) (p q : G) :
    (fun g => f (p * g * q) - f g) ∈ meanZero G := by
  let _ := Fintype.ofFinite (G ⧸ N)
  have e (g : G) : f g = f (g : G ⧸ N).out := by
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
    rw [hn, h]
  have k (a b : G) : ∑ x : G ⧸ N, f (a * x.out * b) = ∑ x : G ⧸ N, f x.out :=
    Fintype.sum_equiv ((Equiv.mulLeft (a : G ⧸ N)).trans (Equiv.mulRight (b : G ⧸ N))) _ _ fun x => by rw [e]; simp
  refine mem_meanZero.2 ⟨G ⧸ N, .univ, fun _ => (Fintype.card (G ⧸ N))⁻¹, fun x => x.out, by simp, fun a b => ?_⟩
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, k, ← k (p * a) (b * q)]
  simp [mul_assoc]

theorem Annihilates.mem [hN : N.Normal] [N.FiniteIndex] {f : G → ℂ} (h : Annihilates N {f}) : f ∈ meanZero G := by
  have k (t : Set G) (ht : t.Finite) : Annihilates N ((fun y g => f (g * y⁻¹)) '' t) := by
    induction t, ht using Set.Finite.induction_on with
    | empty => exact annihilates_of_zero (by simp)
    | @insert y t _ _ ih =>
      rw [Set.image_insert_eq, Set.insert_eq]
      obtain ⟨I, s, w, x, hx, hw, h⟩ := h
      refine .union ⟨I, s, w, fun i => y⁻¹ * x i * y, fun i => hN.conj_mem' _ (hx i) y, hw, ?_⟩ ih
      rintro _ rfl a b hb
      simpa only [mul_assoc] using h f rfl (a * y⁻¹) _ (hN.conj_mem b hb y)
  obtain ⟨I, s, w, x, -, hw, h⟩ := k _ (Set.finite_range fun y : G ⧸ N => y.out)
  refine mem_meanZero.2 ⟨I, s, w, x, hw, fun a b => ?_⟩
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N b⁻¹
  simpa [mul_assoc] using h _ ⟨_, ⟨_, hn⟩, rfl⟩ a n n.2

theorem exists_annihilator {A V : Type} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ε : A →ₐ[ℂ] ℂ) (r : A →ₐ[ℂ] Module.End ℂ V) (h : ∀ v, (∀ a, ε a = 0 → r a v = 0) → v = 0) :
    ∃ u ≠ 0, ∃ c, ε c = 1 ∧ ∀ b, r c (r b u) = 0 := by
  obtain ⟨U, ⟨h0, hU⟩, hmin⟩ := exists_minimal_of_wellFoundedLT (fun U : Submodule ℂ V => U ≠ ⊥ ∧ ∀ a, ∀ u ∈ U, r a u ∈ U) ⟨⊤, by simp⟩
  obtain ⟨c, hc, hmax⟩ := exists_maximalFor_of_wellFoundedGT (fun c => ε c = 1) (fun c => LinearMap.ker (r c)) ⟨1, map_one ε⟩
  obtain ⟨u, hu, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  refine ⟨u, n, c, hc, fun b => ?_⟩
  by_contra hv
  have m := hU c _ (hU b u hu)
  obtain ⟨a, ha : ε a = 0, e : r a (r c (r b u)) = _⟩ :
      r c (r b u) ∈ (LinearMap.ker ε.toLinearMap).map (r.toLinearMap.flip (r c (r b u))) := by
    refine hmin ⟨fun e => hv (h _ fun a ha => (Submodule.eq_bot_iff _).1 e _ (by exact ⟨a, ha, rfl⟩)), ?_⟩ ?_ m
    · rintro a' _ ⟨a, ha : ε a = 0, rfl⟩
      exact ⟨a' * a, by simp [ha], by simp⟩
    · rintro _ ⟨a, -, rfl⟩
      exact hU a _ m
  exact hv (hmax (j := (1 - a) * c) (by simp [ha, hc]) (fun v (k : r c v = 0) => by simp [k]) (by simp [e]))

theorem fixed_or_annihilated (ρ : G →* Mat d ℂ) (hd : 0 < d) : ∃ u ≠ 0, (∀ g, ρ g *ᵥ u = u) ∨
    ∃ (s : Finset G) (w : G → ℂ), ∑ g ∈ s, w g = 1 ∧ ∀ b, ∑ g ∈ s, w g • ρ g *ᵥ ρ b *ᵥ u = 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  by_cases h : ∃ u ≠ 0, ∀ g, ρ g *ᵥ u = u
  · exact h.imp fun u k => ⟨k.1, .inl k.2⟩
  obtain ⟨u, n, c, hc, k⟩ := exists_annihilator (MonoidAlgebra.lift ℂ ℂ G 1)
    (toLinAlgEquiv'.toAlgHom.comp (MonoidAlgebra.lift ℂ (Mat d ℂ) G ρ)) fun v k => by_contra fun n => h ⟨v, n, fun g => by
      simpa [sub_eq_zero] using k (.single g 1 - 1) (by simp)⟩
  refine ⟨u, n, .inr ⟨c.coeff.support, c.coeff, by simpa [MonoidAlgebra.lift_apply, Finsupp.sum] using hc, fun b => ?_⟩⟩
  simpa [MonoidAlgebra.lift_apply ρ c, Finsupp.sum] using k (.single b 1)

def extend (T : H →* Mat d ℂ) (g : G) : Mat d ℂ := if h : g ∈ H then T ⟨g, h⟩ else 0

theorem extend_mul (T : H →* Mat d ℂ) (g : G) (h : H) : extend T (g * h) = extend T g * T h := by
  by_cases m : g ∈ H <;> simp [extend, m, H.mul_mem_cancel_right h.2, ← map_mul]
  rfl

theorem coefficient_mem [H.FiniteIndex] (T : H →* Mat d ℂ) (hT : Irred T) (h1 : ¬ ∀ h, T h = 1) (i j : Fin d) :
    (fun g => extend T g i j) ∈ meanZero G := by
  let Φ : (Fin d → ℂ) →ₗ[ℂ] G → ℂ := .pi fun g => .proj i ∘ₗ (extend T g).mulVecLin
  have hΦ (v) (g : G) (h : H) : Φ v (g * h) = Φ (T h *ᵥ v) g := by simp [Φ, extend_mul]
  obtain e | e := hT.2 ((meanZero G).comap Φ) fun h v m => mem_congr (translate_mem m 1 h) (by simp [hΦ])
  swap
  · exact mem_congr (Submodule.eq_top_iff'.1 e (Pi.single j 1)) (by simp [Φ])
  have z (v) : Φ v ∈ meanZero G → v = 0 := (Submodule.eq_bot_iff _).1 e v
  let ρ := T.comp (Subgroup.inclusion H.normalCore_le)
  have hρ (v) (g : G) (n : H.normalCore) : Φ v (g * n) = Φ (ρ n *ᵥ v) g := hΦ v g (Subgroup.inclusion H.normalCore_le n)
  obtain ⟨u, n, k | ⟨s, w, hw, k⟩⟩ := fixed_or_annihilated ρ hT.1
  · have fix (h) : T h *ᵥ u = u := sub_eq_zero.1 <| z _ <|
      mem_congr (sub_mem_of_periodic (N := H.normalCore) (f := Φ u) (fun g n => by rw [hρ, k]) 1 h) (by simp [hΦ])
    have fix' (h) (v) (m : v ∈ ℂ ∙ u) : T h *ᵥ v = v := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
      rw [mulVec_smul, fix]
    have top := (hT.2 (ℂ ∙ u) fun h v m => by rwa [fix' h v m]).resolve_left (by simpa using n)
    exact (h1 fun h => ext_iff_mulVec.2 fun v => by rw [fix' h v (by simp [top]), one_mulVec]).elim
  · refine (n (z u (Annihilates.mem (N := H.normalCore) ⟨_, s, w, (↑), fun x => x.2, hw, ?_⟩))).elim
    rintro _ rfl a b hb
    simpa [hρ _ _ ⟨b, hb⟩, hρ] using congr(Φ $(k ⟨b, hb⟩) a)

theorem trace_mem [H.FiniteIndex] (T : H →* Mat d ℂ) (hT : Irred T) :
    (fun g => (extend T g).trace - (if ∀ h, T h = 1 then 1 else 0) / H.index) ∈ meanZero G := by
  split_ifs with h1
  swap
  · exact mem_congr (sum_mem fun i (_ : i ∈ Finset.univ) => coefficient_mem T hT h1 i i) (by simp [Matrix.trace])
  let _ := Fintype.ofFinite (G ⧸ H)
  have ht : ∀ h, (T h).trace = 1 := (JSum.trace_eq_iff T hT 1 rfl).2 (by simp [h1])
  have e (x : G ⧸ H) (g : G) : (extend T (x.out⁻¹ * g)).trace = if x = g then 1 else 0 := by
    simp [extend, apply_dite trace, ht, ← QuotientGroup.eq]
  have k (x : G ⧸ H) (_ : x ∈ Finset.univ) := sub_mem_of_periodic (N := H.normalCore) (f := fun g => (extend T g).trace)
    (fun g n => by rw [extend_mul T g ⟨n, H.normalCore_le n.2⟩, h1, mul_one]) x.out⁻¹ 1
  refine mem_congr (Submodule.smul_mem _ (-1 / H.index : ℂ) (sum_mem k)) fun g => ?_
  have : (Fintype.card (G ⧸ H) : ℂ) ≠ 0 := by simp
  simp [e, Subgroup.index]
  field_simp
  ring

theorem card_trivial {I J : Type} [Fintype I] [Fintype J] [H.FiniteIndex] {d : I → ℕ} {d' : J → ℕ} (T : ∀ i, H →* Mat (d i) ℂ)
    (T' : ∀ j, G →* Mat (d' j) ℂ) (hT : ∀ i, Irred (T i)) (hT' : ∀ j, Irred (T' j))
    (h : ∀ g, ∑ j, (T' j g).trace = induced H (fun h => ∑ i, (T i h).trace) g) :
    Nat.card {j // ∀ g, T' j g = 1} = Nat.card {i // ∀ h, T i h = 1} := by
  let _ := Fintype.ofFinite (G ⧸ H)
  have a : (fun g => ∑ j, (T' j g).trace - Nat.card {j // ∀ g, T' j g = 1}) ∈ meanZero G :=
    mem_congr (sum_mem fun j (_ : j ∈ Finset.univ) => trace_mem ((T' j).comp (⊤ : Subgroup G).subtype)
      ⟨(hT' j).1, fun V hV => (hT' j).2 V fun g => hV ⟨g, trivial⟩⟩) fun g => by simp [extend, Fintype.card_subtype]
  have b : (fun g => (if m : g ∈ H then ∑ i, (T i ⟨g, m⟩).trace else 0) - Nat.card {i // ∀ h, T i h = 1} / H.index) ∈ meanZero G :=
    mem_congr (sum_mem fun i (_ : i ∈ Finset.univ) => trace_mem (T i) (hT i)) fun g => by
      by_cases m : g ∈ H <;> simp [extend, m, ← Finset.sum_div, Fintype.card_subtype]
  refine Nat.cast_injective (R := ℂ) <| sub_eq_zero.1 <| eq_zero_of_const <|
    mem_congr (sub_mem (sum_mem fun (x : G ⧸ H) (_ : x ∈ Finset.univ) => translate_mem b x.out⁻¹ x.out) a) fun g => ?_
  simp [h, induced, finsum_eq_sum_of_fintype, Subgroup.index, mul_div_cancel₀]

def twist (ψ : G →* ℂ) (T : G →* Mat d ℂ) : G →* Mat d ℂ where
  toFun g := (ψ g)⁻¹ • T g
  map_one' := by simp
  map_mul' g h := by simp [smul_smul]

theorem apply_ne_zero (ψ : G →* ℂ) (g : G) : ψ g ≠ 0 := ((Group.isUnit g).map ψ).ne_zero

theorem twist_irred (ψ : G →* ℂ) {T : G →* Mat d ℂ} (h : Irred T) : Irred (twist ψ T) :=
  ⟨h.1, fun V hV => h.2 V fun g x m => by simpa [twist, smul_mulVec, apply_ne_zero] using V.smul_mem (ψ g) (hV g x m)⟩

theorem twist_eq_one (ψ : G →* ℂ) (T : G →* Mat d ℂ) (g : G) : twist ψ T g = 1 ↔ T g = ψ g • 1 := inv_smul_eq_iff₀ (apply_ne_zero ψ g)

theorem twist_trace (ψ : G →* ℂ) (T : G →* Mat d ℂ) (g : G) : (twist ψ T g).trace = (ψ g)⁻¹ * (T g).trace := trace_smul _ _

end Reciprocity

open Reciprocity in
theorem reciprocity : St_reciprocity := by
  intro G I J _ _ _ H _ d d' T T' ψ hT hT' h
  have k := card_trivial (fun i => twist (ψ.comp H.subtype) (T i)) (fun j => twist ψ (T' j)) (fun i => twist_irred _ (hT i))
    (fun j => twist_irred _ (hT' j)) fun g => by
      simp only [twist_trace, ← Finset.mul_sum, h, induced, mul_finsum]
      refine finsum_congr fun x => ?_
      have e : ψ (x.out⁻¹ * g * x.out) = ψ g := by rw [map_mul, mul_comm, ← map_mul, mul_inv_cancel_left]
      simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, e, mul_dite, mul_zero]
  simpa only [twist_eq_one, MonoidHom.comp_apply, Subgroup.subtype_apply] using k

end MainClauses.IntegralRep
