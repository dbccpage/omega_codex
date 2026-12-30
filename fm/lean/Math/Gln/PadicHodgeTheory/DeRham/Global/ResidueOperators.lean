import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Gluing
import Gln.PadicHodgeTheory.DeRham.Global.IntegralLifts
import Gln.Reciprocity.FontaineMazur.WittVectors.PeriodAction
import Gln.Reciprocity.FontaineMazur.Local.Transport.Generic

noncomputable section

open MeasureTheory NumberField Filter Function FontaineMazurTheory FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods FontaineMazurTheory.Fine FontaineMazurTheory.Witt
open Real (exp log)

namespace GlobalDeRham

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {X X' : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)} {a a' : DeRhamLocal.Ainf ℓ}

def lift (k : ℕ) (a : DeRhamLocal.Ainf ℓ) : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ) :=
  .mk ℓ fun i => (PreTilt.coeff (k - 1) (a.coeff i)).out

theorem modEq_of_cong (h : Cong X X') : X ≡ X' [SMOD vanishing k (ball ℓ 1)] :=
  modEq_of_coeff le_rfl fun i _ => (ball_one (ℓ := ℓ)).ge (h i)

theorem mem_of_cong (h : Cong X X') (m : X' ∈ vanishing k (ball ℓ 1)) : X ∈ vanishing k (ball ℓ 1) := by
  have := add_mem (SModEq.sub_mem.1 (modEq_of_cong (k := k) h)) m
  rwa [sub_add_cancel] at this

theorem lift_add : lift k (a + a') ≡ lift k a + lift k a' [SMOD vanishing k (ball ℓ 1)] :=
  modEq_of_cong (ainfWittLift_add (k := k) (a := a) (a' := a'))
theorem lift_mul : lift k (a * a') ≡ lift k a * lift k a' [SMOD vanishing k (ball ℓ 1)] :=
  modEq_of_cong (ainfWittLift_mul (k := k) (a := a) (a' := a'))
theorem lift_intCast (c : ℤ) : lift k (c : DeRhamLocal.Ainf ℓ) ≡ c [SMOD vanishing k (ball ℓ 1)] :=
  modEq_of_cong (ainfWittLift_intCast (k := k) c)
theorem lift_congr (h : a - a' ∈ DeRhamLocal.modulus ℓ k) : lift k a ≡ lift k a' [SMOD vanishing k (ball ℓ 1)] := by
  obtain ⟨U, V, e⟩ := ainfWittLift_sub h
  have first : (ℓ : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)) ^ k ∈ vanishing k (ball ℓ 1) :=
    mem_vanishing.2 (vanishes_of_mem (pow_mem_inside (ell_mem_ball le_rfl)))
  have second : WittVector.teichmuller ℓ ((DeRhamLocal.pRoots ℓ).1 (k - 1)) ∈ vanishing k (ball ℓ 1) :=
    mem_vanishing.2 fun i _ => (ball_one (ℓ := ℓ)).ge (root_coeff_pow i)
  exact SModEq.sub_mem.2 (mem_of_cong e (add_mem (Ideal.mul_mem_left _ U first) (Ideal.mul_mem_left _ V second)))
theorem lift_galoisAinf (g : DeRhamLocal.PadicAbsoluteGaloisGroup₃ ℓ) : lift k (DeRhamLocal.galoisAinf g a) ≡ conj g (lift k a) [SMOD vanishing k (ball ℓ 1)] :=
  modEq_of_cong (ainfWittLift_galoisAinf (k := k) (a := a) g)
theorem lift_sub_mem_inside {c : ℤ} (h : DeRhamLocal.IsSmall (a - (c : DeRhamLocal.Ainf ℓ))) : lift k a - c ∈ inside ℓ k (openBall ℓ) :=
  mem_inside.2 fun i _ => (ainfWittLift_sub_coeff_pow_mem_span (k := k) h i).elim fun n hn =>
    Ideal.IsPrime.mem_of_pow_mem inferInstance n (ball_le_openBall one_pos ((ball_one (ℓ := ℓ)).ge hn))
theorem lift_root (j : ℕ) : lift k (WittVector.teichmuller ℓ (DeRhamLocal.rt j (DeRhamLocal.pF ℓ))) ≡
    WittVector.teichmuller ℓ ((DeRhamLocal.pRoots ℓ).1 (k - 1 + j)) [SMOD vanishing k (ball ℓ 1)] :=
  modEq_of_cong (ainfWittLift_teichmuller_root (k := k) j)

theorem admissible_of_modEq (m : X' ∈ admissible ℓ k (openBall ℓ)) (e : X ≡ X' [SMOD half ℓ k]) :
    X ∈ admissible ℓ k (openBall ℓ) := by
  have := add_mem (admissible_of_mem (half_le_inside (SModEq.sub_mem.1 e))) m
  rwa [sub_add_cancel] at this

section Above
variable {O : Type} [CommRing O] {θ : O →+* PadicAlgClosureIntegers₄ ℓ} {b b' : WittVector ℓ O}

theorem above_add (h : WittVector.map θ b ≡ lift k a [SMOD half ℓ k]) (h' : WittVector.map θ b' ≡ lift k a' [SMOD half ℓ k]) :
    WittVector.map θ (b + b') ≡ lift k (a + a') [SMOD half ℓ k] := by
  rw [map_add]
  exact (h.add h').trans (lift_add.mono one_le_half).symm

theorem above_mul (h : WittVector.map θ b ≡ lift k a [SMOD half ℓ k]) (h' : WittVector.map θ b' ≡ lift k a' [SMOD half ℓ k]) :
    WittVector.map θ (b * b') ≡ lift k (a * a') [SMOD half ℓ k] := by
  rw [map_mul]
  exact (h.mul h').trans (lift_mul.mono one_le_half).symm

theorem above_int {c : ℤ} (h : a - (c : DeRhamLocal.Ainf ℓ) ∈ DeRhamLocal.modulus ℓ k) :
    WittVector.map θ (c : WittVector ℓ O) ≡ lift k a [SMOD half ℓ k] := by
  rw [map_intCast]
  exact (((lift_congr h).trans (lift_intCast c)).mono one_le_half).symm

theorem above_one : WittVector.map θ (1 : WittVector ℓ O) ≡ lift k 1 [SMOD half ℓ k] := by
  have := above_int (θ := θ) (k := k) (a := 1) (c := 1) (by simp)
  rwa [Int.cast_one] at this

theorem above_root {z : O} {j : ℕ} (h : θ z = (DeRhamLocal.pRoots ℓ).1 (k - 1 + j)) :
    WittVector.map θ (WittVector.teichmuller ℓ z) ≡ lift k (WittVector.teichmuller ℓ (DeRhamLocal.rt j (DeRhamLocal.pF ℓ))) [SMOD half ℓ k] := by
  rw [WittVector.map_teichmuller, h]
  exact ((lift_root j).mono one_le_half).symm

theorem inside_of_above {j : ℕ} (h : WittVector.map θ b ≡ lift k a [SMOD half ℓ k])
    (small : DeRhamLocal.IsSmall (a - (ℓ : DeRhamLocal.Ainf ℓ) ^ j)) :
    b - (((ℓ : ℤ) ^ j : ℤ) : WittVector ℓ O) ∈ inside ℓ k ((openBall ℓ).comap θ) := by
  have := add_mem (half_le_inside (SModEq.sub_mem.1 h))
    (lift_sub_mem_inside (k := k) (a := a) (c := (ℓ : ℤ) ^ j) (by rwa [Int.cast_pow, Int.cast_natCast]))
  rw [sub_add_sub_cancel] at this
  exact map_mem_inside.1 (by rwa [map_sub, map_intCast])

theorem vanishes_sub {κ : ℝ} (e : WittVector.map θ b ≡ WittVector.map θ b' [SMOD half ℓ k]) (le : κ ≤ 2⁻¹) :
    Vanishes k ((ball ℓ κ).comap θ) (b - b') := fun j hj => Ideal.mem_comap.2 <| ball_anti le
  (by simpa only [← map_sub, WittVector.map_coeff, map_pow] using mem_vanishing.1 (SModEq.sub_mem.1 e) j hj)

variable (k θ) in
def Shows (a : DeRhamLocal.Ainf ℓ) : Prop :=
  lift k a ∈ admissible ℓ k (openBall ℓ) ∧ ∃ b, WittVector.map θ b ≡ lift k a [SMOD half ℓ k]

theorem shows_int (c : ℤ) : Shows k θ (c : DeRhamLocal.Ainf ℓ) :=
  ⟨admissible_of_modEq (intCast_mem _ c) ((lift_intCast c).mono one_le_half), c, above_int (by simp)⟩

theorem Shows.add : Shows k θ a → Shows k θ a' → Shows k θ (a + a') := fun ⟨m, _, h⟩ ⟨m', _, h'⟩ =>
  ⟨admissible_of_modEq (add_mem m m') (lift_add.mono one_le_half), _, above_add h h'⟩

theorem Shows.mul : Shows k θ a → Shows k θ a' → Shows k θ (a * a') := fun ⟨m, _, h⟩ ⟨m', _, h'⟩ =>
  ⟨admissible_of_modEq (mul_mem m m') (lift_mul.mono one_le_half), _, above_mul h h'⟩

theorem shows_zero : Shows k θ 0 := by simpa only [Int.cast_zero] using shows_int (k := k) (θ := θ) 0

theorem shows_one : Shows k θ 1 := by simpa only [Int.cast_one] using shows_int (k := k) (θ := θ) 1

theorem Shows.neg (h : Shows k θ a) : Shows k θ (-a) := by
  simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] using (shows_int (k := k) (θ := θ) (-1)).mul h

end Above

def shown {O : Type} [CommRing O] (k : ℕ) (θ : O →+* PadicAlgClosureIntegers₄ ℓ) : Subring (DeRhamLocal.Ainf ℓ) where
  carrier := {a | lift k a ∈ admissible ℓ k (openBall ℓ) ∧ ∃ b, WittVector.map θ b ≡ lift k a [SMOD half ℓ k]}
  zero_mem' := shows_zero
  one_mem' := shows_one
  add_mem' := Shows.add
  neg_mem' := Shows.neg
  mul_mem' := Shows.mul

theorem mem_shown_of_congr {O : Type} [CommRing O] {θ : O →+* PadicAlgClosureIntegers₄ ℓ} (h : a ∈ shown k θ)
    (e : a' - a ∈ DeRhamLocal.modulus ℓ k) : a' ∈ shown k θ := by
  obtain ⟨m, b, hb⟩ : Shows k θ a := h
  have e' := (lift_congr e).mono one_le_half
  exact show Shows k θ a' from ⟨admissible_of_modEq m e', b, hb.trans e'.symm⟩

theorem exists_above {O : Type} [CommRing O] {θ : O →+* PadicAlgClosureIntegers₄ ℓ} (x : shown k θ) :
    ∃ b, WittVector.map θ b ≡ lift k x.1 [SMOD half ℓ k] := (show Shows k θ x.1 from x.2).2

theorem admissible_of_above {O : Type} [CommRing O] {θ : O →+* PadicAlgClosureIntegers₄ ℓ} (x : shown k θ) {b : WittVector ℓ O}
    (h : WittVector.map θ b ≡ lift k x.1 [SMOD half ℓ k]) : b ∈ admissible ℓ k ((openBall ℓ).comap θ) :=
  map_mem_admissible.1 (admissible_of_modEq (show Shows k θ x.1 from x.2).1 h)

theorem dim_ker_op {I : Type} {S : Scale I} {P : I → Traces.Points} {N : I → ℕ} [∀ i, NeZero (N i)]
    [S.Moderate fun i => ZMod (N i)] {R : I → Type} [∀ i, CommRing (R i)] {β : ∀ i, (P i).Pairing} [∀ i, (β i).IsLocal]
    (E : Elements S β) {W : ∀ i, Stacks (R i) (N i) (P i)} {b : ∀ i, R i} {c : I → ℤ}
    (h : ∀ i, (W i).HasIntPart (β i) (b i) (c i)) :
    E.dim (Witt.op E W b).ker ≤ E.value fun i => log (Nat.card (AddMonoidHom.mulLeft (c i : ZMod (N i))).ker) := by
  have graph : Acts S β W b := acts_of_hasIntPart h
  have first : E.dim (Witt.op E W b).ker ≤ E.value fun i => (W i).loss (β i) 1 (b i) := by
    rw [value_loss]
    exact E.dim_le_of_surjOn _ _ (E.proj 0) fun y hy =>
      ⟨E.tuple ![y, 0], ⟨(graph.mem_iff E).2 (by simpa using hy), by simp⟩, by simp⟩
  refine first.trans (E.value_le ?_)
  choose β' _ le h using h
  refine (Scale.small_of_elements β' (f := fun i => (W i).loss (β' i) 1 (b i) -
    log (Nat.card (AddMonoidHom.mulLeft (c i : ZMod (N i))).ker)) fun E' => ?_).mono fun i => sub_le_sub_right (le ..) _
  rw [E'.value_sub, sub_nonpos, value_loss]
  refine le_of_le_of_eq ?_ (E'.dim_ker_map fun i => AddMonoidHom.mulLeft (c i : ZMod (N i)))
  refine E'.dim_le_of_injOn _ _ (E'.proj 0) (fun x hx => ((mem_of_isInt E' h).1 hx.1).trans hx.2) fun x hx zero => ?_
  have one : E'.proj 1 x = 0 := hx.2
  exact E'.tuple_ext (by simp [Fin.forall_fin_two, zero, one])

section Act
variable {I : Type} {S : Scale I} {P : I → Traces.Points} {β : ∀ i, ℝ → (P i).Pairing} [∀ i δ, (β i δ).IsLocal] {L : I → ℕ}
  [S.Moderate fun i => ZMod (ℓ ^ L i)] {O : I → Type} [∀ i, CommRing (O i)]
  {W : ∀ i, ℝ → Stacks (Fin (L i) → O i) (ℓ ^ L i) (P i)} {θ : ∀ i, O i →+* PadicAlgClosureIntegers₄ ℓ} {δ u : I → ℝ}
  (h : ∀ i, OnBand (W i) (β i) (θ i)) (hu : Below δ u) (E : Elements S fun i => β i (δ i))
include h hu

theorem act_of_above (x : ∀ i, shown (L i) (θ i)) {b b' : ∀ i, WittVector ℓ (O i)}
    (hb : ∀ i, WittVector.map (θ i) (b i) ≡ lift (L i) (x i).1 [SMOD half ℓ (L i)])
    (hb' : ∀ i, WittVector.map (θ i) (b' i) ≡ lift (L i) (x i).1 [SMOD half ℓ (L i)]) : act E W u b = act E W u b' :=
  act_congr E (fun i => (h i).atPlace (hu.pos i)) (fun i => admissible_of_above (x i) (hb i))
    (fun i => admissible_of_above (x i) (hb' i)) hu.log_le
    fun i => vanishes_sub ((hb i).trans (hb' i).symm) (half_le (hu.pos i) (hu.le i))

theorem exists_op : ∃ f : (∀ i, shown (L i) (θ i)) →+* AddMonoid.End (E.El fun i => ZMod (ℓ ^ L i)),
    ∀ x (b : ∀ i, WittVector ℓ (O i)), (∀ i, WittVector.map (θ i) (b i) ≡ lift (L i) (x i).1 [SMOD half ℓ (L i)]) →
      ∀ v, f x v = act E W u b v := by
  choose r hr using fun (x : ∀ i, shown (L i) (θ i)) i => exists_above (x i)
  have place (i) := (h i).atPlace (hu.pos i)
  have adm (x i) := admissible_of_above (x i) (hr x i)
  have eq (x b hb v) := DFunLike.congr_fun (act_of_above (b' := b) h hu E x (hr x) hb) v
  refine ⟨.mk' ⟨⟨fun x => act E W u (r x), AddMonoidHom.ext fun v => ?_⟩, fun x y => AddMonoidHom.ext fun v => ?_⟩
    fun x y => AddMonoidHom.ext fun v => ?_, eq⟩
  · exact (eq 1 (fun _ => 1) (fun i => above_one) v).trans (act_one h hu E v)
  · exact (eq (x * y) _ (fun i => above_mul (hr x i) (hr y i)) v).trans (act_mul E place (adm x) (adm y) v)
  · exact (eq (x + y) _ (fun i => above_add (hr x i) (hr y i)) v).trans (act_add E place (adm x) (adm y) v)

theorem dim_ker_act {x : I → DeRhamLocal.Ainf ℓ} {b : ∀ i, WittVector ℓ (O i)} {j : I → ℕ}
    (hb : ∀ i, WittVector.map (θ i) (b i) ≡ lift (L i) (x i) [SMOD half ℓ (L i)])
    (small : ∀ i, DeRhamLocal.IsSmall (x i - (ℓ : DeRhamLocal.Ainf ℓ) ^ j i)) :
    E.dim (act E W u b).ker ≤ E.value fun i => j i * log ℓ :=
  (dim_ker_op E (W := fun i => W i (u i)) (b := fun i => entries (L i) (b i)) (c := fun i => (ℓ : ℤ) ^ j i)
    fun i => ((h i).atPlace (hu.pos i)).hasIntPart (u i) (inside_of_above (hb i) (small i))).trans
    (E.value_mono fun i => log_card_ker_mul_le (L i) (j i))

end Act

theorem map_of_eventually {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {T : Sites K Λ} {q : ℕ} (s : Situation T q)
    {P : ℕ → Traces.Points} {β : ∀ i, (P i).Pairing} (E : Elements s.scale β) {A : ℕ → Type} [∀ i, AddCommGroup (A i)]
    [s.scale.Moderate A] {f g : ∀ i, A i →+ A i} (h : ∀ᶠ i in atTop, f i = g i) (v : E.El A) : E.map f v = E.map g v := by
  have zero : E.map (fun i => f i - g i) = 0 := (E.rank_nonpos_iff _).1 ((E.rank_map _).trans_le (E.value_nonpos
    (s.small_of_eventually (s.scale.small_const 0) ((h.filter_mono s.le_atTop).mono fun i e => log_card_range e))))
  rw [← sub_eq_zero, ← E.sub_map, zero, AddMonoidHom.zero_apply]

structure Ops {S : Scale ℕ} {P : ℕ → Traces.Points} {β : ∀ k, (P k).Pairing} (E : Elements S β) (L : ℕ → ℕ)
    (𝒪 : ℕ → Subring (DeRhamLocal.Ainf ℓ)) where
  op : (∀ k, 𝒪 k) →+* AddMonoid.End (E.El fun k => ZMod (ℓ ^ L k))
  isDef : ∀ x, E.IsDefHom (op x)
  op_int : ∀ (x : ∀ k, 𝒪 k) (c : ℕ → ℤ), (∀ᶠ k in atTop, (x k).1 - c k ∈ DeRhamLocal.modulus ℓ (L k)) →
    ∀ v, op x v = mulInt E _ c v
  dim_ker : ∀ (x : ∀ k, 𝒪 k) (j : ℕ → ℕ), (∀ᶠ k in atTop, DeRhamLocal.IsSmall ((x k).1 - (ℓ : DeRhamLocal.Ainf ℓ) ^ j k)) →
    E.dim (AddMonoidHom.ker (op x)) ≤ E.value fun k => j k * log ℓ

theorem exists_ops {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {T : Sites K Λ} {q : ℕ} (s : Situation T q)
    {P : ℕ → Traces.Points} {β : ∀ i, ℝ → (P i).Pairing} [∀ i δ, (β i δ).IsLocal] {r : ℕ}
    [s.scale.Moderate fun k => ZMod (ℓ ^ (r * k))] {O : ℕ → Type} [∀ i, CommRing (O i)]
    {W : ∀ i, ℝ → Stacks (Fin (r * i) → O i) (ℓ ^ (r * i)) (P i)} {θ : ∀ i, O i →+* PadicAlgClosureIntegers₄ ℓ}
    (h : ∀ i, OnBand (W i) (β i) (θ i)) {δ u : ℕ → ℝ} (hu : Below δ u) (E : Elements s.scale fun i => β i (δ i)) :
    ∃ 𝔬 : Ops E (fun k => r * k) fun k => shown (r * k) (θ k),
      (∀ (x : ∀ k, shown (r * k) (θ k)) (b : ∀ i, WittVector ℓ (O i)),
        (∀ i, WittVector.map (θ i) (b i) ≡ lift (r * i) (x i).1 [SMOD half ℓ (r * i)]) → ∀ v, 𝔬.op x v = act E W u b v) ∧
      ∀ (x : ∀ k, shown (r * k) (θ k)) (j : ℕ → ℕ) (z : ∀ i, O i),
        (∀ k, (x k).1 = WittVector.teichmuller ℓ (DeRhamLocal.rt (j k) (DeRhamLocal.pF ℓ))) →
        (∀ k, θ k (z k) = (DeRhamLocal.pRoots ℓ).1 (r * k - 1 + j k) ∧ z k ^ ℓ ^ (r * k - 1 + j k) = ℓ) →
        Tendsto (fun k => exp (u k) / (δ k * ℓ ^ j k)) atTop (nhds 0) → Injective (𝔬.op x) := by
  obtain ⟨f, hf⟩ := exists_op (L := fun k => r * k) h hu E
  have place (i) := (h i).atPlace (hu.pos i)
  have int (x : ∀ k, shown (r * k) (θ k)) (c : ℕ → ℤ) (m : ∀ k, (x k).1 - c k ∈ DeRhamLocal.modulus ℓ (r * k)) (v) :
      f x v = mulInt E (fun k => ℓ ^ (r * k)) c v :=
    (hf x (fun i => c i) (fun i => above_int (m i)) v).trans
      (DFunLike.congr_fun (act_intCast (k := fun k => r * k) E place hu.log_le c) v)
  have same {x x' : ∀ k, shown (r * k) (θ k)} (e : ∀ᶠ k in atTop, x k = x' k) : f x = f x' :=
    hom_congr f (fun c hc v => (int _ c (fun k => intCast_sub_mem _ _ _) v).trans
      ((map_of_eventually s E (g := fun _ => .id _) (hc.mono fun k => mulLeft_eq_id) v).trans (E.id_map v))) e
  refine ⟨⟨f, fun x => ?_, fun x c hc v => ?_, fun x j hj => ?_⟩, hf, fun x j z hx hz lim => ?_⟩
  · choose b hb using fun i => exists_above (x i)
    exact E.isDefHom_of_eq (act E W u b) fun v => (hf x b hb v).symm
  · obtain ⟨x', e, hx'⟩ := exists_patch (fun k (y : shown (r * k) (θ k)) => y.1 - c k ∈ DeRhamLocal.modulus ℓ (r * k)) x
      (fun k => c k) hc fun k => intCast_sub_mem _ _ _
    exact (DFunLike.congr_fun (same e) v).trans (int x' c hx' v)
  · obtain ⟨x', e, hx'⟩ := exists_patch (fun k (y : shown (r * k) (θ k)) => DeRhamLocal.IsSmall (y.1 - (ℓ : DeRhamLocal.Ainf ℓ) ^ j k)) x
      (fun k => (ℓ : shown (r * k) (θ k)) ^ j k) hj fun k => pow_sub_small _ _
    choose b hb using fun i => exists_above (x' i)
    have eq : AddMonoidHom.ker (f x) = (act E W u b).ker :=
      congrArg AddMonoidHom.ker ((same e).trans (AddMonoidHom.ext (hf x' b hb)))
    exact (congrArg E.dim eq).trans_le (dim_ker_act (L := fun k => r * k) h hu E hb hx')
  · have hb (i) : WittVector.map (θ i) (WittVector.teichmuller ℓ (z i)) ≡ lift (r * i) (x i).1 [SMOD half ℓ (r * i)] := by
      rw [hx i]
      exact above_root (hz i).1
    have small : s.scale.Small fun i => (W i (u i)).loss (β i (δ i)) 1 (entries (r * i) (WittVector.teichmuller ℓ (z i))) := by
      refine s.small_iff.2 fun ε pos => ?_
      obtain ⟨t, t0, t1, le⟩ := exists_depth (ℓ := ℓ) r pos
      exact ((lim.eventually_le_const t1).filter_mono s.le_atTop).mono fun i hi =>
        ((h i).loss_le (hz i).2 (hu.pos i) t0 (root_depth_le (hu.pos i) hi)).trans (le i)
    have inj := (act_bijective_of_loss (k := fun k => r * k) (u := u) E place (fun i => admissible_of_above (x i) (hb i)) small).1
    exact fun v v' e => inj ((hf x _ hb v).symm.trans (Eq.trans e (hf x _ hb v')))

end GlobalDeRham
