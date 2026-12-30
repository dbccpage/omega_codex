import Gln.GaussianModel.QuaternionForms.ValuedField.GenericMaps.Basic
import Gln.GaussianModel.QuaternionForms.ValuedField.GenericMaps.Lemmas

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Valued.Generic

variable {k k' R R' E K : Type} [NRing k] [NRing k'] [NRing R] [NRing R'] [OpField E] [OpField K] {c : k →ᵣ R} {A B : Set R} {γ : k}
  {β ι : Type*} [MulAction 𝔖 β] {z : β}

namespace Valued.Generic
variable {c : K →ᵣ R} {γ : K} {δ ε : ℝ}

theorem exists_nearly (s : c.Serves) (i : Injective c) (n : A.Countable) (p : 0 < ε) : ∃ γ, Nearly c A ε γ := by
  have (m : ℕ) : ∃ γ, Nearly c A (max ε (1 - m * (ε * ε / 2))) γ := by
    induction m with
    | zero => exact ⟨0, fun E _ j X _ l u _ _ => by simp [rank_le_one l]⟩
    | succ m h =>
      obtain ⟨γ, h⟩ := h
      have := (n.insert (c γ)).to_subtype
      obtain ⟨g, a⟩ := exists_apart_copy (members (insert (c γ) A)) (members (insert (c γ) A))
      obtain ⟨x, e⟩ := (n.insert (c γ)).exists_eq_range (insert_nonempty ..)
      obtain ⟨θ, un, -, w⟩ := s g ∅ x countable_empty (by simp)
      refine (h.step i n θ fun E _ j l u hl hu b => ?_).imp fun _ => And.left
      have r := hl.le_rank (p := (g, θ)) hu ⟨un, by simpa [e]⟩ a
      obtain o | o := le_total (min ‖l‖ ‖u‖) ε
      · exact le_max_of_le_left (by linarith [norm_nonneg (l * j θ * u)])
      · have : ε * ε ≤ ‖l‖ * ‖u‖ := by rw [le_min_iff] at o; gcongr; exacts [o.1, o.2]
        rw [le_max_iff] at b ⊢; push_cast
        exact b.imp (fun _ => by nlinarith) fun _ => by linarith
  obtain ⟨m, l⟩ := exists_lt_nsmul (show 0 < ε * ε / 2 by positivity) 1
  exact (this m).imp fun _ h => h.mono (max_le le_rfl (by rw [nsmul_eq_mul] at l; linarith))

theorem ImOn.const_mul {j : K →ᵣ E} {u : E} (h : ImOn c A j u) (i : Injective c) (o : c γ ∈ A) : ImOn c A j (j γ * u) := fun p m => by
  have e : j p.2 * j γ = p.1 • j γ * j p.2 := by simpa using congr(j $(@i (p.2 * γ) (p.1 • γ * p.2) (by simpa using m.2 _ o)))
  exact (h p m).imp fun y h => by simp [h, ← mul_assoc, e]

theorem Nearly.improve (h : Nearly c A δ γ) (s : c.Serves) (i : Injective c) (n : A.Countable) (p : 0 < δ) (l : δ ≤ 1) :
    ∃ γ', Nearly c A (δ * (3 / 4)) γ' ∧ dist γ γ' ≤ δ := by
  obtain ⟨e, -, r⟩ := exists_idempotent K p.le l
  obtain ⟨b, hb⟩ := exists_nearly s i ((n.insert (c γ)).insert (c e)) (ε := δ / 4) (by positivity)
  obtain ⟨a, ha⟩ := exists_nearly s i ((n.insert (c γ)).insert (c (e * b))) (ε := δ / 4) (by positivity)
  refine (h.step i n (a * e * b) fun E _ j l u hl hu o => ?_).imp fun _ h => ⟨h.1, h.2.trans (r ▸ rank_mul_le_mid ..)⟩
  have x := (hb E j _ (steady_zero (b := j e) (fun p m => ⟨j p.2, by
    simpa using congr(j $(@i (p.1 • e * p.2) (p.2 * e) (by simpa using (m.2 _ (.inl rfl)).symm)))⟩) (hu.mono (subset_insert ..)))).rank_mul
  have y := (ha E j _ (steady_zero (hl.mono (subset_insert ..)) ((hu.mono (subset_insert ..)).const_mul i (.inl rfl)))).rank_mul
  simp only [map_mul, mul_assoc, NHom.rank_map, r] at x y ⊢
  grind

theorem exists_of_injective (s : c.Serves) (i : Injective c) (n : A.Countable) : ∃ γ, IsGeneric c A γ := by
  choose! f h d using fun (m : ℕ) γ (h : Nearly c A ((3 / 4) ^ m) γ) => h.improve s i n (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  let x : ℕ → K := Nat.rec 0 f
  have H m : Nearly c A ((3 / 4) ^ m) (x m) := by
    induction m with
    | zero => exact fun E _ j X _ l u _ _ => by simp [rank_le_one l]
    | succ m k => exact h m _ k
  obtain ⟨γ, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := x) (3 / 4) 1 (by norm_num) fun m => by simpa using d m _ (H m))
  refine ⟨γ, isGeneric_iff.2 fun E _ j X s => (across_iff s.fg).2 fun l u hl hu => ?_⟩
  simpa using ge_of_tendsto' (b := min ‖l‖ ‖u‖) ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 3 / 4) (by norm_num) (by norm_num)).add (t.const_sub γ).norm)
    fun m => by simpa only [← map_sub, NHom.rank_map] using (H m E j X s).near (j γ) l u hl hu

theorem injective [Nontrivial R] (c : K →ᵣ R) : Injective c := (injective_iff_map_eq_zero c).2 fun x e => by_contra fun o => by
  obtain ⟨n, l⟩ := exists_lt_nsmul (norm_pos_iff.2 o) 1
  obtain ⟨a, b, h⟩ := exists_compression (nsmul_eq_mul n ‖x‖ ▸ l.le)
  simpa [e] using congr(c $h)

theorem smul_of_fixed {g : 𝔖} (h : IsGeneric c A γ) (e : ∀ a ∈ A, g • a = a) : IsGeneric c A (g • γ) := (h.smul g).mono fun a m => ⟨a, m, e a m⟩

end Valued.Generic

namespace NHom.Serves
variable {c : K →ᵣ R}

theorem exists_generic (s : c.Serves) (n : A.Countable) : ∃ γ, IsGeneric c A γ := by
  cases subsingleton_or_nontrivial R
  · exact (exists_of_injective (c := .id K) OpField.swaps injective_id countable_empty).imp
      fun γ h E _ j X f s => h E j X f fun p m => s p ⟨m.1, fun _ _ => Subsingleton.elim ..⟩
  · exact exists_of_injective s (injective c) n

theorem exists_generic_lies (s : c.Serves) (n : A.Countable) {T : Set Site} (t : T.Countable) (l : ∀ a ∈ A, Lies Tᶜ a) :
    ∃ γ, IsGeneric c A γ ∧ Lies Tᶜ γ := by
  obtain ⟨γ, h⟩ := s.exists_generic n
  have := n.to_subtype
  obtain ⟨g, e, l⟩ := ((lies_pi (x := members A)).2 fun a => l a a.2).exists_copy t (Nominal.lies γ)
  exact ⟨_, smul_of_fixed h fun a m => congrFun e ⟨a, m⟩, l⟩

theorem exists_generic_family [Countable ι] (s : c.Serves) {a : ι → R} (h : a ⫫ z) : ∃ γ, IsGeneric c (Set.range a) γ ∧ γ ⫫ z :=
  h.exists_fresh (s.exists_generic (countable_range a)) fun _ e _ h => smul_of_fixed h (forall_mem_range.2 (congrFun e))

theorem exists_generic_apart [Nominal β] (s : c.Serves) (n : A.Finite) (h : ∀ a ∈ A, a ⫫ z) : ∃ γ, IsGeneric c A γ ∧ γ ⫫ z := by
  have := n.to_subtype
  simpa using s.exists_generic_family (a := members A) (pi_apart.2 fun a => h a a.2)

theorem neBot_generic (s : c.Serves) : (generic c).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m =>
  let ⟨_, n, h⟩ := eventually_generic_iff.1 m; (s.exists_generic n).imp h

end NHom.Serves

theorem CField.serves (E : Type) [CField E] : (Const.incl E).toNHom.Serves := fun g T x c f =>
  let ⟨θ, m, u, l, e⟩ := CField.swaps_const g T x c f; ⟨.mk θ m, Const.isUnit_coe.1 u, Const.lies_coe.1 l, e⟩

instance generic.neBot {E : Type} [CField E] : (generic (Const.incl E).toNHom).NeBot := (CField.serves E).neBot_generic

end QuaternionForms
