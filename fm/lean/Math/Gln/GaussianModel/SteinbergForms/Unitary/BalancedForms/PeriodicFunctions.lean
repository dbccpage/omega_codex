import Gln.GaussianModel.SteinbergForms.Unitary.BalancedForms.PeriodicChains
import Gln.GaussianModel.SteinbergForms.Unitary.BalancedForms.FlatSections

namespace SteinbergForms.Unitary.Flow
open Minors

variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] (P : Shape n) (U : Bool → ZMod n → Module.End ℝ E) (K : Bool → ZMod n → Submodule ℝ E)

def slide (a : ℤ) : Module.End ℝ (flat P U) := (LinearMap.funLeft ℝ E (Stair.shift · a)).restrict fun _ m _ _ _ _ f =>
  m fun j => by simp only [Stair.shift, f j]; ring

def bound (l : List (Bool → ℤ)) : Submodule ℝ (flat P U) where
  carrier := {φ | ∀ c (γ : Stair P) k, γ.Straight c k → (∀ v ∈ l, ¬ v c ≡ γ k c [ZMOD P c]) → φ.1 γ ∈ K c k}
  zero_mem' := by simp
  add_mem' a b c γ k s h := add_mem (a c γ k s h) (b c γ k s h)
  smul_mem' r _ a c γ k s h := (K c k).smul_mem r (a c γ k s h)

variable {P}

structure Balanced (k : ZMod n) (f : Stair P → E) : Prop where
  flip {c γ δ} : Flip c k γ δ → f δ = U c k (f γ)
  straight {c} {γ : Stair P} {j : ℤ} : j = k → γ.Straight c j → f γ ∈ K c k

structure Cochain (z : List (ZMod n) → Stair P → E) : Prop where
  mem {l k} : k ∉ l → Balanced U K k (z l)
  shift (l) (γ : Stair P) (a) : z l (γ.shift a) = z l γ

variable {U K} {z : List (ZMod n) → Stair P → E}

theorem flat_ext {φ ψ : flat P U} (δ) (e : φ.1 δ = ψ.1 δ) : φ = ψ := Subtype.ext <| funext fun _ =>
  Stair.fixing (S := []) (Q := fun γ => φ.1 γ = ψ.1 γ) (by simp) e fun _ _ _ _ f _ e => by rw [φ.2 f, ψ.2 f, e]

theorem Cochain.exists_lift (c : Cochain U K z) (h : Hops U K) (l) :
    ∃ φ : flat P U, ∀ (γ : Stair P) (s : List ℤ), s.map γ.val = l → φ.1 γ = z (s.map Int.cast) γ := by
  by_cases! ex : ∀ (γ : Stair P) (s : List ℤ), s.map γ.val ≠ l
  · exact ⟨0, by simp [ex]⟩
  obtain ⟨δ, s, rfl⟩ := ex
  obtain ⟨φ, m, a⟩ := h.exists_flat δ (z (s.map Int.cast) δ)
  refine ⟨⟨φ, m⟩, fun γ t e => ?_⟩
  obtain rfl : t = s := by simpa [-Bool.not_true, Function.comp_def, Stair.sum] using congrArg (List.map fun v => v true + v (!true)) e
  exact Stair.fixing (Q := fun γ => φ γ = z (t.map Int.cast) γ) (List.map_inj_left.1 e) a fun _ _ _ _ f ne e => by
    rw [m f, (c.mem (by simpa using ne)).flip f, e]

theorem Hops.exact [FiniteDimensional ℝ E] (h : Hops U K) (c : Cochain U K z) (closed : ∀ l γ, delta (z · γ) l = 0) :
    ∃ w, Cochain U K w ∧ w [] = 0 ∧ ∀ l γ, delta (w · γ) l = z l γ := by
  obtain ⟨o, -⟩ := Clique.exists_stair (P := P) (l := [0]) (by
    have := P.pos true; have := P.pos false; simp [Clique]; intro j _; nlinarith [show j < 0 by nlinarith]) nofun
  have stair {l} (q : Clique P l) : ∃ (γ : Stair P) (s : List ℤ), s.map γ.val = l := by cases l; exacts [⟨o, [], rfl⟩, q.exists_stair nofun]
  have : FiniteDimensional ℝ (flat P U) := .of_injective (LinearMap.proj o ∘ₗ (flat P U).subtype) fun _ _ => flat_ext o
  choose Z val using c.exists_lift h
  replace val (γ s) := val _ γ s rfl
  have equi (a) {l} (q : Clique P l) : Z (l.map (deck a)) = slide P U (-a) (Z l) := by
    obtain ⟨γ, s, rfl⟩ := stair q
    refine flat_ext (γ.shift a) ?_
    rw [γ.map_shift, val, c.shift, ← val]; exact congrArg _ (Stair.ext true (by simp [Stair.shift]))
  have mem {l k} (m : k ∈ carrier P l) : Z k ∈ bound P U K l := fun b δ j u ne => by
    obtain ⟨γ, s, rfl⟩ := stair m.1
    obtain rfl | ex := eq_or_ne s []
    · exact Set.mem_of_eq_of_mem (val δ []) ((c.mem (by simp)).straight rfl u)
    have out (i) (n : i ∈ s) : ¬ γ i b ≡ δ j b [ZMOD P b] := fun e => let ⟨w, n, d⟩ := m.2 _ (List.mem_map_of_mem n) b; ne w n (d.trans e)
    obtain ⟨ε, k, t, e, same⟩ := γ.exists_straight _ (out _ (List.head_mem ex))
    refine h.mem_of_modEq (Z _).2 u t (by rw [e]) ?_
    rw [← List.map_congr_left fun i n => same i (out i n), val]
    refine (c.mem fun m => ?_).straight rfl t
    obtain ⟨i, n, d⟩ := List.mem_map.1 m
    obtain ⟨a, rfl⟩ := exists_turns d
    exact out _ n (by rw [← same _ (out _ n), ε.period, e]; simp [Int.ModEq])
  obtain ⟨H, zero, map, supp, eq⟩ := exists_flow P
  obtain ⟨R, hR⟩ : ∃ R : Module.End ℝ (flat P U), ∀ φ, R φ = slide P U (-(P true * P false)) φ - φ := ⟨slide P U _ - 1, fun _ => rfl⟩
  have inj : Function.Injective R := (injective_iff_map_eq_zero R).2 fun φ e => Subtype.ext <| h.eq_zero φ.2 (mul_pos (P.pos true) (P.pos false)) fun γ => by
    rw [hR, sub_eq_zero] at e
    exact congr($(e.symm).1 _).trans (congrArg φ.1 (Stair.ext true (by simp [Stair.shift])))
  choose W hW using fun l => LinearMap.injective_iff_surjective.1 inj (ev Z (H l))
  have ok (l) : W l ∈ bound P U K l := by
    have := LinearMap.comap_eq_sup_ker_of_disjoint (p := bound P U K l) (f := R) fun φ m => hR φ ▸ sub_mem (fun b γ k s ne =>
      h.mem_of_modEq (γ := γ.shift _) φ.2 (by simpa [Stair.Straight, Stair.shift, add_right_comm _ _ (2 : ℤ)] using s) s
        (Int.modEq_of_dvd (by cases b <;> simp [Stair.shift])) (m b γ k s ne)) m
    rw [LinearMap.ker_eq_bot.2 inj, sup_bot_eq] at this
    rw [← this disjoint_bot_right, Submodule.mem_comap, hW]; exact ev_mem fun k m => mem (supp l k m)
  refine ⟨fun l γ => (W ((l.map ZMod.cast).map γ.val)).1 γ, ⟨fun {l k} ne => ⟨fun {b γ δ} f => ?_, fun {b γ j} e s => ?_⟩, fun l γ a => ?_⟩, ?_, fun l γ => ?_⟩
  · rw [List.map_congr_left (f := δ.val) (List.forall_mem_map.2 fun j m => f.same (by rw [ZMod.intCast_zmod_cast]; grind)), (W _).2 f]
  · subst e
    refine ok _ b γ j s (List.forall_mem_map.2 (List.forall_mem_map.2 fun i m d => ?_))
    obtain ⟨a, d⟩ := d.dvd
    have e : γ (i.cast + a * n) b = γ j b := by rw [γ.period]; linarith
    have := γ.step j b; have := γ.back j b; have := @γ.mono _ _ (j + 1) (i.cast + a * n) b; have := @γ.mono _ _ (i.cast + a * n) (j - 1) b
    obtain rfl : j = i.cast + a * n := by unfold Stair.Straight at s; omega
    simp [m] at ne
  · have this (l) : W (l.map (deck a)) = slide P U (-a) (W l) := inj <| by
      have this (φ) : R (slide P U (-a) φ) = slide P U (-a) (R φ) := by
        rw [hR, hR, map_sub, sub_left_inj]; exact flat_ext o (congrArg φ.1 (Stair.ext true fun _ => add_right_comm ..))
      rw [this, hW, hW, map, ev_move, map_ev]
      exact Finset.sum_congr rfl fun k m => by simp only [equi a (supp l k m).1]
    rw [← γ.map_shift, this]; exact congrArg (W _).1 (Stair.ext true (by simp [Stair.shift]))
  · have : W [] = 0 := inj (by simp [hW, zero])
    ext; simp [this]
  have {l} (q : Clique P l) : delta W l = Z l := inj <| by
    have e := congrArg (ev Z) (eq l q)
    have d : ev (delta Z) (H l) = 0 := ev_mem (V := ⊥) fun k m => by
      obtain ⟨γ, s, rfl⟩ := stair (supp l k m).1
      refine flat_ext γ ((map_delta (LinearMap.proj γ ∘ₗ (flat P U).subtype) ..).trans (.trans ?_ (closed (s.map Int.cast) γ)))
      simp [delta_map, val]
    simpa only [map_add, map_sub, ev_bd, d, zero_add, ev_gen, equi _ q, ← hR, map_delta, hW] using e
  have e := congrArg (LinearMap.proj γ ∘ₗ (flat P U).subtype) (this (γ.clique (l.map ZMod.cast)))
  rw [map_delta, delta_map, delta_map] at e
  exact e.trans ((val ..).trans (by simp [Function.comp_def]))

end SteinbergForms.Unitary.Flow
