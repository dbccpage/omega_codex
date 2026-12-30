import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Decision.RowConsequences
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.BetweenRays

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Finset Summit.Prime Summit.Prime.Strong Summit.Prime.Pairs
open Robustness.Link (kos gauge_le)
open Robustness.Covers (Cvx)

variable {P ι J V : Type} [Grand.Limit.Divisors P] {d n : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange X.self}
  {χ : Change X.self.C X.self.Fn 𝕋.base.C 𝕋.base.Fn} {η m : ℝ} (w : Wish X H J) {a : Deg H}

noncomputable def Wish.base (a : Deg H) : Deg H := Classical.epsilon fun b => b ∈ w.rows ∧ a - b ∈ w.poles

variable {w} in
theorem Wish.base_mem (m : a ∈ w.all) : w.base a ∈ w.rows ∧ a - w.base a ∈ w.poles :=
  Classical.epsilon_spec (p := fun b => b ∈ w.rows ∧ a - b ∈ w.poles) (by obtain ⟨b, i, o, j, rfl⟩ := m; exact ⟨b, i, by simpa⟩)

noncomputable abbrev Wish.words (a : Deg H) := Pairs.words X.self (w.base a) (a - w.base a)

variable {w} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000 in
theorem facts_of_spread {T T' : ι → Leaf H 𝕋 χ} {𝒯 : ι → Set (Deg H)} {𝓞} {h u : ι → Deg H} {ε : ι → ENNReal} {side x y R} {v : V → ι → 𝕋.base.C} (r : ∀ l, (T l).Row (x l) (y l) 0)
    (e : ∀ l, Shift (T l) (T' l) (u l)) (late : ∀ l, ∀ t ∈ 𝒯 l, Weak.ample H (t - u l)) (rel : Relates side x y v R η)
    (pure : ∀ l, (T l).IsTorsionReduced (𝒯 l) 𝓞 (h l) (n + 1) (ε l)) (sum : ∑ l, ε l ≤ .ofReal η) (pos : 0 ≤ η ∧ 0 ≤ m) (am : ∀ l, Weak.ample H (h l)) (poles : ∀ o ∈ w.poles, o ∈ 𝓞 ∧ Cvx o)
    (inner : ∀ a, a ∈ w.rows ∨ a ∈ w.steps → Weak.ample H a ∧ ∀ l, Cvx (n • h l - (a + u l)) ∧ Weak.ample H (u l - d • a)) (one : ∃ j, ∀ l, v j l = (r l).p)
    (rows : ∀ a ∈ w.all, AreSpelt n h u v r (w.base a) (a - w.base a) (w.words a))
    (letters : ∀ i, letI s := w.letter i; AreSpelt n h u v r (w.base s.2.1) (s.2.1 - w.base s.2.1) (Sum.elim (w.words s.2.1) (s.2.2 * w.words s.1 ·)))
    (sound : ∀ i, letI s := w.letter i; (s.1 ∈ w.all ∧ s.2.1 ∈ w.all) ∧ s.2.2 ∈ X.self.all.sec ↑(s.2.1 - s.1))
    (size : ∑ l, Rk ((T l).Y.row ((n + 1) • h l)) ((T l).X.row _) ≤ .ofReal m) :
    Facts w (toHalf (fun l => (T' l).clean ((· + u l) ⁻¹' 𝒯 l)) side) (fun a => Pairs.moved 𝒯 side R r e a (w.words a)) ((d + 1) * m + η) ((2 * (d + 3) ^ 4 : ℕ) * η) := by
  obtain ⟨η0, m0⟩ := pos
  have part j (f : ι → ENNReal) : ∑ l : {l // side l = j}, f l ≤ ∑ l, f l := le_self_add.trans_eq (Fintype.sum_subtype_add_sum_subtype (side · = j) f)
  have cast : ENNReal.ofReal ((2 * (d + 3) ^ 4 : ℕ) * η) = (2 * (d + 3) ^ 4 : ℕ) * .ofReal η := by rw [ENNReal.ofReal_mul' η0, ENNReal.ofReal_natCast]
  have div {u} (m : u ∈ w.steps) := divides_at (𝕐 := X.self) (Weak.isConvex_of_ample (inner u (.inr m)).1)
  have flaws {z a} (m : z ∈ w.steps) (i : a ∈ w.rows) :
      ∑ l, kos Rk ((T' l).Y.mod ((T' l).torsion ((· + u l) ⁻¹' 𝒯 l))) (X.self.all.cen z <| axesAt X.self z ·) z a ≤ .ofReal ((2 * (d + 3) ^ 4 : ℕ) * η) :=
    (sum_le_sum fun l _ => (((e l).clean (late l)).koszul_length_twist_le (Weak.isConvex_of_ample (inner a (.inl i)).1) (Weak.isConvex_of_ample (inner z (.inr m)).1) _).trans <|
      (pure l).calm ((Weak.ample H).add (inner a (.inl i)).1 (e l).cv) (((inner a (.inl i)).2 l).1.add (Weak.isConvex_of_ample (am l))).congr (inner z (.inr m)).1
        ((((inner z (.inr m)).2 l).1.add (Weak.isConvex_of_ample (am l))).add (e l).cv).congr (div m)).trans (sum.trans (cast ▸ le_mul_of_one_le_left' (Nat.one_le_cast.2 (Nat.succ_le_of_lt (by positivity)))))
  refine ⟨fun j _ => toHalf_onto _ side j, fun u m => ⟨_, (div m).1, fun j a i => (kos_pi _ fun _ => Tests.Filtration.of_mem ..).trans ((part j _).trans (flaws m i))⟩, fun j a i => ?_,
    fun G z m a i => ?_, fun a m => ?_, fun i => ?_⟩
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_of_eq_of_le (.trans (by rw [Submodule.pi_top, Submodule.pi_univ_bot])
      (Rk.pi (fun l : {l // side l = j} => (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (((T' l).Y.mod ((T' l).torsion ((· + u l) ⁻¹' 𝒯 l))).obj a))) fun _ => ⊥)) ((sum_le_sum fun ⟨l, _⟩ _ => ?_).trans
        ((part j fun l => (d + 1 : ℕ) * Rk ((T l).Y.row ((n + 1) • h l)) ((T l).X.row _) + ε l).trans ?_)))
    · obtain ⟨p, q⟩ := inner a (.inl i)
      refine (((e l).clean (late l)).size (Weak.isConvex_of_ample p)).trans ?_
      replace p := (Weak.ample H).add p (e l).cv; replace q := (q l).1; generalize a + u l = a at p q
      have step : Weak.ample H ((n + 1) • h l - a) := (by module : h l + (n • h l - a) = (n + 1) • h l - a) ▸ (Weak.ample H).add (am l) q
      have div := divides_at (𝕐 := X.self) (Weak.isConvex_of_ample step)
      have := (socle_le div.1).2.trans ((pure l).calm p (Weak.isConvex_of_ample step) step (Cvx.of (Weak.isConvex_of_ample p)).congr div)
      rw [add_sub_cancel] at this
      exact (Rk.triangle ..).trans (add_le_add (rk_iInf (U' := ⊥) _ fun _ => (Rk.mono_left le_top).trans ((Rk.top_bot_subtype _).trans_le ((Rk.map_left ..).trans_le
        (Rk.anti_right (((T l).le_torsion _ _).trans (Submodule.ker_mkQ _).ge))))) this)
    grw [sum_add_distrib, ← mul_sum, size, sum, ENNReal.ofReal_add (by positivity) η0, ENNReal.ofReal_mul' m0]; norm_cast
  · have same b : Rk ⊤ ((Products.GradedSubmodules.map (toHalf (fun l => (T' l).clean ((· + u l) ⁻¹' 𝒯 l)) (fun _ => true) true) G).1 b) =
        Rk ⊤ (G.1 b ⊔ ((toHalf (fun l => (T' l).clean ((· + u l) ⁻¹' 𝒯 l)) side true).app b).hom.ker ⊓ ((toHalf (fun l => (T' l).clean ((· + u l) ⁻¹' 𝒯 l)) side false).app b).hom.ker) := by
      change Rk _ (Submodule.map _ _) = _
      rw [← LinearMap.range_eq_top.2 (toHalf_onto (fun l => (T' l).clean ((· + u l) ⁻¹' 𝒯 l)) (fun _ => true) true), ← Submodule.map_top, Rk.map_left, Submodule.comap_map_eq]
      refine congrArg (Rk ⊤ <| G.1 b ⊔ ·) (Submodule.ext fun v => ?_)
      rw [Submodule.mem_inf, Pairs.mem_ker, Pairs.mem_ker, Pairs.mem_ker, ← forall_and]
      exact forall_congr' fun l => by cases side l <;> simp
    beta_reduce; rw [← same, ← same]
    exact (fills_le (x := (X.self.all.cen z <| axesAt X.self z ·)) _).trans (add_le_add ((kos_pi _ fun _ => Tests.Filtration.of_mem ..).trans
      (le_self_add.trans ((Fintype.sum_subtype_add_sum_subtype (fun _ : ι => true = true) _).trans_le (flaws m i)))) le_rfl)
  · obtain ⟨p, q⟩ := Wish.base_mem m
    have := ties_top_moved_words r e rel pure late sum (inner _ (.inl p)).1 (fun l => ⟨am l, (inner _ (.inl p)).2 l⟩) (poles _ q) one (rows a m)
    rw [add_sub_cancel] at this
    exact this.mono (by rw [cast]; gcongr; omega)
  obtain ⟨⟨p, q⟩, a, b⟩ := And.intro (Wish.base_mem (sound i).1.2) (Wish.base_mem (sound i).1.1)
  have := exact_moved r e rel pure late sum (inner _ (.inl p)).1 (fun l => ⟨am l, (inner _ (.inl p)).2 l⟩) (poles _ q) one ⟨Weak.isConvex_of_ample (inner _ (.inl a)).1, (poles _ b).2⟩
    (by rw [add_sub_cancel, add_sub_cancel]; exact (sound i).2) (letters i)
  rw [add_sub_cancel, add_sub_cancel, ← cast] at this
  exact this

end FormsAsCovers.Summit.Robustness.Compare
