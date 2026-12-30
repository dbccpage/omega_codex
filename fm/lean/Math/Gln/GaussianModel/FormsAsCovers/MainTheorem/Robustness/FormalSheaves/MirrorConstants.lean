import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.ProductFrames

namespace FormsAsCovers.Blur.ModuleRanks.Models

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K F F' : Type} [OpField K] [OpField F] [OpField F'] [Consts K F] [Consts K F'] {ν ν' : ℝ} {d : ℕ} {τ τ' : ℚ} {X : Tower K F late Unit d} {B B' : Base K F F F'}
  [Serves K F] [Serves K F'] [NeZero d] {𝓡 𝓡' : Graded ℚ (UltraPower F late)} {π π' : ℚ → ℚ → UltraPower F late → UltraPower K late}

set_option maxHeartbeats 1600000 in
theorem Comes.fine_mirror {𝓢 : Graded (ℚ × ℚ) (UltraPower F' late)} {Φ Φ' 𝔞} (h : Comes X B Prod.fst ν τ 𝓢 Φ) (h' : Comes X B' Prod.snd ν' τ' 𝓢 Φ') (plain : B.Plain)
    (plain' : B'.Plain) (ey : B'.y = B.x) (ex : B'.x = B.y) (k : Comes X (.self K F) id ν' τ' 𝓡 π) (k' : Comes X (.self K F) id ν τ 𝓡' π')
    (m : ∀ a b, ∀ f ∈ 𝓢.sec (b - a), Φ a b f ∈ 𝓡.sec (b.2 - a.2) ∧ Φ' a b f ∈ 𝓡'.sec (b.1 - a.1)) (sub : 𝔞 ⊆ 𝓢.all) (count : 𝔞.Countable)
    (sends : ∀ a b, ∀ f ∈ 𝓢.sec (b - a), Sends X B f a b) {κ : Type} [Countable κ] (z₀ : κ → UltraPower K late) :
    ∃ u : ℚ × ℚ → (UltraPower K late)ˣ, (∀ a, Lies (range fun s => even (even s))ᶜ (u a).1) ∧
      (∀ i T S, Lies (even '' (even '' S) ∪ range odd) (z₀ i) → ∃ z, Lies (even '' (even '' S ∪ range odd)) z ∧ ∀ t, u (t, T) * z₀ i = z * u (t, T)) ∧
      ∀ ⦃a b f⦄, (b - a, f) ∈ 𝔞 → a ≤ (τ, τ') → b ≤ (τ, τ') → u b * π a.2 b.2 (Φ a b f) = π' a.1 b.1 (Φ' a b f) * u a := by
  let I := {n : (ℚ × ℚ) × (ℚ × ℚ) × 𝔞 // n.2.2.1.2 ∈ 𝓢.sec (n.2.1 - n.1) ∧ n.1 ≤ (τ, τ') ∧ n.2.1 ≤ (τ, τ')}
  have := count.to_subtype
  obtain ⟨j, ⟨good, P, e, x, g⟩, all⟩ := (((eventually_good X B h.pos).and h.frames).and
    (eventually_countable_forall.2 fun n : I => (sends _ _ _ n.2.1).eventually plain h.pos k.pos)).exists
  obtain ⟨i, ⟨⟨self, Q, e', x', g'⟩, good', Q', _, y, gy⟩, all⟩ := ((((eventually_good X (.self K F) k.pos).and k.frames).and ((eventually_good X B' k.pos).and h'.frames)).and
    (eventually_countable_forall.2 all)).exists
  choose ξ joint using fun n => all n x x' n.2.2.1 n.2.2.2
  obtain ⟨T, c, lies⟩ := exists_lies ξ
  obtain ⟨j', ⟨self', P', _, z, gz⟩, u, θ, off, apart, l, x''⟩ := (((eventually_good X (.self K F) h.pos).and k'.frames).and
    (good.isLate.transfer h.pos x (c.preimage (odd.injective.comp even.injective)))).exists
  obtain ⟨c₁, change₁⟩ := good'.change y self x'
  obtain ⟨c₂, change₂⟩ := self'.change x'' self' z
  have out (s) : odd s ∉ range fun s => even (even s) := fun ⟨_, e⟩ => even_ne_odd _ _ e
  let σ := exists_regroup.choose⁻¹ * exists_flip.choose * exists_regroup.choose
  have sites (s) : σ (even (even s)) = even (even s) ∧ σ (odd s) = even (odd s) := by
    simp only [σ, Equiv.Perm.mul_apply, exists_regroup.choose_spec.1, exists_flip.choose_spec.1, exists_regroup.choose_spec.2.1, exists_flip.choose_spec.2.1, Equiv.Perm.inv_eq_iff_eq, and_self]
  obtain ⟨w, on, swap⟩ := exists_swap_off (S := range fun s => even (even s)) (g := exists_regroup.choose⁻¹ * exists_flip.choose * exists_regroup.choose)
    (fun c => not_countable_univ ((c.preimage odd.injective).mono fun s _ => out s)) (forall_mem_range.2 (sites · |>.1)) (Sum.elim (exists_regroup.choose⁻¹ • ξ ·) z₀)
  refine ⟨fun a => (c₂ a.1).map od.toMonoidHom * (c₁ a.2)⁻¹.map (ev.comp od).toMonoidHom * w, fun a => (lying _ _).mul_mem ((lying _ _).mul_mem
    ((lies_move odd (Nominal.lies (c₂ a.1).1)).mono (image_subset_iff.2 fun s _ => out s)) ((lies_move even (lies_move odd (Nominal.lies (c₁ a.2)⁻¹.1))).mono ?_)) on, fun i T S l => ?_, fun a b f mem la lb => ?_⟩
  · rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩ ⟨_, e⟩; exact even_ne_odd _ _ (even.injective e)
  · have pad (c : UltraPower K late) : Lies (even '' (even '' S ∪ range odd)) (ev (od c)) := lies_move even ((lies_range_odd_oddEmbedding c).mono subset_union_right)
    have key : Lies (even '' (even '' S ∪ range odd)) (ev (od (c₁ T)⁻¹.1) * σ • z₀ i * ev (od (c₁ T).1)) := (lying _ _).mul_mem ((lying _ _).mul_mem (pad _) ((l.image σ).mono <| by
      rintro _ ⟨_, ⟨_, ⟨s, m, rfl⟩, rfl⟩ | ⟨s, rfl⟩, rfl⟩
      exacts [⟨_, .inl ⟨s, m, rfl⟩, (sites s).1.symm⟩, ⟨_, .inr ⟨s, rfl⟩, (sites s).2.symm⟩])) (pad _)
    refine ⟨_, key, fun t => ?_⟩
    change od (c₂ t).1 * ev (od (c₁ T)⁻¹.1) * w * _ = _ * (od (c₂ t).1 * ev (od (c₁ T)⁻¹.1) * w)
    rw [mul_assoc (od _) _ w.1, (key.apart (lies_range_odd_oddEmbedding (c₂ t).1) (disjoint_left.2 (by rintro _ ⟨s, -, rfl⟩; simp))).comm.left_comm]
    simp only [mul_assoc]
    rw [← mul_assoc (ev (od (c₁ T).1)), ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, one_mul]; exact congrArg (fun x => _ * (_ * x)) (swap (.inr i))
  let n : I := ⟨(a, b, ⟨_, mem⟩), sub mem, la, lb⟩
  have later : Joint B' (level X ν' i) (level X ν j') Q e' (fun t m => θ m * (u m * P t m)) e a.swap b.swap f (exists_flip.choose • ξ n) := Carries.flip (by
    simpa only [ex, ey, map_mul, mul_assoc] using! Carries.tensor (joint n) (u := fun m => ev (B.y (u m))) (ω' := fun m => level X ν' i m * level X ν j' m)
      ((x _ la.1).share.mp <| (x' _ la.2).share.mono fun m s t => by rw [norm_even_mul_odd, B.y.rank_map, B.x.rank_map]; exact mul_le_mul t s (norm_nonneg _) ((norm_nonneg _).trans t))
      (fun m => by constructor <;> exact (apart_move (B.y.apart (B.y.apart (apart _ m).symm).symm) _).mul (apart_even_odd₂ ..).symm)
      ⟨T, lies.apply n, lies_pi.2 fun m => (lies_move odd (lies_move even (B.y.lies_iff.2 (off.apply m)))).mono (by rintro _ ⟨_, ⟨s, k, rfl⟩, rfl⟩; exact k)⟩
      (l.mp <| (self.fine 1 one_pos).mono fun m p l => by rw [norm_hom, B.y.rank_map]; nlinarith [p.1]) fun m => ev (B.y (θ m)))
  have two := (good'.factor plain' x' x'' self'.fine (a := a.swap) (b := b.swap) la.symm lb.symm (change₁ la.2 lb.2 (gy (sub mem) la.2 lb.2)) later).sandwich
    (od (c₁ b.2)⁻¹.1) (od (c₁ a.2).1)
  have same (c) : UltraPower.map late (emb K F) (od c) = B'.odd c := plain'.k ▸ map_oddEmbedding ..
  have simple (c) : (Base.self K F).odd c = od c := by simp [Base.odd]
  dsimp only [Prod.swap] at two
  rw [same, same, ← mul_assoc, ← mul_assoc, ← map_mul, mul_assoc, ← map_mul, Units.inv_mul, Units.inv_mul, map_one, one_mul, mul_one] at two
  rw [self'.unique z (gz (m a b f (sub mem)).2 la.1 lb.1) (change₂ la.1 lb.1 two) la.1 lb.1,
    self.unique x' (g' (m a b f (sub mem)).1 la.2 lb.2) (good.factor plain x x' self.fine la lb (g (sub mem) la.1 lb.1) (joint n)) la.2 lb.2]
  replace swap := swap (.inl n)
  simp only [Sum.elim_inl, mul_smul, smul_inv_smul] at swap
  have cancel (φ : UltraPower K late →+* UltraPower K late) (c : (UltraPower K late)ˣ) (s) : φ c⁻¹.1 * (φ c * s) = s ∧ φ c * (φ c⁻¹.1 * s) = s := by simp [← mul_assoc, ← map_mul]
  change od (c₂ b.1).1 * ev (od (c₁ b.2)⁻¹.1) * w * _ = _ * (od (c₂ a.1).1 * ev (od (c₁ a.2)⁻¹.1) * w)
  simp only [id, simple, mul_assoc, swap, (cancel od _ _).1, show ∀ s, ev (od (c₁ a.2).1) * (ev (od (c₁ a.2)⁻¹.1) * s) = s from fun s => (cancel (ev.comp od) _ s).2]

end FormsAsCovers.Blur.ModuleRanks.Models
