import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.WidePolytopeMatching
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.PolytopeToPolarisation

noncomputable section
namespace FormsAsCovers.Summit.Transport.Seeds
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Grand Filter
open Grand.Limit (Divisors IsConvex)
open Model.Over (mul Kernels)
open Model (Matrices reach)

variable {P : Type} [Divisors P] {d n e J R : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {h f Z r ν a b g : Deg H} {M : Y.Mod H} {M' : Y'.Mod H}
  {w w' c q η m ω β t T v : ℝ}

theorem convex_congr (m : a ∈ (Y.all.rich H).nef) (e : a = b) : IsConvex b.1 := e ▸ m

theorem IsSlight.mono (k : IsSlight M r ν m ω) (l : ν - g ∈ (Y.all.rich H).nef) : IsSlight M r g m ω :=
  ⟨k.1, fun a b => k.2 a ⟨b.1, sub_add_sub_cancel ν g _ ▸ add_mem l b.2⟩⟩

variable [∀ a, IsLat Y.C (M.obj a)]

theorem reach_mul {s t} (m : s ∈ Y.all.sec ↑(b - a)) (n : t ∈ Y.all.sec ↑(g - b)) : reach M a b s + reach M b g t ≤ reach M a g (t * s) + Model.dim M b := by
  have := corank_map_le (mul M b g t).hom (mul M a b s).hom.range
  rw [← LinearMap.range_comp, ← ModuleCat.hom_comp, Tests.Filtration.act_of M m n] at this
  change reach M b g t - reach M a g (t * s) ≤ Model.dim M b - reach M a b s at this; linarith

theorem Keeps.slight (k : Keeps c M M') (am : IsAmple (Y.all.rich H) ν) (o : ∀ a, Dom (Y.all.rich H) r a → Model.Over.IsOver M a) (s : IsSlight M r (ν + ν) m ω) :
    IsSlight M' r ν m (3 * ω) := by
  have := k.space
  refine ⟨fun l => (k.dim _).trans_le (s.size l), ?_⟩
  rintro a _ g x l ⟨u, v⟩ rfl mem unit
  have one := (abs_le.1 (le_reach ((s.mono (g := ν) (by simpa using am.nef)).thin l ⟨u, v⟩ rfl (Y.exists_central u).choose_spec.1 (Y.exists_central u).choose_spec.2)).2.2).1
  obtain ⟨δ, pos, le⟩ := am
  have two := k.kernels (o a l) pos u (fun x m i => (le_reach (s.thin l ⟨add_mem u ((Y.all.rich H).nef.smul_mem pos.le H.2),
    by convert add_mem le v using 1; change _ = ν - δ • (convex P).polar H + _; abel⟩ rfl m i)).1) x mem unit
  rw [Model.Over.loss_eq (length_obj_ne_top_of_isLat M' _) (length_obj_ne_top_of_isLat M' _)]; linarith [k.dim a, k.dim (a + g)]

set_option maxHeartbeats 1000000 in
theorem defect_near (p : Polar X n e w h f Z) (am : IsAmple (Y.all.rich H) h) (z : Dom (Y.all.rich H) ((20 : ℝ)⁻¹ • h + f) Z) (small : 20 * w ≤ w') (w1 : w' ≤ 1) (wq : 12 ≤ w' * q)
    (ex : IsExact (Y.all.rich H) ((d + 4 : ℝ) • (50 : ℝ) • (h + q • f)) M) (slight : IsSlight M ((50 : ℝ) • (h + q • f)) (w' • (h + q • f)) m ω)
    (edge : ∀ a, Dom (Y.all.rich H) ((50 : ℝ) • (h + q • f)) a → Model.dim M a ≤ reach M a (a + Z) 1 + β) (l : 0 ≤ t ∧ t ≤ 1 ∧ 2 + t ≤ T ∧ T ≤ 5 ∧ 0 ≤ v ∧ 8 * v ≤ w')
    (s : Pairs M (-t • p.h₀ + -g) R) {ξ} (pow : ∀ l ≤ J, ξ ^ l ∈ Y.all.sec g) : defect (s.span ξ J (Y.all.sec ↑(h - (-t • p.h₀ + -g) - g)) h) ≤
      (d + 1) * defect (s.span ξ J (Y.all.sec (12 • f.1 + T • p.Q)) ((T - t + v) • p.h₀ + 12 • f)) + 2 * (ω + 7 * β) := by
  obtain ⟨⟨t0, t1, T2, T5, v0, v1⟩, h0, Z0, e0, w0⟩ := And.intro l p.nonneg
  have qq : w' * q ≤ q := mul_le_of_le_one_left (pos_of_mul_pos_right (a := w') (by linarith) (by linarith)).le w1
  have D {g} := dom (g := g) p Y am.nef z (q := q) (by linarith)
  have nef {x : ℝ} {g} (m : g ∈ (Y.all.rich H).nef) (z : 0 ≤ x := by linarith) := (Y.all.rich H).nef.smul_mem z m
  have fn : f ∈ (Y.all.rich H).nef := fibre_convex p
  have hn : p.h₀ ∈ (Y.all.rich H).nef := p.convex
  have σ := p.denominator
  obtain ⟨⟨ζ, u, b⟩, ζ', u', b'⟩ := And.intro ((p.compare.1.add p.compare.1).add (σ.add (σ.add (σ.add (σ.add σ)))) Y) (p.compare.2.add p.compare.2 Y)
  obtain ⟨γ, eγ⟩ : ∃ γ : Deg H, (9 * w) • h + v • p.h₀ + (9 : ℝ) • f = γ := ⟨_, rfl⟩
  have thin := narrow p Y am.nef (w' := w') (q := q) _ _ _ eγ (by and_intros <;> linarith)
  have mem : ζ' * ζ ∈ Y.all.sec γ := one_mul (ζ' * ζ) ▸ (b'.mul b).mem thin.1 (fun x => by
    have := mul_nonneg v0 (above_nonneg p x); have := e0 x; rw [← eγ]; dsimp at *; linarith) (Y.all.one le_rfl)
  have up (k : ℕ) : ζ' * ζ ∈ Y.all.sec ↑(γ + k • Z) := Y.sec_le (le_add_of_nonneg_right (nsmul_nonneg Z0 k)) mem
  have ker (k : ℕ) (l : k ≤ 7) : Model.dim M h - reach M h (h + (γ + k • Z)) (ζ' * ζ) ≤ ω + k * β := by
    induction k with
    | zero => simpa [add_comm] using (le_reach (slight.thin (a := h) (D 1 0 0 0 (by module) (by and_intros <;> linarith)) thin rfl mem (u'.mul u))).1
    | succ k ih =>
      have : (k : ℝ) + 1 ≤ 7 := mod_cast l
      have one := edge (h + (γ + k • Z)) (D (1 + 9 * w) v k 9 (by rw [← eγ]; module) (by and_intros <;> linarith [k.cast_nonneg (α := ℝ)]))
      have two := reach_mul (M := M) (a := h) (b := h + (γ + k • Z)) (g := h + (γ + k • Z) + Z) (sec_congr (up k)) (sec_congr (Y.all.one Z0))
      rw [one_mul] at two
      rw [succ_nsmul, ← add_assoc γ, ← add_assoc h]; push_cast; linarith [ih (by omega)]
  subst eγ
  refine (s.defect_le (g₁ := (T - 2 - t) • p.h₀ + (1 - 7 * w) • h - 5 • Z + 5 • f) (g₂ := h) (g₃ := h + 2 • p.h₀) pow ex
    ⟨?_, D (1 - 7 * w) (T - 2 - t) (-5) 5 (by module) (by and_intros <;> linarith)⟩ ⟨am, D 1 0 0 0 (by module) (by and_intros <;> linarith)⟩
    ⟨am.add (nsmul_mem hn 2), D 1 2 0 0 (by module) (by and_intros <;> linarith)⟩ (D 0 (T - t + v) 0 12 (by module) (by and_intros <;> linarith))
    (D (1 + 9 * w) v 7 9 (by module) (by and_intros <;> linarith)) b b' ?_ (fun x => ?_) (fun x => ?_) ?_ ?_ (fun x => ?_) (up 7)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ker 7 le_rfl) zero_le_two))
  · convert ((am.smul (x := 3 / 4 - 7 * w) (by linarith)).add (nef (x := 5) z.2)).add (nef (x := T - 2 - t) hn) using 1; module
  · exact Divisors.add_mem ((convex P).Convex.nsmul_mem (fibre_convex p) 12) (Divisors.smul_mem (by linarith) (hull_comp p ▸ X.isConvex (isPolytope_hull p)))
  · have a := mul_le_mul_of_nonneg_left (p.ge x) (by linarith : 0 ≤ T)
    have b := mul_le_mul_of_nonneg_right T5 (add_nonneg (Z0 x) (e0 x))
    simp at a ⊢; linarith [p.near.1 x]
  · simp; linarith [mul_le_mul_of_nonneg_left (p.le x) (by linarith : 0 ≤ T), mul_nonneg v0 (above_nonneg p x)]
  · rw [add_sub_cancel_right]; exact add_mem (nef (x := T - t + v) hn) (nsmul_mem fn 12)
  · exact convex_congr (add_mem (nef (x := 29 / 10 + 2 * w) am.nef) (nef (x := 2) z.1)) (by module)
  · have := p.near.2 x; simp at this ⊢; linarith

variable (M) in
structure IsGraph (s : Pairs M (a + -g) R) (ξ : Y.Ring) (J : ℕ) (b : Deg H) (η : ℝ) : Prop where
  pow : ∀ l ≤ J, ξ ^ l ∈ Y.all.sec g
  fills : s.Fills η
  graph : defect (s.span ξ J (Y.all.sec ↑(b - (a + -g) - g)) b) ≤ η

set_option maxHeartbeats 1000000 in
theorem exists_graph [IsHard (lin X.k)] (c1 : 1 ≤ c) (pos : 0 < η) (small : η ≤ 1 / 4) :
    ∃ θ > 0, ∀ n e, (∀ m, ∃ g, HasLimits X n c (HasRays (e + 1) m ·.variety g)) →
      ∃ C k : ℕ, ∀ ⦃H : (convex P).Convex⦄, X.IsBig H → ∀ ℓ ≥ 2, ∃ R ≤ 2 ^ ℓ ^ C, k ≤ 2 ^ ℓ ^ C ∧ ∀ ⦃Y : X.Over⦄ ⦃w⦄ ⦃h f Z : Deg H⦄ (p : Polar X n e w h f Z),
      40 * w ≤ (2 ^ ℓ)⁻¹ → IsAmple (Y.all.rich H) h → Dom (Y.all.rich H) ((20 : ℝ)⁻¹ • h + f) Z → ∀ J ≥ R, ∀ q : ℝ, (2 ^ ℓ ^ C * J : ℕ) ≤ q →
      letI r := (50 : ℝ) • (h + q • f); ∀ ⦃N⦄ (A : Matrices Y.all Y.C N), (∀ a b s i j, Lies roomᶜ (A.act a b s i j)) →
      (∀ a, Dom (Y.all.rich H) (c • (d + 4 : ℝ) • r) a → IsOdd A a) → Model.Over.AreUniformlyThick tripleUltrafilter.toFilter (fun _ => A.module) →
      IsExact (Y.all.rich H) (c • (d + 4 : ℝ) • r) A.module → ∀ m > 0, IsSlight A.module r ((2 ^ ℓ : ℝ)⁻¹ • (h + q • f)) m (θ * m) →
      (∀ a, Dom (Y.all.rich H) r a → Model.dim A.module a ≤ reach A.module a (a + Z) 1 + η * m) →
        ∃ (Y' : X.Over) (M : Y'.Mod H) (_ : ∀ a, IsLat Y'.C (M.obj a)), Keeps c A.module M ∧ IsSlight M r (2 • (J * k) • f) m (3 * (η * m)) ∧
          ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ s : Pairs M (-t • p.h₀ + -((J * k) • f)) R, IsGraph M s (scalar Y' (k • p.φ)) J h (360 * (d + 1) * (η * m)) := by
  obtain ⟨ε, ε0, εη, σ, σ0, i, moves⟩ := exists_onMoves X pos
  refine ⟨ε * η / 2, by positivity, fun n e lim => ?_⟩
  obtain ⟨g, lim⟩ := lim i
  obtain ⟨C, moves⟩ := moves g
  have large {x : ℝ} (p : 0 < x) (y : ℝ) : ∃ k : ℕ, y ≤ x * k := ((tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop y).exists
  obtain ⟨⟨A, hA⟩, ⟨k, hk⟩, B, hB⟩ := And.intro (large (x := ε * η / 2) (by positivity) 10) (And.intro (large σ0 13) (large (pow_pos pos 3) 1))
  let a := 4 * (e * d + 2) * (4 * (A + 4))
  let b := 1 + 12 * (A + 4) + (A + 2) * k
  let L (ℓ : ℕ) := B * ((e + 1) * (a + ℓ) + 1) ^ 2 + 2
  obtain ⟨E, bound⟩ : Rate.Match.Poly fun ℓ => L ℓ ^ C + (b + ℓ + 1) + k := by unfold L; fun_prop
  refine ⟨E, k, fun H big ℓ two => ?_⟩
  replace bound : L ℓ ^ C + (b + ℓ + 1) + k ≤ ℓ ^ E := bound ℓ two
  refine ⟨2 ^ L ℓ ^ C, Nat.pow_le_pow_right two_pos (by omega), le_trans (by omega) Nat.lt_two_pow_self.le, ?_⟩
  intro Y w h f Z p hw am z J hJ q hq N R off odd thick ex m m0 slight edge
  have J1 : (1 : ℝ) ≤ J := mod_cast Nat.one_le_two_pow.trans hJ
  obtain ⟨w', ew⟩ : ∃ w' : ℝ, (2 ^ ℓ)⁻¹ / 2 = w' := ⟨_, rfl⟩
  have w0 : 0 < w' := ew ▸ by positivity
  have w1 : w' ≤ 1 := by linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (n := ℓ) (one_le_two (α := ℝ)))]
  have q0 : 0 ≤ q := le_trans (by positivity) hq
  have wq : (b * J : ℝ) ≤ w' * q := by
    grw [← hq, ← Nat.pow_le_pow_right two_pos (show b + ℓ + 1 ≤ ℓ ^ E by omega), pow_succ, pow_add, ← b.lt_two_pow_self, ← ew]; push_cast; field_simp; rfl
  simp only [b] at wq; push_cast at wq
  have p₁ : (0 : ℝ) ≤ A * (J - 1) := mul_nonneg A.cast_nonneg (sub_nonneg.2 J1)
  have p₂ : (0 : ℝ) ≤ A ∧ (0 : ℝ) ≤ k * J ∧ (0 : ℝ) ≤ A * k * J := by and_intros <;> positivity
  have am' := am.add ((Y.all.rich H).nef.smul_mem q0 (x := f) (fibre_convex p))
  have odd' a (l : Dom (Y.all.rich H) ((50 : ℝ) • (h + q • f)) a) := odd a <| by
    simp only [smul_smul]; exact l.of_le am'.nef (by nlinarith [d.cast_nonneg (α := ℝ)])
  rw [← add_halves (2 ^ ℓ : ℝ)⁻¹, ew, add_smul] at slight
  obtain ⟨Y', M, _, keeps, t, T, v, l, s, fills, graph⟩ := exists_far (I := 4 * (A + 4) * 2 ^ ℓ) (k := k) (ports := 2 ^ L ℓ ^ C) (ℓ := L ℓ) (J := J) off m0 p am.nef z big lim
    ⟨Nat.le_self_pow (by positivity) 2, pos, small, ⟨εη, by linarith⟩, hA, a + ℓ, by rw [← mul_assoc, ← mul_assoc, pow_add]; gcongr ?_ * _; exact a.lt_two_pow_self,
      (le_mul_of_one_le_left (by positivity) hB).trans (by rw [mul_assoc]; gcongr; simp [L])⟩ (by positivity)
    (fun _ c r _ u => moves Y c r (edges_poly p (by positivity)) (slim_poly_of_isCompanion p c (by positivity) hk) u _ (by simp [L]) J hJ) w1
    (by rw [← ew]; push_cast; field_simp; norm_num) (by linarith) thick odd' (slight.mono (by simpa using (am'.smul w0).nef))
  replace slight : IsSlight M _ _ m (3 * (η * m)) := keeps.slight (am'.smul w0) (fun a l => Model.Over.isOver_module (odd' a l).1)
    ⟨slight.1, fun a b c d e => (slight.2 a b c d e).trans (by gcongr; nlinarith)⟩
  have pow l (le : l ≤ J) : scalar Y' (k • p.φ) ^ l ∈ Y'.all.sec ↑((J * k) • f) := scalar_nsmul Y' l ▸ scalar_mem Y' fun x => by
    simp only [smul_smul, map_nsmul]
    exact (nsmul_le_nsmul_right ((le_max_right ..).trans (p.fibre x).ge) _).trans (nsmul_le_nsmul_left (fibre_nonneg p x) (by gcongr))
  have ηm := mul_pos pos m0
  have := mul_nonneg d.cast_nonneg ηm.le
  refine ⟨Y', M, ‹_›, keeps, slight.mono (narrow p Y' am.nef 0 0 (2 * J * k) (by module) (by and_intros <;> linarith)).2, t, ⟨l.1, l.2.1⟩, s, pow, fun c => (fills c).trans (by linarith), ?_⟩
  grw [defect_near (Y := Y') (q := q) (w' := w') p am z (by linarith) w1 (by linarith) (keeps.exact ((am'.smul (by simp)).smul (by positivity)) (fun a l => Model.Over.isOver_module (odd a l).1) ex) slight
    (fun a l => by rw [keeps.dim, keeps.reach (le_add_of_nonneg_right p.nonneg.2.1)]; exact edge a l) l s pow, graph]
  linarith

end FormsAsCovers.Summit.Transport.Seeds
