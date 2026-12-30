import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ExactFunctor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.UniformBound

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves NumberField Filter Finset Fibres
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (Inside IsFinite Small on)
open MvPolynomial (supported)
variable {P : Type} [Divisors P] {Ω : Set P} {Z D H : P → ℝ}

theorem exists_inside {p : Sheaves Ω → Prop} {q : Submodule ℝ (P → ℝ) → Prop} (hy : ∀ᶠ T in (space Ω).rich, p T) (hz : ∀ᶠ V in spaces P, q V) (cH : IsConvex H) :
    ∀ᶠ S in (whole P).rich, ∀ ⦃Q C⦄, IsFinite (whole P) S Ω Q C → ∀ R > (0 : ℝ), R • S.H - H ∈ S.Nef →
      ∃ (V : Submodule ℝ (P → ℝ)) (T : Sheaves Ω) (ι : T.Ob → S.Ob), Inside (S := S) (T := T) Q V ι ∧ T.C = C ∧ (2 * R) • T.H - on Ω H ∈ T.Nef ∧ p T ∧ q V := by
  obtain ⟨t, sub, few, hy⟩ := Tests.Space.exists_countable_of_eventually_rich (Q := p) hy
  obtain ⟨s, div, count, hz⟩ : ∃ s ⊆ ((whole P).Div : Set (P → ℝ)), s.Countable ∧ ∀ V : Submodule ℝ _, s ⊆ V → q V := by
    obtain ⟨S, a, b, c⟩ := mem_countableGenerate_iff.1 hz
    choose! f m e using a
    exact ⟨f '' S, Set.image_subset_iff.2 m, b.image f, fun V l => c fun A k => e k ▸ l ⟨A, k, rfl⟩⟩
  choose! f cf ef using fun v (m : v ∈ t) => sub m
  obtain ⟨G, cG, dom⟩ := Tests.exists_dominates (few.image f) (Set.forall_mem_image.2 cf)
  choose! c pos dom using dom
  let A := insert G (insert H (f '' t))
  have cA : A.Countable := ((few.image f).insert _).insert _
  have all : ∀ v ∈ A, IsConvex v := Set.forall_mem_insert.2 ⟨cG, Set.forall_mem_insert.2 ⟨cH, Set.forall_mem_image.2 cf⟩⟩
  obtain ⟨W, dW, cW, le, tame⟩ := Infinity.True.Finite.exists_tame Ω (count.union cA) (Set.union_subset div fun v m => mem_div (Y := whole P) (all v m))
  replace le := le.trans (Submodule.subset_span (R := ℝ))
  filter_upwards [(eventually_countable_ball cW).2 fun _ m => eventually_div (Y := whole P) (dW m), (eventually_countable_ball cA).2 fun v m => (whole P).eventually_nef (all v m),
    (eventually_countable_ball (few.image f)).2 fun v m => (whole P).eventually_nef (dom v m), eventually_absorbs (Y := whole P) cG]
    with S inS nef dom ⟨R', one, big⟩ Q C fin R pR big'
  have nG := S.Nef.smul_mem (r := (2 * R')⁻¹) (by positivity) (nef G (.inl rfl))
  have nH := S.Nef.smul_mem (r := (2 * R)⁻¹) (by positivity) (nef H (.inr (.inl rfl)))
  have mG := Submodule.smul_mem _ (2 * R')⁻¹ (le (.inr (.inl rfl)))
  let m : Small (whole P) S Ω Q C := ⟨_, _, fin, Submodule.span_le.2 dW, tame, Submodule.span_le.2 inS,
    add_mem mG (Submodule.smul_mem _ _ (le (.inr (.inr (.inl rfl))))), add_mem nG nH, by
      convert add_mem (S.Nef.smul_mem (r := (2 * R')⁻¹) (by positivity) big) (S.Nef.smul_mem (r := (2 * R)⁻¹) (by positivity) big') using 1
      match_scalars <;> field_simp; norm_num⟩
  refine ⟨m.V, m.sheaves, Subtype.val, m.inside, rfl, ?_, hy _ fun v k => ?_, hz _ fun _ k => le (.inl k)⟩
  · refine ⟨_, m.cone.smul_mem (r := 2 * R) (by positivity) ⟨mG, nG, 1, by simpa [m] using nH⟩, ?_⟩
    ext q; change 2 * R * ((2 * R')⁻¹ * G q) = 2 * R * ((2 * R')⁻¹ * G q + (2 * R)⁻¹ * H q) - H q; field_simp; ring
  have i := Set.mem_image_of_mem f k
  have := pos _ i
  refine ⟨f v, ⟨le (.inr (.inr (.inr i))), nef _ (.inr (.inr i)), c (f v) * (2 * R'), ?_⟩, (ef v k).symm⟩
  convert add_mem (dom _ i) (S.Nef.smul_mem (r := c (f v) * (2 * R')) (by positivity) nH) using 1
  simp only [m]; match_scalars <;> field_simp

open Atlas in
theorem exists_terms {P Λ ι L : Type} [PseudoMetricSpace Λ] {Y : Space P} {k m : ℕ} {A : Atlas Y k Λ ι L} {N : A.Net} {H S D c f} (h : N.Bounded H m) (b : A.Admits S D c)
    (cv : Y.ConvexOn {p | 0 < D p} (-D)) (r : N.Rapid S f) (C : ℕ) : ∃ a : ℝ → ℕ → ℝ, (∀ x, Summable (a x)) ∧ ∀ᶠ T in Y.rich, T.C = C → ∀ (x : ℝ) {β} χ l, 1 ≤ x →
      x • T.H - H ∈ T.Nef → T.IsTest (T.LiesOn D) β χ → T.IsTest (T.LiesOn D) (a x l * β) (N.term T f D χ l) := by
  obtain ⟨n, price⟩ := price_exists_degreeNormBound_eq_pow C
  obtain ⟨K, pos, dec⟩ := r.decays (m * (n * k) + 2)
  have sum : Summable fun l : ℕ => ((l + 1 : ℝ) ^ 2)⁻¹ := by simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  refine ⟨_, fun x => sum.mul_right (k * (2 * x) ^ (n * k) * K), ?_⟩
  let s (l : ℕ) := K / (l + 1) ^ (m * (n * k) + 2)
  have p l : 0 < s l := div_pos pos (by positivity)
  filter_upwards [N.isFar b r.1 r.2, eventually_countable_forall.2 fun l : ℕ =>
    (A.patch (N.chart l)).isTest (h l) b.div b.nonneg cv (w := s l • ((s l)⁻¹ • A.weight (N.chart l) (N.part l * f)).clip) (p l)
      fun x => by grw [Weight.smul_apply, abs_mul, Weight.abs_clip_apply_le_one, mul_one, abs_of_pos (p l)]] with T far le e x β χ l o nef t
  refine (le l ((l + 1) ^ m * x) β χ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) o)
    (by rw [mul_smul, ← smul_sub]; exact T.Nef.smul_mem (by positivity) nef) (t.mono fun _ m => m.mono (by simp))
    ((far l β χ t).congr fun v q => (Weight.mul_clip_inv_smul_of_abs_le (p _) ?_).symm)).of_le ?_
  · rw [weight_eq (N.part_smooth l r.1) q, Pi.mul_apply]
    by_cases z : N.part l (A.point (N.chart l) v) = 0
    · rw [z, zero_mul, abs_zero]; exact (p _).le
    · grw [abs_mul, N.abs_part, one_mul]; exact dec l _ fun j h e => z (N.part_eq_zero h e)
  · rw [price T e]
    apply le_of_eq
    simp only [s, pow_add (l + 1 : ℝ) (_ * _) 2, mul_pow, ← pow_mul, mul_assoc]
    field_simp

variable (Φ : Formula Z)

def IsTerm (S : Sheaves P) (Q : S.Ob → Prop) (χ : S.Ob → ℝ) (l : ℕ) (s : S.Ob → ℝ) : Prop :=
  S.Additive Q s ∧ ∀ x M, Q M → S.LiesOn (Φ.F l x) M → s M = S.op (Φ.ζ l x) χ M

theorem term_unique (dD : D ∈ (whole P).Div) (pD : 0 ≤ D) (le : D ≤ Z) : ∀ᶠ S in (whole P).rich, ∀ ⦃Q C⦄, IsFinite (whole P) S Ω Q C → ∀ ⦃Q₁ Q₂ χ l s t⦄,
    IsTerm Φ S Q₁ χ l s → IsTerm Φ S Q₂ χ l t → (∀ M, Q M → S.LiesOn D M → Q₁ M ∧ Q₂ M) → ∀ M, Q M → S.LiesOn D M → s M = t M := by
  choose c pos cover using Φ.cover
  have := Φ.finite
  filter_upwards [exists_inside (eventually_countable_forall.2 fun l => eventually_cover (Y := space Ω) (on Ω <| Φ.F l ·) (on_div dD) (fun x => on_div (Φ.div l x).1) (c l)
    (fun p q => (cover l p (q.trans_le (le p))).imp fun _ => (le p).trans) (pos l))
    ((spaces_mem dD).and (eventually_countable_forall.2 fun l => eventually_all.2 fun x => spaces_mem (Φ.div l x).1)) (whole P).Convex.zero_mem]
    with S k Q C fin Q₁ Q₂ χ l s t a b sub M q on
  obtain ⟨V, T, ι, I, -, -, zero, mD, mF⟩ := k fin 1 one_pos (by simpa using S.nef)
  obtain ⟨M, rfl⟩ := I.range.1 q
  replace sub {M} (m) := sub (ι M) (I.mem M) ((I.liesOn mD pD).1 m)
  refine sub_eq_zero.1 (zero l (fun M => s (ι M) - t (ι M)) (fun _ _ _ e x y z => ?_) (fun x M m => ?_) M ((I.liesOn mD pD).2 on))
  · linarith [a.1 (I.ext.2 e) (sub x).1 (sub y).1 (sub z).1, b.1 (I.ext.2 e) (sub x).2 (sub y).2 (sub z).2]
  have o := (I.liesOn (mF l x) (Φ.div l x).2).1 (m.mono fun _ _ => inf_le_right)
  have k := sub (m.mono fun _ _ => inf_le_left)
  exact sub_eq_zero.2 ((a.2 x _ k.1 o).trans (b.2 x _ k.2 o).symm)

variable {n N d : ℕ} [NeZero d] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n] {pr : P → Pair n} {f : Lattices n N → ℝ} {σ : ℝ}

variable (Z N pr σ) in
structure IsConcaveBandAtFinitePlaces : Prop where
  div : Z ∈ (whole P).Div
  nonneg : 0 ≤ Z
  convexOn : (space (sharp pr)).ConvexOn {p | 0 < on _ Z p} (-on _ Z)
  admits : ∃ c, (atlas N (sharp pr) (fun p => (pr p).chain) fun p => graph (pr p).det).Admits {z | |spot z - σ| ≤ 1 / 4} (on _ Z) c

end FormsAsCovers.Summit.Generic
