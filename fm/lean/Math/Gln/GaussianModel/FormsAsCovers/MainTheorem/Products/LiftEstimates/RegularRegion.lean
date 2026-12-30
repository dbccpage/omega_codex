import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.SequenceLifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.SecondRoundingRegularity

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Products.Lat Products.Lat.Stage
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d m C r : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E₀ E E₁ E' : Stage F} {g h o s : Point}
  {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {D : ι → Deg H} {δ : ℝ} {K : Rounding F.first} {K' : Rounding F.second} {π : ∀ n, Shifted (E.M n) 0} {N : (K.on E).Sub} {R S : (K.on E').Sub}

def IsEven (Z : E.Sub) (h o : Point) (R : ℕ) (δ : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ k in atTop, R • (h + reciprocalStep k) ≤ o + j • reciprocalStep k ∧ Z.Flat (h + reciprocalStep k) (o + j • reciprocalStep k) R δ

theorem add_increment_pos (h : Point) (k) : (h + reciprocalStep k).Pos := fun _ => add_pos_of_right (by unfold reciprocalStep; positivity) _

theorem eventually_below (l : ∀ i, r * h i < o i) : ∀ᶠ k in atTop, r • (h + reciprocalStep k) ≤ o := eventually_all.2 fun i => by
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (h i : ℝ)).const_mul (r : ℝ)
  filter_upwards [this.eventually_le_const (u := (o i : ℝ)) (by rw [add_zero]; exact mod_cast l i)] with k l
  exact (NNRat.cast_le (K := ℝ)).1 (by simpa [reciprocalStep, mul_add] using l)

theorem IsTrue.part (t : IsTrue (K.family E) g N) (π u) : (N ⊓ part K π).IsTame g ∧ fault ((K.on E).vertex F.slowAxis u) g ⊥ (N ⊓ part K π) = 0 := by
  obtain ⟨J, j, a⟩ := t.1.isDef
  have plain := (fine K E).plain j
  have tame := (t.2 0).inf ((Sub.IsTame.top j.has.pos).push ((proj π).pow K.toMult) j.has.pos) (j.has.pos.add 0)
  have k := Family.Def.map (u := (proj π).pow K.toMult) rfl trivial (.top plain.has)
  rw [add_zero] at k tame
  refine ⟨tame, Family.Def.fault_slow (plain.inf k) (fun u => Agree.gap ?_) u⟩
  rw [principal_inf]
  refine .inf ⟨((t.1.gen _).trans (a.1.span _)).mono le_rfl (span_le ..), ((Family.Def.sits_slow plain u).trans (a.2.span _)).mono le_rfl (span_le ..)⟩ (.of_eq ?_)
  rw [← Order.Ideal.principal_top, Endo.map_principal, Family.bot, ← principal_sup]; exact congrArg _ (sup_bot_eq _).symm

theorem IsTrue.family_mono_degree (t : IsTrue (K.family E) g N) (l : g ≤ o) : IsTrue (K.family E) o N := by
  obtain ⟨e, rfl⟩ := exists_add_of_le l; exact ⟨t.1.add (fine K E) e, fun u => (add_assoc g e u).symm ▸ t.2 _⟩

variable (d) in
theorem exists_region {J : ℕ} (pos : 0 < J) (R : ℕ) : ∃ s > 0, ∃ C > 0, ∀ᶠ b : ℚ≥0 in atTop, ∃ B : Finset ℚ≥0, (∀ x ∈ B, d + 2 ≤ x) ∧
    ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Frame ι X H} {E : Stage F} {K : Rounding F.first} {π a N e ξ o} (x : Fin (e + 1) → (K.on E).Scalar ((1 : ℚ≥0) • ray)),
      e ≤ d → 0 < ξ → IsProj π → IsTrue (K.family E) (apex a 2⁻¹ + (1 : ℚ≥0) • ray) N → (∀ t ≤ 2, ∀ b ∈ B, fault x (apex a (2⁻¹ + t) + b • ray) (N ⊓ part K π) (part K π) ≤ ξ) →
      o ≤ J • ray + Dir.slow.by 1 → IsEven (N ⊓ part K π) (J • ray + Dir.slow.by s) (apex a 1 + b • ray + o) R (C * ξ) := by
  obtain ⟨Λ, C, C0, source⟩ := exists_source d J (R + 1)
  obtain ⟨s, s0, hs⟩ : ∃ s > (0 : ℚ≥0), (Λ + (R + 1)) * s = 2⁻¹ := ⟨_, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  refine ⟨s, s0, C + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Λ + (d + 2) : ℚ≥0), eventually_gt_atTop (R * J : ℚ≥0)] with b l far
  obtain ⟨b, big, rfl⟩ : ∃ x ≥ (d + 2 : ℚ≥0), b = Λ + x := let ⟨x, e⟩ := exists_add_of_le l; ⟨_, le_self_add, e.trans (add_assoc ..)⟩
  refine ⟨(Iic (2 * Λ)).image fun i : ℕ => b + i, forall_mem_image.2 fun _ _ => le_add_right big, fun {P ι _ X H F E K π a N e ξ o} x few ξ0 p t small le j => ?_⟩
  have a0 : 0 < a := by simpa [apex, ray] using t.1.isDef.choose_spec.1.has.pos .one
  replace t := t.family_mono_degree (o := apex a (2⁻¹ + (o .slow + (R + 1) * s)) + b • ray) (add_le_add (apex_slow a 2⁻¹ _ ▸ le_self_add)
    (smul_le_smul_of_nonneg_right (one_le_two.trans (le_add_self.trans big)) zero_le))
  have slow : o .slow ≤ 1 := by simpa [ray] using le .slow
  filter_upwards [eventually_below (r := R) (h := J • ray + Dir.slow.by s) (o := apex a 1 + (Λ + b) • ray) fun i => by
      have : R * s < 1 := lt_of_le_of_lt (hs ▸ mul_le_mul_of_nonneg_right (le_add_left le_self_add) zero_le) two_inv_lt_one
      cases i <;> simp [apex, ray, a0, far, this],
    source (A := N ⊓ part K π) (S := part K π) x ((K.on E).vertex F.slowAxis s) (by omega) ξ0 t.1.isDef.choose_spec.1.has.pos (by simp [ray]) pos inf_le_right
      (fun n g => Rough.isNear_iff.2 fun 𝔸 _ e => forall_eq.2 (e ▸ Rough.koszulDefect_image_nonpos ((K.on E).isSheaf n) (p.pow K n) 𝔸 (e ▸ F.convex_deg ..) (F.convex_deg g n)))
      (fun _ => (t.family_mono_degree le_self_add).part π s) (fun i l j k => le_of_eq_of_le (congrArg (fault x · _ _) (by funext i; cases i <;> simp [apex, ray]; ring))
        (small (o .slow + ((R + 1) * s + j * s)) (by
          grw [slow, k]; refine le_of_le_of_eq (le_self_add (b := (R + 1) * s)) (.trans (b := 1 + 2 * ((Λ + (R + 1)) * s)) (by push_cast; ring) (by rw [hs]; norm_num)))
          _ (mem_image_of_mem _ (mem_Iic.2 l)))) j] with k low flat
  refine ⟨le_add_right (le_add_right low), Sub.Flat.move (k := 1) (o := apex a (1 + o .slow) + (Λ + b) • ray + j • reciprocalStep k)
    (Sub.Flat.mono (δ := C * ξ) (flat.mono fun n f => ?_) (by linarith only [ξ0])) (fun i => ?_) (le_add_right (add_le_add (fun i => by cases i <;> simp [apex, ray]) le_rfl)) le_rfl⟩
  · rw [F.deg_add _ (reciprocalStep k), F.deg_add _ (j • _), F.deg_nsmul j, F.deg_eq_inv_smul_deg_one]
    rwa [one_smul, show apex a (2⁻¹ + (o .slow + (R + 1) * s)) + b • ray + Λ • (ray + F.slowAxis.i.by s) = apex a (1 + o .slow) + (Λ + b) • ray by
      rw [show apex a (1 + o .slow) = apex a (2⁻¹ + (Λ + (R + 1)) * s + o .slow) by rw [hs]; norm_num]; funext i; cases i <;> simp [apex, ray] <;> ring] at f
  · have := le i
    rw [one_smul, add_right_comm _ (j • _)]; refine add_le_add (le_trans ?_ (add_le_add le_rfl (le_add_right le_self_add))) le_rfl
    cases i <;> simpa [apex, ray] using this

theorem flat_summand (p : IsProj π) (l : r • h ≤ o) (z : 0 ≤ δ) : (summand π).Flat h o r δ := .of_forall fun n 𝔸 _ c _ _ m =>
  (Rough.koszulDefect_image_nonpos (E.isSheaf n) (p n) 𝔸 c (Rough.convex_dom (convex_lift l n) (F.convex_deg h n) m le_rfl)).trans (mul_nonneg z (E.pos n).le)

theorem feeds_spread {Z : (K'.on (K.on E)).Sub} (l : r • h ≤ o) (f : Z.Flat h o r δ) : Feeds (fun n => K'.ν n * K.ν n) (fun n => spread (M := E.M n) (Z n)) h o r δ :=
  ⟨l, Eventually.mono f fun n k => by
    have := Rough.IsFlat.iso (M := power (power (E.M n) (Fin (K.q n))) (Fin (K'.q n))) k (curried (E.M n) _ _).symm
    rw [mul_assoc (K'.ν n)]
    exact (congrArg (Rough.IsFlat · _ _ _ _) (GradedSubmodules.ext fun a => (Submodule.comap_equiv_eq_map_symm (LinearEquiv.curry _ ((E.M n).obj a) (Fin (K'.q n)) (Fin (K.q n))) ((Z n).1 a)).symm)).mp this⟩

variable {L : Lift s m C ν E₁ E'} {c : Lat.Copy E E₁} {σ : Bool}

theorem IsCopy.gives_of_isCopy_of_le (h : IsCopy K (c.trans L.copy) π g N R) (σ) (l : g + m • s ≤ o) : L.Gives σ c (K.on E').unit o (N ⊓ part K π) (L.sub K σ R) := by
  obtain ⟨e, rfl⟩ := exists_add_of_le l; rw [add_right_comm]; exact (h.add e).gives σ

theorem gives_part (has : (K.family E).Has g) (π σ) (l : g + m • s ≤ o) : L.Gives σ c (K.on E').unit o (part K π) (part K fun n => L.hom σ (c.hom (π n))) := by
  have k := (isCopy_top (c.trans L.copy) π has).gives_of_isCopy_of_le σ l
  obtain ⟨e, rfl⟩ := le_iff_exists_add'.1 (le_add_self.trans l)
  have := (tendsto_subspaceDist_gap (e + m • s) (part K fun n => L.hom σ (c.hom (π n))) (L.sub K σ (part K fun n => L.copy.hom (c.hom (π n))))).add k
  rw [(L.sub_part K σ (fun n => c.hom (π n)) e).symm.gap, inf_of_le_right le_sup_left] at this; simp only [← add_div, add_zero] at this
  exact null_le this (K.on E').pos (fun _ => Rough.subspaceDist_nonneg ..) fun n => Rough.subspaceDist_triangle ..

variable {c₀ : Lat.Copy E₀ E}

theorem kills_part {n} {a : Deg H} (pos : 0 ≤ (D n).1) (k : Model.Over.Kills (E₀.M n) (D n)) (p : IsConvex a.1) (q : IsConvex (a + D n).1) {v} (h : v ∈ (part K (corner c₀) n).1 a) (i) :
    (E.M n).act a (a + D n) ((E.Y n).all.of (D n) 1) (v i) = 0 := by
  have t := (c₀.takes_unit (n := n) (φ := 0) p q (by simpa using fun p => pos p)).left
  rw [unit_zero, OneMemClass.coe_one, k a (a + D n) le_rfl, ModuleCat.hom_zero, map_zero, unit_zero, Model.Over.mul, add_sub_cancel_left] at t
  exact (congrArg _ (corner_part c₀ p h i)).symm.trans congr($t (v i)).symm

variable (K K' E) in
theorem exists_turn : ∃ i : ∀ n, power (E.M n) (Fin (K'.q n) × Fin (K.q n)) ≅ (K.on (K'.on E)).M n, ∀ A n, Rough.pre (i n).hom (Second.swap E K.toMult K'.toMult A n) = spread (M := E.M n) (A n) :=
  ⟨fun n => curried (E.M n) _ _ ≪≫ ⟨⟨fun a => ModuleCat.ofHom (Second.flipMap _ ((E.M n).obj a) _ _), fun _ _ _ => rfl⟩,
    ⟨fun a => ModuleCat.ofHom (Second.flipMap _ ((E.M n).obj a) _ _), fun _ _ _ => rfl⟩, rfl, rfl⟩, fun _ _ => rfl⟩

theorem pre_refl {Y : X.Over} {M : Y.Mod H} (Z : GradedSubmodules M) : Rough.pre (Iso.refl M).hom Z = Z := rfl

theorem mem_twice {Z S : (K.on E).Sub} (l : Z ≤ S) {n a v} (h : v ∈ (spread (M := E.M n) (twice K' S Z n)).1 a) (i) : (fun j => v (i, j)) ∈ (S n).1 a := by
  have le : twice K' S Z n ≤ S.pow K'.toMult n := (twice_apply K' S Z n).trans_le (Rough.relate_le _ (l n))
  generalize twice K' S Z n = A at h le
  exact le a h i trivial

theorem Lift.Gives₂.turn {i : ∀ n, power (E'.M n) (Fin (K'.q n) × Fin (K.q n)) ≅ (K.on (K'.on E')).M n} {A A'} (h : L.Gives₂ (K := K) (K' := K') σ c o A A')
    (same : ∀ A n, Rough.pre (i n).hom (Second.swap E' K.toMult K'.toMult A n) = spread (M := E'.M n) (A n)) :
    L.Gives σ c (fun n => K'.ν n * K.ν n * E'.unit n) o (fun n => spread (M := E.M n) (A n)) fun n => Rough.pre (i n).hom (Second.swap E' K.toMult K'.toMult A' n) := by
  simp only [mul_assoc]; rw [funext (same A')]; exact h

variable (copy : IsCopy K (c.trans L.copy) (First.corner c₀) g N R) (prep : c.IsPrepared) (exists_isHeart : ∀ σ n, HasHeartRankFunctions X C (F.deg s n) (ν σ n))
  (on : ∀ n, 0 ≤ (D n).1 ∧ Model.Over.Kills (E₀.M n) (D n) ∧ Transport.Dom (X.self.all.rich H) (F.deg s n) (D n))
include copy prep exists_isHeart on

theorem IsCopy.liftingCondition : IsEventualLift (E := E) (κ := fun n => Fin (K.q n)) (u := (K.on E').unit) (M := (K.on E').M) (tame := (K.on E').isTame) (pos := (K.on E').pos) K.ν (N ⊓ part K (First.corner c₀)) c L D (fun _ => .refl _) (L.sub K · R) (g + m • s) := by
  refine ⟨rfl, prep, exists_isHeart, K.le.imp fun _ h n => (Fintype.card_fin _).symm ▸ h n, fun n => ⟨(on n).1, (on n).2.2⟩, fun n a p q v h i => ?_, le_add_self, fun σ o l => ?_⟩
  · exact kills_part (K := K) (c₀ := c₀) (D := D) (n := n) (a := a) (v := v) (on n).1 (on n).2.1 p q (inf_le_right (a := N) n a h) i
  · have := copy.gives_of_isCopy_of_le σ l
    generalize L.sub K σ R = Z at this ⊢; exact this

set_option maxHeartbeats 600000 in
theorem IsCopy.exists_isEventualLift_second (K' : Rounding F.second) : ∃ i, IsEventualLift (E := E) (κ := fun n => Fin (K'.q n) × Fin (K.q n)) (u := (K.on (K'.on E')).unit) (M := (K.on (K'.on E')).M)
    (tame := (K.on (K'.on E')).isTame) (pos := (K.on (K'.on E')).pos) (fun n => K'.ν n * K.ν n)
    (fun n => spread (M := E.M n) (twice K' (part K (First.corner c₀)) (N ⊓ part K (First.corner c₀)) n)) c L D i
    (fun σ => Second.swap E' _ _ (twice K' (part K fun n => L.hom σ (c.hom (First.corner c₀ n))) (L.sub K σ R))) (g + m • s + Dir.two.by K'.e) := by
  obtain ⟨⟨A, x⟩, B, y⟩ := And.intro K'.le K.le
  obtain ⟨i, same⟩ := exists_turn E' K K'
  refine ⟨i, funext fun n => by change K.ν n * (K'.ν n * _) = _; ring, prep, exists_isHeart,
    ⟨A * B, fun n => ?_⟩, fun n => ⟨(on n).1, (on n).2.2⟩, fun n a p q v h i => ?_, le_add_right le_add_self, fun σ o l => ?_⟩
  · rw [mul_mul_mul_comm]; simpa using mul_le_mul (x n) (y n) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (x n))
  · have k := mem_twice (K := K) (K' := K') (inf_le_right (a := N) (b := part K (First.corner c₀))) h i.1
    exact kills_part (K := K) (c₀ := c₀) (D := D) (n := n) (a := a) (v := fun j => v (i.1, j)) (on n).1 (on n).2.1 p q k i.2
  obtain ⟨e, rfl⟩ := exists_add_of_le l
  rw [add_right_comm _ _ e]
  exact Lift.Gives₂.turn (same := same) <| (gives_part (L := L) (c := c) copy.has _ σ le_self_add).twice (K' := K') (copy.gives_of_isCopy_of_le σ (le_add_right le_self_add)) (le_add_right le_add_self)

end FormsAsCovers.Summit.Products.First
