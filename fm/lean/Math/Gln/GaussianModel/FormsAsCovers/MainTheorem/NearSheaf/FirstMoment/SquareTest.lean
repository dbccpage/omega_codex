import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.LocalBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.Sheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.Volume
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space Fibres Filter Topology NumberField Finset
open Real (exp)
open RamanujanBound.Statement (IsCuspForm HasSatake)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors units IsConvex)
open FormsAsCovers.Graph (Pair IsGauss step)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Period.Local (euler)
open GaussianFoundations.Ideles (Place)
open Exact (point)
open Twin (π)

variable {P Q I : Type} [Divisors P] [Divisors Q] [Fintype I] {n N d d₀ : ℕ} [NeZero d]

theorem exists_volume {X : Summit.Model Q d} {H : (convex Q).Convex} (Y : X.Over) (big : X.IsBig H) :
    ∃ (Y : X.Over) (O : (theory H Y).Ob), hilbertOf H euler O = Near.volume X H := by
  obtain ⟨𝕊, N, vol⟩ := Room.exists_free Y big
  obtain ⟨Z⟩ : Nonempty (Extension 𝕊) := inferInstance
  exact ⟨_, _, (chi_eq_euler _ _ (Z.sheaf big N).cx).symm.trans (congrArg DFunLike.coe (Model.polyFun_ext (p := (Z.sheaf big N).hilbert) fun g c =>
    (Model.Over.Sheaf.hilbert_eq _ c).trans ((Z.size_sheaf big N c).trans ((vol g c).trans (volume_eq Y big g c).symm))))⟩

theorem op_boxes [DecidableEq I] {T : Sheaves Q} {χ a O} {X : Summit.Model Q d} {X₀ : Summit.Model P d₀} {σ} {υ : I → Q → ℝ} (h : X.HasBoxes X₀ σ υ) (test : T.IsTest (fun _ => True) a χ)
    (div : ∀ i, υ i ⊔ 0 ∈ T.Div) (vol : ∀ u ∈ T.Div, IsConvex u → χ (T.twist u O) = X.vol u) {A} (c : IsConvex A) (m : A ∘ σ ∈ T.Div) (l : List I) (nodup : l.Nodup) (t : I → ℕ) :
    T.op (points (l.map υ)) χ (T.twist (A ∘ σ + ∑ i, (t i : ℝ) • (υ i ⊔ 0)) O) = X₀.vol A * ∏ i, if i ∈ l then 1 else (t i : ℝ) := by
  have mem (t : I → ℕ) : A ∘ σ + ∑ i, (t i : ℝ) • (υ i ⊔ 0) ∈ T.Div := add_mem m (sum_mem fun i _ => T.Div.smul_mem _ (div i))
  induction l generalizing t with
  | nil => simpa [points] using (vol _ (mem t) (h.convex c (t · |>.cast_nonneg) _)).trans (h.vol c (t · |>.cast_nonneg))
  | cons j l old =>
    obtain ⟨out, rest⟩ := List.nodup_cons.1 nodup
    rw [show points ((j :: l).map υ) = .X (υ j ⊔ 0) * points (l.map υ) from rfl, op_mul]
    generalize e : X₀.vol A * _ = x
    refine (op_line (thick_top.exists_op test _).choose_spec (div j) (q := .C (x * t j) + .monomial 1 x) fun k => ?_).trans (by simp [-map_mul])
    rw [← T.twist_add (nsmul_mem (div j) k) (mem t)]
    convert old rest (t + Pi.single j k) using 1
    · congr 2; simp [add_smul, sum_add_distrib, Pi.single_apply, Nat.cast_smul_eq_nsmul]; abel_nf
    rw [← e, Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j, prod_congr rfl (g := fun i => if i ∈ l then 1 else ((t + Pi.single j k : I → ℕ) i : ℝ)) (by simp +contextual)]
    simp [out, -map_prod]; ring

theorem hilbertOf_cone {T : Sheaves Q} {H χ} (deg : T.Div = Deg H) (add : T.Additive (fun _ => True) χ) (O) (g : Deg H) {R : Deg H} (pos : 0 ≤ R.1) :
    hilbertOf H χ (T.twist g (T.cone R O)) = fun u => hilbertOf H χ O (u + g) - hilbertOf H χ O (u + g - R) := funext fun u => by
  have := add (T.ext_twist (u + g).1 (T.ext_cone ⟨deg.ge R.2, pos⟩ O)) trivial trivial trivial
  rw [← T.twist_add (deg.ge (u + g).2) (neg_mem (deg.ge R.2))] at this
  rwa [hilbertOf, ← T.twist_add (deg.ge u.2) (deg.ge g.2), eq_sub_iff_add_eq', eq_comm, sub_eq_add_neg]

theorem coe_cut {H : (convex Q).Convex} (χ) (g R : Deg H) : cut χ g R = fun u => χ (u + g) - χ (u + g - R) := by simp only [add_sub_assoc]; rfl

theorem hasVolume_boxes {P β : Type} {e m} [Graph.Meets e P] {b : P → β} {S : Square b m} {T : Sheaves Q} {χ a O} {X : Summit.Model Q d} {X₀ : Summit.Model _ d₀} {σ} {υ : I → Q → ℝ} {i j l}
    (h : X.HasBoxes X₀ σ υ) (vol : ∀ u, X₀.vol u = Tests.volume (S.ext u)) (all : (↑(i :: j :: l) : Multiset I) = univ.1) (real : IsTrue d T) (test : T.IsTest (fun _ => True) a χ)
    (div : ∀ i, υ i ⊔ 0 ∈ T.Div) (eq : ∀ u ∈ T.Div, IsConvex u → χ (T.twist u O) = X.vol u) :
    HasVolume σ S (υ i) (υ j) (T.op (points (l.map υ)) χ) O 1 ∧ IsTop (e + m + 1 + 2) (T.op (points (l.map υ)) χ) O := by
  classical
  have nodup : (i :: j :: l).Nodup := Multiset.coe_nodup.1 (all ▸ univ.2)
  refine ⟨fun A c m p q => ?_, fun {l'} mem len _ k => ?_⟩
  · obtain ⟨⟨ne, x⟩, y, rest⟩ := by simpa only [List.nodup_cons, List.mem_cons, not_or] using nodup
    have := op_boxes h test div eq c m _ rest (Pi.single i p + Pi.single j q)
    rw [prod_eq_multiset_prod, ← all, Multiset.map_coe, Multiset.prod_coe, List.map_cons (a := i), List.map_cons (a := j), List.prod_cons, List.prod_cons,
      List.prod_eq_one (List.forall_mem_map.2 fun _ m => ite_eq_left m), ite_eq_right x, ite_eq_right y] at this
    simpa [add_smul, sum_add_distrib, Pi.single_apply, Nat.cast_smul_eq_nsmul, vol, mul_assoc, add_assoc, ne, Ne.symm ne] using this
  have size : d₀ = e + m + 1 := by
    have := X₀.vol_smul X₀.isConvex_first zero_le_two
    rw [vol, Tests.volume, map_smul, map_smul, smul_pow, map_smul, smul_eq_mul, mul_div_assoc, ← Tests.volume, ← vol, mul_left_inj' X₀.vol_first.ne'] at this
    exact (pow_right_injective₀ two_pos (by simp) this).symm
  rw [← op_mul]
  simpa [points, Function.comp_def] using op_twist real test (M := O) (l := l' ++ l.map (υ · ⊔ 0)) (List.forall_mem_append.2 ⟨mem, List.forall_mem_map.2 fun _ _ => div _⟩)
    (by rw [h.dim, Fintype.card, Finset.card, ← all]; simp; omega) k

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [IsGauss (Fld n)] {bad : Finset (Place (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ}
  {α : Place (Fld n) → Fin (frank n) → ℂ} {ψ ρ : ℝ → ℝ} {η : ℝ}

def pairTestPlan (pr : Fin 2 → Q → Pair n) (B : ℝ → Q → ℝ) (ξ : Fin 2 → ℂ → ℝ → Exact.Class Q) (f f' : Q → ℝ) (spare : List (Q → ℝ)) (a b : ℂ) : FactorListData Q n :=
  ⟨B, [⟨pr 0, a, ξ 0 a, f⟩, ⟨pr 1, b, ξ 1 b, f'⟩], spare⟩

variable {𝕃 : GaussianFoundations.Lin} [GaussianFoundations.World 𝕃] [Grand.Arith 𝕃] {𝓖 : Grand.Setting 𝕃 n} {𝓗 : Grand.Setting 𝕃 (Graph.base n)} {F : Total.Surface 𝕃 n} (X : Total 𝓖 𝓗 F)
  {β : Type} {b : X.P → β} {m : ℕ} (S : Square b m)

set_option maxHeartbeats 600000 in
theorem exists_signal (three : 3 ≤ frank n) (tame : Cusp.IsTame N φ) (cusp : IsCuspForm φ) (good : ∀ 𝔭 ∉ bad, ↑N ∉ 𝔭.asIdeal ∧ HasSatake 𝔭 φ (α 𝔭) ∧ ∀ i, ‖α 𝔭 i‖ = 1)
    (bell : IsBell η ψ) (cut : IsBell (2 * η) ρ) (small : η ≤ 1 / 30) (det : ∀ {p q}, b p = b q → (X.place p).1.det = (X.place q).1.det) {U} (ind : S.Independent U)
    (base : ∀ φ, (fun p => (X.place p).1.det.val φ) ∈ U) {x} (ne : φ x ≠ 0) (pos : RamanujanBound.Change.detPos x = 0) :
    ∃ Φ μ : ℝ → ℝ, ∃ c > 0, Continuous Φ ∧ HasCompactSupport Φ ∧ ∫ t, Φ t = 1 ∧ Tendsto (fun L => μ L - meanAt (fun 𝔭 => (∑ i, α 𝔭 i).re ^ 2) Φ L) atTop (𝓝 0) ∧
      ∀ {Q I : Type} [Divisors Q] [Fintype I] {σ : Q → Twin b} {d d₀} [NeZero d] {M : Summit.Model Q d} {M₀ : Summit.Model _ d₀} {υ : I → Q → ℝ} {i j k k' l L V D R B ξ} {ζ : Fin 2 → _},
        letI pr i q := (X.place (π i (σ q))).1
        letI K := pairTestPlan pr B ξ (υ k) (υ k') (List.map υ l)
        M.HasBoxes M₀ σ υ → (∀ u, M₀.vol u = Tests.volume (S.ext u)) → (↑(i :: j :: k :: k' :: l) : Multiset I) = univ.1 →
        (∀ a ∈ ({1, .I} : Finset ℂ), ∀ b ∈ ({1, .I} : Finset ℂ), (K a b).IsTrue N φ (pr 0) ρ) → 1 < L → Avoids bad (3 * η) L → IsStrip (pr 0) bad ψ 0 V →
        IsStrip (pr 0) bad ψ (-L) D → D ≤ B L ⊔ 0 → IsCore (pr 0) V R (υ i) (υ j) → (∀ i, AreClasses N φ (pr i) ρ 0 V (ζ i)) →
          ∀ᶠ H in polars Q, M.Over → M.IsBig H.1 → ∀ t ≥ (0 : ℝ), ∀ g R' : Deg H, R'.1 = t • R → ∑ a ∈ {1, .I}, ∑ b ∈ {1, .I}, (K a b).test d L (D ⊔ 0) H
            (lifted (hilbertTest H d (ζ 0 a) (point V (υ i))) (lifted (hilbertTest H d (ζ 1 b) (point V (υ j))) (Near.cut (Near.volume M H) g R'))) = t * (c * exp L * μ L) := by
  classical
  obtain ⟨Φ, μ, c, pc, h₁, h₂, h₃, h₄, moment⟩ := exists_moment three tame cusp good bell cut small X S det ind base ne pos
  refine ⟨Φ, μ, c, pc, h₁, h₂, h₃, h₄, fun {Q I _ _ σ d d₀ _ M M₀ υ i j k k' l L V D R B ξ ζ} boxes vol all plan long avoids near far sub core classes => ?_⟩
  let pr i q := (X.place (π i (σ q))).1
  have fst (a x b y) := (plan a x b y).each _ (.head _)
  have snd (a x b y) := (plan a x b y).each _ (.tail _ (.head _))
  have sq : ∀ i, IsSquare (pr 0) (pr i) := Fin.forall_fin_two.2 ⟨(fst 1 (by simp) 1 (by simp)).1, (snd 1 (by simp) 1 (by simp)).1⟩
  replace moment := moment (d := d) (ξ := (ξ · · L)) boxes.pulls (sq · |>.2) long avoids near far core (forall_and.2 ⟨classes, Fin.forall_fin_two.2
    ⟨fun a x => extends_mono ((fst a x a x).2 L) sub, fun a x => extends_mono ((snd a x a x).2 L) sub⟩⟩)
  obtain ⟨s, _, period, full⟩ := exists_window n (r := η + η) (L := L) (by linarith)
  have ok 𝔭 (m : 𝔭 ∈ s) := (good 𝔭 fun k => (avoids 𝔭 k _).not_ge (abs_sub_comm L _ ▸ (period 𝔭 m).trans (by linarith [bell.radius]))).1
  obtain ⟨_, meet⟩ := (core.meet core.nonneg near bell (by linarith) (sq 0).1 far bell (by linarith) long (sup_div far.div (zero_mem _)) le_sup_right one_pos
    (by simp +contextual [le_of_lt]) full).exists
  have z (i 𝔭 m) : IsSpecial (special (pr 0) 𝔭) N (pr i) := (sq i).special_eq ▸ isSpecial (sq i).2 (by omega) (ok 𝔭 m)
  have short (a s) := ((plan 1 (by simp) 1 (by simp)).cutoff.cutoffAt (n := n) s).isShort (tame_smul tame a)
  have valid {i W ζ F σ} (e : Extends (N := N) (pr i) W ζ F σ) := (e.exists_sum (isNode_special (sq i).2 (Classical.arbitrary _))).1
  have eq (a x b y) := test_eq_class (d := d) (plan a x b y) ok meet (s := L) (sup_le sub le_sup_right) ((valid (i := 0) ((fst a x b y).2 L)).mul (valid (i := 1) ((snd a x b y).2 L)))
    fun 𝔭 m => computes_mul three ((fst a x b y).2 L) (z 0 𝔭 m) (short ..) ((snd a x b y).2 L) (z 1 𝔭 m) (short ..) (sq 1).sharp_eq
  have lift (i j a x) := (sq i).isBoundedOver (d := d) three (classes i a x) (short ..) ok (Exact.point_div near.div (boxes.unit j)) le_sup_right (Exact.point_le le_rfl)
  generalize e : ({1, .I} : Finset ℂ) = A at eq lift
  filter_upwards [polars_theory (moment.and ((A.eventually_all.2 fun a x => A.eventually_all.2 fun b y => (eq a x b y).and ((lift 0 i a x).and (lift 1 j b y))).and
    (eventually_theories_of_rich ((eventually_div core.div).and (eventually_all.2 fun i => eventually_div (unit_div (boxes.unit i)))))))] with H true Y big t pt g R' eR
  subst e
  obtain ⟨Y, O, eO⟩ := exists_volume Y big
  obtain ⟨moment, each, dR, div⟩ := true Y H rfl
  have test : (theory H Y).IsTest (fun _ => True) 1 euler := Cox.isTest_chi _ _ _
  have real := isTrue_theory H Y; have deg := div_theory H Y
  obtain ⟨χ, eχ⟩ : ∃ χ : (theory H Y).Ob → ℝ, euler = χ := ⟨_, rfl⟩
  rw [eχ] at eO test; clear eχ
  generalize theory H Y = T at O χ eO moment each dR div test real deg
  obtain ⟨lines, top⟩ := hasVolume_boxes (O := O) boxes vol all real test div fun u m c => (congrFun eO ⟨u, deg.le m⟩).trans (volume_eq Y big _ c)
  obtain ⟨R, rfl⟩ : ∃ x : Deg H, x.1 = R := ⟨⟨R, deg.le dR⟩, rfl⟩
  have value := (moment (thick_top.exists_op test _).choose_spec lines top).hilbert deg real.const_eq (thick_top.additive_op test.1 _) core.nonneg
    (fun _ => agrees_hilbertTest _ _ _) (fun _ => agrees_hilbertTest _ _ _) (fun _ _ => agrees_hilbertTest _ _ _) pt g
  rw [one_mul] at value
  obtain rfl : R' = t • R := Subtype.ext eR
  have eff : T.Eff (t • R).1 := ⟨T.Div.smul_mem _ dR, smul_nonneg pt core.nonneg⟩
  refine (sum_congr rfl fun a x => sum_congr rfl fun b y => ?_).trans value
  obtain ⟨eq, outer, inner⟩ := each a x b y
  have bounded := outer deg (inner deg ⟨test.1, fun _ _ => ⟨_, test.mono (by simp)⟩⟩)
  rw [coe_cut, ← eO, ← hilbertOf_cone deg test.1 O g eff.2, lifted_eq deg, lifted_eq deg]
  refine (eq deg bounded ((thick_liesOn R).twist _ (.of_isBelow (liesOn_cone eff O) ⟨t, pt, fun p => (abs_of_nonneg (eff.2 p)).le⟩))).trans (congrArg (hilbertTest H d _ _) ?_)
  simp only [lifted_eq deg]
  rw [hilbertOf_cone deg (bounded.op _).1 O g eff.2, ← after_op deg, ← after_op deg]; rfl

end FormsAsCovers.Summit.Near
