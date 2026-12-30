import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.TorsionHomology
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.SubquotientPresentation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.HilbertFunctionLinearity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.TwistPowerGrowth

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Second
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage First Tests.Filtration
open Order.Ideal (principal)
open Rough (HasLengths pre)

variable {P ι κ : Type} [Divisors P] [Fintype κ] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex}

theorem pow_mem_ideal {R α : Type} [Ring R] {x : R} (c : ∀ y, Commute x y) (z : α → Subring.center R) {I : Ideal R} {k : ℕ} (h : ∀ i, (z i).1 ^ k ∈ I) (s : Finset α) :
    ∀ n : ℕ, x ^ n ∈ (s.sup fun i => Ideal.span {(z i).1}) ⊔ I → ∃ m : ℕ, x ^ m ∈ I := by
  induction s using Finset.cons_induction with intro n m
  | empty => exact ⟨n, by simpa using m⟩
  | cons j s _ ih =>
    rw [sup_cons, sup_assoc] at m
    obtain ⟨b, a, i, e⟩ := Ideal.mem_span_singleton_sup.1 m
    have key (t : ℕ) : ∃ u, (x ^ n) ^ t - u * (z j).1 ^ t ∈ (s.sup fun i => Ideal.span {(z i).1}) ⊔ I := by
      induction t with
      | zero => exact ⟨1, by simp⟩
      | succ t l =>
        obtain ⟨u, l⟩ := l
        refine ⟨u * b, Set.mem_of_eq_of_mem ?_ (add_mem (Ideal.mul_mem_left _ (x ^ n) l) (Ideal.mul_mem_left _ (u * (z j).1 ^ t) i))⟩
        rw [mul_sub, ((c (u * _)).pow_left n).eq, eq_sub_of_add_eq' e, mul_sub, sub_add_sub_cancel, ← pow_succ', mul_assoc u (_ ^ t), ← mul_assoc _ b (z j).1,
          ← Subring.mem_center_iff.1 (pow_mem (z j).2 t) b, pow_succ (z j).1]
        simp only [mul_assoc]
    obtain ⟨u, l⟩ := key k
    exact ih (n * k) (by simpa [pow_mul] using add_mem l (Ideal.mem_sup_right (I.mul_mem_left u (h j))))

section
variable {Y : X.Over} {M : Y.Mod H} {a e h ℓ v δ : Deg H} {q : ℕ} {z : Fin (d + 1) → Subring.center (Y.all.Alg H)} {γ : ℝ}

theorem act_of_divides {y : κ → _} (k : Divides Y y v δ) (c : IsConvex (h - δ - v).1) {x} (m : x ∈ Y.all.deg H h) (N : GradedSubmodules M) {w}
    (i : ∀ j, M.act a (a + v) (Y.all.cen v (y j)).1 w ∈ N.1 _) : M.act a (a + h) x w ∈ N.1 _ := by
  obtain ⟨s, n, q⟩ := k.out c _ (sec_of (value_mem m) (by push_cast; module))
  replace n j : s j ∈ Y.all.sec ↑(h - v) := sec_of (n j) (by push_cast; module)
  have e := add_sub_cancel v h
  change (M.act a (a + h) x).hom w ∈ _
  rw [← of_value m, ← q, of_sum fun j _ => e ▸ Y.all.mul (k.mem j) (n j), map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine sum_mem fun j _ => ?_
  rw [of_mul (k.mem j) (n j) e, ← show _ * Y.all.of v (y j) = Y.all.of v (y j) * _ from Subring.mem_center_iff.1 (Y.all.cen v (y j)).2 (Y.all.of (h - v) (s j))]
  exact Set.mem_of_eq_of_mem (Rough.act_act (of_mem ..) rfl _ _).symm (GradedSubmodules.act_mem N (i j) _ _)

def torsion (R : Resolution M q e ℓ) (c : IsConvex ℓ.1) (high : IsConvex (h - d • ℓ - ℓ).1) (m : ∀ i, (z i).1 ∈ Y.all.deg H h) : Rough.Torsion z e h fun m => power M (R.κ m) where
  f := R.map
  deg := m
  zero m := by rintro a _ ⟨v, -, rfl⟩; exact R.zero m a v
  kills j i a v k := let ⟨_, y⟩ := exists_divides Y c
    act_of_divides (δ := d • ℓ) y high (m i) _ fun _ => (R.kills _ (add_right_comm a e ℓ) k).imp fun _ e => ⟨trivial, e⟩

variable [HasLengths M]

theorem koszulDefect_resolution_term_le (R : Resolution M q e ℓ) (m : ∀ i, (z i).1 ∈ Y.all.deg H h) (k : Rough.submoduleKoszulLength z h (⊤ : GradedSubmodules M) a ≤ γ) {i n} (l : i ≤ n) :
    Rough.submoduleKoszulLength z h (⊤ : GradedSubmodules (power M (R.κ i))) a ≤ ((d + 1) ^ n * q : ℕ) * γ := by
  rw [Rough.koszulDefect_top_power, R.card]
  exact mul_le_mul (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right d.succ_pos l))) k (Rough.submoduleKoszulLength_nonneg m ..) (Nat.cast_nonneg _)

theorem pre_proj (A : GradedSubmodules M) : pre (GradedSubmodules.proj A) ⊥ = A := GradedSubmodules.ext fun _ => Submodule.ker_mkQ _

theorem map_proj (A : GradedSubmodules M) : GradedSubmodules.map (GradedSubmodules.proj A) ⊤ = ⊤ := top_unique fun a v _ => ((A.1 a).mkQ_surjective v).imp fun _ e => ⟨trivial, e⟩

theorem koszulDefect_mayerVietoris (m : ∀ i, (z i).1 ∈ Y.all.deg H h) (A B : GradedSubmodules M) (a) :
    |Rough.submoduleKoszulLength z h (A ⊔ B) a - Rough.submoduleKoszulLength z h (A ⊓ B) a| ≤ Rough.submoduleKoszulLength z h A a + Rough.submoduleKoszulLength z h B a := by
  have x := Rough.submoduleKoszulLength_map_two_of_three m (GradedSubmodules.proj B) A a; have y := Rough.submoduleKoszulLength_map_two_of_three m (GradedSubmodules.proj B) (A ⊔ B) a
  rw [pre_proj] at x y
  rw [(Rough.gc _).l_sup, le_bot_iff.1 ((Rough.gc (GradedSubmodules.proj B)).l_le (pre_proj B).ge), sup_bot_eq, inf_of_le_right (le_sup_right (a := A))] at y
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem koszulDefect_eq_zero_of_good (m : ∀ i, (z i).1 ∈ Y.all.deg H h) (no : (Y.all.axes H).NoZero (.range (z · |>.1))) (c : IsConvex h.1)
    (good : ∀ b, IsConvex (b - a).1 → (Y.all.axes H).Good M b) : Rough.submoduleKoszulLength z h (⊤ : GradedSubmodules M) a = 0 := by
  rw [← Rough.tail_zero m, Rough.tail, show Rough.chains (k := d + 1) h (⊤ : GradedSubmodules M) 0 a = ⊤ from Rough.chains_zero.trans (Submodule.pi_top _), Submodule.map_top, top_inf_eq]
  have up {b x : Deg H} (p : IsConvex (b - a).1) (q : IsConvex x.1) (n : ℕ) : IsConvex (b + n • x - a).1 :=
    conv (Divisors.add_mem p ((convex P).Convex.nsmul_mem q n)) (by push_cast; module)
  exact Rk.real_eq_zero (Whole.exact_of_noZero (z := z) m (Δ := {b : Deg H | IsConvex (b - a).1}) no (fun _ p n => ⟨up p c n, up (x := (Y.all.axes H).h) p H.2 n⟩) good
    (show IsConvex (a - a).1 from conv (convex P).Convex.zero_mem)).linearMap_ker_eq.le

end

variable {F : Frame ι X H} {E : Stage F} {g h : Point} {A B : E.Sub} {γ δ ε : ℝ}

instance (n) : HasLengths (E.M n) := fun a => ⟨Rk_finite (V := (E.M n).obj a) ⊤ ⊥⟩

variable (E) in
structure Coordinates (h : Point) where
  z (n : ι) : Fin (d + 1) → Subring.center ((E.Y n).all.Alg H)
  mem (n i) : (z n i).1 ∈ (E.Y n).all.deg H (F.deg h n)
  no (n) : ((E.Y n).all.axes H).NoZero (.range (z n · |>.1))

instance : Nonempty (Coordinates E h) := by
  choose z k using fun n => exists_divides (E.Y n) (F.convex_deg h n)
  exact ⟨fun n i => (E.Y n).all.cen (F.deg h n) (z n i), fun _ _ => of_mem .., fun n => (k n).noZero (δ := d • F.deg h n)⟩

namespace Coordinates
variable (x : Coordinates E h)

theorem pow_mem (n i) : ((x.z n ^ (d + 2)) i).1 ∈ (E.Y n).all.deg H ((d + 2) • F.deg h n) := SetLike.pow_mem_graded _ (x.mem n i)

theorem pow_no (n) : ((E.Y n).all.axes H).NoZero (.range ((x.z n ^ (d + 2)) · |>.1)) := fun i => let ⟨m, k⟩ := x.no n i
  pow_mem_ideal (((E.Y n).all.axes H).central i) (x.z n) (k := d + 2) (fun j => Ideal.subset_span ⟨j, rfl⟩) univ m (Ideal.mem_sup_left (Ideal.span_le.2
    (Set.range_subset_iff.2 fun j => le_sup (f := fun i => Ideal.span {(x.z n i).1}) (mem_univ j) (Ideal.mem_span_singleton_self _)) k))

def HasSmallPowerHomology (g : Point) (A : E.Sub) (γ : ℝ) : Prop := ∀ η > 0, ∀ᶠ n in F.𝒰, Rough.submoduleKoszulLength (x.z n ^ (d + 2)) ((d + 2) • F.deg h n) (A n) (F.deg g n) ≤ (γ + η) * E.unit n

theorem koszulLength_top_quotient_eq (g n) (A : GradedSubmodules (E.M n)) :
    Rough.submoduleKoszulLength (x.z n ^ (d + 2)) ((d + 2) • F.deg h n) (⊤ : GradedSubmodules (GradedSubmodules.quot A)) (F.deg g n) = Rough.submoduleKoszulLength (x.z n ^ (d + 2)) ((d + 2) • F.deg h n) A (F.deg g n) := by
  have := Rough.submoduleKoszulLength_map_two_of_three (x.pow_mem n) (GradedSubmodules.proj A) ⊤ (F.deg g n)
  rw [pre_proj, map_proj, top_inf_eq, koszulDefect_eq_zero_of_good (M := E.M n) (x.pow_mem n) (x.pow_no n) ((convex P).Convex.nsmul_mem (F.convex_deg h n) _)
    fun b c => E.isTame.regular n b (conv (Divisors.add_mem c (F.convex_deg g n)))] at this
  linarith

theorem calm_zero_of_isSmooth (s : A.IsSmooth g) : x.HasSmallPowerHomology g A 0 := fun η p => .of_forall fun n => by
  rw [← x.koszulLength_top_quotient_eq, koszulDefect_eq_zero_of_good (x.pow_mem n) (x.pow_no n) ((convex P).Convex.nsmul_mem (F.convex_deg h n) _) fun _ c => s n c]
  have := E.pos n; positivity

theorem calm_of_eventually_isNear (p : 0 < h .rest) (near : ∀ᶠ n in F.𝒰, Rough.IsNear (GradedSubmodules.quot (A n)) ((d + 2) • F.deg h n) {F.deg g n} (γ * E.unit n)) : x.HasSmallPowerHomology g A γ :=
  fun η q => near.mono fun n k => by
    have amp := isAmple_deg (F := F) (g := (d + 2) • h) (E.Y n) (nsmul_pos p (by simp)) n
    rw [F.deg_nsmul] at amp
    let 𝔸 := amp.axesOf _ (x.pow_mem n) fun i y => (Subring.mem_center_iff.1 ((x.z n ^ (d + 2)) i).2 y).symm
    have := Transport.IsAmple.same (𝔸' := 𝔸) amp (x.pow_no n)
    have sum := Rough.ex_pi (K := (E.Y n).C) (V := fun T : Finset (Fin (d + 1)) => (GradedSubmodules.quot (A n)).obj (F.deg g n + #T • (d + 2) • F.deg h n)) (fun _ => ⊤) fun _ => ⊥
    rw [Submodule.pi_univ_bot, Submodule.pi_top] at sum
    rw [← x.koszulLength_top_quotient_eq, Rough.submoduleKoszulLength, Rough.homol, show Rough.chains (k := d + 1) _ (⊤ : GradedSubmodules (GradedSubmodules.quot (A n))) 0 _ = ⊤ from Rough.chains_zero.trans (Submodule.pi_top _),
      Submodule.map_top, Rough.dm, sum]
    exact (k 𝔸 rfl _ rfl).trans (mul_le_mul_of_nonneg_right (by linarith) (E.pos n).le)

namespace HasSmallPowerHomology
variable {x}

theorem congr (c : x.HasSmallPowerHomology g A γ) (same : ∀ e, Agree (g + e) (principal A) (principal B)) : x.HasSmallPowerHomology g B γ := fun η p => by
  have near {Z : E.Sub} (l : Z ≤ A ⊔ B) (s : ∀ e, Sits (g + e) (principal A ⊔ principal B) (principal Z)) : ∀ᶠ n in F.𝒰,
      letI f Z := Rough.submoduleKoszulLength (M := E.M n) (x.z n ^ (d + 2)) ((d + 2) • F.deg h n) Z (F.deg g n); |f ((A ⊔ B) n) - f (Z n)| ≤ η / 3 * E.unit n := by
    refine ((tendsto_finsetSum univ fun (T : Finset (Fin (d + 1))) _ => tendsto_excess₂ (g + #T • (d + 2) • h) (A ⊔ B) Z).eventually_le_const (u := η / 3)
      ((sum_nonpos fun _ _ => principal_sup A B ▸ s _).trans_lt (by positivity))).mono fun n k => (Rough.abs_submoduleKoszulLength_sub_le_sum (l n) _).trans ?_
    simp only [term_eq, ← sum_div, div_le_iff₀ (E.pos n)] at k
    refine le_of_eq_of_le (sum_congr rfl fun T _ => ?_) k
    rw [F.deg_add, F.deg_nsmul, F.deg_nsmul]; rfl
  filter_upwards [c (η / 3) (by positivity), near le_sup_left fun e => (Sits.of_le le_rfl).sup_le (same e).ge, near le_sup_right fun e => (same e).le.sup_le (.of_le le_rfl)] with n a b k
  linarith [(abs_le.1 b).2, (abs_le.1 k).1]

theorem square (a : x.HasSmallPowerHomology g A γ) (b : x.HasSmallPowerHomology g B 0) : (x.HasSmallPowerHomology g (A ⊓ B) 0 → x.HasSmallPowerHomology g (A ⊔ B) γ) ∧ (x.HasSmallPowerHomology g (A ⊔ B) 0 → x.HasSmallPowerHomology g (A ⊓ B) γ) := by
  constructor <;> intro c η p <;> filter_upwards [a (η / 3) (by positivity), b (η / 3) (by positivity), c (η / 3) (by positivity)] with n a b c
  all_goals
    have := abs_le.1 (koszulDefect_mayerVietoris (x.pow_mem n) (A n) (B n) (F.deg g n))
    simp only [show (A ⊔ B) n = A n ⊔ B n from rfl, show (A ⊓ B) n = A n ⊓ B n from rfl] at c ⊢; linarith

theorem sup_rel {K : Rounding F.first} {b} (good : K.IsGood b) {π} (p : IsProj π) (has : (K.family E).Has g) {x : Coordinates (K.on E) h} {Z} (c : x.HasSmallPowerHomology g Z γ)
    (inside : ∀ e, Sits (g + e) (principal (part K π ⊓ K.rel E)) (principal Z) ∧ Sits (g + e) (principal Z) (principal (part K π))) : x.HasSmallPowerHomology g (Z ⊔ K.rel E) γ := by
  obtain ⟨f, -, exact⟩ := good.exact
  have round {A : E.Sub} (s : A.IsSmooth 0) : x.HasSmallPowerHomology g (K.rel E ⊔ A.pow _) 0 := by
    obtain ⟨Z, z⟩ := exact s
    obtain ⟨o, rfl⟩ : ∃ o, 0 + Dir.one.by K.ℓ + o = g := (has.exists_add le_rfl).imp fun o h => by rw [← h.2, zero_add]; exact add_comm ..
    exact (x.calm_zero_of_isSmooth fun n a c => z.smooth n (conv (convex_add (F := F) o n c) (by simp only [F.deg_add]; push_cast; module))).congr fun e => add_assoc _ o e ▸ agree_exact z _
  obtain ⟨A, _, a, rows⟩ := p.exists_hasPoly
  obtain ⟨B, _, b, same⟩ := (p.pow K).exists_hasPoly
  obtain ⟨_, z⟩ := exists_hasPoly (E := E) (A := ⊥) fun n => isRegular_quot_bot (E.isTame.regular n)
  have rel := round z.smooth
  rw [Sub.pow_bot, sup_bot_eq] at rel
  have agree {A B : (K.on E).Sub} (k : ∀ n (a : Deg H), IsConvex a.1 → (A n).1 a = (B n).1 a) g : Agree g (principal A) (principal B) :=
    ⟨sits_of_rows fun n => (k n _ (F.convex_deg ..)).le, sits_of_rows fun n => (k n _ (F.convex_deg ..)).ge⟩
  have top : x.HasSmallPowerHomology g (part K π) 0 := (x.calm_zero_of_isSmooth fun n a c => b.smooth n (conv (convex_add (F := F) g n c))).congr fun _ => agree same _
  have eq : part K π = ((proj π).push ⊤).pow K.toMult := by rw [Endo.pow_push, Sub.pow_top]; rfl
  refine (c.square rel).1 (((top.square rel).2 ((round a.smooth).congr fun e => ?_)).congr fun e => ?_)
  · rw [sup_comm, principal_sup, principal_sup, eq]
    exact (agree (fun n a c => congrArg (fun V => Submodule.pi .univ fun _ : Fin (K.q n) => V) (rows n a c)) _).sup (.refl _)
  · have := inside e
    simp only [principal_inf] at this ⊢
    exact ⟨(this.1.inf (.of_le inf_le_right)).mono (inf_idem _).ge le_rfl, this.2.inf (.of_le le_rfl)⟩

end HasSmallPowerHomology
end Coordinates
end FormsAsCovers.Summit.Products.Second
