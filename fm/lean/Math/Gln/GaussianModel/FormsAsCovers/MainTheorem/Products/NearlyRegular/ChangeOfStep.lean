import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.TransferTheorem

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)
open Spans (Slide)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a c e g h : Deg H} {δ : ℝ}
  {M' : Y.Mod H} {κ x m C : ℝ} {p : Deg H → ℝ}

def twistedMap (f : Slide M M' e) (Z : GradedSubmodules M) : GradedSubmodules M' := ⟨fun b => (Z.1 (b - e)).map (f.app _ b), fun _ _ x _ ⟨v, h, e⟩ =>
  ⟨_, GradedSubmodules.act_mem Z h _ x, e ▸ f.comm (sub_add_cancel ..) (sub_add_cancel ..) x v⟩⟩

theorem twistedMap_apply (f : Slide M M' e) (Z) (k : a + e = c) : (twistedMap f Z).1 c = (Z.1 a).map (f.app a c) := by obtain rfl := eq_sub_of_add_eq k; rfl

def twistedComap (f : Slide M M' e) (V : GradedSubmodules M') : GradedSubmodules M := ⟨fun a => (V.1 (a + e)).comap (f.app a _), fun a b x v h => by
  simpa only [Submodule.mem_comap, f.comm rfl rfl] using GradedSubmodules.act_mem V h _ x⟩

theorem Step.ker [HasLengths M] [HasLengths M'] {f : Slide M M' e} {U Z V V' Γ} (s : Step f U Z V V' Γ δ) (m : a ∈ Γ) : ex ((Z ⊓ twistedComap f V).1 a) (U.1 a) ≤ 2 * δ := by
  have k : ex (Z.1 a) ((twistedComap f V).1 a) = _ := (ex_map ..).symm
  rw [GradedSubmodules.inf_apply, ex_of_le (U := Z.1 a ⊓ (twistedComap f V).1 a) (le_inf (s.le.1 a) (Submodule.map_le_iff_le_comap.1 (s.maps a).1))]
  linarith [s.size a m, s.coker a m, ex_eq (Z.1 a) ((twistedComap f V).1 a), ex_of_le (s.le.1 a), ex_triangle (V'.1 (a + e)) (V.1 _ ⊔ (Z.1 a).map (f.app a _)) (V.1 _),
    show ex (V.1 (a + e) ⊔ (Z.1 a).map (f.app a _)) (V.1 _) = ex _ _ from Rk.real_self_sup ..]

theorem ex_sub_le [HasLengths M] [HasLengths M'] {f : Slide M M' e} (U Z : GradedSubmodules M) (V V' : GradedSubmodules M') (l : (Z.1 a).map (f.app a (a + e)) ≤ V'.1 _) :
    ex (Z.1 a) (U.1 a) - ex (V'.1 (a + e)) (V.1 _) ≤ ex ((Z ⊓ twistedComap f V).1 a) (U.1 a) :=
  sub_le_iff_le_add'.2 ((ex_triangle ..).trans (add_le_add ((Rk.real_self_inf ..).trans_le ((ex_map ..).ge.trans (ex_mono l le_rfl))) le_rfl))

theorem IsSlight.of_lt (s : ∀ ε > δ, IsSlight X h κ (C * ε) m p) : IsSlight X h κ (C * δ) m p := fun _ _ _ t =>
  ge_of_tendsto (x := nhdsWithin δ (.Ioi δ)) ((((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C).const_mul _).add_const _) (eventually_mem_nhdsWithin.mono (s · · t))

variable [NeZero d]

variable (d) in
theorem exists_slight {K : ℝ} (one : 1 ≤ K) : ∃ C ≥ 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} {h k : Deg H} (g) {κ x m p q}, X.IsBig H → κ ∈ Set.Ioc 0 1 →
    IsAmple (X.self.all.rich H) h → IsConvex k.1 → IsConvex (K • h - k).1 → Dom (X.self.all.rich H) (K • h) g → IsSlight X h κ x m p → (∀ a, p a = q (a + g)) →
      IsSlight X k κ (C * x) (C * m) q := by
  obtain ⟨_, -, move⟩ := exists_shift d
  obtain ⟨C, C0, move⟩ := move K one
  refine ⟨C, C0, fun {P _ X H h k} g {κ x m p q} big l am nef le dom s e t A B test => ?_⟩
  rw [show q = shift (-g) p by ext; simp [e]]
  exact (s (isTestOn_empty.1 (move big areSmall_empty l am nef le dom.neg (isTestOn_empty.2 test)))).trans_eq (by ring)

theorem hilbert_iso (s : IsSheaf M) (t : IsSheaf M') (am : IsAmple (Y.all.rich H) h) (p : IsConvex (c - h).1) (i : M ≅ M') {Z V} (into : Z ≤ pre i.hom V) (out : V ≤ pre i.inv Z) :
    hilbert h c V = hilbert h c Z := by
  simpa using hilbert_sum s t am p (k := 1) (fun _ => i.hom) (fun _ => i.inv) (by simp) (by simp) (fun _ => into) fun _ => out

theorem hilbert_unit (s : IsSheaf M) (am : IsAmple (Y.all.rich H) h) (p : IsConvex (c - h).1) (Z : GradedSubmodules M) : hilbert h c (GradedSubmodules.pow Unit Z) = hilbert h c Z :=
  hilbert_iso s (s.pow _) am p ⟨tuple fun _ => 𝟙 M, entry (), rfl, rfl⟩ (fun _ _ m _ _ => m) fun _ _ m => m () trivial

variable (d) in
theorem exists_identity : ∃ n ≥ (1 : ℕ), ∃ γ ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h h' c c' : Deg H} {N}, IsSheaf M →
    IsAmple (Y.all.rich H) h → IsConvex h'.1 → IsConvex (h - h').1 → Dom (Y.all.rich H) h (c' - c) → IsConvex (c - (N + n) • h).1 →
    ∃ Φ : Transfer M M h c h' c' n N γ, ∀ o (ι : Type) [Fintype ι] Z, Φ.map o (ι := ι) Z = Z := by
  obtain ⟨n, -, B, B1, spread⟩ := exists_window d (reach d + 2)
  refine ⟨n + (d + 1), by omega, B * (2 + 2 * 2 ^ (d + 1)), by positivity, fun {P _ X Y H M h h' c c' N} s am nef le dom first => ?_⟩
  have := s.lengths
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = h := ⟨am.axes, inferInstance, rfl⟩
  have key {ι : Type} [Fintype ι] {Z : GradedSubmodules (power M ι)} {o δ a b} (m : Dom (Y.all.rich H) ((N : ℝ) • 𝔸.h) o) l (k : a ∈ ray h' b (reach d))
      (i : Dom (Y.all.rich H) 𝔸.h (b - (o + c'))) :=
    spread 𝔸 (c := o + c) (Z := Z) (δ := δ) (a := a) (s.pow ι) am (convex_add (convex_add first m.plus rfl) (convex_nsmul am.cv (d + 1))) l
      (dom_trans am.cv (x := reach d) ((dom_ray nef k).mono (show IsConvex (_ - _ : Deg H).1 from convex_of (convex_nsmul le (reach d)))) 
        ((dom.add i).congr (two_smul ℝ _).symm rfl) (by simp))
  have same (a) : Dom (Y.all.rich H) 𝔸.h (a - a) := (sub_self a).symm ▸ .zero am.nef
  have less {δ : ℝ} (p : 0 ≤ δ) : 0 ≤ 2 ^ (d + 1) * δ := by positivity
  refine ⟨⟨fun _ _ _ Z => Z, fun _ _ _ _ _ => rfl, fun {ι _ Z o δ} m r b i 𝔹 _ e a k => ?_, fun {ι ι' _ _ o e δ f U Z V V'} _ m m' u v t => ⟨f, t.le, t.maps, fun a k => ?_, fun a k => ?_⟩⟩,
    fun _ _ _ _ => rfl⟩ <;> rw [mul_assoc]
  · exact (key m (fun b l => (isNear_iff.1 r 𝔸 rfl b (ray_mono (by omega) l)).trans (by linarith only [r.nonneg am, less (r.nonneg am)])) k i).1 nef
      (convex_add le (convex_nsmul am.cv (reach d + 1))) 𝔹 e a rfl
  all_goals have δ0 := u.left.nonneg am
  · rw [← twistedMap_apply f Z rfl]
    refine (key m' (fun b l => (isNear_iff.1 v.right 𝔸 rfl b (ray_mono (by omega) l)).trans (by linarith only [δ0, less δ0]))
      (k.imp fun _ => .imp_right fun e => by rw [← e]; module) (same _)).2 (V ⊔ twistedMap f Z) ?_
    rintro _ ⟨j, l, rfl⟩
    rw [show o + e + c + j • 𝔸.h = o + c + j • 𝔸.h + e by module, GradedSubmodules.sup_apply, twistedMap_apply f Z rfl]
    exact (t.coker _ ⟨j, by omega, rfl⟩).trans (by linarith only [δ0, less δ0])
  refine (ex_sub_le U Z V V' (t.maps a).2).trans ((key m (fun b l => ?_) k (same _)).2 U fun b l => (t.ker (ray_mono (by omega) l)).trans (by linarith only [less δ0]))
  linarith only [δ0, isNear_iff.1 u.left 𝔸 rfl b (ray_mono (by omega) l), le_of_abs_le (abs_submoduleKoszulLength_sub_le_of_ray (a := b) (Z := Z ⊓ twistedComap f V) 𝔸
    (le_inf t.le.1 fun a => Submodule.map_le_iff_le_comap.1 (t.maps a).1) fun _ i => t.ker (ray_trans l le_rfl i))]

variable (d) in
theorem exists_bases {K : ℝ} (one : 1 ≤ K) : ∃ C ≥ 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h h' k c o : Deg H} {κ ω} {N : ℕ},
    IsSlim M k κ ω → IsAmple (Y.all.rich H) k → IsConvex h'.1 → IsConvex (h - h').1 → IsConvex (c - (N + 1) • h).1 → IsConvex (K • k - c).1 →
    Dom (Y.all.rich H) ((N : ℝ) • h) o → ∀ (ι : Type) [Fintype ι], IsBase (power M ι) h' (o + c) κ (Fintype.card ι * (C * ω)) := by
  obtain ⟨C, C0, base⟩ := exists_base d (K := 2 * K) (by linarith)
  refine ⟨C, C0, fun s am nef le first last m ι _ => mul_left_comm C _ _ ▸ base (s.pow ι) am nef (convex_add (convex_add first m.plus rfl) le) ?_⟩
  exact convex_add (convex_add (convex_nsmul last 2) (convex_add first m.minus rfl) rfl) (convex_add le nef rfl)

theorem dom_origin (nef : IsConvex h.1) : Dom (Y.all.rich H) (((constants d).o : ℝ) • h) (origin d h 0) :=
  (Dom.of_abs (x := (constants d).o - 1) nef (by rw [abs_le]; constructor <;> linarith only [show (2 : ℝ) ≤ (constants d).o from mod_cast (constants d).two])).congr rfl
    (by rw [origin]; module)

set_option maxHeartbeats 400000 in
variable (d) in
theorem exists_move : ∃ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ K ≥ (1 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h h' k c c' : Deg H}
    {Z : GradedSubmodules M} {κ ω δ}, X.IsBig H → IsSlim M k κ ω → IsAmple (Y.all.rich H) k → IsAmple (Y.all.rich H) h' → IsConvex (h - h').1 → Dom (Y.all.rich H) h (c' - c) →
    IsConvex (c - N • h).1 → IsConvex (K • k - c).1 → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ → IsSlight X h' κ (C * δ) (C' * ω) (shift c' (hilbert h' c' Z - hilbert h c Z)) := by
  obtain ⟨n, pos, γ, γ0, identity⟩ := exists_identity d
  obtain ⟨N, C, C0, carries⟩ := exists_carries d (le_refl (n + (d + 1)))
  obtain ⟨S, S0, slight⟩ := exists_slight d (K := (constants d).o + 1) (by simp)
  refine ⟨N + n + 2, 2 * (S * (C * γ)), by positivity, fun K one => ?_⟩
  obtain ⟨B, B0, base⟩ := exists_bases d one
  refine ⟨2 * (S * (C * B)), by positivity, fun {P _ X Y H M h h' k c c' Z κ ω δ} big s ample am' le dom first last reg => .of_lt fun ε l => ?_⟩
  have := s.lengths
  have am : IsAmple (Y.all.rich H) h := by simpa using am'.add (show h - h' ∈ _ from le)
  have start (j : ℕ) (l : j ≤ N + n + 2 := by omega) := convex_ray (n := 0) first am.cv mem_ray j
  obtain ⟨p, -, carries⟩ := carries s.toIsSheaf big am (start N) ((reg.nonneg am).trans_lt l) (reg.mono ray_mono l.le)
  have key {g b : Deg H} (a : IsAmple (Y.all.rich H) g) (le : IsConvex (h - g).1) (dom : Dom (Y.all.rich H) h (b - c)) (ge : IsConvex (g - h').1)
      (near : Dom (Y.all.rich H) g (b - c')) : IsSlight X h' κ (S * (C * (γ * ε))) (S * (C * (B * ω))) (shift c' (s.toSheaf.cx.obj.chi - hilbert g b Z - shift (-c) p)) := by
    obtain ⟨Φ, e⟩ := identity (N := N) s.toIsSheaf am a.cv le dom (start (N + n))
    have bases ⦃o⦄ (m : Dom (Y.all.rich H) ((N : ℝ) • h) o) (ι : Type) [Fintype ι] : IsBase (power M ι) g (o + b) κ (Fintype.card ι * (B * ω)) := by
      simpa only [add_assoc, sub_add_cancel] using base (N := N + 1) s ample a.cv le (start (N + 1 + 1)) last (dom_trans am.cv m (dom.congr (one_smul ℝ _).symm rfl) (by simp) rfl) ι
    have cv := (bases (.zero (convex_smul am.cv N.cast_nonneg)) Unit).first
    rw [zero_add] at cv
    refine slight (origin d g 0 + (b - c')) big s.mem a am'.cv (convex_add ge (convex_nsmul a.cv (constants d).o)) (dom_trans a.cv (dom_origin a.cv)
      (Dom.congr (A := Y.all.rich H) near (one_smul ℝ _).symm rfl) le_rfl rfl) (carries (I := Unit) (w := 1) (g := fun _ => b - c) Φ ⟨s.toIsSheaf, a, le, ⟨γ0, mul_nonneg B0 s.nonneg⟩, bases,
        fun _ => (dom.congr (one_smul ℝ _).symm rfl).of_le am.nef (mod_cast pos), fun _ _ _ _ => ⟨0, fun ι _ T η _ => by rw [e, add_assoc, sub_add_cancel]; simp⟩⟩) fun x => ?_
    rw [e, e, centred, centred, hilbert_unit s.toIsSheaf a cv, hilbert_unit s.toIsSheaf a cv, (hilbert_ends a s.toSheaf cv).2, Fintype.sum_unique]
    simp only [Pi.sub_apply, shift_apply, Pi.one_apply, one_smul, show x + (origin d g 0 + (b - c')) + c' = x + origin d g b by simp only [origin]; module]
    exact congrArg (_ - p ·) (by simp only [origin]; module)
  convert (key (b := c) am (by simpa using convex_smul am.cv le_rfl) (by simpa using Dom.zero am.nef) le (by simpa using dom.neg)).sub
    (key am' le dom (by simpa using convex_smul am.cv le_rfl) (by simpa using Dom.zero am'.nef)) using 1
  exacts [by ring, by ring, by simp only [map_sub]; abel]

end FormsAsCovers.Summit.Products.Rough
