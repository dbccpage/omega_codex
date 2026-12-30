import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Descent.FixedFibre
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.ThickComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.SheafBounds

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Real FormsAsCovers.Rate.Fast
open RamanujanBound.Descent (cone)
open Grand.Limit (Divisors)
open FormsAsCovers.Shear (tw sec move)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {ι : Type} [Fintype ι] {t : Test H} {D : Set (P → ℝ)}
  {h h' g : Deg H} {b θ : ι → ℝ} {a c x B : ℝ} {E N : Y.Cx H} {σ : Stability (Y.Cx H)}

theorem additive_value (t : Test H) : TriAdditive (value (Y := Y) t) := fun _ _ _ e => (congrArg t (funext fun g => chi_additive _ _ g e)).trans (map_add t ..)

theorem IsFine.less (f : IsFine D h' E) (l : h' - h ∈ (Y.all.rich H).nef) : IsFine D h E :=
  let ⟨M, u, e⟩ := f.lies.field
  ⟨fun _ m => f.regular (m.mono l), f.thick, ⟨M, u, fun a m => e a (Dom.mono m l)⟩, fun Z z a m b n => f.lies.kills Z z a (Dom.mono m l) b (Dom.mono n l)⟩

theorem gauge_less (n : h ∈ (Y.all.rich H).nef) (l : h' - h ∈ (Y.all.rich H).nef) (m : Dom (Y.all.rich H) h' g) (p : 0 ≤ x) (q : x ≤ 1) :
    gauge h x ((tw _ _ g).obj E) ≤ cost d 1 * cost d 1 * (1 + cost d 1) * gauge h' x E := by
  have e : Dom (Y.all.rich H) ((1 : ℝ) • h') h := (Dom.of_nef n l).congr
  have m' : Dom (Y.all.rich H) ((1 : ℝ) • h') g := m.congr
  have c0 := (cost_twist_constant_pos d 1).le
  obtain ⟨z, mem, u⟩ := Y.exists_central (U := (x • (h' - h) : Deg H).1) (by exact (Y.all.rich H).nef.smul_mem p l)
  have i : Y.all.of (x • (h' - h)) z ∈ injective Y H := ⟨_, _, mem, u, rfl⟩
  unfold gauge thinAt
  grw [thin_le m.nef e, thin_tw m.nef m', size_le m.nef e, size_tw m.nef m', thin_mono (g := x • h) (g' := x • h') m.nef
    (.of_le m.nef ((Dom.of_nef l (by rwa [sub_sub_cancel])).smul p) q) (Tests.Filtration.of_mem ..)
    (fun _ j => ⟨mul_mem_injective i j, mul_mem_injective j i⟩) (by module)]
  have := size_nonneg h' E
  linarith [show 0 ≤ cost d 1 ^ 3 * x * size h' E by positivity]

theorem IsFrame.isSubobjectBoundedSeminormCost_gauges (f : IsFrame (Y.all.rich H) h c σ) (ample : IsAmple (Y.all.rich H) h) (w : Weighs b θ 1) (p : 0 ≤ x) :
    IsSubobjectBoundedSeminormCost σ ⟨fun E => x * gauges h b θ E, IsThick⟩ (145 * c ^ 2) where
  toIsSemi := .const_mul (IsSize.sum (μ := fun i E => b i * gauge h (θ i) E) .univ fun i =>
    ⟨((isSize_thin ..).1.add ((isSize_size h).1.const_mul (w.pos i).le)).const_mul (w.nonneg i), fun r => by
    have := w.nonneg i; have := w.pos i
    unfold gauge thinAt; grw [(isSize_thin ..).retract r, (isSize_size h).retract r]⟩).1 p
  thick := ⟨fun z => by simp only [IsThick, thinAt, (isSize_thin ..).iso z.isoZero, (isSize_thin ..).zero, tendsto_const_nhds], fun n e => e.shift n, IsThick.ext₂⟩
  keeps t a b e := (IsThick.cut e ample f t a b).1
  two_le := by nlinarith [f.one_le]
  cut {A E _ _} t lo hi := by
    have c1 := f.one_le
    have size' : size h A ≤ c * (144 * (c * size h E)) := by grw [f.le_mass, mass_sub_le t lo hi, f.mass_le]
    refine (mul_le_mul_of_nonneg_left (gauges_le w fun i => ?_) p).trans_eq (mul_left_comm ..)
    have θ0 := (w.pos i).le
    have g0 : 0 ≤ gauge h (θ i) E := gauge_nonneg θ0
    have k : thinAt h (θ i) A ≤ c * gauge h (θ i) E := thin_le_of (by positivity) fun s u m =>
      (f.cut s t lo hi θ0 (w.le i) ((Dom.refl ample.nef).smul θ0)).trans (by unfold gauge thinAt; grw [loss_le_thin u m])
    replace k := k.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ c1 two_ne_zero) g0)
    unfold gauge at *
    linarith [mul_le_mul_of_nonneg_left size' θ0, mul_nonneg (sq_nonneg c) (show 0 ≤ thinAt h (θ i) E from thin_nonneg ..)]

structure HasSlopes (t : Test H) (h : Deg H) (L : (Y.all.axes H).Line) (B : ℝ) : Prop where
  bound : ∃ Λ ≥ 0, ∀ E : Y.Cx H, IsThick E → IsIso (sec L.x L.deg E) → |value t E| ≤ Λ * size h E
  fibre (E : Y.Cx H) (j : ℕ) : IsThick E → letI F := cone (sec (move L j).x L.deg E); |value t F| ≤ B * size h F

def AtPoint (t : Test H) (D : Set (P → ℝ)) (h : Deg H) (σ : Stability (Y.Cx H)) (L : (Y.all.axes H).Line) (n : ℕ) (f : Y.Cx H → ℝ) : Prop :=
  ∀ ⦃N A⦄, IsFine D h N → IsPart σ N A → IsThick A → ∀ k ≤ n, sec (L.x ^ k) (k • L.deg) A = 0 → |value t A| ≤ f A

variable (Y) in
structure Steps (h h' f : Deg H) (C J : ℕ) : Prop where
  ample : IsAmple (Y.all.rich H) h
  nef : f ∈ (Y.all.rich H).nef
  slight : h - C • f ∈ (Y.all.rich H).nef
  long : h' - h - (C * (J + 1) * 2 ^ J) • f ∈ (Y.all.rich H).nef

namespace Steps
variable {f : Deg H} {C J y : ℕ} (s : Steps Y h h' f C J)
include s

theorem fewer {n : ℕ} (m : g - n • f ∈ (Y.all.rich H).nef) (l : y ≤ n) : g - y • f ∈ (Y.all.rich H).nef := by
  obtain ⟨k, rfl⟩ := l.dest
  convert add_mem m (nsmul_mem s.nef k) using 1; module

theorem le : h' - h ∈ (Y.all.rich H).nef := by simpa using s.fewer s.long (Nat.zero_le _)

theorem dom (l : y ≤ C * (J + 1) * 2 ^ J) : Dom (Y.all.rich H) (h' - h) ((y : ℤ) • f) := (Dom.of_nef (nsmul_mem s.nef y) (s.fewer s.long l)).congr

theorem old (l : y ≤ C * (J + 1) * 2 ^ J) : Dom (Y.all.rich H) ((1 : ℝ) • h') ((y : ℤ) • f) := ((s.dom l).add (.zero s.ample.nef)).congr

theorem new : Dom (Y.all.rich H) ((1 : ℝ) • h') h := (Dom.of_nef s.ample.nef s.le).congr

end Steps

def swell (d : ℕ) (c : ℝ) : ℝ := 22 * c ^ 2 * cost d 1

theorem swell_nonneg (d c) : 0 ≤ swell d c := mul_nonneg (by positivity) (cost_twist_constant_pos d 1).le

set_option maxHeartbeats 1600000 in
theorem eventually_descends (d : ℕ) (c1 : 1 ≤ c) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ C : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over}
    {H : (convex P).Convex} {ι : Type} [Fintype ι] {t : Test H} {D} {h h' : Deg H} {b θ : ι → ℝ} {a B m : ℝ} {σ : Stability (Y.Cx H)} {L : (Y.all.axes H).Line}
    {J k : ℕ} {O N : Y.Cx H} {u : O ⟶ N ⊞ N}, Rounds h 1 c σ → AreSmall Y D (c⁻¹ • h) → Steps Y h h' L.deg C J → Weighs b θ (1 / 2) → 0 ≤ a → 0 ≤ B → 0 < m →
    Bounded X t D h (fun _ E => a * size h E + gauges h b θ E) → IsFine D h' N → size h' N ≤ m → IsRoof h (k • L.deg) (m / C) u → k ≤ 2 ^ J →
    HasSlopes t h L B ∨ AtPoint t D h σ L (2 * (C * 2 ^ J)) (fun E => B * size h E + gauges h b (2 * θ ·) E) ∧
      (∀ y ≤ C * 2 ^ J, (J + 1) * loss h' (y • L.deg) (L.x.1 ^ y) N ≤ m / C) →
    |value t N| ≤ (swell d c * B + ε * a) * m + C * (J + 1) * gauges h' b (2 * θ ·) N := by
  have κ1 := cost_one_le_constant d 1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = cost d 1 := ⟨_, rfl⟩
  rw [← hκ] at κ1
  obtain ⟨η, η0, C₀, C0, main⟩ := descend.{1, 1} (ε := ε / (c ^ 3 * κ)) (by positivity)
  have big (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop x
  filter_upwards [eventually_ge_atTop C₀, big (4 * c), big (C₀ * (1 + c * (κ * c))), big η⁻¹, big (288 * C₀ * (1 + κ) / η), big (288 * κ / η),
    big (C₀ * (145 * c ^ 2) ^ 12 * (2 * c * (κ * κ * (1 + κ))))] with C h₀ h₁ h₂ h₃ h₄ h₅ h₇
  intro P _ X Y H ι _ t D h h' b θ a B m σ L J k O N u f small s w a0 B0 m0 next fine mass roof hk fib
  have Cp : (0 : ℝ) < C := by linarith
  have w' := w.mul (x := 1) two_pos (by norm_num)
  have nef : h' ∈ (Y.all.rich H).nef := by simpa using s.new.nef
  have top {y} (l : y ≤ C₀ * 2 ^ J) : y ≤ C * (J + 1) * 2 ^ J := by grw [l, h₀]; gcongr; exact Nat.le_mul_of_pos_right _ J.succ_pos
  have mN : σ.mass N ≤ c * (κ * m) := by grw [f.mass_le, size_le nef s.new, ← hκ, mass]
  have dom : Dom (Y.all.rich H) ((1 : ℝ) • h) ((C : ℤ) • L.deg) := (Dom.of_nef (nsmul_mem s.nef C) s.slight).congr
  have turns : σ.Turns σ.toSlicing ((pencil _ L).T 1).obj (π / 12) := (f.turns (δ := (C : ℝ)⁻¹) (by positivity)
    ((dom.smul (inv_pos.2 Cp).le).congr (by module) (by match_scalars; field_simp))).mono (by rw [mul_inv_le_iff₀ Cp]; nlinarith only [pi_gt_three, h₁, Cp])
  have v0 := ((pencil Y.Cᵐᵒᵖ L).isSemi σ).nonneg
  have slow E : C₀ * (pencil _ L).vert σ E ≤ σ.mass E := by
    have e := mul_vert_le (pencil _ L) σ C E
    have l : σ.mass ((pencil _ L).tw C E) ≤ c * (κ * (c * σ.mass E)) := by grw [f.mass_le (Pencil.tw ..), size_tw s.ample.nef dom, ← hκ, f.le_mass]
    refine le_of_mul_le_mul_left ?_ Cp
    linarith only [mul_le_mul_of_nonneg_left (e.trans (add_le_add le_rfl l)) C₀.cast_nonneg, mul_le_mul_of_nonneg_right h₂.le (σ.mass_nonneg E)]
  obtain ⟨γ, hγ⟩ : ∃ γ, (J + 1) * γ = η * (c * (κ * m)) := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have vert : 288 * (C₀ * 2 ^ J) * (pencil _ L).vert σ N < γ := by
    have e := mul_vert_le (pencil _ L) σ (C * (J + 1) * 2 ^ J) N
    grw [mN, f.mass_le, size_le nef s.new, ← hκ, size_tw nef (s.old le_rfl), ← hκ, mass] at e
    push_cast at e
    rw [div_lt_iff₀ η0] at h₄
    refine lt_of_mul_lt_mul_left (a := (C * (J + 1) : ℝ)) ?_ (by positivity)
    rw [mul_assoc _ _ γ, hγ]
    linarith only [mul_le_mul_of_nonneg_left e C₀.cast_nonneg, mul_lt_mul_of_pos_right h₄ (by positivity : 0 < c * (κ * m))]
  have isCost := f.isSubobjectBoundedSeminormCost_gauges s.ample w' (x := 2 * c) (by positivity)
  have kept : IsKept σ (pencil _ L) IsThick := ⟨isCost.thick, isCost.keeps, fun _ e => e.twist _⟩
  have g0 : 0 ≤ gauges h' b (2 * θ ·) N := w'.gauges_nonneg
  have side (τ : Y.Cx H → ℝ) (add : TriAdditive τ) (same : ∀ E, |τ E| = |value t E|) : τ N ≤ (swell d c * B + ε * a) * m + C * (J + 1) * gauges h' b (2 * θ ·) N := by
    refine le_of_forall_pos_le_add fun e e0 => ?_
    obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt e0 (C₀ * (J + 1) * (145 * c ^ 2) ^ 12)
    have near {E} (l : size h E ≤ m / C) : σ.mass E ≤ η * (c * (κ * m)) := by
      grw [f.mass_le, l, ← h₃.le, ← κ1]; rw [div_inv_eq_mul]; linarith only
    have bound := main (σ := σ) (P := pencil _ L) (τ := τ) (g := ⟨fun E => 2 * c * gauges h b (2 * θ ·) E, IsThick⟩) (a := c * a * c) (B := B * c)
      (ω := 2 * c * (κ * κ * (1 + κ) * gauges h' b (2 * θ ·) N) + δ) (u := u)
      ⟨by positivity, add, fun p q e k => by
        grw [same, (f.cone small (fine.less s.le) p q e k).le w a0 (by positivity) (by rwa [one_smul]), f.le_mass, mul_assoc (c * a)]⟩
      ⟨turns, slow, fun y l => f.narrow fun g m j n => (cohomologyLength_twist₂ ..).trans (fine.regular ((m.add (s.dom (top l))).congr (by module) rfl) j n),
        fun y l => ⟨isCost, fine.thick.twist _, by
          rw [pow_zero, one_mul, hκ]
          exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (gauges_le w' fun i =>
            gauge_less s.ample.nef s.le ((s.old (top l)).congr (by module) rfl) (w'.pos i).le (w'.le i)) (by positivity)) δ0.le⟩⟩
      ?fib ⟨near roof.graph, by
        obtain ⟨T, n, β, z, l⟩ := (natCast_zsmul L.deg k ▸ roof).spans
        exact ⟨T, n, β, fun i => sec (z i) _, fun _ => Shear.natural_sec _ _, near l⟩⟩ hk (by positivity) (by positivity) mN vert hγ.le
    case fib =>
      obtain ⟨⟨Λ, Λ0, bound⟩, fibre⟩ | ⟨point, thin⟩ := fib
      · refine OnSlopes.fibred (Λ := Λ * c) ⟨turns, fun E => (le_mul_of_one_le_left (v0 E) (mod_cast C0)).trans (slow E), kept, add, by constructor <;> positivity,
          fun {E j} ψ pos e => ?_, fun {E} e => Pencil.le_mul_vert _ σ (by positivity) fun j => ?_⟩ (fine.thick.sum fine.thick)
          isCost.nonneg ((f.narrow (fine.less s.le).regular).above.mono (by linarith only [pi_gt_three])) ?_
        · have i := (RamanujanBound.Descent.tri_cone _).isIso_left.2 (fib_pencil (R := Y.Cᵐᵒᵖ) L .. ▸ isZero_fib_lo (gentle_of_turns turns) pos ψ E)
          rw [show (move L 0).x = L.x by simp [Shear.move]] at i
          grw [same, bound _ (kept.lo ψ (kept.ext₃ (RamanujanBound.Descent.ext_cone _) e (kept.tw 1 e))) i, f.le_mass, mul_assoc]
        · rw [← Pencil.additive_fib _ add j, fib_pencil]
          exact (le_abs_self _).trans ((same _).trans_le ((fibre E j e).trans (by grw [f.le_mass, mul_assoc])))
        · grw [((pencil _ L).isSemi σ).le_add (.biprod N N)]; push_cast; linarith only [vert]
      · refine fibred_point L turns kept (fine.thick.sum fine.thick) (by positivity) (fun y j l => ?_) fun A p e j l z => ?_
        · have e := thin j (by grw [← h₀]; omega)
          grw [f.mass_le, size_cone_sec, loss_le nef s.new, ← hκ, loss_tw nef (s.old (top (by omega : y ≤ _))), ← hκ, (isSize_loss ..).le_add (.biprod N N)]
          grw [← h₅.le] at e
          refine le_of_mul_le_mul_left (a := (J + 1 : ℝ)) ?_ (by positivity)
          rw [hγ]; field_simp at e
          linarith! only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ c * κ)]
        · grw [le_abs_self (τ A), same, point (fine.less s.le) p e j (by grw [l, h₀]) z]
          dsimp only; grw [f.le_mass]
          have : 0 ≤ gauges h b (2 * θ ·) A := w'.gauges_nonneg
          have := σ.mass_nonneg A
          nlinarith only [c1, ‹0 ≤ gauges h b _ A›, show 0 ≤ B * c * σ.mass A by positivity]
    have e : ε / (c ^ 3 * κ) * (c * a * c) * (c * (κ * m)) = ε * a * m := by field_simp
    rw [add_mul, e] at bound
    generalize (145 * c ^ 2) ^ 12 = W at bound h₇ lt
    rw [swell, ← hκ]
    linarith only [bound, lt, mul_le_mul_of_nonneg_right h₇.le (mul_nonneg (J.cast_add_one_pos).le g0)]
  exact abs_le'.2 ⟨side _ (additive_value t) fun _ => rfl, side (-value t ·) (fun _ _ _ e => by simp only [additive_value t e, neg_add]) fun _ => abs_neg _⟩

end FormsAsCovers.Summit.Transport
