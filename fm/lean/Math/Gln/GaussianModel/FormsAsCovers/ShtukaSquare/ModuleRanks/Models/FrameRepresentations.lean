import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.FrameTransfer
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Modules

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Models
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open GaussianFoundations.TestsBoundedBy (even odd spare)
variable {K F E F' 𝔻 : Type} [OpField K] [OpField F] [OpField E] [OpField F'] [Consts K F] [AddCommGroup 𝔻] {ν : ℝ} {d : ℕ} {ω : ℕ → ℝ} {τ τ' : ℚ} {j : ℕ → ℕ}
  {X : Tower K F late Unit d} {B : Base K F E F'} {p : 𝔻 → ℚ} {P P' : ℚ → ℕ → F} {e e' : ℚ → ℕ → K} {𝔞 : Set (𝔻 × UltraPower F' late)}
  {𝓢 𝓢' : Graded 𝔻 (UltraPower F' late)} {Φ Φ' : 𝔻 → 𝔻 → UltraPower F' late → UltraPower E late}

theorem exists_unit_of_iso {e e' c c' : K} (i : e * e = e) (i' : e' * e' = e') (a : c' * c = e) (b : c * c' = e') (l : e' * c = c) (l' : e * c' = c') :
    ∃ u : Kˣ, u * e = c ∧ e * u⁻¹ = c' := by
  obtain ⟨x, y, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_equivalent (IsIdempotentElem.one_sub i').eq (IsIdempotentElem.one_sub i).eq (by
    rw [rank_one_sub i, rank_one_sub i']; congr 1
    exact le_antisymm (b ▸ (rank_mul_le_right ..).trans (l' ▸ rank_mul_le_left ..)) (a ▸ (rank_mul_le_right ..).trans (l ▸ rank_mul_le_left ..)))
  simp only [sub_mul, mul_sub, one_mul, mul_one, sub_eq_self] at h₃ h₄ h₅ h₆
  have r : c * e = c := by rw [← a, ← mul_assoc, b, l]
  have r' : c' * e' = c' := by rw [← b, ← mul_assoc, a, l']
  have z {s t u : K} (h : s * t = s) (k : t * u = 0) : s * u = 0 := by rw [← h, mul_assoc, k, mul_zero]
  have z' {s t u : K} (h : s * t = 0) (k : t * u = u) : s * u = 0 := by rw [← k, ← mul_assoc, h, zero_mul]
  exact ⟨⟨c + x, c' + y, by simp [add_mul, mul_add, b, h₁, z r h₅, z' h₄ l'], by simp [add_mul, mul_add, a, h₂, z r' h₃, z' h₆ l]⟩,
    by simp [add_mul, r, h₄], by simp [mul_add, l', h₅]⟩

theorem exists_unit_terms (k : (UltraPower K late)ˣ) : ∃ u : ℕ → Kˣ, .mk late (u · |>.1) = k.1 ∧ .mk late (fun m => (u m)⁻¹.1) = k⁻¹.1 := by
  obtain ⟨c, eq⟩ := UltraPower.mk_surjective late k⁻¹.1
  choose u unit reg using fun m => exists_unit_regular (c m)
  have : UltraPower.mk late u = k := by
    have := congrArg (fun c => k.1 * UltraPower.mk late c * k.1) (funext reg)
    simpa [mk_mul, eq, mul_assoc] using this
  exact ⟨(unit · |>.unit), this, Units.eq_inv_of_mul_eq_one_left (by rw [← this, ← mk_mul]; simp)⟩

namespace Base
variable (B)

def odd : UltraPower K late →+* UltraPower E late := od.comp (UltraPower.map late B.k).toRingHom

theorem odd_mk (c : ℕ → K) : B.odd (.mk late c) = od (.mk late (B.k <| c ·)) := congrArg od (UltraPower.map_mk ..)

def Gives (ω : ℕ → ℝ) (p : 𝔻 → ℚ) (τ : ℚ) (𝔞 : Set (𝔻 × UltraPower F' late)) (Φ : 𝔻 → 𝔻 → UltraPower F' late → UltraPower E late) (P : ℚ → ℕ → F) (e : ℚ → ℕ → K) : Prop :=
  ∀ ⦃a b f⦄, (b - a, f) ∈ 𝔞 → p a ≤ τ → p b ≤ τ → B.Carries ω P e (p a) (p b) f (Φ a b f)

theorem ascend {Q Q' c f ζ} (h : Models.Carries (emb K F) ω Q Q' c f ζ) :
    Models.Carries B.x ω (B.y <| Q ·) (B.y <| Q' ·) (B.k <| c ·) (UltraPower.map late B.y f) (UltraPower.map late B.k ζ) :=
  h.map (fun _ => B.y) (fun _ => B.k) (fun _ => B.comm) (UltraPower.map_mk _) (UltraPower.map_mk _)

theorem descend {Q Q' : ℕ → F} {c : ℕ → K} {f ζ} (fine : Fine ω) (share : ∀ᶠ m in late, ‖Q m‖ ≤ ω m)
    (h : Models.Carries B.x ω (B.y <| Q ·) (B.y <| Q' ·) (B.k <| c ·) (UltraPower.map late B.y f) (UltraPower.map late B.k ζ)) : Models.Carries (emb K F) ω Q Q' c f ζ := by
  let _ : Consts E F' := ⟨B.x⟩
  obtain ⟨z, rfl⟩ := UltraPower.mk_surjective late f
  obtain ⟨w, rfl⟩ := UltraPower.mk_surjective late ζ
  refine ⟨(UltraPower.map late B.k).injective (by rw [map_mul, map_oddEmbedding, UltraPower.map_mk, h.1]), z, w, rfl, rfl, fun η p => ?_⟩
  simp only [UltraPower.map_mk] at h
  filter_upwards [(h.null (by simpa using share)).small (r := η / 5) (by positivity), fine 1 one_pos] with m h ⟨pos, _⟩
  have := (B.le {ev (z m) * od (Q m) - od (Q' m) * emb K F (w m)} (finite_singleton _) _ (inv_pos.2 pos)).trans (Close.excess (δ := η / 5 * ω m) (r := η / 5 * ω m) (by
    simpa only [image_singleton, map_sub, map_mul, map_ev, map_oddEmbedding, B.comm] using (Small.close (K := E) h).weaken le_rfl (le_of_eq (by field_simp))) (by positivity))
  obtain ⟨a, _, l, k⟩ := exists_sum (w := Empty.elim) (r' := η) ((Close.of_excess (ε := η / 2 * ω m) (inv_pos.2 pos).le (this.trans_lt (by nlinarith))).subset le_rfl (empty_subset _))
    (by field_simp; norm_num)
  exact ⟨a, l, le_trans (by simp) (k.trans (by nlinarith))⟩

theorem tensor {u θ : ℕ → F} {ω' a b f ζ} (h : B.Carries ω P e a b f ζ) (share : ∀ᶠ m in late, ‖P a m‖ ≤ ω m) (apart : ∀ t m, P t m ⫫ u m) {T : Set Site}
    (lies : Lies (even '' univ ∪ GaussianFoundations.TestsBoundedBy.odd '' T) ζ) (off : Lies Tᶜ u) (l : ∀ᶠ m in late, ‖u m‖ * ω m ≤ ω' m) :
    B.Carries ω' (fun t m => θ m * (u m * P t m)) e a b f ζ := by
  simpa only [Carries, map_mul] using Models.Carries.tensor (ω' := ω') (u := (B.y <| u ·)) h (by simpa using share)
    (fun m => ⟨B.y.apart (B.y.apart (apart a m).symm).symm, B.y.apart (B.y.apart (apart b m).symm).symm⟩)
    (lies.apart (lies_pi.2 fun m => lies_move _ (B.y.lies_iff.2 (off.apply m))) (disjoint_union_left.2 ⟨disjoint_halves.mono (image_subset_range ..) (image_subset_range ..),
      disjoint_image_of_injective GaussianFoundations.TestsBoundedBy.odd.injective disjoint_compl_right⟩)) (by simpa using l) (B.y <| θ ·)

end Base

def ComesOn (X : Tower K F late Unit d) (B : Base K F E F') (p : 𝔻 → ℚ) (ν : ℝ) (τ : ℚ) (𝔞 : Set (𝔻 × UltraPower F' late))
    (Φ : 𝔻 → 𝔻 → UltraPower F' late → UltraPower E late) : Prop := ∀ᶠ j in fast, ∃ P e, Frames X ν τ j P e ∧ B.Gives (level X ν j) p τ 𝔞 Φ P e

variable [Serves K F]

theorem EventuallyExtends.comesOn {A} {T : Set Site} (h : EventuallyExtends X ν ω A) (pν : 0 < ν) (frames : ∀ t ≤ τ, IsFrame ω (ν * max (t : ℝ) 0 ^ d) (A t) (P t) (e t))
    (gives : B.Gives ω p τ 𝔞 Φ P e) (count : T.Countable) (lies : ∀ ⦃a b f⦄, (b - a, f) ∈ 𝔞 → p a ≤ τ → p b ≤ τ → Lies (even '' univ ∪ odd '' T) (Φ a b f)) :
    ComesOn X B p ν τ 𝔞 Φ := (h.transfer pν frames count).mono fun _ ⟨_, _, off, apart, l, k⟩ =>
  ⟨_, _, k, fun _ _ _ m a b => B.tensor (gives m a b) (frames _ a).share apart (lies m a b) off l⟩

namespace Good
variable (good : Good X B ν j) (h : Frames X ν τ j P e)
include good h

omit [Serves K F] in
theorem unique {a b f ζ ζ'} (x : B.Carries (level X ν j) P e a b f ζ) (y : B.Carries (level X ν j) P e a b f ζ') (la : a ≤ τ) (lb : b ≤ τ) : ζ = ζ' :=
  x.unique y (good.embeds h la).share (good.embeds h lb)

omit [Serves K F] in
theorem lies : ∃ T : Set Site, T.Countable ∧ Lies T (P, e) ∧
    ∀ ⦃a b f ζ S⦄, B.Carries (level X ν j) P e a b f ζ → a ≤ τ → b ≤ τ → Lies S f → Lies (even '' S ∪ odd '' T) ζ := by
  obtain ⟨T, count, l⟩ := exists_lies (P, e)
  have y (t) : Lies T (B.y <| P t ·) := lies_pi.2 fun m => B.y.lies_iff.2 (((lies_prod.1 l).1.apply t).apply m)
  exact ⟨T, count, l, fun a b _ _ _ k la lb => k.lies (good.embeds h la).share (good.embeds h lb) count (y a) (y b)
    (lies_pi.2 fun m => B.k.lies_iff.2 (((lies_prod.1 l).2.apply b).apply m))⟩

omit [Serves K F] in
theorem change (self : Good X (.self K F) ν j) (h' : Frames X ν τ j P' e') : ∃ k : ℚ → (UltraPower K Variety.late)ˣ, ∀ ⦃a b f ζ⦄, a ≤ τ → b ≤ τ →
    B.Carries (level X ν j) P e a b f ζ → B.Carries (level X ν j) P' e' a b f (B.odd (k b) * ζ * B.odd (k a)⁻¹.1) := by
  have (t) (l : t ≤ τ) : ∃ k : (UltraPower K Variety.late)ˣ, Carries (emb K F) (level X ν j) (P t) (P' t) (e' t) 1 (od (k.1 * .mk _ (e t))) ∧
      Carries (emb K F) (level X ν j) (P' t) (P t) (e t) 1 (od (.mk _ (e t) * k⁻¹.1)) := by
    obtain ⟨c, x⟩ := (h t l).exists_change (h' t l)
    obtain ⟨c', y⟩ := (h' t l).exists_change (h t l)
    have inj {a b c : UltraPower K Variety.late} (h : od a * od b = od c) : a * b = c := by
      rwa [← sub_eq_zero, ← norm_eq_zero, ← norm_hom od, map_sub, map_mul, norm_eq_zero, sub_eq_zero]
    have i : Embeds (emb K F) _ (P t) (e t) := self.embeds h l
    have i' : Embeds (emb K F) _ (P' t) (e' t) := self.embeds h' l
    obtain ⟨k, rfl, rfl⟩ := exists_unit_of_iso (e := .mk _ (e t)) (e' := .mk _ (e' t)) (by simp only [← mk_mul, i.idem]) (by simp only [← mk_mul, i'.idem])
      (inj ((y.mul x).unique (by simpa using Carries.one i) i.share i)) (inj ((x.mul y).unique (by simpa using Carries.one i') i'.share i')) (inj x.1) (inj y.1)
    exact ⟨k, x, y⟩
  choose! k x y using this
  refine ⟨k, fun a b f ζ la lb c => ?_⟩
  have right := good.unique h (mul_one f ▸ c.mul (.one (good.embeds h la))) c la lb
  convert ((B.ascend (x b lb)).mul c).mul (B.ascend (y a la)) using 1
  · simp
  · simp only [map_oddEmbedding, map_mul, UltraPower.map_mk]; rw [mul_assoc (od _) (od _), c.1, ← mul_assoc, mul_assoc (od _) ζ (od _), right]; rfl

theorem exists_comes (add : ∀ a b, p (a + b) = p a + p b) (neg : ∀ q ∈ 𝔞, p q.1 < 0 → q.2 = 0)
    (all : ∀ ⦃a b f⦄, (b - a, f) ∈ 𝔞 → p a ≤ τ → p b ≤ τ → ∃ ζ, B.Carries (level X ν j) P e (p a) (p b) f ζ) :
    ∃ Φ, Comes X B p ν τ (.closure 𝔞) Φ ∧ B.Gives (level X ν j) p τ (Graded.closure 𝔞).all Φ P e := by
  have zero (a b) : ∃ ζ, B.Carries (level X ν j) P e a b 0 ζ := ⟨_, .zero ((good.fine 1 one_pos).mono fun _ h => h.1.le)⟩
  let 𝓢 : Graded 𝔻 (UltraPower F' Variety.late) := {
    sec D := {
      carrier := {f | (p D < 0 → f = 0) ∧ ∀ a, p a ≤ τ → p (D + a) ≤ τ → ∃ ζ, B.Carries (level X ν j) P e (p a) (p (D + a)) f ζ}
      zero_mem' := ⟨fun _ => rfl, fun _ _ _ => zero ..⟩
      add_mem' x y := ⟨fun l => by rw [x.1 l, y.1 l, add_zero], fun a l k => ⟨_, (x.2 a l k).choose_spec.add (y.2 a l k).choose_spec⟩⟩
      neg_mem' x := ⟨fun l => by rw [x.1 l, neg_zero], fun a l k => ⟨_, (x.2 a l k).choose_spec.neg⟩⟩ }
    one_mem := ⟨fun l => (l.ne (AddMonoidHom.mk' p add).map_zero).elim, fun a l _ => (zero_add a).symm ▸ ⟨_, .one (good.embeds h l)⟩⟩
    mul_mem := fun {D D' f f'} x y => by
      by_cases n : p D < 0
      · rw [x.1 n, zero_mul]; exact ⟨fun _ => rfl, fun _ _ _ => zero ..⟩
      refine ⟨fun l => by rw [y.1 (by linarith [add D D']), mul_zero], fun a l k => ?_⟩
      rw [add_assoc] at k ⊢
      have mid : p (D' + a) ≤ τ := by linarith [add D (D' + a)]
      exact ⟨_, (x.2 _ mid k).choose_spec.mul (y.2 a l mid).choose_spec⟩ }
  have le : Graded.closure 𝔞 ≤ 𝓢 := Graded.closure_le.2 fun q m => ⟨neg q m, fun a => all (by simpa)⟩
  have (a b f) (m : f ∈ (Graded.closure 𝔞).sec (b - a)) (la : p a ≤ τ) (lb : p b ≤ τ) : ∃ ζ, B.Carries (level X ν j) P e (p a) (p b) f ζ := by
    simpa only [sub_add_cancel] using (le _ m).2 a la (by simpa)
  choose! Φ k using this
  have gives : B.Gives (level X ν j) p τ (Graded.closure 𝔞).all (fun a b f => if p a ≤ τ ∧ p b ≤ τ then Φ a b f else 0) P e :=
    fun a b f m la lb => by simpa only [la, lb, and_self, ite_true] using k a b f m la lb
  obtain ⟨T, count, -, lies⟩ := good.lies h
  exact ⟨_, ⟨good.pos, fun _ l => by grind, good.isLate.comesOn good.pos h gives count fun _ _ _ m la lb => lies (gives m la lb) la lb (Nominal.lies _)⟩, gives⟩

end Good

variable [NeZero d]

theorem ComesOn.unique (h : ComesOn X B p ν τ 𝔞 Φ) {𝔞'} (h' : ComesOn X B p ν τ 𝔞' Φ') (pν : 0 < ν) : ∃ k : ℚ → (UltraPower K late)ˣ,
    ∀ ⦃a b f⦄, (b - a, f) ∈ 𝔞 → (b - a, f) ∈ 𝔞' → p a ≤ τ → p b ≤ τ → B.odd (k (p b)) * Φ a b f = Φ' a b f * B.odd (k (p a)) := by
  obtain ⟨j, ⟨good, self⟩, ⟨P, e, x, g⟩, P', e', x', g'⟩ := (((eventually_good X B pν).and (eventually_good X (.self K F) pν)).and (Eventually.and h h')).exists
  refine (good.change x self x').imp fun k c a b f m m' la lb => ?_
  rw [good.unique x' (g' m' la lb) (c la lb (g m la lb)) la lb, mul_assoc, ← map_mul]; simp

namespace Comes
variable (h : Comes X B p ν τ 𝓢 Φ)
include h

theorem exists_good : ∃ j P e, Good X B ν j ∧ Frames X ν τ j P e ∧ B.Gives (level X ν j) p τ 𝓢.all Φ P e :=
  let ⟨j, good, P, e, k⟩ := ((eventually_good X B h.pos).and h.frames).exists; ⟨j, P, e, good, k⟩

omit [Serves K F] [NeZero d] in
theorem congr (le : 𝓢' ≤ 𝓢) (eq : ∀ a b, ∀ f ∈ 𝓢'.sec (b - a), Φ' a b f = Φ a b f) : Comes X B p ν τ 𝓢' Φ' :=
  ⟨h.pos, fun m l => (eq _ _ _ m).trans (h.zero (le _ m) l), h.frames.mono fun _ ⟨P, e, x, k⟩ => ⟨P, e, x, fun _ _ _ m => eq _ _ _ m ▸ k (le _ m)⟩⟩

theorem isRep (neg : ∀ {a b f}, f ∈ 𝓢.sec (b - a) → p b < p a → f = 0) : IsRep 𝓢 Φ := by
  obtain ⟨j, P, e, good, x, g⟩ := h.exists_good
  have add {a b f f'} (m : f ∈ 𝓢.sec (b - a)) (m' : f' ∈ 𝓢.sec (b - a)) : Φ a b (f + f') = Φ a b f + Φ a b f' := by
    by_cases! l : τ < p a ∨ τ < p b
    · rw [h.zero m l, h.zero m' l, h.zero (add_mem m m') l, add_zero]
    · exact good.unique x (g (add_mem m m') l.1 l.2) ((g m l.1 l.2).add (g m' l.1 l.2)) l.1 l.2
  refine ⟨add, fun {a b c f f'} m m' => ?_⟩
  have both := 𝓢.mul_mem' m m'
  by_cases! la : τ < p a; · rw [h.zero both (.inl la), h.zero m' (.inl la), mul_zero]
  by_cases! lc : τ < p c; · rw [h.zero both (.inr lc), h.zero m (.inr lc), zero_mul]
  by_cases! lb : τ < p b
  · rw [h.zero m (.inl lb), neg m (by linarith), zero_mul, zero_mul]; simpa using add (a := a) (b := c) (zero_mem _) (zero_mem _)
  exact good.unique x (g both la lc) ((g m lb lc).mul (g m' la lb)) la lc

theorem truncate (neg : ∀ {a b f}, f ∈ 𝓢.sec (b - a) → p b < p a → f = 0) (l : τ' ≤ τ) : Comes X B p ν τ' 𝓢 fun a b f => if p b ≤ τ' then Φ a b f else 0 :=
  ⟨h.pos, fun m k => ite_eq_right_iff.2 fun _ => by rw [neg m (by grind), (h.isRep neg).zero], h.frames.mono fun _ ⟨P, e, x, k⟩ =>
    ⟨P, e, fun t i => x t (i.trans l), fun _ _ _ m a b => by simpa only [b, ite_true] using k m (a.trans l) (b.trans l)⟩⟩

theorem shift {a b a' b' f} (m : f ∈ 𝓢.sec (b - a)) (m' : f ∈ 𝓢.sec (b' - a')) (ea : p a = p a') (eb : p b = p b') : Φ a b f = Φ a' b' f := by
  obtain ⟨j, P, e, good, x, g⟩ := h.exists_good
  by_cases! l : τ < p a ∨ τ < p b
  · rw [h.zero m l, h.zero m' (by rwa [← ea, ← eb])]
  · have := g m'; rw [← ea, ← eb] at this; exact good.unique x (g m l.1 l.2) (this l.1 l.2) l.1 l.2

theorem exists_one (a) : ∃ c, Φ a a 1 = B.odd c ∧ (p a ≤ τ → ‖c‖ = ν * max (p a : ℝ) 0 ^ d) ∧
    ∀ ⦃b ζ⦄, UltraPower.map late B.x ζ ∈ 𝓢.sec (b - a) → p a = p b → Φ a b (UltraPower.map late B.x ζ) = ev ζ * B.odd c := by
  obtain ⟨j, P, e, good, x, g⟩ := h.exists_good
  by_cases! l : τ < p a
  · exact ⟨0, by simp [h.zero (𝓢.one_mem' a) (.inl l)], (l.not_ge · |>.elim), fun _ _ m _ => by simp [h.zero m (.inl l)]⟩
  refine ⟨.mk late (e (p a)), ?_, fun _ => (x _ l).rank, fun b ζ m eq => ?_⟩ <;> rw [B.odd_mk]
  · exact good.unique x (g (𝓢.one_mem' a) l l) (.one (good.embeds x l)) l l
  · have := g m; rw [← eq] at this; exact good.unique x (this l l) (.other (good.embeds x l) _) l l

theorem lies : ∃ T : Set Site, T.Countable ∧ ∀ ⦃a b f S⦄, f ∈ 𝓢.sec (b - a) → Lies S f → Lies (even '' S ∪ odd '' T) (Φ a b f) := by
  obtain ⟨j, P, e, good, x, g⟩ := h.exists_good
  obtain ⟨T, count, -, k⟩ := good.lies x
  refine ⟨T, count, fun a b f S m o => ?_⟩
  by_cases! l : τ < p a ∨ τ < p b
  · exact h.zero m l ▸ .of_fixed smul_zero
  · exact k (g m l.1 l.2) l.1 l.2 o

theorem copy {a b f} (σ : 𝔖) (m : f ∈ 𝓢.sec (b - a)) (m' : σ • f ∈ 𝓢.sec (b - a)) : Φ a b (σ • f) = spare σ • Φ a b f := by
  obtain ⟨j, P, e, good, x, g⟩ := h.exists_good
  by_cases! l : τ < p a ∨ τ < p b
  · rw [h.zero m l, h.zero m' l, smul_zero]
  have a₁ (s : F') : spare σ • ev s = ev (σ • s) := (move_smul _ (by simp) s).symm
  have a₂ {R : Type} [OpField R] (s : R) : spare σ • od s = od s := smul_move (by simp) s
  obtain ⟨fix, z, c, rfl, eq, null⟩ := g m l.1 l.2
  refine good.unique x (g m' l.1 l.2) ⟨by rw [← a₂, ← smul_mul', fix], _, _, (UltraPower.smul_mk ..).symm, eq ▸ (UltraPower.smul_mk ..).symm,
    (null.copy (spare σ)).congr fun _ => ?_⟩ l.1 l.2
  simp only [smul_sub, smul_mul', a₁, a₂, map_smul]

theorem unique (h' : Comes X B p ν τ 𝓢 Φ') : ∃ k : ℚ → (UltraPower K late)ˣ,
    ∀ ⦃a b f⦄, f ∈ 𝓢.sec (b - a) → B.odd (k (p b)) * Φ a b f = Φ' a b f * B.odd (k (p a)) :=
  (ComesOn.unique (𝔞 := 𝓢.all) (𝔞' := 𝓢.all) h.frames h'.frames h.pos).imp fun k c a b f m => by
    by_cases! l : τ < p a ∨ τ < p b
    · simp [h.zero m l, h'.zero m l]
    · exact c m m l.1 l.2

omit [Serves K F] [NeZero d] in
theorem conj (k : ℚ → (UltraPower K late)ˣ) (eq : ∀ ⦃a b f⦄, f ∈ 𝓢.sec (b - a) → B.odd (k (p b)) * Φ a b f = Φ' a b f * B.odd (k (p a))) : Comes X B p ν τ 𝓢 Φ' := by
  refine congr (Φ := fun a b f => B.odd (k (p b)) * Φ a b f * B.odd (k (p a))⁻¹.1) ⟨h.pos, fun m l => by simp [h.zero m l], ?_⟩ le_rfl
    fun a b f m => by rw [eq m, mul_assoc, ← map_mul]; simp
  choose u e₁ e₂ using fun t => exists_unit_terms (k t)
  refine h.frames.mono fun j ⟨P, e, x, g⟩ => ⟨fun t m => P t m * emb K F (u t m)⁻¹.1, fun t m => u t m * e t m * (u t m)⁻¹.1, fun t l => ?_, fun a b f m la lb => ?_⟩
  · replace x := x t l
    refine ⟨fun m => by simp [← mul_assoc, mul_assoc _ (e t m) (e t m), x.idem], fun m => ?_, ?_, x.share.mono fun _ => (rank_mul_le_left ..).trans,
      x.le.imp fun m _ _ h => h.mono (singleton_subset_iff.2 (Submodule.mem_span_singleton.2 ⟨.op _, rfl⟩)) Submodule.subset_span,
      x.ge.imp fun m _ _ h => h.mono Submodule.subset_span (singleton_subset_iff.2 (Submodule.mem_span_singleton.2 ⟨.op (u t m).1, by simp [mul_assoc, ← map_mul]⟩))⟩
    · beta_reduce; rw [mul_assoc, ← map_mul, mul_assoc, Units.inv_mul_cancel_left, map_mul, ← mul_assoc, x.fix]
    · rw [mk_mul, mk_mul, e₁, e₂, rank_mul_unit (Units.isUnit _), rank_unit_mul (Units.isUnit _), x.rank]
  obtain ⟨fix, z, c, rfl, eq, null⟩ := g m la lb
  refine ⟨?_, z, fun m => od (B.k (u (p b) m)) * c m * od (B.k (u (p a) m)⁻¹.1), rfl, ?_, (null.mul_right fun m => od (B.k (u (p a) m)⁻¹.1)).congr fun m => ?_⟩
  · rw [← B.odd_mk] at fix ⊢
    rw [mk_mul, mk_mul, e₁, e₂, ← mul_assoc, ← mul_assoc, ← map_mul, Units.inv_mul_cancel_right, map_mul, mul_assoc (B.odd _) (B.odd _), fix]
  · rw [mk_mul, mk_mul, ← oddEmbedding_mk, ← oddEmbedding_mk, ← B.odd_mk, ← B.odd_mk, e₁, e₂, eq]
  · have := congrArg (fun w => od (B.y (P (p b) m)) * od (B.x (B.k w)) * B.x (c m) * od (B.x (B.k (u (p a) m)⁻¹.1))) (u (p b) m).inv_mul
    simp only [map_mul, map_oddEmbedding, B.comm, map_one] at this ⊢; linear_combination (norm := noncomm_ring) -this

end Comes
end FormsAsCovers.Blur.ModuleRanks.Models
