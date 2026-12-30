import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.RoundedMinimisers

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Second
open Grand.Limit RamanujanBound Finset Products.Lat Products.Lat.Stage First
open Order.Ideal (principal)

variable {P ι κ : Type} [Divisors P] [Fintype κ] {d j k : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E' : Stage F} {g e o : Point}
  {K : Rounding F.first} (K' : Rounding F.second) {Δ : Deform F} (c : Lat.Copy E E') {τ ω m γ : ℝ} {u : ℕ → ℝ} {π : ∀ n, Shifted (E.M n) 0} {b : Bounds d}
  {J : ℕ → (K.on E).Part} {N : ℕ → (K.on E).Sub}

structure Flat (o : Point) : Prop where
  slow : o .slow = 0
  round : o .round = 0
  rest : o .rest = 0

theorem Flat.add (h : Flat o) (k : Flat e) : Flat (o + e) := ⟨by simp [h.1, k.1], by simp [h.2, k.2], by simp [h.3, k.3]⟩
theorem flat_one (t) : Flat (Dir.one.by t) := ⟨rfl, rfl, rfl⟩
theorem flat_two (t) : Flat (Dir.two.by t) := ⟨rfl, rfl, rfl⟩

structure Chain (g : Point) (k : ℕ) (π : ∀ n, Shifted (E.M n) 0) (J : ℕ → (K.on E).Part) (N : ℕ → (K.on E).Sub) : Prop where
  has : (K.both K' E).Has g
  isProj : IsProj π
  isDef (j : ℕ) : (K.family E).Def g (J j)
  mono : Monotone J
  zero : J 0 = (K.family E).bot
  last : J k = crown K π
  agree ⦃j : ℕ⦄ ⦃o : Point⦄ : j ≤ k → Flat o → Agree (g + o) (principal (N j)) ((K.family E).span o (J j))

def imageKernelExcessLeak (g : Point) (N : (K.on E).Sub) : ℝ := exc g (principal (N.inner K'.toMult) ⊓ (K.both K' E).bot) (images K (K'.endo E) univ (principal (N.inner K'.toMult)))

def joint (φ : κ → F.Monomial e) (I : E.Part) : E.Part := univ.inf fun i => (E.monomial (some (φ i))).endo.comap I

def shown (g o : Point) (I : (K.on E).Part) : (K.on (K'.on E')).Part :=
  (copy K (c.pow K'.toMult)).map (g + o) (Part.inner K'.toMult ((K.family E).span o I)) ⊔ (K.both K' E').bot

theorem agree_inner {I I' : (K.on E).Part} (h : Agree g I I') (m) : Agree g (Part.inner m I) (Part.inner m I') := ⟨h.le.inner, h.ge.inner⟩

theorem agree_map {𝒟 : Family E} {𝒟' : Family E'} (t : Transfer 𝒟 𝒟') {I I'} (i : 𝒟.Def g I) (i' : 𝒟.Def g I') (h : Agree g I I') : Agree g (t.map g I) (t.map g I') :=
  ⟨(t.exc i i').trans_le h.le, (t.exc i' i).trans_le h.ge⟩

theorem agree_twice {𝒟 : Family E} (fine : 𝒟.IsFine) {I} (i : 𝒟.Def g I) (o e) : Agree (g + o + e) (𝒟.span (o + e) I) (𝒟.span e (𝒟.span o I)) :=
  ((agree_span fine i o e).sup (.refl _)).trans (.of_eq (span_sup_bot e _).symm)

theorem span_shown {I} (i : (K.family E).Def g I) (x : Flat o) (y : Flat e) : Agree (g + o + e) ((K.both K' E').span e (shown K' c g o I)) (shown K' c g (o + e) I) := by
  have a := i.span (fine K E) x.slow
  have b := i.span (fine K E) (x.add y).slow
  rw [← add_assoc] at b
  have s := Agree.of_gap ((copy K (c.pow K'.toMult)).span y.1 y.2 y.3 (Rounding.def_inner _ a))
  rw [← inner_spans] at s
  rw [shown, shown, span_sup_bot, ← add_assoc]
  refine .trans (.of_eq ?_) (((agree_map (copy K (c.pow K'.toMult)) (Rounding.def_inner _ b) (Rounding.def_inner _ (a.span (fine K E) y.slow))
    (agree_inner (agree_twice (fine K E) i o e) _)).trans s).symm.sup (.refl _))
  exact ((sup_assoc ..).trans (congrArg _ (sup_of_le_right (bot_le_both (K := K) K' E')))).symm

theorem stays_congr [∀ E, Δ.Fits (K.family E)] {T T' I : (K.on E).Part} {v} (h : Stays K Δ g v T I γ) (t : (K.family E).Def g T') (a : Agree g T T') : Stays K Δ g v T' I γ :=
  fun _ c p => let ⟨_, _, x, y, z⟩ := h c p; let ⟨_, w⟩ := exists_copies c t; ⟨_, _, w, y, best_congr z z.isDef ⟨x.sits_of w a.le, w.sits_of x a.ge⟩ (.refl _)⟩

namespace Chain
variable {K'} (h : Chain K' g k π J N)
include h

theorem def_span (x : Flat o) (j) : (K.family (K'.on E)).Def (g + o) (Part.inner K'.toMult ((K.family E).span o (J j))) := Rounding.def_inner _ ((h.isDef j).span (fine K E) x.slow)

theorem def_rel (E' o) : (K.family (K'.on E')).Def (g + o) (K.both K' E').bot := Rounding.def_of_both (.bot (Family.Has.add (𝒟 := K.both K' E') h.has o))

theorem def_shown (x : Flat o) (j) : (K.family (K'.on E')).Def (g + o) (shown K' c g o (J j)) := ((copy K _).isDef (h.def_span x j)).sup (h.def_rel E' o)

theorem span_mono (o) : Monotone fun j => Part.inner K'.toMult ((K.family E).span o (J j)) := (inner_mono _).comp (((K.family E).span_mono o).comp h.mono)

theorem shown_mono (o) : Monotone fun j => shown K' c g o (J j) := fun _ _ l => sup_le_sup_right ((copy K _).mono _ (h.span_mono o l)) _

theorem top (o) : Agree (g + o) (crown K π) ((K.family E).span o (J k)) := h.last ▸ (isModule_crown K π (h.isDef 0).has).span (fine K E) o

theorem module (l : j ≤ k) (x : Flat o) : Agree (g + o) (principal ((N j).inner K'.toMult)) (Part.inner K'.toMult ((K.family E).span o (J j))) :=
  inner_principal K'.toMult (N j) ▸ agree_inner (h.agree l x) _

theorem shown_top (x : Flat o) : Agree (g + o) (shown K' c g o (J k)) (crown (E := K'.on E') K (fun n => (c.hom (π n)).pow _) ⊔ (K.both K' E').bot) := by
  have t := copies_inner (copies_crown c π ((h.isDef 0).has.add o)) K'.toMult
  rw [← inner_crown K'.toMult fun n => c.hom (π n)]
  exact ((agree_map (copy K (c.pow K'.toMult)) (h.def_span x k) t.source (agree_inner (h.top o).symm _)).trans t.agree).sup (.refl _)

theorem excess_le_mul_excess_span (good : K.IsGood b) (good' : K'.IsGood b) (x : Flat o) (y : Flat e) (A) :
    exc (g + o) A (shown K' c g o (J k)) ≤ (d + 1) * exc (g + o + e) (span e A) (shown K' c g (o + e) (J k)) := by
  have t := h.shown_top c (x.add y)
  rw [← add_assoc] at t
  rw [(Agree.refl A).exc (h.shown_top c x), (Agree.refl _).exc t]
  exact Second.excess_le_modulo_summand good good' (h.isProj.copy c) (Family.Has.add (𝒟 := K.both K' E') h.has o) e A

set_option maxHeartbeats 800000 in
theorem monomials_nearly_injective_copy (good : K.IsGood b) (good' : K'.IsGood b) (l : j ≤ k) (x : Flat o) (y : Flat e) (φ : κ → F.Monomial e) (A) :
    letI I := principal ((N j).inner K'.toMult) ⊔ (K.both K' E).bot
    exc (g + o) A (shown K' c g o (J j)) ≤ (Fintype.card κ + (d + 1)) * exc (g + o + e) (span e A) (shown K' c g (o + e) (J j)) + exc (g + o) (joint φ I) I := by
  obtain ⟨T, t⟩ := exists_copies (c.pow K'.toMult) (h.def_span x k)
  obtain ⟨I, i⟩ := exists_copies (c.pow K'.toMult) (h.def_span x j)
  obtain ⟨I', i'⟩ := exists_copies (c.pow K'.toMult) (h.def_span (x.add y) j)
  have rel o := Copy.Tracks.principal ((c.maps_both K K').base (h.has.add o))
  have a := i'.tracks.sup (rel _)
  have a' := (h.module l (x.add y)).ge.sup (.of_le (le_refl (K.both K' E).bot))
  have s : Agree _ (shown K' c g (o + e) (J j)) _ := i'.agree.sup (.refl (K.both K' E').bot)
  have top := (h.excess_le_mul_excess_span c good good' x y A).trans (mul_le_mul_of_nonneg_left (excess_mono₂ le_rfl (h.shown_mono c _ l) _) (by positivity))
  rw [← add_assoc] at a a' s
  rw [shown, (Agree.refl A).exc (t.agree.sup (.refl _)), (Agree.refl _).exc s] at top
  rw [shown, (Agree.refl A).exc (i.agree.sup (.refl _)), (Agree.refl _).exc s]
  generalize Part.inner K'.toMult ((K.family E).span (o + e) (J j)) = V at a a'
  let R := (K.both K' E').bot
  have q : ((c.pow K'.toMult).pow K.toMult).Tracks (g + o) (joint φ (V ⊔ (K.both K' E).bot)) (joint φ (I' ⊔ R)) ∧
      Sits (g + o) (joint φ (V ⊔ (K.both K' E).bot)) (joint φ (principal ((N j).inner K'.toMult) ⊔ (K.both K' E).bot)) := by
    unfold joint
    induction (univ : Finset κ) using Finset.cons_induction with
    | empty => exact ⟨tracks_top (h.has.add o).pos, .of_le le_rfl⟩
    | cons p s _ k => simp only [inf_cons]; exact ⟨(a.comap (Copy.takes_monomial _ _) (h.has.add o).pos).inf k.1, (a'.comap _).inf k.2⟩
  have le : R ≤ joint φ (I' ⊔ R) := Finset.le_inf fun _ _ => (Endo.gc _).le_u ((Scalar.map_le ..).trans le_sup_right)
  have same {Y Y'} (k : ((c.pow K'.toMult).pow K.toMult).Tracks (g + o) Y Y') (l : R ≤ Y') : exc (g + o) (T ⊔ R) Y' = _ :=
    .trans (by rw [excess_sup_left₂, sup_of_le_right l, excess_eq_zero_of_le l, add_zero]) (t.exc k ((bot_le_both K' E').trans l))
  have u := same (q.1.inf (i.tracks.sup (rel o))) (le_inf le le_sup_right)
  rw [excess_inf_right₂, excess_inf_right₂, same q.1 le, add_right_inj] at u
  have v : exc (g + o) ((T ⊔ R) ⊓ joint φ (I' ⊔ R)) (I ⊔ R) ≤ _ := u.trans_le ((q.2.mono inf_le_right le_rfl).excess_le_excess₂ ((h.module l x).le.sup (.of_le (le_refl (K.both K' E).bot))))
  have w : exc (g + o) A (joint φ (I' ⊔ R)) ≤ _ := excess_inf_comap_le_card_mul _ (g + o) A (I' ⊔ R)
  linarith [excess_triangle₃ (g + o) A ((T ⊔ R) ⊓ joint φ (I' ⊔ R)) (I ⊔ R), excess_inf_right_le₂ (g + o) A (T ⊔ R) (joint φ (I' ⊔ R))]

variable [fits : ∀ E, Δ.Fits (K.family E)]

set_option maxHeartbeats 800000 in
theorem least (prep : c.IsPrepared) (eq : ∀ n, K'.ν n = K'.q n) (x : Flat e) (sum : e + Dir.two.by K'.e = o)
    (stays : ∀ j ≤ k, ∀ r ∈ [e, o], Stays K Δ (g + r) (u j) (crown K π) ((K.family E).span r (J j)) τ) (strict : ∀ j ≤ k, imageKernelExcessLeak K' (g + o) (N j) ≤ τ)
    (mem : ∀ j ≤ k, u j ∈ Set.Icc 0 (steep d)) (up : ∀ j < k, u (j + 1) - u j ∈ Set.Icc 0 ω) (ωp : 0 ≤ ω) {A} (n : (K.family (K'.on E')).Def (g + o) A)
    (l : (K.both K' E').bot ≤ A) (s : Sits (g + o) A (shown K' c g o (J k))) (i : j ≤ k) : penalisedRank Δ (K.family (K'.on E')) (g + o) (u j) (shown K' c g o (J j)) ≤
      penalisedRank Δ (K.family (K'.on E')) (g + o) (u j) A + (ω * (part (E := K'.on E) K fun n => (π n).pow _).size (g + o) + (k * (steep d + 3) + 1) * ((d + 1) * τ)) := by
  have y : Flat o := sum ▸ x.add (flat_two _)
  have key := @minimiser_copy_bound P ι _ d k _ X H F (K'.on E) (K'.on E') (g + e) (Dir.two.by K'.e) K Δ (c.pow K'.toMult) (K.both K' E).bot (K.both K' E').bot τ ω u (fun n => (π n).pow _) _
  rw [add_assoc g, sum] at key
  have top o := inner_crown (K := K) K'.toMult π ▸ agree_inner (h.top o) K'.toMult
  have img {I I'} (h : Sits (g + e) I I') := sits_images (K := K) (f := K'.endo E) (fun _ => rfl) h univ
  simp only [add_assoc g, sum] at img
  refine (key (fun n a c v => funext fun j => h.isProj n a c (v j)) (f := K'.endo E) (fun _ => rfl) rfl (h.span_mono e) (h.span_mono o) (h.def_span x) (h.def_span y)
    (fun j l => (best_inner (stays j l e (by simp)) prep eq).lows)
    (fun j l => best_inner (stays_congr (stays j l o (by simp)) ((h.isDef k).span (fine K E) y.slow) (h.top o)) prep eq) mem up (h.def_rel E o) (h.def_rel E' o)
    (.principal ((c.maps_both K K').base (h.has.add o))) (both_bot K' E).ge (fun j l => ?_) (fun j l => ?_) ?_ (top o).symm
    ((img (top e).le).mono (proj_rel K' π) le_rfl) n l s i).trans ?_
  · exact ((img (h.module l x).ge).mono le_rfl (images_inner K' _)).trans ((h.module l y).le.sup_le (.of_le ((h.def_span y j).bot_le (fine K _))))
  · exact (((h.module l y).ge.inf (.of_le le_rfl)).excess_le_excess₂ (img (h.module l x).le)).trans (strict j l)
  · exact .of_le (by simp only [h.zero, Family.span_bot, inner_bot, le_rfl])
  · gcongr
    exact ((top o).ge.excess_le_excess₂ (.of_le ((h.def_span y 0).bot_le (fine K _)))).trans (excess_crown_le_size ..)

theorem lasts (good : K.IsGood b) (good' : K'.IsGood b) (x : Flat o) (l : j ≤ k) {v} (slope : (steep d)⁻¹ ≤ v) (p : 0 ≤ γ)
    (least : ∀ ⦃A⦄, (K.family (K'.on E')).Def (g + o) A → (K.both K' E').bot ≤ A → Sits (g + o) A (shown K' c g o (J k)) →
      penalisedRank Δ (K.family (K'.on E')) (g + o) v (shown K' c g o (J j)) ≤ penalisedRank Δ (K.family (K'.on E')) (g + o) v A + γ) :
    (K.family (K'.on E')).Lasts .one (3 * (d + 1))⁻¹ (g + o) (shown K' c g o (J j)) ⊤ γ := by
  refine ((lasts_of_least (h.def_shown c x j) slope p fun A n a b => least n (le_sup_right.trans a) (.of_le b)).trans (e' := 0) (fun A n _ _ => ?_)
    (h.def_shown c x k) (h.shown_mono c o l) le_top).mono (add_zero γ).le
  have s : Sits (g + o + Dir.one.by 1) ((K.family (K'.on E')).span (Dir.one.by 1) (shown K' c g o (J k))) _ :=
    (span_shown K' c (h.isDef k) x (flat_one 1)).le.mono (sup_le_sup_left (bot_le_both K' E') _) le_rfl
  rw [add_zero, inv_mul_le_iff₀ (by positivity)]
  exact (h.excess_le_mul_excess_span c good good' x (flat_one 1) A).trans (mul_le_mul (by linarith [d.cast_nonneg (α := ℝ)]) ((Sits.of_le le_sup_left).excess_le_excess₂ s) (excess_nonneg₃ ..) (by positivity))

end Chain
end FormsAsCovers.Summit.Products.Second
