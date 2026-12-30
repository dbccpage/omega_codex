import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.ChainSpans

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Second
open Grand.Limit RamanujanBound Finset Products.Lat Products.Lat.Stage First
open Order.Ideal (principal)

variable {P ι κ : Type} [Divisors P] [Fintype κ] {d j k : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E' : Stage F} {g e o : Point}
  {𝒟 : Family E} {I : E.Part} {Λ γ μ : ℝ}

theorem kernel_le_of (fine : 𝒟.IsFine) (h : 𝒟.Def g I) (z : e .slow = 0) (p : 0 ≤ Λ) (k : ∀ N, exc g N I ≤ Λ * exc (g + e) (span e N) (𝒟.span e I) + γ) :
    𝒟.kernel g e I ⊤ ≤ γ := Frame.le_of_mul_eta Λ fun η q => by
  obtain ⟨N, -, -, -, c, s⟩ := h.exists_kernel fine (.top h.has) le_top z q
  have l : exc (g + e) (span e N) (𝒟.span e I) ≤ η := (excess_mono₂ le_sup_left le_rfl _).trans s
  linarith [k N, c.1, mul_le_mul_of_nonneg_left l p]

theorem kernel_middle {t n} (fine : 𝒟.IsFine) (embeds : 𝒟.Embeds .one μ t n) (l : t ≤ 1) (h : 𝒟.Def g I) (lasts : 𝒟.Lasts .one μ g I ⊤ γ) (z : e .slow = 0) (p : 0 ≤ Λ)
    (last : ∀ N, exc (g + Dir.one.by 1) N (𝒟.span (Dir.one.by 1) I) ≤ Λ * exc (g + Dir.one.by 1 + e) (span e N) (𝒟.span e (𝒟.span (Dir.one.by 1) I)) + γ) :
    𝒟.kernel (g + Dir.one.by t) e (𝒟.span (Dir.one.by t) I) ⊤ ≤ 2 * n * γ := by
  obtain ⟨s, ⟨card, -⟩, k⟩ := embeds g
  replace k := k (Y := fun j => if j = 0 then I else ⊤) (e := fun _ => γ) 1 (monotone_nat_of_le_succ fun _ => by simp)
    (fun _ => by split_ifs; exacts [h, .top h.has]) rfl (by simpa using lasts)
  simp only [sum_range_one, zero_add, one_ne_zero, ite_true, ite_false] at k
  have sum : Dir.one.by t + Dir.one.by (1 - t) = Dir.one.by 1 := (Pi.single_add ..).symm.trans (congrArg _ (add_tsub_cancel_of_le l))
  have γp := lasts.nonneg h le_top
  refine kernel_le_of fine (h.span fine rfl) z (mul_nonneg n.cast_nonneg p) fun N => ?_
  have each (x : E.Scalar (Dir.one.by (1 - t))) : exc (g + Dir.one.by t) N (x.endo.comap (𝒟.span (Dir.one.by 1) I)) ≤
      Λ * exc (g + Dir.one.by t + e) (span e N) (𝒟.span e (𝒟.span (Dir.one.by t) I)) + γ := by
    have le : x.endo.map (𝒟.span (Dir.one.by t) I) ≤ 𝒟.span (Dir.one.by 1) I :=
      x.endo.gc.l_sup.trans_le (sup_le_sup (((map_le_span ..).trans (span_span ..)).trans_eq (by rw [sum])) (x.map_le _))
    have y := x.excess_scalar_map_le (g + Dir.one.by t + e) (span e N) (𝒟.span e (𝒟.span (Dir.one.by t) I))
    rw [add_right_comm _ e, add_assoc g, sum, Endo.map_span] at y
    rw [← x.scalar_excess_map_eq_comap, add_assoc, sum]
    refine (last _).trans ?_
    gcongr; exact (excess_mono₂ le_rfl (fine.map_span_le (fine.scalar x) le e) _).trans y
  have a := (excess_finsetInf_le_sum₂ ..).trans (sum_le_card_nsmul s _ _ fun x _ => each x)
  generalize (s.inf fun x => x.endo.comap (𝒟.span (Dir.one.by 1) I)) = Q at a k
  have b : Sits (g + Dir.one.by t) N (𝒟.span (Dir.one.by t) ⊤) := (sits_top h.has.pos _).mono le_top le_sup_left
  rw [nsmul_eq_mul] at a
  replace a := a.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 card) (add_nonneg (mul_nonneg p (excess_nonneg₃ ..)) γp))
  linarith [b.eq, excess_triangle₃ (g + Dir.one.by t) N (𝒟.span (Dir.one.by t) ⊤ ⊓ Q) (𝒟.span (Dir.one.by t) I), excess_inf_right_le₂ (g + Dir.one.by t) N (𝒟.span (Dir.one.by t) ⊤) Q]

theorem excess_span_span_le_mul (fine : 𝒟.IsFine) (plain : 𝒟.Atom = ⊥) (h : 𝒟.Def g I) (far : ∀ i, d * (e i : ℝ) ≤ 1 * o i) (A) :
    exc (g + o + e) (span (o + e) I) (span e A) ≤ (d + 1) * exc (g + o) (span o I) A := le_of_forall_pos_le_add fun η p => by
  obtain ⟨g₀, δ, J, N, rfl, -, j, spans, le, near, -, t, m, -, gen⟩ := h.exists_module fine plain {o + e} p
  choose z k using fun n => exists_divides (E.Y n) (F.convex_deg e n)
  let x i : E.Scalar e := ⟨(z · i), fun n => (k n).mem i⟩
  have a : Sits (g₀ + δ + o) (principal N) (span o I) := (add_assoc g₀ δ o ▸ (Agree.of_gap (spans _)).le).trans ((agree_span fine j δ o).le.mono le_rfl (span_mono o le))
  have b : Sits (g₀ + δ + o + e) (principal N) (principal (univ.sup fun i => (x i).endo.push N)) := sits_of_rows fun n => by
    have := (k n).gen (u := d • F.deg e n) (V := (N n).1 (t • F.deg g₀ n)) (c := F.deg (g₀ + δ + o) n) (conv (Divisors.add_mem (F.convex_sub far n)
      (Divisors.add_mem (F.convex_deg δ n) (Divisors.smul_mem (sub_nonneg.2 m.2.le) (F.convex_deg g₀ n)))) (by simp only [F.deg_add]; push_cast; module)) (F.deg_add ..).symm
    rw [gen n] at this
    exact this.trans (iSup_le fun i => ((x i).push_apply N (F.deg_add ..).symm).ge.trans (le_sup (f := fun i => (x i).endo.push N) (mem_univ i) n _))
  rw [apply_sup_eq_sup_comp (fun N => principal N) principal_sup Order.Ideal.principal_bot] at b
  have c := (b.excess_le_excess₂ (.of_le (le_refl (span e A)))).trans ((excess_finsetSup_le_sum₂ ..).trans (sum_le_card_nsmul _ _ (exc (g₀ + δ + o) (span o I) A) fun i _ =>
    (excess_mono₂ (Endo.map_principal ..).ge (map_le_span (x i) A) _).trans (((x i).excess_scalar_map_le ..).trans (a.excess_le_excess₂ (.of_le le_rfl)))))
  replace near := near _ (mem_singleton_self _)
  rw [← add_assoc] at near
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ] at c
  linarith [excess_triangle₃ (g₀ + δ + o + e) (span (o + e) I) (principal N) (span e A)]

theorem grid_one (q a) : grid q a 0 0 = Dir.one.by (a / q) := by simp [grid]
theorem grid_two (q b) : grid q 0 b 0 = Dir.two.by (b / (2 * q)) := by simp [grid]

variable {K : Rounding F.first} {K' : Rounding F.second} {Δ : Deform F} {c : Lat.Copy E E'} {v : ℝ} {π : ∀ n, Shifted (E.M n) 0} {b : Bounds d}
  {J : ℕ → (K.on E).Part} {N : ℕ → (K.on E).Sub} {I T : (K.on (K'.on E')).Part}

variable (K' Δ c J k) in
def IsLeast (g o : Point) (j : ℕ) (v γ : ℝ) : Prop := ∀ ⦃A⦄, (K.family (K'.on E')).Def (g + o) A → (K.both K' E').bot ≤ A → Sits (g + o) A (shown K' c g o (J k)) →
  penalisedRank Δ (K.family (K'.on E')) (g + o) v (shown K' c g o (J j)) ≤ penalisedRank Δ (K.family (K'.on E')) (g + o) v A + γ

namespace Chain
variable (h : Chain K' g k π J N)
include h

theorem spans (a : Agree (g + o) I (shown K' c g o (J j))) (x : Flat o) (y : Flat e) : Agree (g + o + e) ((K.both K' E').span e I) (shown K' c g (o + e) (J j)) :=
  ((a.span e).sup (.refl _)).trans (span_shown K' c (h.isDef j) x y)

variable [∀ E, Δ.Fits (K.family E)] [Δ.Fits (K.both K' E')] (good : K.IsGood b) (good' : K'.IsGood b) (x : Flat o) (l : j ≤ k) (slope : (steep d)⁻¹ ≤ v) (p : 0 ≤ γ)
include good good' x l slope p

theorem best {r} (eq : g + o = r) (least : IsLeast k K' Δ c J g o j v γ) (i : (K.both K' E').Def r I) (a : Agree r I (shown K' c g o (J j))) (t : Agree r T (shown K' c g o (J k))) :
    Best Δ (K.both K' E') r v T I ((3 * d + 4) * γ) ∧ (K.both K' E').Lasts .one (3 * (d + 1))⁻¹ r I ⊤ γ := by
  subst eq
  have lasts := (h.lasts c good good' x l slope p least).congr (by positivity) (h.def_shown c x j) a.symm.gap
  refine ⟨⟨i, (a.le.mono le_rfl (h.shown_mono c o l)).trans t.ge, fun A n s => ?_⟩, lasts_sub Rounding.def_of_both (fine K _) (K.isFine_both K' E') lasts i⟩
  linarith [objective_sub_le_of_lasts (Δ := Δ) Rounding.def_of_both i n lasts v, least (Rounding.def_of_both n) (n.bot_le (K.isFine_both K' E')) (s.trans t.le),
    value_congr₂ Δ (Rounding.def_of_both i) (h.def_shown c x j) a.le a.ge v]

set_option maxHeartbeats 800000 in
theorem isEnd {q n : ℕ} (φ : κ → F.Monomial (Dir.two.by 1)) (far : d ≤ o .two) (embeds : ∀ a ≤ q, ∃ m ≤ n, (K.both K' E').Embeds .one (3 * (d + 1))⁻¹ (a / q) m)
    (least : ∀ b ≤ 2 * q, IsLeast k K' Δ c J g (o + grid q 0 b 0) j v γ)
    (socle : ∀ a ∈ ({0, 1} : Finset ℚ≥0), letI I := principal ((N j).inner K'.toMult) ⊔ (K.both K' E).bot; exc (g + (o + Dir.one.by a)) (joint φ I) I ≤ γ)
    (i : (K.both K' E').Def (g + o) I) (a : Agree (g + o) I (shown K' c g o (J j))) (t : Agree (g + o) T (shown K' c g o (J k))) :
    IsEnd Δ (K.both K' E') (g + o) q (Fintype.card κ + (d + 1)) v T I ((3 * d + 4 + 2 * n) * γ) := by
  have both := K.isFine_both K' E'
  have dp := mul_nonneg (d.cast_nonneg (α := ℝ)) p; have np := mul_nonneg (n.cast_nonneg (α := ℝ)) p
  have row b (m : b ≤ 2 * q) := have y : Flat (grid q 0 b 0) := grid_two q b ▸ flat_two _
    h.best good good' (x.add y) l slope p (add_assoc ..).symm (least b m) (i.span both y.1) (h.spans a x y) (h.spans t x y)
  have one : (1 : ℝ) ≤ Fintype.card κ + (d + 1) := by norm_cast; omega
  have outer s (m : s ∈ ({0, 1} : Finset ℚ≥0)) A : exc (g + o + Dir.one.by s) A ((K.both K' E').span (Dir.one.by s) I) ≤ (Fintype.card κ + (d + 1)) *
      exc (g + o + Dir.one.by s + Dir.two.by 1) (span (Dir.two.by 1) A) ((K.both K' E').span (Dir.two.by 1) ((K.both K' E').span (Dir.one.by s) I)) + γ := by
    have u := h.spans a x (flat_one s)
    rw [add_assoc g] at u ⊢
    rw [(Agree.refl A).exc u, (Agree.refl _).exc (h.spans u (x.add (flat_one s)) (flat_two 1))]
    exact (h.monomials_nearly_injective_copy c good good' l (x.add (flat_one s)) (flat_two 1) φ A).trans (add_le_add le_rfl (socle s m))
  refine ⟨fun b m => (row b m).1.mono (by linarith), fun b m => (row b m).2.mono (by linarith), fun s m => ?_, fun A _ _ _ => ?_, fun A => ?_⟩
  · obtain ⟨r, le, emb⟩ := embeds s m
    have first := (row 0 (Nat.zero_le _)).2
    rw [show grid q 0 0 0 = 0 by simp [grid], add_zero, i.span_zero both] at first
    rw [grid_one]
    refine (kernel_middle both emb (div_le_one_of_le₀ (mod_cast m) (by positivity)) i first rfl (by positivity) (outer 1 (by simp))).trans ?_
    linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 le) p]
  · have u := outer 0 (by simp) A
    rw [show Dir.one.by 0 = 0 by simp, add_zero, i.span_zero both] at u
    rw [inv_mul_le_iff₀ (by positivity), mul_add]
    exact u.trans (add_le_add (mul_le_mul_of_nonneg_left (excess_mono₂ le_sup_left le_rfl _) (by positivity)) (.trans (by linarith) (le_mul_of_one_le_left (by positivity) one)))
  · have z : Flat 0 := ⟨rfl, rfl, rfl⟩
    have u := span_shown K' c (h.isDef j) z x
    have w := span_shown K' c (h.isDef j) z (x.add (flat_two 1))
    have key := excess_span_span_le_mul (e := Dir.two.by 1) (o := o) (fine K _) rfl (h.def_shown c z j) (fun i => by cases i <;> simp <;> first | exact_mod_cast far | positivity) A
    rw [add_zero] at u w key
    rw [zero_add] at u w
    rw [← add_assoc] at w
    rw [((h.spans a x (flat_two 1)).trans w.symm).exc (.refl _), (a.trans u.symm).exc (.refl A)]
    refine (excess_sup_sup_le₂ ..).trans (add_le_add (key.trans ?_) ((excess_self₂ ..).trans_le (by positivity)))
    exact mul_le_mul (by simp) (excess_mono₂ le_sup_left le_rfl _) (excess_nonneg₃ ..) (by positivity)

end Chain
end FormsAsCovers.Summit.Products.Second
