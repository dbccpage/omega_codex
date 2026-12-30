import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.MinimiserPowers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.RegularRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.StrictQuotient

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Second
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Products.Lat Products.Lat.Stage First
open Order.Ideal (principal)

variable {P ι κ : Type} [Divisors P] {d k : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E' : Stage F} {g e : Point}
  {K : Rounding F.first} {Δ : Deform F} (c : Lat.Copy E E') {I J T R B : (K.on E).Part} {R' : (K.on E').Part} {v τ ω m : ℝ} {u : ℕ → ℝ} {π : ∀ n, Shifted (E.M n) 0}

theorem sits_sharp {f : E.Endo e} (s : f.shift = F.deg e) {I J} (h : Sits g I J) : Sits (g + e) (f.map I) (f.map J) :=
  (Endo.endo_excess_map_eq_comap s ..).trans_le (h.mono le_rfl (f.gc.le_u_l J))

theorem sharp_proj (π : ∀ n, Shifted (E.M n) 0) : (proj π).shift = F.deg 0 := funext fun n => (F.deg_zero n).symm

theorem sits_proj (p : IsProj π) (a : Agree g T (crown K π)) : Sits g T (((proj π).pow K.toMult).map T ⊔ (K.family E).bot) := by
  refine a.le.trans (.sup (.trans ?_ (add_zero g ▸ sits_sharp (f := (proj π).pow K.toMult) (sharp_proj π) (a.ge.mono le_sup_left le_rfl))) (.of_le le_rfl))
  rw [Endo.map_principal]
  refine sits_of_rows fun n v m => (Shifted.map_apply ((π n).pow _) (add_zero _) _).ge ⟨v, m, ?_⟩
  obtain ⟨w, rfl⟩ := (summand_apply (E := K.on E) _ n _).le m
  exact p.pow K n _ (F.convex_deg ..) w

variable (K) in
def images (f : κ → E.Endo e) (s : Finset κ) (I : (K.on E).Part) : (K.on E).Part := (s.sup fun l => ((f l).pow K.toMult).map I) ⊔ (K.family E).bot

theorem images_mono (f : κ → E.Endo e) (s) : Monotone (images K f s) := fun _ _ l => sup_le_sup_right (sup_mono_fun fun _ _ => (Endo.gc _).monotone_l l) _

theorem images_cons (f : κ → E.Endo e) {s l} (h) : images K f (.cons l s h) I = ((f l).pow K.toMult).map I ⊔ (K.family E).bot ⊔ images K f s I := by
  rw [images, sup_cons, sup_sup_distrib_right]; rfl

theorem images_empty (f : κ → E.Endo e) : images K f ∅ I = (K.family E).bot := bot_sup_eq _

theorem sits_images {f : κ → E.Endo e} (sharp : ∀ l, (f l).shift = F.deg e) (h : Sits g I J) (s) : Sits (g + e) (images K f s I) (images K f s J) := by
  induction s using Finset.cons_induction with
  | empty => rw [images_empty, images_empty]; exact .of_le le_rfl
  | cons l s _ k => rw [images_cons, images_cons]; exact ((sits_sharp (f := (f l).pow K.toMult) (sharp l) h).sup (.of_le le_rfl)).sup k

theorem copies_sup {I' J'} (h : Copies c g I I') (k : Copies c g J J') : Copies c g (I ⊔ J) (I' ⊔ J') := ⟨h.1.sup k.1, h.2.sup k.2, h.3.sup k.3,
  (h.4.sup k.4).mono le_rfl (by rw [(c.corner.pow K.toMult).gc.l_sup, sup_sup_distrib_right _ (Endo.map _ J')])⟩

theorem excess_copy_map_eq_of_tracks (h : (K.family E).Def g I) (t : (c.pow K.toMult).Tracks g R R') (l : (K.family E').bot ≤ R') : exc g ((copy K c).map g I) R' = exc g I R :=
  let ⟨_, k⟩ := exists_copies c h; (k.agree.exc (.refl _)).trans (k.exc t l)

variable [fits : ∀ E, Δ.Fits (K.family E)]

theorem lows_of_agree (h : IsLowSubspace Δ (K.family E) g v I τ) (j : (K.family E).Def g J) (a : Agree g I J) : IsLowSubspace Δ (K.family E) g v J τ := ⟨j, fun N n => by
  rw [value_congr₂ Δ (j.sup n) (h.isDef.sup n) (a.sup (.refl N)).ge (a.sup (.refl N)).le]; exact h.le n⟩

theorem def_and_lows_images (h : (K.family E).Def g I) (low : IsLowSubspace Δ (K.family E') g v ((copy K c).map g I) τ) {f : κ → E.Endo e} (sharp : ∀ l, (f l).shift = F.deg e)
    (z : e .slow = 0) (s) : (K.family E).Def (g + e) (images K f s I) ∧ IsLowSubspace Δ (K.family E') (g + e) v ((copy K c).map (g + e) (images K f s I)) (#s * τ) := by
  suffices ∃ B, Copies c (g + e) (images K f s I) B ∧ IsLowSubspace Δ (K.family E') (g + e) v B (#s * τ) from
    let ⟨_, a, b⟩ := this; ⟨a.source, lows_of_agree b ((copy K c).isDef a.source) a.agree.symm⟩
  obtain ⟨I', i⟩ := exists_copies c h
  induction s using Finset.cons_induction with
  | empty =>
    rw [images_empty]
    exact ⟨_, ⟨.bot (h.has.add e), .bot (i.isDef.has.add e), tracks_bot (h.has.add e), .of_le le_sup_right⟩, (IsLowSubspace.bot (i.isDef.has.add e)).mono (by simp)⟩
  | cons l s _ k =>
    obtain ⟨B, a, b⟩ := k
    rw [images_cons]
    exact ⟨_, copies_sup c (copies_map h i.isDef i.tracks (sharp l) z) a, (((lows_of_agree low i.isDef i.agree).map (op K _) z).sup b).mono (by rw [card_cons]; push_cast; linarith)⟩

theorem φ_congr (i : (K.family E).Def g I) (j : (K.family E).Def g J) (a : Agree g I J) : Δ.φ (K.family E) g I = Δ.φ (K.family E) g J := by
  simpa [penalisedRank] using value_congr₂ Δ i j a.le a.ge 0

theorem split_copy (p : IsProj π) (t : (K.family E).Def g T) (a : Agree g T (crown K π)) (r : (K.family E).Def g R) (r' : (K.family E').Def g R')
    (tracks : (c.pow K.toMult).Tracks g R R') (b : (K.family E).Def g B) (into : Sits g (((proj π).pow K.toMult).map R) B) : letI φ := Δ.φ (K.family E') g
    φ ((copy K c).map g T) + φ R' ≤ φ ((copy K c).map g T ⊔ R') + φ ((copy K c).map g B) := by
  obtain ⟨T', x⟩ := exists_copies c t
  obtain ⟨B', y⟩ := exists_copies c b
  have u := copies_map t x.isDef x.tracks (sharp_proj π) rfl
  have v := copies_map r r' tracks (sharp_proj π) rfl
  rw [add_zero] at u v
  rw [φ_congr ((copy K c).isDef t) x.isDef x.agree, φ_congr ((copy K c).isDef b) y.isDef y.agree,
    φ_congr (((copy K c).isDef t).sup r') (x.isDef.sup r') (x.agree.sup (.refl _))]
  exact φ_split (op K (c.endo (proj π))) x.isDef r' y.isDef (x.sits_of u (sits_proj p a))
    ((v.sits_of y (into.sup_le (.of_le (b.bot_le (fine K E))))).mono le_sup_left le_rfl)

set_option maxHeartbeats 800000 in
theorem minimiser_copy_bound (p : IsProj π) {U V : ℕ → (K.on E).Part} {f : Fin (d + 1) → E.Endo e} (sharp : ∀ l, (f l).shift = F.deg e) (z : e .slow = 0) (mono : Monotone U) (mono' : Monotone V)
    (def₀ : ∀ j, (K.family E).Def g (U j)) (def₁ : ∀ j, (K.family E).Def (g + e) (V j)) (low : ∀ j ≤ k, IsLowSubspace Δ (K.family E') g (u j) ((copy K c).map g (U j)) τ)
    (best : ∀ j ≤ k, Best Δ (K.family E') (g + e) (u j) ((copy K c).map (g + e) (V k)) ((copy K c).map (g + e) (V j)) τ)
    (mem : ∀ j ≤ k, u j ∈ Set.Icc 0 (steep d)) (up : ∀ j < k, u (j + 1) - u j ∈ Set.Icc 0 ω) (r : (K.family E).Def (g + e) R) (r' : (K.family E').Def (g + e) R')
    (tracks : (c.pow K.toMult).Tracks (g + e) R R') (le : images K f univ ⊤ ≤ R) (sits : ∀ j ≤ k, Sits (g + e) (images K f univ (U j)) (V j))
    (strict : ∀ j ≤ k, exc (g + e) (V j ⊓ R) (images K f univ (U j)) ≤ τ) (zero : Sits (g + e) (V 0) (K.family E).bot) (last : Agree (g + e) (V k) (crown K π))
    (into : Sits (g + e) (((proj π).pow K.toMult).map R) (images K f univ (U k))) {N} (n : (K.family E').Def (g + e) N) (l : R' ≤ N)
    (s : Sits (g + e) N ((copy K c).map (g + e) (V k) ⊔ R')) {j} (i : j ≤ k) : penalisedRank Δ (K.family E') (g + e) (u j) ((copy K c).map (g + e) (V j) ⊔ R') ≤
      penalisedRank Δ (K.family E') (g + e) (u j) N + (ω * exc (g + e) (V k) (V 0) + (k * (steep d + 3) + 1) * ((d + 1) * τ)) := by
  have b j (l : j ≤ k) := def_and_lows_images c (def₀ j) (low j l) sharp z univ
  have big : τ ≤ (d + 1) * τ := le_mul_of_one_le_left (low j i).nonneg (by simp)
  have bot := r'.bot_le (fine K E')
  rw [← (copy K c).exc (def₁ k) (def₁ 0)]
  refine minimiser_quotient_bound (V := fun j => (copy K c).map (g + e) (V j)) (B := fun j => (copy K c).map (g + e) (images K f univ (U j))) (((copy K c).mono _).comp mono')
    (((copy K c).mono _).comp ((images_mono f _).comp mono)) (fun j l => (best j l).mono big) (fun j l => (b j l).2.mono (by simp)) mem up r' (fun j l => ?_) (fun j l => ?_)
    ((excess_copy_map_eq_of_tracks c (def₁ 0) (tracks_bot r.has) le_rfl).trans_le zero) (split_copy c p (def₁ k) last r r' tracks (b k le_rfl).1 into) n l s i
  · exact (Sits.inf (((copy K c).exc (b j l).1 (def₁ j)).trans_le (sits j l))
      ((excess_copy_map_eq_of_tracks c (b j l).1 tracks bot).trans_le (Sits.of_le ((images_mono (K := K) f univ (le_top (a := U j))).trans le)))).mono (inf_idem _).ge le_rfl
  · obtain ⟨_, x⟩ := exists_copies c (def₁ j)
    obtain ⟨_, y⟩ := exists_copies c (b j l).1
    exact (((x.agree.inf (.refl R')).exc y.agree).trans (x.excess_inf_eq_of_copies y tracks bot)).trans_le ((strict j l).trans big)

omit fits
variable (K' : Rounding F.second)

theorem both_bot (E : Stage F) : (K.both K' E).bot = images K (K'.endo E) univ (⊤ : (K.on (K'.on E)).Part) := by
  refine (principal_sup (K.rel (K'.on E)) _).trans ((sup_comm ..).trans (congrArg (· ⊔ _) ?_))
  rw [Rounding.pow_rel, apply_sup_eq_sup_comp (fun N => principal N) principal_sup Order.Ideal.principal_bot]
  exact sup_congr rfl fun l _ => (Endo.map_principal ..).symm.trans (congrArg _ (Order.Ideal.principal_top (P := (K.on (K'.on E)).Sub)))

theorem images_inner (N : (K.on E).Sub) : images K (K'.endo E) univ (principal (N.inner K'.toMult)) ≤ principal (N.inner K'.toMult) ⊔ (K.family (K'.on E)).bot := by
  refine sup_le_sup_right (Finset.sup_le fun l _ => ?_) _
  rw [Endo.map_principal, Order.Ideal.principal_le_iff]
  rintro n a _ ⟨v, m, rfl⟩
  refine Sub.mem_inner.2 fun j => ?_
  let z (j p : Fin (K'.q n)) := (E.Y n).all.cen (F.deg (Dir.two.by K'.e) n) ⟨_, (F.two.forms_mem (E.Y n) (K'.mem l n j p)).1⟩
  have k := Submodule.sum_mem ((N n).1 a) (t := univ) fun p _ => GradedSubmodules.act_mem (N n) (Sub.mem_inner.1 m p) a (z j p).1
  refine (congrArg (· ∈ (N n).1 a) (funext fun i => ?_)).mp k
  exact (Finset.sum_apply (M := fun _ => (E.M n).obj a) i _ _).trans
    (Shifted.matrix_apply (M := E.M n) (a := a - F.deg (Dir.two.by K'.e) n) (b := a) (fun j p => .central _ (F.deg (Dir.two.by K'.e) n) (z j p)) (v i) j).symm

theorem proj_rel (π : ∀ n, Shifted (E.M n) 0) : ((proj (E := K'.on E) fun n => (π n).pow _).pow K.toMult).map (K.both K' E).bot ≤
    images K (K'.endo E) univ (crown (E := K'.on E) K fun n => (π n).pow _) := by
  rw [both_bot, (Endo.gc _).le_iff_le]
  refine sup_le (Finset.sup_le fun l _ => (Endo.gc _).le_u (le_sup_of_le_left (le_sup_of_le (mem_univ l) (.trans ?_ ((Endo.gc _).monotone_l le_sup_left)))))
    ((Endo.gc _).le_u (le_sup_of_le_right ((fine K _).map_bot (op K _))))
  have := Sub.pow_mono K.toMult (Scalar.matrix_comm (e := Dir.two.by K'.e) K'.toMult (fun n i j => ⟨_, (F.two.forms_mem (E.Y n) (K'.mem l n i j)).1⟩) (proj π) ⊤)
  simp only [Endo.pow_push, Sub.pow_top] at this
  rw [← Order.Ideal.principal_top, Endo.map_principal, Endo.map_principal, Endo.map_principal]
  exact Order.Ideal.principal_le_iff.2 this

end FormsAsCovers.Summit.Products.Second
