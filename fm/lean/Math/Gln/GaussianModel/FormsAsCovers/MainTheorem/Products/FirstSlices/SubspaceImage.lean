import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.ImagesAndSpans

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d m C : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E' : Stage F} (K : Rounding F.first)
  {Δ : Deform F} {t e s : Point} {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {π : ∀ n, Shifted (E.M n) 0} {u τ : ℝ} {κ : Type}

theorem excess_finsetSup_le_sum (S : Finset κ) (t) (I J : κ → E.Part) : exc t (S.sup I) (S.sup J) ≤ ∑ k ∈ S, exc t (I k) (J k) :=
  (excess_finsetSup_le_sum₂ ..).trans (sum_le_sum fun _ m => excess_mono₂ le_rfl (le_sup m) t)

theorem Agree.sups (S : Finset κ) {I J : κ → E.Part} (h : ∀ k, Agree t (I k) (J k)) : Agree t (S.sup I) (S.sup J) :=
  ⟨(excess_finsetSup_le_sum ..).trans (sum_nonpos fun k _ => (h k).1), (excess_finsetSup_le_sum ..).trans (sum_nonpos fun k _ => (h k).2)⟩

theorem principal_sups (S : Finset κ) (N : κ → E.Sub) : (principal (S.sup N) : E.Part) = S.sup fun k => principal (N k) :=
  apply_sup_eq_sup_comp (fun N : E.Sub => (principal N : E.Part)) (principal_sup (W := E)) principal_bot

theorem sups_apply (S : Finset κ) (N : κ → E.Sub) (n a) : (S.sup N n).1 a = S.sup fun k => (N k n).1 a :=
  apply_sup_eq_sup_comp (fun N : E.Sub => (N n).1 a) (fun _ _ => rfl) rfl

theorem sups_sup {α : Type*} [SemilatticeSup α] [OrderBot α] (S : Finset κ) (f : κ → α) (b : α) : (S.sup fun k => f k ⊔ b) ⊔ b = S.sup f ⊔ b :=
  eq_of_forall_ge_iff fun _ => by simp +contextual

theorem matrix_push (μ : Mult ι) (z) (f : E.Endo t) (N) : (Scalar.matrix μ z e).push ((f.pow μ).push N) ≤ (f.pow μ).push ((Scalar.matrix μ z e).push N) := fun n b => by
  obtain ⟨a, rfl⟩ : ∃ a, a + f.shift n + F.deg e n = b := ⟨b - f.shift n - F.deg e n, by abel⟩
  refine (Shifted.map_apply _ rfl _).trans_le (le_of_le_of_eq ?_ (Shifted.map_apply _ (add_right_comm ..) _).symm)
  rintro _ ⟨_, h, rfl⟩
  obtain ⟨v, k, rfl⟩ := (Shifted.map_apply ((f.pow μ).u n) rfl _).le h
  refine ⟨_, (Shifted.map_apply _ rfl _).ge ⟨v, k, rfl⟩, funext fun i => .trans ?_ (Shifted.matrix_apply ..).symm⟩
  exact (congrArg ((f.u n).app _ _) (Shifted.matrix_apply ..)).trans ((map_sum ..).trans (sum_congr rfl fun j _ => (f.u n).comm rfl (add_right_comm ..) ..))

theorem IsProj.rel (h : IsProj π) (t) : Sits t (principal (part K π ⊓ K.rel E)) (principal (univ.sup fun l => (K.endo E l).push (part K π))) :=
  (sits_of_rows (g := t) (N := part K π ⊓ K.rel E) (A := ((proj π).pow K.toMult).push (K.rel E)) fun n v m => (Shifted.map_apply _ (add_zero _) _).ge ⟨v, m.2, by
    obtain ⟨w, rfl⟩ := (summand_apply (E := K.on E) _ n _).le m.1
    exact h.pow K n _ (F.convex_deg ..) w⟩).mono le_rfl (Order.Ideal.principal_le_iff.2 (((proj π).pow K.toMult).gc_push.l_le (Finset.sup_le fun l i =>
      ((proj π).pow K.toMult).gc_push.le_u (le_sup_of_le i (Scalar.matrix_comm _ _ _ _)))))

theorem summand_copy (c : Lat.Copy E E') (π : ∀ n, Shifted (E.M n) 0) (n) {a : Deg H} (p : IsConvex a.1) :
    (summand (fun n => c.hom (π n)) n).1 a ≤ (summand (corner c) n).1 a := by
  rw [summand_apply, summand_apply, corner, hom_app c _ p p (add_zero a), hom_app c _ p p (add_zero a),
    show (Shifted.central (E.M n) 0 1).app a a = .id from congrArg ModuleCat.Hom.hom ((E.M n).act_one a)]
  exact (congrArg _ (c.comp p p ((π n).app a a) .id)).trans_le (LinearMap.range_comp_le_range ..)

theorem sits_corner (c : Lat.Copy E E') (π : ∀ n, Shifted (E.M n) 0) (t) : Sits t (principal (part K fun n => c.hom (π n))) (principal (part K (corner c))) := by
  rw [part_eq, part_eq]; exact sits_pow K fun n => summand_copy c π n (F.convex_deg ..)

theorem map_of_natural {R A A' B B' Z Z' : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] [AddCommGroup B] [Module R B] [AddCommGroup B']
    [Module R B'] [AddCommGroup Z] [Module R Z] [AddCommGroup Z'] [Module R Z'] {T : Submodule R A} {T' : Submodule R A'} {u : A →ₗ[R] B} {u' : A' →ₗ[R] B'} {p : B →ₗ[R] B}
    {p' : B' →ₗ[R] B'} {f : B →ₗ[R] B'} {c : A →ₗ[R] Z} {c' : A' →ₗ[R] Z'} {h : Z →ₗ[R] Z'} (x : Set.SurjOn u T p.range) (y : Set.SurjOn u' T' p'.range) (left : f ∘ₗ p = f)
    (right : p' ∘ₗ f = f) (nat : ∀ v ∈ T, ∀ w ∈ T', u' w = f (u v) → c' w = h (c v)) : (T' ⊓ f.range.comap u').map c' = (T.map c).map h := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, ⟨m, b, e⟩, rfl⟩
    obtain ⟨v, n, k⟩ := x ⟨b, rfl⟩
    exact ⟨_, ⟨v, n, rfl⟩, (nat v n w m (by rw [k, ← f.comp_apply, left, e])).symm⟩
  · rintro _ ⟨_, ⟨v, n, rfl⟩, rfl⟩
    obtain ⟨w, m, k⟩ := y ⟨_, congr($right (u v))⟩
    exact ⟨w, ⟨m, _, k.symm⟩, nat v n w m k⟩

theorem agree_back {𝒟 : Family E} (fine : 𝒟.IsFine) {I T : E.Part} (f : E.Endo e) {c : E.Endo s} (op : 𝒟.Op c) (x : c.shift = F.deg s) (onto : Sits (t + e) I (f.map T))
    (into : ∀ I J, I ≤ T ⊔ 𝒟.bot → J ≤ T ⊔ 𝒟.bot → 𝒟.bot ≤ J → exc t I J ≤ exc (t + e) (f.map I) (f.map J ⊔ 𝒟.bot)) :
    Agree (t + s) (c.map ((T ⊔ 𝒟.bot) ⊓ f.comap (I ⊔ 𝒟.bot)) ⊔ 𝒟.bot) (c.map (T ⊓ f.comap I) ⊔ 𝒟.bot) := by
  have := ((Sits.of_le le_rfl).inf onto).mono (inf_idem I).ge (by simpa only [sup_bot_eq] using inf_map_le f (bot_le (a := I)) T)
  refine ⟨.sup_le (Sits.mono ((excess_map_le₂ x ..).trans ((into _ (T ⊓ f.comap I ⊔ 𝒟.bot) inf_le_left (sup_le_sup_right inf_le_left _) le_sup_right).trans ?_)) le_rfl
    (c.gc.l_sup.trans_le (sup_le_sup_left (fine.map_bot op) _))) (.of_le le_sup_right),
    .of_le (sup_le_sup_right (c.gc.monotone_l (inf_le_inf le_sup_left (f.gc.monotone_u le_sup_left))) _)⟩
  exact (this.sup (.of_le (le_refl 𝒟.bot))).mono (f.gc.l_le inf_le_right) (sup_le_sup_right (f.gc.monotone_l le_sup_left) _)

namespace Lift

variable (L : Lift s m C ν E E') (σ : Bool) {g : Fin m → Point} {I J : Fin m → (K.on E').Part} {R R' : (K.on E').Sub}

def image (I : Fin m → (K.on E').Part) : (K.on E').Part := (univ.sup fun k => L.pull K σ k (I k)) ⊔ (K.family E').bot

def back (R : (K.on E').Sub) : (K.on E').Sub := part K L.twin ⊓ (sharp K L.up).pull R

def sub (R : (K.on E').Sub) : (K.on E').Sub := univ.sup fun k => (sharp K (L.cover σ k)).push (L.back K R)

theorem range_hom {n} {r a b : Deg H} (f : Shifted (E.M n) r) (c : IsConvex (a - F.deg (m • s) n).1) (c' : IsConvex (b - F.deg (m • s) n).1) (eq : a + r = b) :
    ⨆ k, ((L.cover σ k n).map (summand L.twin n ⊓ (L.up n).comap ((L.copy.hom f).map ⊤))).1 b = ((L.hom σ f).app a b).range := by
  have low {a : Deg H} (c : IsConvex (a - F.deg (m • s) n).1) {k} (l : k ≤ m) : IsConvex (a - F.deg (k • s) n).1 := by
    obtain ⟨j, h⟩ := exists_add_of_le l
    convert convex_add (F := F) (j • s) n c using 2; rw [h, add_smul, F.deg_add]; abel
  have high {a : Deg H} (c : IsConvex a.1) : IsConvex (a + F.deg (m • s) n).1 := Divisors.add_mem c (F.convex_deg ..)
  have one a : (Shifted.central (E.M n) 0 1).app a a = .id := congrArg ModuleCat.Hom.hom ((E.M n).act_one a)
  have p := sub_add_cancel a _ ▸ high c
  rw [← L.hom_comp (b := fun _ : Unit => a) (fun _ => .central _ 0 1) (fun _ => f) f p (sub_add_cancel b _ ▸ high c') eq (fun _ => ⟨p, add_zero a, eq⟩)
    fun D _ => by rw [Fintype.sum_unique, one]; rfl, Fintype.sum_unique, LinearMap.range_comp, ← L.onto c, Submodule.map_iSup]
  refine iSup_congr fun k => ?_
  obtain ⟨a, x, rfl⟩ : ∃ a' : Deg H, IsConvex a'.1 ∧ a' + F.deg (k.1 • s) n = a := ⟨_, low c k.2.le, sub_add_cancel ..⟩
  obtain ⟨b, y, rfl⟩ : ∃ a' : Deg H, IsConvex a'.1 ∧ a' + F.deg (k.1 • s) n = b := ⟨_, low c' k.2.le, sub_add_cancel ..⟩
  rw [add_right_comm, add_left_inj] at eq
  have eq' : a + F.deg (m • s) n + r = b + F.deg (m • s) n := by rw [add_right_comm, eq]
  rw [Shifted.map_apply _ rfl, Shifted.map_apply _ rfl, GradedSubmodules.inf_apply, Shifted.comap_apply _ rfl, Shifted.map_apply _ eq', GradedSubmodules.top_apply, Submodule.map_top]
  exact map_of_natural (L.bij x rfl).surjOn (L.bij y rfl).surjOn (by rw [hom_app _ _ (high x) (high y) eq', ← L.copy.comp (high x) (high x)]; rfl)
    (by rw [hom_app _ _ (high x) (high y) eq', ← L.copy.comp (high x) (high y)]; rfl) (L.natural f x y eq)

theorem sits_twin (t) : Sits (t + m • s) (principal (part K (corner L.copy))) ((sharp K L.up).map (principal (part K L.twin))) := by
  rw [part_eq, part_eq, Endo.map_principal, ← Endo.pow_push]
  exact sits_pow K fun n => (((L.up n).map_apply (F.deg_add t _ n).symm (summand L.twin n)).trans (L.map_twin (F.convex_deg t n) (F.deg_add ..).symm)).ge

theorem sub_pow (N : E'.Sub) : L.sub K σ (N.pow K.toMult) = Sub.pow K.toMult (univ.sup fun k n => (L.cover σ k n).map (summand L.twin n ⊓ (L.up n).comap (N n))) := by
  rw [apply_sup_eq_sup_comp (Sub.pow (E := E') K.toMult) (Sub.pow_sup _) (Sub.pow_bot _)]
  refine sup_congr rfl fun k _ => .trans (congrArg _ ?_) (Endo.pow_push K.toMult ⟨_, F.near_deg _, L.cover σ k⟩ fun n => summand L.twin n ⊓ (L.up n).comap (N n)).symm
  rw [back, part_eq]
  exact funext fun n => GradedSubmodules.ext fun a => Submodule.ext fun v => forall₂_and.symm

theorem sub_part (π : ∀ n, Shifted (E.M n) 0) (t) : Agree (t + m • s) (principal (L.sub K σ (part K fun n => L.copy.hom (π n)))) (principal (part K fun n => L.hom σ (π n))) := by
  have c n : IsConvex (F.deg (t + m • s) n - F.deg (m • s) n).1 := by rw [F.deg_add, add_sub_cancel_right]; exact F.convex_deg ..
  have h n := (sups_apply univ (fun k n => (L.cover σ k n).map (summand L.twin n ⊓ (L.up n).comap ((L.copy.hom (π n)).map ⊤))) n _).trans
    ((sup_univ_eq_iSup _).trans ((L.range_hom σ (π n) (c n) (c n) (add_zero _)).trans (summand_apply (fun n => L.hom σ (π n)) n _).symm))
  rw [part_eq, part_eq, sub_pow]; exact ⟨sits_pow K (h · |>.le), sits_pow K (h · |>.ge)⟩

theorem push_sub (l) (f : E'.Endo e) : (K.endo E' l).push (L.sub K σ ((f.pow K.toMult).push ⊤)) ≤ L.sub K σ ((f.pow K.toMult).push ⊤ ⊓ K.rel E') := by
  have keep {e} (f : E'.Endo e) : (K.endo E' l).push ((f.pow K.toMult).push ⊤) ≤ (f.pow K.toMult).push ⊤ := (matrix_push _ _ _ _).trans ((Endo.gc_push _).monotone_l le_top)
  have mono := (K.endo E' l).gc_push.monotone_l
  exact (K.endo E' l).gc_push.l_le (Finset.sup_le fun k i => (K.endo E' l).gc_push.le_u (le_sup_of_le i ((matrix_push _ _ _ _).trans
    ((sharp K (L.cover σ k)).gc_push.monotone_l (le_inf ((mono inf_le_left).trans (keep (proj L.twin))) ((sharp K L.up).gc_push.le_u ((Scalar.matrix_comm _ _ _ _).trans
      ((mono ((sharp K L.up).gc_push.l_le inf_le_right)).trans (le_inf (keep f) (le_sup_of_le (mem_univ l) (mono le_top)))))))))))

variable (row : ∀ k, g k + k.1 • s = t)
include row

theorem excess_image_le_sum (I J) : exc t (L.image K σ I) (L.image K σ J) ≤ ∑ k, exc (g k + m • s) (I k) (J k) := by
  refine (excess_sup_sup_le₂ ..).trans ?_
  rw [excess_self₂, add_zero]; exact (excess_finsetSup_le_sum ..).trans (sum_le_sum fun k _ => row k ▸ L.excess_pull_le₂ ..)

theorem excess_principal_sub_le_sum (R R') : exc t (principal (L.sub K σ R)) (principal (L.sub K σ R')) ≤ ∑ k, exc (g k + m • s) (principal R) (principal R') := by
  rw [sub, sub, principal_sups, principal_sups]
  refine (excess_finsetSup_le_sum ..).trans (sum_le_sum fun k _ => ?_)
  rw [← row k, ← Endo.map_principal, ← Endo.map_principal, back, back, principal_inf, principal_inf, ← Endo.comap_principal, ← Endo.comap_principal]
  refine ((excess_map_le₂ rfl ..).trans (excess_inf_inf_le₂ ..)).trans ?_
  rw [excess_self₂, zero_add]; exact excess_comap_le₃ rfl ..

variable {K}

theorem def_image (z : s .slow = 0) (p : (K.family E').Has t) (has : ∀ k, (K.family E').Has (g k)) (h : ∀ k, (K.family E').Def (g k + m • s) (I k)) :
    (K.family E').Def t (L.image K σ I) :=
  sup_induction (p := fun I => (K.family E').Def t (I ⊔ (K.family E').bot)) ((bot_sup_eq (K.family E').bot).symm ▸ .bot p)
    (fun I a J b => sup_sup_distrib_right I J _ ▸ a.sup b) fun k _ => .sup (row k ▸ L.def_pull z (has k) (h k) σ k) (.bot p)

variable [fits : ∀ E, Δ.Fits (K.family E)] (lin : IsLinear K Δ) (z : s .slow = 0) (has : ∀ k, (K.family E').Has (g k))
include lin z has

theorem firm_image_of_sits (p : (K.family E').Has t) (h : ∀ k, IsLowInEveryCopy K Δ (g k + m • s) u (I k) τ) (l : ∀ k, Sits (g k + m • s) (I k) (crown K (corner L.copy))) :
    IsLowInEveryCopy K Δ t u (L.image K σ I) (m * τ) := by
  simpa only [card_fin] using! IsLowInEveryCopy.finsetSup (Δ := Δ) (u := u) (τ := τ) (I := fun k => L.pull K σ k (I k)) p
    (fun k => by rw [pull, sup_right_idem, ← row k]; exact L.isLowInEveryCopy_pull lin z (has k) (h k) (l k) σ k) univ

theorem span_image (h : ∀ k, (K.family E').bot ≤ I k) (l : ∀ k, Sits (g k + m • s) (I k) (crown K (corner L.copy))) (e) :
    Agree (t + e) ((K.family E').span e (L.image K σ I)) (L.image K σ fun k => (K.family E').span e (I k)) := by
  rw [image, span_sup_bot, Family.span, apply_sup_eq_sup_comp (span (E := K.on E') e) (span_sup e) (le_bot_iff.1 (span_le ..)), ← sups_sup]
  exact .sup (.sups _ fun k => row k ▸ L.span_pull lin z (has k) (h k) (l k) σ k e) (.refl _)

theorem image_sub (l : ∀ k, Sits (g k + m • s) (principal R) (principal (part K (corner L.copy)))) :
    Agree t (L.image K σ fun _ => principal R ⊔ (K.family E').bot) (principal (L.sub K σ R) ⊔ (K.family E').bot) := by
  rw [sub, principal_sups, ← sups_sup]
  refine .sup (.sups _ fun k => ?_) (.refl _)
  rw [← row k, ← Endo.map_principal, back, principal_inf, ← Endo.comap_principal]
  exact agree_back (fine K E') _ (op K _) rfl ((l k).trans (L.sits_twin K _)) fun _ _ => L.excess_map_up_eq lin z (has k)

end Lift

end FormsAsCovers.Summit.Products.First
