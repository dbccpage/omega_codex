import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.Main

noncomputable section

namespace FormsAsCovers.Summit.Products.Steps

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset

variable {P ι κ : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F} {g e : Point}
  {I J : E.Part} {A N N' : E.Sub} {u v : ι → ℝ} {r s η : ℝ}

variable (E) in
def Scales (u : ι → ℝ) (r : ℝ) : Prop := Tendsto (fun n => u n / E.unit n) F.𝒰 (𝓝 r)

namespace Scales

theorem const (r : ℝ) : Scales E (r * E.unit ·) r := by simp [Scales, (E.pos _).ne']

theorem add (h : Scales E u r) (k : Scales E v s) : Scales E (fun n => u n + v n) (r + s) := by simpa only [Scales, add_div] using Tendsto.add h k

theorem sum (t : Finset κ) {u : κ → ι → ℝ} {r : κ → ℝ} (h : ∀ j, Scales E (u j) (r j)) : Scales E (fun n => ∑ j ∈ t, u j n) (∑ j ∈ t, r j) := by
  simpa only [Scales, sum_div] using tendsto_finsetSum t fun j _ => h j

theorem le' (h : Scales E u r) (k : Scales E v s) (l : ∀ᶠ n in F.𝒰, u n ≤ v n) : r ≤ s :=
  le_of_tendsto_of_tendsto h k (l.mono fun n l => div_le_div_of_nonneg_right l (E.pos n).le)

theorem le (h : Scales E u r) (k : Scales E v s) (l : ∀ n, u n ≤ v n) : r ≤ s := h.le' k (.of_forall l)

theorem eq (h : Scales E u r) (k : Scales E v s) (l : ∀ n, u n = v n) : r = s := (h.le k (l · |>.le)).antisymm (k.le h (l · |>.ge))

end Scales

scoped prefix:max "↓" => Order.Ideal.principal

@[gcongr] theorem down_mono (h : A ≤ N) : ↓A ≤ ↓N := by simpa

theorem scales (g) (N A : E.Sub) : Scales E (fun n => xs ((N n).1 (F.deg g n)) ((A n).1 _)) (exc g ↓N ↓A) := tendsto_excess₂ g N A

@[simp] theorem gap_self : gap g I I = 0 := by simp [gap]

theorem gap_trans (g) (I J K : E.Part) : gap g I K ≤ gap g I J + gap g J K := by
  simp only [gap]; linarith [excess_triangle₃ g I J K, excess_triangle₃ g K J I]

theorem gap_sup (g) (I I' J J' : E.Part) : gap g (I ⊔ I') (J ⊔ J') ≤ gap g I J + gap g I' J' := by
  simp only [gap]; linarith [excess_sup_sup_le₂ g I I' J J', excess_sup_sup_le₂ g J J' I I']

theorem excess_le_gap₂ (g) (I J : E.Part) : exc g I J ≤ gap g I J := le_add_of_nonneg_right (excess_nonneg₃ ..)

theorem excess_swap_le_gap (g) (I J : E.Part) : exc g J I ≤ gap g I J := le_add_of_nonneg_left (excess_nonneg₃ ..)

theorem sits_of_le (h : ∀ n, (N n).1 (F.deg g n) ≤ (A n).1 _) : Sits g ↓N ↓A := (scales g N A).le (.const 0) fun n => by simp [relLength_eq_zero_of_le (h n)]

theorem gap_of_eq (h : ∀ n, (N n).1 (F.deg g n) = (A n).1 _) : gap g ↓N ↓A = 0 := gap_eq_zero.2 ⟨sits_of_le (h · |>.le), sits_of_le (h · |>.ge)⟩

def IsSharp (u : E.Endo e) : Prop := u.shift = F.deg e

theorem IsSharp.deg {u : E.Endo e} (h : IsSharp u) (g n) : F.deg g n + u.shift n = F.deg (g + e) n := by rw [h, F.deg_add]

theorem IsSharp.exc {u : E.Endo e} (h : IsSharp u) (g) (N A : E.Sub) : exc (g + e) ↓(u.push N) ↓A = exc g ↓N ↓(u.pull A) :=
  (scales ..).eq (scales ..) fun n => by rw [Endo.push, Endo.pull, Shifted.map_apply _ (h.deg g n), Shifted.comap_apply _ (h.deg g n), relLength_map_left]

theorem excess_comap_le₂ {K V U : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ V] [AddCommGroup U] [Module Kᵐᵒᵖ U] [Module.Finite Kᵐᵒᵖ U]
    (f : V →ₗ[Kᵐᵒᵖ] U) (A B) : xs (Submodule.comap f B) A ≤ xs B (A.map f) + xs f.ker ⊥ := by
  refine (relLength_triangle₂ _ ((A.map f).comap f) _).trans (add_le_add (relLength_comap_le₂ ..) ?_)
  rw [Submodule.comap_map_eq, sup_comm, relLength_sup_self]; exact relLength_mono₂ le_rfl bot_le

theorem exists_sharp (u : E.Endo e) (S : Finset Point) (N V : E.Sub) (tame : ∀ g ∈ S, (u.pull V).IsTame g) (p : 0 < η) :
    ∀ᶠ c : ℚ≥0 in 𝓝[>] 0, ∃ v : E.Endo ((fun _ => c / 2) + e), IsSharp v ∧ ∀ g ∈ S,
      gap g ↓(v.pull V) ↓(u.pull V) ≤ 5 * η ∧ gap (g + ((fun _ => c / 2) + e)) ↓(v.push N) ↓(u.push N) ≤ jump g N + 4 * η := by
  have all := (eventually_all_finset S).2 fun g _ => (E.narrow_ker g p).and ((narrow_coker g (u.pull V) p).and (narrow_coker g N p))
  filter_upwards [eventually_curry_iff.1 all, self_mem_nhdsWithin] with c all (pos : 0 < c)
  let δ n := F.deg (fun _ => c / 2) n - (u.shift n - F.deg e n)
  have half n : F.deg (fun _ => c / 2) n = (c / 2 : ℝ) • F.deg 1 n := by simp [Frame.deg, smul_sum]
  have within : ∀ᶠ n in F.𝒰, F.Within (c, n) (δ n) := (u.near (c / 2) (by positivity)).mono fun n h =>
    ⟨by simpa only [δ, half] using! h.2, by convert h.1 using 2; simp only [δ, half, Pi.sub_apply]; module⟩
  have some n : ∃ z : Subring.center (E.Y n).Ring, z.1 ∈ (E.Y n).all.sec (δ n) ∧ (IsConvex (δ n).1 → IsUnit z.1) := by
    by_cases h : IsConvex (δ n).1
    exacts [((E.Y n).exists_central h).imp fun _ h => ⟨h.1, fun _ => h.2⟩, ⟨0, zero_mem _, (absurd · h)⟩]
  choose z mem inv using some
  let x : E.Endo fun _ => c / 2 := ⟨δ, u.near.neg.congr (by simp [δ]), fun n => .central _ _ ((E.Y n).all.cen (δ n) (z n))⟩
  have sharp : IsSharp (x.comp u) := funext fun n => by change δ n + _ = _; rw [F.deg_add]; simp only [δ]; abel
  refine ⟨_, sharp, fun g m => ⟨?_, ?_⟩⟩
  · rw [show (x.comp u).pull V = x.pull (u.pull V) from (x.comp u).gc_push.u_unique (x.gc_push.compose u.gc_push) (x.push_comp u),
      gap, excess_eq_zero_of_le (down_mono (A := u.pull V) (N := x.pull _) fun n a v h => GradedSubmodules.act_mem (u.pull V n) h _ _), add_zero]
    refine (scales ..).le' (.const _) ?_
    filter_upwards [all, within] with n h w
    have a := (h g m).1 (F.within_zero _) w (mem n) (inv n w.1) (add_zero _) rfl
    have b := (h g m).2.1 w (mem n) (inv n w.1)
    rw [(tame g m).jump] at b
    exact (excess_comap_le₂ ..).trans ((add_le_add b a).trans_eq (by ring))
  · rw [Endo.push_comp, gap, excess_eq_zero_of_le (down_mono (u.gc_push.monotone_l (x.gc_push.l_le (a := N) (b := N) fun n a v h => GradedSubmodules.act_mem (N n) h _ _))), zero_add]
    refine (scales ..).le' (.const _) ?_
    filter_upwards [all, within] with n h w
    have deg : F.deg g n + δ n + u.shift n = _ := (add_assoc ..).trans (sharp.deg g n)
    simp only [Endo.push, Shifted.map_apply _ deg]; rw [(x.u n).map_apply rfl]
    exact (relLength_map_le₂ ..).trans ((h g m).2.2 w (mem n) (inv n w.1))

variable [Fintype κ] {o : κ → Point} {C : ℝ} {σ : Point → E.Sub → ℝ}

structure IsIrregularityMeasure (o : κ → Point) (C : ℝ) (σ : Point → E.Sub → ℝ) : Prop where
  nonneg : 0 ≤ C
  top (g : Point) : σ g ⊤ ≤ 0
  near (g : Point) (V V' : E.Sub) : σ g V' ≤ σ g V + ∑ k, C * gap (g + o k) ↓V ↓V'
  exact {e : Point} {u : E.Endo e} : IsSharp u → ∀ g V, |σ (g + e) V - σ g (u.pull V)| ≤ σ (g + e) (u.push ⊤ ⊔ V)

namespace IsIrregularityMeasure

variable (h : IsIrregularityMeasure o C σ)
include h

theorem le_add (l : ∀ k, gap (g + o k) ↓N ↓N' ≤ r) : σ g N' ≤ σ g N + Fintype.card κ * (C * r) := by
  have := h.nonneg
  grw [h.near g N N', sum_le_card_nsmul _ _ (C * r) fun k _ => by grw [l]]; simp

theorem pull (u : E.Endo e) (pos : g.Pos) {V : E.Sub} (tame : ∀ t, V.IsTame (g + e + t)) : σ g (u.pull V) ≤ σ (g + e) V + σ (g + e) (u.push ⊤ ⊔ V) := by
  classical
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (27 * (Fintype.card κ * C))
  have rise {V : E.Sub} (tame : ∀ t, V.IsTame (g + e + t)) : ∀ᶠ c : ℚ≥0 in 𝓝[>] 0, σ (g + ((fun _ => c / 2) + e)) V ≤ σ (g + e) V + 9 * (Fintype.card κ * C * η) := by
    have one : (Scalar.one E).endo.pull V = V := (Scalar.one E).endo.gc_push.u_unique .id Scalar.push_one
    refine (exists_sharp (Scalar.one E).endo (univ.image (g + e + o ·)) ⊤ V (by simp [one, tame]) p).mono fun c ⟨v, sharp, k⟩ => ?_
    simp only [forall_mem_image, one, Scalar.push_one] at k
    have a := (abs_le.1 (h.exact sharp (g + e) V)).2
    have b := h.le_add fun i => (gap_comm ..).trans_le (k (mem_univ i)).1
    have c := h.le_add (g := g + e + ((fun _ => c / 2) + 0)) (N := ⊤ ⊔ V) (N' := v.push ⊤ ⊔ V) (r := 4 * η) fun i => by
      grw [principal_sup, principal_sup, gap_sup, gap_comm, add_right_comm, (k (mem_univ i)).2, (Sub.IsTame.top ((pos.add _).add _)).jump]; simp
    grw [top_sup_eq, h.top] at c
    convert a.trans c |> sub_le_iff_le_add.1 |>.trans (add_le_add le_rfl b) using 1
    exacts [congrArg (σ · V) (by abel), by ring]
  obtain ⟨c, a, b, v, sharp, k⟩ := ((rise tame).and ((rise fun t => (add_right_comm g t e ▸ (Sub.IsTame.top (pos.add t)).push u (pos.add t)).sup (tame t) ((pos.add _).add _)).and
    (exists_sharp u (univ.image (g + o ·)) ⊤ V (forall_mem_image.2 fun i _ => (add_right_comm g .. ▸ tame (o i)).pull u (pos.add _)) p))).exists
  rw [forall_mem_image] at k
  have := h.le_add (g := g + ((fun _ => c / 2) + e)) (N := u.push ⊤ ⊔ V) (N' := v.push ⊤ ⊔ V) (r := 4 * η) fun i => by
    grw [principal_sup, principal_sup, gap_sup, gap_comm, add_right_comm, (k (mem_univ i)).2, (Sub.IsTame.top (pos.add _)).jump]; simp
  linarith [(abs_le.1 (h.exact sharp g V)).1, h.le_add fun i => (k (mem_univ i)).1]

end IsIrregularityMeasure

theorem excess_exact_complexes_le {K V U : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ V] [AddCommGroup U] [Module Kᵐᵒᵖ U] [Module.Finite Kᵐᵒᵖ U]
    {D : V →ₗ[Kᵐᵒᵖ] V} {D' : U →ₗ[Kᵐᵒᵖ] U} {f : V →ₗ[Kᵐᵒᵖ] U} (h : D.ker = D.range) (h' : D'.ker = D'.range) (comm : D' ∘ₗ f = f ∘ₗ D) {A : Submodule _ U} (keeps : A ≤ A.comap D') :
    |xs A ⊥ - 2 * xs A D'.ker - (xs (A.comap f) ⊥ - 2 * xs (A.comap f) D.ker)| ≤ xs (f.range ⊔ A) ⊥ - 2 * xs (f.range ⊔ A) D'.ker := by
  have flip {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ V] {D : V →ₗ[Kᵐᵒᵖ] V} (h : D.ker = D.range) A :
      xs A ⊥ - 2 * xs A D.ker = xs ⊤ A - 2 * xs D.range A := by
    have := relLength_map_left D ⊤ ⊥
    rw [Submodule.map_top, Submodule.comap_bot, h, relLength_of_le₂ le_top] at this
    rw [h, excess_eq_sup_bot_sub_bot A D.range, excess_eq_sup_bot_sub_bot D.range A, relLength_of_le₂ le_top, sup_comm]; linarith
  rw [flip h, flip h', flip h', ← relLength_map_left, ← relLength_map_left, ← LinearMap.range_comp, ← comm, LinearMap.range_comp, Submodule.map_top]
  have le : f.range.map D' ≤ f.range := by rw [← LinearMap.range_comp, comm]; exact LinearMap.range_comp_le_range ..
  have a := relLength_sup₂ f.range ⊤ A
  have b := relLength_sup₂ (f.range.map D') D'.range A
  have c := relLength_sup₂ D'.range ⊤ (f.range ⊔ A)
  have e := (relLength_mono₂ le_rfl (show (D'.range ⊔ (f.range ⊔ A)).map D' ≤ f.range.map D' ⊔ A by
    rw [Submodule.map_sup, Submodule.map_sup, LinearMap.le_ker_iff_map.1 h'.ge, bot_sup_eq]; exact sup_le_sup_left (Submodule.map_le_iff_le_comap.2 keeps) _)).trans (relLength_map_le₂ D' ⊤ _)
  rw [sup_top_eq] at a c; rw [sup_of_le_right LinearMap.map_le_range] at b; rw [Submodule.map_top] at e
  rw [abs_le]; constructor <;> linarith [relLength_mono₂ (le_refl D'.range) (sup_le_sup_right le A)]

theorem isIrregularityMeasure_koszul (x : F.Axis) (t) : IsIrregularityMeasure (fun T : Finset (Fin (x.r + 1)) => #T • x.i.by t) 2 (fault (E.vertex x t) · · ⊤) := by
  let row g n (T : Finset (Fin (x.r + 1))) := F.deg (g + #T • x.i.by t) n
  let C g (Z : E.Sub) n := Submodule.pi .univ fun T => (Z n).1 (row g n T)
  have lim g Z : Scales E (fun n => xs (C g Z n) ⊥ - 2 * xs (C g Z n) (E.koszul x t n (row g n)).ker) (fault (E.vertex x t) g Z ⊤) :=
    (tendsto_fault g Z x t).congr fun n => by
      refine congrArg (· / _) (congrArg₂ (· - 2 * ·) ?_ (blockRank_stepBot (Z n) _ _))
      simp only [dim_step, Pi.bot_apply, GradedSubmodules.bot_apply]; rw [← relLength_pi₂, Submodule.pi_univ_bot]
  refine ⟨zero_le_two, fun g => (lim g ⊤).le (.const 0) fun n => ?_, fun g V V' => fault_le g V V' x t, fun {e u} sharp g V => ?_⟩
  · have := relLength_map_left (E.koszul x t n (row g n)) ⊤ ⊥
    rw [Submodule.map_top, Submodule.comap_bot, ← ker_koszul] at this
    rw [show C g ⊤ n = ⊤ by ext; simp [C]]; linarith [relLength_of_le₂ (le_top (a := (E.koszul x t n (row g n)).ker))]
  refine le_of_tendsto_of_tendsto' (Tendsto.sub (lim _ V) (lim g _)).abs (lim _ _) fun n => ?_
  rw [← sub_div, abs_div, abs_of_pos (E.pos n)]; refine div_le_div_of_nonneg_right ?_ (E.pos n).le
  have deg T : row g n T + u.shift n = row (g + e) n T := by simp only [row, sharp.deg, add_right_comm]
  let f := LinearMap.piMap fun T => (u.u n).app (row g n T) (row (g + e) n T)
  have a : C (g + e) (u.push ⊤ ⊔ V) n = f.range ⊔ C (g + e) V n := by
    refine le_antisymm (fun v m => ?_) (sup_le ?_ fun _ m T t => Submodule.mem_sup_right (m T t))
    · choose a p b q eq using fun T => Submodule.mem_sup.1 (m T trivial)
      choose w _ k using fun T => ((u.u n).map_apply (deg T) _).le (p T)
      exact Submodule.mem_sup.2 ⟨a, ⟨w, funext k⟩, b, fun T _ => q T, funext eq⟩
    · rintro _ ⟨w, rfl⟩ T -; exact Submodule.mem_sup_left (((u.u n).map_apply (deg T) _).ge ⟨w T, by simp, rfl⟩)
  beta_reduce
  rw [a, show C g (u.pull V) n = (C (g + e) V n).comap f by simp only [C, Endo.pull, Shifted.comap_apply _ (deg _)]; rfl]
  refine excess_exact_complexes_le (ker_koszul x t g n) (ker_koszul x t _ n) (LinearMap.ext fun v => funext fun U => ?_) fun v m U _ => ?_
  · simp only [f, LinearMap.comp_apply, LinearMap.coe_piMap, Pi.map_apply, Summit.Model.block_apply, map_sum]
    exact sum_congr rfl fun T _ => ((u.u n).comm (deg T) (deg U) _ _).symm
  rw [Summit.Model.block_apply]; exact Submodule.sum_mem _ fun T _ => GradedSubmodules.act_mem _ (m T trivial) _ _

def torsion (S : Finset (E.Scalar e)) (g : Point) (V : E.Sub) : ℝ := exc g ↓(S.inf (·.endo.pull V)) ↓V

theorem le_pull (z : E.Scalar e) (V : E.Sub) : V ≤ z.endo.pull V := z.endo.gc_push.le_u (z.push_le V)

theorem isIrregularityMeasure_torsion (S : Finset (E.Scalar e)) : IsIrregularityMeasure ![0, e] (#S + 1) (torsion S) where
  nonneg := by positivity
  top g := (excess_eq_zero_of_le (down_mono le_top) g).le
  near g V V' := by
    have : exc g ↓(S.inf (·.endo.pull V')) ↓(S.inf (·.endo.pull V)) ≤ #S * gap (g + e) ↓V ↓V' := by
      induction S using Finset.cons_induction with
      | empty => simp
      | cons z S _ ih =>
        grw [inf_cons, inf_cons, principal_inf, principal_inf, excess_inf_inf_le₂, ih, ← IsSharp.exc (u := z.endo) rfl,
          excess_mono₂ (down_mono (z.endo.gc_push.l_u_le _)) le_rfl, excess_swap_le_gap, card_cons]
        push_cast; linarith
    simp only [torsion, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    nlinarith [excess_triangle₃ g ↓(S.inf (·.endo.pull V')) ↓(S.inf (·.endo.pull V)) ↓V', excess_triangle₃ g ↓(S.inf (·.endo.pull V)) ↓V ↓V', excess_le_gap₂ g ↓V ↓V',
      gap_nonneg g ↓V ↓V', gap_nonneg (g + e) ↓V ↓V']
  exact {t u} sharp g V := by
    have eq : S.inf (·.endo.pull (u.pull V)) = u.pull (S.inf (·.endo.pull V)) := eq_of_forall_le_iff fun N => by
      simp only [← (Endo.gc_push _).le_iff_le, Finset.le_inf_iff, Scalar.push_comm]
    have a := excess_inf_right₂ (g + t) ↓(u.push ⊤) ↓(S.inf (·.endo.pull V)) ↓V
    have b := excess_inf_right₂ g ↓⊤ ↓(S.inf (·.endo.pull (u.pull V))) ↓(u.pull V)
    have le V : ↓V ≤ ↓(S.inf (·.endo.pull V)) := down_mono (Finset.le_inf fun z _ => le_pull z V)
    rw [inf_of_le_right (le _)] at a b; rw [inf_of_le_right (down_mono le_top)] at b
    rw [sharp.exc, sharp.exc, ← eq] at a
    have c := excess_mono₂ (down_mono (inf_mono_fun fun z (_ : z ∈ S) => z.endo.gc_push.monotone_u (le_sup_right (a := u.push ⊤) (b := V)))) (le_refl ↓(u.push ⊤ ⊔ V)) (g + t)
    have k := excess_sup_left₂ (g + t) ↓(u.push ⊤) ↓(S.inf (·.endo.pull V)) ↓V
    rw [sup_comm, excess_sup_left₂, sup_of_le_left (le _), sharp.exc, sharp.exc, ← eq, ← principal_sup] at k
    simp only [torsion, abs_le]; constructor <;> linarith [excess_nonneg₃ (g + t) ↓(S.inf (·.endo.pull V)) ↓(u.push ⊤ ⊔ V)]

theorem excess_le_card_mul_add_torsion (S : Finset (E.Scalar e)) (g) (N V : E.Sub) : exc g ↓N ↓V ≤ #S * exc (g + e) ↓N ↓V + torsion S g V := by
  refine (excess_triangle₃ g _ ↓(S.inf (·.endo.pull V)) _).trans (add_le_add ?_ le_rfl)
  induction S using Finset.cons_induction with
  | empty => simp [excess_eq_zero_of_le]
  | cons z S _ ih =>
    grw [inf_cons, principal_inf, excess_inf_right_le₂, ih, ← IsSharp.exc (u := z.endo) rfl, excess_mono₂ (down_mono (z.push_le N)) le_rfl, card_cons]
    push_cast; linarith

end FormsAsCovers.Summit.Products.Steps
