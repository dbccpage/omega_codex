import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.SubspaceFamilyImage

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Filter Topology Transport Values Tests.Filtration
open QuaternionForms (Rk saturated_iff_fg)
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below IsSharp rowModuleFunctor gauge_eq)
open Summit.Near (EvenSiteBaseChange)
open Summit.Model.Over (mul)
open FormsAsCovers.Shear (tw)
open Weak (ample)
open Products.Rough (ex dm HasLengths submoduleKoszulLength hom_act convex_of convex_smul)
open scoped ENNReal

variable {P K : Type} [Divisors P] [OpField K] {d N : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b c e h : Deg H} {x y u η m : ℝ}

theorem twist_twist (M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (k : b + a = e + c) : (M.twist a).twist b = (M.twist c).twist e := by
  have : ∀ φ ψ : Deg H → Deg H, φ = ψ → ∀ {p q r s t u}, GrMod.mk (𝒜 := Y.all.deg H) (M.obj <| φ ·) (fun a b => M.act (φ a) (φ b)) p q r = .mk (M.obj <| ψ ·) (fun a b => M.act (ψ a) (ψ b)) s t u := by
    rintro _ _ rfl; intros; rfl
  exact this (· + b + a) (· + e + c) (funext fun _ => by rw [add_assoc, k, add_assoc])

section

variable {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

theorem mem_gen {s} (m : s ∈ Y.all.deg H (b - a)) (v) : M.act a b s v ∈ (Products.GradedSubmodules.gen (M := M) (a := a) ⊤).1 b :=
  Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem m ⟨v, trivial, rfl⟩)

theorem gen_le {U} (l : ∀ s ∈ Y.all.deg H (b - a), ∀ v, M.act a b s v ∈ U) : (Products.GradedSubmodules.gen (M := M) (a := a) ⊤).1 b ≤ U :=
  iSup₂_le fun s m => Submodule.map_le_iff_le_comap.2 fun v _ => l s m v

theorem gen_le_gen_of_skoda (cv : IsConvex e.1) : ∀ n : ℕ, IsConvex (b - (a + n • e) - d • e).1 → (Products.GradedSubmodules.gen (M := M) (a := a) ⊤).1 b ≤ (Products.GradedSubmodules.gen (M := M) (a := a + n • e) ⊤).1 b
  | 0, _ => by rw [zero_smul, add_zero]
  | n + 1, far => (gen_le_gen_of_skoda cv n (Covers.Cvx.add far cv).congr).trans <| gen_le fun s j v => by
    obtain ⟨⟨s, m, rfl⟩, x, chart, k, -⟩ := And.intro (exists_of j) (Y.all.params cv)
    obtain ⟨t, o, rfl⟩ := Summit.Near.exists_sum_chart chart far (s := s) (by convert m using 2; push_cast; module)
    replace o (i) : t i ∈ Y.all.sec ↑(b - (a + (n + 1) • e)) := by simpa using o i
    replace k (i) : (x i).1 ∈ Y.all.sec ↑(a + (n + 1) • e - (a + n • e)) := by convert k i using 2; push_cast; module
    simp only [← Subring.mem_center_iff.1 (x _).2]
    refine (Finset.sum_induction _ (fun s => s ∈ Y.all.sec ↑(b - (a + n • e)) ∧ M.act _ b (Y.all.of (b - (a + n • e)) s) v ∈ _) (fun _ _ p q => ⟨add_mem p.1 q.1, ?_⟩) (by
      simp [left_eq_add.1 ((congrArg _ (add_zero 0).symm).trans (of_add (F := Y.all) (g := b - (a + n • e)) (zero_mem _) (zero_mem _)))])
      fun i _ => ⟨Y.all.mul_mem_sub (k i) (o i), ?_⟩).2
    · rw [of_add p.1 q.1, map_add]; exact Submodule.add_mem _ p.2 q.2
    rw [← act_of M (k i) (o i)]; exact mem_gen (of_mem ..) _

variable (d h) in
abbrev start : Deg H := (d + 3 / 2 : ℝ) • h

variable (d) in
abbrev centre (o : ℕ) (h : Deg H) : Deg H := (o + (d + 3 / 2) : ℝ) • h

theorem ex_gen [HasLengths M] (𝔸 : Axes (Y.all.deg H) d) (cv : IsConvex 𝔸.h.1) (pos : 0 ≤ η) (reg : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (N + 1), submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) (x • 𝔸.h) ≤ η)
    (m : x ∈ Set.Icc (1 : ℝ) N) : ex ⊤ ((Products.GradedSubmodules.gen (M := M) (a := start d 𝔸.h) ⊤).1 (x • 𝔸.h + start d 𝔸.h)) ≤ (d + 2) ^ N * η := by
  obtain ⟨n, l, p, q⟩ : ∃ n ≤ N, x ≤ n ∧ n < x + 1 := ⟨_, Nat.ceil_le.2 m.2, Nat.le_ceil x, Nat.ceil_lt_add_one (zero_le_one.trans m.1)⟩
  set c := (x - n + 1 / 2) • 𝔸.h with eq
  have first : ex ⊤ ((Products.GradedSubmodules.gen (M := M) (a := (d + 1) • 𝔸.h + c) ⊤).1 (_ + c)) ≤ _ := excess_generated_le_pow_mul (N := N) 𝔸 (Products.Rough.twist (Products.GradedSubmodules.gen (M := M) (a := (d + 1) • 𝔸.h + c) ⊤) c)
    ((congrArg ENNReal.toReal (Rk.eq_zero fun v _ => Set.mem_of_eq_of_mem (by rw [M.act_one]; rfl)
      (mem_gen (M := M) (s := 1) (sub_self ((d + 1) • 𝔸.h + c) ▸ SetLike.one_mem_graded _) v))).trans_le pos)
    (fun j ⟨a, b⟩ => (Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans_le (by
      rify at a b; convert reg (j + (x - n + 1 / 2)) ⟨by linarith, by linarith⟩ using 2; rw [eq]; module)) l rfl
  have second := gen_le_gen_of_skoda (M := M) (a := (d + 1) • 𝔸.h + c) (b := x • 𝔸.h + start d 𝔸.h) (convex_smul cv (show 0 ≤ (n - x) / (d + 1) by bound)) (d + 1)
  rw [show (d + 1) • 𝔸.h + c + (d + 1) • ((n - x) / (d + 1)) • 𝔸.h = start d 𝔸.h by rw [eq]; match_scalars; field_simp; ring] at second
  rw [show n • 𝔸.h + (d + 1) • 𝔸.h + c = x • 𝔸.h + start d 𝔸.h by rw [eq]; module] at first
  refine (Products.Rough.ex_mono le_rfl (second (convex_of (convex_smul cv (show 0 ≤ x - d * ((n - x) / (d + 1)) from ?_)) (by module)))).trans (first.trans (by gcongr; linarith))
  rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [m.1, d.cast_nonneg (α := ℝ)]

end

variable [Fact (X.IsBig H)] {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)}

set_option maxHeartbeats 800000 in
theorem fits_pow_mul [NeZero d] {A : Space H 𝕋} {r} {pos : 0 < r} {ρ : A.Roof pos} {t} (fits : ρ.Fits t η a) (gen : Generated A.R) (am : IsAmple (𝕋.base.flat.all.rich H) e)
    (low : ample H (a - (d * (d + 2)) • e)) (free : IsConvex (a + t - d • e).1) (g : ample H a) (n : ℕ) (eq : a + n • e = b) (single : fwd (ρ.row b) ⊥ = ⊥) : ρ.Fits t ((d + 1) ^ n * η) b := by
  refine ⟨?_, single, (Space.coker_le (V := fun a => fwd (ρ.row a) (Free.rows 𝕋.base pos ↑(a + t))) gen ⟨fun _ m => (mem_fwd.1 m).elim fun _ h => ρ.one h.2, fun {a b s v} _ _ m n => ?_⟩
    am.nef low n eq).trans (by grw [fits.onto])⟩
  swap
  · by_cases g : ample H b; swap; · simp [A.rows.off s (g ·.2)]
    exact let ⟨v, i, r⟩ := mem_fwd.1 n; mem_fwd.2 ⟨_, smul_rows m i, ρ.mem g m r⟩
  subst eq; clear single
  induction n with
  | zero => rw [zero_smul, add_zero]; exact fits.total
  | succ n ih =>
  have same : Same (𝕋.base.flat.all.axes H) am.axes := inferInstance
  have good (k : ℕ) : am.axes.Good (Free.module 𝕋.base pos H) (a + t - d • e + n • e + k • am.axes.h) := FormsAsCovers.Language.good_of_noZero same.1 same.2 ((Free.sheaf 𝕋.base pos H).regular _
    (Covers.Cvx.add (Covers.Cvx.add free (convex_nsmul am.nef n)) (convex_nsmul am.nef k)))
  refine fun x k => (Summit.Model.good_iff_exact.1 good 0).onto (b := a + n • e + t) (c := a + (n + 1) • e + t) (by rw [am.axes_h]; module)
    (by rw [am.axes_h]; module) ((bwd (ρ.row (a + (n + 1) • e)) ⊤).comap (Submodule.subtype _)).toAddSubgroup (fun i w => ?_) ⟨x, k⟩
  obtain ⟨s, m, eq⟩ := exists_of (show am.axes.x i ∈ 𝕋.base.flat.all.deg H (a + (n + 1) • e + t - (a + n • e + t)) by convert am.axes.mem i; rw [am.axes_h]; module)
  obtain ⟨_, -, r⟩ := mem_relationPreimage_iff.1 (ih w.2)
  rw [← eq]
  exact Set.mem_of_eq_of_mem (s := bwd (ρ.row (a + (n + 1) • e)) ⊤) (Free.mul_module m w) (mem_relationPreimage_iff.2 ⟨_, Submodule.mem_top, ρ.mem (ample_ray g am.nef _) (by rwa [add_sub_add_right_eq_sub] at m) r⟩)

variable (h M N u η m) in
structure Tower where
  A : Space H 𝕋
  Z : Rel M A.R
  {r : ℝ}
  {pos : 0 < r}
  ρ : A.Roof pos
  gen : Generated A.R
  map : Z.IsMap
  rank : r * X.vol h = m
  onto : ∀ x ∈ Set.Icc (1 : ℝ) N, Rk ⊤ (bwd (Z.row (x • h)) ⊤) ≤ .ofReal η
  fits : ∀ x ∈ Set.Ioc (1 : ℝ) N, ρ.Fits ((u - 1 / 2) • h) η (x • h)
  single ⦃a : Deg H⦄ : ample H a → IsConvex (N • h - a).1 → a.1 ≤ (N • h).1 → fwd (ρ.row a) ⊥ = ⊥

variable (d N) in
theorem exists_tower [NeZero d] (one : 1 ≤ N) (B : ℝ) (pos : 0 < η) : ∃ u ∈ Set.Ioc (0 : ℝ) 1, ∃ m > 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h} {𝕋 : EvenSiteBaseChange Y}
    [Fact (X.IsBig H.1)] {Γ : Bed H 𝕋} {M M' j} (f : M' ⟶ M), Γ.R.IsRowMatrixModel M' j → Γ.IsFree → ample H h → (∃ δ > (0 : ℝ), δ • H.1 ≤ h.1) → (∀ x ∈ Set.Icc (1 : ℝ) (d + 2), Γ.R.dim (x • h) ≤ B) →
    Function.Surjective (f.app (start d h)) → (∀ x ∈ Set.Icc (1 : ℝ) N, Rk ⊤ ((Products.GradedSubmodules.gen (M := M) (a := start d h) ⊤).1 (x • h + start d h)) ≤ .ofReal η) →
    Nonempty (Tower N h u η m (M.twist (start d h))) := by
  obtain ⟨n, many⟩ := exists_nat_gt (2 * (d * (d + 2)) * N : ℝ)
  have n0 : (0 : ℝ) < n := many.trans_le' (by positivity)
  obtain ⟨ω, ω0, main⟩ := exists_fits d (2 * N) B (η := η / (d + 1) ^ n) (by positivity)
  obtain ⟨θ, ⟨m, m0, main⟩, θ0, θ1⟩ := (main.and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨θ / 4, ⟨by linarith, by linarith⟩, 2 ^ d * m, by positivity, fun {P _ X Y H h 𝕋 _ Γ M M' j} f of free am ⟨δ, δ0, eff⟩ bound onto all => ?_⟩
  have amp {x : ℝ} (z : 0 < x) : ample H (x • h) := IsAmple.smul (A := Y.all.rich H) am z
  have cv {x : ℝ} (z : 0 ≤ x) := convex_smul (Weak.isConvex_of_ample am) z
  obtain ⟨A, Z, gen, spec⟩ := Γ.exists_space (e := start d h) (Γ.good (amp (by positivity))) (cv (by positivity)) of f
  have hall {a v : Deg H} (g : ample H a) (c : IsConvex v.1) := (spec g).2.2.2.2 c (free ((ample H).add g (cv (by positivity))) c)
  have half {x : ℝ} (z : 0 < x) : ample H (x • (1 / 2 : ℝ) • h) := by rw [smul_smul]; exact amp (by positivity)
  replace bound (x) (k : x ∈ Set.Icc (1 / 2 : ℝ) 1) : Γ.R.dim (x • (1 / 2 : ℝ) • h + start d h) ≤ B := by
    convert bound (x / 2 + (d + 3 / 2)) ⟨by linarith [k.1], by linarith [k.2]⟩ using 2; module
  have seed := (hall (half (sub_pos.2 θ1)) (Weak.isConvex_of_ample (half θ0))).2 (ω + ω) (by positivity)
  rw [add_right_comm, ← add_smul, sub_add_cancel, zero_add] at seed; nth_rw 1 [one_smul] at seed
  obtain ⟨r, r0, ρ, rank, fits⟩ := main gen (amp one_half_pos) ⟨δ / 2, half_pos δ0, fun p => by have := eff p; simp at this ⊢; linarith⟩ (fun x k => have g := half (one_half_pos.trans_le k.1)
    ⟨(spec g).2.2.2.1.trans (bound x k), fun s m u => ((hall g (Weak.isConvex_of_ample (half θ0))).1 s m u).trans (by gcongr)⟩) ⟨Γ.R.dim_nonneg _, bound 1 (by norm_num)⟩ seed
    {h, N • h}
  have top : (1 : ℝ) ≤ N := mod_cast one
  have single ⦃a : Deg H⦄ (g : ample H a) (c : IsConvex (N • h - a).1) (l : a.1 ≤ (N • h).1) : fwd (ρ.row a) ⊥ = ⊥ := by
    refine single_of_le (hall g c).1 ?_ (sub_nonneg.2 l) ?_ <;> rw [add_sub_cancel]
    exacts [ample_nsmul (Y := Y) am one, (fits _ (by simp) (convex_of (cv (x := N - 1 / 2) (by linarith)) (by module)) (convex_of (cv le_rfl) (by module))).single]
  replace fits := fits h (by simp) (convex_of (cv one_half_pos.le) (by module)) (convex_of (cv (sub_nonneg.2 top)) (by module))
  rw [show (θ / 2) • (1 / 2 : ℝ) • h - (1 / 2 : ℝ) • h = (θ / 4 - 1 / 2) • h by module] at fits
  refine ⟨A, Z, ρ, gen, fun _ g => ⟨(spec g).1, (spec g).2.1⟩, ?_, fun x k => (Rk.anti_right (le_trans (gen_le (U := .map (f.app _).hom ((Products.GradedSubmodules.gen (a := start d h) ⊤).1 _)) fun s m => onto.forall.2 fun v => ⟨_, mem_gen m v, hom_act f s v⟩)
    (spec (amp (one_pos.trans_le k.1))).2.2.1)).trans (all x k), fun x ⟨p, q⟩ => ?_, single⟩
  · rw [← rank, show X.vol ↑((1 / 2 : ℝ) • h) = _ from X.vol_smul (Weak.isConvex_of_ample am) one_half_pos.le, one_div_pow]; field_simp
  have step := div_pos (sub_pos.2 p) n0
  have small : d * (d + 2) * ((x - 1) / n) ≤ 1 / 2 := by grw [sub_le_self x zero_le_one, q, ← mul_div_assoc, div_le_iff₀ n0]; linarith only [many]
  rw [← mul_div_cancel₀ η (b := ((d : ℝ) + 1) ^ n) (by positivity)]
  exact fits_pow_mul fits gen (amp step) (by convert amp (x := 1 - d * (d + 2) * ((x - 1) / n)) (by linarith only [small]) using 1; module)
    (convex_of (cv (x := 1 / 2 + θ / 4 - d * ((x - 1) / n)) (by linarith only [small, θ0, show 0 ≤ d * (d + 1) * ((x - 1) / n) by positivity])) (by module)) am n (by match_scalars; field_simp; ring)
    (single (amp (one_pos.trans p)) (convex_of (cv (sub_nonneg.2 q)) (by module)) ((smul_le_smul_of_nonneg_right q ((smul_nonneg δ0.le (Fact.out : X.IsBig H).nonneg).trans eff)).trans_eq (Nat.cast_smul_eq_nsmul ..)))

namespace Tower

variable (T : Tower N h u η m M)

abbrev carry (U : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) := carried ((u - 1 / 2) • h) T.Z T.ρ U

set_option maxHeartbeats 800000 in
theorem converts [NeZero d] [HasLengths M'] (g : M ⟶ M') (onto : ∀ a, Rk ⊤ (g.app a).hom.range = 0) (am : IsAmple (Y.all.rich H) h) (pos : 0 ≤ η)
    (reg : ∀ x ∈ Set.Icc (1 : ℝ) N, submoduleKoszulLength am.axes.cen h (⊤ : Products.GradedSubmodules M') (x • h) ≤ η) : ∃ S : Products.GradedSubmodules (Free.module 𝕋.base T.pos H),
    (∀ x ∈ Set.Icc (1 : ℝ) N, ∀ c, x • h + (u - 1 / 2) • h = c → ∀ U, U ≤ (g.app (x • h)).hom.ker → Rk (g.app (x • h)).hom.ker U = 0 →
      letI V := (T.carry U).comap (Free.rows 𝕋.base T.pos c).subtype; V ≤ S.1 c ∧ Rk (S.1 c) V ≤ .ofReal η) ∧
    ∀ (x : ℝ) (K : ℕ), 0 < x → (K + margin d : ℕ) + x ≤ N → Converts h K (2 * η) (M'.twist (x • h)) (Products.Rough.twist S (x • h + (u - 1 / 2) • h)) := by
  have map : (T.Z.map g).IsMap := fun a p => ⟨by rw [Rel.image_map]; exact (T.map p).1, le_zero_iff.1 (le_trans (Rk.mono (fun v m => by
    obtain ⟨_, z, w, r, ⟨⟩⟩ := mem_relationPreimage_iff.1 m; exact ⟨w.1, mem_relationPreimage_iff.2 ⟨_, z, r⟩, rfl⟩) (Submodule.map_bot _).le) ((Rk.map_le (g.app a).hom ..).trans (T.map p).2.le))⟩
  obtain ⟨S, sub⟩ := T.ρ.exists_sub (Space.keeps_cl ((T.Z.map g).keeps ⊥)).1 ((u - 1 / 2) • h)
  refine ⟨S, fun x m c e U le null => ?_, fun x K p l => (T.ρ.converts T.gen map sub (convex_smul am.nef p.le) am.axes (ample_of am) pos fun n ⟨a, b⟩ => ?_).1⟩
  · have p : ample H (x • h) := am.smul (one_pos.trans_le m.1)
    have jump := (map.plus_le p am.axes am.nef (ample_of am) ((T.Z.map g).keeps ⊥) rfl).trans (add_le_add (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simp)) (reg x m))
    have up := Space.le_plus ((T.Z.map g).keeps ⊥) (Weak.isConvex_of_ample p)
    have eq : S.1 c = (bwd (T.ρ.row _) (raised (values 𝕋) (T.A.plus ((T.Z.map g).image ⊥) (x • h)))).comap (Submodule.subtype _) := by
      rw [raised, le_antisymm (saturated_iff_fg.2 Space.fg_plus (by simp)) (Rk.le_closure (T.A.plus _ _))]; exact Submodule.ext (sub p e)
    subst e
    rw [eq, carry, carried, Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
    generalize T.A.plus _ _ = V at jump up
    rw [Rel.image_map] at jump up
    refine ⟨Submodule.comap_mono (relationPreimage_mono_right (raised_mono _ ((fwd_mono le).trans up))), (Rk.comap_le ..).trans ((Rk.map_le ..).trans ((Rk.inf_inf ..).trans ?_))⟩
    grw [Rk.self, Rk.comap_le, rk_raised, Rk.triangle _ (fwd _ (g.app (x • h)).hom.ker), rk_fwd, null, zero_add, add_zero, ← Rk.ofReal_real]
    exact ENNReal.ofReal_le_ofReal (jump.trans_eq (zero_add _))
  have k : n + x ∈ Set.Icc (1 : ℝ) N := ⟨le_add_of_le_of_nonneg (mod_cast a) p.le, by grw [b, l]⟩
  refine (and_assoc.2 (.imp_left (Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans_le ?_))
  rw [show n • am.axes.h + x • h = (n + x) • h by rw [am.axes_h]; module]
  refine ⟨reg _ k, ENNReal.toReal_le_of_le_ofReal pos ((Rk.triangle _ (.map (g.app _).hom ⊤) _).trans ?_), T.fits _ ⟨lt_add_of_le_of_pos (mod_cast a) p, k.2⟩⟩
  grw [← T.onto _ k, ← Rk.map_le (g.app _).hom ⊤ (bwd _ _), Submodule.map_top, onto, zero_add]
  exact Rk.anti_right (Submodule.map_le_iff_le_comap.2 fun v m => let ⟨w, _, r⟩ := mem_relationPreimage_iff.1 m; mem_relationPreimage_iff.2 ⟨w, trivial, _, r, rfl⟩)

end Tower

end FormsAsCovers.Summit.Robustness.Compare
