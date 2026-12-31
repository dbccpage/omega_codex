import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.KoszulProducts

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {m I τ : Type} [Fintype m] [Fintype I] [LinearOrder I] [Preorder τ] {ε δ : ℝ} {U V : Set Site}
  {k : SubField Ω} {Z : Cx m} {f : m → τ} {o : m} {A N : Finset I → τ → Ω.Sub Unit} {X L : Finset I → Ω.Sub Unit}

omit [IsRich Ω] [Fintype I] [LinearOrder I] in
theorem Regular.of_notMem [DecidableEq I] (h : Regular X L ε) (e : 0 ≤ ε) {s t c} (n : c ∉ s) : exc (X s ⊓ cut X L (insert c s) t) (cut X L s t) ≤ ε := by
  by_cases l : t ⊆ s
  · exact h s t c l n
  obtain ⟨i, a, b⟩ := not_subset.1 l
  exact (excess_eq_zero₂.2 (inf_le_left.trans (le_sup_of_le_right (le_sup_of_le a (by simp [b]))))).trans_le e

variable (k U Z f A N X L ε) in
structure Columns : Prop where
  along : Along Z.d fun x y => f x ≤ f y
  sites (t : Finset I) : ∃ H ⊆ U, ¬H.Countable ∧ (∀ a, zone k H (A t a) ∧ zone k H (N t a)) ∧ On Hᶜ (X t) ∧ On Hᶜ (L t)
  mono_A (t : Finset I) : Monotone (A t)
  mono_top (a : τ) : Monotone fun t => A t a ⊓ X t
  mono_N : Monotone N.uncurry
  mono_X : Monotone X
  mono_L : Monotone L
  small (t : Finset I) : Z.coh (Cube.sum fun x => A t (f x)) (Cube.sum fun x => N t (f x)) (· < Fintype.card I) * exc (X t) (L t) ≤ ε

namespace Columns
variable (h : Columns ε U k Z f A N X L) (rich : k.Rich)
include h rich

local notation "𝕋" => Cx.prod (cube I) Z
local notation "𝔸" => Cube.sum fun p : Finset I × m => A (Prod.fst p) (f (Prod.snd p)) ⊓ X (Prod.fst p)
local notation "𝔹" => Cube.sum fun p : Finset I × m => N (Prod.fst p) (f (Prod.snd p)) ⊔ L (Prod.fst p)
local notation "𝕏" => Cube.sum fun p : Finset I × m => X (Prod.fst p)

omit rich [IsRich Ω] in
theorem isSub : Cx.IsSub 𝕋 𝔸 ∧ Cx.IsSub 𝕋 𝔹 ∧ Cx.IsSub 𝕋 𝕏 :=
  have c := cubical_prod (I := I) h.along
  ⟨Cx.isSub_sum c.along fun _ _ l => (h.mono_top _ l.1).trans (inf_le_inf_right _ (h.mono_A _ l.2)),
    Cx.isSub_sum c.along fun _ _ l => sup_le_sup (h.mono_N l) (h.mono_L l.1), Cx.isSub_sum c.along fun _ _ l => h.mono_X l.1⟩

theorem exists_homotopy : ∃ r, (zone k U).HasMap r ∧ (∀ v ∈ 𝔹, r v ∈ 𝔹) ∧ (∀ v ∈ 𝕏, r v ∈ 𝕏) ∧
    Nearly (Fintype.card I * (2 ^ Fintype.card I * ε)) fun v => v ∈ 𝔸 → (Cx.pr 𝕋 (· < Fintype.card I)).app v = v → Cx.rest 𝕋 r v ∈ 𝔹 := by
  obtain ⟨sa, sb, sx⟩ := h.isSub
  choose H sub unc inner ox ol using h.sites
  choose r cr low ra rb rc using fun t => Z.exists_homotopy (roomy_zone rich (unc t)) (class_sum _ fun x => (inner t (f x)).1)
    (class_sum _ fun x => (inner t (f x)).2) (Cx.isSub_sum h.along fun _ _ l => h.mono_A t l)
    (Cx.isSub_sum h.along fun _ _ l => h.mono_N (a := (t, _)) (b := (t, _)) ⟨le_rfl, l⟩)
  let R : Ω.Map (Finset I × m) (Finset I × m) := .pi fun t => (-1 : ℤ) ^ #t • r t
  have e (v p) : R v p = (-1 : ℤ) ^ #p.1 • r p.1 (fun x => v (p.1, x)) p.2 := by simp [R, -zsmul_eq_mul]
  have keep {t Y} (o : On (H t)ᶜ Y) {v : m → _} (l : ∀ x, (fun _ => v x) ∈ Y) := mem_pow.1 (apply_mem_pow (On.indep_compl (cr t).2 o) (mem_pow.2 l))
  have Rx (v) (l : v ∈ 𝕏) : R v ∈ 𝕏 := Cube.mem_sum.2 fun p => e .. ▸ zsmul_mem (keep (ox p.1) (fun x => Cube.mem_sum.1 l (p.1, x)) p.2) _
  have Ra (v) (l : v ∈ 𝔸) : R v ∈ 𝔸 := by
    rw [sum_inf] at l ⊢; exact ⟨Cube.mem_sum.2 fun p => e .. ▸ zsmul_mem (Cube.mem_sum.1 (ra ..) p.2) _, Rx v l.2⟩
  have Rb (v) (l : v ∈ 𝔹) : R v ∈ 𝔹 := by
    rw [sum_sup] at l ⊢
    exact Cx.map_mem_sup (f := AddMonoidHomClass.toAddMonoidHom R)
      (fun l => Cube.mem_sum.2 fun p => by simp [e, rb p.1 _ (Cube.mem_sum.2 fun x => Cube.mem_sum.1 l (p.1, x))])
      (fun {v} l => Cube.mem_sum.2 fun p => show (fun _ => R v p) ∈ _ from e .. ▸ zsmul_mem (keep (ol p.1) (fun x => Cube.mem_sum.1 l (p.1, x)) p.2) _) l
  have Rl : Cx.Lowers 𝕋 R := fun P v => funext fun p => by
    classical
    have := congrFun (low p.1 (fun k => P (#p.1 + k)) fun x => v (p.1, x)) p.2
    simp only [funext (Cx.degreeProjection_app _ _)] at this
    simp [e, Cx.degreeProjection_app, this, add_assoc]
  have slice (t) : Nearly ε fun v : Finset I × m → _ => v ∈ 𝔸 → (Cx.pr 𝕋 (· < Fintype.card I)).app v = v →
      Z.rest (r t) (fun x => v (t, x)) ∈ Cube.sum fun x => N t (f x) ⊔ L t := by
    have a : On (H t) (Z.rest (r t)).graph := Class.HasMap.sub (.sub .one (.comp (.ofMat _) (cr t).2)) (.comp (cr t).2 (.ofMat _))
    have b := class_sum (On (H t)) fun x => (inner t (f x)).1.2; have c := class_sum (On (H t)) fun x => (inner t (f x)).2.2
    refine ((nearly ((excess_mul_pow (by unfold Cx.only; sites) (by sites) (ox t) (ol t)).trans_le
      ((mul_le_mul_of_nonneg_right (rc t _) (by simp)).trans (h.small t)))).comp (.ofMat (.pull (t, ·)))).mono fun v p x y => ?_
    rw [sum_sup]; simp only [Lin.Map.ofMat_apply, Mat.pull_app] at p
    refine Cx.map_mem_sup (f := AddMonoidHomClass.toAddMonoidHom (Z.rest (r t))) Lin.Map.mem_preimage.1 (apply_mem_pow (On.indep_compl a (ol t)))
      (p ⟨⟨Cube.mem_sum.2 fun i => (Cube.mem_sum.1 x (t, i)).1, Z.mem_only.2 (funext fun i => ?_)⟩, mem_pow.2 fun i => (Cube.mem_sum.1 x (t, i)).2⟩)
    have := congrFun y (t, i)
    simp only [Cx.degreeProjection_app, Cx.prod_deg] at this ⊢; grind only
  let T (q : ℕ) := 𝔸 ⊓ Cx.only 𝕋 (· < Fintype.card I) ⊓ Cube.sum fun p => if #p.1 < q then ⊥ else ⊤
  have mem {q v} : v ∈ T q ↔ (v ∈ 𝔸 ∧ (Cx.pr 𝕋 (· < Fintype.card I)).app v = v) ∧ ∀ p, #p.1 < q → v p = 0 :=
    and_congr (and_congr_right' (Cx.mem_only _)) (Cube.mem_sum.trans (forall_congr' fun p => by split_ifs <;> simp [*, funext_iff]))
  have step (q) : Nearly (2 ^ Fintype.card I * ε) fun v => v ∈ T q → Cx.rest 𝕋 R v ∈ 𝔹 ⊔ T (q + 1) := by
    refine ((Nearly.all slice).le (by simp)).mono fun v s l => ?_
    obtain ⟨⟨a, b⟩, c⟩ := mem.1 l
    have x := Rl (fun k => k - 1 < Fintype.card I) ((Cx.d 𝕋).app v)
    have y := Rl (· < Fintype.card I) v
    simp only [Cx.pr_app_d_app, add_tsub_cancel_right, b] at x y
    have z : (Cx.pr 𝕋 (· < Fintype.card I)).app (Cx.rest 𝕋 R v) = Cx.rest 𝕋 R v := by simp only [Cx.rest_apply, map_sub, Cx.pr_app_d_app, b, ← x, ← y]
    refine mem_sup_iff.2 ⟨(mask fun p => q < #p.1).app (Cx.rest 𝕋 R v), mem.2 ⟨⟨mask_mem _ (sub_mem (sub_mem a (sa.d (Ra v a))) (Ra _ (sa.d a))),
      funext fun p => ?_⟩, fun p l => by rw [mask_app, ite_eq_right (by omega)]⟩, Cube.mem_sum.2 fun p => ?_⟩
    · have := congrFun z p; simp only [Cx.degreeProjection_app, mask_app] at this ⊢; grind only
    by_cases l : q < #p.1
    · simp [mask_app, l]
    have zero {w : Finset I → Ω.M} (h : ∀ t, #t < q → w t = 0) : (cube I).d.app w p.1 = 0 := (cube I).along ⊥ _ _ fun t e => h t (by simp at e; omega)
    refine mem_of_eq (Cube.mem_sum.1 (s p.1 a b) p.2) (funext fun _ => ?_)
    simp [mask_app, l, Cx.rest_apply, Cx.prod_d, e, fun x => zero fun t => c (t, x),
      zero (w := fun t => (-1 : ℤ) ^ #t • r t (fun x => v (t, x)) p.2) fun t l => by simp [fun x => c (t, x) l], ← Pi.smul_def, smul_smul, ← mul_pow]
  have key (q : ℕ) : ∃ r, (zone k U).HasMap r ∧ (∀ v ∈ 𝔹, r v ∈ 𝔹) ∧ (∀ v ∈ 𝕏, r v ∈ 𝕏) ∧
      Nearly (q * (2 ^ Fintype.card I * ε)) fun v => v ∈ T 0 → Cx.rest 𝕋 r v ∈ 𝔹 ⊔ T q := by
    induction q with
    | zero => exact ⟨0, .zero, by simp, by simp, .of_forall (fun v l => inr (by simpa [Cx.rest_apply])) (by simp)⟩
    | succ q ih =>
      obtain ⟨r, c, b, x, n⟩ := ih
      have rest {Y r} (s : Cx.IsSub 𝕋 Y) (h : ∀ v ∈ Y, (r : Ω.Map _ _) v ∈ Y) {v} (a : v ∈ Y) : Cx.rest 𝕋 r v ∈ Y :=
        sub_mem (sub_mem a (s.d (h v a))) (h _ (s.d a))
      refine ⟨r + R * Cx.rest 𝕋 r, c.add (.comp (.pi fun t => ((cr t).mono (zone_mono (sub t))).zsmul _) (.sub (.sub .one (.comp (.ofMat _) c)) (c.comp (.ofMat _)))),
        fun v l => add_mem (b v l) (Rb _ (rest sb b l)), fun v l => add_mem (x v l) (Rx _ (rest sx x l)),
        ((n.and (((step q).lift 1 (T q) 𝔹).comp (Cx.rest 𝕋 r))).le (by simp [add_mul])).mono fun v ⟨p, s⟩ l => ?_⟩
      obtain ⟨u, i, j⟩ := mem_sup_iff.1 (p l)
      obtain ⟨w, i, j, s⟩ := s u i j
      refine mem_of_eq (add_mem (s i) (inl (rest sb Rb j))) ?_
      simp [Cx.rest_apply]; abel
  obtain ⟨r, c, b, x, n⟩ := key (Fintype.card I)
  refine ⟨r, c, b, x, n.mono fun v p a b => SetLike.le_def.1 (sup_le (le_refl 𝔹) (b := T _) fun w l => Cube.mem_sum.2 fun p => ?_)
    (p (mem.2 ⟨⟨a, b⟩, by simp⟩))⟩
  have i := congrFun (mem.1 l).1.2 p; have j := (mem.1 l).2 p
  simp only [Cx.degreeProjection_app, Cx.prod_deg, cube_deg] at i
  simp [show w p = 0 by split_ifs at i; exacts [j (by omega), i.symm]]

variable (base : ∀ x, Z.deg x = 0 ↔ x = o)
include base

theorem exists_retraction : ∃ ρ : Ω.Map (Finset I × m) Unit, (zone k U).HasMap ρ ∧ (∀ v ∈ 𝔹, ρ v ∈ L univ) ∧
    (∀ v ∈ 𝕏, (fun _ => v (univ, o)) - ρ v ∈ N univ (f o) ⊔ univ.sup fun i => X (univ.erase i)) ∧
      Nearly (Fintype.card I * (2 ^ Fintype.card I * ε)) fun v => ∀ u ∈ 𝔸, v - (Cx.d 𝕋).app u ∈ 𝔹 → ρ v ∈ L univ := by
  obtain ⟨sa, sb, sx⟩ := h.isSub
  obtain ⟨r, c, rb, rx, n⟩ := h.exists_homotopy rich
  obtain ⟨H, sub, unc, inner, -, ol⟩ := h.sites univ
  obtain ⟨s, cs, into, fix⟩ := (roomy_zone rich unc).exists_proj (inner (f o)).2
  let θ : Ω.Map (Finset I × m) (Finset I × m) := .comp (1 - .comp (.ofMat (Cx.d 𝕋)) r) (.ofMat (Cx.pr 𝕋 (· = Fintype.card I)))
  have last {v} (l : v ∈ 𝔹) : (1 - s) (fun _ => v (univ, o)) ∈ L univ := by
    obtain ⟨a, i, b, j, e⟩ := Lin.Sub.mem_sup.1 (Cube.mem_sum.1 l (univ, o))
    simpa [← e, fix a i] using sub_mem j (apply_mem (On.indep_compl cs.2 ol) j)
  have kill {v} (l : v ∈ 𝔹) : θ v ∈ 𝔹 := sub_mem (sb.pr _ l) (sb.d (rb _ (sb.pr _ l)))
  refine ⟨(1 - s).comp (.comp (.ofMat (.pull fun _ => (univ, o))) θ),
    .comp (.sub .one (cs.mono (zone_mono sub))) (.comp (.ofMat _) (.comp (.sub .one (.comp (.ofMat _) c)) (.ofMat _))), ?_⟩
  simp only [Lin.Map.comp_apply, Lin.Map.ofMat_apply, Mat.pull_app]
  refine ⟨fun v l => last (kill l), fun v l => ?_, ((n.comp (.ofMat (Cx.pr 𝕋 (· + 1 = Fintype.card I)))).lift (.ofMat (Cx.d 𝕋)) 𝔸 𝔹).mono fun v p u a b => last ?_⟩
  · refine Lin.Sub.mem_sup.2 ⟨_, into fun _ => θ v (univ, o), fun _ => (Cx.d 𝕋).app (r ((Cx.pr 𝕋 (· = Fintype.card I)).app v)) (univ, o),
      Along.apply_mem (Cx.prod_along (cube I) Z cube_along' Z.along) ?_, ?_⟩
    · rintro p (⟨⟨i, j, e⟩, -⟩ | e)
      · exact le_sup (f := fun i => X (univ.erase i)) j (e ▸ Cube.mem_sum.1 (rx _ (sx.pr _ l)) p)
      · simp [(base o).2] at e
    · ext; simp [θ, Cx.degreeProjection_app, (base o).2]; abel
  obtain ⟨u, a, b, p⟩ := p u a b
  refine mem_of_eq (add_mem (kill b) (sb.d (p (sa.pr _ a) (by simp only [Lin.Map.ofMat_apply, Cx.degreeProjection_comp, fun k => and_iff_right_of_imp fun e : k + 1 = Fintype.card I => Nat.lt_of_succ_le e.le])))) ?_
  simp [θ, Cx.rest_apply, Cx.pr_app_d_app]; abel

theorem exists_formula {T B B' : Finset I → τ → Ω.Sub Unit} {W E : Ω.Sub Unit} (sub : V ⊆ U) (unc : ¬V.Countable) (pos : 0 ≤ δ)
    (mem : ∀ t a, zone k V (T t a) ∧ zone k V (B t a)) (w : On Vᶜ W) (mb : Monotone B.uncurry) (mb' : Monotone B'.uncurry)
    (mt : ∀ p q, p ≤ q → T.uncurry p ≤ T.uncurry q ⊔ B.uncurry q)
    (reg : ∀ a, Regular (T · a) (B · a) δ ∧ Regular (T · a ⊓ W) (B' · a) δ)
    (le : ∀ t a, T t a ≤ X t ∧ T t a ⊓ W ≤ A t a ∧ B t a ≤ B' t a ∧ B' t a ≤ N t a ⊔ L t) (top : E ≤ X univ)
    (cocycle : ∀ x ≠ o, E ≤ cut (T · (f x)) (B · (f x)) univ univ) :
    ∃ q : Ω.Map Unit Unit, (zone k U).HasMap q ∧ (∀ e ∈ E, e - q e ∈ N univ (f o) ⊔ univ.sup fun i => X (univ.erase i)) ∧
      (∀ R, On Vᶜ R → (∀ t a, R ≤ N t a) → ∀ e ∈ R, q e ∈ L univ) ∧
      Nearly (Fintype.card I * (2 ^ Fintype.card I * (ε + 2 * Fintype.card m * δ))) fun e =>
        e ∈ E → e ∈ W → e ∈ cut (T · (f o) ⊓ W) (B' · (f o)) univ univ → q e ∈ L univ := by
  classical
  obtain ⟨ρ, c, kill, lift, n⟩ := h.exists_retraction rich base
  have cub := cubical_prod (I := I) h.along
  let K (T : Finset I → τ → Ω.Sub Unit) := Cube.sum fun p : Finset I × m => univ.sup fun i => T (p.1.erase i) (f p.2)
  let S (T : Finset I → τ → Ω.Sub Unit) := Cube.sum fun p : Finset I × m => T p.1 (f p.2)
  have rows {T B : Finset I → τ → Ω.Sub Unit} (mb : Monotone B.uncurry) (mt : ∀ p q, p ≤ q → T.uncurry p ≤ T.uncurry q ⊔ B.uncurry q)
      (reg : ∀ a, Regular (T · a) (B · a) δ) : Nearly (Fintype.card I * (Fintype.card (Finset I × m) * δ)) fun v =>
        v ∈ S B ⊔ K T → (Cx.d 𝕋).app v ∈ S B → ∃ u ∈ K T, v - (Cx.d 𝕋).app u ∈ S B := by
    have := cub.coh_cut (A := fun _ => T) (K := fun t s a => cut (T · a) (B · a) s t) (fun t p q l => sup_le (le_sup_of_le_left (mb l)) <|
      Finset.sup_le fun i j => (mt (p.1.erase i, p.2) (q.1.erase i, q.2) ⟨erase_subset_erase i l.1, l.2⟩).trans <| sup_le
        (le_sup_of_le_right (le_sup (f := fun i => T (q.1.erase i) q.2) j)) (le_sup_of_le_left (mb (b := q) ⟨erase_subset .., le_rfl⟩)))
      (fun c t s a => by simp only [cut, sup_insert]; ac_rfl) pos (fun c t s a _ n => (reg a).of_notMem pos n) univ
    simp only [cut, sup_empty, sup_bot_eq, sum_sup] at this
    refine ((Cx.nearly_coh ..).le this).mono fun v p a b => ?_
    obtain ⟨u, i, j⟩ := p a (by simp) b
    obtain ⟨t, i, l⟩ := mem_sup_iff.1 i
    exact ⟨t, i, by simpa [-Cube.mem_sum] using add_mem j ((Cx.isSub_sum cub.along fun _ _ l => mb l).d l)⟩
  obtain ⟨s, cs, sk, -, sd⟩ := (roomy_zone rich unc).exists_section (A := K T) (B := S B) (.ofMat (Cx.d 𝕋))
    (class_sum _ fun _ => Class.finsetSup _ fun _ _ => (mem ..).1) (class_sum _ fun _ => (mem ..).2)
  let j : Ω.Map Unit (Finset I × m) := .ofMat ((mask (· = (univ, o))).comp (.pull fun _ => ()))
  let κ := Lin.Map.comp (1 - s * .ofMat (Cx.d 𝕋)) j
  have cκ : (zone k V).HasMap κ := .comp (.sub .one (cs.comp (.ofMat _))) (.ofMat _)
  have single {Y : Finset I × m → _} {e} (l : e ∈ Y (univ, o)) : j e ∈ Cube.sum Y := Cube.mem_sum.2 fun p => by by_cases e : p = (univ, o) <;> simp [j, mask_app, e, l]
  have keep {Y e} (o : On Vᶜ Y) (l : e ∈ Y) : κ e ∈ Y.pow _ := apply_mem_pow (On.indep_compl cκ.2 o) (by simpa)
  have eq (e) : κ e = j e - s ((Cx.d 𝕋).app (j e)) := rfl
  have ej (e p) : j e p = if p = (univ, o) then e () else 0 := by simp [j, mask_app]
  clear_value κ j
  refine ⟨ρ.comp κ, c.comp (cκ.mono (zone_mono sub)), fun e l => ?_,
    fun R o l e i => kill _ (Cube.mem_sum.2 fun p => inl (l _ _ (mem_pow.1 (keep o i) p))), ?_⟩
  · have a : K T ≤ 𝕏 := sum_mono fun p => Finset.sup_le fun i _ => (le ..).1.trans (h.mono_X (erase_subset ..))
    have b : (univ.sup fun i => T (univ.erase i) (f o)) ≤ univ.sup fun i => X (univ.erase i) := sup_mono_fun fun i _ => (le ..).1
    have := add_mem (lift (κ e) (eq e ▸ sub_mem (single (Y := (X ·.1)) (top l)) (a (sk _)))) (inr (b (Cube.mem_sum.1 (sk ((Cx.d 𝕋).app (j e))) (univ, o))))
    refine mem_of_eq (this) ?_
    ext; simp [eq, ej]; abel
  have hung := rows (T := (T · · ⊓ W)) mb' (fun p q l => (inf_le_inf_right W (mt p q l)).trans <|
    (Indep.sup_inf (On.indep_compl (mem q.1 q.2).1.2 w) (On.indep_compl (mem q.1 q.2).2.2 w)).trans_le
      (sup_le_sup_left (inf_le_left.trans (le q.1 q.2).2.2.1) _)) (reg · |>.2)
  refine ((((rows mb mt (reg · |>.1)).comp (.comp (.ofMat (Cx.d 𝕋)) j)).and ((hung.and n).comp κ)).le (le_of_eq (by simp; ring))).mono fun e ⟨p, q, r⟩ x y z => ?_
  simp only [Lin.Map.comp_apply, Lin.Map.ofMat_apply, Cx.sq, zero_mem, forall_const] at p
  obtain ⟨u, a, b⟩ := p <| sum_sup.le <| Cube.mem_sum.2 fun p => Along.apply_mem (Cx.prod_along (cube I) Z cube_along' Z.along) fun q l => by
    by_cases n : q = (univ, o); swap; · simp [ej, n]
    subst n
    rcases l with ⟨⟨i, -, l⟩, -⟩ | ⟨l, d⟩
    · simpa using l.ge (mem_univ i)
    · simpa [ej, ← l, cut] using cocycle p.2 (fun e => by simp [e] at d) x
  have one : j e ∈ S B' ⊔ K (T · · ⊓ W) := sum_sup.le (single (Y := fun p => cut (T · (f p.2) ⊓ W) (B' · (f p.2)) p.1 univ) z)
  have two : s ((Cx.d 𝕋).app (j e)) ∈ K (T · · ⊓ W) := Cube.mem_sum.2 fun p => by
    rw [← finsetSup_inf fun i => On.indep_compl (mem (p.1.erase i) (f p.2)).1.2 w]
    exact Lin.Sub.mem_inf.2 ⟨Cube.mem_sum.1 (sk _) p, mem_pow.1 (apply_mem_pow (On.indep_compl cs.2 w) ((Cx.isSub_pow W).d (single (Y := fun _ => W) y))) p⟩
  have three : S B ≤ S B' := sum_mono fun _ => (le ..).2.2.1
  obtain ⟨u, a, b⟩ := q (eq e ▸ sub_mem one (inr two))
    (three (by rw [eq, map_sub]; exact sd _ (mem_sup_iff.2 ⟨_, Lin.Map.mem_image.2 ⟨u, a, rfl⟩, b⟩)))
  have four : K (T · · ⊓ W) ≤ 𝔸 := sum_mono fun p => Finset.sup_le fun i _ =>
    (le_inf (le ..).2.1 (inf_le_left.trans (le ..).1)).trans (h.mono_top _ (erase_subset ..))
  have five : S B' ≤ 𝔹 := sum_mono fun _ => (le ..).2.2.2
  exact r u (four a) (five b)

end Columns
end SteinbergForms.Cycle.Split
