import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.Twist

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Pairs

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Summit.Prime.Strong
open Robustness.Compare (hit sectionAction_sectionAction map_sectionAction IsNearIsoToQuotients)
open Robustness.Link (gauge_le kos)
open Robustness.Covers (Cvx)
open Summit.Model.Over (mem_step)

variable {P ι J F : Type} [Limit.Divisors P] {d n : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {χ : Change 𝕐.C 𝕐.Fn 𝕋.base.C 𝕋.base.Fn} {a b c o : Deg H}

variable (𝕐) in
noncomputable def axesAt (a : Deg H) : Fin (d + 1) → Subring.center 𝕐.Ring := Classical.epsilon (Products.Lat.Divides 𝕐 · a (d • a.1))

theorem divides_at (cv : Cvx a) : Products.Lat.Divides 𝕐 (axesAt 𝕐 a) a (d • a.1) := Classical.epsilon_spec (Robustness.Compare.exists_divides 𝕐 cv)

variable (𝕐) in
noncomputable def words (b o : Deg H) (m : Fin (d + 1) × Fin (d + 1)) : 𝕐.Ring := axesAt 𝕐 o m.1 * axesAt 𝕐 b m.2

theorem words_mem (p : Cvx b) (q : Cvx o) (m) : words 𝕐 b o m ∈ 𝕐.all.sec ↑(b + o - 0) :=
  𝕐.all.mul_mem_sub (b := b) (by simpa using (divides_at p).1 _) (mem_step ((divides_at q).1 _) b)

theorem fills_comp {K G : Type} [OpField K] [Fintype F] {M : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {s : F → 𝕐.Ring} {t : G → 𝕐.Ring} {x y} (p : ∀ i, s i ∈ 𝕐.all.sec ↑(c - b))
    (q : ∀ i, t i ∈ 𝕐.all.sec ↑(b - a)) (k : Rk ⊤ (⨆ i, (hit M b c (s i)).range) ≤ x) (l : Rk ⊤ (⨆ i, (hit M a b (t i)).range) ≤ y) :
    Rk ⊤ (⨆ i : F × G, (hit M a c (s i.1 * t i.2)).range) ≤ x + Fintype.card F * y := by
  refine (Rk.triangle ..).trans (add_le_add k ((Rk.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ y fun i _ => ?_).trans_eq (by simp))))
  rw [← Submodule.map_top, Rk.map_left]
  exact (Rk.anti_right (iSup_le fun j => by rintro _ ⟨v, rfl⟩; exact Submodule.mem_iSup_of_mem (i, j) ⟨v, (sectionAction_sectionAction (q j) (p i) v).symm⟩)).trans l

theorem mem_images {K V M : Type} [Ring K] [AddCommGroup V] [AddCommGroup M] [Module K V] [Module K M] {U : Submodule K V} (φ : F → V →ₗ[K] M) (m) {v} (k : v ∈ U) : φ m v ∈ ⨆ m, U.map (φ m) :=
  Submodule.mem_iSup_of_mem m (Submodule.mem_map_of_mem k)

theorem images_le {K V M : Type} [Ring K] [AddCommGroup V] [AddCommGroup M] [Module K V] [Module K M] {U : Submodule K V} {φ : F → V →ₗ[K] M} {Z B : Submodule K M}
    (k : ∀ m, ∀ v ∈ U, φ m v ∈ B) (l : Z ≤ B) : (⨆ m, U.map (φ m)) ⊔ Z ≤ B := sup_le (iSup_le fun m => Submodule.map_le_iff_le_comap.2 (k m)) l

variable [Fintype ι] [DecidableEq ι] [Fintype F] {T T' : ι → Leaf H 𝕋 χ} {𝒯 : ι → Set (Deg H)} {𝓞 : AddSubmonoid (Deg H)} {h u : ι → Deg H} {side : ι → Bool} {x y : ι → 𝕋.base.C}
  {w : J → ι → 𝕋.base.C} {R : Submodule 𝕋.base.Cᵐᵒᵖ (ι → 𝕋.base.C)} {η : ℝ} {ε : ι → ENNReal} (r : ∀ l, (T l).Row (x l) (y l) 0) (e : ∀ l, Shift (T l) (T' l) (u l))

variable (T 𝒯 side) in
noncomputable abbrev dead (j : Bool) (b : Deg H) : Submodule 𝕋.base.Cᵐᵒᵖ ((total T).obj b) := ((toHalf (fun l => (T l).clean (𝒯 l)) side j).app b).hom.ker

variable (𝒯 side R) in
noncomputable def spread (b o c : Deg H) : Submodule 𝕋.base.Cᵐᵒᵖ ((total T).obj c) :=
  (⨆ m, (relation r R).map (hit (total T) 0 c (words 𝕐 b o m))) ⊔ dead T 𝒯 side true _ ⊓ dead T 𝒯 side false _

theorem pi_fills {K : Type} [OpField K] {V M W : ι → Type} [∀ l, AddCommGroup (V l)] [∀ l, Module Kᵐᵒᵖ (V l)] [∀ l, AddCommGroup (M l)] [∀ l, Module Kᵐᵒᵖ (M l)] [∀ l, AddCommGroup (W l)]
    [∀ l, Module Kᵐᵒᵖ (W l)] (π : ∀ l, M l →ₗ[Kᵐᵒᵖ] W l) (L : ∀ l, F → V l →ₗ[Kᵐᵒᵖ] M l) (Z : Submodule Kᵐᵒᵖ (∀ l, M l)) (ker : ∀ v : ∀ l, M l, (∀ l, π l (v l) = 0) → v ∈ Z)
    (img : ∀ m t, LinearMap.piMap (L · m) t ∈ Z) : Rk ⊤ Z ≤ ∑ l, Rk ⊤ (⨆ m, (π l ∘ₗ L l m).range) := by
  rw [← Rk.pi]
  refine gauge_le Rk (.piMap π) fun v _ => ⟨fun _ _ => trivial, fun k => ?_⟩
  choose z sum using fun l => (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) (fun m => (π l ∘ₗ L l m).range) (π l (v l))).1 (by simpa using k l trivial)
  choose t eq using fun l m => (z l m).2
  refine (Z.sub_mem_iff_left (Z.sum_mem (t := .univ) fun m _ => img m (t · m))).1 (ker _ fun l => ?_)
  rw [Pi.sub_apply, Finset.sum_apply, map_sub, map_sum, ← sum]; exact sub_eq_zero.2 (Finset.sum_congr rfl fun m _ => (eq l m).symm)

local notation "𝐃" => dead T' (fun l => Set.preimage (· + u l) (𝒯 l)) side

noncomputable def lifts (c : Deg H) (σ : F → 𝕐.Ring) (m : F × Fin (d + 1)) : (total T).obj 0 →ₗ[𝕋.base.Cᵐᵒᵖ] (total T').obj c := .piMap fun l => (e l).lift c (σ m.1 * axesAt 𝕐 (u l) m.2)

variable (𝒯 side R) in
noncomputable def moved (c : Deg H) (σ : F → 𝕐.Ring) : Submodule 𝕋.base.Cᵐᵒᵖ ((total T').obj c) := (⨆ m, (relation r R).map (lifts e c σ m)) ⊔ 𝐃 true c ⊓ 𝐃 false c

variable (w h n u) in
def AreSpelt (b o : Deg H) (σ : F → 𝕐.Ring) : Prop := ∃ r' : ∀ l, (T l).Row (x l) (y l) ((n + 1) • h l + o), (∃ j, ∀ l, w j l = (r' l).p) ∧
  ∀ i m k, ∃ j, ∀ l, (r l).Spells (r' l) (axesAt 𝕐 ((n + 1) • h l - (b + u l)) i * (σ m * axesAt 𝕐 (u l) k)) (w j l)

theorem sectionAction_total_apply (s v l) : (hit (total T) a b s v l).1 = hit (T l).V a b s (v l) :=
  (congrArg Subtype.val (pi_act (Tests.Filtration.of_mem ..) v l)).trans (sub_act (Tests.Filtration.of_mem ..) (T l).Y (v l))

variable (rel : Relates side x y w R η) (pure : ∀ l, (T l).IsTorsionReduced (𝒯 l) 𝓞 (h l) (n + 1) (ε l)) (late : ∀ l, ∀ t ∈ 𝒯 l, Weak.ample H (t - u l)) (sum : ∑ l, ε l ≤ .ofReal η) (am : Weak.ample H b)
  (below : ∀ l, Weak.ample H (h l) ∧ Cvx (n • h l - (b + u l)) ∧ Weak.ample H (u l - d • b)) (pole : o ∈ 𝓞 ∧ Cvx o)

include pure late sum am below pole

set_option maxHeartbeats 800000 in
theorem fills_words : Rk ⊤ ((⨆ m, (lifts e (b + o) (words 𝕐 b o) m).range) ⊔ 𝐃 true _ ⊓ 𝐃 false _) ≤ (d + 1) * (d + 2) * .ofReal η := by
  have cb : Cvx b := Weak.isConvex_of_ample am; have cc := cb.add pole.2
  generalize eq : (⨆ m, (lifts e (b + o) (words 𝕐 b o) m).range) ⊔ 𝐃 true _ ⊓ 𝐃 false _ = Z
  have img m t : lifts e (b + o) (words 𝕐 b o) m t ∈ Z := eq.le (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem m (LinearMap.mem_range_self _ t)))
  refine le_trans (pi_fills (fun l => toMod (T l).Y ((T l).torsion (𝒯 l)) ∘ₗ (e l).back cc) (fun l (m : _ × Fin (d + 1)) => (e l).lift (b + o) (words 𝕐 b o m.1 * axesAt 𝕐 (u l) m.2))
    Z (fun v z => ?_) img) ?_
  · have key j : v ∈ 𝐃 j (b + o) := (mem_ker (fun l => (T' l).clean ((· + u l) ⁻¹' 𝒯 l)) side).2 fun l _ =>
      (congrArg (· ∈ _) (((e l).map cc).apply_symm_apply (v l).1)).mp ((((e l).clean (late l)).mem cc _).2.1 ((toMod_zero (T l).Y ((T l).torsion (𝒯 l))).1 (z l)))
    exact eq.le (Submodule.mem_sup_right ⟨key true, key false⟩)
  grw [← sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => (Rk.anti_right (Y' := ⨆ m : _ × Fin (d + 1), (hit ((T l).Y.mod ((T l).torsion (𝒯 l))) 0 (b + o + u l) (words 𝕐 b o m.1 * axesAt 𝕐 (u l) m.2)).range)
    (iSup_mono fun m => ?_)).trans ?_
  · rintro _ ⟨v, rfl⟩
    obtain ⟨v, rfl⟩ := toMod_onto (T l).Y ((T l).torsion (𝒯 l)) v
    rw [act_toMod]; exact ⟨v, congrArg (toMod (T l).Y ((T l).torsion (𝒯 l))) (Subtype.ext (((e l).map cc).symm_apply_eq.2 ((e l).val_lift cc _ v)))⟩
  obtain ⟨ah, high, low⟩ := below l
  replace high := high.add (Weak.isConvex_of_ample ah); have nat := Products.Rough.convex_nsmul cb d
  have last := ((pure l).poles _ (nsmul_mem pole.1 d)).choose_spec.fills ((pure l).poles _ (nsmul_mem pole.1 _)).choose_spec ⟨cb.add (e l).cv, pole.2⟩ (divides_at pole.2)
  rw [add_right_comm] at last
  have second := (Robustness.Compare.axes_fill (b := u l) (c := b + u l) (sub_add_cancel ..) (add_comm ..)).trans
    ((pure l).calm low ((high.add cb).add nat).congr am (high.add (e l).cv).congr (divides_at cb))
  have first := (pure l).fill (sub_add_cancel (u l) _ ▸ (Weak.ample H).add low nat) (high.add cb).congr (divides_at (e l).cv)
  replace last := fills_comp (s := fun i => (axesAt 𝕐 o i).1) (t := fun i => (axesAt 𝕐 b i).1) (by simpa using (divides_at pole.2).1) (by simpa using (divides_at cb).1) last.le second
  replace last := fills_comp (s := words 𝕐 b o) (t := fun i => (axesAt 𝕐 (u l) i).1) (fun m => by simpa using words_mem cb pole.2 m) (by simpa using (divides_at (e l).cv).1) last first
  exact last.trans_eq (by simp; ring)

include rel

set_option maxHeartbeats 800000 in
theorem graph_le {σ : F → 𝕐.Ring} (mem : ∀ m, σ m ∈ 𝕐.all.sec ↑(b + o - 0)) (spelt : AreSpelt n h u w r b o σ) (j k) :
    Rk (moved 𝒯 side R r e (b + o) σ ⊓ 𝐃 j _) (𝐃 k _) ≤ ((d + 1) * (Fintype.card F * (d + 1) + 3) + 1 : ℕ) * .ofReal η := by
  have both j : 𝐃 true (b + o) ⊓ 𝐃 false _ ≤ 𝐃 j _ := by cases j; exacts [inf_le_right, inf_le_left]
  have cc : Cvx (b + o) := .add (Weak.isConvex_of_ample am) pole.2
  have step l : Weak.ample H ((n + 1) • h l - (b + u l)) := (by module : h l + (n • h l - (b + u l)) = (n + 1) • h l - (b + u l)) ▸ (Weak.ample H).add (below l).1 (below l).2.1
  have div l := divides_at (𝕐 := 𝕐) (Weak.isConvex_of_ample (step l))
  have same l v := (((e l).clean (late l)).mem cc (((e l).map cc).symm v)).2.trans (iff_of_eq (congrArg (· ∈ _) (((e l).map cc).apply_symm_apply v)))
  obtain ⟨r', one, letters⟩ := spelt
  let z l i := hit (T l).V (b + o + u l) ((n + 1) • h l + o) (axesAt 𝕐 ((n + 1) • h l - (b + u l)) i)
  rw [moved, sup_comm, sup_inf_assoc_of_le _ (both j)]
  refine (Rk.sup_le_add ..).trans (add_le_of_nonpos_of_le (Rk.eq_zero (both k)).le ((single_le rel 𝒯 r r' (lifts e (b + o) σ)
    (fun i => .piMap fun l => (z l i).restrict (fun _ m => (T l).Y.keeps (Tests.Filtration.of_mem ..) m) ∘ₗ (e l).back cc) one
    (fun i m => (letters i m.1 m.2).imp fun _ k l => ⟨_, k l, fun v => ?_⟩) ((Finset.sum_le_sum fun l _ => (pure l).few o pole.1 _ le_rfl).trans sum) j k (A := 𝐃 j _) (B := 𝐃 k _)
    (fun i v m l p => ?_) fun U dies => ?_).trans_eq (by simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring)))
  · exact (congrArg (z l i) (((e l).map cc).symm_apply_eq.2 ((e l).val_lift cc _ (v l)))).trans
      (sectionAction_sectionAction (𝕐.all.mul_mem_sub (b := u l) (by simpa using (divides_at (e l).cv).1 m.2) (by simpa using mem m.1)) (by convert (div l).1 i using 3; abel) _)
  · exact ((T l).torsion (𝒯 l)).keeps (Tests.Filtration.of_mem ..) ((same l _).2 ((mem_ker (fun l => (T' l).clean ((· + u l) ⁻¹' 𝒯 l)) side).1 m l p))
  refine (side_le (fun l => (T' l).Y.row (b + o)) (fun l => ((T l).Y.row _ ⊓ ⨅ i, (((T l).torsion (𝒯 l)).row _).comap (z l i)).comap ((e l).map cc).symm.toLinearMap)
    (fun l => ((T' l).torsion ((· + u l) ⁻¹' 𝒯 l)).row _) side k (U := U) (U' := 𝐃 k _) fun v m => ⟨fun l p => ⟨((e l).back cc (v l)).2,
      (Submodule.mem_iInf _).2 fun i => (T l).le_torsion _ _ (dies i v m l p)⟩, (mem_ker (fun l => (T' l).clean ((· + u l) ⁻¹' 𝒯 l)) side).2⟩).trans (le_trans (Finset.sum_le_sum fun l _ => ?_) sum)
  refine (Rk.anti_right (Y' := (((T l).torsion (𝒯 l)).row _).comap ((e l).map cc).symm.toLinearMap) fun v => (same l v).1).trans ((Rk.comap_le ..).trans ((rk_common ..).trans ?_))
  have ab := (Weak.ample H).add am (e l).cv
  rw [add_right_comm b, show (n + 1) • h l + o = b + u l + o + ((n + 1) • h l - (b + u l)) by abel]
  exact (((pure l).poles o pole.1).choose_spec.common ⟨Weak.isConvex_of_ample ab, Weak.isConvex_of_ample (step l)⟩ (div l).1).trans ((Robustness.Compare.socle_le (div l).1).2.trans
    ((pure l).calm ab (Weak.isConvex_of_ample (step l)) (step l) (Cvx.of (Weak.isConvex_of_ample ab)).congr (div l)))

set_option maxHeartbeats 800000 in
theorem total_le (one : ∃ j, ∀ l, w j l = (r l).p) (j) : Rk ⊤ (moved 𝒯 side R r e (b + o) (words 𝕐 b o) ⊔ 𝐃 j _) ≤ ((d + 1) * (d + 2) + 2 * (d + 1) ^ 3 : ℕ) * .ofReal η := by
  have old := (relation_kernel_comparison r rel (j := one.choose) one.choose_spec j).1
  have cc : Cvx (b + o) := .add (Weak.isConvex_of_ample am) pole.2
  simp only [Transport.Frame.gauge_eq, inf_top_eq] at old
  refine (Rk.triangle ..).trans ((add_le_add (fills_words (side := side) e pure late sum am below pole) ((Rk.sup_le_add ..).trans (add_le_add ((Rk.iSup_le_sum ..).trans
    (Finset.sum_le_card_nsmul _ _ (.ofReal η + .ofReal η) fun m _ => ?_)) (Rk.eq_zero (le_sup_of_le_left le_sup_right)).le))).trans_eq (by simp; ring))
  rw [← Submodule.map_top, Rk.map_left]
  refine (Rk.anti_right (sup_le (fun v k => Submodule.mem_sup_left (Submodule.mem_sup_left (mem_images (lifts e (b + o) (words 𝕐 b o)) m k))) fun v k => Submodule.mem_sup_right ?_)).trans old
  refine (mem_ker (fun l => (T' l).clean ((· + u l) ⁻¹' 𝒯 l)) side).2 fun l p => (T' l).le_torsion _ _ ?_
  exact (congrArg (· ∈ _) ((e l).val_lift cc _ (v l))).mpr (((e l).mem cc _).2.1 ((T l).X.keeps (Tests.Filtration.of_mem ..) ((mem_ker T side).1 k l p)))

theorem ties_top_moved_words (one : ∃ j, ∀ l, w j l = (r l).p) (spelt : AreSpelt n h u w r b o (words 𝕐 b o)) :
    IsNearIsoToQuotients ⊤ (moved 𝒯 side R r e (b + o) (words 𝕐 b o)) (𝐃 · _) (((d + 3) ^ 4 : ℕ) * .ofReal η) := fun j => by
  simp only [Transport.Frame.gauge_eq, inf_top_eq]
  exact ⟨(total_le r e rel pure late sum am below pole one j).trans (by refine mul_le_mul_left (Nat.cast_le.2 ?_) _; ring_nf; omega), fun k =>
    (graph_le r e rel pure late sum am below pole (words_mem (Weak.isConvex_of_ample am) pole.2) spelt j k).trans (by refine mul_le_mul_left (Nat.cast_le.2 ?_) _; simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega)⟩

set_option maxHeartbeats 800000 in
theorem exact_moved (one : ∃ j, ∀ l, w j l = (r l).p) {s} (cv : Cvx a ∧ Cvx c) (mem : s ∈ 𝕐.all.sec ↑(b + o - (a + c)))
    (spelt : AreSpelt n h u w r b o (Sum.elim (words 𝕐 b o) (s * words 𝕐 a c ·))) :
    Rk ((moved 𝒯 side R r e (a + c) (words 𝕐 a c)).map (hit (total T') _ (b + o) s)) (moved 𝒯 side R r e (b + o) (words 𝕐 b o)) ≤ (2 * (d + 3) ^ 4 : ℕ) * .ofReal η := by
  have single := graph_le r e rel pure late sum am below pole (Sum.rec (words_mem (Weak.isConvex_of_ample am) pole.2) fun m => 𝕐.all.mul_mem_sub (words_mem cv.1 cv.2 m) mem) spelt true false
  generalize eq : moved 𝒯 side R r e (b + o) (Sum.elim (words 𝕐 b o) (s * words 𝕐 a c ·)) = B at single
  have inside m v (k : v ∈ relation r R) : lifts e (b + o) (Sum.elim (words 𝕐 b o) (s * words 𝕐 a c ·)) m v ∈ B := eq.le (Submodule.mem_sup_left (mem_images _ m k))
  have own : moved 𝒯 side R r e (b + o) (words 𝕐 b o) ≤ B := images_le (fun m => inside (.inl m.1, m.2)) (le_sup_right.trans eq.le)
  have keeps j {v} (k : v ∈ 𝐃 j (a + c)) : hit (total T') _ (b + o) s v ∈ 𝐃 j _ :=
    (map_sectionAction (toHalf (fun l => (T' l).clean ((· + u l) ⁻¹' 𝒯 l)) side j) v).trans ((congrArg _ k).trans (map_zero _))
  refine (Rk.mono_left (?_ : _ ≤ B)).trans ((Rk.triangle _ (moved 𝒯 side R r e (b + o) (words 𝕐 b o) ⊔ 𝐃 true _ ⊓ B) _).trans ((add_le_add
    (le_trans ?_ (total_le r e rel pure late sum am below pole one true)) ((Rk.sup_le_add ..).trans (add_le_of_nonpos_of_le (Rk.self _).le (le_trans (gauge_le Rk .id fun v m => ?_) single)))).trans ?_))
  · refine Submodule.map_le_iff_le_comap.2 (images_le (fun m v k => ?_) fun v k => eq.le (Submodule.mem_sup_right ⟨keeps _ k.1, keeps _ k.2⟩))
    refine (congrArg (· ∈ B) (funext fun l => Subtype.ext ?_)).mpr (inside (.inr m.1, m.2) v k)
    have cc : Cvx (b + o) := .add (Weak.isConvex_of_ample am) pole.2
    refine (sectionAction_total_apply s _ l).trans ((congrArg _ ((e l).val_lift (cv.1.add cv.2) _ (v l))).trans (.trans ?_ ((e l).val_lift cc _ (v l)).symm))
    rw [← (e l).comm _ cc, sectionAction_sectionAction (𝕐.all.mul_mem_sub (b := u l) (by simpa using (divides_at (e l).cv).1 m.2) (by simpa using words_mem cv.1 cv.2 m.1)) (by rwa [add_sub_add_right_eq_sub]),
      Sum.elim_inr, mul_assoc]
  · rw [← sup_inf_assoc_of_le _ own, Rk.inf_self]; exact Rk.mono_left le_top
  · exact ⟨⟨m.2, m.1⟩, fun k => Submodule.mem_sup_right ⟨m.1, k⟩⟩
  rw [← add_mul, ← Nat.cast_add]; refine mul_le_mul_left (Nat.cast_le.2 ?_) _; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring_nf; omega

end FormsAsCovers.Summit.Prime.Pairs
