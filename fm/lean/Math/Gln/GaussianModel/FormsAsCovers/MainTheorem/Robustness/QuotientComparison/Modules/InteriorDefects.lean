import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.DefectsAndLengths

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Finset Summit.Prime
open Robustness.Link (kos differential gauge_le)
open Robustness.Covers (Cvx)
open Products.Lat (Divides)

variable {P K : Type} [Grand.Limit.Divisors P] [OpField K] {d k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b c h u : Deg H} {η : ENNReal}
  {M W Q : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {α β : Type} [Fintype α] [Fintype β]

variable (Y) in
theorem exists_divides (cv : Cvx u) : ∃ x : Fin (d + 1) → Subring.center Y.Ring, Products.Lat.Divides Y x u (d • u.1) :=
  (Y.all.params cv).imp fun _ k => Products.Spans.divides_of_isChart _ k.1

variable (M a b) in
noncomputable def table (s : α → β → Y.Ring) : (α → M.obj a) →ₗ[Kᵐᵒᵖ] β → M.obj b := .pi fun j => ∑ i, hit M a b (s i j) ∘ₗ .proj i

omit [Fintype β] in
theorem table_apply (s : α → β → Y.Ring) (v j) : table a b M s v j = ∑ i, hit M a b (s i j) (v i) := LinearMap.sum_apply ..

variable (W Q η a b) in
def Mimics : Prop := ∀ {α β : Type} [Fintype α] [Fintype β] (s : α → β → Y.Ring), (∀ i j, s i j ∈ Y.all.sec ↑(b - a)) →
  Rk (table a b Q s).range ⊥ ≤ Rk (table a b W s).range ⊥ + (Fintype.card α + Fintype.card β) * η ∧
    Rk (table a b W s).ker ⊥ ≤ Rk (table a b Q s).ker ⊥ + (Fintype.card α + Fintype.card β) * η

theorem act_one_act_one_of_eq (e : a = b) (v) : hit M b a 1 (hit M a b 1 v) = v := by subst e; simp [hit, Tests.Filtration.of_one, M.act_one]

theorem pairs_le {x : Fin k → Subring.center Y.Ring} (mem : ∀ i, (x i).1 ∈ Y.all.sec u) {Z : Submodule Kᵐᵒᵖ (Fin k → M.obj (a + u))}
    (eq : ∀ v ∈ Z, ∀ i j, hit M (a + u) (a + u + u) (x i) (v j) = hit M (a + u) (a + u + u) (x j) (v i)) :
    Rk Z (LinearMap.pi (hit M a (a + u) <| x ·)).range ≤ kos Rk M (Y.all.cen u <| x ·) u a := by
  let f : (Fin k → M.obj (a + u)) →ₗ[Kᵐᵒᵖ] ∀ U : Finset (Fin k), M.obj (a + #U • u) := .pi fun U => ∑ i, if U = {i} then hit M (a + u) _ 1 ∘ₗ .proj i else 0
  have one v {U i} (e : U = {i}) : f v U = hit M (a + u) _ 1 (v i) := by subst e; simp [f]
  have zero v {U} (e : #U ≠ 1) : f v U = 0 := by simp [f, show ∀ i, U ≠ {i} from fun i k => e (by simp [k])]
  have move {a b a' b' : Deg H} (p : a = a') (q : b = b') (e : b - a = u) i v : (M.act a' b' (Y.all.cen u (x i))).hom (hit M a a' 1 v) = hit M b b' 1 (hit M a b (x i) v) := by
    subst p q e; simp [hit, Tests.Filtration.of_one, M.act_one]; rfl
  refine gauge_le Rk f fun v m => ⟨funext fun T => (Products.Whole.diff_apply ..).trans ?_, fun ⟨w, e⟩ => ⟨hit M _ a 1 (w ∅), funext fun i => ?_⟩⟩
  · by_cases two : #T = 2; swap
    · exact sum_eq_zero fun i n => by rw [zero v (by have := card_erase_add_one n; omega), map_zero, smul_zero]
    obtain ⟨i, j, lt, rfl⟩ : ∃ i j, i < j ∧ T = {i, j} := let ⟨i, j, n, e⟩ := card_eq_two.1 two; n.lt_or_gt.elim (⟨i, j, ·, e⟩) (⟨j, i, ·, e.trans (pair_comm ..)⟩)
    have top : a + u + u = a + #{i, j} • u := by rw [card_pair lt.ne]; module
    have p : ({i, j} : Finset _).erase i = {j} := erase_insert (by simpa using lt.ne)
    have q : ({i, j} : Finset _).erase j = {i} := pair_comm j i ▸ erase_insert (by simpa using lt.ne')
    rw [sum_pair lt.ne, one v p, one v q]
    erw [move (by simp [p]) top (by simp), move (by simp [q]) top (by simp)]
    rw [eq v m i j, ← add_smul, show Koszul.sign i {i, j} + Koszul.sign j {i, j} = 0 by simp [Koszul.sign, prod_pair lt.ne, lt, lt.not_gt], zero_smul]; rfl
  replace e := congrArg (hit M _ (a + u) 1) (((Products.Whole.diff_apply (M := M) ..).symm.trans (congrFun e {i})).trans (one v rfl))
  rw [act_one_act_one_of_eq (by simp), sum_singleton, erase_singleton, show Koszul.sign i {i} = 1 by simp [Koszul.sign, filter_singleton], one_smul, ← act_one_act_one_of_eq (M := M) (b := a) (by simp) (w ∅)] at e
  erw [move (b := a + u) (by simp) (by simp) (by simp), act_one_act_one_of_eq (by simp)] at e
  exact e

theorem rk_le_range {V V' : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup V'] [Module Kᵐᵒᵖ V'] (f : V →ₗ[Kᵐᵒᵖ] V') (U) : Rk U ⊥ ≤ Rk (U.map f) ⊥ + Rk f.ker ⊥ := by
  rw [Rk.map_left]; exact Rk.triangle ..

theorem Mimics.size (k : Mimics (a + u) c η W Q) {x z : Fin (d + 1) → Subring.center Y.Ring} (mem : ∀ i, (x i).1 ∈ Y.all.sec u) (deg : ∀ i, (z i).1 ∈ Y.all.sec ↑(c - (a + u + u)))
    (inj : ⨅ i, (hit W a (a + u) (x i)).ker = ⊥) (flaw : kos Rk Q (Y.all.cen u <| x ·) u a ≤ η) (socle : Rk (⨅ i, (hit Q (a + u + u) c (z i)).ker) ⊥ ≤ η) :
    Rk (⊤ : Submodule Kᵐᵒᵖ (W.obj a)) ⊥ ≤ Rk (⊤ : Submodule Kᵐᵒᵖ (Q.obj a)) ⊥ + ((d + 1) ^ 3 + (d + 1) ^ 2 + (d + 1) + 1) * η := by
  have step i b := Summit.Model.Over.mem_step (mem i) b
  let s (l : Fin (d + 1)) (n : (Fin (d + 1) × Fin (d + 1)) × Fin (d + 1)) : Y.Ring := (if l = n.1.2 then (z n.2).1 * x n.1.1 else 0) - if l = n.1.1 then (z n.2).1 * x n.1.2 else 0
  have sec (p : Prop) [Decidable p] i j : (if p then (z i).1 * x j else 0) ∈ Y.all.sec ↑(c - (a + u)) := by split_ifs; exacts [Y.all.mul_mem_sub (step ..) (deg i), zero_mem _]
  let r (M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (n : Fin (d + 1) × Fin (d + 1)) : (Fin (d + 1) → M.obj (a + u)) →ₗ[Kᵐᵒᵖ] M.obj (a + u + u) :=
    hit M _ _ (x n.1) ∘ₗ .proj n.2 - hit M _ _ (x n.2) ∘ₗ .proj n.1
  have val M v n : table (a + u) c M s v n = hit M _ c (z n.2) (r M n.1 v) := by
    have ite (p : Prop) [Decidable p] t w : hit M (a + u) c (if p then t else 0) w = if p then hit M _ c t w else 0 := by
      split_ifs; exacts [rfl, by simpa using sectionAction_sum (M := M) (b := c) (s := Empty.elim) nofun w]
    have sub {p q} (i : p ∈ Y.all.sec ↑(c - (a + u))) (j : q ∈ Y.all.sec ↑(c - (a + u))) w : hit M (a + u) c (p - q) w = hit M _ c p w - hit M _ c q w :=
      eq_sub_of_add_eq (by simpa using (sectionAction_sum (M := M) (s := ![p - q, q]) (Fin.forall_fin_two.2 ⟨sub_mem i j, j⟩) w).symm)
    simp only [table_apply, s, r, sub (sec ..) (sec ..), ite, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, sectionAction_sectionAction (step ..) (deg _)]; rfl
  have first : Rk (⊤ : Submodule Kᵐᵒᵖ (W.obj a)) ⊥ ≤ Rk (table (a + u) c W s).ker ⊥ := gauge_le Rk (.pi (hit W a (a + u) <| x ·)) fun v _ =>
    ⟨funext fun n => (val ..).trans ((congrArg _ (sub_eq_zero.2 (sectionAction_comm (x n.1.1) (step ..) (step n.1.2 a) (by abel) v))).trans (map_zero _)),
      fun e => inj.le ((Submodule.mem_iInf _).2 (congrFun (show _ = _ from e)))⟩
  have second : Rk (table (a + u) c Q s).ker (LinearMap.pi (r Q)).ker ≤ (d + 1) ^ 2 * η := (gauge_le Rk (.pi (r Q)) fun v (e : _ = _) =>
    ⟨fun n _ => (Submodule.mem_iInf _).2 fun i => (val Q v (n, i)).symm.trans (congrFun e _), fun e => funext (e · trivial)⟩ :
      _ ≤ Rk (.pi .univ fun _ => ⨅ i, (hit Q (a + u + u) c (z i)).ker) (.pi .univ fun _ => ⊥)).trans (by grw [Rk.pi, socle]; simp [sq])
  grw [first, (k s fun _ _ => sub_mem (sec ..) (sec ..)).2, Rk.triangle _ (LinearMap.pi (r Q)).ker, second, Rk.triangle (LinearMap.pi (r Q)).ker (LinearMap.pi (hit Q a (a + u) <| x ·)).range,
    pairs_le mem fun v (e : _ = _) i j => sub_eq_zero.1 (congrFun e (i, j)), flaw, ← Submodule.map_top, Rk.map_left, Rk.anti_right (X := (⊤ : Submodule Kᵐᵒᵖ (Q.obj a))) bot_le]
  exact le_of_eq (by simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring)

theorem Mimics.rank (k : Mimics a b η W Q) {p : α → Deg H} {s : α → α → Y.all.Alg H} (deg : ∀ i j, s i j ∈ Y.all.deg H (p j - p i))
    (each : ∀ i, ∃ x z : Fin (d + 1) → Y.Ring, (∀ n, x n ∈ Y.all.sec ↑(p i - a)) ∧ (∀ n, z n ∈ Y.all.sec ↑(b - p i)) ∧ Rk ⊤ (⨆ n, (hit Q a (p i) (x n)).range) ≤ η ∧
      Rk (⨅ n, (hit Q (p i) b (z n)).ker) ⊥ ≤ η) : Rk (Generic.matrix Q p p s).range ⊥ ≤ Rk (Generic.matrix W p p s).range ⊥ + 2 * (d + 2) * Fintype.card α * η := by
  choose x z mx mz onto inj using each
  choose t mt eq using fun i j => Tests.Filtration.exists_of (deg i j)
  let G (M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) : (α × Fin (d + 1) → M.obj a) →ₗ[Kᵐᵒᵖ] ∀ i, M.obj (p i) := .pi fun i => ∑ n, hit M a _ (x i n) ∘ₗ .proj (i, n)
  let E (M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) : (∀ i, M.obj (p i)) →ₗ[Kᵐᵒᵖ] α × Fin (d + 1) → M.obj b := .pi fun n => hit M _ b (z n.1 n.2) ∘ₗ .proj n.1
  have val M : table a b M (fun m n : α × Fin (d + 1) => z n.1 n.2 * (t m.1 n.1 * x m.1 m.2)) = E M ∘ₗ Generic.matrix M p p s ∘ₗ G M := LinearMap.ext fun v => funext fun n => by
    simp only [table_apply, E, G, Generic.matrix, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply, map_sum, Fintype.sum_prod_type,
      ← sectionAction_sectionAction (Y.all.mul_mem_sub (mx ..) (mt ..)) (mz ..), ← sectionAction_sectionAction (mx ..) (mt ..)]
    simp only [hit, eq]
  have near := (k (fun m n : α × Fin (d + 1) => z n.1 n.2 * (t m.1 n.1 * x m.1 m.2)) fun _ _ => Y.all.mul_mem_sub (Y.all.mul_mem_sub (mx ..) (mt ..)) (mz ..)).1
  rw [val, val, LinearMap.range_comp _ (E Q), LinearMap.range_comp _ (E W), Rk.map_left (E W)] at near
  have ker : Rk (E Q).ker ⊥ ≤ Fintype.card α * η := (gauge_le Rk .id fun v (e : _ = _) => ⟨fun i _ => (Submodule.mem_iInf _).2 fun n => by exact congrFun e (i, n), fun e => funext (e · trivial)⟩ :
    Rk (E Q).ker ⊥ ≤ Rk (.pi .univ fun i => ⨅ n, (hit Q (p i) b (z i n)).ker) (.pi .univ fun _ => ⊥)).trans ((Rk.pi ..).trans_le ((sum_le_sum fun i _ => inj i).trans_eq (by simp)))
  have coker : Rk ⊤ (G Q).range ≤ Fintype.card α * η := by
    refine (Rk.mono (Submodule.pi_top .univ).ge fun v m => ?_ : _ ≤ Rk _ (.pi .univ fun i => ⨆ n, (hit Q a (p i) (x i n)).range)).trans
      ((Rk.pi ..).trans_le ((sum_le_sum fun i _ => onto i).trans_eq (by simp)))
    choose w e using fun i => (Submodule.mem_iSup_finset_iff_exists_sum (s := univ) (fun n => (hit Q a (p i) (x i n)).range) (v i)).1 (by simpa using m i trivial)
    choose y o using fun i n => (w i n).2
    exact ⟨fun n => y n.1 n.2, funext fun i => (LinearMap.sum_apply ..).trans ((sum_congr rfl fun n _ => o i n).trans (e i))⟩
  grw [Rk.triangle _ (Generic.matrix Q p p s ∘ₗ G Q).range, rk_le_range (E Q) (Generic.matrix Q p p s ∘ₗ G Q).range, near, ker,
    Rk.mono (LinearMap.range_comp_le_range (G W) (Generic.matrix W p p s)) bot_le, LinearMap.range_comp, ← Submodule.map_top (Generic.matrix Q p p s), Rk.map_le, coker]
  exact le_of_eq (by simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring)

theorem Mimics.fill (k : Mimics a c η W Q) {x z : Fin (d + 1) → Y.Ring} (mx : ∀ n, x n ∈ Y.all.sec ↑(b - a)) (mz : ∀ n, z n ∈ Y.all.sec ↑(c - b)) (onto : Rk ⊤ (⨆ n, (hit Q a b (x n)).range) ≤ η)
    (inj : Rk (⨅ n, (hit Q b c (z n)).ker) ⊥ ≤ η) : Rk (⊤ : Submodule Kᵐᵒᵖ (Q.obj b)) ⊥ ≤ Rk (⨆ n, (hit W a b (x n)).range) ⊥ + 2 * (d + 2) * η := by
  have val (M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) : (table a c M fun i j => z j * x i).range = (⨆ n, (hit M a b (x n)).range).map (.pi (hit M b c <| z ·)) := by
    have e v : table a c M (fun i j => z j * x i) v = LinearMap.pi (hit M b c <| z ·) (∑ n, hit M a b (x n) (v n)) :=
      funext fun j => (table_apply ..).trans ((sum_congr rfl fun n _ => (sectionAction_sectionAction (mx n) (mz j) _).symm).trans (map_sum (hit M b c (z j)) ..).symm)
    refine le_antisymm (by rintro _ ⟨v, rfl⟩; exact ⟨_, Submodule.sum_mem_iSup fun n => ⟨v n, rfl⟩, (e v).symm⟩) (Submodule.map_le_iff_le_comap.2 (iSup_le fun n => ?_))
    rintro _ ⟨v, rfl⟩
    exact ⟨Pi.single n v, (e _).trans (congrArg _ ((Fintype.sum_eq_single n fun i e => by rw [Pi.single_eq_of_ne e, map_zero]).trans (by rw [Pi.single_eq_same])))⟩
  have near := (k (fun i j => z j * x i) fun _ _ => Y.all.mul_mem_sub (mx _) (mz _)).1
  rw [val, val] at near
  grw [Rk.triangle ⊤ (⨆ n, (hit Q a b (x n)).range), onto, rk_le_range (.pi (hit Q b c <| z ·)) (⨆ n, (hit Q a b (x n)).range), near, LinearMap.ker_pi, inj, Rk.map_left,
    Rk.anti_right (X := ⨆ n, (hit W a b (x n)).range) bot_le]
  exact le_of_eq (by simp only [Fintype.card_fin]; push_cast; ring)

theorem axes_fill {x : Fin (d + 1) → Subring.center Y.Ring} (e : a + d • u = b) (o : b + u = c) : Rk ⊤ (⨆ i, (hit M b c (x i)).range) ≤ kos Rk M (Y.all.cen u <| x ·) u a := by
  obtain rfl : a + #(univ : Finset (Fin (d + 1))) • u = c := by rw [← o, ← e, card_fin]; module
  refine gauge_le Rk (.single Kᵐᵒᵖ (fun U : Finset (Fin (d + 1)) => M.obj (a + #U • u)) univ) fun v _ => ⟨funext fun T => (Products.Whole.diff_apply ..).trans (sum_eq_zero fun i _ => by
    rw [LinearMap.coe_single, Pi.single_eq_of_ne (ne_of_mem_of_not_mem' (mem_univ i) (notMem_erase i T)).symm, map_zero, smul_zero]), fun ⟨w, k⟩ => ?_⟩
  rw [← (Products.Whole.diff_apply (M := M) ..).symm.trans ((congrFun k univ).trans (Pi.single_eq_same ..))]
  refine Submodule.sum_mem_iSup fun i => zsmul_mem ?_ _
  obtain rfl : a + #(univ.erase i) • u = b := by simpa using e
  exact ⟨w _, by rw [hit, sub_eq_of_eq_add' o.symm]; rfl⟩

def HasSmallDefect (M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (h : Deg H) (k : ℕ) (η : ENNReal) : Prop := ∀ ⦃a u : Deg H⦄ ⦃x : Fin (d + 1) → _⦄, Weak.ample H a → Cvx (k • h - a) → Weak.ample H u →
  Cvx (k • h - u) → Products.Lat.Divides Y x u (d • u.1) → kos Rk M (Y.all.cen u <| x ·) u a ≤ η

def IsGuided (W : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (h : Deg H) (k : ℕ) (η : ENNReal) : Prop := ∃ Q : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ), Products.Rough.HasLengths Q ∧
  (∀ ⦃a u : Deg H⦄ ⦃x : Fin (d + 1) → _⦄, Cvx (a + (d * (k + 1)) • h) → Cvx ((2 * k + 3) • h - a) → Weak.ample H u → Cvx ((k + 1) • h - u) → Products.Lat.Divides Y x u (d • u.1) →
    kos Rk Q (Y.all.cen u <| x ·) u a ≤ η) ∧ ∀ i ≤ 2 * k + 3, ∀ j ≤ 2 * k + 3, Mimics (i • h) (j • h) η W Q

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_rank_top_iSup_range_le : ∃ C : ℕ, ∀ {P K : Type} [Grand.Limit.Divisors P] [OpField K] {X : Summit.Model P d} {Y : X.Over} {H} {h : Deg H} {W : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {η n k},
    Weak.ample H h → (d + 2) * n = k → IsGuided W h k η → (∀ a, Cvx a → Cvx (k • h - a) → socle W a (((d + 1) * (k + 1)) • h) = ⊥) → HasSmallDefect W h n (C * η) ∧
    ∀ ⦃b : Deg H⦄ ⦃y : Fin (d + 1) → _⦄, Weak.ample H b → Cvx (k • h - b) → Products.Lat.Divides Y y b (d • b.1) → Rk ⊤ (⨆ i, (hit W 0 b (y i)).range) ≤ C * η := by
  refine ⟨1 + 2 ^ (d + 1) * ((d + 1) ^ 3 + (d + 1) ^ 2 + (d + 1) + 1 + 4 * (d + 2)), fun {P K _ _ X Y H h W η n k} am eq guide clean => ?_⟩
  obtain ⟨Q, _, calm, mimic⟩ := guide
  have ch : Cvx h := Weak.isConvex_of_ample am
  have nat {v : Deg H} (c : Cvx v) (n : ℕ) : Cvx (n • v) := Products.Rough.convex_nsmul c n
  have good {v} (c : Cvx (v - h)) : Weak.ample H v := add_sub_cancel h v ▸ (Weak.ample H).add am c
  have common {b v c z} (p q r s) (k : Products.Lat.Divides Y z (v : Deg H) (d • v.1)) (e : b + v = c) : Rk (⨅ i, (hit Q b c (z i)).ker) ⊥ ≤ η := e ▸ (socle_le k.1).2.trans (calm p q r s k)
  have size {b} (l : Weak.ample H b ∧ Cvx (k • h - b)) :
      Rk (⊤ : Submodule Kᵐᵒᵖ (W.obj b)) ⊥ ≤ Rk (⊤ : Submodule Kᵐᵒᵖ (Q.obj b)) ⊥ + ((d + 1) ^ 3 + (d + 1) ^ 2 + (d + 1) + 1) * η := by
    have cb : Cvx b := Weak.isConvex_of_ample l.1
    obtain ⟨y, dy⟩ := exists_divides Y (u := (k + 1) • h - b) (l.2.add ch).congr
    obtain ⟨z, dz⟩ := exists_divides Y (cb.add ch)
    exact Mimics.size (c := (2 * k + 3) • h) (u := (k + 1) • h - b) (z := z) (by rw [add_sub_cancel]; exact @mimic _ (by omega) _ le_rfl) dy.1 (fun i => by convert dz.1 i using 3; module)
      (bot_unique ((le_socle dy (nat cb (d + 1)).congr rfl).trans (clean b cb l.2).le))
      (calm (cb.add (nat ch (d * (k + 1)))) (l.2.add (nat ch (k + 3))).congr (good l.2.congr) cb.congr dy)
      (common (l.2.add (nat ch (d * (k + 1) + k + 2))).congr (cb.add ch).congr (good cb.congr) l.2.congr dz (by module))
  refine And.symm ⟨fun b y ab l dy => ?_, fun a u x low high au short div => ?_⟩
  · have cb : Cvx b := Weak.isConvex_of_ample ab
    obtain ⟨z, dz⟩ := exists_divides Y (u := (k + 1) • h - b) (l.add ch).congr
    have := Mimics.fill (x := (y ·)) (@mimic 0 (by omega) (k + 1) (by omega)) (by simpa using dy.1) dz.1 ((axes_fill (u := b) (sub_add_cancel ..) (by simp)).trans
      (calm (nat l d |>.add (nat ch d)).congr ((nat cb d).add (nat ch (2 * k + 3))).congr ab (l.add ch).congr dy))
      (common (cb.add (nat ch (d * (k + 1)))) (l.add (nat ch (k + 3))).congr (good l.congr) cb.congr dz (add_sub_cancel ..))
    rw [zero_smul] at this
    obtain rfl | fin := eq_or_ne η ⊤; · rw [ENNReal.mul_top (by positivity)]; exact le_top
    refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨Rk.ne_top _ _, by finiteness⟩)
      ((Rk.mono_left (le_top (a := ⨆ i, (hit W 0 b (y i)).range))).trans (size ⟨ab, l⟩))) ?_
    grw [Rk.add_of_le le_top bot_le, size ⟨ab, l⟩, this, ← Nat.one_le_two_pow]
    exact (le_self_add (b := (2 * d + 5) * η)).trans_eq (by push_cast; ring)
  have cu : Cvx u := Weak.isConvex_of_ample au
  have mem i : (Y.all.cen u (x i)).1 ∈ Y.all.deg H u := Tests.Filtration.of_mem ..
  have rows (U : Finset (Fin (d + 1))) : Weak.ample H (a + #U • u) ∧ Cvx (k • h - (a + #U • u)) := ⟨(Weak.ample H).add low (nat cu #U),
    ((high.add (nat short (d + 1))).add (cu.smul (sub_nonneg.2 (Nat.cast_le.2 (card_finset_fin_le U))))).congr (by rw [← eq]; module)⟩
  have rank := Mimics.rank (@mimic 0 (by omega) (k + 1) (by omega)) (coef_mem (a := a) mem) fun U => by
    have l := rows U; generalize a + #U • u = b at l
    have cb : Cvx b := Weak.isConvex_of_ample l.1
    obtain ⟨z, dz⟩ := exists_divides Y (u := (k + 1) • h - b) (l.2.add ch).congr
    obtain ⟨y, dy⟩ := exists_divides Y cb
    exact ⟨(y ·), _, by simpa using dy.1, dz.1, (axes_fill (u := b) (sub_add_cancel ..) (by simp)).trans (calm (nat l.2 d |>.add (nat ch d)).congr ((nat cb d).add (nat ch (2 * k + 3))).congr l.1
      (l.2.add ch).congr dy), common (cb.add (nat ch (d * (k + 1)))) (l.2.add (nat ch (k + 3))).congr (good l.2.congr) cb.congr dz (add_sub_cancel ..)⟩
  have fin := ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => Rk.ne_top _ _) (le_add_self.trans (kos_add (M := Q) (a := a) mem).le)
  refine ENNReal.le_of_add_le_add_right fin ((add_le_add le_rfl (mul_le_mul_right rank 2)).trans ?_)
  grw [mul_add, ← add_assoc, ← differential_eq, kos_add mem, sum_le_sum fun U _ => size (rows U), sum_add_distrib, ← kos_add mem,
    calm (a := a) (Cvx.add (Weak.isConvex_of_ample low) (nat ch _)) ((high.add (nat ch (k + (d + 1) * n + 3))).congr (by rw [← eq]; module)) au
      ((short.add (nat ch ((d + 1) * n + 1))).congr (by rw [← eq]; module)) div]
  exact le_of_eq (by simp only [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)

end FormsAsCovers.Summit.Robustness.Compare
