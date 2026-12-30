import Gln.GaussianModel.Varieties.Contraction.Rounding.Main
import Gln.GaussianModel.Varieties.Transfer.ReductionToLines

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open CategoryTheory Filter RamanujanBound Function Finset Toric Local Local.Value
open Jets (rlen)

attribute [local irreducible] Value.eval Value.pure Value.map Mod.tensAct Value.sub Value.part Value.mark

variable {A ι κ α : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} {S : Blocks} [Fintype ι] [Fintype κ] [Fintype α]

def IsForm (f : ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ), (ι → Q) → Q) : Prop := ∃ o : ι → G.O, ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ) x, f Q x = ∑ i, Q.op (o i) (x i)

def IsSystem (P : ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ), (ι → Q) → Prop) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (o : κ → ι → G.O), ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ) x, P Q x ↔ ∀ k, ∑ i, Q.op (o k i) (x i) = 0

theorem IsForm.sum {f : κ → ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ), (ι → Q) → Q} (h : ∀ k, IsForm (G := G) (ι := ι) (f k)) (o : κ → G.O) : IsForm fun Q x => ∑ k, Q.op (o k) (f k Q x) := by
  choose c h using h; exact ⟨fun i => ∑ k, o k * c k i, fun Q x => by simpa [h] using sum_comm⟩

theorem IsForm.zero {f} : IsForm (G := G) (ι := ι) f → IsSystem fun Q x => f Q x = 0 | ⟨o, h⟩ => ⟨Unit, inferInstance, fun _ => o, by simp [h]⟩

theorem IsSystem.all {P : κ → ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ), (ι → Q) → Prop} (h : ∀ k, IsSystem (G := G) (ι := ι) (P k)) : IsSystem fun Q x => ∀ k, P k Q x := by
  choose J _ o h using h; exact ⟨Σ k, J k, inferInstance, fun p => o p.1 p.2, by simp [h, Sigma.forall]⟩

theorem IsSystem.congr {P P' : ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ), (ι → Q) → Prop} (h : IsSystem P) (k : ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ) x, P' Q x ↔ P Q x) :
    IsSystem P' := by simpa only [IsSystem, k] using h

theorem exists_weights {I : Type*} (μ : (I → ℝ) →L[ℝ] ℝ) : ∃ (J : Type) (_ : Fintype J) (m : J → I) (c : J → ℝ), ∀ x, μ x = ∑ j, c j * x (m j) := by
  obtain ⟨n, c, g, q⟩ := Submodule.mem_span_set'.1 ((LinearMap.mem_span_iff_continuous (f := .proj (R := ℝ) (φ := fun _ : I => ℝ)) μ.toLinearMap).2 μ.continuous)
  choose m k using (g · |>.2)
  exact ⟨_, inferInstance, m, c, fun x => by simpa [← k] using LinearMap.congr_fun q.symm x⟩

theorem IsSystem.and {P P'} : IsSystem (G := G) (ι := ι) P → IsSystem P' → IsSystem fun Q x => P Q x ∧ P' Q x
  | ⟨J, _, o, h⟩, ⟨K, _, p, k⟩ => ⟨J ⊕ K, inferInstance, Sum.elim o p, by simp [h, k]⟩

abbrev Local.Value.onWhole {Λ : Type} [Ring Λ] (Q : G.Value Λ) {N} (h : Q.Whole N) : G.Value Λ :=
  ⟨N, .mk' ⟨⟨fun x => (Q.op x).restrict (h x), by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp⟩

abbrev Local.Value.quotient {Λ : Type} [Ring Λ] (Q : G.Value Λ) {N} (h : Q.Whole N) : G.Value Λ :=
  ⟨Q ⧸ N, .mk' ⟨⟨fun x => N.mapQ N (Q.op x) (h x), by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp⟩

namespace Layout
variable (L : Layout S G) (X : Variety A) [e : Embedded X S] [Jets.Base X]

structure IsTerm (c : ℚ) (s : ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ), (ι → Q) → L.sec X Q) : Prop where
  mem {Λ : Type} [Ring Λ] (Q : G.Value Λ) (x) : s Q x ∈ L.top X Q ⊤ c
  form (l) : IsForm fun Q x => Q.eval l (s Q x)

variable {L X} {c d : ℚ} {s : ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ), (ι → Q) → L.sec X Q}

theorem IsTerm.sum {s : κ → ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ), (ι → Q) → L.sec X Q}
    (h : ∀ k, L.IsTerm (ι := ι) X c (s k)) (o : κ → G.O) : L.IsTerm X c fun Q x => ∑ k, (L.sec X Q).op (o k) (s k Q x) :=
  ⟨fun Q x => sum_mem fun k _ => whole_top (fun _ _ => id) c _ _ ((h k).mem Q x), fun l => (IsForm.sum (h · |>.form l) (L.frame.shift <| o ·)).imp @fun _ q _ _ Q x =>
    (map_sum ..).trans ((sum_congr rfl fun _ _ => eval_op ..).trans (q Q x))⟩

theorem IsTerm.congr {t : ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ), (ι → Q) → L.sec X Q} (h : L.IsTerm X c s) (k : ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ) x, t Q x = s Q x) : L.IsTerm X c t := by
  rwa [show @t = @s from funext₂ fun _ _ => funext₂ k]

theorem IsTerm.zero (h : L.IsTerm X c s) : IsSystem fun Q x => s Q x = 0 := by
  obtain ⟨_, v, l, -, sum⟩ := (L.isPiece X c).exists_coords
  obtain ⟨J, _, o, k⟩ := IsSystem.all fun j => (h.form (l j)).zero
  exact ⟨J, ‹_›, o, fun Q x => .trans ⟨fun z _ => (congrArg _ z).trans (map_zero _), fun z => (sum Q _ (h.mem Q x).2).symm.trans (sum_eq_zero fun j _ => by rw [z, map_zero])⟩ (k Q x)⟩

theorem IsTerm.rep [Nonempty S.ι] [L.Divisible] {y} (m : y ∈ L.deg X (d - c)) (h : L.IsTerm X c s) : L.IsTerm X d fun Q x => rep (L.sec X Q).spared y (s Q x) := by
  refine deg_induction (P := fun c d y _ => ∀ s : ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ), (ι → Q) → L.sec X Q,
    L.IsTerm X c s → L.IsTerm X d fun Q x => Layout.rep (L.sec X Q).spared y (s Q x)) (fun c o _ s h => ?_) (fun c d k m s h => ?_) (fun c d x y _ _ i j s h => ?_)
    (fun _ _ _ _ _ _ _ _ i j s h => by simpa only [map_mul] using! j _ (i s h)) m s h
  · exact (IsTerm.sum (κ := Unit) (fun _ => h) fun _ => G.spare o).congr fun Q _ => (LinearMap.congr_fun (rep_op (L.sec X Q).spared o) _).trans (by rw [Fintype.sum_unique]; rfl)
  · simp only [rep_gen _ (L.adm_between ..) m]
    obtain ⟨𝔣, _, m, en, rfl⟩ := m
    obtain ⟨_, v, k, -, sum⟩ := (L.isPiece X c).exists_coords
    refine ⟨fun Q x => maps_top (fun _ _ => id) c d en _ (h.mem Q x), fun l => (IsForm.sum (h.form <| k ·) fun j => G.mat _ (coefs l (v j) fun i => (m i).map
      Algebra.TensorProduct.includeRight)).imp @fun _ q _ _ Q x => .trans ?_ (q Q x)⟩
    conv_lhs => dsimp only; rw [← sum Q _ (h.mem Q x).2]
    exact (congrArg _ ((LinearMap.congr_fun (sec_ker m) _).trans (map_sum ..))).trans ((map_sum ..).trans (sum_congr rfl fun j _ =>
      Q.toMod.eval_act ((Bounds.right ..).adm (L.adm_between X c d)) (en.map _) ..))
  · simpa using IsTerm.sum (κ := Bool) (s := fun b _ _ Q z => Layout.rep (L.sec X Q).spared (cond b x y) (s Q z)) (Bool.rec (j s h) (i s h)) 1

open Transfer MvPolynomial in
variable (L X) in
theorem exists_equations [Rational A] (b : ℕ) (m) : ∃ (n : ℕ) (l : Fin n → _) (o : Fin n → Fin n → G.O), ∀ {Λ : Type} [Ring Λ] (Q : G.Value Λ), ∀ s ∈ L.top X Q ⊤ b,
    s ∈ L.mark X Q ⊥ m ↔ ∀ j, ∑ k, Q.op (o j k) (Q.eval (l k) s) = 0 := by
  obtain ⟨𝒪, K, _, _, _, _, _, _, _, _, _, _, defined⟩ := Transfer.exists_ring A fun _ : Unit => m
  obtain ⟨B, _, inside⟩ := exists_order A fun k => (L.conj k).comp (toBar 𝒪 K)
  obtain ⟨n, h⟩ := exists_vectors X fun _ => b
  obtain ⟨v, l, h⟩ := h L
  choose mem sum using h
  choose s ms hs using fun i (ω : _ × _) => (e.deg_eq _).le (mem i ω.1 ω.2)
  replace hs (i ω) : e.reduce (s i ω) = _ := hs i ω
  have sum' := sum
  simp only [← hs] at sum'
  choose q _ idem cut using fun i => exists_like (m := fun _ : Unit => m.turn L.conj) (u := L.u i) B.val Subtype.val_injective (ms i) (fun f h => ⟨(l i · (e.reduce f)), by
    simpa [Transfer.bar_map, Algebra.smul_def, weightedHomogeneousComponent_of_mem (forms_eq.ge (map_mem_support (algebraMap A Qbar) (forms_eq.le h)))] using
      coords_bar X (sum' i) (f.map (algebraMap A Qbar))⟩) fun k => by
    choose P _ eq using (defined · k)
    rw [ideal_conj (m := m k) (m' := m.turn L.conj k) (L.conj k) rfl]
    exact (exists_presents_self 𝒪 _ (finite_degrees _)).imp fun _ ⟨_, h⟩ => ⟨_, (h.exps eq).map (RingHom.codRestrict _ B (inside k)) (L.conj k) rfl⟩
  refine ⟨_, fun b i u => l i (b, u), fun j k => (Transfer.parts L.frame (q · ()) k j).unop, fun Q t h => .trans (.of_eq (congrArg _ (Tens.ext fun c => .symm ?_)))
    ((sum_mem_mark B X L whole_bot hs ms sum' (idem · ()) (cut · ()) fun b => Q.eval (fun i u => l i (b, u)) t).trans (by simp [Transfer.rows, Value.matrix]))⟩
  simpa only [map_sum, eval_pure] using eval_rel ((top_eq X L Q ⊤ b).le h).2 (fun b => pair c (v b).1) (fun b i u => l i (b, u)) c (.of_forall fun i u p h => by
    simpa [pair, Fintype.sum_prod_type, mul_comm] using congrArg (c i u) (sum i _ p h))

theorem IsTerm.mark [Transfer.Rational A] {b : ℕ} (h : L.IsTerm X b s) (m) : IsSystem fun Q x => s Q x ∈ L.mark X Q ⊥ m := by
  obtain ⟨n, l, o, k⟩ := L.exists_equations X b m
  simpa only [k _ _ (h.mem ..)] using IsSystem.all fun j => (IsForm.sum (h.form <| l ·) (o j)).zero

theorem rep_pi [Nonempty S.ι] [L.Divisible] {Λ : Type} [Ring Λ] (M : G.Mod Λ _) (y : L.Ops X) : ∀ s a, rep (M.pi α).spared y s a = rep M.spared y (s a) :=
  Ops.induction y (fun o _ _ => by rw [rep_op (M.pi α).spared, rep_op]; rfl) (fun _ _ a l _ _ => by rw [rep_gen (M.pi α).spared a l, rep_gen _ a l]; rfl)
    (fun _ _ a b _ _ => by simp only [map_add]; exact congrArg₂ (· + ·) (a ..) (b ..)) fun _ _ a b _ _ => by simp only [map_mul]; exact (a ..).trans (congrArg _ (b ..))

end Layout

namespace Place
variable (v : Place A)

def NearlyProportionalToLength (f : ∀ {Λ : Type} [Ring Λ] [BigLength Λ] (Q : v.Value Λ), Submodule Λ Q → ℝ) : Prop := ∃ r, ∀ ε > 0, ∀ᶠ n in atTop,
  ∀ {Λ : Type} [Ring Λ] [BigLength Λ] {Q : v.Value Λ} {N}, Q.Fine v.π N → (∀ x ∈ v.thin n, ∀ q ∈ N, Q.op x q = 0) → |f Q N - r * rlen Λ N| ≤ ε * rlen Λ N

variable {v}

theorem NearlyProportionalToLength.sum {f : κ → ∀ {Λ : Type} [Ring Λ] [BigLength Λ] (Q : v.Value Λ), Submodule Λ Q → ℝ} (h : ∀ k, v.NearlyProportionalToLength (f k)) (c : κ → ℝ)
    {g : ∀ {Λ : Type} [Ring Λ] [BigLength Λ] (Q : v.Value Λ), Submodule Λ Q → ℝ}
    (eq : ∀ {Λ : Type} [Ring Λ] [BigLength Λ] {Q : v.Value Λ} {N}, Q.Fine v.π N → g Q N = ∑ k, c k * f k Q N) : v.NearlyProportionalToLength g := by
  choose r h using h
  refine ⟨∑ k, c k * r k, fun ε p => ?_⟩
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt p (∑ k, |c k|)
  filter_upwards [eventually_all.2 (h · η p)] with n h Λ _ _ Q N fine z
  refine .trans ?_ (mul_le_mul_of_nonneg_right lt.le realLength_nonneg)
  simp only [eq fine, sum_mul, ← sum_sub_distrib, mul_assoc, ← mul_sub]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => by grw [abs_mul, h k fine z])

theorem nearlyProportionalToLength_system {P : ∀ {Λ : Type} [Ring Λ] (Q : v.Value Λ), Submodule Λ (ι → Q)} (h : IsSystem fun Q x => x ∈ P Q) : 
    v.NearlyProportionalToLength fun {Λ} _ _ Q N => rlen Λ ↥(.pi .univ (fun _ => N) ⊓ P Q) := by
  obtain ⟨J, _, o, h⟩ := h
  obtain ⟨r, k⟩ := v.exists_rank o
  refine ⟨Fintype.card ι - r, fun ε p => (k ε p).mono @fun n k Λ _ _ Q N f z => Eq.trans_le (Eq.trans ?_ (abs_sub_comm ..))
    (k Λ (Q.onWhole f.whole) f.fin.1 fun x m => LinearMap.ext fun q => Subtype.ext (z x m q.1 q.2))⟩
  have := f.fin
  have x := rlen_eq_rlen_inf_ker_add_rlen_map (.pi .univ fun _ : ι => N) (Q.matrix o)
  have y := rlen_map_eq_of_comp_eq (u := (Q.onWhole f.whole).matrix o) (f := Q.matrix o) (i := N.subtype.compLeft ι) (j := N.subtype.compLeft J) (A := ⊤) (B := .pi .univ fun _ => N)
    Subtype.val_injective.comp_left (LinearMap.ext fun q => funext fun j => by simp [Value.matrix]; rfl)
    ((Submodule.map_top _).trans (N.subtype.range_compLeft ι |>.trans (by simp)))
  rw [show (Q.matrix o).ker = P Q by ext; simp [h, Value.matrix, funext_iff], realLength_pi, sum_const, card_univ, nsmul_eq_mul, ← y, Submodule.map_top] at x
  exact congrArg abs (by rw [sub_mul, x, show rlen Λ (Q.onWhole f.whole) = rlen Λ N from rfl]; ring)

theorem nearlyProportionalToLength_weigh [Nonempty S.ι] [Transfer.Rational A] {L : Layout S v.toLocal} [L.Divisible] {X : Variety A} [Embedded X S] [Jets.Base X]
    {w} (μ : Round.Weight (L.Window X w)) {W : Problem S v.Coef α} (fin : W.Finite) (b : ℕ) : 
    v.NearlyProportionalToLength fun Q N => Layout.Func.twist (Layout.weigh μ) b ((L.sec X Q).pi α) (L.sol X Q N W) := by
  classical
  obtain ⟨J, _, m, c, eq⟩ := exists_weights μ
  refine .sum (fun j => ?_) c fun _ => eq _
  generalize m j = m
  have := fin.fintype
  choose n x l mem sum using fun i => (L.isPiece X ((m.src i).a.1 + b)).exists_coords
  let R {Λ : Type} [Ring Λ] (Q : v.Value Λ) : ((Σ i, Shape (m.src i).V.shape × α × Fin (n i)) → Q) →ₗ[Λ] ∀ i, Shape (m.src i).V.shape → ((L.sec X Q).pi α).spared :=
    .pi fun i => .pi fun p => .pi fun a => ∑ j, Q.pure (x i j) ∘ₗ .proj ⟨i, p, a, j⟩
  have hR {Λ : Type} [Ring Λ] (Q : v.Value Λ) y i p a : R Q y i p a = ∑ j, Q.pure (x i j) (y ⟨i, p, a, j⟩) := LinearMap.sum_apply ..
  have t i p a : L.IsTerm X ((m.src i).a.1 + b) fun Q y => R Q y i p a := ⟨fun Q y => hR Q y i p a ▸ sum_mem fun j _ => pure_mem (fun _ _ => id) trivial (mem i j), fun l =>
    (IsForm.sum (f := fun j _ _ _ y => y ⟨i, p, a, j⟩) (fun j => ⟨Pi.single ⟨i, p, a, j⟩ 1, by simp [Pi.single_apply, apply_ite, DFunLike.ite_apply]⟩) _).imp @fun _ q _ _ Q y =>
      (congrArg _ (hR ..)).trans ((map_sum ..).trans ((sum_congr rfl fun _ _ => eval_pure ..).trans (q Q y)))⟩
  have app {J : Type} [Fintype J] (i : J → _) {P} (f : ∀ j, m.src (i j) ⟶ P) p a :
      L.IsTerm X (P.a.1 + b) fun Q y => ∑ j, apply (Layout.rep ((L.sec X Q).pi α).spared) (f j).1 (R Q y (i j)) p a := by
    refine (Layout.IsTerm.sum (fun j => .sum (fun q => (t (i j) q a).rep (d := P.a.1 + b) (cast_mem ((f j).2 p q))) 1) 1).congr fun Q y => ?_
    simp only [Pi.one_apply, map_one, Module.End.one_apply]
    exact sum_congr rfl fun j _ => (congrFun (on_apply ..) a).trans ((Finset.sum_apply ..).trans (sum_congr rfl fun _ _ => Layout.rep_pi (L.sec X Q) ..))
  let N {Λ : Type} [Ring Λ] (Q : v.Value Λ) := Submodule.pi .univ fun i => space (Layout.rep ((L.sec X Q).pi α).spared) (fun a => L.sol X Q ⊤ W (a.1 + b)) (m.src i)
  let f {Λ : Type} [Ring Λ] (Q : v.Value Λ) := LinearMap.pi fun j => ∑ i, apply (Layout.rep ((L.sec X Q).pi α).spared) (m.entry i j).1 ∘ₗ .proj i
  have sys : IsSystem fun Q y => y ∈ (N Q).comap (R Q) := by
    refine (IsSystem.all fun i => (IsSystem.all fun p => .all fun c : W => Layout.IsTerm.mark (b := (m.src i).a.1 + b)
      (Nat.cast_add (R := ℚ) .. ▸ Layout.IsTerm.sum (t i p) (c.1.2 · |>.unop)) c.1.1).and <| .all fun p => .all fun a =>
        (Layout.IsTerm.sum (κ := Bool) (s := Bool.rec _ _) (Bool.rec (t i p a) (app (fun _ : Unit => i) (fun _ => 𝟙 _) p a)) (cond · 1 (-1))).zero).congr fun Q y => ?_
    refine Set.mem_univ_pi.trans (forall_congr' fun i => and_congr (Set.mem_univ_pi.trans (forall_congr' fun p => ?_)) (by simp [funext_iff, add_neg_eq_zero]; rfl))
    exact mem_sol.trans ((and_iff_right fun a => (t i p a).mem Q y).trans (Subtype.forall'.trans (forall_congr' fun _ => .of_eq (congrArg _ (form_apply ..)))))
  have sys' : IsSystem fun Q y => y ∈ (N Q).comap (R Q) ⊓ (f Q ∘ₗ R Q).ker :=
    sys.and ((IsSystem.all fun j => .all fun p => .all fun a => (app id (m.entry · j) p a).zero).congr fun Q y => by simp [f, funext_iff])
  refine .sum (κ := Bool) (f := Bool.rec _ _) (Bool.rec (nearlyProportionalToLength_system sys') (nearlyProportionalToLength_system sys)) (cond · 1 (-1)) @fun Λ _ _ Q P fine => ?_
  have := fine.fin
  have q : (.pi .univ (fun _ => P) ⊓ (N Q).comap (R Q)).map (R Q) = .pi .univ fun i => space (Layout.rep ((L.sec X Q).pi α).spared) (fun a => L.sol X Q P W (a.1 + b)) (m.src i) := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun y ⟨k, h⟩ i u => ⟨fun p _ =>
      ⟨fun a _ => hR Q y i p a ▸ sum_mem fun j _ => pure_mem fine.whole.stable (k _ u) (mem i j), ((h i u).1 p u).2⟩, (h i u).2⟩) fun s h => ?_
    have top i p a := ((h i trivial).1 p trivial).1 a trivial
    have q : R Q (fun p => Q.eval (l p.1 p.2.2.2) (s p.1 p.2.1 p.2.2.1)) = s := funext₃ fun i p a => (hR ..).trans (sum i Q _ (top i p a).2)
    refine ⟨_, ⟨fun _ _ => Value.mem_sub.1 (top _ _ _).1 _, Submodule.mem_comap.2 ?_⟩, q⟩
    rw [q]; exact fun i u => ⟨fun p _ => ⟨fun a _ => ⟨Value.mem_sub.2 fun _ => trivial, (top i p a).2⟩, ((h i u).1 p u).2⟩, (h i u).2⟩
  have := rlen_eq_rlen_inf_ker_add_rlen_map (.pi .univ (fun _ => P) ⊓ (N Q).comap (R Q)) (f Q ∘ₗ R Q)
  rw [Submodule.map_comp, q, inf_assoc] at this
  rw [Fintype.sum_bool, cond, cond, one_mul, neg_one_mul]; exact eq_sub_of_add_eq' this.symm

end Place
end GaussianVarieties.Contract
