import Gln.GaussianModel.SteinbergForms.Descent.Samples.FactorOperations
import Gln.GaussianModel.SteinbergForms.Descent.Samples.Ranks
import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.PairFormulas

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} [Tensor Ω] {W J₀ : Type} [Preorder W] [Preorder J₀] {B : FreeIntComplex} {f f' : W → W → Op Ω} {U U' : W → Set Site}

theorem op_swap {A A' : Set Site} {a b : Op Ω} (d : Disjoint A A') (x : On A a.graph) (y : On A' b.graph) (v) : b (a v) = a (b v) :=
  DFunLike.congr_fun (Twigs.commute x (On.compl y d)).symm.eq v

variable (f U) in
structure Embeds (X : Cx Ω W) where
  [fintype : Fintype X.ι]
  (σ π : W → X.ι → Op Ω)
  on_f (w' w) : On (U w') (f w' w).graph
  on_σ (w i) : On (U w) (σ w i).graph
  on_π (w i) : On (U w) (π w i).graph
  σ_mem (w x) : (σ w · x) ∈ X.cycles 0 w
  σ_mul (w i x) : σ w i (f w w x) = σ w i x
  π_σ (w x) : ∑ i, π w i (σ w i x) = f w w x
  π_bot {w x} : x ∈ X.bounds 0 w → ∑ i, π w i (x i) = 0
  natural {w w'} (x) : w ≤ w' → (fun i => σ w' i (f w' w x) - σ w i x) ∈ X.bounds 0 w'

theorem Embeds.contains {X : Cx Ω W} {ρ : Rep Ω W} (H : Embeds ρ.f U X) : Nonempty (X.dg.Contains ρ U) := by
  obtain @⟨i, σ, π, -, oσ, oπ, mem, mul, inv, bot, nat⟩ := H
  obtain rfl : i = @Fintype.ofFinite _ X.finite := Subsingleton.elim ..
  exact ⟨σ, π, oσ, oπ, mem, fun w i => Op.ext (mul w i), fun w => Op.ext (by simpa using inv w), bot, nat⟩

theorem Embeds.iso {X Y : Cx Ω W} (H : Embeds f U X) (e : X.Iso Y) : Nonempty (Embeds f U Y) := by
  obtain ⟨σ, π, o, oσ, oπ, mem, mul, inv, bot, nat⟩ := H
  have := Fintype.ofFinite Y.ι
  have a (w k x) : e.mat.app (σ w) k x = e.mat.app (σ w · x) k := by simp [Mat.app_eq_sum]
  have b (w) (y : _ → Ω.M) : ∑ k, (∑ i, e.inv.row i k • π w i) (y k) = ∑ i, π w i (e.inv.app y i) := by simp [Mat.app_eq_sum]; exact sum_comm
  exact ⟨fun w => e.mat.app (σ w), fun w k => ∑ i, e.inv.row i k • π w i, o, fun w => e.mat.app_mem (X := Twigs.ops (On (U w))) (oσ w),
    fun w k => Twigs.op_sum fun i => Twigs.mem_ops.1 (zsmul_mem (Twigs.mem_ops.2 (oπ w i)) _), fun w x => by simp only [a]; exact e.map_cycles 0 w ⟨_, mem w x, rfl⟩, by simp only [a, mul]; simp,
    fun w x => by rw [b]; simp only [a, e.left, inv], fun h => (b ..).trans (bot (e.symm.map_bounds 0 _ ⟨_, h, rfl⟩)),
    fun x l => e.map_bounds 0 _ ⟨_, nat x l, by ext; simp [a, Mat.app_fun_sub]⟩⟩

set_option maxHeartbeats 600000 in
theorem Embeds.mul {T : Oper Ω B J₀ W} {X : Cx Ω J₀} {m : W → J₀} {mm : Monotone m} (H : Embeds f U (X.comap m mm)) (K : Embeds f' U' (T.act (.one Ω J₀)))
    (ind : ∀ n a w, X.sub n (T.corner a w) = X.sub n (m w)) (oX : ∀ n w, On (U w) (X.sub n (m w))) (oT : ∀ w, On (U' w) (T.sub w))
    (d : ∀ v w, Disjoint (U v) (U' w)) : Nonempty (Embeds (fun w' w => f w' w * f' w' w) (fun w => U w ∪ U' w) (T.act X)) := by
  obtain @⟨i₁, σ, π, o, oσ, oπ, mem, mul, inv, bot, nat⟩ := H
  obtain @⟨i₂, σ', π', o', oσ', oπ', mem', mul', inv', bot', nat'⟩ := K
  let _ : Fintype X.ι := i₁; let _ := Fintype.ofFinite B.κ
  obtain rfl : i₂ = instFintypeProd Unit B.κ := Subsingleton.elim ..
  have oE : (T.act (.one Ω J₀)).In fun w => On (U' w) := T.isIn_act oT fun n _ w => Cx.In.one (P := fun _ => On (U' w)) n _
  have one {n w} {y : Unit × B.κ → Ω.M} : y ∈ (T.act (.one Ω J₀)).sub n w ↔ (fun a => y ((), a)) ∈ T.sub w ∧ ∀ a, B.deg a ≠ n → y ((), a) = 0 := by
    rw [mem_act, Unique.forall_iff]; refine and_congr_right' (forall_congr' fun a => ?_)
    by_cases e : B.deg a = n <;> simp [e, sub_eq_zero, eq_comm (a := n), funext_iff, Unique.forall_iff]
  have sub {k n j : ℤ} {w} {u : X.ι × B.κ → Ω.M} (s : k + n = j) (a : ∀ a, (fun i => u (i, a)) ∈ X.sub k (m w)) (b : ∀ i, (fun p : Unit × B.κ => u (i, p.2)) ∈ (T.act (.one Ω J₀)).sub n w) :
      u ∈ (T.act X).sub j w := (mem_act ..).2 ⟨fun i => (one.1 (b i)).1, fun c => by
    by_cases e : B.deg c = n; simpa [ind, e, ← s] using a c; simp [fun i => (one.1 (b i)).2 c e]⟩
  have dd (u : X.ι × B.κ → Ω.M) (p) : (T.act X).d.app u p = B.sign p.2 • X.d.app (fun i => u (i, p.2)) p.1 +
    (T.act (.one Ω J₀)).d.app (fun q : Unit × B.κ => u (p.1, q.2)) ((), p.2) := by simp
  have tens {Y Z} {u : X.ι × B.κ → Ω.M} (a : ∀ a, (fun i => u (i, a)) ∈ (Y : Ω.Sub _)) (b : ∀ i, (fun p : Unit × B.κ => u (i, p.2)) ∈ (Z : Ω.Sub _)) :
    (fun p => u (p.1, p.2.2)) ∈ Lin.Sub.tens Y Z := mem_tens.2 ⟨fun p => a p.2, b⟩
  have left {w} {u : X.ι × B.κ → Ω.M} (a : ∀ a, (fun i => u (i, a)) ∈ X.bounds 0 (m w))
      (b : ∀ i, (fun p : Unit × B.κ => u (i, p.2)) ∈ (T.act (.one Ω J₀)).cycles 0 w) : u ∈ (T.act X).bounds 0 w := by
    have k := tens a b; rw [Cx.bounds, map_tens (On.indep (oX _ w) (oE.cycles 0 w) (d w w))] at k
    obtain ⟨y, h, e⟩ := Lin.Sub.mem_map.1 k
    obtain ⟨p, q⟩ := mem_tens.1 h
    refine Cx.mem_bounds.2 ⟨fun c => y (c.1, (), c.2), sub (add_zero _) (fun a => p ((), a)) fun i => (Cx.mem_cycles.1 (q i)).1, funext fun c => (dd ..).trans ?_⟩
    have := congrFun e (c.1, (), c.2); rw [Mat.left_app] at this; dsimp only at this ⊢
    erw [this, (Cx.mem_cycles.1 (q c.1)).2]
    by_cases z : B.deg c.2 = 0; simp [FreeIntComplex.sign, z]; simp [(one.1 (b c.1).1).2 _ z]
  have right {w} {u : X.ι × B.κ → Ω.M} (a : ∀ a, (fun i => u (i, a)) ∈ X.cycles 0 (m w))
      (b : ∀ i, (fun p : Unit × B.κ => u (i, p.2)) ∈ (T.act (.one Ω J₀)).bounds 0 w) : u ∈ (T.act X).bounds 0 w := by
    have i : On (U w) (X.cycles 0 (m w)) := Cx.In.cycles (E := X.comap m mm) oX 0 w
    have k := tens a b; rw [Cx.bounds, tens_map (On.indep i (oE _ w) (d w w))] at k
    obtain ⟨y, h, e⟩ := Lin.Sub.mem_map.1 k
    obtain ⟨p, q⟩ := mem_tens.1 h
    refine Cx.mem_bounds.2 ⟨fun c => y (c.1, (), c.2), sub (zero_add _) (fun a => (Cx.mem_cycles.1 (p ((), a))).1) q, funext fun c => (dd ..).trans ?_⟩
    have := congrFun e (c.1, (), c.2); rw [Mat.right_app] at this; dsimp only at this ⊢
    erw [this, (Cx.mem_cycles.1 (p ((), c.2))).2]; simp
  have s₁ (v w i a) := op_swap (d v w) (oσ v i) (oσ' w a)
  have s₂ (v u w a) := op_swap (d v w) (o v u) (oσ' w a)
  have s₃ (v i w u) := op_swap (d v w) (oσ v i) (o' w u)
  have deg (w a x) (z : B.deg a ≠ 0) : σ' w ((), a) x = 0 := (one.1 (mem' w x).1).2 a z
  have val (w) (y : X.ι × B.κ → Ω.M) : ∑ p : X.ι × B.κ, (if B.deg p.2 = 0 then π' w ((), p.2) * π w p.1 else 0) (y p) =
      ∑ p : Unit × B.κ, π' w p (if B.deg p.2 = 0 then ∑ i, π w i (y (i, p.2)) else 0) := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]; congr! 1 with a; by_cases z : B.deg a = 0 <;> simp [z]
  refine ⟨fun w p => σ w p.1 * σ' w ((), p.2), fun w p => if B.deg p.2 = 0 then π' w ((), p.2) * π w p.1 else 0, fun _ _ => Twigs.op_mul (On.inl (o ..)) (On.inr (o' ..)),
    fun _ _ => Twigs.op_mul (On.inl (oσ ..)) (On.inr (oσ' ..)), fun _ _ => by split; exacts [Twigs.op_mul (On.inr (oπ' ..)) (On.inl (oπ ..)), Twigs.op_zero],
    fun w x => ?_, by simp [s₂, mul, mul'], fun w x => (val ..).trans ?_, fun {w _} h => (val ..).trans ?_, fun {w w'} x l => ?_⟩
  · have b (i) := mem' w (σ w i x); simp only [s₁] at b
    exact Cx.mem_cycles.2 ⟨sub (add_zero _) (fun a => (mem w (σ' w ((), a) x)).1) fun i => (Cx.mem_cycles.1 (b i)).1, funext fun c => by
      erw [dd, (Cx.mem_cycles.1 (b c.1)).2, (Cx.mem_cycles.1 (mem w (σ' w ((), c.2) x))).2]; simp⟩
  · rw [Op.mul_apply, ← op_swap (d w w) (o w w) (o' w w), ← inv']; congr! 2 with p
    by_cases z : B.deg p.2 = 0 <;> simp [z, inv, s₂, deg]
  · obtain ⟨y, k, rfl⟩ := Cx.mem_bounds.1 h
    obtain ⟨a, b⟩ := (mem_act ..).1 k
    refine bot' (Cx.mem_bounds.2 ⟨fun p => (if B.deg p.2 = 0 - 1 then 1 else 0 : ℤ) • ∑ i, π w i (y (i, p.2)), one.2 ⟨T.graded (fun n _ => if n = 0 - 1 then 1 else 0) ?_,
      by simp +contextual⟩, funext fun p => ?_⟩)
    · simpa [sum_fn] using sum_mem (t := univ) fun i _ => Op.apply_mem (On.indep (oπ w i) (oT w) (d w w)).symm (a i)
    simp only [FreeIntComplex.total_app, B.d_smul fun n => if n = 0 - 1 then 1 else 0]; by_cases z : B.deg p.2 = 0; swap; simp [z]
    have := bot (w := w) ⟨_, by simpa [z, ind] using b p.2, rfl⟩
    simp [z, FreeIntComplex.sign, sum_add_distrib, Mat.app_eq_sum B.d, smul_sum]; erw [this, zero_add]; exact sum_comm
  convert add_mem (left (w := w') (u := fun p => σ w' p.1 (f w' w (σ' w' ((), p.2) (f' w' w x))) - σ w p.1 (σ' w' ((), p.2) (f' w' w x))) 
      (fun a => nat (σ' w' ((), a) (f' w' w x)) l) fun i => ?_)
    (right (u := fun p => σ w p.1 (σ' w' ((), p.2) (f' w' w x) - σ' w ((), p.2) x))
      (fun a => X.cycles_mono 0 (mm l) (mem w (σ' w' ((), a) (f' w' w x) - σ' w ((), a) x))) fun i => ?_) using 1
  · ext; simp [s₂]
  · simpa only [map_sub, s₁, s₂] using mem' w' (σ w' i (f w' w (f' w' w x)) - σ w i (f' w' w x))
  · simpa only [map_sub, s₁, s₃] using nat' (σ w i x) l

variable {Q I J : Type} [DecidableEq Q] [DecidableEq I] [Fintype I] [Preorder J] (G : Q → Cx Ω (Finset I)) {L : List Q} {ω : Q → Oper Ω B (Finset I) J}

abbrev times (L : List Q) : Cx Ω (Finset (Q × I)) → Cx Ω (Finset (Q × I)) := chain (fun i => ((G i).comap (row i) (row i).mono).oper) L

abbrev graded (i : Q) : Cx Ω (Finset I) := ((Cx.one Ω _).mul ((G i).comap (row i) (row i).mono)).comap (·.map (sect i)) fun _ _ => map_subset_map.2

theorem embeds_run {f : Q → J → J → Op Ω} {U : Q → J → Set Site} (H : ∀ i, Embeds (f i) (U i) ((ω i).act (graded G i))) (nd : L.Nodup)
    (o : ∀ i v, On (U i v) ((ω i).sub v) ∧ ∀ n a, On (U i v) ((G i).sub n ((ω i).corner a v))) (d : Pairwise fun i j => ∀ v w, Disjoint (U i v) (U j w)) :
    Nonempty (Embeds (fun w' w => (L.map fun i => f i (w' i) (w i)).prod) (fun w => ⋃ i ∈ L, U i (w i)) ((every L ω).act (times G L (.one Ω _)))) := by
  let M (i) : Oper Ω ((G i).comap (row i) (row i).mono).amb (Both Q I J) (Both Q I J) :=
    let T := ((G i).comap (row i) (row i).mono).oper
    ⟨fun p => T.sub p.1, fun _ p => p, T.sub_mono.comp monotone_fst, fun _ => monotone_id, fun _ => le_rfl, T.d_mem, fun {p _} c => T.graded fun n _ => c n p⟩
  have e (L V) : (times G L V).comap Prod.fst monotone_fst = chain M L (V.comap Prod.fst monotone_fst) := by
    induction L generalizing V with
    | nil => rfl
    | cons i L ih => exact ih _
  have m : Monotone fun w : Q → J => ((∅, w) : Both Q I J) := monotone_const.prodMk monotone_id
  suffices ∀ {X : Cx Ω (Both Q I J)} {g V}, (∀ n S w, X.sub n (S, w) = X.sub n (∅, w)) → (∀ n w, On (V w) (X.sub n (∅, w))) →
      (∀ i ∈ L, ∀ v w, Disjoint (V v) (U i w)) → Embeds g V (X.comap _ m) → Nonempty (Embeds (fun w' w => g w' w * (L.map fun i => f i (w' i) (w i)).prod)
        (fun w => V w ∪ ⋃ i ∈ L, U i (w i)) ((chain (fun i => lift i (ω i)) L (chain M L X)).comap _ m)) by
    have := this (X := (Cx.one Ω _).comap Prod.fst monotone_fst) (g := fun _ _ => 1) (V := fun _ => ∅) (fun _ _ _ => rfl) (fun n _ => Cx.In.one (P := fun _ => On ∅) n _) (by simp)
      ⟨1, 1, by simp, by simp, by simp, by simp [Cx.cycles], by simp, by simp, by simp +contextual [Cx.bounds], by simp⟩
    rw [← e] at this; simp only [one_mul, Set.empty_union] at this; exact this.some.iso (everyIso ..)
  induction L with
  | nil => exact fun _ _ _ h => by simpa using! Nonempty.intro h
  | cons i L ih =>
    intro X g V ind oX dis E
    rw [List.nodup_cons] at nd; rw [List.forall_mem_cons] at dis
    have ne (j) (k : j ∈ L) : j ≠ i := ne_of_mem_of_not_mem k nd.1
    have r (S) (R : Finset I) : row i (S \ univ.map (sect i) ∪ R.map (sect i)) = R := by ext; simp
    have oM (w a) : On (U i (w i)) ((M i).sub ((lift i (ω i)).corner a (∅, w))) := Class.pi _ fun n => by simpa only [lift_corner, r] using (o i _).2 n a
    have K : Embeds (fun w' w : Q → J => f i (w' i) (w i)) (fun w => U i (w i)) (((lift i (ω i)).act ((M i).act (.one Ω _))).comap _ m) := by
      rw [show Cx.comap _ _ m = ((ω i).act (graded G i)).comap (· i) (Function.monotone_eval i) by
        simp only [Cx.comap, Oper.act, Oper.apply, lift_corner, empty_sdiff, empty_union]; rfl]
      obtain ⟨σ, π, a, b, c, mem, mul, inv, bot, nat⟩ := H i
      exact ⟨(σ <| · i), (π <| · i), fun _ _ => a .., fun _ => b _, fun _ => c _, fun _ => mem _, fun _ => mul _, fun _ => inv _, bot, fun x l => nat x (l i)⟩
    obtain ⟨K⟩ := K.iso (isoComap ((M i).compIso ..) _ m)
    obtain ⟨K⟩ := E.mul (T := onto ((M i).comp (lift i (ω i))) _ m) K (fun _ _ _ => ind ..) oX
      (fun w => Class.inf _ (Class.right _ (o i _).1) (Class.inter _ fun a => Class.comap _ (oM w a))) fun _ _ => dis.1 ..
    obtain ⟨K⟩ := K.iso (isoComap ((M i).compIso (lift i (ω i)) X) _ m).symm
    obtain ⟨K⟩ := ih nd.2 (X := (lift i (ω i)).act ((M i).act X)) (fun n S w => by simp only [Oper.apply, lift_corner, lift_sub, M, Cx.oper_sub, r, ind _ (_ ∪ _)])
      (fun n w => Class.inf _ (Class.right _ (On.inr (o i _).1)) (Class.inter _ fun a => Class.comap _ <| Class.inf _ (Class.right _ (On.inr (oM w a))) <|
        Class.inter _ fun _ => Class.comap _ (On.inl ((congrArg (On (V w)).Mem (ind _ _ w)).mpr (oX _ w))))) (fun j k _ _ => (dis.2 j k _ _).union_left (d (ne j k).symm _ _)) K
    simpa [mul_assoc, Set.union_assoc] using! K.iso (isoComap (chainIso _ L (chain_comm (T := M) (U := lift i (ω i)) (fun j k => ⟨fun _ _ => rfl, fun a p => by
      have := ne j k
      simp only [M, Cx.oper_sub, lift_corner]; congr! 3; ext; simp [this], fun _ _ _ => rfl⟩) ((M i).act X)).some) _ m)

theorem exists_arrows [Fintype J] {q : ℕ} (ρ : Fin q → Rep Ω J) {U : Fin q → J → Set Site} (o : ∀ i, (ρ i).LiesOn (U i))
    (d : Pairwise fun i l => ∀ v w, Disjoint (U i v) (U l w)) : ∃ σ : Rep Ω (Fin q → J), σ.f = arrows (fun i => (ρ i).f) ∧ σ.total = ∏ i, (ρ i).total := by
  have key : (∀ a b u v, arrows (fun i => (ρ i).f) a b * arrows (fun i => (ρ i).f) u v = (List.ofFn fun i => (ρ i).f (a i) (b i) * (ρ i).f (u i) (v i)).prod) ∧
      ∀ w, ‖arrows (fun i => (ρ i).f) w w‖ = ∏ i, ‖(ρ i).f (w i) (w i)‖ := by
    induction q with
    | zero => simp [arrows, show ‖(1 : Op Ω)‖ = rk (⊤ : Ω.Sub Unit) from congrArg rk (by ext; simp)]
    | succ q ih =>
      obtain ⟨a, b⟩ := ih (ρ ·.succ) (o ·.succ) fun _ _ n => d (by simpa)
      have k (w' w v) : On (U 0 v)ᶜ (arrows (fun i => (ρ i.succ).f) w' w).graph := arrows_mem fun i => On.compl (o ..) (d (Fin.succ_ne_zero i).symm ..)
      simp only [arrows_succ, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      refine ⟨fun _ _ _ _ => by rw [(Twigs.commute (o ..) (k ..)).symm.mul_mul_mul_comm, a]; rfl, fun w => .trans ?_ (congrArg _ (b (Fin.tail w)))⟩
      have r := Twigs.range_mem (k (Fin.tail w) (Fin.tail w) (w 0))
      refine .trans (congrArg rk ?_) ((rk_inf_pow (On.indep_compl (Twigs.range_mem (o 0 (w 0) (w 0))) r).symm).trans (mul_comm ..))
      rw [← image_idem ((ρ 0).id_mul ..) (On.indep_compl (o ..) r).symm]; ext; simp [GaussianFoundations.Laurent.unit_fun_eq]
      exact ⟨fun ⟨y, e⟩ => ⟨fun _ => _, ⟨y, rfl⟩, e⟩, fun ⟨_, ⟨y, a⟩, b⟩ => ⟨y, a ▸ b⟩⟩
  refine ⟨⟨arrows fun i => (ρ i).f, fun n => ?_, fun a b => by simp only [key.1, Rep.mul _ (a _) (b _)]; rfl, fun _ _ n => ?_⟩, rfl, ?_⟩
  · obtain ⟨i, n⟩ := not_forall.1 n; exact List.prod_eq_zero (List.mem_ofFn.2 ⟨i, (ρ i).zero n⟩)
  · obtain ⟨i, n⟩ := Function.ne_iff.1 n; exact (key.1 ..).trans (List.prod_eq_zero (List.mem_ofFn.2 ⟨i, (ρ i).orth _ _ n⟩))
  · simp only [Rep.total, key.2, Fintype.prod_sum]

end SteinbergForms.Descent.Sample
